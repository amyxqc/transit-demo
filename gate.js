/* The gate in front of the locked demo.

   The build packs the demo (the page's markup, its styles, its data and its
   code) as one JSON object, {v, body, css, scripts}, compresses it with gzip
   and seals it under the access code into sealed.js, which sets
   window.TRA_SEALED = {v, kdf, iterations, salt, iv, mac, data}:

     PBKDF2 (HMAC-SHA-256, the rounds named in the seal) turns the tidied code
     and the 16-byte salt into one 32-byte key. HMAC-SHA-256 under that key,
     over the fixed labels "enc" and "mac", gives an AES-256 key and an
     HMAC-SHA-256 key. AES-256-CTR, under the 16-byte counter block iv counted
     as one 128-bit number, encrypted the compressed bytes. HMAC-SHA-256 over
     the salt, the counter block and the encrypted bytes is the tag.

   This file opens it. The tag is checked first, so a wrong code or a changed
   byte opens nothing. Then the bytes are decrypted, unzipped and parsed; the
   styles go into a style element, the gate gives way to the page's own
   markup, and the scripts run in order, the data first. The page starts
   itself once its script has run (it starts at once when the document has
   already loaded).

   The code is checked in this browser and is sent nowhere. It is kept on the
   device (localStorage) only when the reader ticks the box. The demo keeps
   the reader's view, pin and notes there too, under keys that start with
   "tra."; "Forget this device" clears those and the code, and with the box
   ticked it empties the field too. There is no confirm step, so a hint tied
   to the button (aria-describedby) says what it clears before the click, in
   the words the message after it uses; the hint shows only while the button
   does. When this device cannot keep anything new, the row with the box and
   the button is hidden. A full store can still be read and cleared, though,
   so while it keeps anything of the gate's or the demo's the row stays. Once
   Forget has cleared that, the row goes, unless clearing made room. In such a
   store a kept code can be unticked (that clears it) and the box ticked again,
   but nothing new can be written: so a tick the device cannot keep is undone
   at once, and one line says so, rather than leave the box ticked over a code
   that would quietly not be kept.

   Mirror of unlock() and tidy() in the build script, held to them by its
   tests. Plain script, no dependencies, no DOM in open() and tidy(), so node
   can run them. */
var TRA_GATE = (function () {
  "use strict";

  var VERSION = 2, KDF = "PBKDF2-HMAC-SHA256 then HMAC-SHA256", KEY_BYTES = 32, COUNTER_BITS = 128;
  var LABELS = ["enc", "mac"];          /* the AES key and the HMAC key; the same labels are in the build */
  var WRONG = "That code does not open the demo. Check it and try again.";
  var OLD = "This browser is too old to open the demo. Try a recent version of Chrome, Edge, Firefox or Safari.";
  var INSECURE = "The demo opens only from a secure address, one that starts with https.";
  var MISSING = "The locked demo did not load. Reload the page to try again.";
  var UNKNOWN = "This copy of the demo cannot be opened by this page. Reload the page to try again.";
  var EMPTY = "Type the access code you were sent.";
  var STALE = "The code kept on this device no longer opens the demo. Type the code you were sent.";
  var FORGOT = "This device no longer keeps the code, your notes or where you left off.";
  var CANNOT_KEEP = "This device cannot keep the code right now.";
  /* What Forget clears, said before the click. With the box ticked the code is kept, and unticking it forgets the
     code alone; with the box unticked only the demo's notes and place are kept. */
  var CLEARS_ALL = "Clears the code, your notes and where you left off. To forget only the code, untick the box.";
  var CLEARS_NOTES = "Clears your notes and where you left off.";
  var KNOWN = [WRONG, OLD, MISSING, UNKNOWN];
  var STORE = "tra-gate.code";          /* the one thing the gate itself keeps, and only when asked to */
  var KEPT = ["tra-gate.", "tra."];     /* what the gate and the demo keep on a device starts with one of these */
  var timing = {};

  /* Spaces and dashes of every kind. The same list is in tidy() in the build script. */
  var GAPS = /[\t\n\v\f\r \u0085\u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000\ufeff\u00ad\u180e\u200b-\u200d\u2060\-\u2010-\u2015\u2212\u2e3a\u2e3b\ufe58\ufe63\uff0d]/g;

  /* A code as it is used: one way of writing each character (NFKC), capitals, no spaces or dashes. */
  function tidy(code) {
    return String(code === null || code === undefined ? "" : code).normalize("NFKC").toUpperCase().replace(GAPS, "");
  }

  function subtle() { return typeof crypto !== "undefined" && crypto && crypto.subtle ? crypto.subtle : null; }

  /* Everything opening needs. A browser that lacks any of it is too old for the demo. */
  function supported() {
    return !!subtle() && typeof DecompressionStream === "function" && typeof Blob === "function" &&
      typeof Blob.prototype.stream === "function" && typeof Response === "function" &&
      typeof TextEncoder === "function" && typeof TextDecoder === "function" && typeof atob === "function" &&
      typeof String.prototype.normalize === "function";
  }

  function bytes(b64) {
    var bin = atob(String(b64)), out = new Uint8Array(bin.length), i;
    for (i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  function joined(parts) {
    var size = 0, at = 0, out, i;
    for (i = 0; i < parts.length; i++) size += parts[i].length;
    out = new Uint8Array(size);
    for (i = 0; i < parts.length; i++) { out.set(parts[i], at); at += parts[i].length; }
    return out;
  }
  function clock() { return typeof performance !== "undefined" && performance.now ? performance.now() : Date.now(); }
  function fail(words) { return Promise.reject(new Error(words)); }

  /* Open a seal with a code. A promise of the packed object {v, body, css, scripts}.
     A wrong code, or a seal that was changed, fails with WRONG and opens nothing. */
  function open(sealed, code) {
    var s = subtle(), began = clock(), key = tidy(code), salt, iv, mac, data;
    if (!supported()) return fail(OLD);
    if (!sealed || sealed.v !== VERSION || sealed.kdf !== KDF || typeof sealed.iterations !== "number") return fail(UNKNOWN);
    try {
      salt = bytes(sealed.salt); iv = bytes(sealed.iv); mac = bytes(sealed.mac); data = bytes(sealed.data);
    } catch (e) {
      return fail(UNKNOWN);
    }
    if (iv.length !== 16) return fail(UNKNOWN);
    if (!key) return fail(WRONG);
    Object.keys(timing).forEach(function (k) { delete timing[k]; });
    return s.importKey("raw", new TextEncoder().encode(key), "PBKDF2", false, ["deriveBits"])
      .then(function (base) {
        return s.deriveBits({name: "PBKDF2", salt: salt, iterations: sealed.iterations, hash: "SHA-256"}, base, KEY_BYTES * 8);
      })
      .then(function (bits) {
        return s.importKey("raw", bits, {name: "HMAC", hash: "SHA-256"}, false, ["sign"]);
      })
      .then(function (master) {
        return Promise.all(LABELS.map(function (label) { return s.sign("HMAC", master, new TextEncoder().encode(label)); }));
      })
      .then(function (raw) {
        timing.keys_ms = Math.round(clock() - began);
        return Promise.all([
          s.importKey("raw", raw[0], {name: "AES-CTR"}, false, ["decrypt"]),
          s.importKey("raw", raw[1], {name: "HMAC", hash: "SHA-256"}, false, ["verify"])
        ]);
      })
      .then(function (keys) {
        return s.verify("HMAC", keys[1], mac, joined([salt, iv, data])).then(function (ok) {
          if (!ok) throw new Error(WRONG);
          return s.decrypt({name: "AES-CTR", counter: iv, length: COUNTER_BITS}, keys[0], data);
        });
      })
      .then(function (zipped) {
        timing.decrypt_ms = Math.round(clock() - began);
        return new Response(new Blob([zipped]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer();
      })
      .then(function (plain) {
        var packed = JSON.parse(new TextDecoder().decode(plain));
        timing.unpack_ms = Math.round(clock() - began);
        if (!packed || packed.v !== VERSION || typeof packed.body !== "string" || typeof packed.css !== "string" ||
            !Array.isArray(packed.scripts)) throw new Error(UNKNOWN);
        return packed;
      });
  }

  /* ------------------------------------------------------------------ the page */

  function byId(id) { return document.getElementById(id); }

  /* sealed.js runs after this file. Wait for the page to finish loading if it has not run yet. */
  function sealedFile() {
    return new Promise(function (resolve, reject) {
      function look() { if (window.TRA_SEALED) resolve(window.TRA_SEALED); else reject(new Error(MISSING)); }
      if (window.TRA_SEALED || document.readyState === "complete") look();
      else window.addEventListener("load", look);
    });
  }

  function kept() { try { return window.localStorage.getItem(STORE) || ""; } catch (e) { return ""; } }
  function keep(code) {
    try {
      if (code) window.localStorage.setItem(STORE, code);
      else window.localStorage.removeItem(STORE);
    } catch (e) { /* storage may be off */ }
  }
  function canKeep() {
    try { window.localStorage.setItem(STORE + ".test", "1"); window.localStorage.removeItem(STORE + ".test"); return true; }
    catch (e) { return false; }
  }
  /* Every key the gate or the demo wrote on this device. Other sites at the same address keep theirs. */
  function keptKeys() {
    var out = [], i, name;
    function ours(prefix) { return name.indexOf(prefix) === 0; }
    try {
      for (i = 0; i < window.localStorage.length; i++) {
        name = window.localStorage.key(i);
        if (name && KEPT.some(ours)) out.push(name);
      }
    } catch (e) { /* storage may be off */ }
    return out;
  }
  /* The names are gathered first, so that removing one does not skip the next. */
  function forgetAll() {
    keptKeys().forEach(function (name) {
      try { window.localStorage.removeItem(name); } catch (e) { /* storage may be off */ }
    });
  }
  function grouped(code) { return code.replace(/(.{5})(?=.)/g, "$1-"); }

  /* The gate gives way to the demo: its styles, its markup, then its data and its code, in that order. */
  function start(packed) {
    var began = clock(), style = document.createElement("style"), gateStyle = byId("gate-style");
    style.textContent = packed.css;
    if (gateStyle) gateStyle.parentNode.removeChild(gateStyle);
    document.head.appendChild(style);
    document.body.removeAttribute("class");
    window.scrollTo(0, 0);
    /* The page's own markup, as the build packed it. The seal's tag proved it was not changed. */
    document.body.innerHTML = packed.body;
    try { delete window.TRA_SEALED; } catch (e) { window.TRA_SEALED = undefined; }
    packed.scripts.forEach(function (text) {
      var el = document.createElement("script");
      el.textContent = text;
      document.body.appendChild(el);     /* an inline script runs as soon as it is added */
      document.body.removeChild(el);     /* its work is done; let the text go */
    });
    timing.start_ms = Math.round(clock() - began);
  }

  function wire() {
    var card = byId("gate"), form = byId("gate-form"), field = byId("gate-code"), button = byId("gate-open"),
      remember = byId("gate-remember"), forget = byId("gate-forget"), row = byId("gate-keep"), msg = byId("gate-msg");
    var label = button.textContent, saved = kept(), storage = canKeep();
    /* The hint sits in the same row as the button, on a line of its own, and is read with it. */
    var hint = document.createElement("p");
    hint.id = "gate-forget-hint";
    hint.className = "gate-hint gate-forget-hint";
    hint.hidden = true;
    row.appendChild(hint);
    forget.setAttribute("aria-describedby", hint.id);

    function say(words) { msg.textContent = words || ""; }
    /* Offered while the box is ticked, and whenever this device keeps anything of the gate's or the demo's. */
    function showForget() {
      forget.hidden = !remember.checked && keptKeys().length === 0;
      hint.textContent = remember.checked ? CLEARS_ALL : CLEARS_NOTES;
      hint.hidden = forget.hidden;
    }
    function busy(on) {
      button.disabled = on;
      field.readOnly = on;
      remember.disabled = on;
      forget.disabled = on;
      button.textContent = on ? "Opening\u2026" : label;
      card.setAttribute("aria-busy", on ? "true" : "false");
    }

    if (!supported()) {
      say(window.isSecureContext === false ? INSECURE : OLD);
      field.disabled = true;
      remember.disabled = true;
      return;
    }
    /* A full store can still be read and cleared, so the row stays while this device keeps anything to forget. */
    if (!storage && !saved && !keptKeys().length) row.hidden = true;
    if (saved) { field.value = grouped(saved); remember.checked = true; }
    showForget();
    button.disabled = false;

    remember.addEventListener("change", function () {
      if (!remember.checked) { keep(""); saved = ""; }
      /* ticked where nothing new can be written (a full store): undo the tick and say so, once */
      else if (!canKeep()) { storage = false; remember.checked = false; say(CANNOT_KEEP); }
      /* ticked where it can be kept: a line saying it could not is no longer true */
      else if (msg.textContent === CANNOT_KEEP) say("");
      showForget();
    });
    forget.addEventListener("click", function () {
      /* With the box ticked the hint said the code is cleared, so the field is emptied whatever it holds. With the box
         unticked the field is emptied only when it holds the code this device kept. */
      var was = remember.checked;
      if (was || (saved && tidy(field.value) === saved)) field.value = "";
      forgetAll();
      if (!storage) storage = canKeep();   /* clearing may have made room in a full store */
      if (!storage) row.hidden = true;     /* nothing is kept now, and nothing can be: the box goes too */
      saved = "";
      remember.checked = false;
      showForget();
      say(FORGOT);
      field.focus();
    });
    form.addEventListener("submit", function (ev) {
      ev.preventDefault();
      if (button.disabled) return;
      var code = tidy(field.value);
      if (!code) { say(EMPTY); field.focus(); return; }
      say("");
      busy(true);
      sealedFile()
        .then(function (sealed) { return open(sealed, code); })
        .then(function (packed) {
          keep(remember.checked ? code : "");
          start(packed);
        })
        .catch(function (err) {
          var words = err && err.message ? err.message : "";
          if (KNOWN.indexOf(words) < 0) {
            if (window.console) window.console.error(err);
            words = UNKNOWN;
          }
          if (words === WRONG && saved && code === saved) {
            keep("");
            saved = "";
            field.value = "";
            words = STALE;
          }
          busy(false);
          say(words);
          field.focus();
          if (field.value) field.select();
        });
    });
    (saved ? button : field).focus();
  }

  if (typeof document !== "undefined" && document.getElementById("gate-form")) wire();

  return {open: open, tidy: tidy, supported: supported, timing: function () { return JSON.parse(JSON.stringify(timing)); },
    WRONG: WRONG, OLD: OLD, UNKNOWN: UNKNOWN, EMPTY: EMPTY, STALE: STALE, FORGOT: FORGOT, CANNOT_KEEP: CANNOT_KEEP,
    CLEARS_ALL: CLEARS_ALL, CLEARS_NOTES: CLEARS_NOTES, KEPT: KEPT.slice()};
})();

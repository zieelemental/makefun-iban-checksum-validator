// Fastest Bulk IBAN Checksum Validator in Node
//
// Single pass over the raw input Buffer — no per-line strings, no regex,
// no split. Each byte is classified through a 256-entry table into a code:
//   0..9   digit          10..35  letter (A/a=10 .. Z/z=35)
//   -1     other character (counts as one character, breaks the pattern)
//   -2     skip: space (stripped) or UTF-8 continuation byte (not a
//          new character) — both are simply ignored
//   -4     LF, end of line
// Mod-97 is fed incrementally through a precomputed transition table
// TRANS[(mod<<6)|code] (stride 64, so indexing is a shift, not a
// multiply, on the serial mod dependency chain), so the hot loop has
// no % operator and no division.
// The first four characters are held back and fed at end-of-line, which
// performs the IBAN rearrangement (first 4 moved to the end) for free.
// Output is written straight into a preallocated, growable Buffer.
// A line longer than 34 characters is certainly INVALID and its country
// code is already known, so the rest of such a line is skipped with the
// native memchr behind Buffer.indexOf instead of scanning byte by byte.

import {
  readFileSync,
  writeFileSync,
  writeSync,
  readdirSync,
  mkdirSync,
} from "node:fs";

// Byte -> code table.
const CLS = new Int8Array(256).fill(-1);
for (let i = 128; i < 192; i++) CLS[i] = -2; // UTF-8 continuation bytes
for (let i = 0; i < 10; i++) CLS[48 + i] = i; // '0'..'9'
for (let i = 0; i < 26; i++) {
  CLS[65 + i] = 10 + i; // 'A'..'Z'
  CLS[97 + i] = 10 + i; // 'a'..'z' (uppercased by the table itself)
}
CLS[32] = -2; // space: stripped, same handling as a continuation byte
CLS[10] = -4; // LF

// Mod-97 transition table: TRANS[(mod<<6)|code] = next mod.
// Digits append one decimal digit, letters append two (value 10..35).
const TRANS = new Uint8Array(97 * 64);
for (let m = 0; m < 97; m++) {
  const base = m << 6;
  for (let c = 0; c < 10; c++) TRANS[base + c] = (m * 10 + c) % 97;
  for (let c = 10; c < 36; c++) TRANS[base + c] = (m * 100 + c) % 97;
}

function processBuffer(buf) {
  const cls = CLS;
  const tr = TRANS;
  const n = buf.length;

  // Output: at most 11 bytes per line; typical lines shrink, so start at
  // half the input size (minimum 8 KiB) and double when needed.
  let cap = n >> 1;
  if (cap < 8192) cap = 8192;
  let out = Buffer.allocUnsafe(cap);
  let o = 0;

  // Per-line state.
  let pos = 0; // characters so far (spaces stripped, UTF-8 aware)
  let mod = 0; // running mod-97 of characters from position 4 onward
  let ok = 1; // pattern ^[A-Z]{2}\d{2}[A-Z0-9]+$ still possible
  let ccBad = 0; // one of the first two characters is not A-Z
  let cc0 = 88; // 'X'
  let cc1 = 88; // 'X'
  let h0 = 0; // held-back codes of the first four characters,
  let h1 = 0; // fed into mod-97 at end-of-line (the rearrangement)
  let h2 = 0;
  let h3 = 0;
  let lineStart = 0; // byte offset where the current line began

  for (let i = 0; i < n; i++) {
    const code = cls[buf[i]];

    if (code >= 0) {
      if (pos >= 4) {
        mod = tr[(mod << 6) | code];
      } else if (pos === 0) {
        if (code >= 10) {
          cc0 = code + 55; // back to 'A'..'Z'
          h0 = code;
        } else {
          ccBad = 1;
          ok = 0;
        }
      } else if (pos === 1) {
        if (code >= 10) {
          cc1 = code + 55;
          h1 = code;
        } else {
          ccBad = 1;
          ok = 0;
        }
      } else if (pos === 2) {
        if (code < 10) h2 = code;
        else ok = 0;
      } else {
        // pos === 3
        if (code < 10) h3 = code;
        else ok = 0;
      }
      pos++;
      if (pos === 35) {
        // Longer than 34 characters: certainly INVALID, country code is
        // already settled. Skip the rest of the line with native memchr;
        // the LF itself is then handled by the normal emit path below.
        const lf = buf.indexOf(10, i + 1);
        if (lf === -1) break; // EOF flush below emits this line
        i = lf - 1;
      }
    } else if (code === -2) {
      continue; // space or UTF-8 continuation byte
    } else if (code === -4) {
      // LF: emit "<CC> VALID\n" (9 bytes) or "<CC> INVALID\n" (11 bytes).
      let valid = 0;
      if (ok && pos >= 15 && pos <= 34) {
        let m = tr[(mod << 6) | h0];
        m = tr[(m << 6) | h1];
        m = tr[(m << 6) | h2];
        m = tr[(m << 6) | h3];
        if (m === 1) valid = 1;
      }
      if (o + 11 > cap) {
        cap *= 2;
        const next = Buffer.allocUnsafe(cap);
        next.set(out.subarray(0, o));
        out = next;
      }
      if (ccBad || pos < 2) {
        out[o] = 88;
        out[o + 1] = 88;
      } else {
        out[o] = cc0;
        out[o + 1] = cc1;
      }
      out[o + 2] = 32; // space
      if (valid) {
        out[o + 3] = 86; // V
        out[o + 4] = 65; // A
        out[o + 5] = 76; // L
        out[o + 6] = 73; // I
        out[o + 7] = 68; // D
        out[o + 8] = 10; // LF
        o += 9;
      } else {
        out[o + 3] = 73; // I
        out[o + 4] = 78; // N
        out[o + 5] = 86; // V
        out[o + 6] = 65; // A
        out[o + 7] = 76; // L
        out[o + 8] = 73; // I
        out[o + 9] = 68; // D
        out[o + 10] = 10; // LF
        o += 11;
      }
      pos = 0;
      mod = 0;
      ok = 1;
      ccBad = 0;
      lineStart = i + 1;
    } else {
      // code === -1: a character that can never match the pattern
      // (symbol, or a non-ASCII letter — its lead byte lands here and
      // its continuation bytes were skipped above).
      if (pos < 2) ccBad = 1;
      ok = 0;
      pos++;
      if (pos === 35) {
        const lf = buf.indexOf(10, i + 1);
        if (lf === -1) break;
        i = lf - 1;
      }
    }
  }

  if (lineStart < n) {
    // Final line without a trailing LF still gets its answer.
    let valid = 0;
    if (ok && pos >= 15 && pos <= 34) {
      let m = tr[(mod << 6) | h0];
      m = tr[(m << 6) | h1];
      m = tr[(m << 6) | h2];
      m = tr[(m << 6) | h3];
      if (m === 1) valid = 1;
    }
    if (o + 11 > cap) {
      cap *= 2;
      const next = Buffer.allocUnsafe(cap);
      next.set(out.subarray(0, o));
      out = next;
    }
    if (ccBad || pos < 2) {
      out[o] = 88;
      out[o + 1] = 88;
    } else {
      out[o] = cc0;
      out[o + 1] = cc1;
    }
    out[o + 2] = 32;
    if (valid) {
      out[o + 3] = 86;
      out[o + 4] = 65;
      out[o + 5] = 76;
      out[o + 6] = 73;
      out[o + 7] = 68;
      out[o + 8] = 10;
      o += 9;
    } else {
      out[o + 3] = 73;
      out[o + 4] = 78;
      out[o + 5] = 86;
      out[o + 6] = 65;
      out[o + 7] = 76;
      out[o + 8] = 73;
      out[o + 9] = 68;
      out[o + 10] = 10;
      o += 11;
    }
  }

  return out.subarray(0, o);
}

const inputDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";

let files = null;
try {
  files = readdirSync(inputDir)
    .filter((f) => f.endsWith(".in"))
    .sort();
} catch {
  files = null;
}

if (files !== null && files.length > 0) {
  mkdirSync(outputDir, { recursive: true });
  for (const f of files) {
    const data = readFileSync(inputDir + "/" + f);
    writeFileSync(outputDir + "/" + f.slice(0, -3) + ".out", processBuffer(data));
  }
} else {
  const data = readFileSync(0);
  const result = processBuffer(data);
  if (result.length > 0) writeSync(1, result);
}

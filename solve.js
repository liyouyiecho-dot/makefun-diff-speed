// Fast drop-in for makefun-diff 1.0.0 (make.fun bounty
// "Diff two texts faster, 27 November 2026", diff-speed-01-run-20261126).
//
// Semantics are exactly the house baseline's (vendor/makefun-diff/index.js
// in the kit, header restated in RULES.txt):
//  * lines are cut after every "\n" only; "\r" is part of its line; a last
//    line with no "\n" is a line too; lines are equal only as the same
//    code units, newline (or its absence) included.
//  * common prefix of lines is kept, then common suffix of the lines left;
//    between them Myers's greedy search, keeping on each diagonal the path
//    reaching furthest into the old text, deletion winning a tie with an
//    insertion (jsdiff takes the insertion), never moving past either
//    text's end, pruning no edge diagonal, following every run of equal
//    lines as far as it goes; the first path to reach both ends wins.
//  * patch: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I",
//    then per hunk "@ os ol ns nl" and one line per covered line
//    ("=" kept, "-" deleted, "+" inserted); each change run lists
//    deletions before insertions and shows up to 3 kept lines before and
//    after it; two runs at most 6 kept lines apart share a hunk. A line
//    ending its text with no newline is written with one and followed by
//    a line "%". Identical texts are the first line alone.
//
// Speed, versus the baseline:
//  * lines are hashed once to small integers (one shared Map), so the
//    Myers inner loop and every snake compare integers, not strings.
//  * Myers keeps its trace in typed arrays (one Int32Array per d, holding
//    the x reached after the snake on each diagonal), not in a linked
//    list of path objects allocated per diagonal per d. Backtracking the
//    trace with the same tie-break / validity rules reproduces the
//    baseline's script exactly.
//  * prefix/suffix trimming is done on the integer ids.
//  * the patch is built the same way as the baseline's, from the runs.
//  * no caching across cases: every run() call tokenizes, hashes and
//    searches from scratch (the rules forbid caching from one case to
//    the next). No I/O, no network, no Node APIs: pure ES module.

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const CONTEXT = 3;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  const last = parts.length - 1;
  let n = 0;
  for (let i = 0; i < last; i++) lines[n++] = parts[i] + '\n';
  if (parts[last] !== '') lines[n++] = parts[last];
  lines.length = n;
  return lines;
}

/**
 * The edit runs of the middle segment A[offA..offA+n) into B[offB..offB+m),
 * as [{kind, count}] in order, kind '=' | '-' | '+'. Exact Myers trace
 * version of the baseline's editRuns: same candidates, same tie-break,
 * same snake, same first-to-finish rule.
 */
function myersRuns(ai, offA, n, bi, offB, m) {
  // V for d = 0.
  let x = 0;
  while (x < n && x < m && ai[offA + x] === bi[offB + x]) x++;
  const traces = [new Int32Array([x])];
  let D = 0;
  if (x < n || x < m) {
    outer: for (let d = 1; d <= n + m; d++) {
      const prev = traces[d - 1];
      const cur = new Int32Array(d + 1);
      // The insertion predecessor at ki becomes the deletion predecessor at ki + 1.
      let prevX = -1;
      for (let ki = 0; ki <= d; ki++) {
        const k = ki * 2 - d;
        const delX = prevX >= 0 && prevX < n ? prevX + 1 : -1;
        prevX = ki < d ? prev[ki] : -1;
        const insX = prevX >= 0 && prevX - (k + 1) < m ? prevX : -1;
        // Equal candidates start the same snake. Backtracking chooses deletion.
        const xBefore = delX >= insX ? delX : insX;
        if (xBefore < 0) {
          cur[ki] = -1; // dead diagonal: no candidate
          continue;
        }
        let y = xBefore - k;
        let xx = xBefore;
        while (xx < n && y < m && ai[offA + xx] === bi[offB + y]) {
          xx++;
          y++;
        }
        cur[ki] = xx;
        if (xx >= n && y >= m) {
          D = d;
          traces.push(cur);
          break outer;
        }
      }
      traces.push(cur);
    }
  }

  // Backtrack the trace into single steps (reverse order), then reverse
  // and merge consecutive steps of the same kind into runs.
  // Each step is encoded as a small int in a flat array: 0 = keep, 1 = del, 2 = ins.
  const steps = [];
  let cx = n;
  let cy = m;
  for (let d = D; d > 0; d--) {
    const k = cx - cy;
    const ki = (k + d) >> 1;
    const prev = traces[d - 1];
    let delX = -1;
    let insX = -1;
    if (ki > 0) {
      const px = prev[ki - 1];
      if (px >= 0 && px < n) delX = px + 1;
    }
    if (ki < d) {
      const px = prev[ki];
      if (px >= 0) {
        const yPrev = px - (k + 1);
        if (yPrev < m) insX = px;
      }
    }
    let xBefore;
    let isDel;
    if (delX >= 0 && insX >= 0) {
      isDel = delX >= insX;
      xBefore = isDel ? delX : insX;
    } else if (delX >= 0) {
      isDel = true;
      xBefore = delX;
    } else {
      isDel = false;
      xBefore = insX;
    }
    const snake = cx - xBefore;
    if (snake > 0) steps.push(0, snake);
    steps.push(isDel ? 1 : 2, 1);
    if (isDel) {
      cx = xBefore - 1;
      cy = cx - (k - 1);
    } else {
      cx = xBefore;
      cy = cx - (k + 1);
    }
  }
  if (cx > 0) steps.push(0, cx);

  // steps holds (kind, count) pairs in reverse order. Reverse + merge.
  const runs = [];
  for (let i = steps.length - 2; i >= 0; i -= 2) {
    const kind = steps[i] === 0 ? KEEP : steps[i] === 1 ? DELETE : INSERT;
    const count = steps[i + 1];
    const last = runs.length ? runs[runs.length - 1] : null;
    if (last !== null && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // Hash lines to integers (shared map: equal strings get equal ids).
  const map = new Map();
  let nextId = 0;
  const ai = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = a[i];
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
    }
    ai[i] = id;
  }
  const bi = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const s = b[i];
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
    }
    bi[i] = id;
  }

  // Common prefix, then common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && ai[prefix] === bi[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && ai[n - 1 - suffix] === bi[m - 1 - suffix]) suffix++;

  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;
  let midRuns;
  if (midN === 0 && midM === 0) midRuns = [];
  else if (midN === 0) midRuns = [{ kind: INSERT, count: midM }];
  else if (midM === 0) midRuns = [{ kind: DELETE, count: midN }];
  else midRuns = myersRuns(ai, prefix, midN, bi, prefix, midM);

  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs.length ? runs[runs.length - 1] : null;
    if (last !== null && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, prefix);
  for (const r of midRuns) pushRun(r.kind, r.count);
  pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between
  // two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}

// Resumable CDCL nonogram solver. makeSolver(W, H, clues, opts) -> {step(propLimit): 1 solved | -1 none | 0 paused,
// grid(): Int8Array (1 filled, 2 empty), props}. Ladder encoding; MiniSat-style CDCL with a binary-clause fast path.

function encode(W, H, clues) {
  let nv = W * H;
  const T = 1e9, F = -1e9, cls = [];
  const add = (...ls) => {
    const c = [];
    for (const l of ls) { if (l === T) return; if (l !== F) c.push(l); }
    cls.push(c);
  };
  for (let l = 0; l < H + W; l++) {
    const row = l < H, len = row ? W : H, b = clues[l], k = b.length;
    const cell = (x) => (row ? l * W + x : x * W + (l - H)) + 1;
    if (k === 0) { for (let x = 0; x < len; x++) add(-cell(x)); continue; }
    const lo = [], hi = [], base = [];
    let s = 0;
    for (let j = 0; j < k; j++) { lo.push(s); s += b[j] + 1; }
    let e = len;
    for (let j = k - 1; j >= 0; j--) { e -= b[j]; hi[j] = e; e -= 1; }
    for (let j = 0; j < k; j++) { base.push(nv + 1 - lo[j]); nv += hi[j] - lo[j]; }
    const L = (j, p) => (j >= k ? F : p < lo[j] ? F : p >= hi[j] ? T : base[j] + p);
    const neg = (x) => (x === T ? F : x === F ? T : -x);
    for (let j = 0; j < k; j++) {
      for (let p = lo[j]; p < hi[j]; p++) add(neg(L(j, p)), L(j, p + 1));
      if (j + 1 < k) for (let q = lo[j + 1]; q <= hi[j + 1]; q++) add(neg(L(j + 1, q)), L(j, q - b[j] - 1));
    }
    for (let x = 0; x < len; x++) {
      const c = cell(x);
      add(-c, L(0, x));
      for (let j = 0; j < k; j++) {
        add(neg(L(j, x)), L(j, x - b[j]), c);
        add(-c, neg(L(j, x)), L(j + 1, x), neg(L(j, x - b[j])));
      }
    }
  }
  return { nv, cls };
}

function luby(y, x) {
  let size = 1, seq = 0;
  while (size < x + 1) { seq++; size = 2 * size + 1; }
  while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
  return Math.pow(y, seq);
}

function makeSolver(W, H, clues, { restartUnit = 100, decay = 0.95, phase = 1, reduceFirst = 2000, reduceInc = 300 } = {}) {
  const { nv, cls } = encode(W, H, clues);
  const NV = nv, NLIT = 2 * NV;
  let arena = new Int32Array(1 << 20), top = 0;
  const watches = Array.from({ length: NLIT }, () => []);
  const lv = new Int8Array(NLIT), level = new Int32Array(NV), reason = new Int32Array(NV).fill(-1);
  const trail = new Int32Array(NV);
  let tsz = 0, qhead = 0;
  const lim = [];
  const act = new Float64Array(NV), pol = new Uint8Array(NV).fill(phase), seen = new Uint8Array(NV);
  const heap = new Int32Array(NV), hpos = new Int32Array(NV).fill(-1);
  let hs = 0, inc = 1, conflicts = 0, props = 0, status = 0;
  const up = (i) => {
    const v = heap[i], a = act[v];
    while (i > 0) { const p = (i - 1) >> 1; if (act[heap[p]] >= a) break; heap[i] = heap[p]; hpos[heap[i]] = i; i = p; }
    heap[i] = v; hpos[v] = i;
  };
  const down = (i) => {
    const v = heap[i], a = act[v];
    for (;;) {
      let c = 2 * i + 1;
      if (c >= hs) break;
      if (c + 1 < hs && act[heap[c + 1]] > act[heap[c]]) c++;
      if (act[heap[c]] <= a) break;
      heap[i] = heap[c]; hpos[heap[i]] = i; i = c;
    }
    heap[i] = v; hpos[v] = i;
  };
  const insert = (v) => { if (hpos[v] < 0) { heap[hs] = v; hpos[v] = hs; up(hs++); } };
  const pop = () => { const v = heap[0]; hpos[v] = -1; hs--; if (hs > 0) { heap[0] = heap[hs]; hpos[heap[0]] = 0; down(0); } return v; };
  const bump = (v) => {
    if ((act[v] += inc) > 1e100) { for (let i = 0; i < NV; i++) act[i] *= 1e-100; inc *= 1e-100; }
    if (hpos[v] >= 0) up(hpos[v]);
  };
  const enqueue = (l, from) => { lv[l] = 1; lv[l ^ 1] = -1; const v = l >> 1; level[v] = lim.length; reason[v] = from; trail[tsz++] = l; };
  const alloc = (lits, meta) => {
    const n = lits.length;
    if (top + n + 2 > arena.length) { const a = new Int32Array(arena.length * 2); a.set(arena); arena = a; }
    const ref = top;
    arena[ref] = n; arena[ref + 1] = meta;
    for (let i = 0; i < n; i++) arena[ref + 2 + i] = lits[i];
    top += n + 2;
    const w = n === 2 ? ~ref : ref;
    watches[lits[0] ^ 1].push(w, lits[1]);
    watches[lits[1] ^ 1].push(w, lits[0]);
    return ref;
  };
  function propagate() {
    while (qhead < tsz) {
      const p = trail[qhead++], ws = watches[p], fl = p ^ 1, n = ws.length;
      props++;
      let i = 0, j = 0;
      while (i < n) {
        const ref = ws[i], blk = ws[i + 1];
        i += 2;
        if (lv[blk] === 1) { ws[j++] = ref; ws[j++] = blk; continue; }
        if (ref < 0) {
          const r = ~ref;
          ws[j++] = ref; ws[j++] = blk;
          if (lv[blk] === -1) {
            while (i < n) ws[j++] = ws[i++];
            ws.length = j; qhead = tsz;
            return r;
          }
          if (arena[r + 2] !== blk) { arena[r + 3] = arena[r + 2]; arena[r + 2] = blk; }
          enqueue(blk, r);
          continue;
        }
        if (arena[ref + 1] & 2) continue;
        const b = ref + 2;
        if (arena[b] === fl) { arena[b] = arena[b + 1]; arena[b + 1] = fl; }
        const first = arena[b];
        if (first !== blk && lv[first] === 1) { ws[j++] = ref; ws[j++] = first; continue; }
        const sz = arena[ref];
        let k = 2;
        for (; k < sz; k++) {
          const l = arena[b + k];
          if (lv[l] !== -1) { arena[b + 1] = l; arena[b + k] = fl; watches[l ^ 1].push(ref, first); break; }
        }
        if (k < sz) continue;
        ws[j++] = ref; ws[j++] = first;
        if (lv[first] === -1) {
          while (i < n) ws[j++] = ws[i++];
          ws.length = j; qhead = tsz;
          return ref;
        }
        enqueue(first, ref);
      }
      ws.length = j;
    }
    return -1;
  }
  const out = [], clear = [], lvSeen = new Int32Array(NV + 1);
  let lvStamp = 0;
  function analyze(confl) {
    out.length = 1; clear.length = 0;
    const dl = lim.length;
    let pathC = 0, p = -1, idx = tsz - 1;
    do {
      const sz = arena[confl], b = confl + 2;
      for (let k = p === -1 ? 0 : 1; k < sz; k++) {
        const q = arena[b + k], v = q >> 1;
        if (!seen[v] && level[v] > 0) {
          bump(v); seen[v] = 1; clear.push(v);
          if (level[v] >= dl) pathC++; else out.push(q);
        }
      }
      while (!seen[trail[idx--] >> 1]);
      p = trail[idx + 1];
      confl = reason[p >> 1];
      seen[p >> 1] = 0;
      pathC--;
    } while (pathC > 0);
    out[0] = p ^ 1;
    let j = 1;
    for (let i = 1; i < out.length; i++) {
      const r = reason[out[i] >> 1];
      if (r < 0) { out[j++] = out[i]; continue; }
      const sz = arena[r];
      for (let k = 1; k < sz; k++) { const u = arena[r + 2 + k] >> 1; if (!seen[u] && level[u] > 0) { out[j++] = out[i]; break; } }
    }
    out.length = j;
    for (const v of clear) seen[v] = 0;
    let bt = 0;
    if (j > 1) {
      let mi = 1;
      for (let i = 2; i < j; i++) if (level[out[i] >> 1] > level[out[mi] >> 1]) mi = i;
      const t = out[1]; out[1] = out[mi]; out[mi] = t;
      bt = level[out[1] >> 1];
    }
    lvStamp++;
    let lbd = 0;
    for (let i = 0; i < j; i++) { const l = level[out[i] >> 1]; if (lvSeen[l] !== lvStamp) { lvSeen[l] = lvStamp; lbd++; } }
    return [bt, lbd];
  }
  function cancelUntil(lvl) {
    if (lim.length <= lvl) return;
    for (let c = tsz - 1; c >= lim[lvl]; c--) {
      const l = trail[c], v = l >> 1;
      lv[l] = 0; lv[l ^ 1] = 0; reason[v] = -1; pol[v] = l & 1;
      insert(v);
    }
    tsz = qhead = lim[lvl];
    lim.length = lvl;
  }
  let learnts = [];
  // At level 0 only: drops the worse half of the learnt clauses (by LBD, then length) and every clause satisfied at
  // level 0, then copies the live clauses into a fresh arena and rebuilds the watch lists. Level-0 reasons are never
  // read (analyze skips level 0), so they are cleared and lock nothing.
  function reduceDB() {
    reason.fill(-1);
    const cand = learnts.filter((r) => (arena[r + 1] >> 2) > 2);
    cand.sort((a, b) => (arena[b + 1] >> 2) - (arena[a + 1] >> 2) || arena[b] - arena[a]);
    for (let i = 0; i < cand.length >> 1; i++) arena[cand[i] + 1] |= 2;
    let live = 0;
    for (let ref = 0; ref < top; ref += arena[ref] + 2) {
      if (arena[ref + 1] & 2) continue;
      for (let k = 0; k < arena[ref]; k++) if (lv[arena[ref + 2 + k]] === 1) { arena[ref + 1] |= 2; break; }
      if (!(arena[ref + 1] & 2)) live += arena[ref] + 2;
    }
    const old = arena, oldTop = top;
    arena = new Int32Array(Math.max(1 << 16, live + (live >> 1)));
    top = 0;
    learnts = [];
    for (const w of watches) w.length = 0;
    for (let ref = 0; ref < oldTop; ref += old[ref] + 2) {
      if (old[ref + 1] & 2) continue;
      const n = old[ref], nr = top;
      arena.set(old.subarray(ref, ref + n + 2), nr);
      top += n + 2;
      const w = n === 2 ? ~nr : nr;
      watches[arena[nr + 2] ^ 1].push(w, arena[nr + 3]);
      watches[arena[nr + 3] ^ 1].push(w, arena[nr + 2]);
      if (old[ref + 1] & 1) learnts.push(nr);
    }
  }
  const units = [];
  for (const c of cls) {
    const lits = c.map((x) => (x > 0 ? 2 * (x - 1) : 2 * (-x - 1) + 1));
    if (lits.length === 0) status = -1;
    else if (lits.length === 1) units.push(lits[0]);
    else alloc(lits, 0);
  }
  for (let v = 0; v < NV; v++) insert(v);
  for (const u of units) { if (lv[u] === -1) status = -1; else if (lv[u] === 0) enqueue(u, -1); }
  let lubyIdx = 0, restartAt = luby(2, 0) * restartUnit, since = 0, nextReduce = reduceFirst, nReduce = 0;
  function step(propLimit) {
    while (status === 0) {
      const confl = propagate();
      if (confl >= 0) {
        conflicts++; since++;
        if (lim.length === 0) { status = -1; break; }
        const [bt, lbd] = analyze(confl);
        cancelUntil(bt);
        if (out.length === 1) enqueue(out[0], -1);
        else { const ref = alloc(out, (lbd << 2) | 1); learnts.push(ref); enqueue(out[0], ref); }
        inc /= decay;
      } else {
        if (props >= propLimit) return 0;
        if (since >= restartAt) {
          cancelUntil(0); since = 0; restartAt = luby(2, ++lubyIdx) * restartUnit;
          if (conflicts >= nextReduce) { nextReduce += reduceFirst + reduceInc * ++nReduce; reduceDB(); }
        }
        let v = -1;
        while (hs > 0) { const x = pop(); if (lv[2 * x] === 0) { v = x; break; } }
        if (v < 0) { status = 1; break; }
        lim.push(tsz);
        enqueue(2 * v + pol[v], -1);
      }
    }
    return status;
  }
  const grid = () => { const g = new Int8Array(W * H); for (let c = 0; c < W * H; c++) g[c] = lv[2 * c] === 1 ? 1 : 2; return g; };
  return { step, grid, get props() { return props; }, get conflicts() { return conflicts; } };
}


// Driver: every puzzle gets an answer file first, then all unsolved puzzles share one propagation budget round-robin,
// each round's slice doubling, so the easy ones finish first. Work-based, never the clock: two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = 8e7;
const P = readdirSync(I).sort().map((id) => {
  const t = readFileSync(`${I}/${id}/puzzle.txt`, 'utf8').trim().split('\n');
  const [W, H] = t[0].split(' ').map(Number);
  return { id, W, H, clues: t.slice(1, 1 + H + W).map((l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number))) };
});
const write = (p, g) => {
  let s = '';
  for (let y = 0; y < p.H; y++) { for (let x = 0; x < p.W; x++) s += g && g[y * p.W + x] === 1 ? '#' : '.'; s += '\n'; }
  mkdirSync(`${O}/${p.id}`, { recursive: true });
  writeFileSync(`${O}/${p.id}/solution.txt`, s);
};
for (const p of P) write(p, null);
let live = P.map((p) => ((p.s = makeSolver(p.W, p.H, p.clues)), p));
let spent = 0, slice = 1e6;
while (live.length && spent < TOTAL) {
  for (const p of live) {
    const give = Math.min(slice, (TOTAL - spent) / live.length), before = p.s.props;
    if (give <= 0) break;
    const r = p.s.step(before + give);
    spent += p.s.props - before;
    if (r) { p.done = 1; if (r > 0) write(p, p.s.grid()); }
  }
  live = live.filter((p) => !p.done);
  slice *= 2;
}

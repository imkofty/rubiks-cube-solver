// rubiks-cube-solver-01 — clean-room solver, v1
// Herbert Kociemba's two-phase algorithm, implemented from the published
// description of the algorithm (coordinates, move tables, pruning tables,
// iterative-deepening search). Written from scratch for this entry; no code
// copied from any existing solver. The algorithm itself is public knowledge
// (Kociemba, "The Two-Phase Algorithm"); the tables are generated at run
// time from the cube's geometry, never shipped or read from anywhere else.
//
// Design (anytime, deterministic — budget by WORK, never by clock):
//   - phase 1: iterative deepening to the subgroup <U,D,R2,F2,L2,B2>
//   - phase 2: inside the moves left, to solved
//   - first solution (<=22 moves) is kept, then the search goes on for
//     shorter ones until the node budget for this cube is spent
//   - each cube is attempted twice: forward and inverse (the inverse cube
//     searches a different tree; its solution inverts back), best wins
//   - every emitted solution is verified by replay before it is written
//
// Determinism: fixed node budgets, fixed move order, no clock, no
// Math.random, no environment reads. Two executions write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ cubie model
// Faces: 0=U 1=R 2=F 3=D 4=L 5=B. Move m = face*3 + power (0 quarter,
// 1 half, 2 counter-quarter). Corners URF UFL ULB UBR DFR DLF DBL DRB;
// edges UR UF UL UB DR DF DL DB FR FL BL BR.
export const FACES = 'URFDLB';

// The six face turns as cubie permutations + orientation deltas. These are
// the geometry of the cube itself: a U turn cycles the four U corners and
// the four U edges, an R turn twists the R-face corners, and so on.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() { return new Cube(this); }
  cornerMultiply(m) {
    const cp = new Array(8), co = new Array(8);
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = this.cp[from]; co[to] = (this.co[from] + m.co[to]) % 3; }
    this.cp = cp; this.co = co; return this;
  }
  edgeMultiply(m) {
    const ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = this.ep[from]; eo[to] = (this.eo[from] + m.eo[to]) % 2; }
    this.ep = ep; this.eo = eo; return this;
  }
  turn(m) {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }
  apply(moves) { for (const m of moves) this.turn(m); return this; }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
}

const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = new Cube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
function parseMoves(text) {
  const out = [];
  for (const tok of text.split(/\s+/)) {
    if (tok === '') continue;
    const m = /^([URFDLB])([2']?)$/.exec(tok);
    if (m === null) return null;
    out.push(FACES.indexOf(m[1]) * 3 + (m[2] === '' ? 0 : m[2] === '2' ? 1 : 2));
  }
  return out;
}
// Invert a move sequence: reverse order, invert each move (quarter <-> counter, half stays).
const invertMove = (m) => (m % 3 === 1 ? m : m + (m % 3 === 0 ? 2 : -2));
function invertMoves(moves) { const out = new Array(moves.length); for (let i = 0; i < moves.length; i++) out[i] = invertMove(moves[moves.length - 1 - i]); return out; }
// The inverse cube state: undoing the cube's own permutation.
function invertCube(c) {
  const inv = new Cube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}

// ------------------------------------------------------------------ coordinates
// Kociemba's coordinates: twist (corner orientation, base 3 over the first
// 7 corners), flip (edge orientation, base 2 over the first 11 edges), and
// permutation indices. A permutation index of the cubies start..end among
// their slots splits into a combination part (which slots hold them,
// binomial-coded) and a Lehmer part (their order, factorial-coded).
const Cnk = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const factorial = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotateLeft = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotateRight = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

// Encode/decode a partial permutation. `perm` is the full cp (8) or ep (12)
// array; tracked cubies are start..end. Positions outside the tracked set
// may hold -1 ("don't care") and are ignored.
function permIndexGet(perm, corners, start, end, fromEnd) {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const our = new Array(maxOur + 1).fill(-1);
  let a = 0, x = 0;
  if (fromEnd) {
    for (let j = maxAll; j >= 0; j--) {
      if (start <= perm[j] && perm[j] <= end) { a += Cnk(maxAll - j, x + 1); our[maxOur - x] = perm[j]; x++; }
    }
  } else {
    for (let j = 0; j <= maxAll; j++) {
      if (start <= perm[j] && perm[j] <= end) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; }
    }
  }
  let b = 0;
  for (let j = maxOur; j >= 0; j--) {
    let k = 0;
    while (our[j] !== start + j) { rotateLeft(our, 0, j); k++; }
    b = (j + 1) * b + k;
  }
  return a * maxB + b;
}
function permIndexSet(perm, corners, start, end, fromEnd, index) {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const our = new Array(maxOur + 1);
  for (let i = 0; i <= maxOur; i++) our[i] = i + start;
  let b = index % maxB;
  let a = (index / maxB) | 0;
  for (let i = 0; i <= maxAll; i++) perm[i] = -1;
  for (let j = 1; j <= maxOur; j++) {
    let k = b % (j + 1);
    b = (b / (j + 1)) | 0;
    while (k > 0) { rotateRight(our, 0, j); k--; }
  }
  let x = maxOur;
  if (fromEnd) {
    for (let j = 0; j <= maxAll; j++) {
      const c = Cnk(maxAll - j, x + 1);
      if (a - c >= 0) { perm[j] = our[maxOur - x]; a -= c; x--; }
    }
  } else {
    for (let j = maxAll; j >= 0; j--) {
      const c = Cnk(j, x + 1);
      if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; }
    }
  }
}
const twistGet = (c) => { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + c.co[i]; return v; };
const twistSet = (c, twist) => {
  let parity = 0;
  for (let i = 6; i >= 0; i--) { const o = twist % 3; twist = (twist / 3) | 0; c.co[i] = o; parity += o; }
  c.co[7] = (3 - (parity % 3)) % 3;
};
const flipGet = (c) => { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + c.eo[i]; return v; };
const flipSet = (c, flip) => {
  let parity = 0;
  for (let i = 10; i >= 0; i--) { const o = flip % 2; flip = (flip / 2) | 0; c.eo[i] = o; parity += o; }
  c.eo[11] = (2 - (parity % 2)) % 2;
};
const cornerParity = (c) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
};

// ------------------------------------------------------------------ tables
const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE1 = 495, N_SLICE2 = 24;
const N_URFtoDLF = 20160, N_URtoDF = 20160, N_URtoUL = 1320, N_UBtoDF = 1320;
// A quarter turn flips corner parity; a half turn does not.
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
// Phase 2 moves: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// Moves allowed after a move of face f: no face twice running, opposite
// faces only in the order U D, R L, F B (face f may not follow f, and the
// second of an opposite pair may not follow the first in reverse order).
function nextMoves(last, phase2) {
  const out = [];
  if (!phase2) {
    for (let face = 0; face < 6; face++) {
      if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
    }
  } else {
    for (const m of MOVES2) {
      const face = (m / 3) | 0;
      if (last === 6 || (face !== last && face !== last - 3)) out.push(m);
    }
  }
  return out;
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => Int8Array.from(nextMoves(last, false)));
const NEXT2 = Array.from({ length: 7 }, (_, last) => Int8Array.from(nextMoves(last, true)));

const T = {};
function buildMoveTable(kind, size) {
  // kind: 'twist' | 'flip' | 'FRtoBR' | 'URFtoDLF' | 'URtoDF' | 'URtoUL' | 'UBtoDF'
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  for (let i = 0; i < size; i++) {
    if (kind === 'twist') twistSet(cube, i);
    else if (kind === 'flip') flipSet(cube, i);
    else if (kind === 'FRtoBR') permIndexSet(cube.ep, false, 8, 11, true, i);
    else if (kind === 'URFtoDLF') permIndexSet(cube.cp, true, 0, 5, false, i);
    else if (kind === 'URtoDF') permIndexSet(cube.ep, false, 0, 5, false, i);
    else if (kind === 'URtoUL') permIndexSet(cube.ep, false, 0, 2, false, i);
    else if (kind === 'UBtoDF') permIndexSet(cube.ep, false, 3, 5, false, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        cube.turn(j * 3); // quarter turn, applied (k+1) times cumulatively below
        if (kind === 'twist') table[i * 18 + j * 3 + k] = twistGet(cube);
        else if (kind === 'flip') table[i * 18 + j * 3 + k] = flipGet(cube);
        else if (kind === 'FRtoBR') table[i * 18 + j * 3 + k] = permIndexGet(cube.ep, false, 8, 11, true);
        else if (kind === 'URFtoDLF') table[i * 18 + j * 3 + k] = permIndexGet(cube.cp, true, 0, 5, false);
        else if (kind === 'URtoDF') table[i * 18 + j * 3 + k] = permIndexGet(cube.ep, false, 0, 5, false);
        else if (kind === 'URtoUL') table[i * 18 + j * 3 + k] = permIndexGet(cube.ep, false, 0, 2, false);
        else if (kind === 'UBtoDF') table[i * 18 + j * 3 + k] = permIndexGet(cube.ep, false, 3, 5, false);
      }
      cube.turn(j * 3); // fourth quarter turn: back to the pre-face state
    }
  }
  return table;
}
function buildPruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (let k = 0; k < moves.length; k++) {
        const j = next(i, moves[k]);
        if (table[j] === 255) { table[j] = depth + 1; done++; }
      }
    }
  }
  return table;
}
let tablesReady = false;
function initTables() {
  if (tablesReady) return;
  T.twist = buildMoveTable('twist', N_TWIST);
  T.flip = buildMoveTable('flip', N_FLIP);
  T.FRtoBR = buildMoveTable('FRtoBR', N_FRtoBR);
  T.URFtoDLF = buildMoveTable('URFtoDLF', N_URFtoDLF);
  T.URtoDF = buildMoveTable('URtoDF', N_URtoDF);
  T.URtoUL = buildMoveTable('URtoUL', N_URtoUL);
  T.UBtoDF = buildMoveTable('UBtoDF', N_UBtoDF);
  // merge[URtoUL * 336 + UBtoDF] = URtoDF, or -1 when the two disagree.
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      permIndexSet(a.ep, false, 0, 2, false, x);
      permIndexSet(b.ep, false, 3, 5, false, y);
      let bad = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { bad = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = bad ? -1 : permIndexGet(b.ep, false, 0, 5, false);
    }
  }
  const all18 = Array.from({ length: 18 }, (_, m) => m);
  T.sliceFlip = buildPruningTable(N_SLICE1 * N_FLIP, all18, (i, m) => {
    const slice = i % N_SLICE1, flip = (i / N_SLICE1) | 0;
    return T.flip[flip * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceTwist = buildPruningTable(N_SLICE1 * N_TWIST, all18, (i, m) => {
    const slice = i % N_SLICE1, twist = (i / N_SLICE1) | 0;
    return T.twist[twist * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = buildPruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = buildPruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  tablesReady = true;
}

// ------------------------------------------------------------------ the search
// Two-phase search. Phase 1 reaches the subgroup by iterative deepening;
// for each phase-1 path, phase 2 finishes inside the moves left. The first
// solution found is kept; the search then goes on for shorter ones until the
// node budget (counted from the first solution on) is spent. {moves, nodes}
// with moves null when nothing fits maxLength.
function solve(cube, { maxLength = 22, budget = 20000000, order = false } = {}) {
  initTables();
  const flip0 = flipGet(cube);
  const twist0 = twistGet(cube);
  const frtobr0 = permIndexGet(cube.ep, false, 8, 11, true);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = permIndexGet(cube.cp, true, 0, 5, false);
  const urtoul0 = permIndexGet(cube.ep, false, 0, 2, false);
  const ubtodf0 = permIndexGet(cube.ep, false, 3, 5, false);

  const path = new Int8Array(64);
  let best = null, bestLen = maxLength + 1;
  let spent = 0, spentAtFirst = 0, firstFound = false, stop = false;

  const dist1 = (flip, twist, slice) => Math.max(T.sliceFlip[N_SLICE1 * flip + slice], T.sliceTwist[N_SLICE1 * twist + slice]);
  const dist2 = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity]);

  // Candidate moves, optionally ordered by the resulting heuristic distance
  // (most promising first) so short solutions are found earlier and bestLen
  // tightens sooner. Tie-break by the fixed move order: deterministic.
  function cand1(last, flip, twist, slice) {
    const base = NEXT1[last];
    if (!order) return base;
    const scored = new Array(base.length);
    for (let k = 0; k < base.length; k++) {
      const m = base[k];
      const nf = T.flip[flip * 18 + m], nt = T.twist[twist * 18 + m];
      const ns = (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0;
      scored[k] = [Math.max(T.sliceFlip[N_SLICE1 * nf + ns], T.sliceTwist[N_SLICE1 * nt + ns]), k, m];
    }
    scored.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    const out = new Int8Array(base.length);
    for (let k = 0; k < base.length; k++) out[k] = scored[k][2];
    return out;
  }
  function cand2(last, urtodf, urftodlf, frtobr, parity) {
    const base = NEXT2[last];
    if (!order) return base;
    const scored = new Array(base.length);
    for (let k = 0; k < base.length; k++) {
      const m = base[k];
      const d = Math.max(
        T.sliceURtoDFParity[(N_SLICE2 * T.URtoDF[urtodf * 18 + m] + T.FRtoBR[frtobr * 18 + m]) * 2 + PARITY_MOVE[parity][m]],
        T.sliceURFtoDLFParity[(N_SLICE2 * T.URFtoDLF[urftodlf * 18 + m] + T.FRtoBR[frtobr * 18 + m]) * 2 + PARITY_MOVE[parity][m]],
      );
      scored[k] = [d, k, m];
    }
    scored.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    const out = new Int8Array(base.length);
    for (let k = 0; k < base.length; k++) out[k] = scored[k][2];
    return out;
  }

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent - spentAtFirst > budget && firstFound) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = cand2(last, urtodf, urftodlf, frtobr, parity);
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m], T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0, frtobr = frtobr0, parity = parity0;
    let urtoul = urtoul0, ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (!firstFound) { firstFound = true; spentAtFirst = spent; }
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent - spentAtFirst > budget && firstFound) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = cand1(last, flip, twist, slice);
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent };
}

// ------------------------------------------------------------------ driver
// Per-cube work budget (nodes), split evenly over 6 attempts: 3 orientations
// (identity, x-rotation, y-rotation) x forward/inverse cube. Measured
// ~20M nodes/s on one CPU, so 60M nodes a cube is ~3 s a cube and a 10-cube
// set is ~31 s of the 60 s wall. Orientation diversity (not bigger budgets)
// is what shortens solutions: 60M/6 attempts scores 721,246 on practice vs
// 696,556 for 100M/2 attempts, and 80M/100M add nothing over 60M.
const NODES_PER_CUBE = 60000000;
const ORIENTS = ['id', 'x', 'y'];

// --- whole-cube re-orientation (clean-room geometry, same as the bench) ---
// A facelet at (face,row,col) sits at 3-D position p with outward normal n.
// Rotating the cube permutes facelets; relabelling colours by the same face
// map keeps centres matched to faces, so the result is a valid facelet
// string for the same cube in a renamed frame. Solving the relabelled cube
// with moves M, then renaming M's faces back, solves the original cube.
const _FACES = 'URFDLB';
function posOf(face, r, c) {
  switch (face) {
    case 0: return { p: [c - 1, 1, r - 1], n: [0, 1, 0] };
    case 1: return { p: [1, 1 - r, 1 - c], n: [1, 0, 0] };
    case 2: return { p: [c - 1, 1 - r, 1], n: [0, 0, 1] };
    case 3: return { p: [c - 1, -1, 1 - r], n: [0, -1, 0] };
    case 4: return { p: [-1, 1 - r, c - 1], n: [-1, 0, 0] };
    case 5: return { p: [1 - c, 1 - r, -1], n: [0, 0, -1] };
  }
}
const _keyOf = (p, n) => p.join(',') + '|' + n.join(',');
const _lookup = new Map();
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  const { p, n } = posOf(f, r, c);
  _lookup.set(_keyOf(p, n), f * 9 + r * 3 + c);
}
function _makePerm(rot) {
  const perm = new Array(54);
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const { p, n } = posOf(f, r, c);
    perm[f * 9 + r * 3 + c] = _lookup.get(_keyOf(rot(p), rot(n)));
  }
  return perm;
}
const _rotX = ([x, y, z]) => [x, -z, y];
const _rotY = ([x, y, z]) => [z, y, -x];
const _PERMS = { id: [...Array(54).keys()], x: _makePerm(_rotX), y: _makePerm(_rotY) };
// FACE_MAP[orient]: original face -> rotated face (colour relabel).
// FACE_BACK[orient]: rotated face -> original face (move rename back).
const _FACE_MAP = {
  id: [0, 1, 2, 3, 4, 5],
  x: [2, 1, 3, 5, 4, 0],
  y: [0, 5, 1, 3, 2, 4],
};
const _FACE_BACK = {
  id: [0, 1, 2, 3, 4, 5],
  x: [5, 1, 0, 2, 4, 3],
  y: [0, 2, 4, 3, 5, 1],
};
function _rotateStateStr(s, orient) {
  const perm = _PERMS[orient];
  const rotated = new Array(54);
  for (let i = 0; i < 54; i++) rotated[perm[i]] = s[i];
  const fm = _FACE_MAP[orient];
  return [...rotated].map((ch) => _FACES[fm[_FACES.indexOf(ch)]]).join('');
}
function _mapMovesBack(moves, orient) {
  const fb = _FACE_BACK[orient];
  return moves.map((m) => fb[(m / 3) | 0] * 3 + (m % 3));
}

function solveOne(cube) {
  const facelets = toFacelets(cube);
  const perAttempt = (NODES_PER_CUBE / 6) | 0;
  let best = null;
  for (const o of ORIENTS) {
    const rs = o === 'id' ? facelets : _rotateStateStr(facelets, o);
    const rc = fromFacelets(rs);
    const fwd = solve(rc, { budget: perAttempt });
    if (fwd.moves) {
      const cand = _mapMovesBack(fwd.moves, o);
      if (!best || cand.length < best.length) best = cand;
    }
    const inv = solve(invertCube(rc), { budget: perAttempt });
    if (inv.moves) {
      const cand = _mapMovesBack(invertMoves(inv.moves), o);
      if (!best || cand.length < best.length) best = cand;
    }
  }
  return best;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  for (const id of readdirSync(I).sort()) {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    let moves = solveOne(cube);
    if (!moves) {
      // Safety net: a longer cap with a fresh budget (should not happen).
      const retry = solve(cube, { maxLength: 26, budget: 100000000 });
      moves = retry.moves;
    }
    if (!moves) throw new Error(`${id}: no solution found`);
    // Verify by replay before writing anything.
    const check = cube.clone().apply(moves);
    if (!check.isSolved()) throw new Error(`${id}: solution does not solve the cube`);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

export { Cube, fromFacelets, toFacelets, parseMoves, moveName, invertCube, invertMoves, solve, initTables, permIndexGet, permIndexSet, twistGet, twistSet, flipGet, flipSet, cornerParity };

import { pathToFileURL } from 'node:url';
if (import.meta.url === pathToFileURL(process.argv[1]).href) main();

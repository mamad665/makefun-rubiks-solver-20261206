// Rubik's Cube solver for make.fun rubiks-cube-solver-01 (run 20261206).
//
// Strategy: Kociemba two-phase search pushed well past the first solution.
// For every cube we search several views of it (three whole-cube rotations,
// each also inverted) and, in every view, run an iterative-deepening search
// over the total move count: phase 1 (into the <U,D,R2,L2,F2,B2> subgroup)
// is enumerated by depth-first search with exact pruning tables, and every
// phase-1 arrival is finished with an optimal phase-2 search. A fixed,
// deterministic node budget is shared by the whole set: every cube first
// gets a valid solution, then the remaining nodes are spent shortening the
// longest solutions. No clock and no randomness anywhere, so two runs write
// byte-identical answers.
//
// The search normally runs in the compiled WebAssembly core (solver.c ->
// solver.wasm) for speed; this file carries the identical search in
// TypeScript as a verified fallback. All lookup tables are generated at
// startup from the cubie move definitions below, which keeps the
// repository tiny.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { brotliDecompressSync } from 'node:zlib';

// ---------------------------------------------------------------------------
// Cubie model. Corners: URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edges: UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// A move is face * 3 + power, faces U R F D L B, power 0 = quarter turn
// clockwise, 1 = half turn, 2 = counter-clockwise quarter turn.
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

// The six clockwise quarter turns as cubie permutations with orientation
// deltas: applying move m sends cubie at position m.cp[i] to position i.
const BASIC = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

function identityCube(): Cubie {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

function cloneCube(c: Cubie): Cubie {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

// c := c * m (apply move cube m after c).
function multiplyInto(c: Cubie, m: Cubie): void {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const f = m.cp[i]; cp[i] = c.cp[f]; co[i] = (c.co[f] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = m.ep[i]; ep[i] = c.ep[f]; eo[i] = (c.eo[f] + m.eo[i]) & 1; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}

// The 18 moves as cubie cubes, built by composing the quarter turns.
const MOVES: Cubie[] = [];
for (let face = 0; face < 6; face++) {
  let cur = identityCube();
  for (let power = 0; power < 3; power++) {
    multiplyInto(cur, BASIC[face] as Cubie);
    MOVES.push(cloneCube(cur));
  }
}

function applyMove(c: Cubie, move: number): void {
  multiplyInto(c, MOVES[move]);
}

function applyMoves(c: Cubie, moves: number[]): void {
  for (const m of moves) applyMove(c, m);
}

function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function invertCube(c: Cubie): Cubie {
  const inv = identityCube();
  for (let i = 0; i < 8; i++) inv.cp[c.cp[i]] = i;
  for (let i = 0; i < 8; i++) inv.co[i] = (3 - c.co[inv.cp[i]] % 3) % 3;
  for (let i = 0; i < 12; i++) inv.ep[c.ep[i]] = i;
  for (let i = 0; i < 12; i++) inv.eo[i] = c.eo[inv.ep[i]];
  return inv;
}

function invertMoves(moves: number[]): number[] {
  const out: number[] = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    out.push(((m / 3) | 0) * 3 + (2 - (m % 3)));
  }
  return out;
}

function moveName(m: number): string {
  return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
}

// Merge adjacent turns of one face (and drop cancellations). The search
// already avoids these inside each phase; this cleans the phase boundary.
function simplify(moves: number[]): number[] {
  const out: number[] = [];
  for (const m of moves) {
    const face = (m / 3) | 0, q = (m % 3) + 1; // quarter-turn units 1..3
    const last = out[out.length - 1];
    if (last !== undefined && ((last / 3) | 0) === face) {
      const sum = ((last % 3) + 1 + q) % 4;
      out.pop();
      if (sum !== 0) out.push(face * 3 + (sum - 1));
    } else {
      out.push(m);
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Facelet string <-> cubie. Facelets are Kociemba's order: faces U R F D L B,
// nine each, row by row as seen from outside (U up for the side faces).
// ---------------------------------------------------------------------------

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseFacelets(s: string): Cubie | null {
  if (s.length !== 54) return null;
  const cube = identityCube();
  const usedC = new Array(8).fill(false);
  for (let i = 0; i < 8; i++) {
    const f = CORNER_FACELET[i];
    const cols = [s[f[0]], s[f[1]], s[f[2]]];
    let found = -1;
    for (let j = 0; j < 8; j++) {
      if (usedC[j]) continue;
      const cc = CORNER_COLORS[j];
      if (cols.includes(cc[0]) && cols.includes(cc[1]) && cols.includes(cc[2])) { found = j; break; }
    }
    if (found < 0) return null;
    usedC[found] = true;
    cube.cp[i] = found;
    // Orientation: where the U/D colour of this cubie sits in the triple.
    let ori = 0;
    for (let k = 0; k < 3; k++) if (cols[k] === 'U' || cols[k] === 'D') ori = k;
    cube.co[i] = ori;
  }
  const usedE = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) {
    const f = EDGE_FACELET[i];
    const a = s[f[0]], b = s[f[1]];
    let found = -1;
    for (let j = 0; j < 12; j++) {
      if (usedE[j]) continue;
      const ec = EDGE_COLORS[j];
      if ((ec[0] === a && ec[1] === b) || (ec[0] === b && ec[1] === a)) { found = j; break; }
    }
    if (found < 0) return null;
    usedE[found] = true;
    cube.ep[i] = found;
    cube.eo[i] = EDGE_COLORS[found][0] === a ? 0 : 1;
  }
  return cube;
}

function toFacelets(c: Cubie): string {
  const out = new Array(54).fill('?');
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLORS[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLORS[c.ep[i]][n];
  return out.join('');
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, built from 3D facelet geometry. Rotating the cube
// lets the same UD-axis two-phase search attack the RL and FB axes too.
// ---------------------------------------------------------------------------

function faceletGeom(face: number, r: number, c: number): { p: number[]; n: number[] } {
  switch (face) {
    case 0: return { p: [c - 1, 1, r - 1], n: [0, 1, 0] };   // U, F at the bottom of the picture
    case 3: return { p: [c - 1, -1, 1 - r], n: [0, -1, 0] }; // D, F at the top
    case 2: return { p: [c - 1, 1 - r, 1], n: [0, 0, 1] };   // F
    case 5: return { p: [1 - c, 1 - r, -1], n: [0, 0, -1] }; // B
    case 1: return { p: [1, 1 - r, 1 - c], n: [1, 0, 0] };   // R
    default: return { p: [-1, 1 - r, c - 1], n: [-1, 0, 0] }; // L
  }
}

function buildRotation(rot: (v: number[]) => number[]): { perm: number[]; faceBack: number[] } {
  const indexOf = new Map<string, number>();
  for (let face = 0; face < 6; face++)
    for (let r = 0; r < 3; r++)
      for (let c = 0; c < 3; c++) {
        const g = faceletGeom(face, r, c);
        indexOf.set(g.p.join(',') + '|' + g.n.join(','), face * 9 + r * 3 + c);
      }
  const perm = new Array(54);
  for (let face = 0; face < 6; face++)
    for (let r = 0; r < 3; r++)
      for (let c = 0; c < 3; c++) {
        const g = faceletGeom(face, r, c);
        perm[face * 9 + r * 3 + c] = indexOf.get(rot(g.p).join(',') + '|' + rot(g.n).join(','))!;
      }
  // faceBack[f'] = original face that a turn of face f' in the rotated
  // frame corresponds to. Centres: face f centre lands on perm[f*9+4].
  const faceBack = new Array(6);
  for (let f = 0; f < 6; f++) faceBack[(perm[f * 9 + 4] / 9) | 0] = f;
  return { perm, faceBack };
}

const ROTATIONS = [
  buildRotation((v) => v.slice()),                    // identity
  buildRotation(([x, y, z]) => [x, -z, y]),           // U -> F (FB axis becomes UD)
  buildRotation(([x, y, z]) => [y, -x, z]),           // U -> R (RL axis becomes UD)
];

function rotateFacelets(s: string, perm: number[]): string {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  return out.join('');
}

// After a physical rotation the centres have moved. Rename colours so each
// centre again names its own face: the rotated cube in standard orientation.
function relabelCentres(s: string): string {
  const map: Record<string, string> = {};
  for (let f = 0; f < 6; f++) map[s[f * 9 + 4]] = FACES[f];
  return s.split('').map((ch) => map[ch]).join('');
}

// ---------------------------------------------------------------------------
// Coordinates. Phase 1: twist (3^7), flip (2^11), UD-slice combination
// (C(12,4)). Phase 2: corner permutation (8!), UD-edge permutation (8!),
// slice-edge permutation (4!). Everything below works on flat typed arrays:
// the search runs millions of nodes, so it allocates nothing per node.
// ---------------------------------------------------------------------------

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CP = 40320, N_EP = 40320, N_SP = 24;
const SLICE_SOLVED = 494; // positions 8,9,10,11 under the encoding below
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const PRUNE_ID = [0, 2, 4, 1, 3, 5]; // face U R F D L B -> order U D R L F B
const INV_MOVE = Array.from({ length: 18 }, (_, m) => ((m / 3) | 0) * 3 + (2 - (m % 3)));

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const COMB: number[][] = [];
for (let n = 0; n <= 12; n++) {
  COMB.push(new Array(13).fill(0));
  COMB[n][0] = 1;
  for (let k = 1; k <= n; k++) COMB[n][k] = COMB[n - 1][k - 1] + COMB[n - 1][k];
}

// Flat move permutations derived from MOVES.
const CPp = new Int8Array(18 * 8), COa = new Int8Array(18 * 8);
const EPp = new Int8Array(18 * 12), EOa = new Int8Array(18 * 12);
for (let m = 0; m < 18; m++) {
  for (let i = 0; i < 8; i++) { CPp[m * 8 + i] = MOVES[m].cp[i]; COa[m * 8 + i] = MOVES[m].co[i]; }
  for (let i = 0; i < 12; i++) { EPp[m * 12 + i] = MOVES[m].ep[i]; EOa[m * 12 + i] = MOVES[m].eo[i]; }
}

// Coordinate encode/decode on plain arrays (length 8 or 12).
function encTwist(co: ArrayLike<number>): number {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function decTwist(t: number, co: Int8Array): void {
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function encFlip(eo: ArrayLike<number>): number {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function decFlip(f: number, eo: Int8Array): void {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum & 1;
}
function encSlice(ep: ArrayLike<number>): number {
  let idx = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { idx += COMB[i][k + 1]; k++; }
  return idx;
}
function decSlice(idx: number, ep: Int8Array): void {
  const pos = [0, 0, 0, 0];
  let rest = idx;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (COMB[p + 1][k] <= rest) p++;
    pos[k - 1] = p;
    rest -= COMB[p][k];
  }
  let si = 0, oi = 0;
  for (let i = 0; i < 12; i++) {
    if (si < 4 && pos[si] === i) { ep[i] = 8 + si; si++; }
    else ep[i] = oi++;
  }
}
const POPCOUNT = new Uint8Array(256);
for (let i = 1; i < 256; i++) POPCOUNT[i] = POPCOUNT[i >> 1] + (i & 1);

function encPerm(p: ArrayLike<number>, off: number, n: number, base: number): number {
  // Lehmer code via an availability bitmask: digit = unused values below v.
  let idx = 0;
  let avail = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const v = p[off + i] - base;
    idx += POPCOUNT[avail & ((1 << v) - 1)] * FACT[n - 1 - i];
    avail &= ~(1 << v);
  }
  return idx;
}
function decPerm(idx: number, n: number, base: number, out: Int8Array, off: number): void {
  const avail = new Int8Array(n);
  for (let i = 0; i < n; i++) avail[i] = base + i;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = (idx / f) | 0;
    idx -= k * f;
    out[off + i] = avail[k];
    for (let j = k; j < n - 1 - i; j++) avail[j] = avail[j + 1];
  }
}

// ---------------------------------------------------------------------------
// Tables, generated at startup: a move table per coordinate, then exact BFS
// pruning tables. Phase-1 lower bound is the max of the three pairwise
// tables; phase-2 bound is the max of the two permutation-plus-slice tables.
// ---------------------------------------------------------------------------

let twistMove: Uint16Array, flipMove: Uint16Array, sliceMove: Uint16Array;
let cpMove: Uint16Array, epMove: Uint16Array, spMove: Uint8Array;
let pruneTS: Uint8Array, pruneFS: Uint8Array, pruneTF: Uint8Array;
let pruneCS: Uint8Array, pruneES: Uint8Array, cornerDist: Uint8Array;

function loadTwistFlip(): Uint8Array | null {
  try {
    const packed = brotliDecompressSync(readFileSync(new URL('./tables-tf.br', import.meta.url)));
    if (packed.length !== (N_TWIST * N_FLIP) / 2) return null;
    const tf = new Uint8Array(N_TWIST * N_FLIP);
    for (let i = 0; i < packed.length; i++) {
      tf[2 * i] = packed[i] & 15;
      tf[2 * i + 1] = packed[i] >> 4;
    }
    return tf;
  } catch {
    return null;
  }
}

function buildTwistFlip(TM11: Int32Array): Uint8Array {
  const tf = new Uint8Array(N_TWIST * N_FLIP).fill(255);
  const q = new Int32Array(N_TWIST * N_FLIP);
  let h = 0, tl = 0;
  tf[0] = 0; q[tl++] = 0;
  while (h < tl) {
    const s = q[h++], d = tf[s] + 1;
    const tb = (s >> 11) * 18, fb = (s & 2047) * 18;
    for (let m = 0; m < 18; m++) {
      const ns = TM11[tb + m] + flipMove[fb + m];
      if (tf[ns] === 255) { tf[ns] = d; q[tl++] = ns; }
    }
  }
  return tf;
}

function initTables(): void {
  const co = new Int8Array(8), co2 = new Int8Array(8);
  const eo = new Int8Array(12), eo2 = new Int8Array(12);
  const ep = new Int8Array(12), ep2 = new Int8Array(12);
  const cp = new Int8Array(8), cp2 = new Int8Array(8);

  twistMove = new Uint16Array(N_TWIST * 18);
  for (let t = 0; t < N_TWIST; t++) {
    decTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const b = m * 8;
      for (let i = 0; i < 8; i++) { const s = co[CPp[b + i]] + COa[b + i]; co2[i] = s >= 3 ? s - 3 : s; }
      twistMove[t * 18 + m] = encTwist(co2);
    }
  }
  flipMove = new Uint16Array(N_FLIP * 18);
  for (let f = 0; f < N_FLIP; f++) {
    decFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const b = m * 12;
      for (let i = 0; i < 12; i++) eo2[i] = eo[EPp[b + i]] ^ EOa[b + i];
      flipMove[f * 18 + m] = encFlip(eo2);
    }
  }
  sliceMove = new Uint16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    decSlice(s, ep);
    for (let m = 0; m < 18; m++) {
      const b = m * 12;
      for (let i = 0; i < 12; i++) ep2[i] = ep[EPp[b + i]];
      sliceMove[s * 18 + m] = encSlice(ep2);
    }
  }
  cpMove = new Uint16Array(N_CP * 18);
  for (let p = 0; p < N_CP; p++) {
    decPerm(p, 8, 0, cp, 0);
    for (let m = 0; m < 18; m++) {
      const b = m * 8;
      for (let i = 0; i < 8; i++) cp2[i] = cp[CPp[b + i]];
      cpMove[p * 18 + m] = encPerm(cp2, 0, 8, 0);
    }
  }
  epMove = new Uint16Array(N_EP * 10);
  for (let p = 0; p < N_EP; p++) {
    decPerm(p, 8, 0, ep, 0);
    ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (let k = 0; k < 10; k++) {
      const b = PHASE2_MOVES[k] * 12;
      for (let i = 0; i < 12; i++) ep2[i] = ep[EPp[b + i]];
      epMove[p * 10 + k] = encPerm(ep2, 0, 8, 0);
    }
  }
  spMove = new Uint8Array(N_SP * 10);
  for (let p = 0; p < N_SP; p++) {
    for (let i = 0; i < 8; i++) ep[i] = i;
    decPerm(p, 4, 8, ep, 8);
    for (let k = 0; k < 10; k++) {
      const b = PHASE2_MOVES[k] * 12;
      for (let i = 0; i < 12; i++) ep2[i] = ep[EPp[b + i]];
      spMove[p * 10 + k] = encPerm(ep2, 8, 4, 8);
    }
  }

  // BFS pruning tables (decode each state once, then loop its moves).
  // Scaled move tables turn the inner multiply into an add.
  const TM495 = new Int32Array(N_TWIST * 18), FM495 = new Int32Array(N_FLIP * 18), TM11 = new Int32Array(N_TWIST * 18);
  for (let i = 0; i < twistMove.length; i++) { TM495[i] = twistMove[i] * N_SLICE; TM11[i] = twistMove[i] << 11; }
  for (let i = 0; i < flipMove.length; i++) FM495[i] = flipMove[i] * N_SLICE;
  const CPM24 = new Int32Array(N_CP * 10), EPM24 = new Int32Array(N_EP * 10);
  for (let p = 0; p < N_CP; p++) for (let k = 0; k < 10; k++) CPM24[p * 10 + k] = cpMove[p * 18 + PHASE2_MOVES[k]] * N_SP;
  for (let i = 0; i < epMove.length; i++) EPM24[i] = epMove[i] * N_SP;

  pruneTS = new Uint8Array(N_TWIST * N_SLICE).fill(255);
  {
    const q = new Int32Array(N_TWIST * N_SLICE);
    let h = 0, tl = 0;
    pruneTS[SLICE_SOLVED] = 0; q[tl++] = SLICE_SOLVED;
    while (h < tl) {
      const s = q[h++], d = pruneTS[s] + 1;
      const t = (s / N_SLICE) | 0, sl = s - t * N_SLICE, tb = t * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = TM495[tb + m] + sliceMove[sb + m];
        if (pruneTS[ns] === 255) { pruneTS[ns] = d; q[tl++] = ns; }
      }
    }
  }
  pruneFS = new Uint8Array(N_FLIP * N_SLICE).fill(255);
  {
    const q = new Int32Array(N_FLIP * N_SLICE);
    let h = 0, tl = 0;
    pruneFS[SLICE_SOLVED] = 0; q[tl++] = SLICE_SOLVED;
    while (h < tl) {
      const s = q[h++], d = pruneFS[s] + 1;
      const f = (s / N_SLICE) | 0, sl = s - f * N_SLICE, fb = f * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = FM495[fb + m] + sliceMove[sb + m];
        if (pruneFS[ns] === 255) { pruneFS[ns] = d; q[tl++] = ns; }
      }
    }
  }
  // The twist-flip table is the slowest table to rebuild by BFS. If a
  // precomputed copy (4-bit packed distances, brotli-compressed) sits next
  // to this file it is loaded; otherwise the BFS below rebuilds the
  // identical table. The entry ships without the precomputed copy: the
  // WebAssembly core builds its own tables, and this JavaScript fallback
  // pays the BFS once.
  pruneTF = loadTwistFlip() ?? buildTwistFlip(TM11);
  pruneCS = new Uint8Array(N_CP * N_SP).fill(255);
  {
    const q = new Int32Array(N_CP * N_SP);
    let h = 0, tl = 0;
    pruneCS[0] = 0; q[tl++] = 0;
    while (h < tl) {
      const s = q[h++], d = pruneCS[s] + 1;
      const cp = (s / N_SP) | 0, sp = s - cp * N_SP, cb = cp * 10, sb = sp * 10;
      for (let k = 0; k < 10; k++) {
        const ns = CPM24[cb + k] + spMove[sb + k];
        if (pruneCS[ns] === 255) { pruneCS[ns] = d; q[tl++] = ns; }
      }
    }
  }
  pruneES = new Uint8Array(N_EP * N_SP).fill(255);
  {
    const q = new Int32Array(N_EP * N_SP);
    let h = 0, tl = 0;
    pruneES[0] = 0; q[tl++] = 0;
    while (h < tl) {
      const s = q[h++], d = pruneES[s] + 1;
      const ep = (s / N_SP) | 0, sp = s - ep * N_SP, eb = ep * 10, sb = sp * 10;
      for (let k = 0; k < 10; k++) {
        const ns = EPM24[eb + k] + spMove[sb + k];
        if (pruneES[ns] === 255) { pruneES[ns] = d; q[tl++] = ns; }
      }
    }
  }
  cornerDist = new Uint8Array(N_CP).fill(255);
  {
    const q = new Int32Array(N_CP);
    let h = 0, tl = 0;
    cornerDist[0] = 0; q[tl++] = 0;
    while (h < tl) {
      const s = q[h++], d = cornerDist[s] + 1, cb = s * 18;
      for (let m = 0; m < 18; m++) {
        const ns = cpMove[cb + m];
        if (cornerDist[ns] === 255) { cornerDist[ns] = d; q[tl++] = ns; }
      }
    }
  }
  buildPhase2MITM();
  buildPhase1Ball();
}

function phase1LB(twist: number, flip: number, slice: number): number {
  const a = pruneTS[twist * N_SLICE + slice];
  const b = pruneFS[flip * N_SLICE + slice];
  const c = pruneTF[(twist << 11) + flip];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function phase2LB(cp: number, ep: number, sp: number): number {
  const a = pruneCS[cp * N_SP + sp];
  const b = pruneES[ep * N_SP + sp];
  return a > b ? a : b;
}

// ---------------------------------------------------------------------------
// Phase-1 ball: exact phase-1 distances for every (twist, flip, slice)
// state within BALL_DEPTH moves of the subgroup, by BFS. The pairwise
// tables underestimate the true distance by 2-3 moves, which inflates the
// phase-1 tree; near the leaves (where most nodes live) the exact
// distance prunes far harder. States outside the ball are at distance
// at least BALL_DEPTH + 1, which also lifts their lower bound.
// ---------------------------------------------------------------------------

const BALL_DEPTH = 5;
const BALL_SIZE = 1 << 20;
const BALL_MASK = BALL_SIZE - 1;
let ballKeys: Uint32Array, ballDist: Uint8Array;

function ballKey(t: number, f: number, s: number): number {
  return ((t << 20) | (f << 9) | s) >>> 0;
}
function ballLookup(key: number): number {
  let h = (Math.imul(key ^ (key >>> 16), 0x85ebca6b) >>> 12) & BALL_MASK;
  while (true) {
    const k = ballKeys[h];
    if (k === key) return ballDist[h];
    if (k === 0xffffffff) return -1;
    h = (h + 1) & BALL_MASK;
  }
}

function buildPhase1Ball(): void {
  ballKeys = new Uint32Array(BALL_SIZE).fill(0xffffffff);
  ballDist = new Uint8Array(BALL_SIZE);
  const qT = new Int32Array(600000), qF = new Int32Array(600000), qS = new Int32Array(600000);
  let h = 0, tl = 0;
  const startKey = ballKey(0, 0, SLICE_SOLVED);
  let slot = (Math.imul(startKey ^ (startKey >>> 16), 0x85ebca6b) >>> 12) & BALL_MASK;
  ballKeys[slot] = startKey;
  qT[tl] = 0; qF[tl] = 0; qS[tl] = SLICE_SOLVED; tl++;
  while (h < tl) {
    const t = qT[h], f = qF[h], s = qS[h];
    const d = ballLookup(ballKey(t, f, s));
    h++;
    if (d === BALL_DEPTH) continue;
    const tb = t * 18, fb = f * 18, sb = s * 18;
    for (let m = 0; m < 18; m++) {
      const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
      const key = ballKey(nt, nf, ns);
      let sl = (Math.imul(key ^ (key >>> 16), 0x85ebca6b) >>> 12) & BALL_MASK;
      while (ballKeys[sl] !== 0xffffffff && ballKeys[sl] !== key) sl = (sl + 1) & BALL_MASK;
      if (ballKeys[sl] === key) continue;
      ballKeys[sl] = key;
      ballDist[sl] = d + 1;
      qT[tl] = nt; qF[tl] = nf; qS[tl] = ns; tl++;
    }
  }
}

// Exact-or-lifted phase-1 lower bound.
function phase1LBX(t: number, f: number, s: number): number {
  const bd = ballLookup(ballKey(t, f, s));
  if (bd >= 0) return bd;
  const pw = phase1LB(t, f, s);
  return pw > BALL_DEPTH ? pw : BALL_DEPTH + 1;
}

// ---------------------------------------------------------------------------
// Phase-2 meet-in-the-middle table: every subgroup state within
// MITM_DEPTH moves of solved, with its exact distance and a move that
// steps one closer. Phase-2 search then only descends to depth
// bound - MITM_DEPTH and lets the table finish (or refute) the rest,
// which makes proving a bound far cheaper than descending all the way.
// ---------------------------------------------------------------------------

const MITM_DEPTH = 6;
const MITM_SIZE = 1 << 22;
const MITM_MASK = MITM_SIZE - 1;
let mitmKeys: Float64Array, mitmDepth: Uint8Array, mitmMove: Int8Array;
const INV_K = new Int8Array(10);
for (let k = 0; k < 10; k++) {
  const inv = INV_MOVE[PHASE2_MOVES[k]];
  INV_K[k] = PHASE2_MOVES.indexOf(inv);
}

function mitmPack(cp: number, ep: number, sp: number): number {
  return (cp * N_SP + sp) * N_EP + ep;
}
function mitmHash(key: number): number {
  const lo = key % 4294967296;
  const hi = Math.floor(key / 4294967296);
  return (Math.imul(lo ^ Math.imul(hi, 0x85ebca6b), 0xc2b2ae35) >>> 10) & MITM_MASK;
}
function mitmLookup(key: number): number {
  let h = mitmHash(key);
  while (true) {
    const k = mitmKeys[h];
    if (k === key) return h;
    if (k === -1) return -1;
    h = (h + 1) & MITM_MASK;
  }
}

function buildPhase2MITM(): void {
  mitmKeys = new Float64Array(MITM_SIZE).fill(-1);
  mitmDepth = new Uint8Array(MITM_SIZE);
  mitmMove = new Int8Array(MITM_SIZE);
  const qCP = new Int32Array(2000000), qEP = new Int32Array(2000000), qSP = new Int32Array(2000000);
  let h = 0, tl = 0;
  mitmKeys[mitmHash(0)] = 0;
  qCP[tl] = 0; qEP[tl] = 0; qSP[tl] = 0; tl++;
  while (h < tl) {
    const cp = qCP[h], ep = qEP[h], sp = qSP[h];
    const d = mitmDepth[mitmLookup(mitmPack(cp, ep, sp))];
    h++;
    if (d === MITM_DEPTH) continue;
    for (let k = 0; k < 10; k++) {
      const move = PHASE2_MOVES[k];
      const ncp = cpMove[cp * 18 + move];
      const nep = epMove[ep * 10 + k];
      const nsp = spMove[sp * 10 + k];
      const key = mitmPack(ncp, nep, nsp);
      let slot = mitmHash(key);
      while (mitmKeys[slot] !== -1 && mitmKeys[slot] !== key) slot = (slot + 1) & MITM_MASK;
      if (mitmKeys[slot] === key) continue;
      mitmKeys[slot] = key;
      mitmDepth[slot] = d + 1;
      mitmMove[slot] = INV_K[k];
      qCP[tl] = ncp; qEP[tl] = nep; qSP[tl] = nsp; tl++;
    }
  }
}

// Moves that take (cp, ep, sp) to solved, from the table; null if the
// state is farther than MITM_DEPTH.
function mitmSolve(cp: number, ep: number, sp: number): number[] | null {
  let slot = mitmLookup(mitmPack(cp, ep, sp));
  if (slot < 0) return null;
  const out: number[] = [];
  while (mitmDepth[slot] > 0) {
    const k = mitmMove[slot];
    out.push(PHASE2_MOVES[k]);
    cp = cpMove[cp * 18 + PHASE2_MOVES[k]];
    ep = epMove[ep * 10 + k];
    sp = spMove[sp * 10 + k];
    slot = mitmLookup(mitmPack(cp, ep, sp));
  }
  return out;
}

// ---------------------------------------------------------------------------
// Search. Deterministic node counting: `nodes` is the only budget currency.
// The cubie state is maintained in place along the DFS path (apply / undo),
// candidate moves are ordered by the lower bound they leave behind in
// per-depth scratch arrays, and nothing allocates inside the recursion.
// ---------------------------------------------------------------------------

let nodes = 0;
const BUDGET_HIT = { budget: true };

const curCP = new Int8Array(8), curCO = new Int8Array(8);
const curEP = new Int8Array(12), curEO = new Int8Array(12);
const tmpCP = new Int8Array(8), tmpCO = new Int8Array(8);
const tmpEP = new Int8Array(12), tmpEO = new Int8Array(12);

function applyInPlace(m: number): void {
  const bc = m * 8, be = m * 12;
  for (let i = 0; i < 8; i++) { const f = CPp[bc + i]; tmpCP[i] = curCP[f]; const s = curCO[f] + COa[bc + i]; tmpCO[i] = s >= 3 ? s - 3 : s; }
  for (let i = 0; i < 12; i++) { const f = EPp[be + i]; tmpEP[i] = curEP[f]; tmpEO[i] = curEO[f] ^ EOa[be + i]; }
  curCP.set(tmpCP); curCO.set(tmpCO); curEP.set(tmpEP); curEO.set(tmpEO);
}

// Allowed-move lists by previous prune id (index prevPid + 1; 0 = no prev):
// turns of one axis appear in canonical order, never the same face twice.
const PID_OF_MOVE = new Int8Array(18);
const ALLOWED_LIST: Int8Array[] = [];
const ALLOWED2_LIST: Int8Array[] = []; // phase-2 move indices k
for (let prev = -1; prev < 6; prev++) {
  const list: number[] = [], list2: number[] = [];
  for (let m = 0; m < 18; m++) {
    const pid = PRUNE_ID[(m / 3) | 0];
    if (prev < 0 || (pid !== prev && !((pid >> 1) === (prev >> 1) && pid < prev))) list.push(m);
  }
  for (let k = 0; k < 10; k++) {
    const pid = PRUNE_ID[(PHASE2_MOVES[k] / 3) | 0];
    if (prev < 0 || (pid !== prev && !((pid >> 1) === (prev >> 1) && pid < prev))) list2.push(k);
  }
  ALLOWED_LIST.push(Int8Array.from(list));
  ALLOWED2_LIST.push(Int8Array.from(list2));
}
for (let m = 0; m < 18; m++) PID_OF_MOVE[m] = PRUNE_ID[(m / 3) | 0];

// Counting-sort scratch shared by both searches (used only while ordering
// one node's candidates, never across recursion).
const sortCounts = new Int16Array(20);
const sLB = new Int16Array(18), sA = new Int32Array(18), sB = new Int32Array(18), sC = new Int32Array(18), sD = new Int32Array(18), sE = new Int32Array(18);

// Phase-2 candidate scratch, per depth.
const P2_DEPTH = 24;
const p2LB = new Int16Array(P2_DEPTH * 10), p2K = new Int8Array(P2_DEPTH * 10);
const p2CP = new Int32Array(P2_DEPTH * 10), p2EP = new Int32Array(P2_DEPTH * 10), p2SP = new Int8Array(P2_DEPTH * 10);
const path2 = new Int8Array(P2_DEPTH);

// Phase-2 search: iterative deepening on the phase-2 depth, moves ordered
// by the lower bound they leave behind. The tight bound keeps the tree
// small; the first acceptable completion found is a shortest one.
// `accept(len, firstMove)` judges a complete phase-2 sequence (the caller
// accounts for the phase-boundary merge).
function searchPhase2(cp0: number, ep0: number, sp0: number, limit: number, cap: number,
                     accept: (len: number, firstMove: number) => boolean): number[] | null {
  const CPM = cpMove, EPM = epMove, SPM = spMove, PCS = pruneCS, PES = pruneES;
  function dfs(cp: number, ep: number, sp: number, d: number, bound: number, prevPid: number): number[] | null {
    if (++nodes > cap) throw BUDGET_HIT;
    const a = PCS[cp * N_SP + sp], b = PES[ep * N_SP + sp];
    const lb = a > b ? a : b;
    if (d + lb > bound) return null;
    if (lb === 0) return accept(d, d > 0 ? path2[0] : -1) ? Array.from(path2.slice(0, d)) : null;
    if (d === bound) return null;
    if (bound - d <= MITM_DEPTH) {
      const rest = mitmSolve(cp, ep, sp);
      if (!rest) return null; // farther than the table: no completion within bound
      const total = d + rest.length;
      const first = d > 0 ? path2[0] : rest[0];
      if (accept(total, first)) {
        const out = Array.from(path2.slice(0, d));
        for (const m of rest) out.push(m);
        return out;
      }
      // The table's shortest completion was rejected (boundary merge);
      // fall through and let the plain search look for another.
    }
    const allowed = ALLOWED2_LIST[prevPid + 1];
    let n = 0;
    for (let ai = 0; ai < allowed.length; ai++) {
      const k = allowed[ai];
      const move = PHASE2_MOVES[k];
      const ncp = CPM[cp * 18 + move];
      const nep = EPM[ep * 10 + k];
      const nsp = SPM[sp * 10 + k];
      const na = PCS[ncp * N_SP + nsp], nb = PES[nep * N_SP + nsp];
      const nlb = na > nb ? na : nb;
      if (d + 1 + nlb > bound) continue;
      sLB[n] = nlb; sA[n] = k; sB[n] = ncp; sC[n] = nep; sD[n] = nsp;
      n++;
    }
    // Counting sort by lower bound into this depth's scratch.
    const base = d * 10;
    sortCounts.fill(0);
    for (let i = 0; i < n; i++) sortCounts[sLB[i]]++;
    let off = 0;
    for (let v = 0; v < 20; v++) { const c = sortCounts[v]; sortCounts[v] = off; off += c; }
    for (let i = 0; i < n; i++) {
      const pos = base + sortCounts[sLB[i]]++;
      p2LB[pos] = sLB[i]; p2K[pos] = sA[i]; p2CP[pos] = sB[i]; p2EP[pos] = sC[i]; p2SP[pos] = sD[i];
    }
    for (let i = 0; i < n; i++) {
      const k = p2K[base + i];
      path2[d] = PHASE2_MOVES[k];
      const r = dfs(p2CP[base + i], p2EP[base + i], p2SP[base + i], d + 1, bound, PID_OF_MOVE[PHASE2_MOVES[k]]);
      if (r) return r;
    }
    return null;
  }
  const direct = mitmSolve(cp0, ep0, sp0);
  if (direct && direct.length <= limit && accept(direct.length, direct.length > 0 ? direct[0] : -1)) return direct;
  const lb0 = phase2LB(cp0, ep0, sp0);
  for (let bound = lb0; bound <= limit; bound++) {
    const r = dfs(cp0, ep0, sp0, 0, bound, -1);
    if (r) return r;
  }
  return null;
}


// Resumable search for a full solution of length at most B in one cube
// view. The search state (explicit DFS stack) survives between budget
// chunks, so the improvement ladder never re-pays for tree it already
// explored: a chunk ends, the next chunk continues exactly there.
//
// Phase-1 depth is iterated exactly (lb, lb+1, ...): the phase-1 diameter
// is 12, so depth 13 leaves room for one exit-and-return detour while
// keeping the phase-1 tree small; deeper wandering is never needed for the
// short solutions this search targets. Phase 2 is attempted only at
// "fresh" subgroup arrivals (parent outside the subgroup): a phase-2
// search from a fresh arrival already covers every continuation through
// subgroup-internal moves, so re-trying at subgroup states reached without
// leaving the subgroup would repeat work.
const MAX_PHASE1 = 13;

type Frame = {
  t: number; f: number; s: number; cp: number;
  prevPid: number; parentG1: boolean; g1: boolean;
  move: number; // move that led from the parent frame to this one
  idx: number; n: number; expanded: boolean; phase2Pending: boolean;
  cands: Int32Array; // per candidate: m, nt, nf, ns, ncp
};

type BoundSearch = {
  cube: Cubie; B: number; maxTarget: number;
  t0: number; f0: number; s0: number; cp0: number; lb0: number;
  target: number; depth: number; frames: Frame[];
  found: number[] | null; done: boolean;
};

function newBoundSearch(cube: Cubie, B: number, maxTarget: number): BoundSearch {
  for (let i = 0; i < 8; i++) { curCP[i] = cube.cp[i]; curCO[i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { curEP[i] = cube.ep[i]; curEO[i] = cube.eo[i]; }
  const t0 = encTwist(curCO), f0 = encFlip(curEO), s0 = encSlice(curEP), cp0 = encPerm(curCP, 0, 8, 0);
  const frames: Frame[] = [];
  for (let d = 0; d < 32; d++) {
    frames.push({ t: 0, f: 0, s: 0, cp: 0, prevPid: -1, parentG1: false, g1: false, move: -1, idx: 0, n: 0, expanded: false, phase2Pending: false, cands: new Int32Array(18 * 5) });
  }
  const bs: BoundSearch = {
    cube, B, maxTarget, t0, f0, s0, cp0, lb0: phase1LBX(t0, f0, s0),
    target: 0, depth: -1, frames, found: null, done: false,
  };
  bs.target = bs.lb0;
  pushFrame(bs, t0, f0, s0, cp0, -1, false, -1);
  return bs;
}

function pushFrame(bs: BoundSearch, t: number, f: number, s: number, cp: number, prevPid: number, parentG1: boolean, move: number): void {
  bs.depth++;
  const fr = bs.frames[bs.depth];
  fr.t = t; fr.f = f; fr.s = s; fr.cp = cp;
  fr.prevPid = prevPid; fr.parentG1 = parentG1; fr.move = move;
  fr.idx = 0; fr.n = 0; fr.expanded = false; fr.phase2Pending = false;
}

// Phase-2 attempt at the fresh subgroup arrival on top of the stack.
// Throws BUDGET_HIT when the chunk runs out mid-attempt.
function tryPhase2(bs: BoundSearch, cap: number): number[] | null {
  const d = bs.depth;
  const cube = bs.cube, B = bs.B;
  for (let i = 0; i < 8; i++) { curCP[i] = cube.cp[i]; curCO[i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { curEP[i] = cube.ep[i]; curEO[i] = cube.eo[i]; }
  for (let i = 1; i <= d; i++) applyInPlace(bs.frames[i].move);
  const cp = encPerm(curCP, 0, 8, 0);
  const ep = encPerm(curEP, 0, 8, 0);
  const sp = encPerm(curEP, 8, 4, 8);
  if (d + phase2LB(cp, ep, sp) > B + 1) return null; // +1: boundary merge slack
  const lastP1 = d > 0 ? bs.frames[d].move : -1;
  const sol2 = searchPhase2(cp, ep, sp, B - d + 1, cap, (len2, first) => {
    let saving = 0;
    if (len2 > 0 && lastP1 >= 0 && ((first / 3) | 0) === ((lastP1 / 3) | 0)) {
      saving = ((lastP1 % 3) + 1 + (first % 3) + 1) % 4 === 0 ? 2 : 1;
    }
    return d + len2 - saving <= B;
  });
  if (!sol2) return null;
  const full: number[] = [];
  for (let i = 1; i <= d; i++) full.push(bs.frames[i].move);
  for (const m of sol2) full.push(m);
  return simplify(full);
}

// Run the search until the node cap, a solution, or exhaustion.
// Returns 'found' | 'done' | 'budget'.
function runBoundSearch(bs: BoundSearch, cap: number): 'found' | 'done' | 'budget' {
  const TM = twistMove, FM = flipMove, SM = sliceMove, CPM = cpMove, CD = cornerDist, PTS = pruneTS, PFS = pruneFS, PTF = pruneTF;
  const B = bs.B;
  while (true) {
    if (bs.found) return 'found';
    if (bs.depth < 0) {
      // One exact-depth tree exhausted; move to the next target.
      bs.target++;
      if (bs.target > Math.min(B, bs.maxTarget)) { bs.done = true; return 'done'; }
      pushFrame(bs, bs.t0, bs.f0, bs.s0, bs.cp0, -1, false, -1);
      continue;
    }
    const fr = bs.frames[bs.depth];
    const d = bs.depth;
    if (!fr.expanded) {
      if (++nodes > cap) return 'budget';
      const bd = ballLookup(ballKey(fr.t, fr.f, fr.s));
      let lb1: number;
      if (bd >= 0) lb1 = bd;
      else {
        const la = PTS[fr.t * N_SLICE + fr.s], lb = PFS[fr.f * N_SLICE + fr.s], lc = PTF[(fr.t << 11) + fr.f];
        const pw = la > lb ? (la > lc ? la : lc) : (lb > lc ? lb : lc);
        lb1 = pw > BALL_DEPTH ? pw : BALL_DEPTH + 1;
      }
      if (d + lb1 > bs.target || d + CD[fr.cp] > B) { bs.depth--; continue; }
      fr.g1 = lb1 === 0;
      fr.expanded = true;
      if (d === bs.target) {
        if (fr.g1 && !fr.parentG1) fr.phase2Pending = true;
        else { bs.depth--; continue; }
      } else {
        const allowed = ALLOWED_LIST[fr.prevPid + 1];
        const tb = fr.t * 18, fb = fr.f * 18, sb = fr.s * 18, cb = fr.cp * 18;
        let n = 0;
        for (let ai = 0; ai < allowed.length; ai++) {
          const m = allowed[ai];
          const nt = TM[tb + m];
          const nf = FM[fb + m];
          const ns = SM[sb + m];
          const ncp = CPM[cb + m];
          const nbd = ballLookup(ballKey(nt, nf, ns));
          let nlb1: number;
          if (nbd >= 0) nlb1 = nbd;
          else {
            const na = PTS[nt * N_SLICE + ns], nb = PFS[nf * N_SLICE + ns], nc = PTF[(nt << 11) + nf];
            const pw = na > nb ? (na > nc ? na : nc) : (nb > nc ? nb : nc);
            nlb1 = pw > BALL_DEPTH ? pw : BALL_DEPTH + 1;
          }
          if (d + 1 + nlb1 > bs.target) continue;
          const ncd = CD[ncp];
          if (d + 1 + ncd > B) continue;
          if (fr.g1 && nlb1 === 0 && d + 1 === bs.target) continue; // non-fresh arrival: no phase-2 attempt waits there
          sLB[n] = nlb1 > ncd ? nlb1 : ncd; sA[n] = m; sB[n] = nt; sC[n] = nf; sD[n] = ns; sE[n] = ncp;
          n++;
        }
        sortCounts.fill(0);
        for (let i = 0; i < n; i++) sortCounts[sLB[i]]++;
        let off = 0;
        for (let v = 0; v < 20; v++) { const c = sortCounts[v]; sortCounts[v] = off; off += c; }
        for (let i = 0; i < n; i++) {
          const pos = sortCounts[sLB[i]]++ * 5;
          fr.cands[pos] = sA[i]; fr.cands[pos + 1] = sB[i]; fr.cands[pos + 2] = sC[i]; fr.cands[pos + 3] = sD[i]; fr.cands[pos + 4] = sE[i];
        }
        fr.n = n;
        fr.idx = 0;
      }
    }
    if (fr.phase2Pending) {
      try {
        const r = tryPhase2(bs, cap);
        fr.phase2Pending = false;
        if (r) { bs.found = r; return 'found'; }
      } catch (e) {
        if (e === BUDGET_HIT) return 'budget';
        throw e;
      }
      bs.depth--;
      continue;
    }
    if (fr.idx < fr.n) {
      const pos = fr.idx * 5;
      fr.idx++;
      const m = fr.cands[pos];
      pushFrame(bs, fr.cands[pos + 1], fr.cands[pos + 2], fr.cands[pos + 3], fr.cands[pos + 4], PID_OF_MOVE[m], fr.g1, m);
      continue;
    }
    bs.depth--;
  }
}


// Cube-level solving across views. A view is one rotation, optionally
// inverted; solutions are mapped back to the original cube's faces. Views
// are length-preserving bijections on solutions, so a bound proven
// impossible in one view is proven for the cube.
// ---------------------------------------------------------------------------

type View = {
  cube: Cubie;
  provenLB: number; // no solution of length <= provenLB (proven)
  search: BoundSearch | null;
  triedB: number;
  triedRound: number;
  toOriginal: (moves: number[]) => number[];
};

function buildViews(facelets: string): View[] {
  const views: View[] = [];
  for (const rot of ROTATIONS) {
    const rotated = parseFacelets(relabelCentres(rotateFacelets(facelets, rot.perm)))!;
    for (const inverted of [false, true]) {
      const cube = inverted ? invertCube(rotated) : rotated;
      const co = Int8Array.from(cube.co), eo = Int8Array.from(cube.eo), ep = Int8Array.from(cube.ep), cp = Int8Array.from(cube.cp);
      const lb = Math.max(phase1LB(encTwist(co), encFlip(eo), encSlice(ep)), cornerDist[encPerm(cp, 0, 8, 0)]);
      views.push({
        cube,
        provenLB: lb - 1,
        search: null,
        triedB: -1,
        triedRound: -1,
        toOriginal: (moves) => {
          const seq = inverted ? invertMoves(moves) : moves;
          return seq.map((m) => rot.faceBack[(m / 3) | 0] * 3 + (m % 3));
        },
      });
    }
  }
  return views;
}

type CubeJob = {
  id: string;
  facelets: string;
  views: View[];
  best: number[] | null;
  done: boolean;
};

function cubeProvenLB(job: CubeJob): number {
  let lb = 0;
  for (const v of job.views) lb = Math.max(lb, v.provenLB);
  return lb;
}

function refreshDone(job: CubeJob): void {
  if (job.best && job.best.length <= cubeProvenLB(job) + 1) job.done = true;
}

// One budget chunk of a view's resumable search at bound B. Exhaustion
// counts as a proof only at full phase-1 depth (maxTarget = MAX_PHASE1);
// at shallower depth it is a partial result that a later round deepens.
function attempt(job: CubeJob, view: View, B: number, cap: number, maxTarget: number): 'found' | 'proven' | 'partial' | 'budget' {
  if (B <= cubeProvenLB(job)) {
    if (B > view.provenLB) view.provenLB = B;
    return 'proven';
  }
  let bs = view.search;
  if (!bs || bs.B !== B) {
    bs = newBoundSearch(view.cube, B, maxTarget);
    view.search = bs;
  } else if (maxTarget > bs.maxTarget) {
    bs.maxTarget = maxTarget;
    if (bs.done) {
      bs.done = false;
      pushFrame(bs, bs.t0, bs.f0, bs.s0, bs.cp0, -1, false, -1);
    }
  }
  const r = runBoundSearch(bs, nodes + cap);
  if (r === 'found') {
    const orig = simplify(view.toOriginal(bs.found!));
    if (!job.best || orig.length < job.best.length) job.best = orig;
    view.search = null;
    return 'found';
  }
  if (r === 'done') {
    if (bs.maxTarget >= MAX_PHASE1) {
      if (B > view.provenLB) view.provenLB = B;
      view.search = null;
      return 'proven';
    }
    return 'partial';
  }
  return 'budget';
}

// Improvement ladder: (node cap, phase-1 depth cap) per round. Cheap
// rounds sweep every cube and view first, so easy shortenings land before
// the budget is spent on hard proofs; resumable searches make the sweeps
// free of re-exploration.
const LADDER: [number, number][] = [
  [30000, 12], [100000, 12], [300000, 13], [1000000, 13], [3000000, 13], [10000000, 13],
];

function solveSet(jobs: CubeJob[], totalBudget: number): void {
  // First pass: one valid solution per cube from the plain view; the
  // ladder below then works every view.
  for (const job of jobs) {
    if (job.done) continue;
    attempt(job, job.views[0], 22, 150000, 12);
    refreshDone(job);
  }
  // Safety net: any cube still without a solution gets a deeper search
  // (two-phase always terminates on a valid cube).
  for (const job of jobs) {
    if (!job.best) {
      attempt(job, job.views[0], 26, 2000000, MAX_PHASE1);
      if (!job.best) attempt(job, job.views[0], 30, 5000000, MAX_PHASE1);
      if (!job.best) job.best = [];
    }
  }
  // Improvement rounds over the ladder.
  for (let round = 0; round < LADDER.length && nodes < totalBudget; round++) {
    const [cap0, maxTarget] = LADDER[round];
    const order = jobs.filter((j) => !j.done).sort((a, b) => b.best!.length - a.best!.length);
    if (order.length === 0) break;
    for (const job of order) {
      if (nodes >= totalBudget) break;
      for (const view of job.views) {
        if (nodes >= totalBudget) break;
        const B = job.best!.length - 1;
        if (B <= view.provenLB) continue;
        if (view.triedB === B && view.triedRound >= round) continue;
        view.triedB = B;
        view.triedRound = round;
        const cap = Math.min(cap0, totalBudget - nodes);
        if (cap <= 0) break;
        attempt(job, view, B, cap, maxTarget);
      }
      refreshDone(job);
    }
  }
}

// ---------------------------------------------------------------------------
// WebAssembly search core (solver.c, compiled to solver.wasm).
//
// The same two-phase search as the JavaScript solver below, compiled: it
// spends the shared node budget roughly an order of magnitude faster, so
// the ladder reaches deeper shortenings inside the same wall. The wrapper
// builds the six views per cube exactly as the JavaScript path does, the
// core returns the best moves per cube in view coordinates, and the
// wrapper maps them back and verifies each solution before trusting it.
// Any failure (no WebAssembly, wrong set size, a solution that does not
// solve) falls back to the JavaScript solver, so the entry never depends
// on the compiled core alone.
// ---------------------------------------------------------------------------

// Calibrated on the practice set: table generation plus 20M nodes runs
// in roughly 17 s of CPU, leaving a wide margin under the 60 s wall even
// on a slower or throttled grader core.
const WASM_BUDGET = 20000000n;

function buildViewsLight(facelets: string): View[] {
  const views: View[] = [];
  for (const rot of ROTATIONS) {
    const rotated = parseFacelets(relabelCentres(rotateFacelets(facelets, rot.perm)))!;
    for (const inverted of [false, true]) {
      const cube = inverted ? invertCube(rotated) : rotated;
      views.push({
        cube,
        provenLB: 0,
        search: null,
        triedB: -1,
        triedRound: -1,
        toOriginal: (moves) => {
          const seq = inverted ? invertMoves(moves) : moves;
          return seq.map((m) => rot.faceBack[(m / 3) | 0] * 3 + (m % 3));
        },
      });
    }
  }
  return views;
}

function solveSetWasm(jobs: CubeJob[]): boolean {
  if (jobs.length !== 10) return false;
  let W: any;
  try {
    const bytes = readFileSync(new URL('./solver.wasm', import.meta.url));
    const mod = new WebAssembly.Module(bytes);
    W = new WebAssembly.Instance(mod, {}).exports;
    W.init();
  } catch {
    return false;
  }
  const mem = new Uint8Array(W.memory.buffer);
  const inPtr: number = W.input_ptr();
  jobs.forEach((job, ci) => {
    job.views.forEach((v, vi) => {
      const base = inPtr + (ci * 6 + vi) * 40;
      mem.set(v.cube.cp, base);
      mem.set(v.cube.co, base + 8);
      mem.set(v.cube.ep, base + 16);
      mem.set(v.cube.eo, base + 28);
    });
  });
  W.solve_set(WASM_BUDGET);
  const out = new Int32Array(W.memory.buffer, W.output_ptr(), 120);
  const outBytes = new Uint8Array(W.memory.buffer, W.output_ptr(), 480);
  for (let ci = 0; ci < jobs.length; ci++) {
    const job = jobs[ci];
    if (job.done) continue;
    const len = out[ci * 12];
    const view = out[ci * 12 + 1];
    if (len < 0 || len > 40 || view < 0 || view >= 6) return false;
    const moves = [...outBytes.slice(ci * 48 + 8, ci * 48 + 8 + len)];
    const orig = simplify(job.views[view].toOriginal(moves));
    const cube = parseFacelets(job.facelets)!;
    applyMoves(cube, orig);
    if (!isSolved(cube)) return false;
    job.best = orig;
    job.done = true;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Entry point: read every instance under the input dir, write solutions.
// ---------------------------------------------------------------------------

function main(): void {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const jobs: CubeJob[] = [];
  for (const id of ids) {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = parseFacelets(facelets);
    if (!cube) throw new Error(`${id}/cube.txt names no cube`);
    jobs.push({ id, facelets, views: buildViewsLight(facelets), best: isSolved(cube) ? [] : null, done: isSolved(cube) });
  }
  if (!solveSetWasm(jobs)) {
    initTables();
    for (const job of jobs) {
      if (!job.done) job.views = buildViews(job.facelets);
    }
    solveSet(jobs, TOTAL_BUDGET);
  }
  for (const job of jobs) {
    mkdirSync(join(O, job.id), { recursive: true });
    writeFileSync(join(O, job.id, 'solution.txt'), (job.best ?? []).map(moveName).join(' ') + '\n');
  }
}

// Total deterministic node budget for the whole set, calibrated so table
// generation plus search stays well inside the 60 s wall on the grader.
const TOTAL_BUDGET = 3800000;

if (!process.env.RUBIKS_LIB) main();

export { parseFacelets, toFacelets, applyMoves, isSolved, identityCube, initTables, buildViews, newBoundSearch, runBoundSearch, solveSet, simplify, invertCube, invertMoves, rotateFacelets, relabelCentres, ROTATIONS, moveName };
export const __nodes = () => nodes;
export const __phase1LB = (c: Cubie) => phase1LB(encTwist(Int8Array.from(c.co)), encFlip(Int8Array.from(c.eo)), encSlice(Int8Array.from(c.ep)));

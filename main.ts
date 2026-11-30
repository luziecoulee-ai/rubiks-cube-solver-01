// Rubik's cube solver for shallow scrambles (16-18 moves), half-turn metric.
// Strategy: iterated Kociemba two-phase search. Phase 1 enumerates solutions
// into the G1 subgroup in increasing length; each one is handed to a phase 2
// search inside G1 that only accepts totals beating the incumbent. Every
// cube is attempted in six views (3 choices of vertical axis x normal and
// inverse scramble), because the two-phase split favours one axis. All
// limits are node counts, never the wall clock, so two runs of the program
// on the same input write byte-identical output. Tables (coordinate moves
// and BFS pruning tables) are generated at startup; nothing is read from
// outside the input directory.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model
// Faces U R F D L B; corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL
// UB DR DF DL DB FR FL BL BR. BASIC holds the six clockwise quarter turns as
// cubie permutations and orientation deltas (the checker's own model).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const FACES = 'URFDLB';
// Move numbers 0..17: face * 3 + power, power 0 = quarter, 1 = half, 2 = counter-quarter.
function multiplyCubie(a, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = a.cp[from]; co[to] = (a.co[from] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = a.ep[from]; eo[to] = (a.eo[from] + m.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
const MOVE_CUBIES = [];
for (let face = 0; face < 6; face++) {
  let cur = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let power = 0; power < 3; power++) {
    cur = multiplyCubie(cur, BASIC[face]);
    MOVE_CUBIES.push(cur);
  }
}
function applyMoves(cube, moves) {
  let c = cube;
  for (const m of moves) c = multiplyCubie(c, MOVE_CUBIES[m]);
  return c;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function inverseCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) out.push((moves[i] / 3 | 0) * 3 + (2 - moves[i] % 3));
  return out;
}
const moveName = (m) => FACES[m / 3 | 0] + ['', '2', "'"][m % 3];

// ------------------------------------------------------------- facelet input
// Facelet indices follow the checker's net: face f occupies 9*f..9*f+8 in the
// order U R F D L B, each face read as seen from outside with U up.
function fromFacelets(s) {
  const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
  const CF = [
    [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
    [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
    [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
    [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
  ];
  const EF = [
    [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
    [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
    [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
  ];
  const CCOLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
  const ECOLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    const col1 = s[CF[i][(ori + 1) % 3]], col2 = s[CF[i][(ori + 2) % 3]];
    const j = CCOLOR.findIndex((cc) => cc[0] === s[CF[i][ori]] && cc[1] === col1 && cc[2] === col2);
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = ECOLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = ECOLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// --------------------------------------------------------------- coordinates
// twist: corner orientations of the first 7 corners in base 3 (2187 values).
// flip: edge orientations of the first 11 edges in base 2 (2048 values).
// slice: combinatorial rank of the positions of the 4 slice edges (495),
//        ranked so that slice edges sitting in the slice positions give 0.
// cornerPerm: factorial rank of the corner permutation (40320).
// In G1 only: slicePerm, the permutation of the slice edges inside the slice
// positions (24), and udPerm, the permutation of the 8 UD edges in their
// positions (40320).
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CORNER = 40320, N_SLICEPERM = 24, N_UD = 40320;
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 ? 1 : n === 0 ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }
function twistOf(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function flipOf(c) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + c.eo[i]; return f; }
function sliceOf(c) {
  const p = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) p.push(i);
  const q0 = 11 - p[3], q1 = 11 - p[2], q2 = 11 - p[1], q3 = 11 - p[0];
  return BINOM[q0][1] + BINOM[q1][2] + BINOM[q2][3] + BINOM[q3][4];
}
function permRank(p, n) {
  let rank = 0;
  for (let i = 0; i < n - 1; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++; rank += cnt * FACT[n - 1 - i]; }
  return rank;
}
function permUnrank(rank, n) {
  const p = new Array(n), avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) { const idx = (rank / FACT[n - 1 - i]) | 0; rank -= idx * FACT[n - 1 - i]; p[i] = avail.splice(idx, 1)[0]; }
  return p;
}
function cornerOf(c) { return permRank(c.cp, 8); }
function slicePermOf(c) { return permRank([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8], 4); }
function udOf(c) { return permRank(c.ep.slice(0, 8), 8); }

// Representative cubes: one concrete cube per coordinate value, used to build
// every coordinate move table by applying the 18 moves and re-extracting.
// This keeps each table consistent with the cubie model by construction.
function identityCube() { return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }; }
function repTwist(t) {
  const c = identityCube(); let sum = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; sum += c.co[i]; t = (t / 3) | 0; }
  c.co[7] = (3 - sum % 3) % 3; return c;
}
function repFlip(f) {
  const c = identityCube(); let sum = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = f % 2; sum += c.eo[i]; f = (f / 2) | 0; }
  c.eo[11] = sum % 2; return c;
}
function repSlice(s) {
  const c = identityCube();
  const q = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) { let n = 0; while (BINOM[n + 1][k] <= s) n++; q[k - 1] = n; s -= BINOM[n][k]; }
  const pos = [11 - q[3], 11 - q[2], 11 - q[1], 11 - q[0]];
  for (let i = 0; i < 12; i++) c.ep[i] = -1;
  pos.forEach((p, i) => { c.ep[p] = 8 + i; });
  let next = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] < 0) c.ep[i] = next++;
  return c;
}
function repCorner(r) { const c = identityCube(); c.cp = permUnrank(r, 8); return c; }
function repSlicePerm(r) { const c = identityCube(); const p = permUnrank(r, 4); for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + p[i]; return c; }
function repUD(r) { const c = identityCube(); const p = permUnrank(r, 8); for (let i = 0; i < 8; i++) c.ep[i] = p[i]; return c; }

function buildMoveTable(size, rep, extract) {
  const table = new Uint16Array(size * 18);
  for (let v = 0; v < size; v++) {
    const repCube = rep(v);
    for (let m = 0; m < 18; m++) table[v * 18 + m] = extract(multiplyCubie(repCube, MOVE_CUBIES[m]));
  }
  return table;
}
const twistMove = buildMoveTable(N_TWIST, repTwist, twistOf);
const flipMove = buildMoveTable(N_FLIP, repFlip, flipOf);
const sliceMove = buildMoveTable(N_SLICE, repSlice, sliceOf);
const cornerMove = buildMoveTable(N_CORNER, repCorner, cornerOf);
// Phase 2 moves: U and D turns of any power, half turns of R L F B.
const PHASE2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const slicePermMove = new Uint8Array(N_SLICEPERM * 10);
const udMove = new Uint16Array(N_UD * 10);
for (let v = 0; v < N_SLICEPERM; v++) PHASE2_MOVES.forEach((m, k) => { slicePermMove[v * 10 + k] = slicePermOf(multiplyCubie(repSlicePerm(v), MOVE_CUBIES[m])); });
for (let v = 0; v < N_UD; v++) PHASE2_MOVES.forEach((m, k) => { udMove[v * 10 + k] = udOf(multiplyCubie(repUD(v), MOVE_CUBIES[m])); });

// ------------------------------------------------------------ pruning tables
// BFS distances over product coordinates. A product transition is the pair of
// the factor transitions, because each factor depends on disjoint cubie data
// (or, for the phase 2 products, the shared factor is the slice permutation
// reached inside G1, where both factors are well defined).
function buildPruning(sizeA, moveA, nMovesA, sizeB, moveB, nMovesB, movesOf) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = dist[cur] + 1;
    for (let k = 0; k < movesOf.length; k++) {
      const m = movesOf[k];
      const na = moveA[a * nMovesA + (nMovesA === 18 ? m : k)];
      const nb = moveB[b * nMovesB + (nMovesB === 18 ? m : k)];
      const nxt = na * sizeB + nb;
      if (dist[nxt] === 255) { dist[nxt] = d; queue[tail++] = nxt; }
    }
  }
  return dist;
}
const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const distSliceTwist = buildPruning(N_SLICE, sliceMove, 18, N_TWIST, twistMove, 18, ALL_MOVES);
const distSliceFlip = buildPruning(N_SLICE, sliceMove, 18, N_FLIP, flipMove, 18, ALL_MOVES);
const distCornerSlice = buildPruning(N_CORNER, cornerMove, 18, N_SLICEPERM, slicePermMove, 10, PHASE2_MOVES);
const distUDSlice = buildPruning(N_UD, udMove, 10, N_SLICEPERM, slicePermMove, 10, PHASE2_MOVES);

// ------------------------------------------------------- orientation views
// The two-phase split favours whichever cube axis is vertical, so each cube
// is also attempted with the F/B axis and the R/L axis made vertical, by
// rotating the facelet string in space. Facelet positions and normals come
// from the net geometry; a rotation moves the facelet at (p, n) to
// (R p, R n), and a turn named in the rotated frame maps back through R^-1.
const FACE_NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const FACELET_POS = [], FACELET_NORM = [];
for (let fi = 0; fi < 6; fi++) {
  for (let row = 0; row < 3; row++) for (let col = 0; col < 3; col++) {
    let p;
    if (fi === 0) p = [col - 1, 1, row - 1];
    else if (fi === 1) p = [1, 1 - row, 1 - col];
    else if (fi === 2) p = [col - 1, 1 - row, 1];
    else if (fi === 3) p = [col - 1, -1, 1 - row];
    else if (fi === 4) p = [-1, 1 - row, col - 1];
    else p = [1 - col, 1 - row, -1];
    FACELET_POS.push(p); FACELET_NORM.push(FACE_NORMALS[fi]);
  }
}
const keyOf = (p, n) => p.join(',') + '|' + n.join(',');
const FACELET_INDEX = new Map();
for (let i = 0; i < 54; i++) FACELET_INDEX.set(keyOf(FACELET_POS[i], FACELET_NORM[i]), i);
function rotationPerm(rot) {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[FACELET_INDEX.get(keyOf(rot(FACELET_POS[i]), rot(FACELET_NORM[i])))] = i;
  return perm;
}
function faceFromNormal(n) { return FACE_NORMALS.findIndex((f) => f[0] === n[0] && f[1] === n[1] && f[2] === n[2]); }
const VIEWS = [
  { perm: null, unmap: (m) => m },
  { perm: rotationPerm(([x, y, z]) => [x, -z, y]), unmap: null },
  { perm: rotationPerm(([x, y, z]) => [-y, x, z]), unmap: null },
];
VIEWS[1].unmap = (m) => { const n = FACE_NORMALS[(m / 3) | 0]; const b = faceFromNormal([n[0], n[2], -n[1]]); return b * 3 + m % 3; };
VIEWS[2].unmap = (m) => { const n = FACE_NORMALS[(m / 3) | 0]; const b = faceFromNormal([n[1], -n[0], n[2]]); return b * 3 + m % 3; };
function applyPerm(s, perm) { const out = new Array(54); for (let i = 0; i < 54; i++) out[i] = s[perm[i]]; return out.join(''); }

// ------------------------------------------------------------------ searches
// Move-sequence pruning shared by both phases: on one axis, turns must come
// in increasing face order (U before D, R before L, F before B). Commuting
// turns make every skipped sequence reachable in the kept order at the same
// length, and same-face neighbours would merge into one turn.
const AXIS = [0, 1, 2, 0, 1, 2];
const BUDGET_OUT = Symbol('budget');
function charge(budget) { if (--budget.left < 0) throw BUDGET_OUT; }

// Phase 2: bounded DFS inside G1. Only totals strictly beating the incumbent
// are of interest, so the depth bound is set by the caller.
function searchPhase2(corner, ud, sp, maxDepth, path, budget) {
  function dfs(corner, ud, sp, g, prevFace) {
    charge(budget);
    if (corner === 0 && ud === 0 && sp === 0) return true;
    if (g === maxDepth) return false;
    const h = Math.max(distCornerSlice[corner * 24 + sp], distUDSlice[ud * 24 + sp]);
    if (h > maxDepth - g) return false;
    for (let k = 0; k < 10; k++) {
      const m = PHASE2_MOVES[k];
      const face = (m / 3) | 0;
      if (prevFace >= 0 && AXIS[face] === AXIS[prevFace] && face <= prevFace) continue;
      path.push(m);
      if (dfs(cornerMove[corner * 18 + m], udMove[ud * 10 + k], slicePermMove[sp * 10 + k], g + 1, face)) return true;
      path.pop();
    }
    return false;
  }
  return dfs(corner, ud, sp, 0, -1);
}

// Phase 1: enumerate every move sequence of the current bound length that
// lands in G1, shortest bound first, and offer each to phase 2.
function solveView(start, budget, best) {
  const twist0 = twistOf(start), flip0 = flipOf(start), slice0 = sliceOf(start);
  const h0 = Math.max(distSliceTwist[slice0 * N_TWIST + twist0], distSliceFlip[slice0 * N_FLIP + flip0]);
  const path1 = [];
  function dfs1(twist, flip, slice, g, bound, prevFace) {
    charge(budget);
    if (g === bound) {
      if (twist === 0 && flip === 0 && slice === 0) {
        const g1 = applyMoves(start, path1);
        const maxDepth = best.moves.length - path1.length - 1;
        if (maxDepth >= 0) {
          const corner = cornerOf(g1), ud = udOf(g1), sp = slicePermOf(g1);
          const h2 = Math.max(distCornerSlice[corner * 24 + sp], distUDSlice[ud * 24 + sp]);
          if (h2 <= maxDepth) {
            const path2 = [];
            for (let limit = h2; limit <= maxDepth; limit++) {
              if (searchPhase2(corner, ud, sp, limit, path2, budget)) {
                const candidate = path1.concat(path2);
                if (candidate.length < best.moves.length && isSolved(applyMoves(start, candidate))) best.moves = candidate;
                break;
              }
            }
          }
        }
      }
      return;
    }
    const h = Math.max(distSliceTwist[slice * N_TWIST + twist], distSliceFlip[slice * N_FLIP + flip]);
    if (h > bound - g) return;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (prevFace >= 0 && AXIS[face] === AXIS[prevFace] && face <= prevFace) continue;
      if (g === bound - 1 && PHASE2_MOVES.includes(m)) continue; // canonical split: phase 1 never ends on a phase 2 turn
      path1.push(m);
      dfs1(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], g + 1, bound, face);
      path1.pop();
    }
  }
  for (let bound = h0; bound < best.moves.length && bound <= 14; bound++) {
    try { dfs1(twist0, flip0, slice0, 0, bound, -1); } catch (e) { if (e === BUDGET_OUT) return; throw e; }
  }
}

// Solve one cube in all six views (3 vertical axes x normal/inverse). Every
// view only searches for totals beating the incumbent, and its node budget is
// a soft share of what is left, so later views inherit unspent budget.
const NODE_BUDGET_PER_CUBE = 30000000;
function solveCube(facelets) {
  const cube = fromFacelets(facelets);
  if (isSolved(cube)) return [];
  let bestMoves = null;
  let budgetLeft = NODE_BUDGET_PER_CUBE;
  let runsLeft = VIEWS.length * 2;
  for (const view of VIEWS) {
    const viewCube = view.perm === null ? cube : fromFacelets(applyPerm(facelets, view.perm));
    for (const inverse of [false, true]) {
      const target = inverse ? inverseCube(viewCube) : viewCube;
      const holder = { moves: new Array(bestMoves === null ? 64 : bestMoves.length).fill(0) };
      const share = Math.ceil(budgetLeft / runsLeft);
      const runBudget = { left: share };
      solveView(target, runBudget, holder);
      budgetLeft -= share - runBudget.left;
      runsLeft--;
      if (holder.moves.length < 64 && (bestMoves === null || holder.moves.length < bestMoves.length)) {
        let mapped = inverse ? invertMoves(holder.moves) : holder.moves;
        if (view.perm !== null) mapped = mapped.map(view.unmap);
        if ((bestMoves === null || mapped.length < bestMoves.length) && isSolved(applyMoves(cube, mapped))) bestMoves = mapped;
      }
      if (budgetLeft <= 0) break;
    }
    if (budgetLeft <= 0) break;
  }
  return bestMoves;
}

// ---------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const solution = solveCube(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solution === null ? '\n' : solution.map(moveName).join(' ') + '\n');
}

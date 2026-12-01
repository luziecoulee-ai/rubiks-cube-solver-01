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
// Mirror automorphism of the cube group (reflection through the L/R
// plane), verified mechanically against the move tables: corner
// permutations are conjugated by the L/R position swap with twists
// negated, edge permutations conjugated with flips preserved, and a move
// maps to the mirrored face with its power flipped. Solving the mirrored
// cube and mapping the solution back through phiMove gives a solution of
// the original cube from a genuinely different decomposition family.
const MIRROR_SC = [1, 0, 3, 2, 5, 4, 7, 6];
const MIRROR_SE = [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10];
const MIRROR_FACE = [0, 4, 2, 3, 1, 5];
function phiMove(m) { const p = m % 3; return MIRROR_FACE[(m / 3) | 0] * 3 + (p === 1 ? 1 : 2 - p); }
function phiCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = MIRROR_SC[c.cp[MIRROR_SC[i]]]; co[i] = (3 - c.co[MIRROR_SC[i]]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = MIRROR_SE[c.ep[MIRROR_SE[i]]]; eo[i] = c.eo[MIRROR_SE[i]]; }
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




// ------------------------------------------------------- corner distances
// Exact HTM distance of the corner state (cornerPerm x twist) for all states
// within depth 8; deeper states keep the sentinel 255, read as ">= 9". Used
// to cut phase 1 nodes whose corners cannot be finished within the total
// move target. 88,179,840 bytes.
const cornerDist = new Uint8Array(N_CORNER * N_TWIST).fill(255);
{
  cornerDist[0] = 0;
  let frontier = new Int32Array(1);
  frontier[0] = 0;
  for (let d = 0; d < 7; d++) {
    const next = new Int32Array((frontier.length <= 3000 ? frontier.length * 14 : frontier.length <= 300000 ? frontier.length * 8 : frontier.length * 5) + 64);
    let nLen = 0;
    for (let i = 0; i < frontier.length; i++) {
      const idx = frontier[i];
      const tw = idx % N_TWIST;
      const cp = (idx - tw) / N_TWIST;
      const cb = cp * 18, tb = tw * 18;
      for (let m = 0; m < 18; m++) {
        const nidx = cornerMove[cb + m] * N_TWIST + twistMove[tb + m];
        if (cornerDist[nidx] === 255) { cornerDist[nidx] = d + 1; next[nLen++] = nidx; }
      }
    }
    frontier = next.subarray(0, nLen);
    if (process.env.MEASURE === '1') console.log('corner depth', d + 1, 'states', nLen);
  }
}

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
const distTwistFlip = buildPruning(N_TWIST, twistMove, 18, N_FLIP, flipMove, 18, ALL_MOVES);

// Corner combination: the set of positions holding the four U-layer corners
// (identities 0..3), ranked colex over C(8,4) = 70 values. Coupled with the
// UD edge permutation and the corner permutation parity it gives a phase 2
// bound that ties corners to UD edges, which the two slicePerm tables miss
// (the raw analogue of min2phase's EPermCCombPPrun).
function combRankOfPositions(pos) {
  return BINOM[pos[0]][1] + BINOM[pos[1]][2] + BINOM[pos[2]][3] + BINOM[pos[3]][4];
}
function combOfPerm(cp) {
  const pos = [];
  for (let i = 0; i < 8; i++) if (cp[i] <= 3) pos.push(i);
  return combRankOfPositions(pos);
}
function permParity(p) {
  let par = 0;
  for (let i = 0; i < p.length; i++) for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) par ^= 1;
  return par;
}
const cornerCombOfCP = new Uint8Array(N_CORNER);
const parityOfCP = new Uint8Array(N_CORNER);
for (let r = 0; r < N_CORNER; r++) {
  const p = permUnrank(r, 8);
  cornerCombOfCP[r] = combOfPerm(p);
  parityOfCP[r] = permParity(p);
}
function repComb(c) {
  const pos = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) { let n = k - 1; while (BINOM[n + 1][k] <= c) n++; pos[k - 1] = n; c -= BINOM[n][k]; }
  const cube = identityCube();
  const rest = [];
  for (let i = 0; i < 8; i++) if (!pos.includes(i)) rest.push(i);
  pos.forEach((p, i) => { cube.cp[p] = i; });
  rest.forEach((p, i) => { cube.cp[p] = 4 + i; });
  return cube;
}
const combMove = new Uint8Array(70 * 10);
for (let c = 0; c < 70; c++) PHASE2_MOVES.forEach((m, k) => { combMove[c * 10 + k] = combOfPerm(multiplyCubie(repComb(c), MOVE_CUBIES[m]).cp); });
const combParityMove = new Uint16Array(140 * 10);
for (let c = 0; c < 70; c++) for (let par = 0; par < 2; par++) PHASE2_MOVES.forEach((m, k) => {
  combParityMove[(c * 2 + par) * 10 + k] = combMove[c * 10 + k] * 2 + (par ^ permParity(MOVE_CUBIES[m].cp));
});
const distUDCombP = buildPruning(N_UD, udMove, 10, 140, combParityMove, 10, PHASE2_MOVES);
// Combined phase 2 lower bound: the two slicePerm tables, the UD x corner
// combination/parity table, and that table again on the inverse state (the
// projection is not inversion-invariant, so the inverse query can be
// strictly stronger).
// ------------------------------------------- symmetry-reduced exact table
// Exact phase 1 distances to depth 8, quotiented by the 16 symmetries of
// the cube that preserve the UD axis: 8 rotations acting by conjugation,
// each optionally composed with the L/R mirror automorphism phiCube. All
// cosets in one orbit share their phase 1 distance, so one entry per
// orbit suffices (8,639,090 orbits to depth 8). The canonical form of a
// coset is found through per-(slice, flip) representative tables, so a
// lookup is a few array reads plus a short binary search in the bucket
// of the canonical (slice, flip). A coset absent from the table is at
// distance >= 9 and the lookup returns 9. Used at rem === 8 in dfs1,
// where the depth 7 table can never prune but this one still can.
// ORBIT_OFF=1 skips the build (lookup returns 0) for A/B measurement.
const ORBIT_OFF = process.env.ORBIT_OFF === '1';
const N_PAIR = N_SLICE * N_FLIP;
const orbitOff = new Int32Array(N_PAIR + 1);
let orbitTw = new Uint16Array(0);
let orbitDist = new Uint8Array(0);
let orbitPairRep = new Int32Array(0);
let orbitPairActOff = new Int32Array(0);
let orbitPairActs = new Int8Array(0);
let orbitTwAct = [];
function orbitLB(tw, fl, sl) {
  const pk = sl * N_FLIP + fl;
  let twBest = Infinity;
  for (let i = orbitPairActOff[pk]; i < orbitPairActOff[pk + 1]; i++) {
    const t = orbitTwAct[orbitPairActs[i]][tw];
    if (t < twBest) twBest = t;
  }
  const ci = orbitPairRep[pk] * N_TWIST + twBest;
  const b = (ci / N_TWIST) | 0, twr = ci % N_TWIST;
  let lo = orbitOff[b];
  const hi = orbitOff[b + 1];
  let end = hi;
  while (lo < end) { const mid = (lo + end) >> 1; if (orbitTw[mid] < twr) lo = mid + 1; else end = mid; }
  if (lo < hi && orbitTw[lo] === twr) return orbitDist[lo];
  return 9;
}
const OC_SIZE = 1 << 17, OC_MASK = OC_SIZE - 1;
const ocKey = new Uint32Array(OC_SIZE).fill(4294967295);
const ocVal = new Uint8Array(OC_SIZE);
if (!ORBIT_OFF) {
  // The 8 rotations, as cubies built from the facelet geometry (positions
  // of corners and edges in a right-handed frame, y = UD axis).
  const oCornerPos = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
  const oEdgePos = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
  const rotCubies = [];
  for (const sy of [1, -1]) for (const swap of [0, 1]) for (const sx of [1, -1]) for (const sz of [1, -1]) {
    const M = (v) => swap === 0 ? [sx * v[0], sy * v[1], sz * v[2]] : [sx * v[2], sy * v[1], sz * v[0]];
    const c1 = M([1, 0, 0]), c2 = M([0, 1, 0]), c3 = M([0, 0, 1]);
    const det = c1[0] * (c2[1] * c3[2] - c2[2] * c3[1]) - c1[1] * (c2[0] * c3[2] - c2[2] * c3[0]) + c1[2] * (c2[0] * c3[1] - c2[1] * c3[0]);
    if (det !== 1) continue;
    const S = { cp: new Array(8), co: [0, 0, 0, 0, 0, 0, 0, 0], ep: new Array(12), eo: new Array(12).fill(0) };
    const findPos = (list, v) => list.findIndex((p) => p[0] === v[0] && p[1] === v[1] && p[2] === v[2]);
    for (let j = 0; j < 8; j++) S.cp[findPos(oCornerPos, M(oCornerPos[j]))] = j;
    for (let j = 0; j < 12; j++) {
      const i = findPos(oEdgePos, M(oEdgePos[j]));
      S.ep[i] = j;
      const dRef = j <= 7 ? [0, Math.sign(oEdgePos[j][1]), 0] : [0, 0, Math.sign(oEdgePos[j][2])];
      const md = M(dRef);
      S.eo[i] = j <= 7 ? (md[1] !== 0 ? 0 : 1) : (md[2] !== 0 ? 0 : 1);
    }
    rotCubies.push(S);
  }
  const rotInv = rotCubies.map((s) => inverseCube(s));
  // Coordinate actions of the rotations. Twist and slice by direct
  // conjugation of representatives; flip through the composition formula
  // eo'[to] = S.eo[C.ep[Sinv.ep[to]]] + C.eo[Sinv.ep[to]] + Sinv.eo[to],
  // where for fixed (rotation, slice) the first and third terms are
  // constants and the middle term permutes the flip bits (bit 11 of a
  // flip coordinate is the parity of the other eleven).
  const flipParity = new Uint8Array(N_FLIP);
  for (let v = 1; v < N_FLIP; v++) flipParity[v] = flipParity[v >> 1] ^ (v & 1);
  const twRot = [], flRot = [], slRot = [];
  for (let g = 0; g < 8; g++) {
    const S = rotCubies[g], Si = rotInv[g];
    const conj = (c) => multiplyCubie(multiplyCubie(S, c), Si);
    const tt = new Uint16Array(N_TWIST), tf = new Uint16Array(N_PAIR), ts = new Uint16Array(N_SLICE);
    for (let v = 0; v < N_TWIST; v++) tt[v] = twistOf(conj(repTwist(v)));
    for (let v = 0; v < N_SLICE; v++) ts[v] = sliceOf(conj(repSlice(v)));
    for (let sl = 0; sl < N_SLICE; sl++) {
      const E = repSlice(sl).ep;
      const P = new Int8Array(12), Q = new Int8Array(12);
      for (let to = 0; to < 12; to++) { P[to] = Si.ep[to]; Q[to] = (S.eo[E[P[to]]] + Si.eo[to]) & 1; }
      // The map fl -> out is affine over GF(2): out = base ^ (XOR of the
      // per-input-bit masks) ^ (parity ? Mpar : 0). Two small split tables
      // (edge positions 0..5 and 6..10) turn each entry into 3 lookups.
      let base = 0;
      const M = new Int32Array(11);
      let Mpar = 0;
      for (let i = 0; i < 11; i++) {
        base |= Q[i] << (10 - i);
        if (P[i] < 11) M[P[i]] |= 1 << (10 - i); else Mpar |= 1 << (10 - i);
      }
      const Tlo = new Int32Array(64), Thi = new Int32Array(32);
      const Mlo = [M[5], M[4], M[3], M[2], M[1], M[0]];
      for (let v = 1; v < 64; v++) { const b = v & -v; Tlo[v] = Tlo[v ^ b] ^ Mlo[31 - Math.clz32(b)]; }
      const Mhi = [M[10], M[9], M[8], M[7], M[6]];
      for (let v = 1; v < 32; v++) { const b = v & -v; Thi[v] = Thi[v ^ b] ^ Mhi[31 - Math.clz32(b)]; }
      for (let fl = 0; fl < N_FLIP; fl++) {
        tf[sl * N_FLIP + fl] = base ^ Tlo[fl >> 5] ^ Thi[fl & 31] ^ (flipParity[fl] ? Mpar : 0);
      }
    }
    twRot.push(tt); flRot.push(tf); slRot.push(ts);
  }
  // Coordinate actions of the mirror (phiCube): each coordinate depends
  // only on its own value.
  const twPhi = new Uint16Array(N_TWIST), flPhi = new Uint16Array(N_FLIP), slPhi = new Uint16Array(N_SLICE);
  for (let v = 0; v < N_TWIST; v++) twPhi[v] = twistOf(phiCube(repTwist(v)));
  for (let v = 0; v < N_FLIP; v++) flPhi[v] = flipOf(phiCube(repFlip(v)));
  for (let v = 0; v < N_SLICE; v++) slPhi[v] = sliceOf(phiCube(repSlice(v)));
  // The 16 actions: 0..7 rotations, 8..15 rotation after mirror.
  const flAct = [];
  orbitTwAct = [];
  const slAct = [];
  for (let a = 0; a < 16; a++) {
    const g = a % 8, mir = a >= 8;
    const tt = new Uint16Array(N_TWIST), tf = new Uint16Array(N_PAIR), ts = new Uint16Array(N_SLICE);
    for (let v = 0; v < N_TWIST; v++) tt[v] = mir ? twRot[g][twPhi[v]] : twRot[g][v];
    for (let v = 0; v < N_SLICE; v++) ts[v] = mir ? slRot[g][slPhi[v]] : slRot[g][v];
    for (let sl = 0; sl < N_SLICE; sl++) for (let fl = 0; fl < N_FLIP; fl++) {
      tf[sl * N_FLIP + fl] = mir ? flRot[g][slPhi[sl] * N_FLIP + flPhi[fl]] : flRot[g][sl * N_FLIP + fl];
    }
    orbitTwAct.push(tt); flAct.push(tf); slAct.push(ts);
  }
  // Per-pair canonical representatives: the smallest (slice, flip) a
  // pair can be carried to, and the actions achieving it (usually one).
  orbitPairRep = new Int32Array(N_PAIR);
  orbitPairActOff = new Int32Array(N_PAIR + 1);
  orbitPairActs = new Int8Array(N_PAIR * 2);
  {
    let flatLen = 0;
    for (let pk = 0; pk < N_PAIR; pk++) {
      const sl = (pk / N_FLIP) | 0;
      let bestPair = Infinity;
      const acts = [];
      for (let a = 0; a < 16; a++) {
        const p = slAct[a][sl] * N_FLIP + flAct[a][pk];
        if (p < bestPair) { bestPair = p; acts.length = 0; acts.push(a); }
        else if (p === bestPair) acts.push(a);
      }
      orbitPairRep[pk] = bestPair;
      orbitPairActOff[pk] = flatLen;
      for (const a of acts) orbitPairActs[flatLen++] = a;
    }
    orbitPairActOff[N_PAIR] = flatLen;
  }
  // Rank the canonical pairs (pairs that are their own representative)
  // so the BFS can use a compact bitmap instead of a hash table.
  const pairRank = new Int32Array(N_PAIR).fill(-1);
  let nCanonPairs = 0;
  for (let pk = 0; pk < N_PAIR; pk++) if (orbitPairRep[pk] === pk) pairRank[pk] = nCanonPairs++;
  const canonIdx = (tw, fl, sl) => {
    const pk = sl * N_FLIP + fl;
    let twBest = Infinity;
    for (let i = orbitPairActOff[pk]; i < orbitPairActOff[pk + 1]; i++) {
      const t = orbitTwAct[orbitPairActs[i]][tw];
      if (t < twBest) twBest = t;
    }
    return orbitPairRep[pk] * N_TWIST + twBest;
  };
  // BFS over canonical cosets to depth 8, then the bucketed store.
  const foundIdx = new Uint32Array(9000000);
  const foundDist = new Uint8Array(9000000);
  let nFound = 0;
  {
    const seen = new Uint8Array(Math.ceil(nCanonPairs * N_TWIST / 8));
    const seenSet = (rIdx) => {
      const byte = rIdx >>> 3, bit = 1 << (rIdx & 7);
      if ((seen[byte] & bit) !== 0) return false;
      seen[byte] |= bit;
      return true;
    };
    seenSet(pairRank[0] * N_TWIST);
    foundIdx[nFound] = 0; foundDist[nFound] = 0; nFound++;
    let frontier = new Uint32Array(1); frontier[0] = 0;
    for (let d = 0; d < 8; d++) {
      const next = new Uint32Array(frontier.length * 16 + 64);
      let nLen = 0;
      for (let i = 0; i < frontier.length; i++) {
        const idx = frontier[i];
        const tw = idx % N_TWIST, t1 = (idx - tw) / N_TWIST, fl = t1 % N_FLIP, sl = (t1 - fl) / N_FLIP;
        const tb = tw * 18, fb = fl * 18, sb = sl * 18;
        for (let m = 0; m < 18; m++) {
          const tw2 = twistMove[tb + m], fl2 = flipMove[fb + m], sl2 = sliceMove[sb + m];
          const pk2 = sl2 * N_FLIP + fl2;
          let twBest = Infinity;
          for (let j = orbitPairActOff[pk2]; j < orbitPairActOff[pk2 + 1]; j++) {
            const t = orbitTwAct[orbitPairActs[j]][tw2];
            if (t < twBest) twBest = t;
          }
          const cp = orbitPairRep[pk2];
          if (seenSet(pairRank[cp] * N_TWIST + twBest)) {
            const ci = cp * N_TWIST + twBest;
            next[nLen++] = ci; foundIdx[nFound] = ci; foundDist[nFound] = d + 1; nFound++;
          }
        }
      }
      frontier = next.subarray(0, nLen);
    }
  }
  orbitTw = new Uint16Array(nFound);
  orbitDist = new Uint8Array(nFound);
  {
    const counts = new Int32Array(N_PAIR);
    for (let i = 0; i < nFound; i++) counts[(foundIdx[i] / N_TWIST) | 0]++;
    let acc = 0;
    for (let b = 0; b < counts.length; b++) { orbitOff[b] = acc; acc += counts[b]; }
    orbitOff[counts.length] = acc;
    const cursor = Int32Array.from(orbitOff.subarray(0, counts.length));
    for (let i = 0; i < nFound; i++) {
      const idx = foundIdx[i];
      const pos = cursor[(idx / N_TWIST) | 0]++;
      orbitTw[pos] = idx % N_TWIST;
      orbitDist[pos] = foundDist[i];
    }
    for (let b = 0; b < counts.length; b++) {
      const lo = orbitOff[b], hi = orbitOff[b + 1];
      for (let i = lo + 1; i < hi; i++) {
        const tv = orbitTw[i], dv = orbitDist[i];
        let j = i - 1;
        while (j >= lo && orbitTw[j] > tv) { orbitTw[j + 1] = orbitTw[j]; orbitDist[j + 1] = orbitDist[j]; j--; }
        orbitTw[j + 1] = tv; orbitDist[j + 1] = dv;
      }
    }
  }
}

function hPhase2(corner, ud, sp) {
  const comb = cornerCombOfCP[corner], par = parityOfCP[corner];
  let h = Math.max(distCornerSlice[corner * 24 + sp], distUDSlice[ud * 24 + sp], distUDCombP[ud * 140 + comb * 2 + par]);
  return h;
}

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
// A view is a change of coordinate frame: rotate the sticker positions AND
// relabel the colors so the rotated centers land on the fixed U/R/F/D/L/B
// centers again. Without the relabeling the rotated facelets parse to an
// impossible cubie state (corner and edge parity disagree), and no search
// in that frame can ever find a solution.
const FACE_NAMES = 'URFDLB';
function viewFacelets(facelets, view) {
  if (view.perm === null) return facelets;
  const f = applyPerm(facelets, view.perm);
  const relabel = {};
  for (let i = 0; i < 6; i++) relabel[f[i * 9 + 4]] = FACE_NAMES[i];
  let out = '';
  for (let i = 0; i < 54; i++) out += relabel[f[i]];
  return out;
}

// ------------------------------------------------------------------ searches
// Move-sequence pruning shared by both phases: on one axis, turns must come
// in increasing face order (U before D, R before L, F before B). Commuting
// turns make every skipped sequence reachable in the kept order at the same
// length, and same-face neighbours would merge into one turn.
const AXIS = [0, 1, 2, 0, 1, 2];
const BUDGET_OUT = Symbol('budget');
function charge(budget) { if (--budget.left < 0) throw BUDGET_OUT; }

// Phase 2: bounded DFS inside G1. Only totals strictly beating the incumbent
// are of interest, so the depth bound is set by the caller. A transposition
// table (memo) records, per (corner, ud, slicePerm, previous face), the
// largest remaining depth already proven insufficient; phase 1 reaches the
// same G1 states through many prefixes, so this prunes repeat work across
// endpoints and across the iterative-deepening limits. Children are tried
// in increasing child-heuristic order via per-depth scratch arrays.
const IS_P2 = new Array(18).fill(false);
for (const m of PHASE2_MOVES) IS_P2[m] = true;
const P2_SCRATCH_H = new Int16Array(32 * 10);
const P2_SCRATCH_K = new Int8Array(32 * 10);
function searchPhase2(corner, ud, sp, maxDepth, path, budget, memo) {
  if (memo.size > 500000) memo.clear(); // failure cache only; clearing is sound and caps memory
  function dfs(corner, ud, sp, g, prevFace) {
    charge(budget);
    if (corner === 0 && ud === 0 && sp === 0) return true;
    const remaining = maxDepth - g;
    if (remaining === 0) return false;
    const key = ((corner * 40320 + ud) * 24 + sp) * 7 + prevFace + 1;
    if ((memo.get(key) ?? -1) >= remaining) return false;
    const h = hPhase2(corner, ud, sp);
    if (h > remaining) {
      if (h - 1 > (memo.get(key) ?? -1)) memo.set(key, h - 1);
      return false;
    }
    const base = g * 10;
    let n = 0;
    for (let k = 0; k < 10; k++) {
      const m = PHASE2_MOVES[k];
      const face = (m / 3) | 0;
      if (prevFace >= 0 && AXIS[face] === AXIS[prevFace] && face <= prevFace) continue;
      const nc = cornerMove[corner * 18 + m], nu = udMove[ud * 10 + k], ns = slicePermMove[sp * 10 + k];
      P2_SCRATCH_H[base + n] = hPhase2(nc, nu, ns);
      P2_SCRATCH_K[base + n] = k;
      n++;
    }
    for (let i = 1; i < n; i++) {
      const hv = P2_SCRATCH_H[base + i], kv = P2_SCRATCH_K[base + i];
      let j = i - 1;
      while (j >= 0 && P2_SCRATCH_H[base + j] > hv) { P2_SCRATCH_H[base + j + 1] = P2_SCRATCH_H[base + j]; P2_SCRATCH_K[base + j + 1] = P2_SCRATCH_K[base + j]; j--; }
      P2_SCRATCH_H[base + j + 1] = hv; P2_SCRATCH_K[base + j + 1] = kv;
    }
    for (let i = 0; i < n; i++) {
      if (P2_SCRATCH_H[base + i] > remaining - 1) break;
      const k = P2_SCRATCH_K[base + i];
      const m = PHASE2_MOVES[k];
      path.push(m);
      if (dfs(cornerMove[corner * 18 + m], udMove[ud * 10 + k], slicePermMove[sp * 10 + k], g + 1, (m / 3) | 0)) return true;
      path.pop();
    }
    if (remaining > (memo.get(key) ?? -1)) memo.set(key, remaining);
    return false;
  }
  return dfs(corner, ud, sp, 0, -1);
}

// Phase 1: enumerate every move sequence of the current bound length that
// lands in G1, shortest bound first, and offer each to phase 2.
function solveView(start, budget, best, p2cap, singleCall, maxBound) {
  const twist0 = twistOf(start), flip0 = flipOf(start), slice0 = sliceOf(start), corner0 = cornerOf(start);
  const h0 = Math.max(distSliceTwist[slice0 * N_TWIST + twist0], distSliceFlip[slice0 * N_FLIP + flip0], distTwistFlip[twist0 * N_FLIP + flip0], orbitLB(twist0, flip0, slice0));
  const path1 = [];
  const memo = new Map();
  function dfs1(twist, flip, slice, corner, g, bound, prevFace) {
    charge(budget);
    if (g === bound) {
      if (twist === 0 && flip === 0 && slice === 0) {
        const g1 = applyMoves(start, path1);
        const maxDepth = Math.min(best.moves.length - path1.length - 1, p2cap);
        if (maxDepth >= 0) {
          const corner = cornerOf(g1), ud = udOf(g1), sp = slicePermOf(g1);
          const h2 = hPhase2(corner, ud, sp);
          if (h2 <= maxDepth) {
            const path2 = [];
            if (singleCall) {
              if (searchPhase2(corner, ud, sp, Math.min(maxDepth, h2 + 3), path2, budget, memo)) {
                const candidate = path1.concat(path2);
                if (candidate.length < best.moves.length && isSolved(applyMoves(start, candidate))) best.moves = candidate;
              }
            } else {
              for (let limit = h2; limit <= maxDepth; limit++) {
                if (searchPhase2(corner, ud, sp, limit, path2, budget, memo)) {
                  const candidate = path1.concat(path2);
                  if (candidate.length < best.moves.length && isSolved(applyMoves(start, candidate))) best.moves = candidate;
                  break;
                }
              }
            }
          }
        }
      }
      return;
    }
    let h = distSliceTwist[slice * N_TWIST + twist];
    const hB = distSliceFlip[slice * N_FLIP + flip];
    if (hB > h) h = hB;
    const hC = distTwistFlip[twist * N_FLIP + flip];
    if (hC > h) h = hC;
    const rem = bound - g;
    if (h > rem) return;
    if (rem >= 4 && rem <= 8) {
      const sidx = (slice * N_FLIP + flip) * N_TWIST + twist;
      const ch = Math.imul(sidx, 2654435761) >>> 15 & OC_MASK;
      if (ocKey[ch] === sidx) { if (ocVal[ch] > rem) return; }
      else {
        const od = orbitLB(twist, flip, slice);
        ocKey[ch] = sidx; ocVal[ch] = od;
        if (od > rem) return;
      }
    }
    const tRem = best.moves.length - 1 - g;
    if (tRem <= 7) {
      const cd = cornerDist[corner * N_TWIST + twist];
      if ((cd === 255 ? 8 : cd) > tRem) return;
    }
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (prevFace >= 0 && AXIS[face] === AXIS[prevFace] && face <= prevFace) continue;
      if (g === bound - 1 && IS_P2[m]) continue; // canonical split: phase 1 never ends on a phase 2 turn
      path1.push(m);
      dfs1(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], cornerMove[corner * 18 + m], g + 1, bound, face);
      path1.pop();
    }
  }
  for (let bound = h0; bound < best.moves.length && bound <= maxBound; bound++) {
    try { dfs1(twist0, flip0, slice0, corner0, 0, bound, -1); } catch (e) { if (e === BUDGET_OUT) return; throw e; }
  }
}

// Solve one cube in all six views (3 vertical axes x normal/inverse). Every
// view only searches for totals beating the incumbent, and its node budget is
// a soft share of what is left, so later views inherit unspent budget. The
// per-cube allowance comes out of one node pool shared by the whole set, so
// nodes an easy cube does not spend flow to the harder ones. A cube already
// solved in 15 or fewer stops early: the remaining gain is small next to
// what the same nodes buy on a 20-move cube.
const TOTAL_NODE_BUDGET = Number(process.env.TOTAL_BUDGET ?? 150000000);
const BASE_PER_CUBE = Number(process.env.BASE_BUDGET ?? 8000000);
function solveCube(facelets, allowance, initialBest, stopAt, p2cap, singleCall, mirror, maxBound, udOnly) {
  const cube = fromFacelets(facelets);
  if (isSolved(cube)) return { moves: [], used: 0 };
  let bestMoves = initialBest;
  let budgetLeft = allowance;
  const runs = [];
  if (mirror) {
    const mc = phiCube(cube);
    runs.push({ target: mc, unmap: (ms) => ms.map(phiMove) });
    runs.push({ target: inverseCube(mc), unmap: (ms) => invertMoves(ms).map(phiMove) });
  } else if (udOnly) {
    runs.push({ target: cube, unmap: (ms) => ms });
    runs.push({ target: inverseCube(cube), unmap: (ms) => invertMoves(ms) });
  } else {
    for (const view of VIEWS) {
      const viewCube = view.perm === null ? cube : fromFacelets(viewFacelets(facelets, view));
      for (const inverse of [false, true]) {
        runs.push({
          target: inverse ? inverseCube(viewCube) : viewCube,
          unmap: (ms) => {
            let mapped = inverse ? invertMoves(ms) : ms;
            if (view.perm !== null) mapped = mapped.map(view.unmap);
            return mapped;
          },
        });
      }
    }
  }
  let runsLeft = runs.length;
  for (const run of runs) {
    const holder = { moves: new Array(bestMoves === null ? 64 : bestMoves.length).fill(0) };
    const share = Math.ceil(budgetLeft / runsLeft);
    const runBudget = { left: share };
    solveView(run.target, runBudget, holder, p2cap, singleCall, maxBound);
    budgetLeft -= share - runBudget.left;
    runsLeft--;
    if (holder.moves.length < 64 && (bestMoves === null || holder.moves.length < bestMoves.length)) {
      const mapped = run.unmap(holder.moves);
      if ((bestMoves === null || mapped.length < bestMoves.length) && isSolved(applyMoves(cube, mapped))) bestMoves = mapped;
    }
    if (budgetLeft <= 0 || (bestMoves !== null && bestMoves.length <= stopAt)) break;
  }
  return { moves: bestMoves, used: allowance - budgetLeft };
}


// ------------------------------------------------------------ premove pass
// Premove families: solutions of the form Y1 Y2 X with |X| = k, found by
// solving D = X * T (T = the target cube in some view frame, or its inverse)
// with the ordinary two-phase search capped at bound baseBound - k, then
// appending X (and inverting the whole candidate for the inverse direction).
// X is enumerated in application order under the usual axis normalisation;
// families whose first appended move is a phase 2 move of the frame axis are
// skipped, because phase 2 could have played it (family k - 1 covers it).
const IDENTITY_CUBE = fromFacelets('UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB');
function premovePass(cube, facelets, incumbent, allowance, baseBound, kMin, kMax, views) {
  let best = incumbent;
  const budget = { left: allowance };
  const frames = [];
  for (const view of views) {
    const vc = view.perm === null ? cube : fromFacelets(viewFacelets(facelets, view));
    for (const inverse of [false, true]) frames.push({ view, inverse, T: inverse ? inverseCube(vc) : vc });
  }
  for (let k = kMin; k <= kMax; k++) {
    if (best.length <= 16 || budget.left <= 0) break;
    const maxBound = baseBound - k;
    for (const frame of frames) {
      if (best.length <= 16 || budget.left <= 0) break;
      const { view, inverse, T } = frame;
      const X = [];
      const gen = (xcube, prevFace) => {
        if (budget.left <= 0) return;
        if (X.length === k) {
          const D = multiplyCubie(xcube, T);
          const tw = twistOf(D), fl = flipOf(D), sl = sliceOf(D);
          let lb = distSliceTwist[sl * N_TWIST + tw];
          const lb2 = distSliceFlip[sl * N_FLIP + fl];
          if (lb2 > lb) lb = lb2;
          const lb3 = distTwistFlip[tw * N_FLIP + fl];
          if (lb3 > lb) lb = lb3;
          const ex = orbitLB(tw, fl, sl);
          if (ex > lb) lb = ex;
          if (lb > maxBound) return;
          const holder = { moves: new Array(best.length - k).fill(0) };
          solveView(D, budget, holder, 99, true, maxBound);
          if (holder.moves.length < best.length - k) {
            let cand = holder.moves.concat(X);
            if (inverse) cand = invertMoves(cand);
            if (view.perm !== null) cand = cand.map(view.unmap);
            if (cand.length < best.length && isSolved(applyMoves(cube, cand))) best = cand;
          }
          return;
        }
        for (let m = 0; m < 18; m++) {
          const face = (m / 3) | 0;
          if (prevFace >= 0 && AXIS[face] === AXIS[prevFace] && face <= prevFace) continue;
          if (X.length === 0 && IS_P2[m]) continue;
          X.push(m);
          gen(applyMoves(xcube, [m]), face);
          X.pop();
          if (budget.left <= 0) return;
        }
      };
      gen(IDENTITY_CUBE, -1);
    }
  }
  return { moves: best, used: allowance - budget.left };
}

// ---------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const faceletsById = new Map();
for (const id of ids) faceletsById.set(id, readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());

if (process.env.MEASURE === '1') {
  const cube = fromFacelets(faceletsById.get(ids[0]));
  const tw0 = twistOf(cube), fl0 = flipOf(cube), sl0 = sliceOf(cube);
  for (const bound of [11, 12, 13]) {
    let nodes = 0;
    const t0 = Date.now();
    const cnt = (twist, flip, slice, g, prevFace) => {
      nodes++;
      if (g === bound) return;
      const h = Math.max(distSliceTwist[slice * N_TWIST + twist], distSliceFlip[slice * N_FLIP + flip], distTwistFlip[twist * N_FLIP + flip], orbitLB(twist, flip, slice));
      if (h > bound - g) return;
      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (prevFace >= 0 && AXIS[face] === AXIS[prevFace] && face <= prevFace) continue;
        if (g === bound - 1 && IS_P2[m]) continue;
        cnt(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], g + 1, face);
      }
    };
    cnt(tw0, fl0, sl0, 0, -1);
    console.log(`bound ${bound}: ${nodes} nodes, ${Date.now() - t0} ms (orbit ${ORBIT_OFF ? 'OFF' : 'ON'})`);
  }
  process.exit(0);
}
// v36: Fable proposal 1 -- search in ascending outer length a, all frames.
// Cheap initial solutions first (bound 11, UD only), then the full a<=12
// range (k=0 via solveCube on all frames, k=1..4 via premovePass), then
// a=13 with whatever pool remains, worst cubes first throughout.
let poolLeft = TOTAL_NODE_BUDGET;
const bestById = new Map();
for (const id of ids) {
  let r = solveCube(faceletsById.get(id), 1500000, null, 15, 99, true, false, 11, true);
  poolLeft -= r.used;
  if (r.moves === null || r.moves === undefined) {
    r = solveCube(faceletsById.get(id), BASE_PER_CUBE, null, 15, 99, true, false, 13, true);
    poolLeft -= r.used;
  }
  bestById.set(id, r.moves);
  if (process.env.REPORT === '1') console.error(`init ${id}: -> ${r.moves?.length} (used ${r.used}, pool ${poolLeft})`);
}
function worstFirst(list) {
  return list
    .filter((id) => { const m = bestById.get(id); return m !== null && m !== undefined; })
    .sort((a, b) => bestById.get(b).length - bestById.get(a).length);
}
for (const id of worstFirst(ids.filter((id) => bestById.get(id)?.length >= 16))) {
  if (poolLeft <= 0) break;
  const share = Math.min(poolLeft, 8000000);
  const { moves, used } = solveCube(faceletsById.get(id), share, bestById.get(id), 15, 99, true, false, 12, false);
  poolLeft -= used;
  if (moves !== null && moves !== undefined && moves.length < bestById.get(id).length) bestById.set(id, moves);
  if (process.env.REPORT === '1') console.error(`a12k0 ${id}: -> ${moves?.length} (used ${used}, pool ${poolLeft})`);
}
for (const id of worstFirst(ids.filter((id) => bestById.get(id)?.length >= 16))) {
  if (poolLeft <= 0) break;
  const share = Math.min(poolLeft, 25000000);
  const { moves, used } = premovePass(fromFacelets(faceletsById.get(id)), faceletsById.get(id), bestById.get(id), share, 12, 1, 4, VIEWS);
  poolLeft -= used;
  if (moves !== null && moves.length < bestById.get(id).length) bestById.set(id, moves);
  if (process.env.REPORT === '1') console.error(`a12pre ${id}: -> ${moves?.length} (used ${used}, pool ${poolLeft})`);
}
for (const id of worstFirst(ids.filter((id) => bestById.get(id)?.length >= 17))) {
  if (poolLeft <= 0) break;
  const share = Math.min(poolLeft, 12000000);
  const { moves, used } = solveCube(faceletsById.get(id), share, bestById.get(id), 0, 99, true, false, 13, false);
  poolLeft -= used;
  if (moves !== null && moves !== undefined && moves.length < bestById.get(id).length) bestById.set(id, moves);
  if (process.env.REPORT === '1') console.error(`a13k0 ${id}: -> ${moves?.length} (used ${used}, pool ${poolLeft})`);
}
for (const id of worstFirst(ids.filter((id) => bestById.get(id)?.length >= 17))) {
  if (poolLeft <= 0) break;
  const share = Math.min(poolLeft, 40000000);
  const { moves, used } = premovePass(fromFacelets(faceletsById.get(id)), faceletsById.get(id), bestById.get(id), share, 13, 1, 4, VIEWS);
  poolLeft -= used;
  if (moves !== null && moves.length < bestById.get(id).length) bestById.set(id, moves);
  if (process.env.REPORT === '1') console.error(`a13pre ${id}: -> ${moves?.length} (used ${used}, pool ${poolLeft})`);
}
for (const id of ids) {
  const moves = bestById.get(id);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves === null || moves === undefined ? '\n' : moves.map(moveName).join(' ') + '\n');
}

/*
 * Rubik's Cube solver core (WebAssembly).
 *
 * Two-phase (Kociemba) search pushed past the first solution:
 *  - each cube is searched in six views (three whole-cube rotations, each
 *    also inverted; the views are length-preserving bijections, so a bound
 *    proven in one view holds for the cube),
 *  - for a total move bound B, phase 1 is iterated by exact depth and
 *    every fresh arrival in the subgroup <U,D,R2,L2,F2,B2> is finished
 *    with an optimal phase-2 search,
 *  - phase 2 is IDA* closed by a meet-in-the-middle table of every
 *    subgroup state within eight moves of solved,
 *  - pruning comes from exact BFS tables (twist/slice, flip/slice,
 *    twist/flip, corner/slice-perm, edge/slice-perm, corner-permutation distance)
 *    plus an exact phase-1 distance ball around the subgroup,
 *  - searches are resumable: one deterministic node budget is spent in
 *    ladder rounds across cubes and views, cheapest shortenings first.
 *
 * No clock and no randomness: the node counter is the only budget, so two
 * runs write identical answers. The JavaScript wrapper (main.ts) parses
 * facelets, builds the six views per cube, calls solve_set, and maps the
 * returned moves back to the original orientation.
 *
 * Cube model (Kociemba cubies): corners URF UFL ULB UBR DFR DLF DBL DRB,
 * edges UR UF UL UB DR DF DL DB FR FL BL BR. A move is face*3+power with
 * faces U0 R1 F2 D3 L4 B5 and power 0=quarter, 1=half, 2=quarter'.
 * Coordinates: twist 2187, flip 2048, slice 495 (solved 494),
 * corner perm 40320, UD-edge perm 40320, slice perm 24.
 */

#include <stdint.h>
#include <stddef.h>

#define MAX_PHASE1 14
#define BALL_DEPTH 6
#define MITM_DEPTH 8
#define NCUBES 10
#define NVIEWS 6
#define INF_LEN 1000

/* ------------------------------------------------------------------ */
/* Cubie moves                                                         */
/* ------------------------------------------------------------------ */

static const uint8_t BASIC_CP[6][8] = {
  {3,0,1,2,4,5,6,7}, /* U */
  {4,1,2,0,7,5,6,3}, /* R */
  {1,5,2,3,0,4,6,7}, /* F */
  {0,1,2,3,5,6,7,4}, /* D */
  {0,2,6,3,4,1,5,7}, /* L */
  {0,1,3,7,4,5,2,6}, /* B */
};
static const uint8_t BASIC_CO[6][8] = {
  {0,0,0,0,0,0,0,0},
  {2,0,0,1,1,0,0,2},
  {1,2,0,0,2,1,0,0},
  {0,0,0,0,0,0,0,0},
  {0,1,2,0,0,2,1,0},
  {0,0,1,2,0,0,2,1},
};
static const uint8_t BASIC_EP[6][12] = {
  {3,0,1,2,4,5,6,7,8,9,10,11},
  {8,1,2,3,11,5,6,7,4,9,10,0},
  {0,9,2,3,4,8,6,7,1,5,10,11},
  {0,1,2,3,5,6,7,4,8,9,10,11},
  {0,1,10,3,4,5,9,7,8,2,6,11},
  {0,1,2,11,4,5,6,10,8,9,3,7},
};
static const uint8_t BASIC_EO[6][12] = {
  {0,0,0,0,0,0,0,0,0,0,0,0},
  {0,0,0,0,0,0,0,0,0,0,0,0},
  {0,1,0,0,0,1,0,0,1,1,0,0},
  {0,0,0,0,0,0,0,0,0,0,0,0},
  {0,0,0,0,0,0,0,0,0,0,0,0},
  {0,0,0,1,0,0,0,1,0,0,1,1},
};

typedef struct { uint8_t cp[8], co[8], ep[12], eo[12]; } Cubie;
static Cubie MOVE_CUBIE[18];

static void cubie_mul(const Cubie *a, const Cubie *b, Cubie *out) {
  for (int i = 0; i < 8; i++) {
    out->cp[i] = a->cp[b->cp[i]];
    out->co[i] = (a->co[b->cp[i]] + b->co[i]) % 3;
  }
  for (int i = 0; i < 12; i++) {
    out->ep[i] = a->ep[b->ep[i]];
    out->eo[i] = (a->eo[b->ep[i]] + b->eo[i]) & 1;
  }
}
static int move_inv(int m) {
  int p = m % 3;
  return m - p + (p == 1 ? 1 : 2 - p);
}
/* Saving when move a is immediately followed by move b (same face merges). */
static int merge_saving(int a, int b) {
  if (a / 3 != b / 3) return 0;
  int sum = ((a % 3) + 1 + (b % 3) + 1) % 4;
  return sum == 0 ? 2 : 1;
}
static int merge_move(int a, int b) {
  int sum = ((a % 3) + 1 + (b % 3) + 1) % 4; /* 1..3 when saving is 1 */
  return (a / 3) * 3 + (sum - 1);
}

/* ------------------------------------------------------------------ */
/* Coordinates                                                         */
/* ------------------------------------------------------------------ */

static const int BINOM[13][5] = {
  {1,0,0,0,0},{1,1,0,0,0},{1,2,1,0,0},{1,3,3,1,0},{1,4,6,4,1},
  {1,5,10,10,5},{1,6,15,20,15},{1,7,21,35,35},{1,8,28,56,70},
  {1,9,36,84,126},{1,10,45,120,210},{1,11,55,165,330},{1,12,66,220,495}
};

static int twist_of(const Cubie *c) {
  int t = 0;
  for (int i = 0; i < 7; i++) t = t * 3 + c->co[i];
  return t;
}
static int flip_of(const Cubie *c) {
  int f = 0;
  for (int i = 0; i < 11; i++) f = (f << 1) | c->eo[i];
  return f;
}
static int slice_of(const Cubie *c) {
  int pos[4], n = 0;
  for (int i = 0; i < 12; i++) if (c->ep[i] >= 8) pos[n++] = i;
  int rank = 0;
  for (int k = 0; k < 4; k++) rank += BINOM[pos[k]][k + 1];
  return rank;
}
static int perm_rank(const uint8_t *p, int n, int base) {
  int rank = 0;
  uint32_t seen = 0;
  for (int i = 0; i < n; i++) {
    int v = p[i] - base;
    int smaller_unseen = v - (int)__builtin_popcount(seen & ((1u << v) - 1u));
    rank = rank * (n - i) + smaller_unseen;
    seen |= 1u << v;
  }
  return rank;
}
static int corner_perm_of(const Cubie *c) { return perm_rank(c->cp, 8, 0); }
static int ud_edge_perm_of(const Cubie *c) { return perm_rank(c->ep, 8, 0); }
static int slice_perm_of(const Cubie *c) {
  /* Relative order of the slice edges by position; on subgroup states
   * (slice edges in positions 8..11) this is the slice permutation. */
  uint8_t p[4];
  int n = 0;
  for (int i = 0; i < 12; i++) if (c->ep[i] >= 8) p[n++] = c->ep[i] - 8;
  return perm_rank(p, 4, 0);
}

static void twist_decode(int t, uint8_t co[8]) {
  int sum = 0;
  for (int i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t /= 3; }
  co[7] = (3 - (sum % 3)) % 3;
}
static void flip_decode(int f, uint8_t eo[12]) {
  int sum = 0;
  for (int i = 10; i >= 0; i--) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum & 1;
}
static void slice_decode(int s, uint8_t ep[12]) {
  int pos[4];
  for (int k = 3; k >= 0; k--) {
    int p = k;
    while (BINOM[p + 1][k + 1] <= s) p++;
    pos[k] = p;
    s -= BINOM[p][k + 1];
  }
  for (int i = 0; i < 12; i++) ep[i] = 0;
  for (int k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
  int next = 0;
  for (int i = 0; i < 12; i++) if (ep[i] < 8) ep[i] = next++;
}
static void perm_decode(int rank, int n, uint8_t *p, int base) {
  uint8_t avail[12];
  for (int i = 0; i < n; i++) avail[i] = base + i;
  for (int i = 0; i < n; i++) {
    int f = 1;
    for (int k = 2; k <= n - 1 - i; k++) f *= k;
    int idx = (n - 1 - i == 0) ? 0 : rank / f;
    rank -= idx * f;
    p[i] = avail[idx];
    for (int j = idx; j < n - 1; j++) avail[j] = avail[j + 1];
  }
}

/* ------------------------------------------------------------------ */
/* Tables                                                              */
/* ------------------------------------------------------------------ */

static uint16_t twistMove[2187 * 18];
static uint16_t flipMove[2048 * 18];
static uint16_t sliceMove[495 * 18];
static uint16_t cpMove[40320 * 18];
static uint16_t epMove[40320 * 18];
static uint16_t spMove[24 * 18];

static uint8_t twistSlice[2187 * 495];
static uint8_t flipSlice[2048 * 495];
static uint8_t twistFlip[2187 * 2048];
static uint8_t cornerSlicePerm[40320 * 24];
static uint8_t edgeSlicePerm[40320 * 24];
static uint8_t cpDist[40320];

static const uint8_t P2_MOVES[10] = {0,1,2, 9,10,11, 4,7,13,16}; /* U U2 U' D D2 D' R2 F2 L2 B2 */

#define MITM_BITS 23
#define MITM_SIZE (1u << MITM_BITS)
static uint64_t mitmTab[MITM_SIZE];
static int mitmCount;

#define BALL_BITS 23
#define BALL_SIZE (1u << BALL_BITS)
static uint64_t ballTab[BALL_SIZE];
static int ballCount;

static uint32_t hash32(uint32_t x) {
  x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
  return x;
}
static uint64_t p2key(int cp, int ep, int sp) {
  return (uint64_t)(cp * 24 + sp) * 40320u + (uint32_t)ep;
}
static void mitm_put(uint64_t key, int depth, int move) {
  uint32_t h = hash32((uint32_t)key ^ (uint32_t)(key >> 32)) & (MITM_SIZE - 1);
  uint64_t val = (key << 16) | ((uint64_t)depth << 8) | (uint64_t)(move + 1);
  while (mitmTab[h] != 0) {
    if ((mitmTab[h] >> 16) == key) return;
    h = (h + 1) & (MITM_SIZE - 1);
  }
  mitmTab[h] = val;
  mitmCount++;
}
static uint64_t mitm_get(uint64_t key) {
  uint32_t h = hash32((uint32_t)key ^ (uint32_t)(key >> 32)) & (MITM_SIZE - 1);
  while (mitmTab[h] != 0) {
    if ((mitmTab[h] >> 16) == key) return mitmTab[h];
    h = (h + 1) & (MITM_SIZE - 1);
  }
  return 0;
}
static void ball_put(uint32_t key, int dist) {
  uint32_t h = hash32(key) & (BALL_SIZE - 1);
  uint64_t val = ((uint64_t)key << 8) | (uint64_t)dist;
  while (ballTab[h] != 0) {
    if ((ballTab[h] >> 8) == key) return;
    h = (h + 1) & (BALL_SIZE - 1);
  }
  ballTab[h] = val;
  ballCount++;
}
static int ball_get(uint32_t key) {
  uint32_t h = hash32(key) & (BALL_SIZE - 1);
  while (ballTab[h] != 0) {
    if ((ballTab[h] >> 8) == key) return (int)(ballTab[h] & 0xff);
    h = (h + 1) & (BALL_SIZE - 1);
  }
  return -1;
}

/* Lower bound on phase-1 distance; may return any value > limit once the
 * bound is known to exceed it (callers pruning against limit only need
 * the comparison, and kept candidates get the exact bound). */
static int phase1_lb_lim(int t, int f, int s, int limit) {
  int lb = twistSlice[t * 495 + s];
  if (lb > limit) return lb;
  int a = flipSlice[f * 495 + s];
  if (a > lb) lb = a;
  if (lb > limit) return lb;
  a = twistFlip[t * 2048 + f];
  if (a > lb) lb = a;
  if (lb > limit || lb > BALL_DEPTH) return lb;
  int bd = ball_get(((uint32_t)t * 2048u + (uint32_t)f) * 495u + (uint32_t)s);
  if (bd >= 0) return bd;
  return BALL_DEPTH + 1;
}
static int phase1_lb(int t, int f, int s) { return phase1_lb_lim(t, f, s, 99); }
static int corner_lb(int cp, int t) {
  (void)t;
  return cpDist[cp];
}
static int phase2_lb(int cp, int ep, int sp) {
  int a = cornerSlicePerm[cp * 24 + sp];
  int b = edgeSlicePerm[ep * 24 + sp];
  return a > b ? a : b;
}

/* ------------------------------------------------------------------ */
/* Table generation                                                    */
/* ------------------------------------------------------------------ */

static uint32_t scratchQ[1 << 25];
#define bfsQueue scratchQ
#define ballFr scratchQ
#define ballNx (scratchQ + (1 << 22))
static uint16_t *const mitmFcp = (uint16_t *)scratchQ;
static uint16_t *const mitmFep = (uint16_t *)scratchQ + (1 << 22);
static uint16_t *const mitmNcp = (uint16_t *)scratchQ + (2 << 22);
static uint16_t *const mitmNep = (uint16_t *)scratchQ + (3 << 22);
static uint8_t *const mitmFsp = (uint8_t *)scratchQ + (8 << 22);
static uint8_t *const mitmFmv = (uint8_t *)scratchQ + (9 << 22);
static uint8_t *const mitmNsp = (uint8_t *)scratchQ + (10 << 22);
static uint8_t *const mitmNmv = (uint8_t *)scratchQ + (11 << 22);

static void build_move_tables(void) {
  Cubie c, n;
  for (int i = 0; i < 8; i++) c.cp[i] = i;
  for (int i = 0; i < 12; i++) c.ep[i] = i;
  for (int t = 0; t < 2187; t++) {
    twist_decode(t, c.co);
    for (int m = 0; m < 18; m++) { cubie_mul(&c, &MOVE_CUBIE[m], &n); twistMove[t * 18 + m] = twist_of(&n); }
  }
  for (int f = 0; f < 2048; f++) {
    flip_decode(f, c.eo);
    for (int m = 0; m < 18; m++) { cubie_mul(&c, &MOVE_CUBIE[m], &n); flipMove[f * 18 + m] = flip_of(&n); }
  }
  for (int i = 0; i < 12; i++) c.eo[i] = 0;
  for (int s = 0; s < 495; s++) {
    slice_decode(s, c.ep);
    for (int m = 0; m < 18; m++) { cubie_mul(&c, &MOVE_CUBIE[m], &n); sliceMove[s * 18 + m] = slice_of(&n); }
  }
  for (int i = 0; i < 8; i++) c.co[i] = 0;
  for (int p = 0; p < 40320; p++) {
    perm_decode(p, 8, c.cp, 0);
    for (int m = 0; m < 18; m++) { cubie_mul(&c, &MOVE_CUBIE[m], &n); cpMove[p * 18 + m] = corner_perm_of(&n); }
  }
  for (int i = 8; i < 12; i++) c.ep[i] = i;
  for (int p = 0; p < 40320; p++) {
    perm_decode(p, 8, c.ep, 0);
    for (int m = 0; m < 18; m++) { cubie_mul(&c, &MOVE_CUBIE[m], &n); epMove[p * 18 + m] = ud_edge_perm_of(&n); }
  }
  for (int i = 0; i < 8; i++) c.ep[i] = i;
  for (int p = 0; p < 24; p++) {
    uint8_t q[4];
    perm_decode(p, 4, q, 0);
    for (int i = 0; i < 4; i++) c.ep[8 + i] = 8 + q[i];
    for (int m = 0; m < 18; m++) { cubie_mul(&c, &MOVE_CUBIE[m], &n); spMove[p * 18 + m] = slice_perm_of(&n); }
  }
}

static void bfs_pair(uint8_t *tab, int nA, int nB, const uint16_t *mvA, const uint16_t *mvB, int start, const uint8_t *moves, int nmoves) {
  for (int i = 0; i < nA * nB; i++) tab[i] = 255;
  tab[start] = 0;
  int qh = 0, qt = 0;
  bfsQueue[qt++] = start;
  while (qh < qt) {
    int cur = bfsQueue[qh++];
    int a = cur / nB, b = cur % nB;
    int d = tab[cur] + 1;
    for (int k = 0; k < nmoves; k++) {
      int m = moves ? moves[k] : k;
      int idx = mvA[a * 18 + m] * nB + mvB[b * 18 + m];
      if (tab[idx] == 255) { tab[idx] = d; bfsQueue[qt++] = idx; }
    }
  }
}


static void build_mitm(void) {
  mitm_put(p2key(0, 0, 0), 0, -1);
  int nf = 0;
  mitmFcp[nf] = 0; mitmFep[nf] = 0; mitmFsp[nf] = 0; mitmFmv[nf] = 255; nf++;
  for (int depth = 1; depth <= MITM_DEPTH; depth++) {
    int nn = 0;
    for (int i = 0; i < nf; i++) {
      int cp = mitmFcp[i], ep = mitmFep[i], sp = mitmFsp[i];
      int prevFace = mitmFmv[i] == 255 ? -1 : mitmFmv[i] / 3;
      int prevAxis = prevFace < 0 ? -1 : prevFace % 3;
      for (int k = 0; k < 10; k++) {
        int m = P2_MOVES[k];
        int face = m / 3, axis = face % 3;
        if (face == prevFace) continue;
        if (axis == prevAxis && face < prevFace) continue;
        int ncp = cpMove[cp * 18 + m], nep = epMove[ep * 18 + m], nsp = spMove[sp * 18 + m];
        uint64_t key = p2key(ncp, nep, nsp);
        if (mitm_get(key) == 0) {
          mitm_put(key, depth, m);
          mitmNcp[nn] = ncp; mitmNep[nn] = nep; mitmNsp[nn] = nsp; mitmNmv[nn] = m; nn++;
        }
      }
    }
    for (int i = 0; i < nn; i++) {
      mitmFcp[i] = mitmNcp[i]; mitmFep[i] = mitmNep[i]; mitmFsp[i] = mitmNsp[i]; mitmFmv[i] = mitmNmv[i];
    }
    nf = nn;
    if (nf == 0) break;
  }
}


static void build_ball(void) {
  uint32_t start = 494u;
  ball_put(start, 0);
  int nf = 0;
  ballFr[nf++] = start;
  for (int depth = 1; depth <= BALL_DEPTH; depth++) {
    int nn = 0;
    for (int i = 0; i < nf; i++) {
      uint32_t key = ballFr[i];
      int s = key % 495, f = (key / 495) % 2048, t = key / (495 * 2048);
      for (int m = 0; m < 18; m++) {
        int nt = twistMove[t * 18 + m], nf2 = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m];
        uint32_t nk = ((uint32_t)nt * 2048u + (uint32_t)nf2) * 495u + (uint32_t)ns;
        if (ball_get(nk) < 0) { ball_put(nk, depth); ballNx[nn++] = nk; }
      }
    }
    for (int i = 0; i < nn; i++) ballFr[i] = ballNx[i];
    nf = nn;
    if (nf == 0) break;
  }
}


static void bfs1(uint8_t *tab, int n, const uint16_t *mv) {
  for (int i = 0; i < n; i++) tab[i] = 255;
  tab[0] = 0;
  int qh = 0, qt = 0;
  bfsQueue[qt++] = 0;
  while (qh < qt) {
    int cur = bfsQueue[qh++];
    int d = tab[cur] + 1;
    for (int m = 0; m < 18; m++) {
      int nx = mv[cur * 18 + m];
      if (tab[nx] == 255) { tab[nx] = d; bfsQueue[qt++] = nx; }
    }
  }
}

int init(void) {
  for (int f = 0; f < 6; f++) {
    Cubie q;
    for (int i = 0; i < 8; i++) { q.cp[i] = BASIC_CP[f][i]; q.co[i] = BASIC_CO[f][i]; }
    for (int i = 0; i < 12; i++) { q.ep[i] = BASIC_EP[f][i]; q.eo[i] = BASIC_EO[f][i]; }
    MOVE_CUBIE[f * 3] = q;
    cubie_mul(&q, &q, &MOVE_CUBIE[f * 3 + 1]);
    cubie_mul(&MOVE_CUBIE[f * 3 + 1], &q, &MOVE_CUBIE[f * 3 + 2]);
  }
  build_move_tables();
  bfs_pair(twistSlice, 2187, 495, twistMove, sliceMove, 494, 0, 18);
  bfs_pair(flipSlice, 2048, 495, flipMove, sliceMove, 494, 0, 18);
  bfs_pair(twistFlip, 2187, 2048, twistMove, flipMove, 0, 0, 18);
  bfs_pair(cornerSlicePerm, 40320, 24, cpMove, spMove, 0, P2_MOVES, 10);
  bfs_pair(edgeSlicePerm, 40320, 24, epMove, spMove, 0, P2_MOVES, 10);
  bfs1(cpDist, 40320, cpMove);
  build_mitm();
  build_ball();
  return 0;
}

int mitm_count(void) { return mitmCount; }
int ball_count(void) { return ballCount; }

/* ------------------------------------------------------------------ */
/* Phase-2 search                                                      */
/* ------------------------------------------------------------------ */

static uint64_t g_nodes;
static uint64_t g_p1nodes, g_p2nodes, g_arrivals;
static uint64_t g_chunk_end;
static int g_budget_hit;

static uint8_t p2path[40];
static uint8_t p2best[40];
static int p2best_len;

/* Reconstruct a solving path for a MITM state into out; returns length. */
static int mitm_reconstruct(int cp, int ep, int sp, uint8_t *out) {
  int len = 0;
  while (!(cp == 0 && ep == 0 && sp == 0)) {
    uint64_t v = mitm_get(p2key(cp, ep, sp));
    int m = (int)(v & 0xff) - 1;
    int im = move_inv(m);
    out[len++] = im;
    cp = cpMove[cp * 18 + im];
    ep = epMove[ep * 18 + im];
    sp = spMove[sp * 18 + im];
  }
  return len;
}

/* IDA* over phase-2 moves; returns 1 found (p2path[0..d+extra)), 0 none, -1 budget. */
static int search2(int cp, int ep, int sp, int prevFace, int prevAxis, int d, int bound, int *outLen) {
  g_p2nodes++;
  if (++g_nodes > g_chunk_end) { g_budget_hit = 1; return -1; }
  if (cp == 0 && ep == 0 && sp == 0) { *outLen = d; return 1; }
  int rem = bound - d;
  if (rem <= 0) return 0;
  if (rem <= MITM_DEPTH) {
    uint64_t v = mitm_get(p2key(cp, ep, sp));
    if (v != 0) {
      int md = (int)((v >> 8) & 0xff);
      if (md > rem) return 0;
      uint8_t tail[40];
      int tl = mitm_reconstruct(cp, ep, sp, tail);
      for (int i = 0; i < tl; i++) p2path[d + i] = tail[i];
      *outLen = d + tl;
      return 1;
    }
    return 0; /* exact table: not within MITM_DEPTH, but rem <= MITM_DEPTH */
  }
  int lb = phase2_lb(cp, ep, sp);
  if (lb > rem) return 0;
  if (lb <= MITM_DEPTH) {
    uint64_t v = mitm_get(p2key(cp, ep, sp));
    if (v != 0) {
      int md = (int)((v >> 8) & 0xff);
      if (md > rem) return 0;
      uint8_t tail[40];
      int tl = mitm_reconstruct(cp, ep, sp, tail);
      for (int i = 0; i < tl; i++) p2path[d + i] = tail[i];
      *outLen = d + tl;
      return 1;
    }
  }
  /* Children ordered by lower bound. */
  int cm[10], clb[10], ccp[10], cep[10], csp[10], nc = 0;
  for (int k = 0; k < 10; k++) {
    int m = P2_MOVES[k];
    int face = m / 3, axis = face % 3;
    if (face == prevFace) continue;
    if (axis == prevAxis && face < prevFace) continue;
    int ncp = cpMove[cp * 18 + m], nep = epMove[ep * 18 + m], nsp = spMove[sp * 18 + m];
    int nlb = phase2_lb(ncp, nep, nsp);
    if (nlb > rem - 1) continue;
    int j = nc++;
    cm[j] = m; clb[j] = nlb; ccp[j] = ncp; cep[j] = nep; csp[j] = nsp;
    while (j > 0 && clb[j - 1] > clb[j]) {
      int tm = cm[j]; cm[j] = cm[j - 1]; cm[j - 1] = tm;
      int tl2 = clb[j]; clb[j] = clb[j - 1]; clb[j - 1] = tl2;
      int tc = ccp[j]; ccp[j] = ccp[j - 1]; ccp[j - 1] = tc;
      int te = cep[j]; cep[j] = cep[j - 1]; cep[j - 1] = te;
      int ts = csp[j]; csp[j] = csp[j - 1]; csp[j - 1] = ts;
      j--;
    }
  }
  for (int i = 0; i < nc; i++) {
    p2path[d] = cm[i];
    int r = search2(ccp[i], cep[i], csp[i], cm[i] / 3, (cm[i] / 3) % 3, d + 1, bound, outLen);
    if (r != 0) return r;
  }
  return 0;
}

/*
 * Optimal phase-2 finish for an arrival at phase-1 depth d1 whose last
 * phase-1 move is lastMove (-1 at the root). Tries increasing phase-2
 * bounds; a longer phase-2 path can still win through a boundary merge,
 * so bounds keep rising while one could beat the best total found.
 * On success returns the total length (d1 + len2 - saving) and writes the
 * merged move sequence to out. Returns -1 when no finish fits bound B,
 * -2 on budget.
 */
static int solve_phase2(int cp, int ep, int sp, int d1, int lastMove, int B, const uint8_t *p1path, uint8_t *out) {
  int limit = B - d1 + 2;
  if (limit < 0) return -1;
  int bestTotal = INF_LEN;
  int lb = phase2_lb(cp, ep, sp);
  uint64_t v = mitm_get(p2key(cp, ep, sp));
  if (v != 0) {
    int md = (int)((v >> 8) & 0xff);
    if (md > limit) return -1;
    lb = md;
  }
  for (int bound = lb; bound <= limit; bound++) {
    if (bound - 2 >= bestTotal - d1) break;
    int outLen = 0;
    int r = search2(cp, ep, sp, -1, -1, 0, bound, &outLen);
    if (r < 0) return -2;
    if (r == 1) {
      int saving = (outLen > 0 && lastMove >= 0) ? merge_saving(lastMove, p2path[0]) : 0;
      int total = d1 + outLen - saving;
      if (total < bestTotal) {
        bestTotal = total;
        p2best_len = outLen;
        for (int i = 0; i < outLen; i++) p2best[i] = p2path[i];
        if (total <= B && saving == 2) break; /* cannot improve further at this bound */
      }
    }
  }
  if (bestTotal > B) return -1;
  /* Assemble: phase-1 path, boundary merge, phase-2 path. */
  int n = 0;
  int saving = (p2best_len > 0 && lastMove >= 0) ? merge_saving(lastMove, p2best[0]) : 0;
  int p1keep = d1;
  int p2start = 0;
  if (saving == 2) { p1keep = d1 - 1; p2start = 1; }
  else if (saving == 1) { p1keep = d1 - 1; p2start = 1; }
  for (int i = 0; i < p1keep; i++) out[n++] = p1path[i];
  if (saving == 1) out[n++] = merge_move(lastMove, p2best[0]);
  for (int i = p2start; i < p2best_len; i++) out[n++] = p2best[i];
  return n;
}

/* ------------------------------------------------------------------ */
/* Resumable phase-1 bound search                                      */
/* ------------------------------------------------------------------ */

typedef struct {
  uint16_t t, f, s, cp;
  uint8_t ep[12]; /* full edge permutation: UD/slice perms are only
                     coordinates inside the subgroup, so phase 1 carries
                     the permutation itself and ranks it at arrivals */
  uint8_t cd;
  int8_t prevFace, prevAxis;
  uint8_t parentG1;
  uint8_t entered;
  uint8_t ncand, candIdx;
  uint8_t candMove[18];
  uint16_t ct[18], cf[18], cs[18], ccp[18];
  uint8_t ccd[18];
} Frame;

typedef struct {
  int B, target, maxTarget;
  int t0, f0, s0, cp0;
  uint8_t ep0[12];
  Frame frames[MAX_PHASE1 + 2];
  int depth; /* current frame index; -1 = between targets */
  uint8_t path[MAX_PHASE1 + 2];
  int started, done, found;
  int solLen;
  uint8_t sol[40];
  /* Pending phase-2 retry after a budget hit. */
  int pending, pendD, pendCp, pendEp, pendSp, pendLast;
  uint8_t pendPath[MAX_PHASE1 + 2];
} BoundSearch;

static BoundSearch searches[NCUBES * NVIEWS];

static void bs_init(BoundSearch *bs, int t, int f, int s, int cp, const uint8_t *ep, int B, int maxTarget) {
  bs->B = B;
  bs->maxTarget = maxTarget;
  bs->t0 = t; bs->f0 = f; bs->s0 = s; bs->cp0 = cp;
  for (int i = 0; i < 12; i++) bs->ep0[i] = ep[i];
  int lb0 = phase1_lb(t, f, s);
  bs->target = lb0;
  bs->depth = -1;
  bs->started = 0;
  bs->done = 0;
  bs->found = 0;
  bs->pending = 0;
  bs->solLen = 0;
}

static void bs_push_root(BoundSearch *bs) {
  Frame *fr = &bs->frames[0];
  fr->t = bs->t0; fr->f = bs->f0; fr->s = bs->s0;
  fr->cp = bs->cp0;
  for (int i = 0; i < 12; i++) fr->ep[i] = bs->ep0[i];
  fr->cd = corner_lb(bs->cp0, bs->t0);
  fr->prevFace = -1; fr->prevAxis = -1;
  fr->parentG1 = 0;
  fr->entered = 0;
  fr->ncand = 0; fr->candIdx = 0;
  bs->depth = 0;
  bs->started = 1;
}

/* Returns 1 found, 0 done (proven), -1 budget (resumable). */
static int bs_run(BoundSearch *bs, uint64_t cap) {
  g_chunk_end = g_nodes + cap;
  g_budget_hit = 0;
  if (bs->done) return 0;
  if (bs->found) return 1;
  for (;;) {
    if (bs->pending) {
      uint8_t out[40];
      int r = solve_phase2(bs->pendCp, bs->pendEp, bs->pendSp, bs->pendD, bs->pendLast, bs->B, bs->pendPath, out);
      if (r == -2) return -1;
      bs->pending = 0;
      if (r >= 0) {
        bs->found = 1;
        bs->solLen = r;
        for (int i = 0; i < r; i++) bs->sol[i] = out[i];
        return 1;
      }
      continue;
    }
    if (bs->depth < 0) {
      if (bs->started) {
        bs->target++;
        int mt = bs->B < bs->maxTarget ? bs->B : bs->maxTarget;
        if (bs->target > mt) { bs->done = 1; return 0; }
      }
      bs_push_root(bs);
    }
    Frame *fr = &bs->frames[bs->depth];
    int d = bs->depth;
    if (!fr->entered) {
      fr->entered = 1;
      g_p1nodes++;
      if (++g_nodes > g_chunk_end) { g_budget_hit = 1; return -1; }
      int isG1 = (fr->t == 0 && fr->f == 0 && fr->s == 494);
      if (isG1 && !fr->parentG1 && d == bs->target) {
        Cubie ec;
        for (int i = 0; i < 12; i++) ec.ep[i] = fr->ep[i];
        g_arrivals++;
        bs->pending = 1;
        bs->pendD = d;
        bs->pendCp = fr->cp; bs->pendEp = ud_edge_perm_of(&ec); bs->pendSp = slice_perm_of(&ec);
        bs->pendLast = d > 0 ? bs->path[d - 1] : -1;
        for (int i = 0; i < d; i++) bs->pendPath[i] = bs->path[i];
        continue;
      }
      if (d == bs->target) { bs->depth--; continue; }
      int lb1 = phase1_lb_lim(fr->t, fr->f, fr->s, bs->target - d);
      if (d + lb1 > bs->target || d + fr->cd > bs->B) { bs->depth--; continue; }
      /* Build ordered candidates: transitions first, bounds second, so
       * the table lookups overlap instead of serializing. */
      int nc = 0;
      int key[18];
      int cmv[18], cnt[18], cnf[18], cns[18], cncp[18], cnm = 0;
      for (int m = 0; m < 18; m++) {
        int face = m / 3, axis = face % 3;
        if (face == fr->prevFace) continue;
        if (axis == fr->prevAxis && face < fr->prevFace) continue;
        cmv[cnm] = m;
        cnt[cnm] = twistMove[fr->t * 18 + m];
        cnf[cnm] = flipMove[fr->f * 18 + m];
        cns[cnm] = sliceMove[fr->s * 18 + m];
        cncp[cnm] = cpMove[fr->cp * 18 + m];
        cnm++;
      }
      for (int ci = 0; ci < cnm; ci++) {
        int m = cmv[ci];
        int nt = cnt[ci], nf = cnf[ci], ns = cns[ci], ncp = cncp[ci];
        int nlb = phase1_lb_lim(nt, nf, ns, bs->target - d - 1);
        if (d + 1 + nlb > bs->target) continue;
        int ncd = corner_lb(ncp, nt);
        if (d + 1 + ncd > bs->B) continue;
        int j = nc++;
        fr->candMove[j] = m;
        fr->ct[j] = nt; fr->cf[j] = nf; fr->cs[j] = ns;
        fr->ccp[j] = ncp;
        fr->ccd[j] = ncd;
        key[j] = nlb * 32 + ncd;
        while (j > 0 && key[j - 1] > key[j]) {
          int tk = key[j]; key[j] = key[j - 1]; key[j - 1] = tk;
          uint8_t tm = fr->candMove[j]; fr->candMove[j] = fr->candMove[j - 1]; fr->candMove[j - 1] = tm;
          uint16_t tv;
          tv = fr->ct[j]; fr->ct[j] = fr->ct[j - 1]; fr->ct[j - 1] = tv;
          tv = fr->cf[j]; fr->cf[j] = fr->cf[j - 1]; fr->cf[j - 1] = tv;
          tv = fr->cs[j]; fr->cs[j] = fr->cs[j - 1]; fr->cs[j - 1] = tv;
          tv = fr->ccp[j]; fr->ccp[j] = fr->ccp[j - 1]; fr->ccp[j - 1] = tv;
          uint8_t td = fr->ccd[j]; fr->ccd[j] = fr->ccd[j - 1]; fr->ccd[j - 1] = td;
          j--;
        }
      }
      fr->ncand = nc;
      fr->candIdx = 0;
    }
    if (fr->candIdx < fr->ncand) {
      int j = fr->candIdx++;
      int m = fr->candMove[j];
      bs->path[d] = m;
      Frame *ch = &bs->frames[d + 1];
      ch->t = fr->ct[j]; ch->f = fr->cf[j]; ch->s = fr->cs[j];
      ch->cp = fr->ccp[j];
      for (int i = 0; i < 12; i++) ch->ep[i] = fr->ep[MOVE_CUBIE[m].ep[i]];
      ch->cd = fr->ccd[j];
      ch->prevFace = m / 3;
      ch->prevAxis = (m / 3) % 3;
      ch->parentG1 = (fr->t == 0 && fr->f == 0 && fr->s == 494) ? 1 : 0;
      ch->entered = 0;
      ch->ncand = 0; ch->candIdx = 0;
      bs->depth = d + 1;
    } else {
      bs->depth--;
    }
  }
}

/* ------------------------------------------------------------------ */
/* Set solver                                                          */
/* ------------------------------------------------------------------ */

static uint8_t inbuf[NCUBES * NVIEWS * 40];
static int32_t outbuf[NCUBES * 12]; /* per cube: len, view, 10 int32 of moves (packed bytes in first 40) */

uint8_t *input_ptr(void) { return inbuf; }
int32_t *output_ptr(void) { return outbuf; }
uint64_t nodes_used(void) { return g_nodes; }
uint64_t p1_nodes(void) { return g_p1nodes; }
uint64_t p2_nodes(void) { return g_p2nodes; }
uint64_t arrivals(void) { return g_arrivals; }

typedef struct {
  int t, f, s, cp;
  uint8_t ep[12];
  int provenLB;
  int searchB;
} ViewState;

static int cube_best[NCUBES];
static int cube_best_view[NCUBES];
static uint8_t cube_best_moves[NCUBES][40];

static int attempt(ViewState *vs, BoundSearch *bs, int cube, int view, int B, uint64_t cap, int maxTarget) {
  if (B <= vs->provenLB) return 0;
  if (bs->B != B) {
    bs_init(bs, vs->t, vs->f, vs->s, vs->cp, vs->ep, B, maxTarget);
  } else if (bs->done) {
    if (maxTarget <= bs->maxTarget) return 0;
    /* Revive: targets above the old cap were never searched. */
    bs->target = B < bs->maxTarget ? B : bs->maxTarget;
    bs->maxTarget = maxTarget;
    bs->done = 0;
    bs->depth = -1;
  } else if (maxTarget > bs->maxTarget) {
    bs->maxTarget = maxTarget;
  }
  int r = bs_run(bs, cap);
  if (r == 1) {
    if (bs->solLen < cube_best[cube]) {
      cube_best[cube] = bs->solLen;
      cube_best_view[cube] = view;
      for (int i = 0; i < bs->solLen; i++) cube_best_moves[cube][i] = bs->sol[i];
    }
    return 1;
  }
  if (r == 0 && maxTarget >= MAX_PHASE1) {
    if (B > vs->provenLB) vs->provenLB = B;
  }
  return 0;
}

int solve_set(uint64_t budget) {
  g_nodes = 0;
  static ViewState views[NCUBES * NVIEWS];
  for (int c = 0; c < NCUBES; c++) {
    cube_best[c] = INF_LEN;
    cube_best_view[c] = 0;
    for (int v = 0; v < NVIEWS; v++) {
      const uint8_t *p = &inbuf[(c * NVIEWS + v) * 40];
      Cubie cu;
      for (int i = 0; i < 8; i++) { cu.cp[i] = p[i]; cu.co[i] = p[8 + i]; }
      for (int i = 0; i < 12; i++) { cu.ep[i] = p[16 + i]; cu.eo[i] = p[28 + i]; }
      ViewState *vs = &views[c * NVIEWS + v];
      vs->t = twist_of(&cu);
      vs->f = flip_of(&cu);
      vs->s = slice_of(&cu);
      vs->cp = corner_perm_of(&cu);
      for (int i = 0; i < 12; i++) vs->ep[i] = cu.ep[i];
      int lb = phase1_lb(vs->t, vs->f, vs->s);
      int cd = corner_lb(vs->cp, vs->t);
      vs->provenLB = (lb > cd ? lb : cd) - 1;
      vs->searchB = -1;
      BoundSearch *bs = &searches[c * NVIEWS + v];
      bs->B = -1;
      bs->started = 0;
      bs->done = 0;
      bs->found = 0;
    }
  }
  /* First pass: a safe solution per cube from view 0. */
  for (int c = 0; c < NCUBES; c++) {
    attempt(&views[c * NVIEWS], &searches[c * NVIEWS], c, 0, 22, 150000, 12);
    if (cube_best[c] >= INF_LEN) attempt(&views[c * NVIEWS], &searches[c * NVIEWS], c, 0, 26, 1000000, 13);
    if (cube_best[c] >= INF_LEN) {
      for (int v = 0; v < NVIEWS && cube_best[c] >= INF_LEN; v++)
        attempt(&views[c * NVIEWS + v], &searches[c * NVIEWS + v], c, v, 30, 4000000, 13);
    }
  }
  /* Improvement ladder: cheap rounds first, phase-1 depth 12 before 13. */
  static const uint64_t caps[] = {20000, 60000, 200000, 600000, 2000000, 6000000, 20000000, 60000000};
  static const int maxTargets[] = {12, 12, 13, 13, 13, 14, 14, 14};
  for (int round = 0; round < 8 && g_nodes < budget; round++) {
    int order[NCUBES];
    for (int i = 0; i < NCUBES; i++) order[i] = i;
    for (int i = 1; i < NCUBES; i++) {
      int j = i;
      while (j > 0 && cube_best[order[j - 1]] < cube_best[order[j]]) {
        int tmp = order[j]; order[j] = order[j - 1]; order[j - 1] = tmp; j--;
      }
    }
    int anyWork = 0;
    for (int oi = 0; oi < NCUBES && g_nodes < budget; oi++) {
      int c = order[oi];
      int cubePLB = -1;
      for (int v = 0; v < NVIEWS; v++)
        if (views[c * NVIEWS + v].provenLB > cubePLB) cubePLB = views[c * NVIEWS + v].provenLB;
      if (cube_best[c] <= cubePLB + 1) continue;
      anyWork = 1;
      int B = cube_best[c] - 1;
      for (int vi = 0; vi < NVIEWS && g_nodes < budget; vi++) {
        int v = vi == 0 ? cube_best_view[c] : (vi <= cube_best_view[c] ? vi - 1 : vi);
        ViewState *vs = &views[c * NVIEWS + v];
        if (B <= vs->provenLB) continue;
        uint64_t cap = caps[round];
        if (cap > budget - g_nodes) cap = budget - g_nodes;
        if (attempt(vs, &searches[c * NVIEWS + v], c, v, B, cap, maxTargets[round])) break;
      }
    }
    if (!anyWork) break;
  }
  for (int c = 0; c < NCUBES; c++) {
    outbuf[c * 12] = cube_best[c];
    outbuf[c * 12 + 1] = cube_best_view[c];
    uint8_t *mp = (uint8_t *)&outbuf[c * 12 + 2];
    for (int i = 0; i < 40; i++) mp[i] = i < cube_best[c] ? cube_best_moves[c][i] : 0;
  }
  return (int)g_nodes;
}

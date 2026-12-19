// Exhaustive ternary test for a fixed spanning binary array in seven variables.
// Build with g++ -std=c++17 -O3. Input consists of fifteen binary row codes,
// a permutation of the positions, and the four-position mask, in decimal.
// Run a fresh process for each array. Assertions check every unpruned leaf.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using Word = uint64_t;

constexpr int N = 15, M = 1 << N;
int rows[N], pos[N], support_sum[M];
static_assert(numeric_limits<unsigned>::digits >= 2 * N,
              "two row masks must fit");
static_assert(numeric_limits<int>::digits >= N + 1, "indices must fit");
inline int wt(unsigned a) { return int(bitset<N>(a).count()); }
unsigned highest[128];

// The 49 Gram bits and the two binary digits of each of 128 norms mod 4.
// The latter are stored as two 64-bit words per digit.
struct Residue {
  Word g = 0, a[2] = {}, b[2] = {};
  Residue minus(int x) const;
  bool good() const {
    if (bitset<64>(a[0] & b[0]).count() + bitset<64>(a[1] & b[1]).count() == 24)
      return true;
    int p[8] = {}, r = 0;
    for (Word v = g; v; v >>= 7) {
      int x = v & 127;
      while (x) {
        int t = highest[x];
        if (!p[t]) {
          p[t] = x;
          if (++r == 5)
            return false;
          break;
        }
        x ^= p[t];
      }
    }
    return true;
  }
} q, square[128];

// Binary rank-one subtraction and the borrow into the high norm bit.
Residue Residue::minus(int x) const {
  Residue z = *this;
  z.g ^= square[x].g;
  for (int j = 0; j < 2; j++) {
    z.a[j] ^= square[x].a[j];
    z.b[j] ^= z.a[j] & square[x].a[j];
  }
  return z;
}

// For each pair of extracted row residues, store sufficient sets of
// additional coordinate deletions. None may meet the lifted supports.
vector<unsigned> deletions[128][128];
bool clash(int x, int y, unsigned forbidden) {
  for (auto m : deletions[x][y])
    if (!(m & forbidden))
      return true;
  return false;
}

bool can_shorten(Residue a, const int *rr, int n, int k) {
  if (a.good())
    return true;
  if (k)
    for (int i = 0; i < n; i++)
      if (can_shorten(a.minus(rr[i]), rr, i, k - 1))
        return true;
  return false;
}

bool allowed[M];
void setup() {
  for (int i = 1; i < 128; i++)
    highest[i] = 1 + highest[i / 2];
  static int index[M] = {};
  for (int j = 0; j < N; j++)
    index[1 << j] = j;
  for (int x = 0; x < 128; x++) {
    for (int i = 0; i < 7; i++)
      if (x >> i & 1)
        square[x].g |= (Word)x << (7 * i);
    for (int i = 0; i < 128; i++)
      if (wt(x & i) & 1)
        square[x].a[i >> 6] |= 1ULL << (i & 63);
  }
  // Adding a square is subtracting it three times modulo four.
  for (int v : rows)
    q = q.minus(v).minus(v).minus(v);
  assert(!can_shorten(q, rows, N, 4));
  for (int x = 0; x < 128; x++)
    for (int y = 0; y < 128; y++) {
      auto &z = deletions[x][y];
      Residue b = q.minus(x).minus(y);
      if (b.good()) {
        z.push_back(0);
        continue;
      }
      for (int j = 0; j < N; j++) {
        auto d = b.minus(rows[j]);
        if (d.good())
          z.push_back(1 << j);
        else
          for (int i = 0; i < j; i++)
            if (d.minus(rows[i]).good())
              z.push_back((1 << j) | (1 << i));
      }
    }
  int count[N + 1] = {};
  for (int s = 1; s < M; s++) {
    int k = wt(s);
    support_sum[s] = support_sum[s & (s - 1)] ^ rows[index[s & -s]];
    int x = support_sum[s];
    bool ok = true;
    // The six-position reflection acts by the support sum modulo two.
    if (k == 6) {
      int a[N];
      for (int i = 0; i < N; i++)
        a[i] = rows[i] ^ ((s >> i & 1) ? x : 0);
      if (can_shorten(q, a, N, 4))
        ok = false;
    }
    // Two lifts of this same word. The signs cancel in their product.
    if (k <= 5) {
      for (int t = s;; t = (t - 1) & s) {
        int u = 9 - k - 3 * wt(t);
        if (u >= 0)
          for (int h = s;; h = (h - 1) & s) {
            int v = 9 - k - 3 * wt(h);
            int dot = k - 3 * wt(t) - 3 * wt(h) + 9 * wt(t & h);
            if (v >= 0 && u * v >= dot * dot &&
                clash(x ^ support_sum[t], x ^ support_sum[h], s))
              ok = false;
            if (!h)
              break;
          }
        if (!t)
          break;
      }
    }
    if (ok)
      count[k]++;
    allowed[s] = ok;
  }
  cout << "single";
  for (int k = 1; k <= 6; k++)
    cout << " " << count[k];
  cout << endl;
}

// Both masks are indexed by original position, independent of search order.
// Nonzero equal signs add to the opposite sign in the ternary field.
struct Relation {
  unsigned s = 0, m = 0; // support and negative signs
  Relation neg() const { return {s, s ^ m}; }
  Relation plus(Relation z) const {
    unsigned equal = s & z.s & ~(m ^ z.m);
    return {(s ^ z.s) | equal, (m & ~z.s) | (z.m & ~s) | (equal & ~m)};
  }
};
Relation rel[9][6561];
constexpr int pw[] = {1, 3, 9, 27, 81, 243, 729, 2187, 6561};
// Flip multiplies a coefficient by -2. The residue is x and the unused
// squared norm budget is u. The product expands (1-3f)(1-3g).
struct Lift {
  unsigned s, neg, flip;
  int x, u;
  int prod(const Lift &t) const {
    unsigned m = s & t.s, b = neg ^ t.neg;
    auto f = [&](unsigned a) { return wt(a) - 2 * wt(a & b); };
    return f(m) - 3 * f(m & flip) - 3 * f(m & t.flip) +
           9 * f(m & flip & t.flip);
  }
};

// At most seven lifts for each of (3^8-1)/2 projective kernel words.
constexpr int capacity = 7 * (pw[8] - 1) / 2;
Lift lifts[capacity];
int lift_count = 0;
bool extend(Relation a) {
  int k = wt(a.s);
  if (k > 9)
    return true;
  // A self-pair is feasible only at squared norm <=4, already covered
  // in setup(). Here test against every earlier lift, including overlaps.
  for (unsigned t = k > 6 ? 0 : a.s;; t = (t - 1) & a.s) {
    int u = 9 - k - 3 * wt(t);
    if (u >= 0) {
      Lift c{a.s, a.m, t, support_sum[a.s] ^ support_sum[t], u};
      for (int j = 0; j < lift_count; j++) {
        auto &d = lifts[j];
        if (deletions[c.x][d.x].empty())
          continue;
        int p = c.prod(d);
        if (p * p <= u * d.u && clash(c.x, d.x, c.s | d.s))
          return false;
      }
      assert(lift_count < capacity);
      lifts[lift_count++] = c;
    }
    if (!t)
      break;
  }
  return true;
}

uint64_t nodes[16][9] = {}, tries[16] = {}, singles[16] = {};
unsigned fixed_mask;
uint64_t terminal = 0, passed = 0;
unsigned projective[N]; // projective point, or zero
// Nonzero rows in the four positions must agree projectively, and at
// least one further row must preserve rank at most one.
bool fixed_positions_hold() {
  unsigned seen = 0;
  for (int j = 0; j < N; j++)
    if ((fixed_mask >> j & 1) && projective[j]) {
      if (seen && projective[j] != seen)
        return false;
      seen = projective[j];
    }
  for (int j = 0; j < N; j++)
    if (!(fixed_mask >> j & 1))
      if (!seen || !projective[j] || projective[j] == seen)
        return true;
  return false;
}

// Prefix length i, nullity d, independent positions piv, and positions
// already used by a dependent row. rel[d] holds the entire prefix kernel.
void enumerate_rows(int i, int d, unsigned piv, unsigned used) {
  assert(i <= N && d <= 8 && i - d == wt(piv) && !(used & ~piv));
  nodes[i][d]++;
  if (d == 8) {
    // Only remaining independent positions are left.
    for (int j = i; j < N; j++)
      projective[pos[j]] = 1u << pos[j];
    assert(fixed_positions_hold());
    terminal++;
    return;
  }
  assert(i < N);
  unsigned b = 1u << pos[i];
  if (i - d < 7) {
    projective[pos[i]] = b;
    enumerate_rows(i + 1, d, piv | b, used);
  }

  auto *in = rel[d], *out = rel[d + 1];
  int w = pw[d];
  copy(in, in + w, out);
  for (unsigned h = piv;; h = (h - 1) & piv) {
    if (allowed[b | h]) {
      // Fix the sign of the first previously used pivot by the new row
      // sign. Unused pivots still have independent signs.
      unsigned free_signs = h & used;
      free_signs &= free_signs - 1;
      for (unsigned neg = free_signs;; neg = (neg - 1) & free_signs) {
        tries[i]++;
        // Normalize the first nonzero coordinate of the projective label.
        projective[pos[i]] = h | ((neg & (h & -h) ? neg ^ h : neg) << N);
        if (i + 1 == N && fixed_positions_hold()) {
          passed++;
          if (!neg)
            break;
          continue;
        }
        // Add the pivot relation to each old word, also storing its negative.
        Relation x{b | h, neg};
        int j = 0;
        for (; j < w; j++) {
          Relation y = in[j].plus(x);
          if (!allowed[y.s])
            break;
          out[w + j] = y;
          out[2 * w + j] = y.neg();
        }
        if (j == w) {
          singles[i]++;
          // On backtracking, discard precisely the lifts added at this node.
          int old = lift_count;
          for (j = w; j < 2 * w; j++)
            if (!extend(out[j]))
              break;
          if (j == 2 * w)
            enumerate_rows(i + 1, d + 1, piv, used | h);
          lift_count = old;
        }
        if (!neg)
          break;
      }
    }
    if (!h)
      break;
  }
}

void test_arithmetic() {
  for (int x = -1; x <= 1; x++)
    for (int y = -1; y <= 1; y++) {
      Relation a{unsigned(x != 0), unsigned(x < 0)},
          b{unsigned(y != 0), unsigned(y < 0)};
      Relation c = a.plus(b);
      int z = (x + y + 3) % 3;
      assert(c.s == unsigned(z != 0) && c.m == unsigned(z == 2));
      assert(a.plus(a.neg()).s == 0);
    }
  for (int k = 1; k <= 9; k++) {
    int count = 0;
    for (int m = 0; m < (1 << k); m++)
      if (k + 3 * wt(m) <= 9)
        count++;
    assert(count <= 7);
  }
}

int main() {
  test_arithmetic();
  for (int &x : rows)
    cin >> x;
  for (int &i : pos)
    cin >> i;
  cin >> fixed_mask;
  assert(cin && fixed_mask < M && wt(fixed_mask) == 4);
  unsigned seen = 0;
  for (int j : pos) {
    assert(j >= 0 && j < N);
    seen |= 1u << j;
  }
  for (int v : rows)
    assert(v >= 0 && v < 128);
  assert(seen == M - 1);
  setup();
  enumerate_rows(0, 0, 0, 0);
  uint64_t count = 0, tests = 0, ok = 0;
  for (int i = 0; i <= N; i++) {
    for (auto t : nodes[i])
      count += t;
    tests += tries[i];
    ok += singles[i];
  }
  cout << "tree " << count << " " << tests << " " << ok << " " << passed << " "
       << terminal << endl;
}

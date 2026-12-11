// Targeted Hunter enumeration. Input tables bound field discriminant valuations
// from reductions mod 2,3,5. Output all polynomials whose discriminant is
// plus or minus the target times a nonzero square; PARI handles maximal orders.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using I = __int128_t;
#include "disc1010.inc"
constexpr int primes[] = {2, 3, 5};
constexpr int order[] = {1, 2, 6, 3, 4, 5};
struct Trie {
  int child[5]{};
  unsigned mask = 0;
};
std::vector<Trie> tries[3];
std::vector<int> caps[3];
int a[7]{1}, D, T;
long long evaluated, emitted;
std::vector<int> residues[4][8][32];
I fifth(int x) { return I(x) * x * x * x * x; }
int fifth_bound(int t) {
  // ceil(6*(T/6)^(5/2)) via exact integer comparison.
  int k = 0;
  while (I(k) * k * 216 < fifth(t))
    ++k;
  return k;
}
int bound5[100];
int ipow(int x, int n) {
  int r = 1;
  while (n--)
    r *= x;
  return r;
}
int residue(int x, int p) {
  int r = x % p;
  return r < 0 ? r + p : r;
}
void build(int i, int exponent) {
  int p = primes[i];
  auto &tree = tries[i];
  tree.assign(1, {});
  for (int code = 0; code < (int)caps[i].size(); ++code) {
    if (caps[i][code] < exponent)
      continue;
    int digits[7]{}, k = code, node = 0;
    for (int j = 6; j >= 1; --j) {
      digits[j] = k % p;
      k /= p;
    }
    for (int j : order) {
      int r = digits[j];
      tree[node].mask |= 1u << r;
      if (!tree[node].child[r]) {
        tree[node].child[r] = tree.size();
        tree.emplace_back();
      }
      node = tree[node].child[r];
    }
  }
}
bool square(I n) {
  // All possible discriminants here fit in 128 bits (checked by driver).
  if ((0x202021202030213ULL >> (unsigned(n) & 63) & 1) == 0)
    return false;
  auto k = (uint64_t)std::sqrt((long double)n);
  while (I(k) * k > n)
    --k;
  while (I(k + 1) * (k + 1) <= n)
    ++k;
  return I(k) * k == n;
}
void visit(int level, std::array<int, 3> nodes) {
  int lo, hi;
  int b = a[1], c = a[2];
  switch (level) {
  case 0:
    lo = 0;
    hi = 3;
    break;
  case 1:
    lo = (b * b - T) / 2 - 1;
    hi = (b * b + T) / 2;
    break;
  case 2:
    hi = T * T * T / 216;
    lo = -hi;
    break;
  case 3: {
    int center = -b * b * b + 3 * b * c;
    int width = int(std::sqrt(T * T * T)) + 2;
    lo = (center - width) / 3 - 1;
    hi = (center + width) / 3 + 1;
    break;
  }
  case 4: {
    int center = ipow(b, 4) - 4 * b * b * c + 2 * c * c + 4 * b * a[3];
    lo = (center - T * T) / 4 - 1;
    hi = (center + T * T) / 4 + 1;
    break;
  }
  default:
    // |e5| <= 6 (T/6)^(5/2) by Maclaurin on root magnitudes.
    hi = bound5[T];
    lo = -hi;
  }
  unsigned masks[3];
  for (int i = 0; i < 3; ++i)
    masks[i] = tries[i][nodes[i]].mask;
  const auto &classes = residues[masks[0]][masks[1]][masks[2]];
  if (classes.empty())
    return;
  if (level == 5) {
    const auto coeff = prepare(b, c, a[3], a[4], a[6]);
    for (int r : classes)
      for (int v = lo + residue(r - lo, 30); v <= hi; v += 30) {
        ++evaluated;
        I disc = coeff[0];
        for (int j = 1; j <= 6; ++j)
          disc = disc * v + coeff[j];
        if (disc < 0)
          disc = -disc;
        if (!disc || disc % D || !square(disc / D))
          continue;
        a[5] = v;
        int plus = 1, minus = 1;
        for (int j = 1; j <= 6; ++j) {
          plus = plus + a[j];
          minus = -minus + a[j];
        }
        if (!plus || !minus)
          continue;
        ++emitted;
        std::printf("[%d,%d,%d,%d,%d,%d,%d,1]\n", D, a[6], v, a[4], a[3], a[2],
                    a[1]);
      }
    return;
  }
  for (int r : classes)
    for (int v = lo + residue(r - lo, 30); v <= hi; v += 30) {
      if (level == 2 && !v)
        continue;
      std::array<int, 3> next;
      for (int i = 0; i < 3; ++i)
        next[i] = tries[i][nodes[i]].child[residue(v, primes[i])];
      a[order[level]] = v;
      if (!level) {
        T = 1;
        while (6 * T < v * v || fifth(6 * T - v * v) < I(6 * 6 * 6 * 6 * 8) * D)
          ++T;
      }
      visit(level + 1, next);
    }
}
int main(int argc, char **argv) {
  const bool rank_box = argc == 2 && std::strcmp(argv[1], "rank-box") == 0;
  if (argc != 1 && !rank_box)
    return 1;
  const int max_three = rank_box ? 3 : 4;
  const int max_five = rank_box ? 3 : 5;
  for (int t = 0; t < 100; ++t)
    bound5[t] = fifth_bound(t);
  for (int m = 0; m < 4; ++m)
    for (int n = 0; n < 8; ++n)
      for (int k = 0; k < 32; ++k)
        for (int r = 0; r < 30; ++r)
          if ((m >> (r % 2) & 1) && (n >> (r % 3) & 1) && (k >> (r % 5) & 1))
            residues[m][n][k].push_back(r);
  for (int i = 0; i < 3; ++i) {
    caps[i].resize(ipow(primes[i], 6));
    for (auto &v : caps[i])
      if (std::scanf("%d", &v) != 1)
        return 1;
  }
  for (int h = 0; h <= 11; ++h) {
    build(0, h);
    for (int j = 0; j <= max_three; ++j) {
      build(1, j);
      for (int k = 0; k <= max_five; ++k) {
        build(2, k);
        D = (1 << h) * ipow(3, j) * ipow(5, k);
        visit(0, {0, 0, 0});
      }
    }
  }
  std::fprintf(stderr, "%lld %lld\n", evaluated, emitted);
}

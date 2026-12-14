// Exact seven-site census with at least one missing four-arm pattern.
// See seven-census.tex for the normalization, masks and completeness proof.
// Compile with C++20 and checked signed arithmetic (e.g. -ftrapv).
// OpenMP only distributes independent roots. No floating-point operations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
constexpr int d = 5, N = d + 4, W = 1 << d;
using Bits = uint32_t;
using Row = array<int64_t, N>;
using Matrix = array<Row, d>;
using Arms = array<Row, 2 * d>;
using Label = Bits;
struct Entry {
  Row v;
  Label l;
};
using List = vector<Entry>;
constexpr Bits bit(int w) { return Bits(1) << w; }
constexpr bool odd(int i) { return popcount((unsigned)i) % 2; }
constexpr Label all = []() {
  Bits v = 0;
  for (int i = 0; i < W; i++)
    if (odd(i))
      v |= bit(i);
  return v;
}();
constexpr Label combine(Label a, Label b) {
  return (!a || !b || (a & b)) ? 0 : (a | b);
}
// Each row is the eliminated B_i on (A_1,...,A_5,delta,U,V,R).
// The first off-diagonal nonzero in each A column is normalized to -1.
Matrix decode(unsigned code) {
  Matrix b{};
  for (int i = 0; i < d; i++) {
    b[i][d] = 1;
    bool first = true;
    for (int j = 0; j < d; j++)
      if (j != i) {
        b[j][i] = (first || !(code & 1)) ? -1 : 1;
        if (!first)
          code >>= 1;
        first = false;
      }
  }
  return b;
}
vector<unsigned> orbits() {
  vector<unsigned> out;
  vector<bool> seen(1u << (d * (d - 2)));
  for (unsigned code = 0; code < seen.size(); code++) {
    if (seen[code])
      continue;
    out.push_back(code);
    auto b = decode(code);
    array<int, d> p{};
    iota(p.begin(), p.end(), 0);
    do {
      unsigned y = 0, z = 1;
      for (int i : p) {
        int a = 0;
        for (int j : p)
          if (i != j) {
            if (!a)
              a = b[j][i];
            else {
              if (b[j][i] != a)
                y |= z;
              z <<= 1;
            }
          }
      }
      seen[y] = true;
    } while (next_permutation(p.begin(), p.end()));
    if (!seen[code])
      abort();
  }
  return out;
}
bool normalize(Row &v) {
  int64_t div = 0;
  for (auto x : v)
    if (x) {
      if (div == 0)
        div = x;
      else
        div = div < 0 ? -gcd(div, x) : gcd(div, x);
      if (div == 1 || div == -1)
        break;
    }
  if (!div)
    return false;
  if (div != 1)
    for (auto &x : v)
      x /= div;
  return true;
}
int where(const Row &v) {
  int j = 0;
  while (j < N && !v[j])
    j++;
  if (j == N)
    abort();
  return j;
}
// Quotient by the line spanned by w. The pivot coordinate becomes zero.
Row project(Row r, const Row &w, int p) {
  int64_t a = r[p], b = w[p];
  if (a)
    for (int i = 0; i < N; i++)
      r[i] = b * r[i] - a * w[i];
  return r;
}
// Open addressing is only an index. Merging requires equality of the
// entire normalized vector. Signed products are checked in the replay.
struct Node {
  List rays;
  vector<int> slots;
  Label missing;
  void clear(Label all, int n) {
    rays.clear();
    slots.assign(bit_ceil((unsigned)n * 2), -1);
    missing = all;
  }
  bool put(Row v, Label l) {
    if (!normalize(v)) {
      // Forced row. Its readings must still be missing.
      if (!l || (l & ~missing))
        return false;
      missing ^= l;
      return true;
    }
    unsigned h = 17;
    for (int64_t x : v)
      h = h * 65599 + static_cast<unsigned>(x);
    h = (h ^ (h >> 16)) * 0x21f0aaad;
    h ^= h >> 16;
    for (int j = h & (slots.size() - 1);; j = (j + 1) & (slots.size() - 1)) {
      int &i = slots[j];
      if (i == -1) {
        i = rays.size();
        rays.push_back({v, l});
        return true;
      }
      if (rays[i].v == v) {
        rays[i].l = combine(rays[i].l, l);
        return true;
      }
    }
  }
};

struct Stats {
  long long n[3][N + 1]{}, completed[3][N + 1]{};
  void merge(const Stats &a) {
    for (int j = 0; j < 3; j++)
      for (int i = 0; i <= N; i++) {
        n[j][i] += a.n[j][i];
        completed[j][i] += a.completed[j][i];
      }
  }
  void dump() {
    for (int j = 0; j < 3; j++) {
      printf("stage %d visited:completed ", j);
      for (int i = 0; i <= N; i++)
        printf("%lld:%lld ", n[j][i], completed[j][i]);
      printf("\n");
    }
  }
};
struct Solver {
  Stats stats;
  Node nodes[N];
  Row piv[N]{};
  Arms arms;
  Matrix b;
  array<Row, 2 * d + 4> physical{};
  // Five independent singleton rows have already been eliminated.
  // The low-rank leaves have sign span dimension 5+2. At depth 8
  // the unique normal is recovered up to scale by back-substitution.
  void emit(int depth) const {
    if (depth == 2)
      return;
    if (depth != N - 1)
      abort();
    Row v;
    v.fill(1);
    for (int j = 0; j < depth; j++)
      v[where(piv[j])] = 0;
    for (int i = N - 2; i >= 0; i--) {
      auto r = piv[i];
      int p = where(r);
      int64_t dot = inner_product(r.begin(), r.end(), v.begin(), int64_t(0));
      for (auto &e : v)
        e *= r[p];
      v[p] = -dot;
      if (!normalize(v))
        abort();
    }
    array<pair<int64_t, int64_t>, 7> pts;
    for (int i = 0; i < d + 2; i++) {
      const auto &v1 = physical[2 * i], &v2 = physical[2 * i + 1];
      auto x = abs(inner_product(v.begin(), v.end(), v1.begin(), int64_t(0)));
      auto y = abs(inner_product(v.begin(), v.end(), v2.begin(), int64_t(0)));
      pts[i] = minmax(x, y);
    }
    sort(pts.begin(), pts.end());
    int64_t g = 0;
    for (auto [x, y] : pts)
      g = gcd(g, gcd(x, y));
    if (g == 0)
      abort();
    for (auto &[x, y] : pts) {
      x /= g;
      y /= g;
    }
    constexpr array<pair<int64_t, int64_t>, 7> expected{
        {{5, 9}, {5, 13}, {7, 59}, {9, 31}, {13, 33}, {19, 45}, {33, 43}}};
    if (pts != expected)
      abort();
  }

  // Rebuild the linear map on basis vectors with a *common* scale.
  // Mark all old residuals except their forced signings forbidden.
  // Stage 1 adds y=01 and the remaining y=00 vetoes. Stage 2 adds
  // y=10 on even x and y=11 on odd x, which can share a 32-bit mask.
  bool append(int stage, int depth) {
    Node &a = nodes[depth];

    array<Row, N> proj;
    for (int j = 0; j < N; j++) {
      Row f{};
      f[j] = 1;
      proj[j] = f;
    }
    for (int j = 0; j < depth; j++) {
      auto &r = piv[j];
      int k = where(r);
      int64_t g = 0;
      for (auto &v : proj) {
        auto m = v[k];
        for (int h = 0; h < N; h++)
          if (v[h] || r[h]) {
            v[h] = v[h] * r[k] - m * r[h];
            g = gcd(g, v[h]);
          }
      }
      if (!g)
        abort();
      for (auto &v : proj)
        for (auto &x : v)
          x /= g;
    }
    auto transform = [&](Row v) {
      Row out{};
      for (int j = 0; j < N; j++)
        if (v[j])
          for (int k = 0; k < N; k++)
            out[k] += v[j] * proj[j][k];
      return out;
    };
    a.clear(stage == 1 ? ~all : ~Bits(0), 8192);
    Row unit{};
    unit[d] = 1;
    if (!a.put(transform(unit), 0))
      abort();

    copy(arms.begin(), arms.end(), physical.begin());
    // Twice exterior coefficients are alpha +- gamma and beta +- eta.
    // alpha+beta=delta; U,V=alpha+-eta; R=beta+gamma.
    physical[2 * d][d] = 1;
    physical[2 * d][d + 3] = -1;
    physical[2 * d + 1][d] = -1;
    physical[2 * d + 1][d + 1] = physical[2 * d + 1][d + 2] =
        physical[2 * d + 1][d + 3] = 1;
    physical[2 * d + 2][d] = 1;
    physical[2 * d + 2][d + 1] = -1;
    physical[2 * d + 3][d] = 1;
    physical[2 * d + 3][d + 2] = -1;
    for (int j = 0; j < 2 * d + 4; j++) {
      if (!a.put(transform(physical[j]), 0))
        return false;
      if (j % 2)
        for (int s : {-1, 1}) {
          auto r = physical[j];
          for (int k = 0; k < N; k++)
            r[k] += s * physical[j - 1][k];
          if (!a.put(transform(r), 0))
            return false;
        }
    }
    // Representatives up to whole reversal, two per exterior reading.
    // At y=10 the second representative uses beta-gamma.
    array<Row, 8> levels{};
    levels[0][d] = 1;
    levels[1][d] = -1;
    levels[1][d + 1] = levels[1][d + 2] = 1;
    levels[2][d + 1] = 1;
    levels[3][d + 2] = 1;
    levels[4][d + 3] = 1;
    levels[5][d] = 2;
    levels[5][d + 1] = levels[5][d + 2] = levels[5][d + 3] = -1;
    levels[6][d] = -1;
    levels[6][d + 1] = levels[6][d + 3] = 1;
    levels[7][d] = -1;
    levels[7][d + 2] = levels[7][d + 3] = 1;
    for (auto &v : levels)
      v = transform(v);
    for (int w = 0; w < W; w++)
      for (int z = 0; z < W; z++) {
        Row g{};
        for (int i = 0; i < d; i++) {
          int s = (z >> i & 1) ? -1 : 1;
          if (w >> i & 1)
            for (int k = 0; k < N; k++)
              g[k] += s * b[i][k];
          else
            g[i] += s;
        }
        g = transform(g);
        for (int j = 0; j < (stage == 1 ? 4 : 8); j++) {
          Row r = g;
          for (int k = 0; k < N; k++)
            r[k] -= levels[j][k];
          if (j == 0 || (stage == 2 && j < 4)) {
            if (r == Row{})
              continue;
            if (!a.put(r, 0))
              return false;
            continue;
          }
          // The second 00 level is absent by hypothesis, including
          // when the first 00 level already covers this reading.
          bool eligible = j != 1 && (j < 6 ? !odd(w) : odd(w));
          if (stage == 1 && j == 3 && w == 0)
            eligible = false;
          if (stage == 2 && j == 5 && w == 0)
            eligible = false;
          if (!a.put(r, eligible ? bit(w) : 0))
            return false;
        }
      }
    return true;
  }
  void search(int stage, int depth) {
    stats.n[stage][depth]++;
    auto &a = nodes[depth];
    if (!a.missing) {
      stats.completed[stage][depth]++;
      if (stage == 2) {
        emit(depth);
        return;
      }
      auto backup = move(a);
      if (append(stage + 1, depth))
        search(stage + 1, depth);
      a = move(backup);
      return;
    }
    int hits[W] = {};
    for (auto &e : a.rays)
      if (e.l && !(e.l & ~a.missing))
        for (Bits x = e.l; x; x &= x - 1)
          hits[countr_zero(x)]++;
    int best = W * 2 + 1;
    Label target = 0;
    for (Bits x = a.missing; x; x &= x - 1) {
      int j = countr_zero(x);
      if (hits[j] < best)
        best = hits[j], target = bit(j);
    }
    if (!best)
      return;
    if (depth >= N - 1)
      abort();
    for (auto &e : a.rays)
      if ((e.l & target) && !(e.l & ~a.missing)) {
        auto &child = nodes[depth + 1];
        child.clear(a.missing ^ e.l, a.rays.size());
        int p = where(e.v);
        bool ok = true;
        piv[depth] = e.v;
        for (auto &f : a.rays)
          if (&e != &f && !child.put(project(f.v, e.v, p), f.l)) {
            ok = false;
            break;
          }
        if (ok)
          search(stage, depth + 1);
      }
  }
  // Stage 0. Every odd x must hit delta once, no even x may hit it.
  void solve(unsigned code) {
    b = decode(code);
    auto &root = nodes[0];
    root.clear(all, W * W + 4 * d * d + 2 * d + 1);
    Row t{};
    t[d] = 1;
    if (!root.put(t, 0))
      abort();
    for (int i = 0; i < d; i++) {
      for (int s = 0; s < 2; s++) {
        auto &r = arms[2 * i + s];
        for (int k = 0; k < N; k++)
          r[k] = (i == k) + (s ? 1 : -1) * b[i][k];
        if (!root.put(r, 0))
          return;
        for (int j = 2 * i; j < 2 * i + s; j++)
          for (int a : {-1, 1}) {
            Row v;
            for (int k = 0; k < N; k++)
              v[k] = r[k] + a * arms[j][k];
            if (!root.put(v, 0))
              return;
          }
      }
    }
    for (int w = 0; w < W; w++)
      for (int z = 0; z < W; z++) {
        Row v{};
        v[d] = -1;
        for (int i = 0; i < d; i++) {
          int s = (z >> i & 1) ? -1 : 1;
          if (w >> i & 1)
            for (int k = 0; k < N; k++)
              v[k] += s * b[i][k];
          else
            v[i] += s;
        }
        if (!root.put(v, odd(w) ? bit(w) : 0))
          return;
      }
    search(0, 0);
  }
};
int main() {
  auto roots = orbits();
  if (roots.size() != 360)
    abort();
  Stats total;
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < int(roots.size()); ++i) {
    Solver worker;
    worker.solve(roots[i]);
#pragma omp critical
    {
      total.merge(worker.stats);
    }
  }
  printf("sites=7 interior=5 roots=%zu\n", roots.size());
  total.dump();
  if (total.completed[2][2] != 2 || total.completed[2][8] != 100)
    abort();
  puts("All rank-13 leaves have primitive absolute pairs 5 9 / 5 13 / 7 59 / 9 "
       "31 / 13 33 / 19 45 / 33 43");
}

// Exhaust all unique parity sections on seven paired sites.
// See seven-census.tex for the normalization and completeness proof.
// C++20, optionally OpenMP. Enable signed overflow checks on replay.
// No arguments gives the complete search. Two arguments specify a
// nonempty half-open interval of the 1,900 representative indices.
//
// The first five sites contribute levels X,
// the last two choose one of delta, zeta=U+V-delta, U, V, W and their
// reflected or translated levels. U,V appear only as U+V in stage 0.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string_view>
#include <utility>
#include <vector>
using namespace std;
constexpr int SITES = 5;
constexpr int d = SITES, N = d + 4, W = 1 << d;
using Bits = uint32_t;
using Row = array<int64_t, N>;
using Matrix = array<Row, d>;
using Arms = array<Row, 2 * d>;
using Label = Bits;
struct Flags {
  Bits minority{};
  array<Bits, d> neg{};
  void add(const Flags &b) {
    minority |= b.minority;
    for (int i = 0; i < d; ++i)
      neg[i] |= b.neg[i];
  }
};
struct Entry {
  Row v;
  Label l;
  Flags f;
};
array<unsigned, 65536> canon;
constexpr auto stars = []() {
  array<Bits, W> a{};
  for (int c = 0; c < W; c++)
    for (int i = 0; i < d; i++)
      a[c] |= (1u << (c ^ (1u << i)));
  return a;
}();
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
Matrix decode(unsigned code) {
  Matrix b{};
  for (int i = 0; i < d; i++) {
    b[i][d] = 1;
    if (i == 0 && (code & (1u << 15))) {
      b[i][d] = -1;
      b[i][d + 1] = b[i][d + 2] = 1;
    }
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
// Permute the five interior sites, fixing the exceptional singleton
// if present. Renormalize the off-diagonal signs in each A column.
vector<unsigned> orbits() {
  vector<unsigned> out;
  vector<bool> seen(2u << (d * (d - 2)));
  for (unsigned code = 0; code < seen.size(); code++) {
    if (seen[code])
      continue;
    out.push_back(code);
    auto b = decode(code);
    array<int, d> p{};
    iota(p.begin(), p.end(), 0);
    do {
      if ((code >> 15) && p[0])
        continue;
      unsigned y = code & (1u << 15), z = 1;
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
      if (!seen[y])
        canon[y] = code;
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
  Flags known;
  void clear(Label all, int n) {
    rays.clear();
    slots.assign(bit_ceil((unsigned)n * 2), -1);
    missing = all;
    known = {};
  }
  bool put(Row v, Label l, const Flags &f = {}) {
    if (!normalize(v)) {
      // Forced row. Its readings must still be missing.
      if (!l || (l & ~missing))
        return false;
      missing ^= l;
      known.add(f);
      return true;
    }
    unsigned h = 17;
    for (auto x : v)
      h = h * 65599 + unsigned(x);
    h = (h ^ (h >> 16)) * 0x21f0aaad;
    h ^= h >> 16;
    for (int j = h & (slots.size() - 1);; j = (j + 1) & (slots.size() - 1)) {
      int &i = slots[j];
      if (i == -1) {
        i = rays.size();
        rays.push_back({v, l, f});
        return true;
      }
      if (rays[i].v == v) {
        rays[i].l = combine(rays[i].l, l);
        if (rays[i].l)
          rays[i].f.add(f);
        return true;
      }
    }
  }
};

struct Stats {
  long long first{}, second{};
  long long n[3][N + 1]{}, completed[3][N + 1]{};
  void merge(const Stats &a) {
    first += a.first;
    second += a.second;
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
  void emit(int depth) {
    // Five independent singleton equations precede the stored pivots.
    // Dim 7 is a cycle. At dim 13 recover the unique primitive normal.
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
      auto &v1 = physical[2 * i], &v2 = physical[2 * i + 1];
      auto x = abs(inner_product(v.begin(), v.end(), v1.begin(), int64_t(0)));
      auto y = abs(inner_product(v.begin(), v.end(), v2.begin(), int64_t(0)));
      pts[i] = minmax(x, y);
    }
    sort(pts.begin(), pts.end());
    int64_t g = 0;
    for (auto [x, y] : pts)
      g = gcd(g, gcd(x, y));
    if (!g)
      abort();
    for (auto &[x, y] : pts) {
      x /= g;
      y /= g;
    }
    using Pairs = decltype(pts);
    constexpr Pairs first{
        {{5, 9}, {5, 13}, {7, 59}, {9, 31}, {13, 33}, {19, 45}, {33, 43}}};
    constexpr Pairs second{
        {{1, 13}, {3, 27}, {7, 13}, {15, 41}, {15, 67}, {19, 35}, {19, 41}}};
    if (pts == first)
      ++stats.first;
    else if (pts == second)
      ++stats.second;
    else
      abort(); // An additional class would invalidate the reported census.
  }

  unsigned root_code = 0;
  // The chosen cut has at most six minority X readings. An even change
  // of origin preserves the target labels. Whenever all five neighbors
  // of another center are fixed, normalize their signs independently
  // in each row and compare the resulting root orbit to the current one.
  bool acceptable(const Node &a) {
    auto &info = a.known;
    if (popcount(info.minority) > 6)
      return false;
    if (!root_code)
      return true;
    for (int c = 1; c < W; c++)
      if (!odd(c) && !(stars[c] & a.missing)) {
        Bits minority = stars[c] & info.minority;
        if (popcount(minority) > 1)
          continue;
        unsigned code = minority ? bit(15) : 0;
        if (code > root_code)
          continue;
        if (code == 0 && root_code >= bit(15))
          return false;
        array<int, d> p{0, 1, 2, 3, 4};
        if (minority)
          swap(p[0], p[countr_zero(unsigned(countr_zero(minority) ^ c))]);
        unsigned z = 1;
        for (int i : p) {
          int a = -1;
          for (int j : p)
            if (i != j) {
              int b = (info.neg[i] >> (c ^ bit(j))) & 1;
              if (a < 0)
                a = b;
              else {
                if (a != b)
                  code |= z;
                z <<= 1;
              }
            }
        }
        if (canon[code] < root_code)
          return false;
      }
    return true;
  }
  // Recompute all target levels on a common scale. Earlier hits
  // already forced at this depth persist. Ban all other earlier rows.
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
    // alpha+beta=delta; U,V=alpha+-eta; W=beta+gamma.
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
    // The two orientations for each of 00, 01, 10, 11 in turn.
    // At 10 we use beta-gamma by reversing all interior signs.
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
          if (j < 2 * stage) {
            if (r == Row{})
              continue;
            if (!a.put(r, 0))
              return false;
            continue;
          }
          bool eligible = j < 6 ? !odd(w) : odd(w);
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
    if (!stage && !acceptable(a))
      return;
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
    // This stage has 7+stage variables. In the final two-dimensional
    // quotient one more pivot leaves only the forbidden delta line.
    // A pivot must therefore cover all missing labels at once. Every
    // other line is distinct, so none is killed by such a pivot.
    if (depth == 5 + stage) {
      for (auto &e : a.rays)
        if (e.l == a.missing) {
          auto &child = nodes[depth + 1];
          child.missing = 0;
          child.known = a.known;
          child.known.add(e.f);
          piv[depth] = e.v;
          search(stage, depth + 1);
        }
      return;
    }
    if (depth >= 6 + stage)
      abort();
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
        if (!stage && popcount(a.known.minority | e.f.minority) > 6)
          continue;
        if (e.l == a.missing) {
          child.missing = 0;
          child.known = a.known;
          child.known.add(e.f);
          piv[depth] = e.v;
          search(stage, depth + 1);
          continue;
        }
        child.clear(a.missing ^ e.l, a.rays.size());
        child.known = a.known;
        child.known.add(e.f);
        int p = where(e.v);
        bool ok = true;
        piv[depth] = e.v;
        // At dimension three first test whether admissible rows
        // alone could give the required last pivot. If they can,
        // still check every veto before accepting the child.
        if (depth == 4 + stage) {
          for (auto &f : a.rays)
            if (f.l && !(f.l & ~child.missing))
              if (!child.put(project(f.v, e.v, p), f.l, f.f))
                abort();
          if (none_of(child.rays.begin(), child.rays.end(),
                      [&](auto &q) { return q.l == child.missing; }))
            continue;
          for (auto &f : a.rays)
            if (&e != &f && (!f.l || (f.l & ~child.missing)))
              if (!child.put(project(f.v, e.v, p), 0))
                abort();
        } else {
          for (auto &f : a.rays)
            if (&e != &f && !child.put(project(f.v, e.v, p), f.l, f.f)) {
              ok = false;
              break;
            }
        }
        if (ok)
          search(stage, depth + 1);
      }
  }
  // For each odd interior word there must be exactly one hit across
  // both 00 levels. Other words are forbidden. Preserve signs for stars.
  void solve(unsigned code) {
    b = decode(code);
    root_code = code;
    auto &root = nodes[0];
    root.clear(all, 2 * W * W + 4 * d * d + 2 * d + 1);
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
        Flags flags;
        for (int i = 0; i < d; i++)
          if (z & bit(i))
            flags.neg[i] = bit(w);
        if (!root.put(v, odd(w) ? bit(w) : 0, flags))
          return;
        v[d] += 2;
        v[d + 1]--;
        v[d + 2]--;
        flags.minority = bit(w);
        if (!root.put(v, odd(w) ? bit(w) : 0, flags))
          return;
      }
    search(0, 0);
  }
};

static int index_arg(string_view str) {
  int value;
  auto end = str.data() + str.size();
  auto res = from_chars(str.data(), end, value);
  if (res.ec != errc{} || res.ptr != end || value < 0 || value > 1900)
    return -1;
  return value;
}

int main(int argc, char **argv) {
  const auto roots = orbits();
  if (roots.size() != 1900)
    abort();
  const int start = argc == 3 ? index_arg(argv[1]) : 0;
  const int stop = argc == 3 ? index_arg(argv[2]) : int(roots.size());
  if ((argc != 1 && argc != 3) || start < 0 || stop <= start) {
    fprintf(stderr,
            "Expected no arguments or indices 0 <= start < stop <= 1900.\n");
    return 2;
  }
  Stats total;
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = start; i < stop; ++i) {
    Solver worker;
    worker.solve(roots[i]);
#pragma omp critical
    {
      total.merge(worker.stats);
    }
  }
  if (total.n[0][0] != stop - start ||
      total.completed[2][8] != total.first + total.second)
    abort();
  printf("range %d %d of %zu\n", start, stop, roots.size());
  total.dump();
  printf("cycle %lld A %lld B %lld\n", total.completed[2][2], total.first,
         total.second);
}

// Exact projective search for a triple of identical sites whose collapse
// gives a single signed cycle. See rigid-twins.tex and rigid-search.tex.
// Build for 3, 4, 5 or 6 interior vertices, using -DDIM=... .
#include <algorithm>
#include <array>
#include <bit>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
#ifndef DIM
#define DIM 3
#endif
static_assert(DIM >= 3 && DIM <= 6 && INT_MAX >= 2147483647);
constexpr int d = DIM, N = d + 2, W = 1 << d;
using Row = array<int, N>;
using Bits = uint64_t;
// Two bit sets of covered readings, one for each endpoint sign q.
// An empty label on a row vetoes its entire projective line.
struct Label {
    Bits yes, no;
    bool blocked() const { return !(yes | no); }
    bool hits(Label o) const { return (yes & o.yes) || (no & o.no); }
    int size() const { return popcount(yes) + popcount(no); }
    Label combine(Label o) const {
        return blocked() || o.blocked() || hits(o) ? Label{}
                                                   : Label{yes | o.yes, no | o.no};
    }
    Label minus(Label o) const { return {yes & ~o.yes, no & ~o.no}; }
};
struct Entry {
    Row v;
    Label l;
};
using List = vector<Entry>;
// Column order A, B, A', B' in the path equation. Rows index support parity.
constexpr int table[2][4][2] = {{{-2, 0}, {0, 2}, {-1, 3}, {-3, 1}},
                                {{-1, 0}, {0, -1}, {-2, -3}, {-3, -2}}};
constexpr Bits univ = ~Bits(0) >> (64 - W);
List initial(int bound) {
    // An entry represents the vanishing of a linear form, with the
    // interior coefficients first, then the two endpoint parameters.
    List lines;
    for (int s = 0; s < W; s++)
        for (int neg = s;; neg = (neg - 1) & s) {
            int n = popcount((unsigned)s), match = 0;
            Row base{};
            for (int i = 0; i < d; i++)
                if (s >> i & 1) {
                    base[i] = (neg >> i & 1) ? 1 : -1;
                    match |=
                        (((neg >> i) & 1) ^ (popcount((unsigned)s & ((1u << i) - 1)) & 1))
                        << i;
                }
            Bits word = 0;
            for (int x = 0; x < W; x++)
                if ((x & s) == match)
                    word |= Bits(1) << x;
            auto put = [&](int a, int b, Label l = {}) {
                if (a || b || s) {
                    auto r = base;
                    r[d] = a;
                    r[d + 1] = b;
                    lines.push_back({r, l});
                }
            };
            // Dissociation, both triples nonuniform, then path branches.
            for (int i : {-3, 0, 3})
                for (int j : {-3, 0, 3})
                    put(i, j);
            for (int i : {-1, 1, -2, 2})
                for (int j : {-1, 1, -2, 2})
                    put(i, j);
            for (int q : {1, -1})
                for (int par = 0; par < 2; par++)
                    for (auto &p : table[par]) {
                        bool ok = (n % 2 == par && n <= bound);
                        put(p[0], p[1] * q,
                            ok ? Label{q == 1 ? word : 0, q == -1 ? word : 0} : Label{});
                    }
            if (!neg)
                break;
        }
    return lines;
}
bool normalize(Row &v) {
    int div = 0;
    for (int x : v)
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
        for (int &x : v)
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
    int a = r[p], b = w[p];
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
            if (l.blocked() || l.minus(missing).size())
                return false;
            missing = missing.minus(l);
            return true;
        }
        unsigned h = 17;
        for (int x : v)
            h = h * 65599 + x;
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
                rays[i].l = rays[i].l.combine(l);
                return true;
            }
        }
    }
};
struct Solver {
    Node nodes[d + 1];
    long long count[d + 1]{}, surv[d + 1]{};
    void search(int depth) {
        count[depth]++;
        auto &a = nodes[depth];
        if (a.missing.blocked()) {
            fprintf(stderr, "Candidate completion at depth %d. Exclusion failed.\n", depth);
            abort();
        }
        int hits[2 * W] = {};
        for (auto &e : a.rays)
            if (!e.l.blocked() && !e.l.minus(a.missing).size()) {
                for (Bits x = e.l.yes; x; x &= x - 1)
                    hits[countr_zero(x)]++;
                for (Bits x = e.l.no; x; x &= x - 1)
                    hits[W + countr_zero(x)]++;
            }
        // Choose the least covered remaining reading, breaking ties by x then q.
        int best = 4 * W + 1;
        Label target{};
        for (int x = 0; x < W; x++) {
            auto bit = Bits(1) << x;
            if ((a.missing.yes & bit) && hits[x] < best)
                best = hits[x], target = {bit, 0};
            if ((a.missing.no & bit) && hits[W + x] < best)
                best = hits[W + x], target = {0, bit};
        }
        if (!best)
            return;
        if (depth >= d)
            abort();
        surv[depth]++;
        for (auto &e : a.rays)
            if (e.l.hits(target) && !e.l.minus(a.missing).size()) {
                auto &b = nodes[depth + 1];
                b.clear(a.missing.minus(e.l), a.rays.size());
                int p = where(e.v);
                bool ok = true;
                for (auto &f : a.rays)
                    if (&e != &f && !b.put(project(f.v, e.v, p), f.l)) {
                        ok = false;
                        break;
                    }
                if (ok)
                    search(depth + 1);
            }
    }
    // Absorb signs into c_j and the endpoint b. Substitute a=P+Q/5,
    // b=-P+Q/5, with Q on S minus P, then clear the denominator.
    void run(int S, int P, const List &src) {
        auto &a = nodes[0];
        a.clear({univ, univ}, src.size());
        for (auto e : src) {
            auto v = e.v;
            int i = v[d], j = v[d + 1];
            v[d] = v[d + 1] = 0;
            for (int k = 0; k < d; k++) {
                v[k] *= 5;
                if (S >> k & 1)
                    v[k] += (P >> k & 1) ? 5 * (i - j) : i + j;
            }
            if (!a.put(v, e.l))
                return;
        }
        search(0);
    }
};
int main() {
    // Include size three as an independent check of the shorter argument.
    for (int k = 3; k <= d; k += 2) {
        auto full = initial(k);
        vector<pair<int, int>> roots;
        for (int s = 0; s < W; s++)
            if (popcount((unsigned)s) == k)
                for (int p = s; p; p = (p - 1) & s)
                    if (p != s && popcount((unsigned)p) % 2)
                        roots.push_back({s, p});
        Solver sum;
#pragma omp parallel for schedule(dynamic)
        for (int j = 0; j < (int)roots.size(); j++) {
            auto [s, p] = roots[j];
            Solver worker;
            worker.run(s, p, full);
#pragma omp critical
            for (int i = 0; i < d; i++)
                sum.count[i] += worker.count[i], sum.surv[i] += worker.surv[i];
        }
        Node raw;
        raw.clear({univ, univ}, full.size());
        for (auto &e : full)
            if (!raw.put(e.v, e.l))
                abort();
        const auto banned = count_if(raw.rays.begin(), raw.rays.end(),
                                     [](const Entry &e) { return e.l.blocked(); });
        printf("interior=%d maximum=%d lines=%zu vetoes=%td roots=%zu visited:branched", d,
               k, raw.rays.size(), banned, roots.size());
        for (int i = 0; i < d; i++)
            printf(" %lld:%lld", sum.count[i], sum.surv[i]);
        printf(" completions=0\n");
    }
}

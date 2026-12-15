/* Exhaust terminal five-point tests on nines and tens over a prime field.
 * Build with cc -std=c11 -O3 -Wall -Wextra (keep assertions enabled).
 * See docs/papers/ring-motion-manuscript/nine-replay.md for CSV columns.
 * The program searches each prime separately. No stored candidate data.
 */
#ifdef NDEBUG
#error "Keep the verification assertions enabled"
#endif
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXP 421
/* A point has four barycentric residues of sum one. A direction has
 * sum zero, so the same encoding by the first three entries works. */
typedef struct {
    int a[4];
} pt;
static int p, inv[MAXP], n, k, nb;
static pt *v, *bases;
static uint16_t *label;
static int *masks;
static int *starts;

static inline int id(pt x) { return (x.a[0] * p + x.a[1]) * p + x.a[2]; }
static inline int mod(int a) { return (a + p * p) % p; }
/* Change coordinates by replacing basis site j by x, whose j entry
 * is nonzero. The same pivot works on partial elimination columns. */
static inline pt exch(pt x, pt y, int j) {
    int t = y.a[j] * inv[x.a[j]] % p;
    for (int i = 0; i < 4; i++)
        y.a[i] = mod(y.a[i] - x.a[i] * t);
    y.a[j] = t;
    return y;
}
/* Nonconstant binary affine functions modulo complementation are
 * fixed by their values on the first three basis sites, with last 0. */
static int cov(pt x) {
    int res = 0;
    for (int i = 1; i <= 7; i++) {
        int t = 0;
        for (int j = 0; j < 3; j++)
            if (i >> j & 1)
                t += x.a[j];
        if (t % p <= 1)
            res |= 1 << i;
    }
    return res;
}
/* All nonzero multiples of the unique dependence must avoid age one. */
static int accepted(int *a) {
    for (int t = 1; t < p; t++) {
        int s = 0;
        for (int i = 0; i < 5; i++)
            s += t * a[i] % p;
        if (s == p)
            return 0;
    }
    return 1;
}
/* Assign a single label to the whole orbit. Choose the omitted site
 * in every permissible way and permute the four basis labels. */
static void add(int *b, int phase) {
    pt x;
    int t = p - inv[b[0]];
    for (int i = 0; i < 4; i++)
        x.a[i] = t * b[i + 1] % p;
    if (label[id(x)])
        return;
    int c = cov(x);
    if (phase < 3 && (c == 0 ? 0 : ((c & (c - 1)) ? 2 : 1)) != phase)
        return;
    if (!accepted(b))
        return;
    ++k;
    assert(k <= UINT16_MAX);
    bases[k] = x;
    starts[k] = n;
    for (int i = 0; i < 5; i++)
        if (b[i]) {
            int d[4], m = 0;
            for (int j = 0; j < 5; j++)
                if (j != i)
                    d[m++] = b[j] * (p - inv[b[i]]) % p;
            for (int u = 0; u < 4; u++)
                for (int w = 0; w < 4; w++)
                    if (w != u)
                        for (int z = 0; z < 4; z++)
                            if (z != u && z != w) {
                                pt y = {{d[u], d[w], d[z], d[6 - u - w - z]}};
                                if (!label[id(y)]) {
                                    assert(n < 120 * UINT16_MAX);
                                    label[id(y)] = k;
                                    masks[n] = cov(y);
                                    v[n++] = y;
                                }
                            }
        }
}
static void init(void) {
    for (int i = 1; i < p; i++)
        for (int j = 1; j < p; j++)
            if (i * j % p == 1)
                inv[i] = j;
    for (int i = 1; i < p; i++)
        assert(inv[i]);
    label = calloc(p * p * p, sizeof(*label));
    v = malloc(120UL * UINT16_MAX * sizeof(pt));
    bases = malloc((UINT16_MAX + 1) * sizeof(pt));
    starts = malloc((UINT16_MAX + 1) * sizeof(int));
    masks = malloc(120UL * UINT16_MAX * sizeof(int));
    assert(label && v && bases && masks && starts);
    /* Normalize one nonzero coefficient to 1 and sort the remaining four.
     * Process full circuits first in order of binary cover count (0,1,more).
     * A zero entry can only occur once, and is sorted first in phase 3. */
    for (int phase = 0; phase <= 3; phase++) {
        for (int i = phase == 3 ? 0 : 1; i < (phase == 3 ? 1 : p); i++)
            for (int j = i ? i : 1; j < p; j++)
                for (int l = j; l < p; l++) {
                    int h = mod(-1 - i - j - l);
                    if (h >= l) {
                        int b[] = {1, i, j, l, h};
                        add(b, phase);
                    }
                }
        if (phase == 2)
            nb = k;
    }
}
/* Every triple of this frame with x,y must span, pass the age test,
 * and have label at least the minimum a. */
static inline int pass(pt x, pt y, int a) {
    for (int j = 0; j < 4; j++) {
        if (!x.a[j]) {
            if (!y.a[j] || label[id(exch(y, x, j))] < a)
                return 0;
        } else if (label[id(exch(x, y, j))] < a)
            return 0;
    }
    return 1;
}
/* Check y,z with every triple from the full five-site anchor,
 * successively omitting each of its five sites to get a frame. */
static int compatible(pt x, pt y, pt z, int a) {
    if (!pass(y, z, a))
        return 0;
    for (int j = 0; j < 4; j++)
        if (!pass(exch(x, y, j), exch(x, z, j), a))
            return 0;
    return 1;
}
/* General five-site check by finding a basis and normalizing the fifth. */
static int valid5(pt u, pt w, pt x, pt y, pt z, int a) {
    pt pts[] = {u, w, x, y, z};
    for (int j = 0; j < 4; j++) {
        int i = j;
        while (i < 5 && !pts[i].a[j])
            i++;
        if (i == 5)
            return 0;
        pt t = pts[j];
        pts[j] = pts[i];
        pts[i] = t;
        for (i = j + 1; i < 5; i++)
            pts[i] = exch(pts[j], pts[i], j);
    }
    return label[id(pts[4])] >= a;
}
static int *cand[11];
/* pts[0..8] span, and every five columns span. A prismatic presentation
   is witnessed by three corners and a matching of the other six sites.
   For each edge the pair has the same sum and the three differences
   have a common direction. Full affine rank makes this transverse. */
static long long nodes[11], support[10], unique_count, multiple_count;
static pt pts[11] = {{{1, 0, 0, 0}}, {{0, 1, 0, 0}}, {{0, 0, 1, 0}}, {{0, 0, 0, 1}}};
static int same_sum(int i, int j, int u, int w) {
    for (int l = 0; l < 4; l++)
        if ((pts[i].a[l] + pts[j].a[l] - pts[u].a[l] - pts[w].a[l]) % p)
            return 0;
    return 1;
}
static pt direction(int i, int j) {
    pt b;
    int f = 0;
    for (int l = 0; l < 4; l++) {
        int z = mod(pts[i].a[l] - pts[j].a[l]);
        if (z && !f)
            f = inv[z];
        b.a[l] = z * f % p;
    }
    assert(f);
    return b;
}
static int match(int i, int j, int k, int freebits, int dir) {
    if (!freebits)
        return 1;
    for (int u = 0; u < 9; u++)
        if (freebits >> u & 1)
            for (int w = 0; w < u; w++)
                if ((freebits >> w & 1) && same_sum(i, j, u, w)) {
                    int e = id(direction(u, w));
                    if ((dir < 0 || dir == e) &&
                        match(j, k, i, freebits ^ (1 << u) ^ (1 << w), e))
                        return 1;
                }
    return 0;
}
static int presentations(void) {
    int total[4] = {0}, cnt = 0;
    for (int i = 0; i < 9; i++)
        for (int l = 0; l < 4; l++)
            total[l] += pts[i].a[l];
    for (int i = 0; i < 9; i++)
        for (int j = 0; j < i; j++)
            for (int k = 0; k < j; k++) {
                int ok = 1;
                for (int l = 0; l < 4; l++)
                    if ((3 * (pts[i].a[l] + pts[j].a[l] + pts[k].a[l]) - total[l]) % p) {
                        ok = 0;
                        break;
                    }
                if (ok && match(i, j, k, 511 ^ (1 << i) ^ (1 << j) ^ (1 << k), -1))
                    cnt++;
            }
    return cnt;
}
/* A positive multiplicity vector on a specified support. Fix the
   multiplicities of nonbasis sites. At each basis site the residue
   must then equal the actual count since 0 < count < p. */
static int positive(pt *u, int size, int t, int left, pt residual) {
    if (t == size) {
        int sum = 0;
        for (int i = 0; i < 4; i++) {
            if (!residual.a[i])
                return 0;
            sum += residual.a[i];
        }
        return sum == left;
    }
    for (int b = 1; b <= left - 4 - (size - t - 1); b++) {
        for (int j = 0; j < 4; j++)
            residual.a[j] = mod(residual.a[j] - u[t].a[j]);
        if (positive(u, size, t + 1, left - b, residual))
            return 1;
    }
    return 0;
}
static int minimum_support(void) {
    for (int size = 6; size <= 9 && size <= p; size++) {
        for (unsigned m = 1; m < 512; m++)
            if (__builtin_popcount(m) == size) {
                pt u[9];
                int r = 0;
                for (int i = 0; i < 9; i++)
                    if (m >> i & 1)
                        u[r++] = pts[i];
                for (int j = 0; j < 4; j++) {
                    int i = j;
                    while (i < size && !u[i].a[j])
                        i++;
                    assert(i < size);
                    pt t = u[j];
                    u[j] = u[i];
                    u[i] = t;
                    for (i = j + 1; i < size; i++)
                        u[i] = exch(u[j], u[i], j);
                }
                if (positive(u, size, 4, p, (pt){{0, 0, 0, 0}}))
                    return size;
            }
    }
    return 0;
}
static int dump;
static void classify(void) {
    int cnt = presentations(), s = 0;
    if (cnt == 1)
        unique_count++;
    else if (cnt > 1)
        multiple_count++;
    else {
        s = minimum_support();
        support[s]++;
    }
    if (dump) {
        printf("%d,%d,%d", p, cnt, s);
        for (int i = 4; i < 9; i++)
            for (int j = 0; j < 4; j++)
                printf(",%d", pts[i].a[j]);
        puts("");
    }
}
/* The previous triple may also contain a site r beyond the frame.
 * Cover all such triples, allowing repetitions of a test. */
static int triple(int r, int s, int t, int a) {
    for (int i = 0; i < s; i++)
        if (i != r)
            for (int j = 0; j < i; j++)
                if (j != r)
                    if (!valid5(pts[i], pts[j], pts[r], pts[s], pts[t], a))
                        return 0;
    return 1;
}
/* cand[d] contains individually compatible extensions of pts[0..d).
 * Force the next site to break one surviving binary cover, and choose
 * the earliest such site in the desired extension. Earlier nonbreakers
 * are still eligible. With no cover left, just use increasing order. */
static void rec(int a, int d, int len, int covers) {
    nodes[d]++;
    if (d == 9 && dump != 2)
        classify();
    if (d == 10) {
        if (dump == 2) {
            printf("%d", p);
            for (int i = 4; i < 10; i++)
                for (int j = 0; j < 4; j++)
                    printf(",%d", pts[i].a[j]);
            puts("");
        }
        return;
    }
    if (d + len < 9)
        return;
    int bit = covers & -covers;
    for (int i = 0; i < len; i++) {
        int ii = cand[d][i];
        if (masks[ii] & bit)
            continue;
        int next = 0;
        pts[d] = v[ii];
        for (int j = 0; j < len; j++) {
            int jj = cand[d][j];
            if (j <= i && !(masks[jj] & bit))
                continue;
            pts[d + 1] = v[jj];
            if (!pass(pts[d], pts[d + 1], a))
                continue;
            int ok = 1;
            for (int l = 4; l < d; l++)
                if (!triple(l, d, d + 1, a)) {
                    ok = 0;
                    break;
                }
            if (ok)
                cand[d + 1][next++] = jj;
        }
        if (d + 1 + next >= 9)
            rec(a, d + 1, next, covers & masks[ii]);
    }
}
/* When the anchor admits just one binary function, the first extension
 * y must break it. The test on e1,e2,e3,x,y must still have a binary
 * function: full circuits with none received earlier labels. Set its
 * e3 value to zero by complementation. The other values are c,b1,b2
 * on e0,e1,e2. Then c is neither 0 nor 1 (else shared), and each of x,y
 * with nonzero first coordinate determines it from its binary output.
 * Group sites by (b1,b2,c). Leave y0=0 unfiltered. */
static int offset[4 * MAXP + 2], *bucket, *seen;
static int keys(pt z, int *out) {
    int r = 0;
    if (!z.a[0]) {
        out[0] = 4 * p;
        return 1;
    }
    for (int b = 0; b < 4; b++) {
        int t = ((b & 1) ? z.a[1] : 0) + ((b & 2) ? z.a[2] : 0);
        for (int bit = 0; bit < 2; bit++) {
            int c = mod(mod(bit - t) * inv[z.a[0]]);
            if (c > 1)
                out[r++] = b * p + c;
        }
    }
    return r;
}
static void index_sites(void) {
    int key[9], at[4 * MAXP + 1];
    for (int i = 0; i < n; i++) {
        int r = keys(v[i], key);
        for (int j = 0; j < r; j++)
            offset[key[j] + 1]++;
    }
    for (int j = 0; j <= 4 * p; j++) {
        at[j] = offset[j];
        offset[j + 1] += offset[j];
    }
    bucket = malloc((1 + offset[4 * p + 1]) * sizeof(int));
    seen = calloc(n, sizeof(int));
    assert(bucket && seen);
    for (int i = n - 1; i >= 0; i--) {
        int r = keys(v[i], key);
        for (int j = 0; j < r; j++)
            bucket[at[key[j]]++] = i;
    }
}
static int cmp_index(const void *x, const void *y) { return *(const int *)x - *(const int *)y; }
static int first_extensions(int a, int m, int *ix) {
    int skip = m & -m, nr = 0;
    pt x = bases[a];
    if (!bucket || m != skip || !m) {
        for (int i = starts[a]; i < n; i++)
            if (!(skip & masks[i]) && pass(x, v[i], a))
                ix[nr++] = i;
        return nr;
    }
    int key[9];
    int r = keys(x, key);
    key[r++] = 4 * p;
    for (int t = 0; t < r; t++) {
        int j = key[t];
        for (int b = offset[j]; b < offset[j + 1]; b++) {
            int i = bucket[b];
            if (i < starts[a])
                break;
            if (seen[i] == a || (skip & masks[i]))
                continue;
            seen[i] = a;
            if (pass(x, v[i], a))
                ix[nr++] = i;
        }
    }
    qsort(ix, nr, sizeof(int), cmp_index);
    return nr;
}
/* A locally admissible nine has a full circuit. Anchor its least
 * label, change basis, and seed the recursion with one more site.
 * Test cover breakers first, then append eligible nonbreakers. */
static void run(void) {
    for (int i = 6; i <= 10; i++) {
        cand[i] = malloc(n * sizeof(int));
        assert(cand[i]);
    }
    int *ix = malloc(n * sizeof(int));
    assert(ix);
    for (int a = 1; a <= nb; a++) {
        pt x = bases[a];
        int m = cov(x);
        int skip = m & -m;
        pts[4] = x;

        int nr = first_extensions(a, m, ix);
        if (!nr)
            continue;

        int total = nr;
        if (skip)
            for (int i = starts[a]; i < n; i++)
                if ((skip & masks[i]) && pass(x, v[i], a))
                    ix[total++] = i;

        for (int i = 0; i < nr; i++) {
            pt y = v[ix[i]];
            int e = 0;
            for (int j = i + 1; j < total; j++) {
                pt z = v[ix[j]];
                if (compatible(x, y, z, a))
                    cand[6][e++] = ix[j];
            }
            pts[5] = y;

            rec(a, 6, e, m & masks[ix[i]]);
        }
    }
    free(ix);
}
int main(int argc, char **argv) {
    if (argc != 2 && argc != 3)
        return 2;
    char *end;
    long value = strtol(argv[1], &end, 10);
    if (*end || value < 3 || value >= MAXP)
        return 2;
    p = (int)value;
    for (int i = 2; i * i <= p; i++)
        if (p % i == 0)
            return 2;
    if (argc == 3) {
        if (!strcmp(argv[2], "--nines"))
            dump = 1;
        else if (!strcmp(argv[2], "--tens"))
            dump = 2;
        else
            return 2;
    }
    init();
    if (!getenv("PRISM_DIRECT"))
        index_sites();
    run();
    free(bucket);
    free(seen);
    if (!dump)
        printf("%d,%d,%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n", p, k,
               n, nodes[6], nodes[7], nodes[8], nodes[9], unique_count, multiple_count,
               support[6], support[7], support[8], support[9], support[0], nodes[10]);
    for (int i = 6; i <= 10; i++)
        free(cand[i]);
    free(starts);
    free(label);
    free(bases);
    free(masks);
    free(v);
    return support[0] != 0;
}

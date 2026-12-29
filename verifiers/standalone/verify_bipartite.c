// Two-color check for complete bipartite graphs.
// Input: "n s1 t1 s2 t2", then an n x n matrix. Entry 1 avoids K_{s1,t1}; entry 0 avoids K_{s2,t2}.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint64_t lo, hi; } B128;
static inline B128 band(B128 a, B128 b) { B128 r = {a.lo & b.lo, a.hi & b.hi}; return r; }
static inline int bpop(B128 a) { return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi); }
static inline void bset(B128 *a, int i) { if (i < 64) a->lo |= (1ULL << i); else a->hi |= (1ULL << (i - 64)); }

static int has_kst(int n, int s, int t, const B128 *adj, long long *out_cnt) {
    long long cnt = 0;
    if (s == 2) {
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++)
                if (bpop(band(adj[a], adj[b])) >= t) cnt++;
    } else if (s == 3) {
        for (int a = 0; a < n; a++) {
            B128 ma = adj[a];
            for (int b = a + 1; b < n; b++) {
                B128 mab = band(ma, adj[b]); if (bpop(mab) < t) continue;
                for (int c = b + 1; c < n; c++) if (bpop(band(mab, adj[c])) >= t) cnt++;
            }
        }
    } else if (s == 4) {
        for (int a = 0; a < n; a++) {
            B128 ma = adj[a];
            for (int b = a + 1; b < n; b++) {
                B128 mab = band(ma, adj[b]); if (bpop(mab) < t) continue;
                for (int c = b + 1; c < n; c++) {
                    B128 mabc = band(mab, adj[c]); if (bpop(mabc) < t) continue;
                    for (int d = c + 1; d < n; d++) if (bpop(band(mabc, adj[d])) >= t) cnt++;
                }
            }
        }
    } else return -9;
    *out_cnt = cnt;
    return cnt > 0 ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) {
        B128 r[128] = {{0,0}}, b[128] = {{0,0}};
        // Plant red K_{3,4} on {0,1,2} x {3,4,5,6}, blue K_{2,3} on {10,11} x {12,13,14}
        for (int i=0;i<3;i++) for (int j=3;j<7;j++) { bset(&r[i],j); bset(&r[j],i); }
        for (int i=10;i<12;i++) for (int j=12;j<15;j++) { bset(&b[i],j); bset(&b[j],i); }
        long long cr=0, cb=0;
        if (has_kst(20, 3, 4, r, &cr) != 1 || cr != 1) return 1;
        if (has_kst(20, 2, 3, b, &cb) != 1 || cb != 1) return 2;
        r[0].lo &= ~(1ULL<<3); r[3].lo &= ~(1ULL<<0);
        b[10].lo &= ~(1ULL<<12); b[12].lo &= ~(1ULL<<10);
        if (has_kst(20, 3, 4, r, &cr) != 0 || has_kst(20, 2, 3, b, &cb) != 0) return 3;
        printf("self-test PASS\n");
        return 0;
    }
    FILE *f = fopen(argv[1], "r"); if (!f) { perror("fopen"); return 2; }
    int n, s1, t1, s2, t2;
    if (fscanf(f, "%d %d %d %d %d", &n, &s1, &t1, &s2, &t2) != 5) return 3;
    int mat[128][128];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (fscanf(f, "%d", &mat[i][j]) != 1) return 5;
    fclose(f);
    B128 gr[128] = {{0,0}}, gb[128] = {{0,0}};
    for (int i = 0; i < n; i++) {
        if (mat[i][i] != 0) return 6;
        for (int j = i + 1; j < n; j++) {
            if (mat[i][j] != mat[j][i] || (mat[i][j] != 0 && mat[i][j] != 1)) return 7;
            if (mat[i][j] == 1) { bset(&gr[i], j); bset(&gr[j], i); }
            else                { bset(&gb[i], j); bset(&gb[j], i); }
        }
    }
    long long cr = 0, cb = 0;
    int r1 = has_kst(n, s1, t1, gr, &cr);
    int r2 = has_kst(n, s2, t2, gb, &cb);
    printf("bipartite R(K_%d,%d, K_%d,%d) n=%d red=%lld blue=%lld status=%s\n",
           s1, t1, s2, t2, n, cr, cb, (r1 == 0 && r2 == 0) ? "PASS" : "FAIL");
    return (r1 == 0 && r2 == 0) ? 0 : 10;
}

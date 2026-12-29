// Exact check that color c has no cycle of length L_c. Input: "n K", then a matrix with entries 1..K.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>

using u64 = uint64_t;
static bool has_simple_cycle_L(int n, const std::vector<u64> &adj, int L) {
    for (int s = 0; s < n; s++) {
        u64 avail0 = ((n == 64) ? ~0ULL : ((1ULL << n) - 1ULL)) & ~((1ULL << (s + 1)) - 1ULL);
        struct Frame { int u, d; u64 av; };
        std::vector<Frame> st;
        st.push_back({s, 0, avail0});
        while (!st.empty()) {
            auto f = st.back(); st.pop_back();
            if (f.d == L - 1) {
                if ((adj[f.u] >> s) & 1ULL) return true;
                continue;
            }
            u64 nxt = adj[f.u] & f.av;
            while (nxt) {
                int v = __builtin_ctzll(nxt);
                nxt &= nxt - 1;
                st.push_back({v, f.d + 1, f.av & ~(1ULL << v)});
            }
        }
    }
    return false;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s <col_file> <L0> [L1 ...]\n", argv[0]); return 2; }
    std::ifstream f(argv[1]);
    int n = 0, K = 0;
    f >> n >> K;
    if (argc != 2 + K) { fprintf(stderr, "Need %d cycle lengths\n", K); return 2; }
    std::vector<int> Ls(K);
    for (int c = 0; c < K; c++) Ls[c] = std::atoi(argv[2 + c]);
    std::vector<std::vector<int>> M(n, std::vector<int>(n, 0));
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) f >> M[i][j];
    std::vector<std::vector<u64>> adjs(K, std::vector<u64>(n, 0ULL));
    for (int i = 0; i < n; i++) {
        if (M[i][i] != 0) { printf("FAIL_DIAG\n"); return 1; }
        for (int j = i + 1; j < n; j++) {
            if (M[i][j] != M[j][i] || M[i][j] < 1 || M[i][j] > K) { printf("FAIL_COL\n"); return 1; }
            int c = M[i][j] - 1;
            adjs[c][i] |= (1ULL << j); adjs[c][j] |= (1ULL << i);
        }
    }
    for (int c = 0; c < K; c++) {
        if (has_simple_cycle_L(n, adjs[c], Ls[c])) {
            printf("FAIL color=%d has C_%d\n", c + 1, Ls[c]);
            return 1;
        }
    }
    printf("PASS n=%d K=%d (0 monochromatic cycles across all %d colors)\n", n, K, K);
    return 0;
}

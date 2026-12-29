// Exact checks for even-order wheels, generalized books, K_r + C_{2m-1}, and books.
// Input: "n K", then a matrix with entries 0..K-1 and zero diagonal.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct Graph {
    int N, K;
    vector<uint8_t> M;
    inline uint8_t at(int u, int v) const { return M[(size_t)u * N + v]; }
    inline void set(int u, int v, uint8_t c) { M[(size_t)u * N + v] = c; M[(size_t)v * N + u] = c; }
};

Graph load_mat(const string& path) {
    ifstream f(path);
    if (!f) { cerr << "ERR open " << path << "\n"; exit(2); }
    Graph g;
    f >> g.N >> g.K;
    g.M.assign((size_t)g.N * g.N, 0);
    for (int i = 0; i < g.N; i++) {
        string tok;
        for (int j = 0; j < g.N; j++) {
            int val; f >> val;
            if (val < 0 || val >= g.K) {
                if (i == j && val == 0) {}
                else { cerr << "ERR range at " << i << "," << j << ": " << val << "\n"; exit(3); }
            }
            g.M[(size_t)i * g.N + j] = (uint8_t)val;
        }
    }
    for (int i = 0; i < g.N; i++) {
        if (g.at(i, i) != 0) { cerr << "ERR nonzero diag at " << i << "\n"; exit(4); }
        for (int j = i + 1; j < g.N; j++) {
            if (g.at(i, j) != g.at(j, i)) {
                cerr << "ERR asym at " << i << "," << j << "\n"; exit(5);
            }
        }
    }
    return g;
}

// Check color c is locally bipartite (every N_c(h) is bipartite -> no odd wheel, no K_4, no K_r+C_{2m-1})
pair<bool, long long> check_locbip_color(const Graph& g, int c) {
    int N = g.N;
    atomic<bool> ok{true};
    long long duals = 0;
    #pragma omp parallel for schedule(dynamic, 8) reduction(+:duals)
    for (int h = 0; h < N; h++) {
        if (!ok.load(memory_order_relaxed)) continue;
        vector<int> nbr;
        nbr.reserve(N);
        for (int u = 0; u < N; u++) if (u != h && g.at(h, u) == c) nbr.push_back(u);
        int d = (int)nbr.size();
        vector<int8_t> side(d, -1);
        vector<int> q(d);
        bool h_ok = true;
        for (int s = 0; s < d && h_ok; s++) {
            if (side[s] != -1) continue;
            side[s] = 0;
            int qh = 0, qt = 0;
            q[qt++] = s;
            while (qh < qt && h_ok) {
                int x = q[qh++];
                int ux = nbr[x];
                for (int y = 0; y < d; y++) {
                    if (x == y) continue;
                    if (g.at(ux, nbr[y]) == c) {
                        if (side[y] == -1) { side[y] = side[x] ^ 1; q[qt++] = y; }
                        else if (side[y] == side[x]) { h_ok = false; break; }
                    }
                }
            }
        }
        if (!h_ok) ok.store(false, memory_order_relaxed);
        else duals += 1;
    }
    return {ok.load(), duals};
}

// Exact max connected component size in color c (if <= cap, no connected subgraph on > cap vertices)
pair<int, int> max_component_size(const Graph& g, int c) {
    int N = g.N;
    vector<uint8_t> vis(N, 0);
    vector<int> q(N);
    int mx = 0, ncomp = 0;
    for (int s = 0; s < N; s++) {
        if (vis[s]) continue;
        vis[s] = 1;
        int qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            for (int v = 0; v < N; v++) {
                if (u != v && !vis[v] && g.at(u, v) == c) {
                    vis[v] = 1; q[qt++] = v;
                }
            }
        }
        mx = max(mx, qt);
        ncomp++;
    }
    return {mx, ncomp};
}

// Exact K_4 check in color c via bitsets (independent of BFS)
bool has_K4_color(const Graph& g, int c) {
    int N = g.N;
    int W = (N + 63) / 64;
    vector<vector<uint64_t>> adj(N, vector<uint64_t>(W, 0));
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (i != j && g.at(i, j) == c) adj[i][j >> 6] |= (1ULL << (j & 63));
    atomic<bool> found{false};
    #pragma omp parallel for schedule(dynamic, 4)
    for (int a = 0; a < N; a++) {
        if (found.load(memory_order_relaxed)) continue;
        vector<int> cn;
        for (int b = a + 1; b < N; b++) {
            if (g.at(a, b) != c) continue;
            cn.clear();
            for (int w = 0; w < W; w++) {
                uint64_t x = adj[a][w] & adj[b][w];
                while (x) {
                    int bit = __builtin_ctzll(x);
                    int u = (w << 6) | bit;
                    if (u > b) cn.push_back(u);
                    x &= x - 1;
                }
            }
            for (size_t i = 0; i < cn.size() && !found.load(memory_order_relaxed); i++)
                for (size_t j = i + 1; j < cn.size(); j++)
                    if (g.at(cn[i], cn[j]) == c) { found.store(true); break; }
        }
    }
    return found.load();
}

// Exact Book B_n check in color c (max common neighbors over all edges of color c)
pair<int, long long> max_book_color(const Graph& g, int c) {
    int N = g.N;
    int W = (N + 63) / 64;
    vector<vector<uint64_t>> adj(N, vector<uint64_t>(W, 0));
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (i != j && g.at(i, j) == c) adj[i][j >> 6] |= (1ULL << (j & 63));
    int mx = 0;
    long long edges = 0;
    #pragma omp parallel for schedule(dynamic, 8) reduction(max:mx) reduction(+:edges)
    for (int u = 0; u < N; u++) {
        for (int v = u + 1; v < N; v++) {
            if (g.at(u, v) != c) continue;
            int cnt = 0;
            for (int w = 0; w < W; w++) cnt += __builtin_popcountll(adj[u][w] & adj[v][w]);
            if (cnt > mx) mx = cnt;
            edges += 1;
        }
    }
    return {mx, edges};
}

bool verify_mode(const Graph& g, const string& mode, int param1, int param2, bool verbose) {
    if (mode == "locbip") {
        long long total_duals = 0;
        for (int c = 0; c < g.K; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            bool k4 = has_K4_color(g, c);
            total_duals += d;
            if (!ok || k4) {
                if (verbose) cout << "  FAIL locbip c=" << c << " bfs_ok=" << ok << " has_K4=" << k4 << "\n";
                return false;
            }
        }
        if (verbose) cout << "  PASS locbip N=" << g.N << " K=" << g.K << " bfs_duals=" << total_duals << " (0 K4)\n";
        return true;
    } else if (mode == "even_wheel") {
        // param1 = m (W_{2m}, order 2m+1, rim C_{2m-1})
        int cap = 2 * param1 - 1;
        long long total_duals = 0;
        for (int c = 0; c < g.K - 1; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            total_duals += d;
            if (!ok) { if (verbose) cout << "  FAIL even_wheel locbip c=" << c << "\n"; return false; }
        }
        auto [mx, nc] = max_component_size(g, g.K - 1);
        total_duals += nc;
        if (mx > cap) { if (verbose) cout << "  FAIL even_wheel last-color max_comp=" << mx << " > " << cap << "\n"; return false; }
        if (verbose) cout << "  PASS even_wheel W_" << (2*param1) << " N=" << g.N << " K=" << g.K
                          << " max_comp_last=" << mx << "<=" << cap << " duals=" << total_duals << "\n";
        return true;
    } else if (mode == "gen_book_p") {
        // param1 = p (p >= 4), param2 = n (B_n^{(p)} = K_p + \bar{K}_n, order p+n)
        int cap = param1 + param2 - 1;
        long long total_duals = 0;
        for (int c = 0; c < g.K - 1; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            bool k4 = has_K4_color(g, c);
            total_duals += d;
            if (!ok || k4) { if (verbose) cout << "  FAIL gen_book_p c=" << c << " ok=" << ok << " k4=" << k4 << "\n"; return false; }
        }
        auto [mx, nc] = max_component_size(g, g.K - 1);
        total_duals += nc;
        if (mx > cap) { if (verbose) cout << "  FAIL gen_book_p last-color max_comp=" << mx << " > " << cap << "\n"; return false; }
        if (verbose) cout << "  PASS gen_book_p B_" << param2 << "^(" << param1 << ") N=" << g.N << " K=" << g.K
                          << " max_comp_last=" << mx << "<=" << cap << " duals=" << total_duals << "\n";
        return true;
    } else if (mode == "star_wheel") {
        // param1 = r, param2 = m (K_r + C_{2m-1}, order 2m+r-1)
        int cap = 2 * param2 + param1 - 2;
        long long total_duals = 0;
        for (int c = 0; c < g.K - 1; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            total_duals += d;
            if (!ok) { if (verbose) cout << "  FAIL star_wheel locbip c=" << c << "\n"; return false; }
        }
        auto [mx, nc] = max_component_size(g, g.K - 1);
        total_duals += nc;
        if (mx > cap) { if (verbose) cout << "  FAIL star_wheel last-color max_comp=" << mx << " > " << cap << "\n"; return false; }
        if (verbose) cout << "  PASS star_wheel K_" << param1 << "+C_" << (2*param2-1) << " N=" << g.N << " K=" << g.K
                          << " max_comp_last=" << mx << "<=" << cap << " duals=" << total_duals << "\n";
        return true;
    } else if (mode == "wheel_vs_clique") {
        // param1 = m (W_{2m}), param2 = q (K_q in last color)
        int cap = param2 - 1;
        long long total_duals = 0;
        for (int c = 0; c < g.K - 1; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            total_duals += d;
            if (!ok) { if (verbose) cout << "  FAIL wheel_vs_clique locbip c=" << c << "\n"; return false; }
        }
        auto [mx, nc] = max_component_size(g, g.K - 1);
        total_duals += nc;
        if (mx > cap) { if (verbose) cout << "  FAIL wheel_vs_clique last-color max_comp=" << mx << " > " << cap << "\n"; return false; }
        if (verbose) cout << "  PASS wheel_vs_clique W_" << (2*param1) << "_vs_K_" << param2 << " N=" << g.N << " K=" << g.K
                          << " max_comp_last=" << mx << "<=" << cap << " duals=" << total_duals << "\n";
        return true;
    } else if (mode == "book") {
        // param1 = n (B_n)
        long long total_edges = 0;
        int global_mx = 0;
        for (int c = 0; c < g.K; c++) {
            auto [mx, ed] = max_book_color(g, c);
            total_edges += ed;
            global_mx = max(global_mx, mx);
            if (mx >= param1) {
                if (verbose) cout << "  FAIL book B_" << param1 << " c=" << c << " max_cn=" << mx << "\n";
                return false;
            }
        }
        if (verbose) cout << "  PASS book B_" << param1 << " N=" << g.N << " K=" << g.K
                          << " max_cn=" << global_mx << "<" << param1 << " edge_duals=" << total_edges << "\n";
        return true;
    }
    cerr << "Unknown mode " << mode << "\n";
    exit(6);
}

// Planted-error negative controls: plant a forbidden subgraph in every color c=0..K-1 and verify rejection
int run_neg_controls(const Graph& orig, const string& mode, int param1, int param2) {
    int passed = 0;
    for (int c = 0; c < orig.K; c++) {
        Graph g = orig;
        if (mode == "locbip") {
            // Plant a K_4 on {0,1,2,3} in color c
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) g.set(i, j, (uint8_t)c);
        } else if (mode == "even_wheel") {
            // Plant W_{2m} (hub 0 + odd cycle 1..2m-1 -> actually W_4 = K_4 on 0..3 breaks locbip, full W_{2m} on 0..2m breaks last color)
            int L = 2 * param1 - 1;
            for (int i = 1; i <= L; i++) {
                g.set(0, i, (uint8_t)c);
                g.set(i, (i % L) + 1, (uint8_t)c);
            }
            // Extra vertex 2m attached to 0 to make connected component of size 2m+1 if needed (L+1 = 2m > 2m-1 already)
        } else if (mode == "gen_book_p") {
            // Plant B_n^{(p)} = K_p on 0..p-1 + n pages p..p+n-1
            int p = param1, n = param2;
            for (int i = 0; i < p; i++) for (int j = i + 1; j < p; j++) g.set(i, j, (uint8_t)c);
            for (int i = 0; i < p; i++) for (int j = p; j < p + n; j++) g.set(i, j, (uint8_t)c);
        } else if (mode == "star_wheel") {
            // Plant K_r on 0..r-1 + C_{2m-1} on r..r+2m-2
            int r = param1, L = 2 * param2 - 1;
            for (int i = 0; i < r; i++) for (int j = i + 1; j < r; j++) g.set(i, j, (uint8_t)c);
            for (int i = 0; i < r; i++) for (int j = 0; j < L; j++) g.set(i, r + j, (uint8_t)c);
            for (int j = 0; j < L; j++) g.set(r + j, r + ((j + 1) % L), (uint8_t)c);
        } else if (mode == "wheel_vs_clique") {
            if (c < orig.K - 1) {
                int L = 2 * param1 - 1;
                for (int i = 1; i <= L; i++) { g.set(0, i, (uint8_t)c); g.set(i, (i % L) + 1, (uint8_t)c); }
            } else {
                for (int i = 0; i < param2; i++) for (int j = i + 1; j < param2; j++) g.set(i, j, (uint8_t)c);
            }
        } else if (mode == "book") {
            // Plant B_n on spine (0,1) + pages 2..n+1
            g.set(0, 1, (uint8_t)c);
            for (int j = 2; j < param1 + 2; j++) { g.set(0, j, (uint8_t)c); g.set(1, j, (uint8_t)c); }
        }
        bool res = verify_mode(g, mode, param1, param2, false);
        if (res) {
            cerr << "  PLANTED ERROR NOT DETECTED for mode=" << mode << " c=" << c << " (planted error NOT caught!)\n";
            exit(9);
        }
        passed++;
    }
    cout << "  planted errors: " << passed << "/" << orig.K << " planted forbidden subgraphs rejected\n";
    return passed;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage: verify_locally_bipartite <mat> <mode> <p1> [p2]\n";
        return 1;
    }
    string path = argv[1], mode = argv[2];
    int p1 = stoi(argv[3]);
    int p2 = (argc >= 5) ? stoi(argv[4]) : 0;
    Graph g = load_mat(path);
    if (!verify_mode(g, mode, p1, p2, true)) return 10;
    run_neg_controls(g, mode, p1, p2);
    return 0;
}

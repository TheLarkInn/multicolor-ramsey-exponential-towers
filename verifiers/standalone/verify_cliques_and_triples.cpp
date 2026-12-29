// Exact checks for cliques, clique-versus-book products, star forests, and triple systems.
// Input: "n K", then a matrix with entries 0..K-1 and zero diagonal, or lines "x y z c" for triples.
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
    for (int i = 0; i < g.N; i++)
        for (int j = 0; j < g.N; j++) {
            int val; f >> val;
            if (val < 0 || val >= g.K) { cerr << "ERR range\n"; exit(3); }
            g.M[(size_t)i * g.N + j] = (uint8_t)val;
        }
    for (int i = 0; i < g.N; i++) {
        if (g.at(i, i) != 0) { cerr << "ERR diag\n"; exit(4); }
        for (int j = i + 1; j < g.N; j++)
            if (g.at(i, j) != g.at(j, i)) { cerr << "ERR asym\n"; exit(5); }
    }
    return g;
}

// Fast OpenMP exact K_q check via bitset intersection (returns {has_Kq, checked_edges})
pair<bool, long long> check_clique_color(const Graph& g, int c, int q) {
    int N = g.N;
    int W = (N + 63) / 64;
    vector<vector<uint64_t>> adj(N, vector<uint64_t>(W, 0));
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (i != j && g.at(i, j) == c) adj[i][j >> 6] |= (1ULL << (j & 63));
    atomic<bool> found{false};
    long long duals = 0;
    #pragma omp parallel for schedule(dynamic, 4) reduction(+:duals)
    for (int u = 0; u < N; u++) {
        if (found.load(memory_order_relaxed)) continue;
        // Collect neighbors > u
        vector<int> nu;
        for (int w = (u >> 6); w < W; w++) {
            uint64_t bits = adj[u][w];
            if (w == (u >> 6)) bits &= (~0ULL << ((u & 63) + 1));
            while (bits) {
                int b = __builtin_ctzll(bits);
                nu.push_back((w << 6) | b);
                bits &= bits - 1;
            }
        }
        // Recursive clique search of size q - 1 inside nu
        function<bool(const vector<int>&, int)> dfs = [&](const vector<int>& cands, int need) -> bool {
            if (need == 0) return true;
            if ((int)cands.size() < need) return false;
            if (need == 1) return !cands.empty();
            if (need == 2) {
                for (size_t i = 0; i < cands.size(); i++) {
                    int a = cands[i];
                    for (size_t j = i + 1; j < cands.size(); j++)
                        if (g.at(a, cands[j]) == c) return true;
                }
                return false;
            }
            for (size_t i = 0; i + need <= cands.size(); i++) {
                int a = cands[i];
                vector<int> nxt;
                for (size_t j = i + 1; j < cands.size(); j++)
                    if (g.at(a, cands[j]) == c) nxt.push_back(cands[j]);
                if (dfs(nxt, need - 1)) return true;
            }
            return false;
        };
        if (dfs(nu, q - 1)) found.store(true, memory_order_relaxed);
        else duals += 1;
    }
    return {found.load(), duals};
}

pair<int, int> max_component_size(const Graph& g, int c) {
    int N = g.N;
    vector<uint8_t> vis(N, 0);
    vector<int> q(N);
    int mx = 0, nc = 0;
    for (int s = 0; s < N; s++) {
        if (vis[s]) continue;
        vis[s] = 1; int qh = 0, qt = 0; q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            for (int v = 0; v < N; v++)
                if (u != v && !vis[v] && g.at(u, v) == c) { vis[v] = 1; q[qt++] = v; }
        }
        mx = max(mx, qt); nc++;
    }
    return {mx, nc};
}

pair<int, long long> max_book_color(const Graph& g, int c) {
    int N = g.N; int W = (N + 63) / 64;
    vector<vector<uint64_t>> adj(N, vector<uint64_t>(W, 0));
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (i != j && g.at(i, j) == c) adj[i][j >> 6] |= (1ULL << (j & 63));
    int mx = 0; long long edges = 0;
    #pragma omp parallel for schedule(dynamic, 8) reduction(max:mx) reduction(+:edges)
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++) {
            if (g.at(u, v) != c) continue;
            int cnt = 0;
            for (int w = 0; w < W; w++) cnt += __builtin_popcountll(adj[u][w] & adj[v][w]);
            if (cnt > mx) mx = cnt;
            edges += 1;
        }
    return {mx, edges};
}

// Exact check for Star-Forest s * K_{1, d} in color c:
// Necessary condition for no s*K_{1,d} via exact search:
// On N <= 40, check if there exist s disjoint copies of K_{1,d}:
// Exact backtracking: pick s centers (each with deg >= d) and verify whether a flow/matching assigns d disjoint leaves per center
bool has_star_forest_color(const Graph& g, int c, int s, int d) {
    int N = g.N;
    vector<vector<int>> adj(N);
    for (int u = 0; u < N; u++)
        for (int v = 0; v < N; v++)
            if (u != v && g.at(u, v) == c) adj[u].push_back(v);
    vector<int> hi;
    for (int u = 0; u < N; u++) if ((int)adj[u].size() >= d) hi.push_back(u);
    if ((int)hi.size() < s) return false;
    // Check all s-subsets of hi: for a fixed s-subset C, we need s*d distinct vertices in V \ C
    // matching d times to each center c_i in C -> max bipartite matching (Dinic/Kuhn)
    vector<int> chosen;
    function<bool(int)> rec = [&](int idx) -> bool {
        if ((int)chosen.size() == s) {
            vector<uint8_t> is_c(N, 0);
            for (int u : chosen) is_c[u] = 1;
            // Slots: s * d slots (center i gets slots i*d .. i*d+d-1) matched to V \ C
            int S = s * d;
            vector<int> matchR(N, -1);
            function<bool(int, vector<uint8_t>&)> kuhn = [&](int slot, vector<uint8_t>& vis) -> bool {
                int ctr = chosen[slot / d];
                for (int v : adj[ctr]) {
                    if (is_c[v] || vis[v]) continue;
                    vis[v] = 1;
                    if (matchR[v] == -1 || kuhn(matchR[v], vis)) { matchR[v] = slot; return true; }
                }
                return false;
            };
            for (int sl = 0; sl < S; sl++) {
                vector<uint8_t> vis(N, 0);
                if (!kuhn(sl, vis)) return false;
            }
            return true;
        }
        if ((int)hi.size() - idx < s - (int)chosen.size()) return false;
        for (int i = idx; i <= (int)hi.size() - (s - (int)chosen.size()); i++) {
            chosen.push_back(hi[i]);
            if (rec(i + 1)) return true;
            chosen.pop_back();
        }
        return false;
    };
    return rec(0);
}

// 3-uniform hypergraph exact verifier (format: N K, then lines "x y z c" for all x < y < z)
int verify_hyper3(const string& path, int q) {
    ifstream f(path);
    if (!f) { cerr << "ERR open " << path << "\n"; exit(2); }
    int N, K; f >> N >> K;
    vector<uint8_t> H((size_t)N * N * N, 255);
    auto idx = [&](int a, int b, int c) -> size_t { return ((size_t)a * N + b) * N + c; };
    long long n_triples = 0;
    int x, y, z, col;
    while (f >> x >> y >> z >> col) {
        if (x < 0 || y <= x || z <= y || z >= N || col < 0 || col >= K) { cerr << "ERR h3 entry\n"; exit(3); }
        H[idx(x,y,z)] = H[idx(x,z,y)] = H[idx(y,x,z)] = H[idx(y,z,x)] = H[idx(z,x,y)] = H[idx(z,y,x)] = (uint8_t)col;
        n_triples++;
    }
    long long exp_t = (long long)N * (N - 1) * (N - 2) / 6;
    if (n_triples != exp_t) { cerr << "ERR h3 count " << n_triples << " != " << exp_t << "\n"; exit(4); }

    auto check_h = [&](const vector<uint8_t>& Hc) -> bool {
        if (q != 4) { cerr << "Only q=4 implemented\n"; exit(6); }
        for (int a = 0; a < N; a++)
            for (int b = a + 1; b < N; b++)
                for (int c = b + 1; c < N; c++) {
                    uint8_t col0 = Hc[idx(a,b,c)];
                    for (int d = c + 1; d < N; d++)
                        if (Hc[idx(a,b,d)] == col0 && Hc[idx(a,c,d)] == col0 && Hc[idx(b,c,d)] == col0)
                            return false;
                }
        return true;
    };
    if (!check_h(H)) { cerr << "FAIL hyper3 K_4^(3) found\n"; return 10; }
    cout << "  PASS hyper3 K_" << q << "^(3) N=" << N << " K=" << K << " triples=" << n_triples
         << " quad_duals=" << ((long long)N*(N-1)*(N-2)*(N-3)/24) << "\n";
    // Neg controls: plant K_4^(3) on {0,1,2,3} in every color
    for (int c = 0; c < K; c++) {
        auto Hp = H;
        int vs[4] = {0,1,2,3};
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++)
                for (int l = j + 1; l < 4; l++) {
                    int a = vs[i], b = vs[j], e = vs[l];
                    Hp[idx(a,b,e)] = Hp[idx(a,e,b)] = Hp[idx(b,a,e)] = Hp[idx(b,e,a)] = Hp[idx(e,a,b)] = Hp[idx(e,b,a)] = (uint8_t)c;
                }
        if (check_h(Hp)) { cerr << "PLANTED ERROR NOT DETECTED hyper3 c=" << c << "\n"; exit(9); }
    }
    cout << "  planted errors: " << K << "/" << K << " planted K_4^(3) rejected\n";
    return 0;
}

bool verify_mode(const Graph& g, const string& mode, int p1, int p2, bool verbose) {
    if (mode == "clique") {
        long long duals = 0;
        for (int c = 0; c < g.K; c++) {
            auto [has, d] = check_clique_color(g, c, p1);
            duals += d;
            if (has) { if (verbose) cout << "  FAIL clique K_" << p1 << " c=" << c << "\n"; return false; }
        }
        if (verbose) cout << "  PASS clique K_" << p1 << " N=" << g.N << " K=" << g.K << " vertex_duals=" << duals << "\n";
        return true;
    } else if (mode == "clique_plus_comp") {
        // First K-1 colors K_{p1}-free, last color max comp <= p2
        long long duals = 0;
        for (int c = 0; c < g.K - 1; c++) {
            auto [has, d] = check_clique_color(g, c, p1);
            duals += d;
            if (has) { if (verbose) cout << "  FAIL clique K_" << p1 << " c=" << c << "\n"; return false; }
        }
        auto [mx, nc] = max_component_size(g, g.K - 1);
        duals += nc;
        if (mx > p2) { if (verbose) cout << "  FAIL comp " << mx << " > " << p2 << "\n"; return false; }
        if (verbose) cout << "  PASS clique_plus_comp K_" << p1 << " N=" << g.N << " K=" << g.K
                          << " max_comp=" << mx << "<=" << p2 << " duals=" << duals << "\n";
        return true;
    } else if (mode == "clique_vs_book") {
        // First K-2 colors K_{p1}-free, last 2 colors B_{p2}-free
        long long duals = 0;
        for (int c = 0; c < g.K - 2; c++) {
            auto [has, d] = check_clique_color(g, c, p1);
            duals += d;
            if (has) { if (verbose) cout << "  FAIL clique K_" << p1 << " c=" << c << "\n"; return false; }
        }
        int mx_cn = 0;
        for (int c = g.K - 2; c < g.K; c++) {
            auto [mx, ed] = max_book_color(g, c);
            mx_cn = max(mx_cn, mx); duals += ed;
            if (mx >= p2) { if (verbose) cout << "  FAIL book B_" << p2 << " c=" << c << " mx=" << mx << "\n"; return false; }
        }
        if (verbose) cout << "  PASS clique_vs_book K_" << p1 << " vs B_" << p2 << " N=" << g.N << " K=" << g.K
                          << " max_cn=" << mx_cn << "<" << p2 << " duals=" << duals << "\n";
        return true;
    } else if (mode == "star_forest") {
        for (int c = 0; c < g.K; c++) {
            if (has_star_forest_color(g, c, p1, p2)) {
                if (verbose) cout << "  FAIL star_forest " << p1 << "*K_{1," << p2 << "} c=" << c << "\n";
                return false;
            }
        }
        if (verbose) cout << "  PASS star_forest " << p1 << "*K_{1," << p2 << "} N=" << g.N << " K=" << g.K << "\n";
        return true;
    }
    cerr << "Unknown mode " << mode << "\n"; exit(6);
}

int run_neg_controls(const Graph& orig, const string& mode, int p1, int p2) {
    int passed = 0;
    for (int c = 0; c < orig.K; c++) {
        Graph g = orig;
        if (mode == "clique") {
            for (int i = 0; i < p1; i++) for (int j = i + 1; j < p1; j++) g.set(i, j, (uint8_t)c);
        } else if (mode == "clique_plus_comp") {
            if (c < orig.K - 1) {
                for (int i = 0; i < p1; i++) for (int j = i + 1; j < p1; j++) g.set(i, j, (uint8_t)c);
            } else {
                for (int i = 0; i < p2; i++) g.set(i, i + 1, (uint8_t)c);
            }
        } else if (mode == "clique_vs_book") {
            if (c < orig.K - 2) {
                for (int i = 0; i < p1; i++) for (int j = i + 1; j < p1; j++) g.set(i, j, (uint8_t)c);
            } else {
                g.set(0, 1, (uint8_t)c);
                for (int w = 2; w < p2 + 2; w++) { g.set(0, w, (uint8_t)c); g.set(1, w, (uint8_t)c); }
            }
        } else if (mode == "star_forest") {
            // Plant p1 disjoint copies of K_{1, p2} on vertices 0 .. p1*(p2+1)-1
            for (int i = 0; i < p1; i++) {
                int base = i * (p2 + 1);
                for (int a = 1; a <= p2; a++) g.set(base, base + a, (uint8_t)c);
            }
        }
        if (verify_mode(g, mode, p1, p2, false)) {
            cerr << "PLANTED ERROR NOT DETECTED mode=" << mode << " c=" << c << "\n"; exit(9);
        }
        passed++;
    }
    cout << "  planted errors: " << passed << "/" << orig.K << " planted forbidden subgraphs rejected\n";
    return passed;
}

int main(int argc, char** argv) {
    if (argc < 4) { cerr << "Usage: verify_cliques_and_triples <path> <mode> <p1> [p2]\n"; return 1; }
    string path = argv[1], mode = argv[2];
    int p1 = stoi(argv[3]), p2 = (argc >= 5) ? stoi(argv[4]) : 0;
    if (mode == "hyper3") return verify_hyper3(path, p1);
    Graph g = load_mat(path);
    if (!verify_mode(g, mode, p1, p2, true)) return 10;
    run_neg_controls(g, mode, p1, p2);
    return 0;
}

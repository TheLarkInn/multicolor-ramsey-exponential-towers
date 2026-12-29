// Exact checks for products with a locally bipartite outer factor.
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
        for (int j = 0; j < g.N; j++) {
            int val; f >> val;
            if (val < 0 || val >= g.K) { cerr << "ERR range\n"; exit(3); }
            g.M[(size_t)i * g.N + j] = (uint8_t)val;
        }
    }
    for (int i = 0; i < g.N; i++) {
        if (g.at(i, i) != 0) { cerr << "ERR nonzero diag\n"; exit(4); }
        for (int j = i + 1; j < g.N; j++)
            if (g.at(i, j) != g.at(j, i)) { cerr << "ERR asym\n"; exit(5); }
    }
    return g;
}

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

pair<int, int> max_component_size(const Graph& g, int c) {
    int N = g.N;
    vector<uint8_t> vis(N, 0);
    vector<int> q(N);
    int mx = 0, nc = 0;
    for (int s = 0; s < N; s++) {
        if (vis[s]) continue;
        vis[s] = 1;
        int qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            for (int v = 0; v < N; v++)
                if (u != v && !vis[v] && g.at(u, v) == c) { vis[v] = 1; q[qt++] = v; }
        }
        mx = max(mx, qt);
        nc++;
    }
    return {mx, nc};
}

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

// Exact Edmonds' Blossom algorithm for maximum matching on general graph (size d)
int edmonds_max_matching(int n, const vector<vector<int>>& adj) {
    vector<int> match(n, -1), p(n), base(n), q(n);
    vector<bool> used(n), blossom(n);
    auto lca = [&](int a, int b) {
        vector<bool> used_lca(n, false);
        while (true) {
            a = base[a]; used_lca[a] = true;
            if (match[a] == -1) break;
            a = p[match[a]];
        }
        while (true) {
            b = base[b];
            if (used_lca[b]) return b;
            b = p[match[b]];
        }
    };
    auto mark_path = [&](int v, int b, int children) {
        while (base[v] != b) {
            blossom[base[v]] = blossom[base[match[v]]] = true;
            p[v] = children; children = match[v]; v = p[match[v]];
        }
    };
    auto find_path = [&](int root) {
        fill(used.begin(), used.end(), false);
        fill(p.begin(), p.end(), -1);
        iota(base.begin(), base.end(), 0);
        used[root] = true;
        int qh = 0, qt = 0; q[qt++] = root;
        while (qh < qt) {
            int v = q[qh++];
            for (int to : adj[v]) {
                if (base[v] == base[to] || match[v] == to) continue;
                if (to == root || (match[to] != -1 && p[match[to]] != -1)) {
                    int curbase = lca(v, to);
                    fill(blossom.begin(), blossom.end(), false);
                    mark_path(v, curbase, to); mark_path(to, curbase, v);
                    for (int i = 0; i < n; i++) {
                        if (blossom[base[i]]) {
                            base[i] = curbase;
                            if (!used[i]) { used[i] = true; q[qt++] = i; }
                        }
                    }
                } else if (p[to] == -1) {
                    p[to] = v;
                    if (match[to] == -1) return to;
                    to = match[to]; used[to] = true; q[qt++] = to;
                }
            }
        }
        return -1;
    };
    int ans = 0;
    for (int i = 0; i < n; i++) {
        if (match[i] == -1) {
            int v = find_path(i);
            if (v != -1) {
                ans++;
                while (v != -1) {
                    int pv = p[v], ppv = match[pv];
                    match[v] = pv; match[pv] = v; v = ppv;
                }
            }
        }
    }
    return ans;
}

pair<int, long long> max_fan_color(const Graph& g, int c) {
    int N = g.N;
    int mx = 0;
    long long duals = 0;
    #pragma omp parallel for schedule(dynamic, 8) reduction(max:mx) reduction(+:duals)
    for (int h = 0; h < N; h++) {
        vector<int> nbr;
        for (int u = 0; u < N; u++) if (u != h && g.at(h, u) == c) nbr.push_back(u);
        int d = (int)nbr.size();
        vector<vector<int>> adj(d);
        for (int i = 0; i < d; i++)
            for (int j = i + 1; j < d; j++)
                if (g.at(nbr[i], nbr[j]) == c) { adj[i].push_back(j); adj[j].push_back(i); }
        int mm = edmonds_max_matching(d, adj);
        if (mm > mx) mx = mm;
        duals += 1;
    }
    return {mx, duals};
}

bool verify_mode(const Graph& g, const string& mode, int p1, int p2, bool verbose) {
    if (mode == "locbip") {
        long long duals = 0;
        for (int c = 0; c < g.K; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            duals += d;
            if (!ok) { if (verbose) cout << "  FAIL locbip c=" << c << "\n"; return false; }
        }
        if (verbose) cout << "  PASS locbip N=" << g.N << " K=" << g.K << " bfs_duals=" << duals << "\n";
        return true;
    } else if (mode == "locbip_plus_comp") {
        // First K-1 colors locally bipartite, last color max component <= p1
        long long duals = 0;
        for (int c = 0; c < g.K - 1; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            duals += d;
            if (!ok) { if (verbose) cout << "  FAIL locbip c=" << c << "\n"; return false; }
        }
        auto [mx, nc] = max_component_size(g, g.K - 1);
        duals += nc;
        if (mx > p1) { if (verbose) cout << "  FAIL comp max=" << mx << " > " << p1 << "\n"; return false; }
        if (verbose) cout << "  PASS locbip_plus_comp N=" << g.N << " K=" << g.K
                          << " max_comp=" << mx << "<=" << p1 << " duals=" << duals << "\n";
        return true;
    } else if (mode == "locbip_vs_book") {
        // First K-2 colors locally bipartite, last 2 colors B_{p1}-free
        long long duals = 0;
        for (int c = 0; c < g.K - 2; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            duals += d;
            if (!ok) { if (verbose) cout << "  FAIL locbip c=" << c << "\n"; return false; }
        }
        int mx_cn = 0;
        for (int c = g.K - 2; c < g.K; c++) {
            auto [mx, ed] = max_book_color(g, c);
            mx_cn = max(mx_cn, mx);
            duals += ed;
            if (mx >= p1) { if (verbose) cout << "  FAIL book c=" << c << " mx=" << mx << "\n"; return false; }
        }
        if (verbose) cout << "  PASS locbip_vs_book N=" << g.N << " K=" << g.K
                          << " max_cn=" << mx_cn << "<" << p1 << " duals=" << duals << "\n";
        return true;
    } else if (mode == "locbip_vs_fan") {
        // First K-2 colors locally bipartite, last 2 colors F_{p1}-free (exact Edmonds' Blossom)
        long long duals = 0;
        for (int c = 0; c < g.K - 2; c++) {
            auto [ok, d] = check_locbip_color(g, c);
            duals += d;
            if (!ok) { if (verbose) cout << "  FAIL locbip c=" << c << "\n"; return false; }
        }
        int mx_mm = 0;
        for (int c = g.K - 2; c < g.K; c++) {
            auto [mm, d] = max_fan_color(g, c);
            mx_mm = max(mx_mm, mm);
            duals += d;
            if (mm >= p1) { if (verbose) cout << "  FAIL fan c=" << c << " mm=" << mm << "\n"; return false; }
        }
        if (verbose) cout << "  PASS locbip_vs_fan N=" << g.N << " K=" << g.K
                          << " max_blossom_mm=" << mx_mm << "<" << p1 << " duals=" << duals << "\n";
        return true;
    }
    cerr << "Unknown mode " << mode << "\n";
    exit(6);
}

int run_neg_controls(const Graph& orig, const string& mode, int p1, int p2) {
    int passed = 0;
    for (int c = 0; c < orig.K; c++) {
        Graph g = orig;
        if (mode == "locbip") {
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) g.set(i, j, (uint8_t)c);
        } else if (mode == "locbip_plus_comp") {
            if (c < orig.K - 1) {
                // Plant K_4 (or W_6 / Theta-wheel / Windmill) on 0..3 -> breaks locbip
                for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) g.set(i, j, (uint8_t)c);
            } else {
                // Plant connected path/clique of size p1 + 1 on 0..p1 -> breaks max_comp <= p1
                for (int i = 0; i < p1; i++) g.set(i, i + 1, (uint8_t)c);
            }
        } else if (mode == "locbip_vs_book") {
            if (c < orig.K - 2) {
                for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) g.set(i, j, (uint8_t)c);
            } else {
                g.set(0, 1, (uint8_t)c);
                for (int w = 2; w < p1 + 2; w++) { g.set(0, w, (uint8_t)c); g.set(1, w, (uint8_t)c); }
            }
        } else if (mode == "locbip_vs_fan") {
            if (c < orig.K - 2) {
                for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) g.set(i, j, (uint8_t)c);
            } else {
                // Plant F_{p1}: hub 0 + p1 disjoint triangles (2i+1, 2i+2)
                for (int i = 0; i < p1; i++) {
                    int a = 2*i + 1, b = 2*i + 2;
                    g.set(0, a, (uint8_t)c); g.set(0, b, (uint8_t)c); g.set(a, b, (uint8_t)c);
                }
            }
        }
        if (verify_mode(g, mode, p1, p2, false)) {
            cerr << "PLANTED ERROR NOT DETECTED mode=" << mode << " c=" << c << "\n";
            exit(9);
        }
        passed++;
    }
    cout << "  planted errors: " << passed << "/" << orig.K << " planted forbidden subgraphs rejected\n";
    return passed;
}

int main(int argc, char** argv) {
    if (argc < 4) { cerr << "Usage: verify_off_diagonal <mat> <mode> <p1> [p2]\n"; return 1; }
    string path = argv[1], mode = argv[2];
    int p1 = stoi(argv[3]), p2 = (argc >= 5) ? stoi(argv[4]) : 0;
    Graph g = load_mat(path);
    if (!verify_mode(g, mode, p1, p2, true)) return 10;
    run_neg_controls(g, mode, p1, p2);
    return 0;
}

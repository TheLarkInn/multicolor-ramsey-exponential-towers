// Exact check for fans in two colors by maximum matchings in neighborhoods. Input: rows of 0 and 1.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>

// Exact Edmonds' Blossom maximum cardinality matching on arbitrary graph (up to 256 vertices)
static int blossom_max_matching(int n, const std::vector<std::vector<int>> &adj) {
    std::vector<int> match(n, -1), p(n), base(n), q(n), used(n), blossom(n);
    auto lca = [&](int a, int b) {
        std::vector<int> inpath(n, 0);
        while (true) { a = base[a]; inpath[a] = 1; if (match[a] == -1) break; a = p[match[a]]; }
        while (true) { b = base[b]; if (inpath[b]) return b; b = p[match[b]]; }
    };
    auto mark_path = [&](int v, int b, int children) {
        while (base[v] != b) {
            blossom[base[v]] = blossom[base[match[v]]] = 1;
            p[v] = children; children = match[v]; v = p[match[v]];
        }
    };
    int res = 0;
    for (int root = 0; root < n; root++) {
        if (match[root] != -1) continue;
        std::fill(used.begin(), used.end(), 0);
        std::fill(p.begin(), p.end(), -1);
        for (int i = 0; i < n; i++) base[i] = i;
        used[root] = 1;
        int qh = 0, qt = 0; q[qt++] = root;
        int aug = -1;
        while (qh < qt && aug == -1) {
            int v = q[qh++];
            for (int to : adj[v]) {
                if (base[v] == base[to] || match[v] == to) continue;
                if (to == root || (match[to] != -1 && p[match[to]] != -1)) {
                    int cb = lca(v, to);
                    std::fill(blossom.begin(), blossom.end(), 0);
                    mark_path(v, cb, to); mark_path(to, cb, v);
                    for (int i = 0; i < n; i++)
                        if (blossom[base[i]]) { base[i] = cb; if (!used[i]) { used[i] = 1; q[qt++] = i; } }
                } else if (p[to] == -1) {
                    p[to] = v;
                    if (match[to] == -1) { aug = to; break; }
                    to = match[to]; used[to] = 1; q[qt++] = to;
                }
            }
        }
        if (aug != -1) {
            int v = aug;
            while (v != -1) { int pv = p[v], ppv = match[pv]; match[v] = pv; match[pv] = v; v = ppv; }
            res++;
        }
    }
    return res;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "Usage: %s <mat> <m_red> <k_blue>\n", argv[0]); return 2; }
    std::ifstream f(argv[1]);
    int m = std::atoi(argv[2]), k = std::atoi(argv[3]);
    std::vector<std::string> rows; std::string ln;
    while (std::getline(f, ln)) {
        std::string s;
        for (char c : ln) if (c == '0' || c == '1') s.push_back(c);
        if (!s.empty()) rows.push_back(s);
    }
    int n = (int)rows.size();
    for (int i = 0; i < n; i++) {
        if ((int)rows[i].size() != n || rows[i][i] != '0') { printf("BAD_MAT\n"); return 1; }
        for (int j = i + 1; j < n; j++) if (rows[i][j] != rows[j][i]) { printf("ASYM\n"); return 1; }
    }
    int maxR = 0, maxB = 0;
    for (int v = 0; v < n; v++) {
        std::vector<int> rn, bn;
        for (int u = 0; u < n; u++) {
            if (u == v) continue;
            if (rows[v][u] == '1') rn.push_back(u); else bn.push_back(u);
        }
        int dr = (int)rn.size(), db = (int)bn.size();
        std::vector<std::vector<int>> gr(dr), gb(db);
        for (int a = 0; a < dr; a++) for (int b = a + 1; b < dr; b++)
            if (rows[rn[a]][rn[b]] == '1') { gr[a].push_back(b); gr[b].push_back(a); }
        for (int a = 0; a < db; a++) for (int b = a + 1; b < db; b++)
            if (rows[bn[a]][bn[b]] == '0') { gb[a].push_back(b); gb[b].push_back(a); }
        int mr = blossom_max_matching(dr, gr);
        int mb = blossom_max_matching(db, gb);
        if (mr > maxR) maxR = mr;
        if (mb > maxB) maxB = mb;
    }
    bool ok = (maxR < m && maxB < k);
    printf("%s n=%d R(F_%d,F_%d)>=%d max_red_match=%d(<%d) max_blue_match=%d(<%d)\n",
           ok ? "PASS" : "FAIL", n, m, k, n + 1, maxR, m, maxB, k);
    return ok ? 0 : 1;
}

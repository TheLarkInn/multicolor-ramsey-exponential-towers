// Exact check for fans in any number of colors by maximum matchings. Input: "n K", then entries 1..K.
#include <bits/stdc++.h>
using namespace std;

static int blossom_max_matching(int n, const vector<vector<int>> &adj) {
    vector<int> match(n, -1), p(n), base(n), q(n);
    vector<char> used(n), blossom(n);
    // Fast greedy initial matching
    for (int i = 0; i < n; ++i) if (match[i] == -1) {
        for (int j : adj[i]) if (match[j] == -1) { match[i] = j; match[j] = i; break; }
    }
    auto lca = [&](int a, int b) {
        vector<char> u(n, 0);
        while (true) { a = base[a]; u[a] = 1; if (match[a] == -1) break; a = p[match[a]]; }
        while (true) { b = base[b]; if (u[b]) return b; b = p[match[b]]; }
    };
    auto mark_path = [&](int v, int b, int ch) {
        while (base[v] != b) { blossom[base[v]] = blossom[base[match[v]]] = 1; p[v] = ch; ch = match[v]; v = p[match[v]]; }
    };
    auto find_path = [&](int root) {
        fill(used.begin(), used.end(), 0); fill(p.begin(), p.end(), -1); iota(base.begin(), base.end(), 0);
        used[root] = 1; int qh = 0, qt = 0; q[qt++] = root;
        while (qh < qt) {
            int v = q[qh++];
            for (int to : adj[v]) {
                if (base[v] == base[to] || match[v] == to) continue;
                if (to == root || (match[to] != -1 && p[match[to]] != -1)) {
                    int cb = lca(v, to); fill(blossom.begin(), blossom.end(), 0);
                    mark_path(v, cb, to); mark_path(to, cb, v);
                    for (int i = 0; i < n; ++i) if (blossom[base[i]]) {
                        base[i] = cb; if (!used[i]) { used[i] = 1; q[qt++] = i; }
                    }
                } else if (p[to] == -1) {
                    p[to] = v; if (match[to] == -1) return to;
                    to = match[to]; used[to] = 1; q[qt++] = to;
                }
            }
        }
        return -1;
    };
    for (int i = 0; i < n; ++i) if (match[i] == -1) {
        int v = find_path(i);
        while (v != -1) { int pv = p[v], ppv = match[pv]; match[v] = pv; match[pv] = v; v = ppv; }
    }
    int res = 0; for (int i = 0; i < n; ++i) if (match[i] > i) res++;
    return res;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    ifstream f(argv[1]);
    int N, K; f >> N >> K;
    int m = atoi(argv[2]);
    vector<vector<uint8_t>> col(N, vector<uint8_t>(N));
    for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) { int v; f >> v; col[i][j] = v; }
    for (int i = 0; i < N; ++i) {
        if (col[i][i] != 0) { cerr << "FAIL diag\n"; return 1; }
        for (int j = i + 1; j < N; ++j)
            if (col[i][j] != col[j][i] || col[i][j] < 1 || col[i][j] > K) { cerr << "FAIL sym\n"; return 1; }
    }
    vector<int> maxm(K, 0);
    int fail = 0;
    #pragma omp parallel for schedule(dynamic) reduction(|:fail)
    for (int idx = 0; idx < K * N; ++idx) {
        if (fail) continue;
        int c = (idx / N) + 1, v = idx % N;
        vector<int> nb;
        for (int u = 0; u < N; ++u) if (u != v && col[v][u] == c) nb.push_back(u);
        int k = nb.size();
        // Fast skip if k < 2*m? the matching is computed instead
        vector<vector<int>> g(k);
        for (int a = 0; a < k; ++a) for (int b = a + 1; b < k; ++b)
            if (col[nb[a]][nb[b]] == c) { g[a].push_back(b); g[b].push_back(a); }
        int mm = blossom_max_matching(k, g);
        #pragma omp critical
        { if (mm > maxm[c - 1]) maxm[c - 1] = mm; }
        if (mm >= m) {
            #pragma omp critical
            { printf("FAIL color=%d v=%d matching=%d >= %d\n", c, v, mm, m); }
            fail = 1;
        }
    }
    if (fail) return 1;
    printf("PASS N=%d K=%d R_%d(F_%d)>=%d R_%d(W_%d)>=%d max_match=(", N, K, K, m, N + 1, K, 2*m+1, N + 1);
    for (int c = 0; c < K; ++c) printf("%d%s", maxm[c], c + 1 == K ? ")\n" : ",");
    return 0;
}

// Exact verifier for every finite coloring in the catalog.
//
// Each line of data/manifest.tsv names a coloring and the property that every color class must
// have. The program builds the coloring from explicit data or from its algebraic definition, then
// checks the property by exhaustive computation. It uses no randomness and no tolerance.
//
//   g++ -O3 -march=native -std=c++20 -fopenmp verify_catalog.cpp -o verify_catalog
//   ./verify_catalog data                 verify all entries
//   ./verify_catalog data LB73 LB81       verify selected entries
//   ./verify_catalog data --dump LB73 out.txt   write "N K" and the full matrix
//
// For every color the program also plants the forbidden structure in a copy of the coloring and
// requires the same check to reject it.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using std::string;
using std::vector;
typedef uint64_t u64;

[[noreturn]] static void die(const string &m) {
    std::cerr << "ERROR: " << m << "\n";
    std::exit(2);
}

struct Coloring {
    int N = 0, K = 0;
    vector<uint8_t> a;
    bool circulant = false;
    Coloring() {}
    Coloring(int n, int k) : N(n), K(k), a((size_t)n * n, 0) {}
    int at(int u, int v) const { return a[(size_t)u * N + v]; }
    void set(int u, int v, int c) {
        a[(size_t)u * N + v] = (uint8_t)c;
        a[(size_t)v * N + u] = (uint8_t)c;
    }
};

struct Hyper {
    int N = 0, K = 0;
    vector<uint8_t> a;
    size_t id(int x, int y, int z) const { return ((size_t)x * N + y) * N + z; }
};

static string DATA;

// ---------------------------------------------------------------- input files

static vector<string> read_lines(const string &path) {
    std::ifstream f(path);
    if (!f) die("cannot open " + path);
    vector<string> out;
    string s;
    while (std::getline(f, s)) {
        while (!s.empty() && (s.back() == '\r' || s.back() == ' ')) s.pop_back();
        if (!s.empty() && s[0] != '#') out.push_back(s);
    }
    return out;
}

static Coloring from_distances(int N, int K, const vector<int> &d) {
    Coloring g(N, K);
    for (int x = 1; x < N; x++) {
        if (d[x] < 0 || d[x] >= K) die("distance color out of range");
        if (d[x] != d[N - x]) die("distance coloring is not symmetric");
    }
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++) g.set(u, v, d[v - u]);
    g.circulant = true;
    return g;
}

static Coloring load_file(const string &path) {
    vector<string> L = read_lines(path);
    std::istringstream h(L.at(0));
    string first;
    h >> first;
    if (first == "circulant") {
        int N, K;
        h >> N >> K;
        if ((int)L.at(1).size() != N - 1) die("bad circulant row in " + path);
        vector<int> d(N, 0);
        for (int x = 1; x < N; x++) d[x] = L[1][x - 1] - '0';
        return from_distances(N, K, d);
    }
    int N = std::stoi(first), K;
    h >> K;
    if ((int)L.size() != N) die("bad row count in " + path);
    Coloring g(N, K);
    for (int u = 0; u + 1 < N; u++) {
        if ((int)L[u + 1].size() != N - 1 - u) die("bad row length in " + path);
        for (int v = u + 1; v < N; v++) {
            int c = L[u + 1][v - u - 1] - '0';
            if (c < 0 || c >= K) die("color out of range in " + path);
            g.set(u, v, c);
        }
    }
    return g;
}

// ---------------------------------------------------------------- algebraic colorings

static vector<int> residue_classes(int p, int k) {
    if ((p - 1) % (2 * k)) die("-1 is not a k-th power");
    auto order = [&](int g) {
        long long x = 1;
        for (int e = 1; e < p; e++) {
            x = x * g % p;
            if (x == 1) return e;
        }
        return 0;
    };
    int g = 2;
    while (order(g) != p - 1) g++;
    vector<int> d(p, 0);
    long long x = 1;
    for (int e = 0; e < p - 1; e++) {
        d[x] = e % k;
        x = x * g % p;
    }
    return d;
}

static Coloring residue(int p, int k) { return from_distances(p, k, residue_classes(p, k)); }

// Quadratic character on F_q for q = p^2 with elements a + b t, t^2 = r, r a non-residue mod p.
static Coloring paley(int q) {
    int p = 0;
    for (int i = 2; i * i <= q; i++)
        if (i * i == q) p = i;
    if (!p) return residue(q, 2);
    vector<char> sq(p, 0);
    for (int i = 1; i < p; i++) sq[i * i % p] = 1;
    int r = 1;
    while (sq[r]) r++;
    vector<char> S(q, 0);
    for (int x = 1; x < q; x++) {
        int a = x % p, b = x / p;
        S[((a * a + r * b * b) % p) + p * (2 * a * b % p)] = 1;
    }
    Coloring g(q, 2);
    for (int x = 0; x < q; x++)
        for (int y = x + 1; y < q; y++) {
            int a = (y % p - x % p + p) % p, b = (y / p - x / p + p) % p;
            g.set(x, y, S[a + p * b] ? 0 : 1);
        }
    return g;
}

// Sign matrix H_4 (x) P, where P is the Paley matrix with +1 on the diagonal.
static Coloring hadamard_paley(int q) {
    vector<int> d = residue_classes(q, 2);
    Coloring g(4 * q, 2);
    for (int x = 0; x < 4 * q; x++)
        for (int y = x + 1; y < 4 * q; y++) {
            int h = (x / q == y / q) ? 1 : -1, u = x % q, v = y % q;
            int s = (u == v) ? 1 : (d[(v - u + q) % q] == 0 ? 1 : -1);
            g.set(x, y, h * s == 1 ? 0 : 1);
        }
    return g;
}

// Cubic classes of F_16 = F_2[t]/(t^4 + t + 1).
static Coloring gg16() {
    int cls[16] = {0}, x = 1;
    for (int e = 0; e < 15; e++) {
        cls[x] = e % 3;
        x <<= 1;
        if (x & 16) x ^= 19;
    }
    Coloring g(16, 3);
    for (int u = 0; u < 16; u++)
        for (int v = u + 1; v < 16; v++) g.set(u, v, cls[u ^ v]);
    return g;
}

static Coloring mono(int n) { return Coloring(n, 1); }

// Circulant lift M -> 5M - 2 with one new color.
static Coloring lift5(const Coloring &h) {
    if (!h.circulant) die("lift5 needs a circulant coloring");
    int M = h.N, N = 5 * M - 2;
    vector<int> d(N, 0);
    for (int x = 1; x < N; x++) {
        int r = x % (2 * M - 1);
        d[x] = (r >= 1 && r <= M - 1) ? h.at(0, r) : h.K;
    }
    return from_distances(N, h.K + 1, d);
}

// Five-copy step M -> 5M for K_4-free colorings with at least two colors.
static Coloring step5(const Coloring &h) {
    static const int diag[5][5] = {
        {0, 2, 2, 1, 1}, {2, 0, 1, 1, 2}, {2, 1, 0, 2, 2}, {1, 1, 2, 0, 2}, {1, 2, 2, 2, 0}};
    static const int low[2][5][5] = {
        {{0, 0, 0, 2, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {2, 0, 0, 0, 0}, {0, 0, 0, 0, 0}},
        {{1, 2, 1, 2, 2}, {2, 1, 2, 2, 1}, {1, 2, 2, 1, 1}, {2, 2, 1, 1, 1}, {2, 1, 1, 1, 2}}};
    int M = h.N;
    Coloring g(5 * M, h.K + 1);
    for (int x = 0; x < 5 * M; x++)
        for (int y = x + 1; y < 5 * M; y++) {
            int a = x / M, b = y / M, i = x % M, j = y % M;
            if (i == j) g.set(x, y, diag[a][b]);
            else {
                int c = h.at(i, j);
                g.set(x, y, c < 2 ? low[c][a][b] : c + 1);
            }
        }
    return g;
}

static Coloring product(const Coloring &o, const Coloring &in) {
    Coloring g(o.N * in.N, o.K + in.K);
    for (int x = 0; x < g.N; x++)
        for (int y = x + 1; y < g.N; y++) {
            int a = x / in.N, b = y / in.N;
            g.set(x, y, a != b ? o.at(a, b) : o.K + in.at(x % in.N, y % in.N));
        }
    return g;
}

// Blow-up of a triangle-free host. Color 0 is new; host color c becomes c + 1. An active vertex
// becomes a blob of size m + b with a circular-arc bipartite graph in its own host color.
static Coloring blob(const string &name) {
    for (const string &l : read_lines(DATA + "/blobs.txt")) {
        std::istringstream s(l);
        string nm, host, scs;
        int m, b, D, sz;
        s >> nm >> host >> m >> b >> D >> sz >> scs;
        if (nm != name) continue;
        Coloring h = load_file(DATA + "/hosts/" + host + ".txt");
        vector<int> sc, blk, loc;
        std::istringstream t(scs);
        string tok;
        while (std::getline(t, tok, ',')) sc.push_back(std::stoi(tok));
        if ((int)sc.size() != h.N) die("blob spec length");
        for (int i = 0; i < h.N; i++)
            for (int l2 = 0; l2 < (sc[i] >= 0 ? m + b : sz); l2++) {
                blk.push_back(i);
                loc.push_back(l2);
            }
        Coloring g((int)blk.size(), h.K + 1);
        for (int x = 0; x < g.N; x++)
            for (int y = x + 1; y < g.N; y++) {
                if (blk[x] != blk[y]) {
                    g.set(x, y, h.at(blk[x], blk[y]) + 1);
                    continue;
                }
                int c = sc[blk[x]], u = loc[x], v = loc[y] - m;
                bool arc = c >= 0 && u < m && v >= 0 && (v * m + (m - 1 - u) * b) % (m * b) < D;
                g.set(x, y, arc ? c + 1 : 0);
            }
        return g;
    }
    die("unknown blob " + name);
}

static Coloring build(const string &e) {
    size_t p = e.find('(');
    if (p == string::npos) {
        if (e == "gg16") return gg16();
        die("bad expression " + e);
    }
    string f = e.substr(0, p), in = e.substr(p + 1, e.size() - p - 2);
    vector<string> arg;
    int depth = 0;
    string cur;
    for (char ch : in) {
        if (ch == '(') depth++;
        if (ch == ')') depth--;
        if (ch == ',' && depth == 0) {
            arg.push_back(cur);
            cur.clear();
        } else cur += ch;
    }
    arg.push_back(cur);
    if (f == "file") return load_file(DATA + "/witnesses/" + arg[0] + ".txt");
    if (f == "host") return load_file(DATA + "/hosts/" + arg[0] + ".txt");
    if (f == "mono") return mono(std::stoi(arg[0]));
    if (f == "residue") return residue(std::stoi(arg[0]), std::stoi(arg[1]));
    if (f == "paley") return paley(std::stoi(arg[0]));
    if (f == "hadpaley") return hadamard_paley(std::stoi(arg[0]));
    if (f == "lift5") return lift5(build(arg[0]));
    if (f == "step5") return step5(build(arg[0]));
    if (f == "prod") return product(build(arg[0]), build(arg[1]));
    if (f == "blob") return blob(arg[0]);
    die("unknown builder " + f);
}

// ---------------------------------------------------------------- checks on one color class

struct Bits {
    int N, W;
    vector<u64> b;
    Bits(const Coloring &g, int c) : N(g.N), W((g.N + 63) / 64), b((size_t)g.N * W, 0) {
        for (int u = 0; u < N; u++)
            for (int v = 0; v < N; v++)
                if (u != v && g.at(u, v) == c) b[(size_t)u * W + (v >> 6)] |= 1ULL << (v & 63);
    }
    const u64 *row(int u) const { return &b[(size_t)u * W]; }
};

// Every color neighborhood induces a bipartite graph in the same color.
static bool ok_locbip(const Coloring &g, int c) {
    Bits B(g, c);
    std::atomic<bool> good{true};
#pragma omp parallel for schedule(dynamic, 4)
    for (int h = 0; h < g.N; h++) {
        if (!good) continue;
        vector<int> side(g.N, -1), q;
        for (int s = 0; s < g.N && good; s++) {
            if (s == h || g.at(h, s) != c || side[s] >= 0) continue;
            side[s] = 0;
            q.assign(1, s);
            for (size_t i = 0; i < q.size() && good; i++) {
                int u = q[i];
                for (int w = 0; w < B.W; w++) {
                    u64 m = B.row(u)[w] & B.row(h)[w];
                    while (m) {
                        int v = (w << 6) + __builtin_ctzll(m);
                        m &= m - 1;
                        if (side[v] < 0) {
                            side[v] = 1 - side[u];
                            q.push_back(v);
                        } else if (side[v] == side[u]) good = false;
                    }
                }
            }
        }
    }
    return good;
}

static bool ok_component(const Coloring &g, int c, int r) {
    vector<char> seen(g.N, 0);
    for (int s = 0; s < g.N; s++) {
        if (seen[s]) continue;
        vector<int> q(1, s);
        seen[s] = 1;
        for (size_t i = 0; i < q.size(); i++)
            for (int v = 0; v < g.N; v++)
                if (v != q[i] && !seen[v] && g.at(q[i], v) == c) {
                    seen[v] = 1;
                    q.push_back(v);
                }
        if ((int)q.size() >= r) return false;
    }
    return true;
}

static bool clique_rec(const Bits &B, const vector<u64> &cand, int need, int from) {
    if (need == 0) return true;
    int cnt = 0;
    for (u64 w : cand) cnt += __builtin_popcountll(w);
    if (cnt < need) return false;
    if (need == 1) return true;
    vector<u64> nx(B.W);
    for (int w = from >> 6; w < B.W; w++) {
        u64 m = cand[w];
        while (m) {
            int v = (w << 6) + __builtin_ctzll(m);
            m &= m - 1;
            const u64 *r = B.row(v);
            for (int x = 0; x < B.W; x++) nx[x] = cand[x] & r[x];
            for (int x = 0; x < w; x++) nx[x] = 0;
            nx[w] &= ~((2ULL << (v & 63)) - 1);
            if (clique_rec(B, nx, need - 1, v)) return true;
        }
    }
    return false;
}

static bool ok_clique(const Coloring &g, int c, int q) {
    Bits B(g, c);
    std::atomic<bool> found{false};
#pragma omp parallel for schedule(dynamic, 1)
    for (int u = 0; u < g.N; u++) {
        if (found) continue;
        vector<u64> cand(B.row(u), B.row(u) + B.W);
        for (int x = 0; x < (u >> 6); x++) cand[x] = 0;
        cand[u >> 6] &= ~((2ULL << (u & 63)) - 1);
        if (clique_rec(B, cand, q - 1, u)) found = true;
    }
    return !found;
}

static bool ok_book(const Coloring &g, int c, int n) {
    Bits B(g, c);
    int worst = 0;
#pragma omp parallel for schedule(dynamic, 4) reduction(max : worst)
    for (int u = 0; u < g.N; u++)
        for (int v = u + 1; v < g.N; v++) {
            if (g.at(u, v) != c) continue;
            int k = 0;
            for (int w = 0; w < B.W; w++) k += __builtin_popcountll(B.row(u)[w] & B.row(v)[w]);
            worst = std::max(worst, k);
        }
    return worst < n;
}

// Edmonds' algorithm for a maximum matching.
static int matching(const vector<vector<int>> &adj) {
    int n = (int)adj.size();
    vector<int> mate(n, -1), par(n), base(n), q;
    vector<char> used(n), blossom(n);
    for (int u = 0; u < n; u++)
        if (mate[u] < 0)
            for (int v : adj[u])
                if (mate[v] < 0) {
                    mate[u] = v;
                    mate[v] = u;
                    break;
                }
    auto lca = [&](int a, int b) {
        vector<char> on(n, 0);
        for (;;) {
            a = base[a];
            on[a] = 1;
            if (mate[a] < 0) break;
            a = par[mate[a]];
        }
        for (;;) {
            b = base[b];
            if (on[b]) return b;
            b = par[mate[b]];
        }
    };
    auto mark = [&](int v, int b, int ch) {
        while (base[v] != b) {
            blossom[base[v]] = blossom[base[mate[v]]] = 1;
            par[v] = ch;
            ch = mate[v];
            v = par[mate[v]];
        }
    };
    for (int root = 0; root < n; root++) {
        if (mate[root] >= 0) continue;
        std::fill(used.begin(), used.end(), 0);
        std::fill(par.begin(), par.end(), -1);
        std::iota(base.begin(), base.end(), 0);
        q.assign(1, root);
        used[root] = 1;
        int end = -1;
        for (size_t i = 0; i < q.size() && end < 0; i++) {
            int v = q[i];
            for (int to : adj[v]) {
                if (base[v] == base[to] || mate[v] == to) continue;
                if (to == root || (mate[to] >= 0 && par[mate[to]] >= 0)) {
                    int b = lca(v, to);
                    std::fill(blossom.begin(), blossom.end(), 0);
                    mark(v, b, to);
                    mark(to, b, v);
                    for (int x = 0; x < n; x++)
                        if (blossom[base[x]]) {
                            base[x] = b;
                            if (!used[x]) {
                                used[x] = 1;
                                q.push_back(x);
                            }
                        }
                } else if (par[to] < 0) {
                    par[to] = v;
                    if (mate[to] < 0) {
                        end = to;
                        break;
                    }
                    used[mate[to]] = 1;
                    q.push_back(mate[to]);
                }
            }
        }
        for (int v = end; v >= 0;) {
            int pv = par[v], nx = mate[pv];
            mate[v] = pv;
            mate[pv] = v;
            v = nx;
        }
    }
    int m = 0;
    for (int u = 0; u < n; u++) m += mate[u] > u;
    return m;
}

// No vertex has n disjoint edges of color c inside its color-c neighborhood.
static bool ok_fan(const Coloring &g, int c, int n) {
    Bits B(g, c);
    std::atomic<bool> good{true};
#pragma omp parallel for schedule(dynamic, 1)
    for (int h = 0; h < g.N; h++) {
        if (!good) continue;
        vector<int> id(g.N, -1), vs;
        for (int u = 0; u < g.N; u++) {
            if (u == h || g.at(h, u) != c) continue;
            for (int w = 0; w < B.W; w++)
                if (B.row(u)[w] & B.row(h)[w]) {
                    id[u] = (int)vs.size();
                    vs.push_back(u);
                    break;
                }
        }
        if ((int)vs.size() < 2 * n) continue;
        vector<vector<int>> adj(vs.size());
        for (size_t i = 0; i < vs.size(); i++)
            for (int w = 0; w < B.W; w++) {
                u64 m = B.row(vs[i])[w] & B.row(h)[w];
                while (m) {
                    adj[i].push_back(id[(w << 6) + __builtin_ctzll(m)]);
                    m &= m - 1;
                }
            }
        if (matching(adj) >= n) good = false;
    }
    return good;
}

static bool ok_kst(const Coloring &g, int c, int s, int t) {
    Bits B(g, c);
    std::function<bool(int, int, vector<u64>)> rec = [&](int from, int left, vector<u64> com) {
        int k = 0;
        for (u64 w : com) k += __builtin_popcountll(w);
        if (k < t) return false;
        if (left == 0) return true;
        for (int v = from; v < g.N; v++) {
            vector<u64> nx(com);
            for (int w = 0; w < B.W; w++) nx[w] &= B.row(v)[w];
            if (rec(v + 1, left - 1, nx)) return true;
        }
        return false;
    };
    return !rec(0, s, vector<u64>(B.W, ~0ULL));
}

static bool ok_cycle(const Coloring &g, int c, int L) {
    std::function<bool(int, int, int, u64)> rec = [&](int s, int u, int len, u64 used) {
        if (len == L) return g.at(u, s) == c;
        for (int v = s + 1; v < g.N; v++)
            if (!(used >> v & 1) && g.at(u, v) == c && rec(s, v, len + 1, used | 1ULL << v)) return true;
        return false;
    };
    if (g.N > 64) die("cycle check is limited to 64 vertices");
    for (int s = 0; s < g.N; s++)
        if (rec(s, s, 1, 1ULL << s)) return false;
    return true;
}

// s vertex-disjoint stars with d leaves: choose centers, then match d leaves to each.
static bool ok_starforest(const Coloring &g, int c, int s, int d) {
    int N = g.N;
    vector<int> hi, ctr;
    for (int u = 0; u < N; u++) {
        int k = 0;
        for (int v = 0; v < N; v++) k += v != u && g.at(u, v) == c;
        if (k >= d) hi.push_back(u);
    }
    std::function<bool(size_t)> rec = [&](size_t i) {
        if ((int)ctr.size() == s) {
            vector<int> owner(N, -1);
            std::function<bool(int, vector<char> &)> aug = [&](int slot, vector<char> &vis) {
                int x = ctr[slot / d];
                for (int v = 0; v < N; v++) {
                    if (v == x || g.at(x, v) != c || vis[v]) continue;
                    if (std::find(ctr.begin(), ctr.end(), v) != ctr.end()) continue;
                    vis[v] = 1;
                    if (owner[v] < 0 || aug(owner[v], vis)) {
                        owner[v] = slot;
                        return true;
                    }
                }
                return false;
            };
            for (int slot = 0; slot < s * d; slot++) {
                vector<char> vis(N, 0);
                if (!aug(slot, vis)) return false;
            }
            return true;
        }
        for (size_t j = i; j < hi.size(); j++) {
            ctr.push_back(hi[j]);
            if (rec(j + 1)) return true;
            ctr.pop_back();
        }
        return false;
    };
    return !rec(0);
}

struct Test {
    string kind;
    int p = 0, q = 0;
};

static bool ok(const Coloring &g, int c, const Test &t) {
    if (t.kind == "locbip") return ok_locbip(g, c);
    if (t.kind == "comp") return ok_component(g, c, t.p);
    if (t.kind == "clique") return ok_clique(g, c, t.p);
    if (t.kind == "book") return ok_book(g, c, t.p);
    if (t.kind == "fan") return ok_fan(g, c, t.p);
    if (t.kind == "kst") return ok_kst(g, c, t.p, t.q);
    if (t.kind == "cycle") return ok_cycle(g, c, t.p);
    if (t.kind == "sforest") return ok_starforest(g, c, t.p, t.q);
    die("unknown test " + t.kind);
}

static void plant(Coloring &g, int c, const Test &t) {
    if (t.kind == "locbip") {
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++) g.set(i, j, c);
    } else if (t.kind == "comp") {
        for (int i = 0; i + 1 < t.p; i++) g.set(i, i + 1, c);
    } else if (t.kind == "clique") {
        for (int i = 0; i < t.p; i++)
            for (int j = i + 1; j < t.p; j++) g.set(i, j, c);
    } else if (t.kind == "book") {
        g.set(0, 1, c);
        for (int i = 2; i < t.p + 2; i++) {
            g.set(0, i, c);
            g.set(1, i, c);
        }
    } else if (t.kind == "fan") {
        for (int i = 0; i < t.p; i++) {
            g.set(0, 2 * i + 1, c);
            g.set(0, 2 * i + 2, c);
            g.set(2 * i + 1, 2 * i + 2, c);
        }
    } else if (t.kind == "kst") {
        for (int i = 0; i < t.p; i++)
            for (int j = 0; j < t.q; j++) g.set(i, t.p + j, c);
    } else if (t.kind == "cycle") {
        for (int i = 0; i < t.p; i++) g.set(i, (i + 1) % t.p, c);
    } else if (t.kind == "sforest") {
        for (int i = 0; i < t.p; i++)
            for (int j = 1; j <= t.q; j++) g.set(i * (t.q + 1), i * (t.q + 1) + j, c);
    }
}

// ---------------------------------------------------------------- 3-uniform stepping up

static Hyper stepping_up(const Coloring &g) {
    Hyper H;
    H.N = 1 << g.N;
    H.K = 2 * g.K;
    H.a.assign((size_t)H.N * H.N * H.N, 255);
    for (int x = 0; x < H.N; x++)
        for (int y = x + 1; y < H.N; y++)
            for (int z = y + 1; z < H.N; z++) {
                int d1 = 31 - __builtin_clz(x ^ y), d2 = 31 - __builtin_clz(y ^ z);
                H.a[H.id(x, y, z)] = (uint8_t)(2 * g.at(d1, d2) + (d1 > d2));
            }
    return H;
}

static bool ok_hyper(const Hyper &H, int c) {
    for (int x = 0; x < H.N; x++)
        for (int y = x + 1; y < H.N; y++)
            for (int z = y + 1; z < H.N; z++) {
                if (H.a[H.id(x, y, z)] != c) continue;
                for (int w = z + 1; w < H.N; w++)
                    if (H.a[H.id(x, y, w)] == c && H.a[H.id(x, z, w)] == c && H.a[H.id(y, z, w)] == c)
                        return false;
            }
    return true;
}

// ---------------------------------------------------------------- driver

struct Entry {
    string id, bound, expr, checks;
    int N, K;
};

static bool run(const Entry &e) {
    auto t0 = std::chrono::steady_clock::now();
    int controls = 0, colors = 0;
    bool good = true;
    auto finish = [&]() {
        double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("%s  %-5s N=%-5d k=%-2d colors %d/%d  planted %d/%d  %6.2fs  %s\n", good ? "PASS" : "FAIL",
               e.id.c_str(), e.N, e.K, colors, e.K, controls, e.K, s, e.bound.c_str());
        fflush(stdout);
        return good;
    };
    if (e.expr.rfind("stepup(", 0) == 0) {
        Hyper H = stepping_up(build(e.expr.substr(7, e.expr.size() - 8)));
        if (H.N != e.N || H.K != e.K) die(e.id + ": size mismatch");
        for (int c = 0; c < H.K; c++) {
            if (ok_hyper(H, c)) colors++;
            Hyper P = H;
            P.a[P.id(0, 1, 2)] = P.a[P.id(0, 1, 3)] = P.a[P.id(0, 2, 3)] = P.a[P.id(1, 2, 3)] = (uint8_t)c;
            if (!ok_hyper(P, c)) controls++;
        }
        good = colors == e.K && controls == e.K;
        return finish();
    }
    Coloring g = build(e.expr);
    if (g.N != e.N || g.K != e.K) die(e.id + ": size mismatch, built " + std::to_string(g.N) + "," + std::to_string(g.K));
    std::istringstream s(e.checks);
    string part;
    vector<char> covered(g.K, 0);
    while (std::getline(s, part, ';')) {
        size_t p = part.find(':');
        string rg = part.substr(0, p), body = part.substr(p + 1);
        int lo, hi;
        size_t d = rg.find('-');
        if (d == string::npos) lo = hi = std::stoi(rg);
        else {
            lo = std::stoi(rg.substr(0, d));
            hi = std::stoi(rg.substr(d + 1));
        }
        Test t;
        std::istringstream b(body);
        string a1, a2;
        std::getline(b, t.kind, ' ');
        if (std::getline(b, a1, ',')) t.p = std::stoi(a1);
        if (std::getline(b, a2, ',')) t.q = std::stoi(a2);
        for (int c = lo; c <= hi; c++) {
            covered[c] = 1;
            if (ok(g, c, t)) colors++;
            Coloring q = g;
            plant(q, c, t);
            if (!ok(q, c, t)) controls++;
        }
    }
    for (char c : covered) good = good && c;
    good = good && colors == e.K && controls == e.K;
    return finish();
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::cerr << "usage: verify_catalog <data-dir> [--dump ID FILE | ID ...]\n";
        return 2;
    }
    DATA = argv[1];
    vector<Entry> all;
    for (const string &l : read_lines(DATA + "/manifest.tsv")) {
        std::istringstream s(l);
        Entry e;
        string n, k;
        std::getline(s, e.id, '\t');
        std::getline(s, e.bound, '\t');
        std::getline(s, n, '\t');
        std::getline(s, k, '\t');
        std::getline(s, e.expr, '\t');
        std::getline(s, e.checks, '\t');
        e.N = std::stoi(n);
        e.K = std::stoi(k);
        all.push_back(e);
    }
    if (argc == 5 && string(argv[2]) == "--dump") {
        for (const Entry &e : all)
            if (e.id == argv[3]) {
                Coloring g = build(e.expr);
                std::ofstream f(argv[4]);
                f << g.N << " " << g.K << "\n";
                for (int u = 0; u < g.N; u++) {
                    string row;
                    for (int v = 0; v < g.N; v++) {
                        row += (char)('0' + g.at(u, v));
                        row += v + 1 < g.N ? ' ' : '\n';
                    }
                    f << row;
                }
                return 0;
            }
        die("no such entry");
    }
    int pass = 0, total = 0;
    for (const Entry &e : all) {
        if (argc > 2 && std::find(argv + 2, argv + argc, e.id) == argv + argc) continue;
        total++;
        pass += run(e);
    }
    printf("%d of %d entries verified\n", pass, total);
    return pass == total ? 0 : 1;
}

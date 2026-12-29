#!/usr/bin/env python3
"""Recomputes the comparison colorings quoted in SPECIALIST_REVIEW_DOSSIER.md.

These are not part of the 82 cataloged bounds. They show where a short classical or elementary
construction already gives a larger bound, and they support one remark about the lift M -> 5M - 2.
Pure Python, no dependencies. Run time is about a minute.
"""
from collections import deque
from itertools import combinations


def classes(p, k):
    """Classes of k-th power residues modulo the prime p, indexed by element."""
    assert (p - 1) % (2 * k) == 0
    g = 2
    while True:
        x, order = g, 1
        while x != 1:
            x, order = x * g % p, order + 1
        if order == p - 1:
            break
        g += 1
    c, x = [None] * p, 1
    for e in range(p - 1):
        c[x], x = e % k, x * g % p
    return c


def largest_book(p, k):
    """Common neighbors of an edge in its own color. The classes are equivalent under scaling."""
    c = classes(p, k)
    return sum(1 for y in range(2, p) if c[y] == 0 and c[y - 1] == 0)


def locally_bipartite(col):
    """Every color neighborhood of vertex 0 in a circulant coloring is bipartite."""
    n = len(col)
    for c in set(col[1:]):
        d = [x for x in range(1, n) if col[x] == c]
        s, side = set(d), {}
        for r in d:
            if r in side:
                continue
            side[r], q = 0, deque([r])
            while q:
                u = q.popleft()
                for v in d:
                    if v != u and (v - u) % n in s:
                        if v not in side:
                            side[v] = 1 - side[u]
                            q.append(v)
                        elif side[v] == side[u]:
                            return False
    return True


def cyclic_product(a, b):
    """Rowley's product of cyclic colorings: order ((2|a|-1)(2|b|-1)+1)/2."""
    m, w, ka = len(a), 2 * len(a) - 1, max(a[1:]) + 1
    n = (w * (2 * len(b) - 1) + 1) // 2
    col = [None] * n
    for d in range(1, n):
        r = d % w
        col[d] = a[r] if 1 <= r <= m - 1 else ka + b[-(-d // w)]
    assert all(col[d] == col[n - d] for d in range(1, n))
    return col


def star_forest_coloring(k, r, s):
    """Order 2kr + 1 + k(s-1): a 2r-regular core in each color and s-1 dominating vertices each."""
    m = 2 * k * r + 1
    n = m + k * (s - 1)
    col = [[0] * n for _ in range(n)]

    def owner(v):
        return None if v < m else (v - m) // (s - 1)

    for u, v in combinations(range(n), 2):
        if v < m:
            d = min(v - u, m - v + u)
            c = (d - 1) // r
        else:
            c = owner(v)
        col[u][v] = col[v][u] = c
    return n, col


def every_star_meets_dominators(k, r, s):
    """In color c each K_{1,2r+1} uses one of the s-1 dominating vertices of color c."""
    n, col = star_forest_coloring(k, r, s)
    m = 2 * k * r + 1
    for c in range(k):
        rest = [v for v in range(n) if not (v >= m and (v - m) // (s - 1) == c)]
        if max(sum(1 for v in rest if v != u and col[u][v] == c) for u in rest) > 2 * r:
            return None
    return n


if __name__ == "__main__":
    print("Books from residue classes: order p, k classes, common neighbors")
    for p, k, n in [(97, 4, 3), (79, 3, 7), (193, 3, 19), (641, 4, 33), (127, 3, 12)]:
        lam = largest_book(p, k)
        assert lam < n
        print(f"  p={p:4d} k={k}  {lam:3d} < {n:3d}, so R_{k}(B_{n}) >= {p + 1}")
    n = every_star_meets_dominators(5, 3, 3)
    assert n == 41
    print(f"Star forests: 5 colors, order {n}, so R_5(3 K_{{1,7}}) >= {n + 1}")
    zero = {1, 3, 4, 6, 8, 11, 15, 22, 23, 27, 30}
    one = {7, 10, 14, 17, 20, 26, 29, 31, 32, 33, 34, 35}
    k70 = [None] + [0 if min(d, 70 - d) in zero else 1 if min(d, 70 - d) in one else 2 for d in range(1, 70)]
    assert locally_bipartite(k70)
    lift = cyclic_product(k70, [None, 0, 0])
    assert len(lift) == 348 and locally_bipartite(lift)
    square = cyclic_product(k70, k70)
    assert len(square) == 9661 and locally_bipartite(square)
    print("Cyclic products: K_70 with K_3 gives 348, K_70 with K_70 gives 9661, both locally bipartite")
    assert not locally_bipartite(classes(127, 3))
    print("The cubic-residue coloring of order 127 is not locally bipartite")

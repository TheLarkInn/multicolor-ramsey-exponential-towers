#!/usr/bin/env python3
"""Second check of the catalog with the standalone verifiers.

These programs predate verify_catalog.cpp and share no code with it. The colorings are written by
"verify_catalog --dump", converted to the input format of each program, and checked again. LB80 is
generated here. LB53 (9,691 vertices) is left to verify_catalog.

    python3 run_all.py <verify_catalog binary> <data directory> <work directory>
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXE, DATA, WORK = sys.argv[1:4]
os.makedirs(WORK, exist_ok=True)

KST = {1: (4, 7, 4, 7), 2: (4, 5, 4, 5), 3: (3, 7, 3, 7), 4: (3, 8, 3, 8), 5: (4, 6, 4, 6), 6: (3, 9, 3, 9),
       7: (2, 11, 2, 6), 8: (2, 10, 2, 7), 9: (2, 11, 2, 4), 10: (3, 5, 2, 5), 11: (2, 10, 2, 6), 12: (3, 6, 3, 6)}
FAN2 = {14: (5, 6), 15: (5, 7), 16: (6, 7), 26: (8, 6), 27: (14, 9), 28: (20, 15)}
FAN = {17: 7, 18: 8, 19: 9, 20: 14, 21: 17, 22: 20, 23: 24, 24: 28, 25: 30, 29: 3, 30: 5, 31: 7, 32: 7, 33: 9,
       34: 10, 35: 10, 36: 7, 37: 3, 42: 10}
LOCBIP = {38: "even_wheel 3", 39: "even_wheel 4", 40: "even_wheel 3", 41: "even_wheel 4", 46: "even_wheel 3",
          47: "even_wheel 4", 54: "even_wheel 3", 55: "even_wheel 4", 63: "even_wheel 3", 64: "even_wheel 4",
          48: "gen_book_p 3 3", 56: "gen_book_p 4 3", 65: "gen_book_p 3 3", 66: "gen_book_p 4 3",
          57: "star_wheel 2 3", 58: "wheel_vs_clique 3 6", 43: "book 3", 44: "book 7", 45: "book 3",
          49: "book 19", 50: "book 19", 51: "book 33", 52: "book 3", 59: "book 6", 60: "book 6", 61: "book 12",
          62: "book 12"}
OFFDIAG = {67: "locbip_plus_comp 9", 68: "locbip 0", 69: "locbip_plus_comp 6", 70: "locbip_plus_comp 6",
           71: "locbip_vs_book 6", 72: "locbip_vs_fan 7"}
CLIQUE = {73: "clique 4", 74: "clique_plus_comp 4 5", 75: "clique_plus_comp 4 9", 76: "clique_plus_comp 5 4",
          77: "clique_plus_comp 5 6", 78: "clique_plus_comp 6 5", 79: "clique_plus_comp 6 7",
          81: "star_forest 3 7", 82: "clique_vs_book 4 6"}


def build(src):
    out = os.path.join(WORK, src.rsplit(".", 1)[0])
    cc = ["gcc", "-std=gnu99"] if src.endswith(".c") else ["g++", "-std=c++20", "-fopenmp"]
    subprocess.run(cc + ["-O3", "-w", os.path.join(HERE, src), "-o", out], check=True)
    return out


def dump(i):
    path = os.path.join(WORK, "m.txt")
    subprocess.run([EXE, DATA, "--dump", f"LB{i:02d}", path], check=True)
    rows = open(path).read().split("\n")
    n, k = map(int, rows[0].split())
    return path, n, k, [r.split() for r in rows[1:n + 1]]


def write(text):
    path = os.path.join(WORK, "in.txt")
    open(path, "w").write(text)
    return path


def one_based(n, k, m):
    return write(f"{n} {k}\n" + "\n".join(" ".join("0" if i == j else str(int(x) + 1) for j, x in enumerate(r))
                                          for i, r in enumerate(m)) + "\n")


done = []


def run(i, *cmd):
    r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True)
    good = r.returncode == 0
    print("PASS" if good else "FAIL", f"LB{i:02d}", os.path.basename(cmd[0]), flush=True)
    if not good:
        print(r.stdout + r.stderr)
        sys.exit(1)
    done.append(i)


exe = build("verify_bipartite.c")
subprocess.run([exe, "--self-test"], check=True)
for i, p in KST.items():
    _, n, k, m = dump(i)
    body = "\n".join(" ".join("0" if a == b else str(1 - int(x)) for b, x in enumerate(r)) for a, r in enumerate(m))
    run(i, exe, write(f"{n} {p[0]} {p[1]} {p[2]} {p[3]}\n{body}\n"))
exe = build("verify_cycles.cpp")
_, n, k, m = dump(13)
run(13, exe, one_based(n, k, m), 8, 8, 8, 8)
exe = build("verify_fans_two_color.cpp")
for i, (a, b) in FAN2.items():
    _, n, k, m = dump(i)
    run(i, exe, write("\n".join("".join("0" if x == y else str(1 - int(v)) for y, v in enumerate(r))
                                for x, r in enumerate(m)) + "\n"), a, b)
exe = build("verify_fans.cpp")
for i, a in FAN.items():
    _, n, k, m = dump(i)
    run(i, exe, one_based(n, k, m), a)
for src, table in (("verify_locally_bipartite.cpp", LOCBIP), ("verify_off_diagonal.cpp", OFFDIAG),
                   ("verify_cliques_and_triples.cpp", CLIQUE)):
    exe = build(src)
    for i, mode in table.items():
        run(i, exe, dump(i)[0], *mode.split())


def top(x):
    return x.bit_length() - 1


lines = ["32 4"]
for x in range(32):
    for y in range(x + 1, 32):
        for z in range(y + 1, 32):
            a, b = top(x ^ y), top(y ^ z)
            lines.append(f"{x} {y} {z} {2 * (0 if abs(a - b) in (1, 4) else 1) + (a > b)}")
run(80, exe, write("\n".join(lines) + "\n"), "hyper3", 4)
assert sorted(done) == [i for i in range(1, 83) if i != 53]
print(f"{len(done)} entries confirmed by the standalone verifiers")

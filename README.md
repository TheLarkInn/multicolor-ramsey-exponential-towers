# Exponential towers in multicolor and hypergraph Ramsey theory

Color the edges of a complete graph on `N` vertices so that no color contains a chosen graph `H`. The coloring proves that the Ramsey number `R_k(H)` is at least `N + 1`. This repository contains 93 theorems about such colorings, checked in Lean 4.36.0, and 82 finite colorings with an exact verifier. Every result is compared with the published record.

* [Interactive monograph](https://thelarkinn.github.io/multicolor-ramsey-exponential-towers/)
* [Paper (PDF)](paper/paper.pdf)
* [Specialist review dossier](SPECIALIST_REVIEW_DOSSIER.md), with the notation crosswalk and the list of points where the literature is ahead

This work has not been peer reviewed.

## Main results

**Even-order wheels.** Call a coloring locally bipartite when, around every vertex, each color class induces a bipartite graph. This excludes every wheel `W_{2m} = K_1 + C_{2m−1}` in one color. The lift from `M` to `5M − 2` vertices with one more color keeps the property. Starting from a coloring of order 70,

```math
R_k(W_{2m}) \ge \frac{139\cdot 5^{k-4}+1}{2}\,(2m-1)+1 \qquad (k\ge 4,\ m\ge 2).
```

The earlier general bound was $3^{k-1}(2m-1)+1$ (Li, Kashima and Mao, 2026).

![Color classes of the order-70 coloring and two neighborhoods](assets/01_color_classes_and_neighborhoods.svg)

**One-color `K_4`.** For every `k ≥ 2`,

```math
R_{k+1}(4)-1 \ge 5\,\bigl(R_k(4)-1\bigr).
```

The step applies to any starting coloring, cyclic or not. With the coloring of Hill and Irving (1982) it gives `R_4(4) ≥ 636`, a value posted first by C. Beisel on 29 November 2026.

![The lift and the five-copy step](assets/03_two_recursions.svg)

**Fans.** `R_3(F_n) ≥ 15n + 1` for odd `n`, about `34.21n` in four colors and `104.15n` in five, and `R(F_m, F_n) ≥ 3n + ⌊√(n² + 2m²)⌋ − 3` for `4 ≤ m ≤ n`.

**Books.** `R(B_n, B_n) ≥ ⌊7n/2⌋ + 1` for every `n ≥ 1`, with no condition on `n`. The true value is `(4 + o(1))n`.

**Hypergraphs.** A formal proof of the Erdős–Hajnal stepping-up method, and its application to the towers above.

## What is new and what is not

| | |
|---|---|
| **No earlier statement found** (24 theorems) | The lift preserves local bipartiteness; the five-copy step for arbitrary `K_4`-free colorings; the fan bounds in two to five colors; the finite locally bipartite colorings |
| **Known, formalized here** (15) | Greenwood–Gleason 1955, Chung 1973, Bondy–Erdős 1973, Hill–Irving 1982, Kalbfleisch 1965, Paley 1933 with Rousseau–Sheehan 1978, Goodman 1959, Erdős–Hajnal stepping up |
| **Explicit, but larger values are known** (36) | Among them `K_4` from five colors, `K_5`, `K_6`, books, and the seven-color fan bound |
| **Improved by a later theorem here** (18) | Earlier steps of the towers |

Of the 82 finite bounds, 51 exceed the largest earlier value we found or could derive, 8 equal it, and 23 are smaller.

In August 2026 OpenAI proved that `R_k(3)` grows faster than any exponential in `k`. Triangle-free colorings are locally bipartite and `K_4`-free, so none of the fixed bases in this repository is a record growth rate. The recursion `M ↦ 5M − 2` on orders is due to Giraud (1968). The [dossier](SPECIALIST_REVIEW_DOSSIER.md) gives the details.

![Orders of colorings against the literature](assets/02_growth_of_orders.svg)

## Verify

```bash
bash verify_all.sh          # manifest, source scan, all 82 colorings, second verifier
bash verify_all.sh --lean   # the same, then all 13 Lean modules
```

The first command needs GCC with C++20 and OpenMP, and Python 3. It takes about two minutes on 16 cores. The second needs [elan](https://github.com/leanprover/elan) and 10 to 30 minutes more. Fetch the Mathlib cache once before it:

```bash
cd lean && lake exe cache get && cd ..
```

## Contents

| Path | Contents |
|---|---|
| `lean/` | 13 modules, 22,084 lines, 93 theorems with `#print axioms`; pinned toolchain and Mathlib commit |
| `lean/VERIFICATION.txt` | exit codes, SHA-256 digests and axiom lists of the release run |
| `verifiers/verify_catalog.cpp` | exact verifier for the 82 colorings, with a planted counterexample for each color |
| `verifiers/check_comparisons.py` | the comparison colorings quoted in the dossier |
| `verifiers/standalone/` | an independent second set of verifiers, which confirms 81 of the 82 entries |
| `verifiers/data/` | explicit colorings and the manifest |
| `verifiers/catalog/ramsey_bounds_catalog.json` | all theorems and bounds with their comparison values |
| `paper/` | paper in HTML and PDF |
| `docs/` | the interactive monograph |
| `assets/` | figures |

## Lean modules

| Module | Theorems | Subject |
|---|---:|---|
| `FanRamseyBounds` | 6 | fans in two and three colors |
| `FanWheelMulticolor` | 9 | circular-arc blow-up, fans and odd-order wheels |
| `MulticolorChungWheelBook` | 14 | Chung's recursion, even-order wheels, books |
| `Fan6ColorChung155` | 2 | six colors |
| `EvenWheelAndBookAllN` | 9 | the order-324 coloring, books for `n ≥ 65` |
| `AllKCircularArc` | 3 | fans and odd-order wheels for all `k ≥ 4` |
| `Chung481Tower` | 2 | seven colors |
| `K342LocallyBipartite` | 10 | the order-342 coloring, generalized books and wheels |
| `PrimeFreeAllNBookPaley` | 5 | finite fields, books for all `n`, odd cycles |
| `Base5LocallyBipartiteTower` | 10 | the lift `M ↦ 5M − 2` and its consequences |
| `ThetaWindmillOffDiagTowers` | 6 | theta graphs and off-diagonal products |
| `Base5026AndCyclotomicTowers` | 10 | the step `M ↦ 5M`, residue colorings |
| `HypergraphSteppingUpGoodman` | 7 | stepping up, star forests, Goodman's inequality |

## Cite

See [`CITATION.cff`](CITATION.cff).

```bibtex
@misc{larkin2026ramseytowers,
  author       = {Sean Larkin},
  title        = {Exponential Towers in Multicolor and Hypergraph Ramsey Theory},
  year         = {2026},
  month        = dec,
  howpublished = {GitHub repository},
  url          = {https://github.com/TheLarkInn/multicolor-ramsey-exponential-towers}
}
```

Text, data and code are released under [CC0 1.0](LICENSE). The fonts and KaTeX in `docs/` keep their own licenses.

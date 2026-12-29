# Specialist review dossier

This file is written for a referee. It says what is proved, how it is checked, which conventions are used, and how each result stands against the literature. Section 3 lists the points where published work is ahead of this archive.

**Status.** Not peer reviewed. The comparisons below were prepared with AI assistance on 28 December 2026 from the sources listed in section 8, and no specialist has confirmed them. A specialist may know of earlier results that those sources do not contain, and corrections are welcome as issues.

## 1. What the archive contains

| Item | Count | How it is checked |
|---|---:|---|
| Lean theorems with printed axiom lists | 93 | Lean 4.36.0, Mathlib `fc4f59e5`, 13 modules, exit code 0, no warnings |
| of these, statements with parameters | 90 | |
| of these, single finite colorings | 3 | `cubic127_k4_free`, `cubic241_k5_free`, `paley101_k6_free` |
| Finite lower bounds | 82 | `verifiers/verify_catalog.cpp`, exhaustive, with a planted counterexample for every color |

No module contains `sorry`, `admit`, `native_decide` or a declared axiom. Every printed axiom list is contained in `[propext, Classical.choice, Quot.sound]`.

**What Lean certifies.** Each theorem asserts that a symmetric coloring of the pairs (or triples) of `Fin N` exists with no copy of the forbidden graph in the stated colors. `goodman_ramsey_multiplicity` is an inequality, and the product theorems are implications between colorings.

**What Lean does not certify.** The step from such a coloring to `R_k(H) ≥ N + 1` is the definition of the Ramsey number and is made on paper. The comparison with the literature, the growth rates in decimal form, and the standing labels are not formalized. Among the 82 finite bounds, some are instances of Lean theorems and others (LB01 to LB16, for example) rest on the C++ verifier alone.

## 2. Notation crosswalk

DS1 refers to S. Radziszowski, *Small Ramsey Numbers*, revision 18 (24 April 2026). A subscript in the Lean names is often a cycle length or a clique size and not a vertex count, so the exact meaning is given here.

| Lean definition | Graph | Vertices | Name in DS1 | Remark |
|---|---|---|---|---|
| `HasMonoWheelK N K col c L` | `K_1 + C_L` | `L + 1` | `W_{L+1}` (§5.2) | `L` is the rim length. **`W_{2m}` in this archive is the DS1 graph `W_{2m}`: a hub and a rim of odd length `2m − 1`, so `2m` vertices in all.** The theorems call the definition with `L = 2*m - 1`. Papers that write `W_n` for a hub and an `n`-cycle call this graph `W_{2m−1}`. |
| same, `L = 2*m` | `K_1 + C_{2m}` | `2m + 1` | `W_{2m+1}` | Odd-order wheel, even rim. |
| `HasMonoBookK … c n` | `K_2 + nK_1` | `n + 2` | `B_n` (§5.3) | Same convention. |
| `HasMonoGenBookPK … c p n` | `K_p + nK_1` | `n + p` | `B_n^{(p)}`, `B_{p,n}` (§5.3) | `p = 2` is `B_n`. The graph contains `K_{p+1}`. |
| `HasMonoGenBook3K … c n` | `K_3 + nK_1` | `n + 3` | `B_n^{(3)}` | |
| `HasMonoFanK … c n` | `K_1 + nK_2` | `2n + 1` | `F_n` (§5.7) | `F_n ⊂ W_{2n+1}`. |
| `HasMonoWindmillK … c d s` | `K_1 + sK_{d−1}` | `(d−1)s + 1` | `F_{d−1,s}` (§5.7) | `d` counts the hub. |
| `HasMonoStarWheelK … c r L` | `K_r + C_L` | `r + L` | none | Contains `K_4` when `r ≥ 2`. |
| `HasMonoThetaK … c a b d` | two poles, three paths of lengths `a, b, d` | `a + b + d − 1` | `θ` graphs, differently parametrized | Lengths count edges. |
| `HasMonoThetaWheelK … c a b d` | `K_1 + Θ_{a,b,d}` | `a + b + d` | none | |
| `HasMonoCliqueK … c q` | `K_q` | `q` | `R_k(q)` | |
| `HasMonoKstK … c s t` | `K_{s,t}` | `s + t` | `K_{s,t}` (§3.3) | |
| `HasMonoCycleK … c L` | `C_L` | `L` | `C_L` (§6.3) | |
| `HasMonoStarForestK … c s d` | `sK_{1,d}` | `s(d+1)` | `mK_{1,n}` (§5.14) | |
| `HasMonoHyperClique3K … c q` | `K_q^{(3)}` | `q` | `R_k(q; 3)` (§7) | |
| `IsLocBipK N K col` | every color neighborhood is bipartite | | none | Equivalent to excluding `W_4 = K_4, W_6, W_8, …` in every color. It is stronger than `K_4`-free and weaker than `(K_4 − e)`-free. |
| `IsLocBipCirc M K dcol` | the same for a coloring of distances modulo `M` | | cyclic coloring (§6.2(j)) | |
| `chungF k` | order of a triangle-free `k`-coloring | 2, 5, 16, 50, 155, 481, … | at most `R_k(3) − 1` (§6.2(b)) | `f(k+1) = 3f(k) + f(k−2)`. |
| `monoOrdTriCount N col` | ordered one-color triples | | | Six for each triangle. |

Two consequences matter for reading the results.

* For `m = 2` the graph `W_{2m}` is `K_4`. The wheel theorems are correct there, and larger bounds for `K_4` are known.
* The coloring of order 127 is `K_4`-free and not locally bipartite. The neighborhood of a vertex contains a 5-cycle, which gives a one-color `W_6`. It cannot be used as a host for even-order wheels.

## 3. Where the literature is ahead

1. **Growth in the number of colors.** `R_k(3) ≥ (c k^{1/3} / log k)^k` for a constant `c > 0`. This was announced by OpenAI in August 2026 (*Ten Advances in Mathematics and Theoretical Computer Science*, chapter 9); R. Morris has written an exposition, and R. Steiner (arXiv:2608.02522) extends it to longer odd cycles. A triangle-free coloring is locally bipartite and contains no `K_4`. Every tower in this archive whose hosts could be replaced by triangle-free colorings is therefore exceeded for large `k`. The bases 5, 5.0265, 6.2231 and 10.0499 describe explicit constructions and are not records for the growth rate.
2. **`R_4(4) ≥ 636`.** C. Beisel posted this bound on 29 November 2026 (ramseygraphs.org, unrefereed draft), with a five-copy template over the same cubic-residue coloring of order 127. DS1 lists 634. The bound here (LB73) is the same number, found later. The statement proved in Lean is more general: the step works for any `K_4`-free coloring with at least two colors.
3. **The recursion `M ↦ 5M − 2`.** For `K_4`-free cyclic colorings this is Giraud's recursion of 1968, `L(k_1,…,k_r,k_{r+1}) ≥ (2k_{r+1} − 3)L − k_{r+1} + 2` with `k_{r+1} = 4`. It is Theorem 1 of Xu, Xie, Exoo and Radziszowski (2004) and a case of Rowley's product (2017). The coloring used here is Rowley's with `K_3` as second factor. We found no earlier statement that it preserves local bipartiteness.
4. **`K_4` with five or more colors.** Rowley's product gives orders growing like `253^{k/3} ≈ 6.325^k`. The survey lists `R_5(4) ≥ 4176`, `R_6(4) ≥ 32006`, `R_7(4) ≥ 160024`. Our tower gives 3176, 16130 and 80646.
5. **`K_5` and `K_6`.**

   | Colors | `K_5` here | `K_5` in DS1 | `K_6` here | `K_6` in DS1 |
   |---:|---:|---:|---:|---:|
   | 2 | 38 | 43 | 102 | 102 |
   | 3 | 242 | 454 | 506 | 1106 |
   | 4 | 965 | 4073 | 10202 | 23502 |
   | 5 | 8918 | 41626 | 51006 | 258506 |

6. **Graphs that contain `K_4`.** Books `B_n^{(p)}` with `p ≥ 3`, windmills with cliques of size at least 4, and `K_r + C_{2m−1}` with `r ≥ 2` contain `K_4`. For them `K_4`-free hosts are enough, so items 2 to 5 give larger bounds than the locally bipartite hosts.
7. **Books.** `R(B_n, B_n) = (4 + o(1))n` (Rousseau and Sheehan 1978; Nikiforov, Rousseau and Schelp 2005), with `4n + 2` whenever `4n + 1` is a prime power. The bound `⌊7n/2⌋ + 1` holds for each `n ≥ 1` with no condition and is asymptotically smaller. No finite book bound in the catalog exceeds what classical colorings and the product theorem already give.
8. **Fans and odd-order wheels in six and seven colors.** `R_5(3) ≥ 162` (Exoo 1994) and `R_6(3) ≥ 538` (Fredricksen and Sweet 2000) with the product theorem give `R_6(F_n) ≥ 322n + 1` and `R_7(F_n) ≥ 1074n + 1`. The theorems on Chung's hosts give about `317.76n` and `974.81n`. The tower for all `k` has the same limitation from `k = 6`.
9. **Two-color odd-order wheels.** Zhang and Chen (arXiv:2604.13850) give `R(W_n, W_n) ≥ (5n − 6 ± 1)/2` for odd `n ≥ 9`. This exceeds the bound that follows from our fan theorem.
10. **Fans in two colors.** The constant `3 + √3` is due to DeBiasio and Wimbish (arXiv:2603.27110). Mi and Wang (arXiv:2612.12879) prove the matching upper bound for large `n`. Our theorem has the additive term `−2` where theirs has `−8`.
11. **Hypergraphs.** The stepping-up method is due to Erdős and Hajnal. `R(4,4,4;3) ≥ 79` (Dybizbański) holds with three colors, so LB80 (`≥ 33` with four colors) is far from the best known value. The towers inherit item 1.
12. **Star forests.** `R_k(sK_{1,2r+1}) ≥ 2kr + s + 1` is exact for `s = 1` (Burr and Roberts 1973). For `s ≥ 2` and `k ≥ 2` it is not sharp. A `2r`-regular core in each color on `2kr + 1` vertices, with `s − 1` further vertices for each color joined to everything in that color, gives `2kr + k(s − 1) + 2`. With two colors and `r = 1` the exact value for equal parameters is `5s − 1` (Burr, Erdős and Spencer 1975).
13. **Odd cycles.** `R_k(C_{2m+1}) ≥ 2^k m + 1` is a bound of Bondy and Erdős (1973). Day and Johnson (2017) improved the base, and item 1 improves the growth.

## 4. Classical results formalized here

| Result | Source | Lean name |
|---|---|---|
| Triangle-free 3-coloring of `K_16` | Greenwood and Gleason 1955 | `gg16` |
| `M, L ↦ 3M + L` for triangle-free colorings | Chung 1973 | `chung_tf_step`, `chung_tf_tower` |
| `R_3(4) ≥ 128`, cubic residues modulo 127 | Hill and Irving 1982 | `cubic127_k4_free` |
| `R(6,6) ≥ 102` | Kalbfleisch 1965 | `paley101_k6_free` |
| Common neighborhoods in residue graphs | Paley 1933, and the theory of strongly regular graphs | `paley_book_free_finfield` |
| `R(B_n,B_n) ≥ 4n + 2` for `4n + 1` a prime | Rousseau and Sheehan 1978 | `paley_book_free_prime` |
| `R_k(C_{2m+1}) ≥ 2^k m + 1` | Bondy and Erdős 1973 | `odd_cycle_all_k_2pow` |
| Stepping up from pairs to triples | Erdős and Hajnal, see Graham, Rothschild and Spencer | `hyper3_stepping_up_2k` |
| `24t ≥ N(N−1)(N−5)` | Goodman 1959 | `goodman_ramsey_multiplicity` |
| Stars, `s = 1` | Burr and Roberts 1973 | case of `star_forest_all_k_lower_bound` |
| Product with a clique-free outer factor | Bevan, DS1 §6.7(i) | `fan_ramsey_product`, `book_ramsey_product`, `gen_book_p_clique_free_product` |

Chung's step is sometimes quoted as `M ↦ 3M + 1`. The formalized statement is the full recursion with the second summand `L`.

## 5. Statements for which we found no earlier source

These are the claims a referee should test first.

1. The lift `M ↦ 5M − 2` preserves local bipartiteness (`circ_locbip_5m_minus_2`), and a locally bipartite outer factor can be used in a product that avoids `W_{2m}` (`even_wheel_locbip_product`). Together they give `R_k(W_{2m}) ≥ ((139·5^{k−4} + 1)/2)(2m − 1) + 1` for `k ≥ 4`. The published bound we compare with is `3^{k−1}(2m − 1) + 1` (Li, Kashima and Mao, arXiv:2605.22116, Corollary 1.4).
2. `R_{k+1}(4) − 1 ≥ 5(R_k(4) − 1)` for `k ≥ 2`, from any coloring (`k4_chung_5M_step`).
3. Locally bipartite circulant colorings with three colors on 70 vertices and four colors on 324, 342 and 348 vertices.
4. The circular-arc blow-up of triangle-free hosts, with `R_3(F_n) ≥ 15n + 1` for odd `n`, about `34.21n` in four colors and `104.15n` in five.
5. `R(F_m, F_n) ≥ 3n + ⌊√(n² + 2m²)⌋ − 3` for `4 ≤ m ≤ n`, and `R(F_n, F_n) ≥ 4n + ⌊4n/7⌋ + 1` for `n ≥ 7`.
6. A product of the regular `4 × 4` Hadamard matrix with a Paley matrix that avoids `B_n` for every `n ≥ 65`.
7. 51 finite bounds, listed as `above` in the catalog. Five of them are improved by other entries of the same catalog, which leaves 46.

**A remark that is not formalized.** While preparing this dossier we noticed that Rowley's cyclic product preserves local bipartiteness in general, not only for the factor `K_3`. Two factors of orders `a` and `b` give order `((2a − 1)(2b − 1) + 1)/2`. The proof is a few lines and is in section 4 of the paper. For the coloring of order 70 with itself the result has 9,661 vertices in six colors, against 8,688 in the Lean tower, and the rate becomes `139^{1/3} ≈ 5.180`. `verifiers/check_comparisons.py` checks this case. It is not counted among the 93 theorems or the 82 bounds.

## 6. The 82 finite bounds

The catalog compares each bound with the largest earlier value we found or could derive. Derived values use DS1, the product theorem, `R_k(H) ≥ R_k(K_q)` when `H` contains `K_q`, Theorem 1.3 of Li, Kashima and Mao for wheels, and residue-class colorings for books.

| Standing | Count | Entries |
|---|---:|---|
| above | 51 | LB01–LB35, LB37–LB41, LB46, LB47, LB54, LB55, LB58, LB63, LB64, LB69–LB72 |
| equal | 8 | LB45, LB52, LB59, LB60, LB62, LB73, LB75, LB82 |
| below | 23 | LB36, LB42–LB44, LB48–LB51, LB53, LB56, LB57, LB61, LB65–LB68, LB74, LB76–LB81 |

LB08 and LB11 meet the upper bounds in DS1 Table IVc, so `R(K_{2,10}, K_{2,7}) = 31` and `R(K_{2,10}, K_{2,6}) = 29`, given those upper bounds.

LB29 and LB37 use one coloring. LB32 to LB35, LB42 and LB53 each state a bound for a fan and for the wheel that contains it.

**Verification.** `verify_catalog.cpp` was written for this release and shares no code with the search programs. It builds each coloring from data or from its algebraic definition and checks each color class by an exact algorithm: bipartiteness of every neighborhood, component sizes, clique search, codegrees, maximum matchings, or direct enumeration. For each color it plants the forbidden graph and requires the check to fail. All 82 entries pass. The programs in `verifiers/standalone/` were written earlier and share no code with it. They confirm 81 entries. LB53, with 9,691 vertices, is checked by the first program only.

**Earlier solver runs.** During the search 1,010 CaDiCaL runs reported unsatisfiability for the existence of a forbidden subgraph, 1,859,870 exact checks were recorded, and 487 planted errors were detected. Those logs are not in this repository and `verify_all.sh` does not repeat them. The direct verification above does not depend on them.

## 7. Questions a referee may ask

**Do the theorems hold vacuously for small parameters?** The hypotheses in each statement are the ones shown, for instance `4 ≤ k` and `2 ≤ m`. For `n = 0` a book or fan degenerates, and the statements require `1 ≤ n`.

**Is the diagonal of a coloring used?** No. The definitions require injective maps, so `col u u` never matters.

**Could the definitions be too weak?** `HasMonoWheelK` asks for an injective map from the hub and rim, a one-color hub, and a one-color cycle, with no condition on other edges. This is the usual subgraph containment. The other definitions follow the same pattern.

**Why do the modules repeat definitions?** Each module compiles on its own against Mathlib. Shared definitions are copied verbatim into separate namespaces.

**How were the finite tables found?** The colorings of orders 70, 324 and 342 and the sporadic two-color colorings were found by SAT solving and local search. The method of discovery plays no part in the verification.

## 8. Sources used for the comparison

* S. P. Radziszowski, *Small Ramsey Numbers*, Electron. J. Combin., Dynamic Survey DS1, revision 18, 24 April 2026.
* M. Li, M. Kashima, Y. Mao, *Diagonal Ramsey numbers for wheels*, arXiv:2605.22116.
* Y. Zhang, Y. Chen, *New bounds for Ramsey numbers involving graphs with a center*, arXiv:2604.13850.
* L. DeBiasio, T. Wimbish, *On the Ramsey numbers of fans and stars*, arXiv:2603.27110.
* S. Mi, Y. Wang, *The asymptotic diagonal Ramsey number of fans*, arXiv:2612.12879.
* Y. Zhang, H. Broersma, Y. Chen, *A note on Ramsey numbers for fans*, Bull. Aust. Math. Soc. 92 (2015).
* F. Rowley, Australas. J. Combin. 68 (2017) and 81 (2021); arXiv:2203.13476.
* X. Xu, Z. Xie, G. Exoo, S. P. Radziszowski, Electron. J. Combin. 11 (2004), R35.
* C. J. Beisel, *New lower bounds for multicolor Ramsey numbers from copy constructions, structured search and crossover*, draft, 29 November 2026.
* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, August 2026, chapter 9; R. Morris, *The OpenAI lower bound on R_k(3)*; R. Steiner, arXiv:2608.02522.

The paper has the full reference list.

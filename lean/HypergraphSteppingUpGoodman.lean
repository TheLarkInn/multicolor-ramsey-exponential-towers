import Mathlib

/-!
# Stepping up to 3-uniform hypergraphs, star forests, and Goodman's inequality

* `hyper3_stepping_up_2k`: a `K_q`-free `k`-coloring of the pairs of `Fin M` gives a
  `K_{q+1}^{(3)}`-free `2k`-coloring of the triples of `Fin (2^M)`. This is the stepping-up
  method of Erdős and Hajnal.
* `hyper3_k4_*`, `hyper3_k5_*`, `hyper3_k6_*`: applications to Chung's coloring and to the
  cubic-residue colorings of orders 127 and 241.
* `star_forest_all_k_lower_bound`: `R_k(s K_{1,2r+1}) ≥ 2kr + s + 1`. For `s = 1` this is the
  exact value of Burr and Roberts (1973). For `s ≥ 2` it is not sharp.
* `goodman_ramsey_multiplicity`: Goodman's 1959 inequality. `monoOrdTriCount` counts ordered
  triples, six for each monochromatic triangle.
* `k4_vs_all_n_book_offdiag_base5026`: `K_4` in `k - 2` colors, `B_n` in the last two.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace HypergraphGoodman



def IsSymmK (N K : ℕ) (col : Fin N → Fin N → Fin K) : Prop :=
  ∀ u v : Fin N, col u v = col v u

def IsTriFreeK (N K : ℕ) (col : Fin N → Fin N → Fin K) : Prop :=
  ∀ u v w : Fin N, u ≠ v → v ≠ w → u ≠ w → ¬ (col u v = col v w ∧ col v w = col u w)

/-- Locally-bipartite `K`-coloring of `K_N`: every color-`c` neighborhood `G_c[N_c(h)]` is 2-colorable. -/
def IsLocBipK (N K : ℕ) (col : Fin N → Fin N → Fin K) : Prop :=
  ∃ bip : Fin K → Fin N → Fin N → Bool,
    ∀ (c : Fin K) (h a b : Fin N),
      h ≠ a → h ≠ b → a ≠ b →
      col h a = c → col h b = c → col a b = c →
      bip c h a ≠ bip c h b

def HasMonoFanK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (m : ℕ) : Prop :=
  ∃ f : Fin (2 * m + 1) → Fin N,
    Function.Injective f ∧
    ∀ i : Fin m,
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) = c ∧
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c ∧
      col (f ⟨2 * i.1 + 1, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c

def HasMonoWheelK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (L : ℕ) : Prop :=
  ∃ f : Fin (L + 1) → Fin N,
    Function.Injective f ∧
    (∀ i : Fin L, col (f ⟨0, by omega⟩) (f ⟨i.1 + 1, by omega⟩) = c) ∧
    (∀ i : Fin L, col (f ⟨i.1 + 1, by omega⟩)
      (f ⟨(i.1 + 1) % L + 1, Nat.succ_lt_succ (Nat.mod_lt (i.1 + 1) (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))⟩) = c)

def HasMonoBookK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (n : ℕ) : Prop :=
  ∃ (u v : Fin N) (g : Fin n → Fin N),
    u ≠ v ∧ col u v = c ∧ Function.Injective g ∧
    ∀ i : Fin n, g i ≠ u ∧ g i ≠ v ∧ col u (g i) = c ∧ col v (g i) = c

/-! ## Part 1: Chung (1973) Triangle-Free Recursion (`f(k+1) = 3*f(k) + f(k-2)`) -/

/-- Exact 3×3 block color-remapping table for Chung (1973) step:
    - `chungMapLow g1 g2 r`: maps `cM` color `r ∈ {0, 1}` (for `i ≠ j`) to a color in `Fin 3`.
    - `chungDiag g1 g2`: color in `Fin 3` for `(g1, i) -- (g2, i)` when `g1 ≠ g2`.
    - `chungDCol g`: color in `Fin 3` between block `D` and block `g ∈ {0, 1, 2}`. -/
def chungMapLow : Fin 3 → Fin 3 → Fin 2 → Fin 3
  | 0, 0, 0 => 2 | 0, 0, 1 => 1
  | 1, 1, 0 => 1 | 1, 1, 1 => 0
  | 2, 2, 0 => 0 | 2, 2, 1 => 2
  | 0, 1, 0 => 2 | 0, 1, 1 => 0 | 1, 0, 0 => 2 | 1, 0, 1 => 0
  | 1, 2, 0 => 1 | 1, 2, 1 => 2 | 2, 1, 0 => 1 | 2, 1, 1 => 2
  | 2, 0, 0 => 0 | 2, 0, 1 => 1 | 0, 2, 0 => 0 | 0, 2, 1 => 1

def chungDiag : Fin 3 → Fin 3 → Fin 3
  | 0, 1 => 1 | 1, 0 => 1
  | 1, 2 => 0 | 2, 1 => 0
  | 2, 0 => 2 | 0, 2 => 2
  | _, _ => 0

def chungDCol : Fin 3 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 1

lemma chungMapLow_symm : ∀ g1 g2 : Fin 3, ∀ r : Fin 2, chungMapLow g1 g2 r = chungMapLow g2 g1 r := by decide
lemma chungDiag_symm : ∀ g1 g2 : Fin 3, chungDiag g1 g2 = chungDiag g2 g1 := by decide

/-- Finite kernel-verified structural properties of Chung's 3-block table:
    1. No `D-g1-g2` triangle: if `chungDCol g1 = chungDCol g2 = c`, then `g1 = g2` and `c` never appears inside `g1`.
    2. No diagonal-plus-offdiag triangle on 2 distinct indices `i ≠ j` across `(g1, i), (g2, i), (g3, j)`.
    3. On 3 distinct indices `i, j, k`, any monochromatic low-color triangle forces all 3 `cM` colors equal (`r1 = r2 = r3`). -/
lemma chung_no_D_tri : ∀ g1 g2 : Fin 3, ∀ r : Fin 2,
    chungDCol g1 = chungDCol g2 → chungMapLow g1 g2 r ≠ chungDCol g1 := by decide

lemma chung_no_diag_diag : ∀ g1 g2 g3 : Fin 3,
    g1 ≠ g2 → g2 ≠ g3 → g1 ≠ g3 → ¬ (chungDiag g1 g2 = chungDiag g2 g3 ∧ chungDiag g2 g3 = chungDiag g1 g3) := by decide

lemma chung_no_diag_off : ∀ g1 g2 g3 : Fin 3, ∀ r1 r2 : Fin 2,
    g1 ≠ g2 → chungDiag g1 g2 = chungMapLow g1 g3 r1 → chungDiag g1 g2 = chungMapLow g2 g3 r2 →
    r1 ≠ r2 := by decide

lemma chung_low_forces_eq : ∀ g1 g2 g3 : Fin 3, ∀ r1 r2 r3 : Fin 2,
    chungMapLow g1 g2 r1 = chungMapLow g2 g3 r2 →
    chungMapLow g2 g3 r2 = chungMapLow g1 g3 r3 →
    r1 = r2 ∧ r2 = r3 := by decide

/-- Clean bijection `Fin (3 * M + L) ≃ (Fin 3 × Fin M) ⊕ Fin L`. -/
def decode3ML (M L : ℕ) (x : Fin (3 * M + L)) : (Fin 3 × Fin M) ⊕ Fin L :=
  if h : x.1 < 3 * M then
    have hM : 0 < M := by omega
    Sum.inl (⟨x.1 / M, (Nat.div_lt_iff_lt_mul hM).mpr h⟩, ⟨x.1 % M, Nat.mod_lt x.1 hM⟩)
  else
    Sum.inr ⟨x.1 - 3 * M, by omega⟩

lemma decode3ML_inj (M L : ℕ) : Function.Injective (decode3ML M L) := by
  intro x y hxy
  unfold decode3ML at hxy
  by_cases hx : x.1 < 3 * M <;> by_cases hy : y.1 < 3 * M
  · simp only [hx, hy, dite_true, Sum.inl.injEq, Prod.mk.injEq] at hxy
    have hd : x.1 / M = y.1 / M := congrArg Fin.val hxy.1
    have hm : x.1 % M = y.1 % M := congrArg Fin.val hxy.2
    have ex := Nat.div_add_mod x.1 M; have ey := Nat.div_add_mod y.1 M
    have hmul : M * (x.1 / M) = M * (y.1 / M) := congrArg (M * ·) hd
    exact Fin.ext (by omega)
  · simp only [hx, hy, dite_true, dite_false, reduceCtorEq] at hxy
  · simp only [hx, hy, dite_true, dite_false, reduceCtorEq] at hxy
  · simp only [hx, hy, dite_false, Sum.inr.injEq] at hxy
    have h1 : x.1 - 3 * M = y.1 - 3 * M := congrArg Fin.val hxy
    exact Fin.ext (by omega)

/-- Chung's (1973) coloring defined cleanly on `(Fin 3 × Fin M) ⊕ Fin L`. -/
def chungSumCol (M L K : ℕ) (hK : 2 ≤ K)
    (cM : Fin M → Fin M → Fin K) (cL : Fin L → Fin L → Fin (K - 2)) :
    ((Fin 3 × Fin M) ⊕ Fin L) → ((Fin 3 × Fin M) ⊕ Fin L) → Fin (K + 1)
  | Sum.inl (g1, i), Sum.inl (g2, j) =>
      if i = j then ⟨(chungDiag g1 g2).1, by omega⟩
      else
        let c := cM i j
        if hc : c.1 < 2 then ⟨(chungMapLow g1 g2 ⟨c.1, hc⟩).1, by omega⟩
        else ⟨c.1 + 1, by omega⟩
  | Sum.inl (g, _), Sum.inr _ => ⟨(chungDCol g).1, by omega⟩
  | Sum.inr _, Sum.inl (g, _) => ⟨(chungDCol g).1, by omega⟩
  | Sum.inr a, Sum.inr b => ⟨(cL a b).1 + 3, by omega⟩

/-- **Chung 1973 Triangle-Free Recursion.**
    Given any symmetric `K`-color triangle-free `K_M` (`K ≥ 2`) and symmetric `(K - 2)`-color
    triangle-free `K_L`, there exists a symmetric `(K + 1)`-color triangle-free `K_{3*M + L}`. -/
private lemma chung_tf_step (M L K : ℕ) (hK : 2 ≤ K)
    (cM : Fin M → Fin M → Fin K) (hsM : IsSymmK M K cM) (htfM : IsTriFreeK M K cM)
    (cL : Fin L → Fin L → Fin (K - 2)) (hsL : IsSymmK L (K - 2) cL) (htfL : IsTriFreeK L (K - 2) cL) :
    ∃ col : Fin (3 * M + L) → Fin (3 * M + L) → Fin (K + 1),
      IsSymmK (3 * M + L) (K + 1) col ∧ IsTriFreeK (3 * M + L) (K + 1) col := by
  let col : Fin (3 * M + L) → Fin (3 * M + L) → Fin (K + 1) :=
    fun x y => chungSumCol M L K hK cM cL (decode3ML M L x) (decode3ML M L y)
  have hsum_symm : ∀ a b, chungSumCol M L K hK cM cL a b = chungSumCol M L K hK cM cL b a := by
    intro a b
    cases a with
    | inl p => cases b with
      | inl q =>
        rcases p with ⟨g1, i⟩; rcases q with ⟨g2, j⟩
        dsimp only [chungSumCol]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          exact Fin.ext (by dsimp only; exact congrArg Fin.val (chungDiag_symm g1 g2))
        · have hji : j ≠ i := fun h => hij h.symm
          simp only [hij, hji, ite_false]
          have hcm : cM i j = cM j i := hsM i j
          have hcmv : (cM i j).1 = (cM j i).1 := congrArg Fin.val hcm
          by_cases hc : (cM i j).1 < 2
          · have hc' : (cM j i).1 < 2 := by omega
            simp only [hc, hc', dite_true]
            apply Fin.ext; dsimp only
            have hr : (⟨(cM i j).1, hc⟩ : Fin 2) = ⟨(cM j i).1, hc'⟩ := Fin.ext hcmv
            rw [hr]; exact congrArg Fin.val (chungMapLow_symm g1 g2 _)
          · have hc' : ¬ (cM j i).1 < 2 := by omega
            simp only [hc, hc', dite_false]
            exact Fin.ext (by dsimp only; omega)
      | inr b => rfl
    | inr a => cases b with
      | inl q => rfl
      | inr b => dsimp only [chungSumCol]; exact Fin.ext (by simp [hsL a b])
  refine ⟨col, fun u v => hsum_symm _ _, ?_⟩
  intro u v w huv hvw huw ⟨h12, h23⟩
  have hne1 : decode3ML M L u ≠ decode3ML M L v := fun h => huv (decode3ML_inj M L h)
  have hne2 : decode3ML M L v ≠ decode3ML M L w := fun h => hvw (decode3ML_inj M L h)
  have hne3 : decode3ML M L u ≠ decode3ML M L w := fun h => huw (decode3ML_inj M L h)
  dsimp only [col] at h12 h23
  generalize decode3ML M L u = a at hne1 hne3 h12 h23
  generalize decode3ML M L v = b at hne1 hne2 h12 h23
  generalize decode3ML M L w = c at hne2 hne3 h12 h23
  -- Helper: any 2-inl + 1-inr triple cannot be monochromatic
  have h_one_inr : ∀ (g1 g2 : Fin 3) (i j : Fin M) (d : Fin L),
      (Sum.inl (g1, i) : Fin 3 × Fin M ⊕ Fin L) ≠ Sum.inl (g2, j) →
      chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inl (g2, j)) =
        chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inr d) →
      chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inr d) =
        chungSumCol M L K hK cM cL (Sum.inl (g2, j)) (Sum.inr d) → False := by
    intro g1 g2 i j d hne e1 e2
    dsimp only [chungSumCol] at e1 e2
    have hg_eq : chungDCol g1 = chungDCol g2 := Fin.ext (by simpa using congrArg Fin.val e2)
    by_cases hij : i = j
    · subst hij
      have hgne : g1 ≠ g2 := fun h => hne (by rw [h])
      have hg_same : g1 = g2 := by
        clear * - hg_eq; revert g1 g2 hg_eq; decide
      exact hgne hg_same
    · simp only [hij, ite_false] at e1
      by_cases hc : (cM i j).1 < 2
      · simp only [hc, dite_true] at e1
        exact chung_no_D_tri g1 g2 ⟨(cM i j).1, hc⟩ hg_eq (Fin.ext (by simpa using congrArg Fin.val e1))
      · simp only [hc, dite_false] at e1
        have hv := congrArg Fin.val e1; dsimp at hv
        have hd := (chungDCol g1).2; omega
  cases a with
  | inr a' => cases b with
    | inr b' => cases c with
      | inr c' =>
        dsimp only [chungSumCol] at h12 h23
        have h1 : cL a' b' = cL b' c' := Fin.ext (by have := congrArg Fin.val h12; dsimp at this; omega)
        have h2 : cL b' c' = cL a' c' := Fin.ext (by have := congrArg Fin.val h23; dsimp at this; omega)
        exact htfL a' b' c' (fun h => hne1 (by rw [h])) (fun h => hne2 (by rw [h])) (fun h => hne3 (by rw [h])) ⟨h1, h2⟩
      | inl pc =>
        dsimp only [chungSumCol] at h12
        have hv := congrArg Fin.val h12; dsimp at hv; have hlt := (chungDCol pc.1).2; omega
    | inl pb => cases c with
      | inr c' =>
        dsimp only [chungSumCol] at h23
        have hv := congrArg Fin.val h23; dsimp at hv; have hlt := (chungDCol pb.1).2; omega
      | inl pc =>
        exact h_one_inr pb.1 pc.1 pb.2 pc.2 a' hne2
          (by rw [hsum_symm (Sum.inl pb) (Sum.inr a')]; exact h12.symm)
          (by rw [hsum_symm (Sum.inl pb) (Sum.inr a'), hsum_symm (Sum.inl pc) (Sum.inr a')]; exact h12.trans h23)
  | inl pa => cases b with
    | inr b' => cases c with
      | inr c' =>
        dsimp only [chungSumCol] at h12
        have hv := congrArg Fin.val h12; dsimp at hv; have hlt := (chungDCol pa.1).2; omega
      | inl pc =>
        exact h_one_inr pa.1 pc.1 pa.2 pc.2 b' hne3
          (h12.trans h23).symm
          (by rw [hsum_symm (Sum.inl pc) (Sum.inr b')]; exact h12)
    | inl pb => cases c with
      | inr c' =>
        exact h_one_inr pa.1 pb.1 pa.2 pb.2 c' hne1 (h12.trans h23) h23.symm
      | inl pc =>
        -- All 3 vertices in {A, B, C}: pa=(g1,i), pb=(g2,j), pc=(g3,k)
        rcases pa with ⟨g1, i⟩; rcases pb with ⟨g2, j⟩; rcases pc with ⟨g3, k⟩
        -- Split by whether the common color value is ≥ 3 (high color from cM) or < 3 (low color)
        by_cases hhigh : (chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inl (g2, j))).1 ≥ 3
        · -- High color ≥ 3: all three pairs MUST have i ≠ j, j ≠ k, i ≠ k and the SAME cM color ≥ 2
          have hhigh_pair : ∀ (x1 x2 : Fin 3) (p q : Fin M),
              (chungSumCol M L K hK cM cL (Sum.inl (x1, p)) (Sum.inl (x2, q))).1 ≥ 3 →
              p ≠ q ∧ (cM p q).1 + 1 = (chungSumCol M L K hK cM cL (Sum.inl (x1, p)) (Sum.inl (x2, q))).1 := by
            intro x1 x2 p q h3; dsimp only [chungSumCol] at h3 ⊢
            by_cases hpq : p = q
            · simp only [hpq, ite_true] at h3; have := (chungDiag x1 x2).2; omega
            · simp only [hpq, ite_false] at h3 ⊢
              by_cases hc : (cM p q).1 < 2
              · simp only [hc, dite_true] at h3; have := (chungMapLow x1 x2 ⟨(cM p q).1, hc⟩).2; omega
              · simp only [hc, dite_false] at h3 ⊢; exact ⟨hpq, by simp⟩
          obtain ⟨hij, eij⟩ := hhigh_pair g1 g2 i j hhigh
          obtain ⟨hjk, ejk⟩ := hhigh_pair g2 g3 j k (by rw [← h12]; exact hhigh)
          obtain ⟨hik, eik⟩ := hhigh_pair g1 g3 i k (by rw [← h23, ← h12]; exact hhigh)
          have hcm1 : cM i j = cM j k := Fin.ext (by have := congrArg Fin.val h12; omega)
          have hcm2 : cM j k = cM i k := Fin.ext (by have := congrArg Fin.val h23; omega)
          exact htfM i j k hij hjk hik ⟨hcm1, hcm2⟩
        · -- Low color < 3:
          have hlow_pair : ∀ (x1 x2 : Fin 3) (p q : Fin M),
              (chungSumCol M L K hK cM cL (Sum.inl (x1, p)) (Sum.inl (x2, q))).1 < 3 →
              p ≠ q → ∃ r : Fin 2, (cM p q).1 = r.1 ∧
                (chungSumCol M L K hK cM cL (Sum.inl (x1, p)) (Sum.inl (x2, q))).1 = (chungMapLow x1 x2 r).1 := by
            intro x1 x2 p q hlt hpq; dsimp only [chungSumCol] at hlt ⊢
            simp only [hpq, ite_false] at hlt ⊢
            by_cases hc : (cM p q).1 < 2
            · simp only [hc, dite_true]; exact ⟨⟨(cM p q).1, hc⟩, rfl, rfl⟩
            · simp only [hc, dite_false] at hlt; omega
          have hlt1 : (chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inl (g2, j))).1 < 3 := by omega
          have hlt2 : (chungSumCol M L K hK cM cL (Sum.inl (g2, j)) (Sum.inl (g3, k))).1 < 3 := by rw [← h12]; exact hlt1
          have hlt3 : (chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inl (g3, k))).1 < 3 := by rw [← h23]; exact hlt2
          by_cases hij : i = j
          · subst hij
            have hg12 : g1 ≠ g2 := fun h => hne1 (by rw [h])
            by_cases hjk : i = k
            · subst hjk
              have hg23 : g2 ≠ g3 := fun h => hne2 (by rw [h])
              have hg13 : g1 ≠ g3 := fun h => hne3 (by rw [h])
              dsimp only [chungSumCol] at h12 h23
              simp only [ite_true] at h12 h23
              exact chung_no_diag_diag g1 g2 g3 hg12 hg23 hg13
                ⟨Fin.ext (by simpa using congrArg Fin.val h12), Fin.ext (by simpa using congrArg Fin.val h23)⟩
            · obtain ⟨r2, hr2, e2⟩ := hlow_pair g2 g3 i k hlt2 hjk
              obtain ⟨r3, hr3, e3⟩ := hlow_pair g1 g3 i k hlt3 hjk
              have hdiag : (chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inl (g2, i))).1 = (chungDiag g1 g2).1 := by
                dsimp only [chungSumCol]; simp
              have hne_r := chung_no_diag_off g1 g2 g3 r3 r2 hg12
                (Fin.ext (by have := congrArg Fin.val (h12.trans h23); omega))
                (Fin.ext (by have := congrArg Fin.val h12; omega))
              exact hne_r (Fin.ext (by omega))
          · by_cases hjk : j = k
            · subst hjk
              have hg23 : g2 ≠ g3 := fun h => hne2 (by rw [h])
              obtain ⟨r1, hr1, e1⟩ := hlow_pair g1 g2 i j hlt1 hij
              obtain ⟨r3, hr3, e3⟩ := hlow_pair g1 g3 i j hlt3 hij
              have hdiag : (chungSumCol M L K hK cM cL (Sum.inl (g2, j)) (Sum.inl (g3, j))).1 = (chungDiag g2 g3).1 := by
                dsimp only [chungSumCol]; simp
              have hne_r := chung_no_diag_off g2 g3 g1 r1 r3 hg23
                (Fin.ext (by have := congrArg Fin.val h12; rw [chungMapLow_symm g2 g1]; omega))
                (Fin.ext (by have := congrArg Fin.val h23; rw [chungMapLow_symm g3 g1]; omega))
              exact hne_r (Fin.ext (by omega))
            · by_cases hik : i = k
              · subst hik
                have hg13 : g1 ≠ g3 := fun h => hne3 (by rw [h])
                obtain ⟨r1, hr1, e1⟩ := hlow_pair g1 g2 i j hlt1 hij
                obtain ⟨r2, hr2, e2⟩ := hlow_pair g2 g3 j i hlt2 hjk
                have hdiag : (chungSumCol M L K hK cM cL (Sum.inl (g1, i)) (Sum.inl (g3, i))).1 = (chungDiag g1 g3).1 := by
                  dsimp only [chungSumCol]; simp
                have hne_r := chung_no_diag_off g1 g3 g2 r1 r2 hg13
                  (Fin.ext (by have := congrArg Fin.val (h12.trans h23); omega))
                  (Fin.ext (by have := congrArg Fin.val h23; rw [chungMapLow_symm g3 g2]; omega))
                have hsym_ij : (cM i j).1 = (cM j i).1 := congrArg Fin.val (hsM i j)
                exact hne_r (Fin.ext (by omega))
              · -- All three indices i, j, k distinct: chung_low_forces_eq forces a monochromatic triangle in cM
                obtain ⟨r1, hr1, e1⟩ := hlow_pair g1 g2 i j hlt1 hij
                obtain ⟨r2, hr2, e2⟩ := hlow_pair g2 g3 j k hlt2 hjk
                obtain ⟨r3, hr3, e3⟩ := hlow_pair g1 g3 i k hlt3 hik
                obtain ⟨hr12, hr23⟩ := chung_low_forces_eq g1 g2 g3 r1 r2 r3
                  (Fin.ext (by have := congrArg Fin.val h12; omega))
                  (Fin.ext (by have := congrArg Fin.val h23; omega))
                have hcm1 : cM i j = cM j k := Fin.ext (by have := congrArg Fin.val hr12; omega)
                have hcm2 : cM j k = cM i k := Fin.ext (by have := congrArg Fin.val hr23; omega)
                exact htfM i j k hij hjk hik ⟨hcm1, hcm2⟩

/-- Chung's (1973) triangle-free Ramsey lower-bound sequence:
    `f(0) = 1`, `f(1) = 2`, `f(2) = 5`, `f(3) = 16`, `f(k+1) = 3*f(k) + f(k-2)`
    (`1, 2, 5, 16, 50, 155, 481, 1493, 4634, ...`, growth `~ 3.1038^k`). -/
def chungF : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 16
  | k + 4 => 3 * chungF (k + 3) + chungF (k + 1)

def ggCoset (x : Fin 16) : Fin 3 :=
  match x.1 with
  | 1 | 8 | 12 | 10 | 15 => 0
  | 2 | 3 | 11 | 7  | 13 => 1
  | 4 | 6 | 5  | 14 | 9  => 2
  | _ => 0

def gg16 (a b : Fin 16) : Fin 3 :=
  ggCoset ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 4) a.2 b.2⟩

def c5Col (a b : Fin 5) : Fin 2 :=
  let d := (a.1 + 5 - b.1) % 5
  if d = 1 ∨ d = 4 then 0 else 1

lemma c5Col_symm : IsSymmK 5 2 c5Col := by unfold IsSymmK; decide
lemma c5Col_triFree : IsTriFreeK 5 2 c5Col := by unfold IsTriFreeK; decide
lemma gg16_symm : IsSymmK 16 3 gg16 := by unfold IsSymmK; decide
lemma gg16_triFree : IsTriFreeK 16 3 gg16 := by unfold IsTriFreeK; decide

/-- **All-`k` Chung Triangle-Free Tower.**
    For every `k ≥ 1`, there exists a symmetric `k`-color triangle-free coloring of `K_{chungF k}`. -/
private lemma chung_tf_tower : ∀ k : ℕ, 1 ≤ k →
    ∃ col : Fin (chungF k) → Fin (chungF k) → Fin k,
      IsSymmK (chungF k) k col ∧ IsTriFreeK (chungF k) k col := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
      refine ⟨fun _ _ => 0, fun _ _ => rfl, ?_⟩
      intro u v w huv hvw huw _; have hu := u.2; have hv := v.2; have hw := w.2; dsimp [chungF] at hu hv hw; omega
    | 2 => exact ⟨c5Col, c5Col_symm, c5Col_triFree⟩
    | 3 => exact ⟨gg16, gg16_symm, gg16_triFree⟩
    | m + 4 =>
      obtain ⟨cM, hsM, htfM⟩ := ih (m + 3) (by omega) (by omega)
      obtain ⟨cL, hsL, htfL⟩ := ih (m + 1) (by omega) (by omega)
      have heq : (m + 3) - 2 = m + 1 := by omega
      let cL' : Fin (chungF (m + 1)) → Fin (chungF (m + 1)) → Fin ((m + 3) - 2) :=
        fun a b => ⟨(cL a b).1, by omega⟩
      have hsL' : IsSymmK _ _ cL' := fun a b => Fin.ext (by dsimp [cL']; rw [hsL])
      have htfL' : IsTriFreeK _ _ cL' := fun u v w huv hvw huw ⟨h1, h2⟩ =>
        htfL u v w huv hvw huw ⟨Fin.ext (congrArg Fin.val h1), Fin.ext (congrArg Fin.val h2)⟩
      exact chung_tf_step (chungF (m + 3)) (chungF (m + 1)) (m + 3) (by omega) cM hsM htfM cL' hsL' htfL'


private lemma book_ramsey_product
    (M L K1 K2 n : ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (col1 : Fin M → Fin M → Fin K1) (hsym1 : IsSymmK M K1 col1) (htf1 : IsTriFreeK M K1 col1)
    (col2 : Fin L → Fin L → Fin K2) (hsym2 : IsSymmK L K2 col2) (hnb2 : ∀ c : Fin K2, ¬ HasMonoBookK L K2 col2 c n) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧ ∀ c : Fin (K1 + K2), ¬ HasMonoBookK (M * L) (K1 + K2) col c n := by
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).mpr x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2) := fun u v =>
    if blk u = blk v then ⟨K1 + (col2 (loc u) (loc v)).1, by omega⟩
    else ⟨(col1 (blk u) (blk v)).1, by omega⟩
  refine ⟨col, ?_, ?_⟩
  · intro u v; dsimp only [col]
    by_cases h : blk u = blk v
    · simp only [h, ite_true]; exact Fin.ext (by dsimp; rw [hsym2])
    · have h' : blk v ≠ blk u := fun e => h e.symm
      simp only [h, h', ite_false]; exact Fin.ext (by dsimp; rw [hsym1])
  · intro c ⟨u, v, g, huv, hcuv, hginj, hpg⟩
    by_cases hc : c.1 < K1
    · -- Outer color: (u, v, g 0) forms a monochromatic triangle in col1
      have hg0 := hpg ⟨0, hn⟩
      have hne_uv : blk u ≠ blk v := by
        intro heq; dsimp only [col] at hcuv; simp only [heq, ite_true] at hcuv
        have := congrArg Fin.val hcuv; dsimp at this; omega
      have hne_ug : blk u ≠ blk (g ⟨0, hn⟩) := by
        intro heq; have h1 := hg0.2.2.1; dsimp only [col] at h1; simp only [heq, ite_true] at h1
        have := congrArg Fin.val h1; dsimp at this; omega
      have hne_vg : blk v ≠ blk (g ⟨0, hn⟩) := by
        intro heq; have h1 := hg0.2.2.2; dsimp only [col] at h1; simp only [heq, ite_true] at h1
        have := congrArg Fin.val h1; dsimp at this; omega
      have e1 : (col1 (blk u) (blk v)).1 = c.1 := by
        dsimp only [col] at hcuv; simp only [hne_uv, ite_false] at hcuv; exact congrArg Fin.val hcuv
      have e2 : (col1 (blk u) (blk (g ⟨0, hn⟩))).1 = c.1 := by
        have h1 := hg0.2.2.1; dsimp only [col] at h1; simp only [hne_ug, ite_false] at h1; exact congrArg Fin.val h1
      have e3 : (col1 (blk v) (blk (g ⟨0, hn⟩))).1 = c.1 := by
        have h1 := hg0.2.2.2; dsimp only [col] at h1; simp only [hne_vg, ite_false] at h1; exact congrArg Fin.val h1
      exact htf1 _ _ _ hne_uv hne_vg hne_ug ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · -- Inner color: u, v, and all g i lie in the SAME block blk u
      let c2 : Fin K2 := ⟨c.1 - K1, by omega⟩
      have hbuv : blk u = blk v := by
        by_contra hne; dsimp only [col] at hcuv; simp only [hne, ite_false] at hcuv
        have hlt := (col1 (blk u) (blk v)).2; have := congrArg Fin.val hcuv; dsimp at this; omega
      have hbg : ∀ i : Fin n, blk u = blk (g i) := by
        intro i; by_contra hne; have h1 := (hpg i).2.2.1; dsimp only [col] at h1; simp only [hne, ite_false] at h1
        have hlt := (col1 (blk u) (blk (g i))).2; have := congrArg Fin.val h1; dsimp at this; omega
      have hloc_ne : ∀ a b : Fin (M * L), blk a = blk b → a ≠ b → loc a ≠ loc b := by
        intro a b hab hne hloc
        have hm' : a.1 % L = b.1 % L := congrArg Fin.val hloc
        have hd : a.1 / L = b.1 / L := congrArg Fin.val hab
        have ea := Nat.div_add_mod a.1 L; have eb := Nat.div_add_mod b.1 L
        have hmul : L * (a.1 / L) = L * (b.1 / L) := congrArg (L * ·) hd
        exact hne (Fin.ext (by omega))
      apply hnb2 c2
      refine ⟨loc u, loc v, fun i => loc (g i), hloc_ne u v hbuv huv, ?_, ?_, ?_⟩
      · dsimp only [col] at hcuv; simp only [hbuv, ite_true] at hcuv
        exact Fin.ext (by have := congrArg Fin.val hcuv; dsimp [c2] at this ⊢; omega)
      · intro i j hij
        by_contra hne
        exact hloc_ne (g i) (g j) ((hbg i).symm.trans (hbg j)) (fun e => hne (hginj e)) hij
      · intro i
        have hpi := hpg i
        refine ⟨hloc_ne (g i) u (hbg i).symm hpi.1, hloc_ne (g i) v ((hbg i).symm.trans hbuv) hpi.2.1, ?_, ?_⟩
        · have h1 := hpi.2.2.1; dsimp only [col] at h1; simp only [hbg i, ite_true] at h1
          exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)
        · have h1 := hpi.2.2.2; dsimp only [col] at h1; have hbv := hbuv.symm.trans (hbg i)
          simp only [hbv, ite_true] at h1
          exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)

/-- Helper: 1-color `K_{n+1}` has no `B_n` (any spine `(u, v)` has at most `n - 1` other vertices). -/
lemma no_book_1color (n : ℕ) : ¬ HasMonoBookK (n + 1) 1 (fun _ _ => 0) 0 n := by
  rintro ⟨u, v, g, huv, _, hginj, hpg⟩
  let S : Finset (Fin (n + 1)) := ((Finset.univ : Finset (Fin (n + 1))).erase u).erase v
  have hsub : Finset.univ.image g ⊆ S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨(hpg i).2.1, (hpg i).1, Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj, Finset.card_fin] at hc
  have hv_mem : v ∈ (Finset.univ : Finset (Fin (n + 1))).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  have hS : S.card = n - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  omega

/-- **All-`k` Chung Exponential Book Ramsey Tower, `∀ k ≥ 2, ∀ n ≥ 1`.**
    `R_k(B_n) ≥ chungF (k - 1) * (n + 1) + 1` (exponential `3.1038^k * n` for all `k ≥ 2`, all `n ≥ 1`). -/
private lemma book_ramsey_all_k_chung (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (chungF (k - 1) * (n + 1)) → Fin (chungF (k - 1) * (n + 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoBookK _ k col c n := by
  obtain ⟨c1, hs1, htf1⟩ := chung_tf_tower (k - 1) (by omega)
  obtain ⟨col, hsym, hnb⟩ := book_ramsey_product (chungF (k - 1)) (n + 1) (k - 1) 1 n (by omega) hn
    c1 hs1 htf1 (fun _ _ => 0) (fun _ _ => rfl) (fun c => by fin_cases c; exact no_book_1color n)
  refine ⟨fun u v => ⟨(col u v).1, by omega⟩, fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym u v)),
    fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  apply hnb ⟨c.1, by omega⟩
  exact ⟨u, v, g, huv, Fin.ext (by simpa using congrArg Fin.val hcuv), hginj, fun i =>
    ⟨(hpg i).1, (hpg i).2.1, Fin.ext (by simpa using congrArg Fin.val (hpg i).2.2.1), Fin.ext (by simpa using congrArg Fin.val (hpg i).2.2.2)⟩⟩

/-- **All-`k` Paley–Chung Boosted Book Ramsey Tower, `∀ k ≥ 3`.**
    Given any 2-color `B_n`-free `K_L` (e.g., Paley `P(4n+1)` with `L = 4n+1` for prime `4n+1`),
    `R_k(B_n) ≥ chungF (k - 2) * L + 1` -/
private lemma book_ramsey_all_k_of_2color (k n L : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) (hL : 0 < L)
    (c2 : Fin L → Fin L → Fin 2) (hs2 : IsSymmK L 2 c2) (hnb2 : ∀ c : Fin 2, ¬ HasMonoBookK L 2 c2 c n) :
    ∃ col : Fin (chungF (k - 2) * L) → Fin (chungF (k - 2) * L) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoBookK _ k col c n := by
  obtain ⟨c1, hs1, htf1⟩ := chung_tf_tower (k - 2) (by omega)
  obtain ⟨col, hsym, hnb⟩ := book_ramsey_product (chungF (k - 2)) L (k - 2) 2 n hL hn c1 hs1 htf1 c2 hs2 hnb2
  refine ⟨fun u v => ⟨(col u v).1, by omega⟩, fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym u v)),
    fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  apply hnb ⟨c.1, by omega⟩
  exact ⟨u, v, g, huv, Fin.ext (by simpa using congrArg Fin.val hcuv), hginj, fun i =>
    ⟨(hpg i).1, (hpg i).2.1, Fin.ext (by simpa using congrArg Fin.val (hpg i).2.2.1), Fin.ext (by simpa using congrArg Fin.val (hpg i).2.2.2)⟩⟩


/-! ### Regular Hadamard `H_4^{⊗r}` ⊗ Paley `P(q)` Kronecker & all-`n` Book Ramsey Tower -/

private def H4 (a b : Fin 4) : ℤ := if a = b then 1 else -1

private lemma H4_symm (a b : Fin 4) : H4 a b = H4 b a := by
  unfold H4; by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := fun e => h e.symm; simp [h, h']

private lemma H4_rowsum (a : Fin 4) : ∑ b : Fin 4, H4 a b = -2 := by fin_cases a <;> decide
private lemma H4_orth (a b : Fin 4) : ∑ c : Fin 4, H4 a c * H4 b c = if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private def H4vec (r : ℕ) (x y : Fin r → Fin 4) : ℤ := ∏ i : Fin r, H4 (x i) (y i)

private lemma H4vec_symm (r : ℕ) (x y : Fin r → Fin 4) : H4vec r x y = H4vec r y x :=
  Finset.prod_congr rfl (fun i _ => H4_symm (x i) (y i))

private lemma H4vec_diag (r : ℕ) (x : Fin r → Fin 4) : H4vec r x x = 1 := by unfold H4vec H4; simp

private lemma H4vec_val (r : ℕ) (x y : Fin r → Fin 4) : H4vec r x y = 1 ∨ H4vec r x y = -1 := by
  have hsq : H4vec r x y * H4vec r x y = 1 := by
    unfold H4vec; rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro i _; unfold H4; split_ifs <;> norm_num
  have : (H4vec r x y - 1) * (H4vec r x y + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> omega

private lemma H4vec_rowsum (r : ℕ) (x : Fin r → Fin 4) :
    ∑ y : Fin r → Fin 4, H4vec r x y = (-2 : ℤ) ^ r := by
  unfold H4vec; rw [← Fintype.prod_sum]; simp [H4_rowsum]

private lemma H4vec_orth (r : ℕ) (x y : Fin r → Fin 4) :
    ∑ z : Fin r → Fin 4, H4vec r x z * H4vec r y z = if x = y then (4 : ℤ) ^ r else 0 := by
  unfold H4vec
  have hmul : ∀ z : Fin r → Fin 4, (∏ i, H4 (x i) (z i)) * (∏ i, H4 (y i) (z i)) =
      ∏ i, (H4 (x i) (z i) * H4 (y i) (z i)) := fun z => (Finset.prod_mul_distrib).symm
  have h1 : ∑ z : Fin r → Fin 4, ∏ i : Fin r, (H4 (x i) (z i) * H4 (y i) (z i)) =
      ∏ i : Fin r, ∑ c : Fin 4, H4 (x i) c * H4 (y i) c :=
    (Fintype.prod_sum (fun i c => H4 (x i) c * H4 (y i) c)).symm
  rw [Finset.sum_congr rfl (fun z _ => hmul z), h1]
  simp_rw [H4_orth]
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin r, x i ≠ y i := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])


/-! ## Part 2: Finite-Field Quadratic Character & Exact Paley `P(F)` Book Theorem -/

private lemma field_mul_isSquare_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hsx : ¬ IsSquare x) (hsy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy))
  have ha_odd : a % 2 ≠ 0 := by
    intro h0; apply hsx; refine ⟨((g ^ (a / 2) : Fˣ) : F), ?_⟩
    have hu : (g ^ (a / 2) : Fˣ) * (g ^ (a / 2) : Fˣ) = Units.mk0 x hx := by
      rw [← zpow_add, show a / 2 + a / 2 = a by omega, ha]
    exact (congrArg Units.val hu).symm
  have hb_odd : b % 2 ≠ 0 := by
    intro h0; apply hsy; refine ⟨((g ^ (b / 2) : Fˣ) : F), ?_⟩
    have hu : (g ^ (b / 2) : Fˣ) * (g ^ (b / 2) : Fˣ) = Units.mk0 y hy := by
      rw [← zpow_add, show b / 2 + b / 2 = b by omega, hb]
    exact (congrArg Units.val hu).symm
  refine ⟨((g ^ ((a + b) / 2) : Fˣ) : F), ?_⟩
  have hu : (g ^ ((a + b) / 2) : Fˣ) * (g ^ ((a + b) / 2) : Fˣ) = Units.mk0 x hx * Units.mk0 y hy := by
    rw [← zpow_add, show (a + b) / 2 + (a + b) / 2 = a + b by omega, zpow_add, ha, hb]
  exact (congrArg Units.val hu).symm

open Classical in
private noncomputable def fieldChi {F : Type*} [Field F] (x : F) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

private lemma fieldChi_mul {F : Type*} [Field F] [Fintype F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    fieldChi (x * y) = fieldChi x * fieldChi y := by
  classical
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold fieldChi; simp only [hx, hy, hxy, ↓reduceIte]
  by_cases hsx : IsSquare x <;> by_cases hsy : IsSquare y
  · simp only [hsx, hsy, hsx.mul hsy, ↓reduceIte, mul_one]
  · have hns : ¬ IsSquare (x * y) := by
      rintro ⟨r, hr⟩; rcases hsx with ⟨u, hu⟩
      have hu0 : u ≠ 0 := fun h => hx (by rw [hu, h, zero_mul])
      apply hsy; refine ⟨r * u⁻¹, ?_⟩
      have huinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
      have h1 : (u * u) * y = r * r := by rw [← hu]; exact hr
      have h2 : (r * u⁻¹) * (r * u⁻¹) = (r * r) * (u⁻¹ * u⁻¹) := by ring
      rw [h2, ← h1]; linear_combination -y * (u * u⁻¹ + 1) * huinv
    simp only [hsx, hsy, hns, ↓reduceIte, mul_neg, mul_one]
  · have hns : ¬ IsSquare (x * y) := by
      rintro ⟨r, hr⟩; rcases hsy with ⟨u, hu⟩
      have hu0 : u ≠ 0 := fun h => hy (by rw [hu, h, zero_mul])
      apply hsx; refine ⟨r * u⁻¹, ?_⟩
      have huinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
      have h1 : x * (u * u) = r * r := by rw [← hu]; exact hr
      have h2 : (r * u⁻¹) * (r * u⁻¹) = (r * r) * (u⁻¹ * u⁻¹) := by ring
      rw [h2, ← h1]; linear_combination -x * (u * u⁻¹ + 1) * huinv
    simp only [hsx, hsy, hns, ↓reduceIte, neg_mul, one_mul]
  · simp only [hsx, hsy, field_mul_isSquare_of_not_isSquare hx hy hsx hsy, ↓reduceIte, mul_neg, neg_neg, mul_one]

private lemma finfield_exists_sq_eq_neg_one {F : Type*} [Field F] [Fintype F]
    (h4 : Fintype.card F % 4 = 1) : ∃ ii : F, -1 = ii * ii := by
  classical
  have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units] at h1; exact h1
  set k := Fintype.card F / 4
  have hk_pos : 1 ≤ k := by omega
  let a : Fˣ := g ^ (2 * k)
  let ii : F := ((g ^ k : Fˣ) : F)
  have ha_sq : (a : F) ^ 2 = 1 := by
    have hu : a ^ 2 = 1 := by
      dsimp only [a]; rw [← pow_mul, show 2 * k * 2 = orderOf g by omega, pow_orderOf_eq_one]
    rw [← Units.val_pow_eq_pow_val, hu]; rfl
  have ha_ne : (a : F) ≠ 1 := by
    intro h1; have hdvd : orderOf g ∣ 2 * k := orderOf_dvd_of_pow_eq_one (Units.ext h1)
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have ha_neg : (a : F) = -1 := by
    rcases sq_eq_one_iff.mp ha_sq with h1 | h2
    · exact absurd h1 ha_ne
    · exact h2
  refine ⟨ii, ?_⟩
  rw [← ha_neg]; dsimp only [ii, a]
  exact congrArg Units.val (show g ^ (2 * k) = g ^ k * g ^ k by rw [← pow_add, show k + k = 2 * k by omega])

private lemma fieldChi_sum_zero {F : Type*} [Field F] [Fintype F]
    (h4 : Fintype.card F % 4 = 1) : ∑ x : F, fieldChi x = 0 := by
  classical
  have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units] at h1; exact h1
  have hg_nsq : ¬ IsSquare (g : F) := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h => by rw [h, zero_mul] at hr; exact g.ne_zero hr
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 r hr0))
    have hpow : g ^ (2 * m) = g := by
      rw [mul_comm, zpow_mul, hm]; apply Units.ext; simpa [zpow_two, sq] using hr.symm
    have hunit : g ^ (2 * m - 1) = 1 := by
      calc g ^ (2 * m - 1) = g ^ (2 * m) * g⁻¹ := by rw [zpow_sub_one]
        _ = g * g⁻¹ := by rw [hpow]
        _ = 1 := mul_inv_cancel g
    have hdvd : (orderOf g : ℤ) ∣ (2 * m - 1) := orderOf_dvd_iff_zpow_eq_one.mpr hunit
    rw [hord] at hdvd; rcases hdvd with ⟨k, hk⟩
    have hq_even : ((Fintype.card F - 1 : ℕ) : ℤ) = 2 * ((2 * (Fintype.card F / 4) : ℕ) : ℤ) := by
      have : Fintype.card F - 1 = 2 * (2 * (Fintype.card F / 4)) := by omega
      exact_mod_cast this
    rw [hq_even] at hk
    have h2z : 2 * (((2 * (Fintype.card F / 4) : ℕ) : ℤ) * k) = 2 * m - 1 := by linarith
    omega
  have hchi_g : fieldChi (g : F) = -1 := by unfold fieldChi; simp only [g.ne_zero, hg_nsq, ↓reduceIte]
  have hsum_eq : ∑ x : F, fieldChi ((g : F) * x) = ∑ x : F, fieldChi x := by
    refine Finset.sum_bij (fun x _ => (g : F) * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel₀ g.ne_zero h) ?_ (fun _ _ => rfl)
    intro y _; refine ⟨((g⁻¹ : Fˣ) : F) * y, Finset.mem_univ _, ?_⟩
    rw [← mul_assoc, show (g : F) * ((g⁻¹ : Fˣ) : F) = 1 from Units.mul_inv g, one_mul]
  have hsum_neg : ∑ x : F, fieldChi ((g : F) * x) = - ∑ x : F, fieldChi x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x = 0
    · subst hx; simp [fieldChi]
    · rw [fieldChi_mul g.ne_zero hx, hchi_g, neg_one_mul]
  omega

private lemma fieldChi_dot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h4 : Fintype.card F % 4 = 1) {a b : F} (hab : a ≠ b) :
    ∑ c ∈ (Finset.univ.erase a).erase b, fieldChi (a - c) * fieldChi (b - c) = -1 := by
  classical
  let S01 : Finset F := (Finset.univ.erase 0).erase 1
  let phi : F → F := fun c => (b - c) * (a - c)⁻¹
  have hbij : ∑ c ∈ (Finset.univ.erase a).erase b, fieldChi (a - c) * fieldChi (b - c) = ∑ u ∈ S01, fieldChi u := by
    refine Finset.sum_bij (fun c _ => phi c) ?_ ?_ ?_ ?_
    · intro c hc
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hda : a - c ≠ 0 := sub_ne_zero.mpr hca.symm
      have hdb : b - c ≠ 0 := sub_ne_zero.mpr hcb.symm
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, mul_ne_zero hdb (inv_ne_zero hda), Finset.mem_univ _⟩
      intro h1
      have h2 : b - c = a - c := by
        have := congrArg (· * (a - c)) h1; simpa [phi, mul_assoc, inv_mul_cancel₀ hda] using this
      exact hab (sub_left_inj.mp h2.symm)
    · intro c1 hc1 c2 hc2 h12
      have hca1 : c1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc1).2).1
      have hca2 : c2 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).1
      have hda1 : a - c1 ≠ 0 := sub_ne_zero.mpr hca1.symm
      have hda2 : a - c2 ≠ 0 := sub_ne_zero.mpr hca2.symm
      have hdab : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hphi1 : phi c1 - 1 = (b - a) * (a - c1)⁻¹ := by dsimp only [phi]; have := mul_inv_cancel₀ hda1; linear_combination this
      have hphi2 : phi c2 - 1 = (b - a) * (a - c2)⁻¹ := by dsimp only [phi]; have := mul_inv_cancel₀ hda2; linear_combination this
      have heq : (b - a) * (a - c1)⁻¹ = (b - a) * (a - c2)⁻¹ := by rw [← hphi1, ← hphi2, h12]
      exact sub_right_inj.mp (inv_injective (mul_left_cancel₀ hdab heq))
    · intro u hu
      have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
      have hdab : a - b ≠ 0 := sub_ne_zero.mpr hab
      let c : F := a - (a - b) * (1 - u)⁻¹
      have hca : c ≠ a := fun h => mul_ne_zero hdab (inv_ne_zero h1u) (by linear_combination -h)
      have hcb : c ≠ b := by
        intro h; have h2 : (a - b) * (1 - (1 - u)⁻¹) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2 with h3 | h4'
        · exact hdab h3
        · have : 1 - u = 1 := inv_eq_one.mp (by linear_combination -h4')
          exact hu0 (by linear_combination -this)
      refine ⟨c, Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩⟩, ?_⟩
      dsimp only [phi, c]
      have hda : a - (a - (a - b) * (1 - u)⁻¹) = (a - b) * (1 - u)⁻¹ := by ring
      have hdb : b - (a - (a - b) * (1 - u)⁻¹) = (a - b) * ((1 - u)⁻¹ - 1) := by ring
      rw [hda, hdb, mul_inv, inv_inv]
      have hinvab : (a - b) * (a - b)⁻¹ = 1 := mul_inv_cancel₀ hdab
      have hinv1u : (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ h1u
      calc (a - b) * ((1 - u)⁻¹ - 1) * ((a - b)⁻¹ * (1 - u))
          = ((a - b) * (a - b)⁻¹) * ((1 - u)⁻¹ * (1 - u) - (1 - u)) := by ring
        _ = 1 * (1 - (1 - u)) := by rw [hinvab, hinv1u]
        _ = u := by ring
    · intro c hc
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hda : a - c ≠ 0 := sub_ne_zero.mpr hca.symm
      have hdb : b - c ≠ 0 := sub_ne_zero.mpr hcb.symm
      have hinv : fieldChi (a - c)⁻¹ = fieldChi (a - c) := by
        have h1 := fieldChi_mul hda (inv_ne_zero hda); rw [mul_inv_cancel₀ hda] at h1
        have hc1 : fieldChi (1 : F) = 1 := by unfold fieldChi; simp [IsSquare.one]
        rw [hc1] at h1
        have hcv : fieldChi (a - c) = 1 ∨ fieldChi (a - c) = -1 := by
          unfold fieldChi; simp only [hda, ↓reduceIte]; split_ifs <;> simp
        rcases hcv with h | h <;> rw [h] at h1 ⊢ <;> omega
      dsimp only [phi]; rw [fieldChi_mul hdb (inv_ne_zero hda), hinv, mul_comm]
  rw [hbij]
  have htot := fieldChi_sum_zero (F := F) h4
  have h1 := (Finset.add_sum_erase Finset.univ (fieldChi (F := F)) (Finset.mem_univ (0 : F))).symm
  have h1m : (1 : F) ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have h2 := (Finset.add_sum_erase (Finset.univ.erase 0) (fieldChi (F := F)) h1m).symm
  have hc0 : fieldChi (0 : F) = 0 := by simp [fieldChi]
  have hc1 : fieldChi (1 : F) = 1 := by unfold fieldChi; simp [IsSquare.one]
  rw [h1, h2, hc0, hc1] at htot; dsimp only [S01]; omega

private lemma paley_pm1_props_finfield {F : Type*} [Field F] [Fintype F]
    (h4 : Fintype.card F % 4 = 1) :
    ∃ A : F → F → ℤ,
      (∀ a b, A a b = 1 ∨ A a b = -1) ∧
      (∀ a b, A a b = A b a) ∧
      (∀ a, A a a = 1) ∧
      (∀ a, ∑ b : F, A a b = 1) ∧
      (∀ a b, a ≠ b → ∑ c : F, A a c * A b c = 2 * A a b - 1) := by
  classical
  obtain ⟨ii, hii⟩ := finfield_exists_sq_eq_neg_one (F := F) h4
  let A : F → F → ℤ := fun a b => if a = b then 1 else fieldChi (a - b)
  have hval : ∀ a b, A a b = 1 ∨ A a b = -1 := fun a b => by
    dsimp only [A, fieldChi]
    by_cases h : a = b
    · simp [h]
    · have hd : a - b ≠ 0 := sub_ne_zero.mpr h
      simp only [h, hd, ↓reduceIte]; split_ifs <;> simp
  have hdiag : ∀ a, A a a = 1 := fun a => by dsimp only [A]; simp
  have hsym : ∀ a b, A a b = A b a := fun a b => by
    dsimp only [A]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h; have hd : a - b ≠ 0 := sub_ne_zero.mpr h
      have hchi_neg : fieldChi (-1 : F) = 1 := by
        unfold fieldChi; have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        simp only [hn1, ↓reduceIte, show IsSquare (-1 : F) from ⟨ii, hii⟩, ↓reduceIte]
      simp only [h, h', ↓reduceIte]
      rw [show b - a = (-1 : F) * (a - b) by ring, fieldChi_mul (neg_ne_zero.mpr one_ne_zero) hd, hchi_neg, one_mul]
  have hrow : ∀ a : F, ∑ b : F, A a b = 1 := by
    intro a
    have hsplit : ∑ b : F, A a b = 1 + ∑ b ∈ Finset.univ.erase a, fieldChi (a - b) := by
      rw [← Finset.add_sum_erase Finset.univ (fun b => A a b) (Finset.mem_univ a), hdiag]
      congr 1; refine Finset.sum_congr rfl (fun b hb => ?_)
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1; dsimp only [A]; simp [hba.symm]
    have hsum0 : ∑ b ∈ Finset.univ.erase a, fieldChi (a - b) = 0 := by
      have hbij : ∑ b : F, fieldChi (a - b) = ∑ x : F, fieldChi x :=
        Finset.sum_bij (fun b _ => a - b) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => sub_right_inj.mp h) (fun x _ => ⟨a - x, Finset.mem_univ _, by ring⟩) (fun _ _ => rfl)
      have htot := hbij.trans (fieldChi_sum_zero (F := F) h4)
      rw [← Finset.add_sum_erase Finset.univ (fun b => fieldChi (a - b)) (Finset.mem_univ a)] at htot
      have hz : fieldChi (a - a) = 0 := by simp [fieldChi]
      rw [hz, zero_add] at htot; exact htot
    omega
  have hdot : ∀ a b : F, a ≠ b → ∑ c : F, A a c * A b c = 2 * A a b - 1 := by
    intro a b hab
    have h1 := (Finset.add_sum_erase Finset.univ (fun c => A a c * A b c) (Finset.mem_univ a)).symm
    have hbm : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase a) (fun c => A a c * A b c) hbm).symm
    rw [h1, h2, hdiag a, hdiag b, hsym b a, one_mul, mul_one]
    have hcongr : ∑ c ∈ (Finset.univ.erase a).erase b, A a c * A b c =
        ∑ c ∈ (Finset.univ.erase a).erase b, fieldChi (a - c) * fieldChi (b - c) := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      dsimp only [A]; simp [hca.symm, hcb.symm]
    rw [hcongr, fieldChi_dot (F := F) h4 hab]; ring
  exact ⟨A, hval, hsym, hdiag, hrow, hdot⟩

/-- **Finite-Field Paley Book Theorem.**
    For every finite field `F` of order `q ≡ 1 (mod 4)` (prime or prime power) and every `n`
    with `q ≤ 4 * n + 1`, the Paley coloring on `F` is symmetric and `B_n`-free.
    Exact common-neighborhood identity: `4 * |N_c(u, v)| = q - 5 ≤ 4*(n - 1)` for both colors. -/
private lemma paley_book_free_finfield {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (h4 : Fintype.card F % 4 = 1) (hle : Fintype.card F ≤ 4 * n + 1) :
    ∃ col : F → F → Fin 2,
      (∀ u v, col u v = col v u) ∧
      ∀ c : Fin 2, ¬ (∃ (u v : F) (g : Fin n → F),
        u ≠ v ∧ col u v = c ∧ Function.Injective g ∧
        ∀ i : Fin n, g i ≠ u ∧ g i ≠ v ∧ col u (g i) = c ∧ col v (g i) = c) := by
  classical
  obtain ⟨A, hAval, hAsym, hAdiag, hArow, hAdot⟩ := paley_pm1_props_finfield (F := F) h4
  let col : F → F → Fin 2 := fun u v => if A u v = 1 then 0 else 1
  refine ⟨col, fun u v => by dsimp only [col]; rw [hAsym], fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  let s : ℤ := A u v
  have hs_val : s = 1 ∨ s = -1 := hAval u v
  have hcol_s : ∀ x y, col x y = c → A x y = s := by
    intro x y hxy
    have h1 : (if A x y = 1 then (0 : Fin 2) else 1) = (if A u v = 1 then 0 else 1) := hxy.trans hcuv.symm
    rcases hAval x y with hx | hx <;> rcases hs_val with hu | hu
    · rw [hx, hu]
    · simp only [hx, hu, s] at h1; exact absurd h1 (by decide)
    · simp only [hx, hu, s] at h1; exact absurd h1 (by decide)
    · rw [hx, hu]
  let Wset : Finset F := (Finset.univ.erase u).erase v
  let cnSet : Finset F := Wset.filter (fun w => A u w = s ∧ A v w = s)
  have h4cn : 4 * (cnSet.card : ℤ) = ∑ w ∈ Wset, (1 + s * A u w) * (1 + s * A v w) := by
    have hterm : ∀ w ∈ Wset, (1 + s * A u w) * (1 + s * A v w) =
        if (A u w = s ∧ A v w = s) then (4 : ℤ) else 0 := by
      intro w _
      rcases hs_val with hs | hs <;> rcases hAval u w with hu | hu <;> rcases hAval v w with hv | hv <;>
        rw [hs, hu, hv] <;> decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  have hfull : ∑ w : F, (1 + s * A u w) * (1 + s * A v w) =
      (1 + s * A u u) * (1 + s * A v u) + (1 + s * A u v) * (1 + s * A v v) +
      ∑ w ∈ Wset, (1 + s * A u w) * (1 + s * A v w) := by
    have h1 := (Finset.add_sum_erase Finset.univ (fun w => (1 + s * A u w) * (1 + s * A v w)) (Finset.mem_univ u)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase u) (fun w => (1 + s * A u w) * (1 + s * A v w)) hv_mem).symm
    rw [h1, h2]; ring
  have hdiag_uv : (1 + s * A u u) * (1 + s * A v u) + (1 + s * A u v) * (1 + s * A v v) = 4 * (1 + s) := by
    rw [hAdiag u, hAdiag v, hAsym v u]
    change (1 + s * 1) * (1 + s * s) + (1 + s * s) * (1 + s * 1) = 4 * (1 + s)
    rcases hs_val with hs | hs <;> rw [hs] <;> norm_num
  have hexpand : ∑ w : F, (1 + s * A u w) * (1 + s * A v w) =
      (Fintype.card F : ℤ) + 2 * s + (2 * s - 1) := by
    have hsq : s * s = 1 := by rcases hs_val with hs | hs <;> rw [hs] <;> norm_num
    have hpt : ∀ w : F, (1 + s * A u w) * (1 + s * A v w) = 1 + s * A u w + s * A v w + A u w * A v w := by
      intro w; linear_combination A u w * A v w * hsq
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
             nsmul_eq_mul, mul_one, hArow u, hArow v, hAdot u v huv]
    change (Fintype.card F : ℤ) + s * 1 + s * 1 + (2 * s - 1) = _; ring
  have h4cn_eq : 4 * (cnSet.card : ℤ) = (Fintype.card F : ℤ) - 5 := by linarith
  have himg : Finset.univ.image g ⊆ cnSet := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hgu, hgv, h1, h2⟩ := hpg i
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_erase.mpr ⟨hgv, Finset.mem_erase.mpr ⟨hgu, Finset.mem_univ _⟩⟩,
           hcol_s u (g i) h1, hcol_s v (g i) h2⟩
  have hncard : n ≤ cnSet.card := by
    have hle' := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hle'
  have hle_int : (Fintype.card F : ℤ) ≤ 4 * (n : ℤ) + 1 := by exact_mod_cast hle
  omega

/-- **Prime-Power Paley `P(p^r)` Book-Free Coloring on `Fin (p^r)`.**
    For every prime `p`, every exponent `r ≠ 0` with `p^r ≡ 1 (mod 4)`, and every `n` with
    `p^r ≤ 4 * n + 1`, there exists a symmetric `B_n`-free 2-coloring of `K_{p^r}`.
    In particular, covers all non-prime prime powers `q = 9, 25, 49, 81, 121, 169, ...`. -/
private lemma paley_book_free_prime_power (p r n : ℕ) (hp : Nat.Prime p) (hr : r ≠ 0)
    (h4 : p ^ r % 4 = 1) (hle : p ^ r ≤ 4 * n + 1) :
    ∃ col : Fin (p ^ r) → Fin (p ^ r) → Fin 2,
      IsSymmK (p ^ r) 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK (p ^ r) 2 col c n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p r hr
  obtain ⟨cF, hsymF, hnbF⟩ := paley_book_free_finfield (F := GaloisField p r) n (by rw [hcard]; exact h4) (by rw [hcard]; exact hle)
  let eqv : Fin (p ^ r) ≃ GaloisField p r := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun u v => cF (eqv u) (eqv v), fun u v => hsymF (eqv u) (eqv v),
          fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  apply hnbF c
  refine ⟨eqv u, eqv v, fun i => eqv (g i), fun e => huv (eqv.injective e), hcuv,
          fun i j e => hginj (eqv.injective e), fun i => ?_⟩
  obtain ⟨a1, a2, b1, b2⟩ := hpg i
  exact ⟨fun e => a1 (eqv.injective e), fun e => a2 (eqv.injective e), b1, b2⟩

/-! ## Part 3: Regular Hadamard ⊗ Paley Kronecker (`n ≥ 65`) + 19 Prime Powers (`1 ≤ n ≤ 64`) = all `n ≥ 1`. -/

private lemma hadamard_paley_book_free_prime (q r n : ℕ) (hq : Nat.Prime q) (hq4 : q % 4 = 1)
    (hbound : (q + 3) * 4 ^ r ≤ 4 * n) :
    ∃ col : Fin (q * 4 ^ r) → Fin (q * 4 ^ r) → Fin 2,
      IsSymmK (q * 4 ^ r) 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK (q * 4 ^ r) 2 col c n := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hcardZ : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨A, hAval, hAsym, hAdiag, hArow, hAdotEq⟩ := paley_pm1_props_finfield (F := ZMod q) (by rw [hcardZ]; exact hq4)
  have hAdot : ∀ a b : ZMod q, a ≠ b → ∑ c : ZMod q, A a c * A b c ≤ 1 := by
    intro a b hab; rw [hAdotEq a b hab]; rcases hAval a b with h | h <;> rw [h] <;> omega
  have hcard : Fintype.card ((Fin r → Fin 4) × ZMod q) = q * 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, mul_comm]
  let eqv : Fin (q * 4 ^ r) ≃ (Fin r → Fin 4) × ZMod q := (Fintype.equivFinOfCardEq hcard).symm
  let M : Fin (q * 4 ^ r) → Fin (q * 4 ^ r) → ℤ := fun u v =>
    H4vec r (eqv u).1 (eqv v).1 * A (eqv u).2 (eqv v).2
  have hMval : ∀ u v, M u v = 1 ∨ M u v = -1 := fun u v => by
    rcases H4vec_val r (eqv u).1 (eqv v).1 with h1 | h1 <;>
      rcases hAval (eqv u).2 (eqv v).2 with h2 | h2 <;> simp [M, h1, h2]
  have hMsym : ∀ u v, M u v = M v u := fun u v => by dsimp only [M]; rw [H4vec_symm, hAsym]
  have hMdiag : ∀ u, M u u = 1 := fun u => by dsimp only [M]; rw [H4vec_diag, hAdiag, one_mul]
  have hMrow : ∀ u, ∑ w : Fin (q * 4 ^ r), M u w = (-2 : ℤ) ^ r := by
    intro u
    rw [Equiv.sum_comp eqv (fun p : (Fin r → Fin 4) × ZMod q => H4vec r (eqv u).1 p.1 * A (eqv u).2 p.2)]
    rw [Fintype.sum_prod_type]; dsimp only
    rw [← Finset.sum_mul_sum, H4vec_rowsum, hArow, mul_one]
  have hMdot : ∀ u v, u ≠ v → ∑ w : Fin (q * 4 ^ r), M u w * M v w ≤ (4 : ℤ) ^ r := by
    intro u v huv
    have hmul : ∀ w, M u w * M v w =
        (H4vec r (eqv u).1 (eqv w).1 * H4vec r (eqv v).1 (eqv w).1) *
        (A (eqv u).2 (eqv w).2 * A (eqv v).2 (eqv w).2) := fun w => by dsimp only [M]; ring
    simp_rw [hmul]
    rw [Equiv.sum_comp eqv (fun p : (Fin r → Fin 4) × ZMod q =>
      (H4vec r (eqv u).1 p.1 * H4vec r (eqv v).1 p.1) * (A (eqv u).2 p.2 * A (eqv v).2 p.2))]
    rw [Fintype.sum_prod_type]; dsimp only
    rw [← Finset.sum_mul_sum, H4vec_orth]
    by_cases h1 : (eqv u).1 = (eqv v).1
    · simp only [h1, ↓reduceIte]
      have h2 : (eqv u).2 ≠ (eqv v).2 := fun heq => huv (eqv.injective (Prod.ext h1 heq))
      have hd := hAdot (eqv u).2 (eqv v).2 h2
      have h4nn : (0 : ℤ) ≤ (4 : ℤ) ^ r := by positivity
      nlinarith
    · simp only [h1, ↓reduceIte, zero_mul]; positivity
  let col : Fin (q * 4 ^ r) → Fin (q * 4 ^ r) → Fin 2 := fun u v => if M u v = 1 then 0 else 1
  refine ⟨col, fun u v => by dsimp only [col]; rw [hMsym], fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  let s : ℤ := M u v
  have hs_val : s = 1 ∨ s = -1 := hMval u v
  have hcol_s : ∀ x y, col x y = c → M x y = s := by
    intro x y hxy
    have h1 : (if M x y = 1 then (0 : Fin 2) else 1) = (if M u v = 1 then 0 else 1) := hxy.trans hcuv.symm
    rcases hMval x y with hx | hx <;> rcases hs_val with hu | hu
    · rw [hx, hu]
    · simp only [hx, hu, s] at h1; exact absurd h1 (by decide)
    · simp only [hx, hu, s] at h1; exact absurd h1 (by decide)
    · rw [hx, hu]
  let Wset := (Finset.univ.erase u).erase v
  let cnSet := Wset.filter (fun w => M u w = s ∧ M v w = s)
  have h4cn : 4 * (cnSet.card : ℤ) = ∑ w ∈ Wset, (1 + s * M u w) * (1 + s * M v w) := by
    have hterm : ∀ w ∈ Wset, (1 + s * M u w) * (1 + s * M v w) =
        if (M u w = s ∧ M v w = s) then (4 : ℤ) else 0 := by
      intro w _
      rcases hs_val with hs | hs <;> rcases hMval u w with hu | hu <;> rcases hMval v w with hv | hv <;>
        rw [hs, hu, hv] <;> decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  have hfull : ∑ w : Fin (q * 4 ^ r), (1 + s * M u w) * (1 + s * M v w) =
      (1 + s * M u u) * (1 + s * M v u) + (1 + s * M u v) * (1 + s * M v v) +
      ∑ w ∈ Wset, (1 + s * M u w) * (1 + s * M v w) := by
    have h1 := (Finset.add_sum_erase Finset.univ (fun w => (1 + s * M u w) * (1 + s * M v w)) (Finset.mem_univ u)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase u) (fun w => (1 + s * M u w) * (1 + s * M v w)) hv_mem).symm
    rw [h1, h2]; ring
  have hdiag_uv : (1 + s * M u u) * (1 + s * M v u) + (1 + s * M u v) * (1 + s * M v v) = 4 * (1 + s) := by
    rw [hMdiag u, hMdiag v, hMsym v u]
    change (1 + s * 1) * (1 + s * s) + (1 + s * s) * (1 + s * 1) = 4 * (1 + s)
    rcases hs_val with hs | hs <;> rw [hs] <;> norm_num
  have hexpand : ∑ w : Fin (q * 4 ^ r), (1 + s * M u w) * (1 + s * M v w) =
      (q * 4 ^ r : ℤ) + 2 * s * (-2 : ℤ) ^ r + ∑ w : Fin (q * 4 ^ r), M u w * M v w := by
    have hsq : s * s = 1 := by rcases hs_val with hs | hs <;> rw [hs] <;> norm_num
    have hpt : ∀ w, (1 + s * M u w) * (1 + s * M v w) = 1 + s * M u w + s * M v w + M u w * M v w := by
      intro w; linear_combination M u w * M v w * hsq
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
             Fintype.card_fin, nsmul_eq_mul, mul_one, hMrow u, hMrow v]
    push_cast; ring
  have hdot_le := hMdot u v huv
  have hpow_bnd : 2 * s * (-2 : ℤ) ^ r - 4 * (1 + s) ≤ 2 * (4 : ℤ) ^ r - 4 := by
    have habs : s * (-2 : ℤ) ^ r ≤ (2 : ℤ) ^ r := by
      have h1 : |(-2 : ℤ) ^ r| = (2 : ℤ) ^ r := by rw [abs_pow]; norm_num
      have h2 : -((2 : ℤ) ^ r) ≤ (-2 : ℤ) ^ r ∧ (-2 : ℤ) ^ r ≤ (2 : ℤ) ^ r := abs_le.mp (le_of_eq h1)
      rcases hs_val with hs | hs <;> rw [hs] <;> linarith
    rcases r with _ | r'
    · rcases hs_val with hs | hs <;> rw [hs] <;> norm_num
    · rcases r' with _ | r''
      · rcases hs_val with hs | hs <;> rw [hs] <;> norm_num
      · have hge2 : (2 : ℤ) ^ (r'' + 2) + 2 ≤ (4 : ℤ) ^ (r'' + 2) := by
          clear * -
          induction r'' with
          | zero => norm_num
          | succ k ih =>
            have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (k + 2) := by positivity
            have : (2 : ℤ) ^ (k + 3) = 2 * (2 : ℤ) ^ (k + 2) := by ring
            have : (4 : ℤ) ^ (k + 3) = 4 * (4 : ℤ) ^ (k + 2) := by ring
            linarith
        rcases hs_val with hs | hs <;> rw [hs] at habs ⊢ <;> linarith
  have h4cn_le : 4 * (cnSet.card : ℤ) ≤ ((q + 3) * 4 ^ r : ℤ) - 4 := by
    have hqcast : ((q + 3) * 4 ^ r : ℤ) = (q * 4 ^ r : ℤ) + (4 : ℤ) ^ r + 2 * (4 : ℤ) ^ r := by ring
    linarith
  have himg : Finset.univ.image g ⊆ cnSet := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hgu, hgv, h1, h2⟩ := hpg i
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_erase.mpr ⟨hgv, Finset.mem_erase.mpr ⟨hgu, Finset.mem_univ _⟩⟩,
           hcol_s u (g i) h1, hcol_s v (g i) h2⟩
  have hncard : n ≤ cnSet.card := by
    have hle := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hle
  have hb_int : ((q + 3) * 4 ^ r : ℤ) ≤ 4 * (n : ℤ) := by exact_mod_cast hbound
  omega

private lemma book_free_shrink {L L' K n : ℕ} (h : L' ≤ L)
    (col : Fin L → Fin L → Fin K) (hs : IsSymmK L K col) (hnb : ∀ c, ¬ HasMonoBookK L K col c n) :
    ∃ col' : Fin L' → Fin L' → Fin K, IsSymmK L' K col' ∧ ∀ c, ¬ HasMonoBookK L' K col' c n := by
  let f : Fin L' → Fin L := Fin.castLE h
  refine ⟨fun u v => col (f u) (f v), fun u v => hs (f u) (f v), fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  apply hnb c
  refine ⟨f u, f v, fun i => f (g i), fun e => huv (Fin.castLE_injective h e), hcuv,
          fun i j e => hginj (Fin.castLE_injective h e), fun i => ?_⟩
  obtain ⟨a1, a2, b1, b2⟩ := hpg i
  exact ⟨fun e => a1 (Fin.castLE_injective h e), fun e => a2 (Fin.castLE_injective h e), b1, b2⟩

private lemma exists_pow4_bracket (n : ℕ) (hn : 65 ≤ n) :
    ∃ r : ℕ, 260 * 4 ^ r ≤ 4 * n ∧ 4 * n < 260 * 4 ^ (r + 1) := by
  classical
  have hex : ∃ k : ℕ, 4 * n < 260 * 4 ^ k := by
    refine ⟨4 * n, ?_⟩
    have hlt : 4 * n < 4 ^ (4 * n) := Nat.lt_pow_self (by omega)
    omega
  let k := Nat.find hex
  have hk_lt : 4 * n < 260 * 4 ^ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt; norm_num at hk_lt; omega
  refine ⟨k - 1, ?_, by rwa [show k - 1 + 1 = k by omega]⟩
  have hnot := Nat.find_min hex (show k - 1 < k by omega)
  omega

/-- **All-`n` `∀ n ≥ 1` 2-Color Book Ramsey Theorem.**
    For every positive integer `n ≥ 1`: `R_2(B_n) ≥ (7 * n) / 2 + 1`. -/
private lemma book_ramsey_2color_every_n (n : ℕ) (hn : 1 ≤ n) :
    ∃ col : Fin ((7 * n) / 2) → Fin ((7 * n) / 2) → Fin 2,
      IsSymmK _ 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK _ 2 col c n := by
  by_cases h65 : 65 ≤ n
  · obtain ⟨r, hr_lo, hr_hi⟩ := exists_pow4_bracket n h65
    have hclose : ∀ (q : ℕ), Nat.Prime q → q % 4 = 1 →
        (q + 3) * 4 ^ r ≤ 4 * n → (7 * n) / 2 ≤ q * 4 ^ r →
        ∃ col : Fin ((7 * n) / 2) → Fin ((7 * n) / 2) → Fin 2,
          IsSymmK _ 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK _ 2 col c n := by
      intro q hqp hq4 hb hlen
      obtain ⟨c0, hs0, hnb0⟩ := hadamard_paley_book_free_prime q r n hqp hq4 hb
      exact book_free_shrink hlen c0 hs0 hnb0
    by_cases h1 : 4 * n < 284 * 4 ^ r
    · exact hclose 257 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h2 : 4 * n < 320 * 4 ^ r
    · exact hclose 281 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h3 : 4 * n < 356 * 4 ^ r
    · exact hclose 317 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h4 : 4 * n < 400 * 4 ^ r
    · exact hclose 353 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h5 : 4 * n < 452 * 4 ^ r
    · exact hclose 397 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h6 : 4 * n < 512 * 4 ^ r
    · exact hclose 449 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h7 : 4 * n < 580 * 4 ^ r
    · exact hclose 509 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h8 : 4 * n < 656 * 4 ^ r
    · exact hclose 577 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h9 : 4 * n < 736 * 4 ^ r
    · exact hclose 653 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h10 : 4 * n < 832 * 4 ^ r
    · exact hclose 733 (by norm_num) (by norm_num) (by omega) (by omega)
    by_cases h11 : 4 * n < 944 * 4 ^ r
    · exact hclose 829 (by norm_num) (by norm_num) (by omega) (by omega)
    have hr_hi' : 4 * n < 1040 * 4 ^ r := by
      have : 260 * 4 ^ (r + 1) = 1040 * 4 ^ r := by ring
      omega
    exact hclose 941 (by norm_num) (by norm_num) (by omega) (by omega)
  · have hpp : ∀ (p r : ℕ), Nat.Prime p → r ≠ 0 → p ^ r % 4 = 1 →
        p ^ r ≤ 4 * n + 1 → (7 * n) / 2 ≤ p ^ r →
        ∃ col : Fin ((7 * n) / 2) → Fin ((7 * n) / 2) → Fin 2,
          IsSymmK _ 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK _ 2 col c n := by
      intro p r hp hr h4 hle hlen
      obtain ⟨c0, hs0, hnb0⟩ := paley_book_free_prime_power p r n hp hr h4 hle
      exact book_free_shrink hlen c0 hs0 hnb0
    by_cases s1 : n ≤ 1
    · exact hpp 5 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s2 : n ≤ 2
    · exact hpp 3 2 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s3 : n ≤ 3
    · exact hpp 13 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s4 : n ≤ 5
    · exact hpp 17 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s5 : n ≤ 6
    · exact hpp 5 2 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s6 : n ≤ 8
    · exact hpp 29 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s7 : n ≤ 9
    · exact hpp 37 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s8 : n ≤ 11
    · exact hpp 41 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s9 : n ≤ 14
    · exact hpp 7 2 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s10 : n ≤ 17
    · exact hpp 61 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s11 : n ≤ 21
    · exact hpp 73 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s12 : n ≤ 24
    · exact hpp 89 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s13 : n ≤ 29
    · exact hpp 101 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s14 : n ≤ 33
    · exact hpp 11 2 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s15 : n ≤ 38
    · exact hpp 137 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s16 : n ≤ 44
    · exact hpp 157 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s17 : n ≤ 48
    · exact hpp 181 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    by_cases s18 : n ≤ 56
    · exact hpp 197 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)
    exact hpp 229 1 (by norm_num) (by omega) (by norm_num) (by omega) (by omega)

/-- **All-`k`, all-`n` `∀ k ≥ 3, ∀ n ≥ 1` Book Ramsey Tower.**
    For every `k ≥ 3` and every `n ≥ 1`:
      `R_k(B_n) ≥ chungF (k - 2) * ((7 * n) / 2) + 1`. -/
private lemma book_ramsey_all_k_every_n (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (chungF (k - 2) * ((7 * n) / 2)) → Fin (chungF (k - 2) * ((7 * n) / 2)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoBookK _ k col c n := by
  obtain ⟨c2, hs2, hnb2⟩ := book_ramsey_2color_every_n n hn
  exact book_ramsey_all_k_of_2color k n ((7 * n) / 2) hk hn (by omega) c2 hs2 hnb2


def HasMonoCliqueK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (q : ℕ) : Prop :=
  ∃ s : Fin q → Fin N, Function.Injective s ∧ ∀ i j : Fin q, i ≠ j → col (s i) (s j) = c

def HasMonoGenBookPK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (p n : ℕ) : Prop :=
  ∃ (s : Fin p → Fin N) (g : Fin n → Fin N),
    Function.Injective s ∧ (∀ i j : Fin p, i ≠ j → col (s i) (s j) = c) ∧
    Function.Injective g ∧ ∀ (j : Fin n) (i : Fin p), g j ≠ s i ∧ col (s i) (g j) = c

def HasMonoWindmillK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (d s : ℕ) : Prop :=
  ∃ (h : Fin N) (b : Fin s → Fin (d - 1) → Fin N),
    (∀ i a, b i a ≠ h) ∧
    (∀ i1 a1 i2 a2, b i1 a1 = b i2 a2 → i1 = i2 ∧ a1 = a2) ∧
    (∀ i a, col h (b i a) = c) ∧
    (∀ i a1 a2, a1 ≠ a2 → col (b i a1) (b i a2) = c)

/-! ## Part 1: Five-copy recursion `M ↦ 5*M` for `K_4`-free colorings (`k4_chung_5M_R2`) -/

private def k4Diag5 : Fin 5 → Fin 5 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 2
  | 0, 2 => 2
  | 0, 3 => 1
  | 0, 4 => 1
  | 1, 0 => 2
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 2
  | 2, 0 => 2
  | 2, 1 => 1
  | 2, 2 => 0
  | 2, 3 => 2
  | 2, 4 => 2
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => 2
  | 3, 3 => 0
  | 3, 4 => 2
  | 4, 0 => 1
  | 4, 1 => 2
  | 4, 2 => 2
  | 4, 3 => 2
  | 4, 4 => 0

private def k4Low5 : Fin 5 → Fin 5 → Fin 2 → Fin 3
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 0, 1, 0 => 0
  | 0, 1, 1 => 2
  | 0, 2, 0 => 0
  | 0, 2, 1 => 1
  | 0, 3, 0 => 2
  | 0, 3, 1 => 2
  | 0, 4, 0 => 0
  | 0, 4, 1 => 2
  | 1, 0, 0 => 0
  | 1, 0, 1 => 2
  | 1, 1, 0 => 0
  | 1, 1, 1 => 1
  | 1, 2, 0 => 0
  | 1, 2, 1 => 2
  | 1, 3, 0 => 0
  | 1, 3, 1 => 2
  | 1, 4, 0 => 0
  | 1, 4, 1 => 1
  | 2, 0, 0 => 0
  | 2, 0, 1 => 1
  | 2, 1, 0 => 0
  | 2, 1, 1 => 2
  | 2, 2, 0 => 0
  | 2, 2, 1 => 2
  | 2, 3, 0 => 0
  | 2, 3, 1 => 1
  | 2, 4, 0 => 0
  | 2, 4, 1 => 1
  | 3, 0, 0 => 2
  | 3, 0, 1 => 2
  | 3, 1, 0 => 0
  | 3, 1, 1 => 2
  | 3, 2, 0 => 0
  | 3, 2, 1 => 1
  | 3, 3, 0 => 0
  | 3, 3, 1 => 1
  | 3, 4, 0 => 0
  | 3, 4, 1 => 1
  | 4, 0, 0 => 0
  | 4, 0, 1 => 2
  | 4, 1, 0 => 0
  | 4, 1, 1 => 1
  | 4, 2, 0 => 0
  | 4, 2, 1 => 1
  | 4, 3, 0 => 0
  | 4, 3, 1 => 1
  | 4, 4, 0 => 0
  | 4, 4, 1 => 2

private lemma k4Diag5_symm : ∀ a b : Fin 5, k4Diag5 a b = k4Diag5 b a := by decide
private lemma k4Low5_symm : ∀ a b : Fin 5, ∀ r : Fin 2, k4Low5 a b r = k4Low5 b a r := by decide

private lemma k4_5_no_1idx : ∀ (c : Fin 3) (g1 g2 g3 g4 : Fin 5),
    g1 ≠ g2 → g1 ≠ g3 → g1 ≠ g4 → g2 ≠ g3 → g2 ≠ g4 → g3 ≠ g4 →
    ¬ (k4Diag5 g1 g2 = c ∧ k4Diag5 g1 g3 = c ∧ k4Diag5 g1 g4 = c ∧
       k4Diag5 g2 g3 = c ∧ k4Diag5 g2 g4 = c ∧ k4Diag5 g3 g4 = c) := by decide

private lemma k4_5_no_3_1 : ∀ (c : Fin 3) (g1 g2 g3 g4 : Fin 5) (r : Fin 2),
    g1 ≠ g2 → g1 ≠ g3 → g2 ≠ g3 →
    ¬ (k4Diag5 g1 g2 = c ∧ k4Diag5 g1 g3 = c ∧ k4Diag5 g2 g3 = c ∧
       k4Low5 g1 g4 r = c ∧ k4Low5 g2 g4 r = c ∧ k4Low5 g3 g4 r = c) := by decide

private lemma k4_5_no_2_2 : ∀ (c : Fin 3) (g1 g2 g3 g4 : Fin 5) (r : Fin 2),
    g1 ≠ g2 → g3 ≠ g4 →
    ¬ (k4Diag5 g1 g2 = c ∧ k4Diag5 g3 g4 = c ∧
       k4Low5 g1 g3 r = c ∧ k4Low5 g1 g4 r = c ∧
       k4Low5 g2 g3 r = c ∧ k4Low5 g2 g4 r = c) := by decide

private lemma k4_5_no_2_1_1 : ∀ (c : Fin 3) (g1 g2 g3 g4 : Fin 5) (r1 r2 r3 : Fin 2),
    g1 ≠ g2 →
    ¬ (k4Diag5 g1 g2 = c ∧
       k4Low5 g1 g3 r1 = c ∧ k4Low5 g2 g3 r1 = c ∧
       k4Low5 g1 g4 r2 = c ∧ k4Low5 g2 g4 r2 = c ∧
       k4Low5 g3 g4 r3 = c) := by decide

private def k4Check4 (c : Fin 3) : Bool :=
  (List.finRange 5).all fun g1 =>
  (List.finRange 5).all fun g2 =>
  (List.finRange 2).all fun r12 =>
    if k4Low5 g1 g2 r12 != c then true else
    (List.finRange 5).all fun g3 =>
    (List.finRange 2).all fun r13 =>
      if k4Low5 g1 g3 r13 != c then true else
      (List.finRange 2).all fun r23 =>
        if k4Low5 g2 g3 r23 != c then true else
        (List.finRange 5).all fun g4 =>
        (List.finRange 2).all fun r14 =>
          if k4Low5 g1 g4 r14 != c then true else
          (List.finRange 2).all fun r24 =>
            if k4Low5 g2 g4 r24 != c then true else
            (List.finRange 2).all fun r34 =>
              if k4Low5 g3 g4 r34 != c then true else
              decide (r12 = r13 ∧ r12 = r14 ∧ r12 = r23 ∧ r12 = r24 ∧ r12 = r34)

private lemma k4Check4_ok : ∀ c : Fin 3, k4Check4 c = true := by decide

private lemma k4_5_no_4idx_diff : ∀ (c : Fin 3) (g1 g2 g3 g4 : Fin 5) (r12 r13 r14 r23 r24 r34 : Fin 2),
    k4Low5 g1 g2 r12 = c → k4Low5 g1 g3 r13 = c → k4Low5 g1 g4 r14 = c →
    k4Low5 g2 g3 r23 = c → k4Low5 g2 g4 r24 = c → k4Low5 g3 g4 r34 = c →
    r12 = r13 ∧ r12 = r14 ∧ r12 = r23 ∧ r12 = r24 ∧ r12 = r34 := by
  intro c g1 g2 g3 g4 r12 r13 r14 r23 r24 r34 h12 h13 h14 h23 h24 h34
  have h0 := k4Check4_ok c
  unfold k4Check4 at h0
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h0 g1 (List.mem_finRange g1)) g2 (List.mem_finRange g2)) r12 (List.mem_finRange r12)
  simp only [h12, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 g3 (List.mem_finRange g3)) r13 (List.mem_finRange r13)
  simp only [h13, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 r23 (List.mem_finRange r23)
  simp only [h23, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp (List.all_eq_true.mp h3 g4 (List.mem_finRange g4)) r14 (List.mem_finRange r14)
  simp only [h14, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 r24 (List.mem_finRange r24)
  simp only [h24, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h5
  have h6 := List.all_eq_true.mp h5 r34 (List.mem_finRange r34)
  simp only [h34, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h6
  exact h6

/-- **Five-copy recursion `M ↦ 5*M` for `K_4`-free colorings.**
    Given any symmetric `K`-color `K_4`-free graph `K_M` (`K ≥ 2`, `M ≥ 1`),
    there exists a symmetric `(K + 1)`-color `K_4`-free graph on exactly `5 * M` vertices. -/
private lemma k4_chung_5M_step (M K : ℕ) (hM : 1 ≤ M) (hK : 2 ≤ K)
    (cM : Fin M → Fin M → Fin K) (hsM : IsSymmK M K cM)
    (hnkM : ∀ c : Fin K, ¬ HasMonoCliqueK M K cM c 4) :
    ∃ col : Fin (5 * M) → Fin (5 * M) → Fin (K + 1),
      IsSymmK (5 * M) (K + 1) col ∧ ∀ c : Fin (K + 1), ¬ HasMonoCliqueK (5 * M) (K + 1) col c 4 := by
  have hMpos : 0 < M := by omega
  let blk : Fin (5 * M) → Fin 5 := fun x => ⟨x.1 / M, (Nat.div_lt_iff_lt_mul hMpos).2 x.2⟩
  let loc : Fin (5 * M) → Fin M := fun x => ⟨x.1 % M, Nat.mod_lt x.1 hMpos⟩
  let col : Fin (5 * M) → Fin (5 * M) → Fin (K + 1) := fun x y =>
    if loc x = loc y then ⟨(k4Diag5 (blk x) (blk y)).1, by have := (k4Diag5 (blk x) (blk y)).2; omega⟩
    else
      let cm := cM (loc x) (loc y)
      if hcm : cm.1 < 2 then ⟨(k4Low5 (blk x) (blk y) ⟨cm.1, hcm⟩).1, by have := (k4Low5 (blk x) (blk y) ⟨cm.1, hcm⟩).2; omega⟩
      else ⟨cm.1 + 1, by have := cm.2; omega⟩
  have hsym : IsSymmK (5 * M) (K + 1) col := by
    intro x y; dsimp only [col]
    by_cases hl : loc x = loc y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl.symm)]
      exact Fin.ext (by dsimp only; exact congrArg Fin.val (k4Diag5_symm _ _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hl))]
      have hcm_eq : cM (loc x) (loc y) = cM (loc y) (loc x) := hsM _ _
      have hcm_v : (cM (loc x) (loc y)).1 = (cM (loc y) (loc x)).1 := congrArg Fin.val hcm_eq
      by_cases h1 : (cM (loc x) (loc y)).1 < 2
      · have h2 : (cM (loc y) (loc x)).1 < 2 := by omega
        simp only [h1, h2, ↓reduceDIte]
        apply Fin.ext; dsimp only
        have hr : (⟨(cM (loc x) (loc y)).1, h1⟩ : Fin 2) = ⟨(cM (loc y) (loc x)).1, h2⟩ := Fin.ext hcm_v
        rw [hr]; exact congrArg Fin.val (k4Low5_symm _ _ _)
      · have h2 : ¬ (cM (loc y) (loc x)).1 < 2 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
  have hblk_ne : ∀ x y : Fin (5 * M), x ≠ y → loc x = loc y → blk x ≠ blk y := by
    intro x y hne hl hb; apply hne; apply Fin.ext
    have hd' : x.1 / M = y.1 / M := congrArg Fin.val hb
    have hm' : x.1 % M = y.1 % M := congrArg Fin.val hl
    have ex := Nat.div_add_mod x.1 M; have ey := Nat.div_add_mod y.1 M
    have hmul : M * (x.1 / M) = M * (y.1 / M) := congrArg (M * ·) hd'; omega
  refine ⟨col, hsym, fun c ⟨s, hsinj, hsc⟩ => ?_⟩
  by_cases hc : c.1 < 3
  · let c3 : Fin 3 := ⟨c.1, hc⟩
    have hedge : ∀ x y : Fin (5 * M), col x y = c →
        (loc x = loc y ∧ k4Diag5 (blk x) (blk y) = c3) ∨
        (loc x ≠ loc y ∧ ∃ hlt : (cM (loc x) (loc y)).1 < 2, k4Low5 (blk x) (blk y) ⟨(cM (loc x) (loc y)).1, hlt⟩ = c3) := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hl : loc x = loc y
      · simp only [hl, ↓reduceIte] at hxy
        exact Or.inl ⟨hl, Fin.ext (by simpa [c3] using congrArg Fin.val hxy)⟩
      · simp only [hl, ↓reduceIte] at hxy
        by_cases hlt : (cM (loc x) (loc y)).1 < 2
        · simp only [hlt, ↓reduceDIte] at hxy
          exact Or.inr ⟨hl, hlt, Fin.ext (by simpa [c3] using congrArg Fin.val hxy)⟩
        · simp only [hlt, ↓reduceDIte] at hxy
          have hv : (cM (loc x) (loc y)).1 + 1 = c.1 := congrArg Fin.val hxy; omega
    let u0 := s 0; let u1 := s 1; let u2 := s 2; let u3 := s 3
    have hne01 : u0 ≠ u1 := fun e => absurd (hsinj e) (by decide)
    have hne02 : u0 ≠ u2 := fun e => absurd (hsinj e) (by decide)
    have hne03 : u0 ≠ u3 := fun e => absurd (hsinj e) (by decide)
    have hne12 : u1 ≠ u2 := fun e => absurd (hsinj e) (by decide)
    have hne13 : u1 ≠ u3 := fun e => absurd (hsinj e) (by decide)
    have hne23 : u2 ≠ u3 := fun e => absurd (hsinj e) (by decide)
    have e01 := hedge u0 u1 (hsc 0 1 (by decide))
    have e02 := hedge u0 u2 (hsc 0 2 (by decide))
    have e03 := hedge u0 u3 (hsc 0 3 (by decide))
    have e12 := hedge u1 u2 (hsc 1 2 (by decide))
    have e13 := hedge u1 u3 (hsc 1 3 (by decide))
    have e23 := hedge u2 u3 (hsc 2 3 (by decide))
    have hno3 : ∀ (a b d e : Fin (5 * M)), a ≠ b → a ≠ d → b ≠ d →
        loc a = loc b → loc a = loc d → loc a ≠ loc e →
        col a b = c → col a d = c → col b d = c → col a e = c → col b e = c → col d e = c → False := by
      intro a b d e hab had hbd lab lad lae cab cad cbd cae cbe cde
      have lbd : loc b = loc d := lab.symm.trans lad
      have hda := (hedge a b cab).resolve_right (fun h => h.1 lab)
      have hdb := (hedge a d cad).resolve_right (fun h => h.1 lad)
      have hdc := (hedge b d cbd).resolve_right (fun h => h.1 lbd)
      obtain ⟨_, hlt_a, hla⟩ := (hedge a e cae).resolve_left (fun h => lae h.1)
      obtain ⟨_, hlt_b, hlb⟩ := (hedge b e cbe).resolve_left (fun h => lae (lab.trans h.1))
      obtain ⟨_, hlt_d, hld⟩ := (hedge d e cde).resolve_left (fun h => lae (lad.trans h.1))
      let r : Fin 2 := ⟨(cM (loc a) (loc e)).1, hlt_a⟩
      have hrb : (⟨(cM (loc b) (loc e)).1, hlt_b⟩ : Fin 2) = r := Fin.ext (by dsimp only [r]; rw [lab])
      have hrd : (⟨(cM (loc d) (loc e)).1, hlt_d⟩ : Fin 2) = r := Fin.ext (by dsimp only [r]; rw [lad])
      rw [hrb] at hlb; rw [hrd] at hld
      exact k4_5_no_3_1 c3 (blk a) (blk b) (blk d) (blk e) r
        (hblk_ne a b hab lab) (hblk_ne a d had lad) (hblk_ne b d hbd lbd)
        ⟨hda.2, hdb.2, hdc.2, hla, hlb, hld⟩
    have hno22 : ∀ (a b d e : Fin (5 * M)), a ≠ b → d ≠ e →
        loc a = loc b → loc d = loc e → loc a ≠ loc d →
        col a b = c → col d e = c → col a d = c → col a e = c → col b d = c → col b e = c → False := by
      intro a b d e hab hde lab lde lad cab cde cad cae cbd cbe
      have hda := (hedge a b cab).resolve_right (fun h => h.1 lab)
      have hdb := (hedge d e cde).resolve_right (fun h => h.1 lde)
      obtain ⟨_, h1, l1⟩ := (hedge a d cad).resolve_left (fun h => lad h.1)
      obtain ⟨_, h2, l2⟩ := (hedge a e cae).resolve_left (fun h => lad (h.1.trans lde.symm))
      obtain ⟨_, h3, l3⟩ := (hedge b d cbd).resolve_left (fun h => lad (lab.trans h.1))
      obtain ⟨_, h4, l4⟩ := (hedge b e cbe).resolve_left (fun h => lad (lab.trans (h.1.trans lde.symm)))
      let r : Fin 2 := ⟨(cM (loc a) (loc d)).1, h1⟩
      have e2 : (⟨(cM (loc a) (loc e)).1, h2⟩ : Fin 2) = r := Fin.ext (by dsimp only [r]; rw [lde])
      have e3 : (⟨(cM (loc b) (loc d)).1, h3⟩ : Fin 2) = r := Fin.ext (by dsimp only [r]; rw [lab])
      have e4 : (⟨(cM (loc b) (loc e)).1, h4⟩ : Fin 2) = r := Fin.ext (by dsimp only [r]; rw [lab, lde])
      rw [e2] at l2; rw [e3] at l3; rw [e4] at l4
      exact k4_5_no_2_2 c3 (blk a) (blk b) (blk d) (blk e) r
        (hblk_ne a b hab lab) (hblk_ne d e hde lde) ⟨hda.2, hdb.2, l1, l2, l3, l4⟩
    have hno211 : ∀ (a b d e : Fin (5 * M)), a ≠ b →
        loc a = loc b → loc a ≠ loc d → loc a ≠ loc e → loc d ≠ loc e →
        col a b = c → col a d = c → col b d = c → col a e = c → col b e = c → col d e = c → False := by
      intro a b d e hab lab lad lae lde cab cad cbd cae cbe cde
      have hda := (hedge a b cab).resolve_right (fun h => h.1 lab)
      obtain ⟨_, h1, l1⟩ := (hedge a d cad).resolve_left (fun h => lad h.1)
      obtain ⟨_, h2, l2⟩ := (hedge b d cbd).resolve_left (fun h => lad (lab.trans h.1))
      obtain ⟨_, h3, l3⟩ := (hedge a e cae).resolve_left (fun h => lae h.1)
      obtain ⟨_, h4, l4⟩ := (hedge b e cbe).resolve_left (fun h => lae (lab.trans h.1))
      obtain ⟨_, h5, l5⟩ := (hedge d e cde).resolve_left (fun h => lde h.1)
      let r1 : Fin 2 := ⟨(cM (loc a) (loc d)).1, h1⟩
      let r2 : Fin 2 := ⟨(cM (loc a) (loc e)).1, h3⟩
      let r3 : Fin 2 := ⟨(cM (loc d) (loc e)).1, h5⟩
      have e2 : (⟨(cM (loc b) (loc d)).1, h2⟩ : Fin 2) = r1 := Fin.ext (by dsimp only [r1]; rw [lab])
      have e4 : (⟨(cM (loc b) (loc e)).1, h4⟩ : Fin 2) = r2 := Fin.ext (by dsimp only [r2]; rw [lab])
      rw [e2] at l2; rw [e4] at l4
      exact k4_5_no_2_1_1 c3 (blk a) (blk b) (blk d) (blk e) r1 r2 r3
        (hblk_ne a b hab lab) ⟨hda.2, l1, l2, l3, l4, l5⟩
    by_cases l01 : loc u0 = loc u1
    · by_cases l02 : loc u0 = loc u2
      · by_cases l03 : loc u0 = loc u3
        · have l12 : loc u1 = loc u2 := l01.symm.trans l02
          have l13 : loc u1 = loc u3 := l01.symm.trans l03
          have l23 : loc u2 = loc u3 := l02.symm.trans l03
          exact k4_5_no_1idx c3 (blk u0) (blk u1) (blk u2) (blk u3)
            (hblk_ne u0 u1 hne01 l01) (hblk_ne u0 u2 hne02 l02) (hblk_ne u0 u3 hne03 l03)
            (hblk_ne u1 u2 hne12 l12) (hblk_ne u1 u3 hne13 l13) (hblk_ne u2 u3 hne23 l23)
            ⟨(e01.resolve_right (fun h => h.1 l01)).2, (e02.resolve_right (fun h => h.1 l02)).2,
             (e03.resolve_right (fun h => h.1 l03)).2, (e12.resolve_right (fun h => h.1 l12)).2,
             (e13.resolve_right (fun h => h.1 l13)).2, (e23.resolve_right (fun h => h.1 l23)).2⟩
        · exact hno3 u0 u1 u2 u3 hne01 hne02 hne12 l01 l02 l03
            (hsc 0 1 (by decide)) (hsc 0 2 (by decide)) (hsc 1 2 (by decide))
            (hsc 0 3 (by decide)) (hsc 1 3 (by decide)) (hsc 2 3 (by decide))
      · by_cases l03 : loc u0 = loc u3
        · exact hno3 u0 u1 u3 u2 hne01 hne03 hne13 l01 l03 l02
            (hsc 0 1 (by decide)) (hsc 0 3 (by decide)) (hsc 1 3 (by decide))
            (hsc 0 2 (by decide)) (hsc 1 2 (by decide)) (hsc 3 2 (by decide))
        · by_cases l23 : loc u2 = loc u3
          · exact hno22 u0 u1 u2 u3 hne01 hne23 l01 l23 l02
              (hsc 0 1 (by decide)) (hsc 2 3 (by decide)) (hsc 0 2 (by decide))
              (hsc 0 3 (by decide)) (hsc 1 2 (by decide)) (hsc 1 3 (by decide))
          · exact hno211 u0 u1 u2 u3 hne01 l01 l02 l03 l23
              (hsc 0 1 (by decide)) (hsc 0 2 (by decide)) (hsc 1 2 (by decide))
              (hsc 0 3 (by decide)) (hsc 1 3 (by decide)) (hsc 2 3 (by decide))
    · by_cases l02 : loc u0 = loc u2
      · by_cases l03 : loc u0 = loc u3
        · exact hno3 u0 u2 u3 u1 hne02 hne03 hne23 l02 l03 l01
            (hsc 0 2 (by decide)) (hsc 0 3 (by decide)) (hsc 2 3 (by decide))
            (hsc 0 1 (by decide)) (hsc 2 1 (by decide)) (hsc 3 1 (by decide))
        · by_cases l13 : loc u1 = loc u3
          · exact hno22 u0 u2 u1 u3 hne02 hne13 l02 l13 l01
              (hsc 0 2 (by decide)) (hsc 1 3 (by decide)) (hsc 0 1 (by decide))
              (hsc 0 3 (by decide)) (hsc 2 1 (by decide)) (hsc 2 3 (by decide))
          · exact hno211 u0 u2 u1 u3 hne02 l02 l01 l03 l13
              (hsc 0 2 (by decide)) (hsc 0 1 (by decide)) (hsc 2 1 (by decide))
              (hsc 0 3 (by decide)) (hsc 2 3 (by decide)) (hsc 1 3 (by decide))
      · by_cases l03 : loc u0 = loc u3
        · by_cases l12 : loc u1 = loc u2
          · exact hno22 u0 u3 u1 u2 hne03 hne12 l03 l12 l01
              (hsc 0 3 (by decide)) (hsc 1 2 (by decide)) (hsc 0 1 (by decide))
              (hsc 0 2 (by decide)) (hsc 3 1 (by decide)) (hsc 3 2 (by decide))
          · exact hno211 u0 u3 u1 u2 hne03 l03 l01 l02 l12
              (hsc 0 3 (by decide)) (hsc 0 1 (by decide)) (hsc 3 1 (by decide))
              (hsc 0 2 (by decide)) (hsc 3 2 (by decide)) (hsc 1 2 (by decide))
        · by_cases l12 : loc u1 = loc u2
          · by_cases l13 : loc u1 = loc u3
            · exact hno3 u1 u2 u3 u0 hne12 hne13 hne23 l12 l13 (Ne.symm l01)
                (hsc 1 2 (by decide)) (hsc 1 3 (by decide)) (hsc 2 3 (by decide))
                (hsc 1 0 (by decide)) (hsc 2 0 (by decide)) (hsc 3 0 (by decide))
            · exact hno211 u1 u2 u0 u3 hne12 l12 (Ne.symm l01) l13 l03
                (hsc 1 2 (by decide)) (hsc 1 0 (by decide)) (hsc 2 0 (by decide))
                (hsc 1 3 (by decide)) (hsc 2 3 (by decide)) (hsc 0 3 (by decide))
          · by_cases l13 : loc u1 = loc u3
            · exact hno211 u1 u3 u0 u2 hne13 l13 (Ne.symm l01) l12 l02
                (hsc 1 3 (by decide)) (hsc 1 0 (by decide)) (hsc 3 0 (by decide))
                (hsc 1 2 (by decide)) (hsc 3 2 (by decide)) (hsc 0 2 (by decide))
            · by_cases l23 : loc u2 = loc u3
              · exact hno211 u2 u3 u0 u1 hne23 l23 (Ne.symm l02) (Ne.symm l12) l01
                  (hsc 2 3 (by decide)) (hsc 2 0 (by decide)) (hsc 3 0 (by decide))
                  (hsc 2 1 (by decide)) (hsc 3 1 (by decide)) (hsc 0 1 (by decide))
              · obtain ⟨_, h01, p01⟩ := e01.resolve_left (fun h => l01 h.1)
                obtain ⟨_, h02, p02⟩ := e02.resolve_left (fun h => l02 h.1)
                obtain ⟨_, h03, p03⟩ := e03.resolve_left (fun h => l03 h.1)
                obtain ⟨_, h12, p12⟩ := e12.resolve_left (fun h => l12 h.1)
                obtain ⟨_, h13, p13⟩ := e13.resolve_left (fun h => l13 h.1)
                obtain ⟨_, h23, p23⟩ := e23.resolve_left (fun h => l23 h.1)
                obtain ⟨q1, q2, q3, q4, q5⟩ := k4_5_no_4idx_diff c3 (blk u0) (blk u1) (blk u2) (blk u3)
                  ⟨_, h01⟩ ⟨_, h02⟩ ⟨_, h03⟩ ⟨_, h12⟩ ⟨_, h13⟩ ⟨_, h23⟩ p01 p02 p03 p12 p13 p23
                let cM0 : Fin K := cM (loc u0) (loc u1)
                apply hnkM cM0
                refine ⟨fun i => loc (s i), ?_, ?_⟩
                · intro i j hij
                  fin_cases i <;> fin_cases j <;> first
                    | rfl
                    | exact absurd hij l01 | exact absurd hij.symm l01
                    | exact absurd hij l02 | exact absurd hij.symm l02
                    | exact absurd hij l03 | exact absurd hij.symm l03
                    | exact absurd hij l12 | exact absurd hij.symm l12
                    | exact absurd hij l13 | exact absurd hij.symm l13
                    | exact absurd hij l23 | exact absurd hij.symm l23
                · intro i j hij
                  have hv02 : cM (loc u0) (loc u2) = cM0 := Fin.ext (congrArg Fin.val q1).symm
                  have hv03 : cM (loc u0) (loc u3) = cM0 := Fin.ext (congrArg Fin.val q2).symm
                  have hv12 : cM (loc u1) (loc u2) = cM0 := Fin.ext (congrArg Fin.val q3).symm
                  have hv13 : cM (loc u1) (loc u3) = cM0 := Fin.ext (congrArg Fin.val q4).symm
                  have hv23 : cM (loc u2) (loc u3) = cM0 := Fin.ext (congrArg Fin.val q5).symm
                  fin_cases i <;> fin_cases j <;> first
                    | exact absurd rfl hij
                    | exact rfl | exact hv02 | exact hv03 | exact hv12 | exact hv13 | exact hv23
                    | (rw [hsM]; exact rfl) | (rw [hsM]; exact hv02) | (rw [hsM]; exact hv03)
                    | (rw [hsM]; exact hv12) | (rw [hsM]; exact hv13) | (rw [hsM]; exact hv23)
  · have hhi : ∀ x y : Fin (5 * M), col x y = c → loc x ≠ loc y ∧ cM (loc x) (loc y) = ⟨c.1 - 1, by omega⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hl : loc x = loc y
      · simp only [hl, ↓reduceIte] at hxy
        have hv : (k4Diag5 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (k4Diag5 (blk x) (blk y)).2; omega
      · simp only [hl, ↓reduceIte] at hxy
        by_cases hlt : (cM (loc x) (loc y)).1 < 2
        · simp only [hlt, ↓reduceDIte] at hxy
          have hv : (k4Low5 (blk x) (blk y) ⟨_, hlt⟩).1 = c.1 := congrArg Fin.val hxy
          have := (k4Low5 (blk x) (blk y) ⟨_, hlt⟩).2; omega
        · simp only [hlt, ↓reduceDIte] at hxy
          have hv : (cM (loc x) (loc y)).1 + 1 = c.1 := congrArg Fin.val hxy
          exact ⟨hl, Fin.ext (by dsimp only; omega)⟩
    apply hnkM ⟨c.1 - 1, by omega⟩
    refine ⟨fun i => loc (s i), fun i j hij => by
      by_contra hne; exact (hhi (s i) (s j) (hsc i j hne)).1 hij,
      fun i j hne => (hhi (s i) (s j) (hsc i j hne)).2⟩

private def dlog127 (x : ℕ) : ℕ :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 72 | 3 => 1 | 4 => 18 | 5 => 87 | 6 => 73 | 7 => 115 | 8 => 90 | 9 => 2 | 10 => 33 | 11 => 68
  | 12 => 19 | 13 => 94 | 14 => 61 | 15 => 88 | 16 => 36 | 17 => 38 | 18 => 74 | 19 => 84 | 20 => 105 | 21 => 116 | 22 => 14 | 23 => 121
  | 24 => 91 | 25 => 48 | 26 => 40 | 27 => 3 | 28 => 7 | 29 => 113 | 30 => 34 | 31 => 46 | 32 => 108 | 33 => 69 | 34 => 110 | 35 => 76
  | 36 => 20 | 37 => 98 | 38 => 30 | 39 => 95 | 40 => 51 | 41 => 80 | 42 => 62 | 43 => 71 | 44 => 86 | 45 => 89 | 46 => 67 | 47 => 60
  | 48 => 37 | 49 => 104 | 50 => 120 | 51 => 39 | 52 => 112 | 53 => 107 | 54 => 75 | 55 => 29 | 56 => 79 | 57 => 85 | 58 => 59 | 59 => 119
  | 60 => 106 | 61 => 78 | 62 => 118 | 63 => 117 | 64 => 54 | 65 => 55 | 66 => 15 | 67 => 43 | 68 => 56 | 69 => 122 | 70 => 22 | 71 => 16
  | 72 => 92 | 73 => 12 | 74 => 44 | 75 => 49 | 76 => 102 | 77 => 57 | 78 => 41 | 79 => 100 | 80 => 123 | 81 => 4 | 82 => 26 | 83 => 23
  | 84 => 8 | 85 => 125 | 86 => 17 | 87 => 114 | 88 => 32 | 89 => 93 | 90 => 35 | 91 => 83 | 92 => 13 | 93 => 47 | 94 => 6 | 95 => 45
  | 96 => 109 | 97 => 97 | 98 => 50 | 99 => 70 | 100 => 66 | 101 => 103 | 102 => 111 | 103 => 28 | 104 => 58 | 105 => 77 | 106 => 53 | 107 => 42
  | 108 => 21 | 109 => 11 | 110 => 101 | 111 => 99 | 112 => 25 | 113 => 124 | 114 => 31 | 115 => 82 | 116 => 5 | 117 => 96 | 118 => 65 | 119 => 27
  | 120 => 52 | 121 => 10 | 122 => 24 | 123 => 81 | 124 => 64 | 125 => 9 | 126 => 63
  | _ => 0

private def dlog37 (x : ℕ) : ℕ :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 26 | 4 => 2 | 5 => 23 | 6 => 27 | 7 => 32 | 8 => 3 | 9 => 16 | 10 => 24 | 11 => 30
  | 12 => 28 | 13 => 11 | 14 => 33 | 15 => 13 | 16 => 4 | 17 => 7 | 18 => 17 | 19 => 35 | 20 => 25 | 21 => 22 | 22 => 31 | 23 => 15
  | 24 => 29 | 25 => 10 | 26 => 12 | 27 => 6 | 28 => 34 | 29 => 21 | 30 => 14 | 31 => 9 | 32 => 5 | 33 => 20 | 34 => 8 | 35 => 19
  | 36 => 18
  | _ => 0

private def dlog241 (x : ℕ) : ℕ :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 190 | 3 => 182 | 4 => 140 | 5 => 138 | 6 => 132 | 7 => 1 | 8 => 90 | 9 => 124 | 10 => 88 | 11 => 25
  | 12 => 82 | 13 => 47 | 14 => 191 | 15 => 80 | 16 => 40 | 17 => 111 | 18 => 74 | 19 => 85 | 20 => 38 | 21 => 183 | 22 => 215 | 23 => 57
  | 24 => 32 | 25 => 36 | 26 => 237 | 27 => 66 | 28 => 141 | 29 => 154 | 30 => 30 | 31 => 151 | 32 => 230 | 33 => 207 | 34 => 61 | 35 => 139
  | 36 => 24 | 37 => 73 | 38 => 35 | 39 => 229 | 40 => 228 | 41 => 6 | 42 => 133 | 43 => 219 | 44 => 165 | 45 => 22 | 46 => 7 | 47 => 114
  | 48 => 222 | 49 => 2 | 50 => 226 | 51 => 53 | 52 => 187 | 53 => 134 | 54 => 16 | 55 => 163 | 56 => 91 | 57 => 27 | 58 => 104 | 59 => 118
  | 60 => 220 | 61 => 42 | 62 => 101 | 63 => 125 | 64 => 180 | 65 => 185 | 66 => 157 | 67 => 166 | 68 => 11 | 69 => 239 | 70 => 89 | 71 => 79
  | 72 => 214 | 73 => 153 | 74 => 23 | 75 => 218 | 76 => 225 | 77 => 26 | 78 => 179 | 79 => 78 | 80 => 178 | 81 => 8 | 82 => 196 | 83 => 148
  | 84 => 83 | 85 => 9 | 86 => 169 | 87 => 96 | 88 => 115 | 89 => 55 | 90 => 212 | 91 => 48 | 92 => 197 | 93 => 93 | 94 => 64 | 95 => 223
  | 96 => 172 | 97 => 44 | 98 => 192 | 99 => 149 | 100 => 176 | 101 => 159 | 102 => 3 | 103 => 69 | 104 => 137 | 105 => 81 | 106 => 84 | 107 => 236
  | 108 => 206 | 109 => 227 | 110 => 113 | 111 => 15 | 112 => 41 | 113 => 10 | 114 => 217 | 115 => 195 | 116 => 54 | 117 => 171 | 118 => 68 | 119 => 112
  | 120 => 170 | 121 => 50 | 122 => 232 | 123 => 188 | 124 => 51 | 125 => 174 | 126 => 75 | 127 => 97 | 128 => 130 | 129 => 161 | 130 => 135 | 131 => 233
  | 132 => 107 | 133 => 86 | 134 => 116 | 135 => 204 | 136 => 201 | 137 => 17 | 138 => 189 | 139 => 123 | 140 => 39 | 141 => 56 | 142 => 29 | 143 => 72
  | 144 => 164 | 145 => 52 | 146 => 103 | 147 => 184 | 148 => 213 | 149 => 77 | 150 => 168 | 151 => 92 | 152 => 175 | 153 => 235 | 154 => 216 | 155 => 49
  | 156 => 129 | 157 => 203 | 158 => 28 | 159 => 76 | 160 => 128 | 161 => 58 | 162 => 198 | 163 => 59 | 164 => 146 | 165 => 105 | 166 => 98 | 167 => 143
  | 168 => 33 | 169 => 94 | 170 => 199 | 171 => 209 | 172 => 119 | 173 => 131 | 174 => 46 | 175 => 37 | 176 => 65 | 177 => 60 | 178 => 5 | 179 => 221
  | 180 => 162 | 181 => 100 | 182 => 238 | 183 => 224 | 184 => 147 | 185 => 211 | 186 => 43 | 187 => 136 | 188 => 14 | 189 => 67 | 190 => 173 | 191 => 106
  | 192 => 122 | 193 => 102 | 194 => 234 | 195 => 127 | 196 => 142 | 197 => 45 | 198 => 99 | 199 => 13 | 200 => 126 | 201 => 108 | 202 => 109 | 203 => 155
  | 204 => 193 | 205 => 144 | 206 => 19 | 207 => 181 | 208 => 87 | 209 => 110 | 210 => 31 | 211 => 150 | 212 => 34 | 213 => 21 | 214 => 186 | 215 => 117
  | 216 => 156 | 217 => 152 | 218 => 177 | 219 => 95 | 220 => 63 | 221 => 158 | 222 => 205 | 223 => 194 | 224 => 231 | 225 => 160 | 226 => 200 | 227 => 71
  | 228 => 167 | 229 => 202 | 230 => 145 | 231 => 208 | 232 => 4 | 233 => 210 | 234 => 121 | 235 => 12 | 236 => 18 | 237 => 20 | 238 => 62 | 239 => 70
  | 240 => 120
  | _ => 0

private def dlog101 (x : ℕ) : ℕ :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 69 | 4 => 2 | 5 => 24 | 6 => 70 | 7 => 9 | 8 => 3 | 9 => 38 | 10 => 25 | 11 => 13
  | 12 => 71 | 13 => 66 | 14 => 10 | 15 => 93 | 16 => 4 | 17 => 30 | 18 => 39 | 19 => 96 | 20 => 26 | 21 => 78 | 22 => 14 | 23 => 86
  | 24 => 72 | 25 => 48 | 26 => 67 | 27 => 7 | 28 => 11 | 29 => 91 | 30 => 94 | 31 => 84 | 32 => 5 | 33 => 82 | 34 => 31 | 35 => 33
  | 36 => 40 | 37 => 56 | 38 => 97 | 39 => 35 | 40 => 27 | 41 => 45 | 42 => 79 | 43 => 42 | 44 => 15 | 45 => 62 | 46 => 87 | 47 => 58
  | 48 => 73 | 49 => 18 | 50 => 49 | 51 => 99 | 52 => 68 | 53 => 23 | 54 => 8 | 55 => 37 | 56 => 12 | 57 => 65 | 58 => 92 | 59 => 29
  | 60 => 95 | 61 => 77 | 62 => 85 | 63 => 47 | 64 => 6 | 65 => 90 | 66 => 83 | 67 => 81 | 68 => 32 | 69 => 55 | 70 => 34 | 71 => 44
  | 72 => 41 | 73 => 61 | 74 => 57 | 75 => 17 | 76 => 98 | 77 => 22 | 78 => 36 | 79 => 64 | 80 => 28 | 81 => 76 | 82 => 46 | 83 => 89
  | 84 => 80 | 85 => 54 | 86 => 43 | 87 => 60 | 88 => 16 | 89 => 21 | 90 => 63 | 91 => 75 | 92 => 88 | 93 => 53 | 94 => 59 | 95 => 20
  | 96 => 74 | 97 => 52 | 98 => 19 | 99 => 51 | 100 => 50
  | _ => 0

/-! ## Part 2: Affine-Reduced Cyclotomic `K_q`-Free Engine (`K_127`, `K_37`, `K_241`, `K_101`) -/

private lemma clique_free_product (M L K1 K2 q : ℕ) (hL : 0 < L) (_hq : 2 ≤ q)
    (c1 : Fin M → Fin M → Fin K1) (hs1 : IsSymmK M K1 c1) (hn1 : ∀ c, ¬ HasMonoCliqueK M K1 c1 c q)
    (c2 : Fin L → Fin L → Fin K2) (hs2 : IsSymmK L K2 c2) (hn2 : ∀ c, ¬ HasMonoCliqueK L K2 c2 c q) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧ ∀ c : Fin (K1 + K2), ¬ HasMonoCliqueK (M * L) (K1 + K2) col c q := by
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2) := fun x y =>
    if blk x = blk y then ⟨K1 + (c2 (loc x) (loc y)).1, by have := (c2 (loc x) (loc y)).2; omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by have := (c1 (blk x) (blk y)).2; omega⟩
  have hsym : IsSymmK (M * L) (K1 + K2) col := by
    intro x y; dsimp only [col]
    split_ifs with h1 h2 h2
    · exact Fin.ext (by dsimp only; rw [hs2])
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; rw [hs1])
  refine ⟨col, hsym, fun c ⟨s, hsinj, hsc⟩ => ?_⟩
  by_cases hc : c.1 < K1
  · have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : K1 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy; omega
      · simp only [hb, ↓reduceIte] at hxy; exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    apply hn1 ⟨c.1, hc⟩
    exact ⟨fun i => blk (s i),
           fun i j hij => by by_contra hne; exact (hdiff _ _ (hsc i j hne)).1 hij,
           fun i j hne => (hdiff _ _ (hsc i j hne)).2⟩
  · have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - K1, by omega⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : K1 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy
        exact ⟨hb, Fin.ext (by dsimp only; omega)⟩
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hb; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L; have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'; omega
    apply hn2 ⟨c.1 - K1, by omega⟩
    exact ⟨fun i => loc (s i),
           fun i j hij => by
             by_contra hne
             exact hloc_inj _ _ (hsame _ _ (hsc i j hne)).1 (fun e => hne (hsinj e)) hij,
           fun i j hne => (hsame _ _ (hsc i j hne)).2⟩

private lemma clique_free_mono {N K q1 q2 : ℕ} {col : Fin N → Fin N → Fin K} {c : Fin K}
    (hle : q1 ≤ q2) (hn : ¬ HasMonoCliqueK N K col c q1) : ¬ HasMonoCliqueK N K col c q2 := by
  rintro ⟨s, hsinj, hsc⟩
  exact hn ⟨fun i => s (Fin.castLE hle i),
            fun i j e => Fin.castLE_injective hle (hsinj e),
            fun i j hne => hsc _ _ (fun e => hne (Fin.castLE_injective hle e))⟩

private lemma clique_free_1color (q : ℕ) (hq : 2 ≤ q) :
    ∃ col : Fin (q - 1) → Fin (q - 1) → Fin 1,
      IsSymmK (q - 1) 1 col ∧ ∀ c : Fin 1, ¬ HasMonoCliqueK (q - 1) 1 col c q := by
  refine ⟨fun _ _ => 0, fun _ _ => rfl, fun c ⟨s, hsinj, _⟩ => ?_⟩
  have hle := Fintype.card_le_of_injective s hsinj
  simp only [Fintype.card_fin] at hle; omega

private lemma gen_book_p_of_clique_free (M K p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (c1 : Fin M → Fin M → Fin K) (hs1 : IsSymmK M K c1)
    (hn1 : ∀ c : Fin K, ¬ HasMonoCliqueK M K c1 c (p + 1)) :
    ∃ col : Fin (M * (n + p - 1)) → Fin (M * (n + p - 1)) → Fin (K + 1),
      IsSymmK _ (K + 1) col ∧ ∀ c : Fin (K + 1), ¬ HasMonoGenBookPK _ (K + 1) col c p n := by
  let L : ℕ := n + p - 1
  have hL : 0 < L := by omega
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin (K + 1) := fun x y =>
    if blk x = blk y then ⟨K, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by have := (c1 (blk x) (blk y)).2; omega⟩
  have hsym : IsSymmK (M * L) (K + 1) col := by
    intro x y; dsimp only [col]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; rw [hs1])
  refine ⟨col, hsym, fun c ⟨s, g, hsinj, hsc, hginj, hpg⟩ => ?_⟩
  by_cases hc : c.1 < K
  · have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy; have hv : K = c.1 := congrArg Fin.val hxy; omega
      · simp only [hb, ↓reduceIte] at hxy; exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let j0 : Fin n := ⟨0, by omega⟩
    let clq : Fin (p + 1) → Fin M := fun t =>
      if ht : t.1 < p then blk (s ⟨t.1, ht⟩) else blk (g j0)
    apply hn1 ⟨c.1, hc⟩
    refine ⟨clq, ?_, ?_⟩
    · intro a b hab; by_contra hne; dsimp only [clq] at hab
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hne' : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun e => hne (Fin.ext (by simpa using congrArg Fin.val e))
        exact (hdiff _ _ (hsc _ _ hne')).1 hab
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (hdiff _ _ (hpg j0 ⟨a.1, ha⟩).2).1 hab
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (hdiff _ _ (hpg j0 ⟨b.1, hb⟩).2).1 hab.symm
      · exact hne (Fin.ext (by omega))
    · intro a b hne; dsimp only [clq]
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte]
        have hne' : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun e => hne (Fin.ext (by simpa using congrArg Fin.val e))
        exact (hdiff _ _ (hsc _ _ hne')).2
      · simp only [ha, hb, ↓reduceDIte]; exact (hdiff _ _ (hpg j0 ⟨a.1, ha⟩).2).2
      · simp only [ha, hb, ↓reduceDIte]; rw [hs1]; exact (hdiff _ _ (hpg j0 ⟨b.1, hb⟩).2).2
      · exact absurd (Fin.ext (by omega)) hne
  · have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · exact hb
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hb; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L; have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'; omega
    let i0 : Fin p := ⟨0, by omega⟩
    have hblk_s : ∀ i : Fin p, blk (s i) = blk (s i0) := fun i => by
      by_cases hi : i = i0
      · rw [hi]
      · exact hsame _ _ (hsc i i0 hi)
    have hblk_g : ∀ j : Fin n, blk (g j) = blk (s i0) := fun j => (hsame _ _ (hpg j i0).2).symm
    let mp : Fin p ⊕ Fin n → Fin L
      | Sum.inl i => loc (s i)
      | Sum.inr j => loc (g j)
    have hmp_inj : Function.Injective mp := by
      intro u1 u2 hu
      cases u1 with
      | inl i1 => cases u2 with
        | inl i2 =>
          by_contra hne
          exact hloc_inj _ _ ((hblk_s i1).trans (hblk_s i2).symm) (fun e => hne (congrArg Sum.inl (hsinj e))) hu
        | inr j2 =>
          exact absurd hu (hloc_inj _ _ ((hblk_s i1).trans (hblk_g j2).symm) (hpg j2 i1).1.symm)
      | inr j1 => cases u2 with
        | inl i2 =>
          exact absurd hu (hloc_inj _ _ ((hblk_g j1).trans (hblk_s i2).symm) (hpg j1 i2).1)
        | inr j2 =>
          by_contra hne
          exact hloc_inj _ _ ((hblk_g j1).trans (hblk_g j2).symm) (fun e => hne (congrArg Sum.inr (hginj e))) hu
    have hcard := Fintype.card_le_of_injective mp hmp_inj
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega

private lemma windmill_of_clique_free (M K d s : ℕ) (hd : 3 ≤ d) (hs : 1 ≤ s)
    (c1 : Fin M → Fin M → Fin K) (hs1 : IsSymmK M K c1)
    (hn1 : ∀ c : Fin K, ¬ HasMonoCliqueK M K c1 c d) :
    ∃ col : Fin (M * ((d - 1) * s)) → Fin (M * ((d - 1) * s)) → Fin (K + 1),
      IsSymmK _ (K + 1) col ∧ ∀ c : Fin (K + 1), ¬ HasMonoWindmillK _ (K + 1) col c d s := by
  let L : ℕ := (d - 1) * s
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin (K + 1) := fun x y =>
    if blk x = blk y then ⟨K, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by have := (c1 (blk x) (blk y)).2; omega⟩
  have hsym : IsSymmK (M * L) (K + 1) col := by
    intro x y; dsimp only [col]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; rw [hs1])
  refine ⟨col, hsym, fun c ⟨h, b, hbh, hbinj, hhb, hbb⟩ => ?_⟩
  by_cases hc : c.1 < K
  · have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy; have hv : K = c.1 := congrArg Fin.val hxy; omega
      · simp only [hb, ↓reduceIte] at hxy; exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let i0 : Fin s := ⟨0, by omega⟩
    let clq : Fin d → Fin M := fun t => if t.1 = 0 then blk h else blk (b i0 ⟨t.1 - 1, by omega⟩)
    apply hn1 ⟨c.1, hc⟩
    refine ⟨clq, ?_, ?_⟩
    · intro t1 t2 ht; by_contra hne
      rcases t1 with ⟨v1, hv1⟩; rcases t2 with ⟨v2, hv2⟩; dsimp only [clq] at ht
      by_cases z1 : v1 = 0 <;> by_cases z2 : v2 = 0
      · exact hne (Fin.ext (by dsimp only; omega))
      · simp only [z1, z2, ↓reduceIte] at ht; exact (hdiff h _ (hhb i0 _)).1 ht
      · simp only [z1, z2, ↓reduceIte] at ht; exact (hdiff h _ (hhb i0 _)).1 ht.symm
      · simp only [z1, z2, ↓reduceIte] at ht
        have ha : (⟨v1 - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨v2 - 1, by omega⟩ :=
          fun e => hne (Fin.ext (by have he : v1 - 1 = v2 - 1 := congrArg Fin.val e; dsimp only; omega))
        exact (hdiff _ _ (hbb i0 _ _ ha)).1 ht
    · intro t1 t2 hne
      rcases t1 with ⟨v1, hv1⟩; rcases t2 with ⟨v2, hv2⟩; dsimp only [clq]
      by_cases z1 : v1 = 0 <;> by_cases z2 : v2 = 0
      · exact absurd (Fin.ext (by dsimp only; omega)) hne
      · simp only [z1, z2, ↓reduceIte]; exact (hdiff h _ (hhb i0 _)).2
      · simp only [z1, z2, ↓reduceIte]; rw [hs1]; exact (hdiff h _ (hhb i0 _)).2
      · simp only [z1, z2, ↓reduceIte]
        have ha : (⟨v1 - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨v2 - 1, by omega⟩ :=
          fun e => hne (Fin.ext (by have he : v1 - 1 = v2 - 1 := congrArg Fin.val e; dsimp only; omega))
        exact (hdiff _ _ (hbb i0 _ _ ha)).2
  · have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · exact hb
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hb; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L; have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'; omega
    let mp : Option (Fin s × Fin (d - 1)) → Fin L
      | none => loc h
      | some (i, a) => loc (b i a)
    have hmp_inj : Function.Injective mp := by
      intro u1 u2 hu
      cases u1 with
      | none => cases u2 with
        | none => rfl
        | some p2 => exact absurd hu (hloc_inj _ _ (hsame _ _ (hhb p2.1 p2.2)) (hbh p2.1 p2.2).symm)
      | some p1 => cases u2 with
        | none => exact absurd hu (hloc_inj _ _ (hsame _ _ (hhb p1.1 p1.2)).symm (hbh p1.1 p1.2))
        | some p2 =>
          by_contra hne
          have hb : blk (b p1.1 p1.2) = blk (b p2.1 p2.2) :=
            (hsame _ _ (hhb p1.1 p1.2)).symm.trans (hsame _ _ (hhb p2.1 p2.2))
          have hne_v : b p1.1 p1.2 ≠ b p2.1 p2.2 := fun e => by
            obtain ⟨e1, e2⟩ := hbinj _ _ _ _ e; exact hne (congrArg some (Prod.ext e1 e2))
          exact hloc_inj _ _ hb hne_v hu
    have hcard := Fintype.card_le_of_injective mp hmp_inj
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at hcard
    have : s * (d - 1) = L := Nat.mul_comm s (d - 1); omega

private lemma cyclotomic_affine_reduce (p K q : ℕ) [Fact (Nat.Prime p)] (hK : 0 < K) (hq : 3 ≤ q)
    (g : ZMod p) (hg0 : g ≠ 0) (dlog : ℕ → ℕ) (N1 : List ℕ)
    (hpow : ∀ x : ZMod p, x ≠ 0 → g ^ (dlog x.val) = x)
    (hstep : ∀ x : ZMod p, x ≠ 0 → dlog (g * x).val % K = (dlog x.val + 1) % K)
    (hneg : ∀ x : ZMod p, x ≠ 0 → dlog (-x).val % K = dlog x.val % K)
    (hN1 : ∀ x : ZMod p, x ≠ 0 → x ≠ 1 → dlog x.val % K = 0 → dlog (x - 1).val % K = 0 → x.val ∈ N1)
    (hno : ∀ t : Fin (q - 2) → ZMod p, Function.Injective t →
      (∀ i, (t i).val ∈ N1) → (∀ i j, i ≠ j → dlog (t j - t i).val % K = 0) → False) :
    ∃ col : Fin p → Fin p → Fin K,
      IsSymmK p K col ∧ ∀ c : Fin K, ¬ HasMonoCliqueK p K col c q := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hpow_mul : ∀ (m : ℕ) (y : ZMod p), y ≠ 0 → dlog (g ^ m * y).val % K = (dlog y.val + m) % K := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have hgm : g ^ m * y ≠ 0 := mul_ne_zero (pow_ne_zero m hg0) hy
      rw [pow_succ', mul_assoc, hstep _ hgm, Nat.add_mod, ih y hy, ← Nat.add_mod]
      ring_nf
  have hmul : ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → dlog (x * y).val % K = (dlog x.val + dlog y.val) % K := by
    intro x y hx hy
    have := hpow_mul (dlog x.val) y hy
    rw [hpow x hx, add_comm] at this
    exact this
  let toZ : Fin p → ZMod p := fun a => (a.1 : ZMod p)
  have htoZ_inj : Function.Injective toZ := by
    intro a b hab; apply Fin.ext
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at this
  let col : Fin p → Fin p → Fin K := fun a b => ⟨dlog (toZ b - toZ a).val % K, Nat.mod_lt _ hK⟩
  have hsym : IsSymmK p K col := by
    intro a b; dsimp only [col]
    by_cases hab : a = b
    · subst hab; rfl
    · have hd : toZ b - toZ a ≠ 0 := sub_ne_zero.mpr (fun e => hab (htoZ_inj e).symm)
      apply Fin.ext; dsimp only
      rw [show toZ a - toZ b = -(toZ b - toZ a) by ring, hneg _ hd]
  refine ⟨col, hsym, fun c ⟨s, hsinj, hsc⟩ => ?_⟩
  let u : ZMod p := toZ (s ⟨0, by omega⟩)
  let v : ZMod p := toZ (s ⟨1, by omega⟩)
  have huv : v - u ≠ 0 := sub_ne_zero.mpr (fun e => by
    have hv := congrArg Fin.val (hsinj (htoZ_inj e)); dsimp only at hv; omega)
  set d : ZMod p := v - u
  have hd_col : dlog d.val % K = c.1 := congrArg Fin.val (hsc ⟨0, by omega⟩ ⟨1, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega))
  have hdinv0 : d⁻¹ ≠ 0 := inv_ne_zero huv
  have hdiv_zero : ∀ w : ZMod p, w ≠ 0 → dlog w.val % K = c.1 → dlog (d⁻¹ * w).val % K = 0 := by
    intro w hw hwc
    have h1 := hmul d⁻¹ d hdinv0 huv
    rw [inv_mul_cancel₀ huv] at h1
    have h1z : dlog (1 : ZMod p).val % K = 0 := by
      have hm1 := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at hm1
      have hmod := Nat.mod_lt (dlog (1 : ZMod p).val) hK
      have hm2 : (dlog (1 : ZMod p).val % K + dlog (1 : ZMod p).val % K) % K = dlog (1 : ZMod p).val % K := by
        rw [← Nat.add_mod]; exact hm1.symm
      set r := dlog (1 : ZMod p).val % K
      by_cases hr : r = 0
      · exact hr
      · by_cases h2 : r + r < K
        · rw [Nat.mod_eq_of_lt h2] at hm2; omega
        · have : (r + r) % K = r + r - K := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    rw [h1z, Nat.add_mod, hd_col] at h1
    rw [hmul d⁻¹ w hdinv0 hw, Nat.add_mod, hwc]
    exact h1.symm
  let t : Fin (q - 2) → ZMod p := fun i => d⁻¹ * (toZ (s ⟨i.1 + 2, by omega⟩) - u)
  apply hno t
  · intro i j hij; apply Fin.ext
    have h1 := mul_left_cancel₀ hdinv0 hij
    have h2 := sub_left_inj.mp h1
    have h3 := congrArg Fin.val (hsinj (htoZ_inj h2))
    dsimp only at h3; omega
  · intro i
    have hne0 : toZ (s ⟨i.1 + 2, by omega⟩) - u ≠ 0 := sub_ne_zero.mpr (fun e => by
      have h3 := congrArg Fin.val (hsinj (htoZ_inj e)); dsimp only at h3; omega)
    have hne1 : toZ (s ⟨i.1 + 2, by omega⟩) - v ≠ 0 := sub_ne_zero.mpr (fun e => by
      have h3 := congrArg Fin.val (hsinj (htoZ_inj e)); dsimp only at h3; omega)
    have ht0 : t i ≠ 0 := mul_ne_zero hdinv0 hne0
    have ht1 : t i ≠ 1 := by
      intro heq
      have h1 : toZ (s ⟨i.1 + 2, by omega⟩) - u = d := by
        have := congrArg (d * ·) heq
        dsimp only [t] at this
        rw [← mul_assoc, mul_inv_cancel₀ huv, one_mul, mul_one] at this; exact this
      exact hne1 (by dsimp only [d] at h1; linear_combination h1)
    have hc0 : dlog (toZ (s ⟨i.1 + 2, by omega⟩) - u).val % K = c.1 :=
      congrArg Fin.val (hsc ⟨0, by omega⟩ ⟨i.1 + 2, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega))
    have hc1 : dlog (toZ (s ⟨i.1 + 2, by omega⟩) - v).val % K = c.1 :=
      congrArg Fin.val (hsc ⟨1, by omega⟩ ⟨i.1 + 2, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega))
    have htm1 : t i - 1 = d⁻¹ * (toZ (s ⟨i.1 + 2, by omega⟩) - v) := by
      have hsub' : d⁻¹ * (toZ (s ⟨i.1 + 2, by omega⟩) - v) = t i - d⁻¹ * d := by dsimp only [t, d]; ring
      rw [hsub', inv_mul_cancel₀ huv]
    apply hN1 (t i) ht0 ht1 (hdiv_zero _ hne0 hc0)
    rw [htm1]; exact hdiv_zero _ hne1 hc1
  · intro i j hij
    have hne : toZ (s ⟨j.1 + 2, by omega⟩) - toZ (s ⟨i.1 + 2, by omega⟩) ≠ 0 := sub_ne_zero.mpr (fun e => by
      have h3 := congrArg Fin.val (hsinj (htoZ_inj e)); dsimp only at h3; exact hij (Fin.ext (by omega)).symm)
    have hcol_ij : dlog (toZ (s ⟨j.1 + 2, by omega⟩) - toZ (s ⟨i.1 + 2, by omega⟩)).val % K = c.1 :=
      congrArg Fin.val (hsc ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ (fun e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))))
    have hdiff : t j - t i = d⁻¹ * (toZ (s ⟨j.1 + 2, by omega⟩) - toZ (s ⟨i.1 + 2, by omega⟩)) := by
      dsimp only [t]; ring
    rw [hdiff]; exact hdiv_zero _ hne hcol_ij


private def allBin8 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allBin8 d lo f && allBin8 d (lo + 2 ^ d) f

private lemma allBin8_spec : ∀ (d lo : ℕ) (f : ℕ → Bool),
    allBin8 d lo f = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true
  | 0, lo, f, h, x, h1, h2 => by
      have hx : x = lo := by omega
      subst hx
      exact h
  | d + 1, lo, f, h, x, h1, h2 => by
      simp only [allBin8, Bool.and_eq_true] at h
      by_cases hlt : x < lo + 2 ^ d
      · exact allBin8_spec d lo f h.1 x h1 hlt
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        exact allBin8_spec d (lo + 2 ^ d) f h.2 x (by omega) (by omega)

/-! ## Part 3: Cubic `K_127` (`5.02653^k`), Cubic `K_241` (`6.22308^k`), Paley `K_37`, & Paley `K_101` (`10.04988^k`). -/

private def N1_127 : List ℕ := [2, 5, 20, 33, 51, 64, 77, 95, 108, 123, 126]
private lemma p127_prime : Nat.Prime 127 := by norm_num
private lemma g127_ne : (3 : ZMod 127) ≠ 0 := by decide
private lemma dlog127_pow_b : allBin8 8 0 (fun n => if n < 127 then decide ((n : ZMod 127) = 0 ∨ (3 : ZMod 127) ^ (dlog127 (n : ZMod 127).val) = (n : ZMod 127)) else true) = true := by decide
private lemma dlog127_step_b : allBin8 8 0 (fun n => if n < 127 then decide ((n : ZMod 127) = 0 ∨ dlog127 ((3 : ZMod 127) * (n : ZMod 127)).val % 3 = (dlog127 (n : ZMod 127).val + 1) % 3) else true) = true := by decide
private lemma dlog127_neg_b : allBin8 8 0 (fun n => if n < 127 then decide ((n : ZMod 127) = 0 ∨ dlog127 (-(n : ZMod 127)).val % 3 = dlog127 (n : ZMod 127).val % 3) else true) = true := by decide
private lemma dlog127_N1_b : allBin8 8 0 (fun n => if n < 127 then decide ((n : ZMod 127) = 0 ∨ (n : ZMod 127) = 1 ∨ dlog127 (n : ZMod 127).val % 3 ≠ 0 ∨ dlog127 ((n : ZMod 127) - 1).val % 3 ≠ 0 ∨ (n : ZMod 127).val ∈ N1_127) else true) = true := by decide
private lemma dlog127_pow : ∀ x : ZMod 127, x ≠ 0 → (3 : ZMod 127) ^ (dlog127 x.val) = x := fun x hx => by
  have := allBin8_spec 8 0 _ dlog127_pow_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog127_step : ∀ x : ZMod 127, x ≠ 0 → dlog127 ((3 : ZMod 127) * x).val % 3 = (dlog127 x.val + 1) % 3 := fun x hx => by
  have := allBin8_spec 8 0 _ dlog127_step_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog127_neg : ∀ x : ZMod 127, x ≠ 0 → dlog127 (-x).val % 3 = dlog127 x.val % 3 := fun x hx => by
  have := allBin8_spec 8 0 _ dlog127_neg_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog127_N1 : ∀ x : ZMod 127, x ≠ 0 → x ≠ 1 → dlog127 x.val % 3 = 0 → dlog127 (x - 1).val % 3 = 0 → x.val ∈ N1_127 := fun x hx0 hx1 h0 h1 => by
  have := allBin8_spec 8 0 _ dlog127_N1_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this
  rcases this with h | h | h | h | h
  · exact absurd h hx0
  · exact absurd h hx1
  · exact absurd h0 h
  · exact absurd h1 h
  · exact h
private lemma dlog127_no_K2 : N1_127.all (fun a => N1_127.all (fun b => decide (a = b ∨ dlog127 ((b + 127 - a) % 127) % 3 ≠ 0))) = true := by decide

/-- **Cubic-Residue `K_127` 3-Color `K_4`-free coloring (Hill–Irving 1982), `127^{1/3} = 5.02653^k`.** -/
private lemma cubic127_k4_free :
    ∃ col : Fin 127 → Fin 127 → Fin 3,
      IsSymmK 127 3 col ∧ ∀ c : Fin 3, ¬ HasMonoCliqueK 127 3 col c 4 := by
  have : Fact (Nat.Prime 127) := ⟨p127_prime⟩
  apply cyclotomic_affine_reduce 127 3 4 (by omega) (by omega) (3 : ZMod 127) g127_ne dlog127 N1_127
    dlog127_pow dlog127_step dlog127_neg dlog127_N1
  intro t htinj htmem htdiff
  have ha := htmem 0; have hb := htmem 1
  have hne : (t 0).val ≠ (t 1).val := fun e => absurd (htinj (ZMod.val_injective 127 e)) (by decide)
  have h0 := htdiff 0 1 (by decide)
  have hsub : (t 1 - t 0).val = ((t 1).val + 127 - (t 0).val) % 127 := by
    have hv : (t 1 - t 0).val = ((t 1).val + (127 - (t 0).val)) % 127 := by
      rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
      by_cases hz : t 0 = 0
      · exfalso; rw [hz, ZMod.val_zero] at ha; exact absurd ha (by decide)
      · simp [hz]
    have hlt := (t 0).val_lt
    rw [hv, show (t 1).val + (127 - (t 0).val) = (t 1).val + 127 - (t 0).val by omega]
  have hall := List.all_eq_true.mp (List.all_eq_true.mp dlog127_no_K2 (t 0).val ha) (t 1).val hb
  rw [decide_eq_true_eq] at hall
  rcases hall with heq | hne0
  · exact hne heq
  · rw [← hsub] at hne0; exact hne0 h0

private lemma k4_127_pow (t : ℕ) (ht : 1 ≤ t) :
    ∃ col : Fin (127 ^ t) → Fin (127 ^ t) → Fin (3 * t),
      IsSymmK (127 ^ t) (3 * t) col ∧ ∀ c : Fin (3 * t), ¬ HasMonoCliqueK (127 ^ t) (3 * t) col c 4 := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simpa using cubic127_k4_free
    | succ t' =>
      obtain ⟨cPrev, hsPrev, hnPrev⟩ := ih (by omega)
      obtain ⟨c127, hs127, hn127⟩ := cubic127_k4_free
      have hprod := clique_free_product 127 (127 ^ (t' + 1)) 3 (3 * (t' + 1)) 4
        (Nat.pow_pos (by omega)) (by omega) c127 hs127 hn127 cPrev hsPrev hnPrev
      rw [show 127 * 127 ^ (t' + 1) = 127 ^ (t' + 2) by ring,
          show 3 + 3 * (t' + 1) = 3 * (t' + 2) by ring] at hprod
      exact hprod

/-- **`5.02653^k` all-`k` Classical Multicolor `K_4` Ramsey.** -/
private lemma k4_ramsey_all_k_base5026 (k : ℕ) (hk : 3 ≤ k) :
    ∃ col : Fin (5 ^ (k % 3) * 127 ^ (k / 3)) → Fin (5 ^ (k % 3) * 127 ^ (k / 3)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoCliqueK _ k col c 4 := by
  have ht : 1 ≤ k / 3 := by omega
  obtain ⟨c0, hs0, hn0⟩ := k4_127_pow (k / 3) ht
  have hrm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hrm with h0 | h1 | h2
  · rw [h0, pow_zero, one_mul]
    have hres := (⟨c0, hs0, hn0⟩ : ∃ col : Fin (127 ^ (k / 3)) → Fin (127 ^ (k / 3)) → Fin (3 * (k / 3)),
      IsSymmK _ _ col ∧ ∀ c, ¬ HasMonoCliqueK _ _ col c 4)
    rw [show 3 * (k / 3) = k by omega] at hres; exact hres
  · rw [h1, pow_one]
    have hstep := k4_chung_5M_step (127 ^ (k / 3)) (3 * (k / 3)) (Nat.one_le_pow _ 127 (by omega)) (by omega) c0 hs0 hn0
    rw [show 3 * (k / 3) + 1 = k by omega] at hstep; exact hstep
  · rw [h2]
    obtain ⟨c1, hs1, hn1⟩ := k4_chung_5M_step (127 ^ (k / 3)) (3 * (k / 3)) (Nat.one_le_pow _ 127 (by omega)) (by omega) c0 hs0 hn0
    have hstep2 := k4_chung_5M_step (5 * 127 ^ (k / 3)) (3 * (k / 3) + 1) (by have := Nat.one_le_pow (k / 3) 127 (by omega); omega) (by omega) c1 hs1 hn1
    rw [show 5 * (5 * 127 ^ (k / 3)) = 5 ^ 2 * 127 ^ (k / 3) by ring,
        show 3 * (k / 3) + 1 + 1 = k by omega] at hstep2
    exact hstep2

/-- **`5.02653^k` all-`k` Generalized `p`-Spine Book `B_n^{(p)}` Tower, `∀ p ≥ 3`.** -/
private lemma gen_book_p_all_k_base5026 (p k n : ℕ) (hp : 3 ≤ p) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (5 ^ ((k - 1) % 3) * 127 ^ ((k - 1) / 3) * (n + p - 1)) →
            Fin (5 ^ ((k - 1) % 3) * 127 ^ ((k - 1) / 3) * (n + p - 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoGenBookPK _ k col c p n := by
  obtain ⟨c1, hs1, hn1⟩ := k4_ramsey_all_k_base5026 (k - 1) (by omega)
  have hres := gen_book_p_of_clique_free _ (k - 1) p n (by omega) hn c1 hs1
    (fun c => clique_free_mono (show 4 ≤ p + 1 by omega) (hn1 c))
  rw [show k - 1 + 1 = k by omega] at hres; exact hres

/-- **`5.02653^k` all-`k` Generalized Windmill `W_d^{(s)}` Tower, `∀ d ≥ 4`.** -/
private lemma windmill_all_k_base5026 (d k s : ℕ) (hd : 4 ≤ d) (hk : 4 ≤ k) (hs : 1 ≤ s) :
    ∃ col : Fin (5 ^ ((k - 1) % 3) * 127 ^ ((k - 1) / 3) * ((d - 1) * s)) →
            Fin (5 ^ ((k - 1) % 3) * 127 ^ ((k - 1) / 3) * ((d - 1) * s)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoWindmillK _ k col c d s := by
  obtain ⟨c1, hs1, hn1⟩ := k4_ramsey_all_k_base5026 (k - 1) (by omega)
  have hres := windmill_of_clique_free _ (k - 1) d s (by omega) hs c1 hs1
    (fun c => clique_free_mono hd (hn1 c))
  rw [show k - 1 + 1 = k by omega] at hres; exact hres

/-! ## Part 4: `6.22308^k` `K_5`-Free Cubic `K_241` + Paley `K_37` Towers. -/

private def N1_37 : List ℕ := [4, 10, 11, 12, 26, 27, 28, 34]
private lemma p37_prime : Nat.Prime 37 := by norm_num
private lemma g37_ne : (2 : ZMod 37) ≠ 0 := by decide
private lemma dlog37_pow : ∀ x : ZMod 37, x ≠ 0 → (2 : ZMod 37) ^ (dlog37 x.val) = x := by decide
private lemma dlog37_step : ∀ x : ZMod 37, x ≠ 0 → dlog37 ((2 : ZMod 37) * x).val % 2 = (dlog37 x.val + 1) % 2 := by decide
private lemma dlog37_neg : ∀ x : ZMod 37, x ≠ 0 → dlog37 (-x).val % 2 = dlog37 x.val % 2 := by decide
private lemma dlog37_N1 : ∀ x : ZMod 37, x ≠ 0 → x ≠ 1 → dlog37 x.val % 2 = 0 → dlog37 (x - 1).val % 2 = 0 → x.val ∈ N1_37 := by decide
private lemma dlog37_no_K3 :
    N1_37.all (fun a => N1_37.all (fun b =>
      if a < b ∧ dlog37 ((b + 37 - a) % 37) % 2 = 0 then
        N1_37.all (fun c => decide (¬ (b < c ∧ dlog37 ((c + 37 - a) % 37) % 2 = 0 ∧ dlog37 ((c + 37 - b) % 37) % 2 = 0)))
      else true)) = true := by decide

private lemma paley37_k5_free :
    ∃ col : Fin 37 → Fin 37 → Fin 2, IsSymmK 37 2 col ∧ ∀ c : Fin 2, ¬ HasMonoCliqueK 37 2 col c 5 := by
  have : Fact (Nat.Prime 37) := ⟨p37_prime⟩
  apply cyclotomic_affine_reduce 37 2 5 (by omega) (by omega) (2 : ZMod 37) g37_ne dlog37 N1_37
    dlog37_pow dlog37_step dlog37_neg dlog37_N1
  intro t htinj htmem htdiff
  have hne : ∀ i j : Fin 3, i ≠ j → (t i).val ≠ (t j).val := fun i j hij e => hij (htinj (ZMod.val_injective 37 e))
  have hsub : ∀ i j : Fin 3, (t j - t i).val = ((t j).val + 37 - (t i).val) % 37 := by
    intro i j
    have hz : t i ≠ 0 := fun h => by have := htmem i; rw [h, ZMod.val_zero] at this; exact absurd this (by decide)
    have hv : (t j - t i).val = ((t j).val + (37 - (t i).val)) % 37 := by rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]; simp [hz]
    have hlt := (t i).val_lt; rw [hv, show (t j).val + (37 - (t i).val) = (t j).val + 37 - (t i).val by omega]
  have hkill : ∀ i j k : Fin 3, (t i).val < (t j).val → (t j).val < (t k).val → False := by
    intro i j k hij hjk
    have ne_ij : i ≠ j := fun e => by rw [e] at hij; omega
    have ne_ik : i ≠ k := fun e => by rw [e] at hij; omega
    have ne_jk : j ≠ k := fun e => by rw [e] at hjk; omega
    have eij := htdiff i j ne_ij; rw [hsub] at eij
    have eik := htdiff i k ne_ik; rw [hsub] at eik
    have ejk := htdiff j k ne_jk; rw [hsub] at ejk
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp dlog37_no_K3 (t i).val (htmem i)) (t j).val (htmem j)
    simp only [hij, eij, and_self, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 (t k).val (htmem k)
    rw [decide_eq_true_eq] at h2
    exact h2 ⟨hjk, eik, ejk⟩
  have n01 := hne 0 1 (by decide); have n02 := hne 0 2 (by decide); have n12 := hne 1 2 (by decide)
  rcases lt_or_gt_of_ne n01 with h01 | h10 <;> rcases lt_or_gt_of_ne n02 with h02 | h20 <;> rcases lt_or_gt_of_ne n12 with h12 | h21
  · exact hkill 0 1 2 h01 h12
  · exact hkill 0 2 1 h02 h21
  · omega
  · exact hkill 2 0 1 h20 h01
  · exact hkill 1 0 2 h10 h02
  · omega
  · exact hkill 1 2 0 h12 h20
  · exact hkill 2 1 0 h21 h10

private def N1_241 : List ℕ := [6, 26, 27, 28, 41, 44, 48, 102, 103, 106, 116, 117, 125, 126, 136, 139, 140, 194, 198, 201, 214, 215, 216, 236]
private lemma p241_prime : Nat.Prime 241 := by norm_num
private lemma g241_ne : (7 : ZMod 241) ≠ 0 := by decide
private lemma dlog241_pow_b : allBin8 8 0 (fun n => if n < 241 then decide ((n : ZMod 241) = 0 ∨ (7 : ZMod 241) ^ (dlog241 (n : ZMod 241).val) = (n : ZMod 241)) else true) = true := by decide
private lemma dlog241_step_b : allBin8 8 0 (fun n => if n < 241 then decide ((n : ZMod 241) = 0 ∨ dlog241 ((7 : ZMod 241) * (n : ZMod 241)).val % 3 = (dlog241 (n : ZMod 241).val + 1) % 3) else true) = true := by decide
private lemma dlog241_neg_b : allBin8 8 0 (fun n => if n < 241 then decide ((n : ZMod 241) = 0 ∨ dlog241 (-(n : ZMod 241)).val % 3 = dlog241 (n : ZMod 241).val % 3) else true) = true := by decide
private lemma dlog241_N1_b : allBin8 8 0 (fun n => if n < 241 then decide ((n : ZMod 241) = 0 ∨ (n : ZMod 241) = 1 ∨ dlog241 (n : ZMod 241).val % 3 ≠ 0 ∨ dlog241 ((n : ZMod 241) - 1).val % 3 ≠ 0 ∨ (n : ZMod 241).val ∈ N1_241) else true) = true := by decide
private lemma dlog241_pow : ∀ x : ZMod 241, x ≠ 0 → (7 : ZMod 241) ^ (dlog241 x.val) = x := fun x hx => by
  have := allBin8_spec 8 0 _ dlog241_pow_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog241_step : ∀ x : ZMod 241, x ≠ 0 → dlog241 ((7 : ZMod 241) * x).val % 3 = (dlog241 x.val + 1) % 3 := fun x hx => by
  have := allBin8_spec 8 0 _ dlog241_step_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog241_neg : ∀ x : ZMod 241, x ≠ 0 → dlog241 (-x).val % 3 = dlog241 x.val % 3 := fun x hx => by
  have := allBin8_spec 8 0 _ dlog241_neg_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog241_N1 : ∀ x : ZMod 241, x ≠ 0 → x ≠ 1 → dlog241 x.val % 3 = 0 → dlog241 (x - 1).val % 3 = 0 → x.val ∈ N1_241 := fun x hx0 hx1 h0 h1 => by
  have := allBin8_spec 8 0 _ dlog241_N1_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this
  rcases this with h | h | h | h | h
  · exact absurd h hx0
  · exact absurd h hx1
  · exact absurd h0 h
  · exact absurd h1 h
  · exact h
private lemma dlog241_no_K3 :
    N1_241.all (fun a => N1_241.all (fun b =>
      if a < b ∧ dlog241 ((b + 241 - a) % 241) % 3 = 0 then
        N1_241.all (fun c => decide (¬ (b < c ∧ dlog241 ((c + 241 - a) % 241) % 3 = 0 ∧ dlog241 ((c + 241 - b) % 241) % 3 = 0)))
      else true)) = true := by decide

/-- **Cubic-Residue `K_241` 3-Color `K_5`-Free — `241^{1/3} = 6.22308^k`.** -/
private lemma cubic241_k5_free :
    ∃ col : Fin 241 → Fin 241 → Fin 3,
      IsSymmK 241 3 col ∧ ∀ c : Fin 3, ¬ HasMonoCliqueK 241 3 col c 5 := by
  have : Fact (Nat.Prime 241) := ⟨p241_prime⟩
  apply cyclotomic_affine_reduce 241 3 5 (by omega) (by omega) (7 : ZMod 241) g241_ne dlog241 N1_241
    dlog241_pow dlog241_step dlog241_neg dlog241_N1
  intro t htinj htmem htdiff
  have hne : ∀ i j : Fin 3, i ≠ j → (t i).val ≠ (t j).val := fun i j hij e => hij (htinj (ZMod.val_injective 241 e))
  have hsub : ∀ i j : Fin 3, (t j - t i).val = ((t j).val + 241 - (t i).val) % 241 := by
    intro i j
    have hz : t i ≠ 0 := fun h => by have := htmem i; rw [h, ZMod.val_zero] at this; exact absurd this (by decide)
    have hv : (t j - t i).val = ((t j).val + (241 - (t i).val)) % 241 := by rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]; simp [hz]
    have hlt := (t i).val_lt; rw [hv, show (t j).val + (241 - (t i).val) = (t j).val + 241 - (t i).val by omega]
  have hkill : ∀ i j k : Fin 3, (t i).val < (t j).val → (t j).val < (t k).val → False := by
    intro i j k hij hjk
    have ne_ij : i ≠ j := fun e => by rw [e] at hij; omega
    have ne_ik : i ≠ k := fun e => by rw [e] at hij; omega
    have ne_jk : j ≠ k := fun e => by rw [e] at hjk; omega
    have eij := htdiff i j ne_ij; rw [hsub] at eij
    have eik := htdiff i k ne_ik; rw [hsub] at eik
    have ejk := htdiff j k ne_jk; rw [hsub] at ejk
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp dlog241_no_K3 (t i).val (htmem i)) (t j).val (htmem j)
    simp only [hij, eij, and_self, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 (t k).val (htmem k)
    rw [decide_eq_true_eq] at h2
    exact h2 ⟨hjk, eik, ejk⟩
  have n01 := hne 0 1 (by decide); have n02 := hne 0 2 (by decide); have n12 := hne 1 2 (by decide)
  rcases lt_or_gt_of_ne n01 with h01 | h10 <;> rcases lt_or_gt_of_ne n02 with h02 | h20 <;> rcases lt_or_gt_of_ne n12 with h12 | h21
  · exact hkill 0 1 2 h01 h12
  · exact hkill 0 2 1 h02 h21
  · omega
  · exact hkill 2 0 1 h20 h01
  · exact hkill 1 0 2 h10 h02
  · omega
  · exact hkill 1 2 0 h12 h20
  · exact hkill 2 1 0 h21 h10

private lemma k5_241_pow (t : ℕ) (ht : 1 ≤ t) :
    ∃ col : Fin (241 ^ t) → Fin (241 ^ t) → Fin (3 * t),
      IsSymmK (241 ^ t) (3 * t) col ∧ ∀ c : Fin (3 * t), ¬ HasMonoCliqueK (241 ^ t) (3 * t) col c 5 := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simpa using cubic241_k5_free
    | succ t' =>
      obtain ⟨cPrev, hsPrev, hnPrev⟩ := ih (by omega)
      obtain ⟨c241, hs241, hn241⟩ := cubic241_k5_free
      have hprod := clique_free_product 241 (241 ^ (t' + 1)) 3 (3 * (t' + 1)) 5
        (Nat.pow_pos (by omega)) (by omega) c241 hs241 hn241 cPrev hsPrev hnPrev
      rw [show 241 * 241 ^ (t' + 1) = 241 ^ (t' + 2) by ring,
          show 3 + 3 * (t' + 1) = 3 * (t' + 2) by ring] at hprod
      exact hprod

/-- **`6.22308^k` all-`k` Multicolor `K_5` Ramsey Tower.** -/
private lemma k5_ramsey_all_k_base6223 (k : ℕ) (hk : 1 ≤ k) :
    ∃ col : Fin (241 ^ (k / 3) * (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37)) →
            Fin (241 ^ (k / 3) * (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoCliqueK _ k col c 5 := by
  by_cases hlt3 : k < 3
  · have hq : k / 3 = 0 := by omega
    rw [hq, pow_zero, one_mul]
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · simpa using clique_free_1color 5 (by omega)
    · simpa using paley37_k5_free
  · obtain ⟨c0, hs0, hn0⟩ := k5_241_pow (k / 3) (by omega)
    have hrm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrm with h0 | h1 | h2
    · rw [show (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37) = 1 by rw [h0]; rfl, mul_one]
      have hres := (⟨c0, hs0, hn0⟩ : ∃ col : Fin (241 ^ (k / 3)) → Fin (241 ^ (k / 3)) → Fin (3 * (k / 3)),
        IsSymmK _ _ col ∧ ∀ c, ¬ HasMonoCliqueK _ _ col c 5)
      rw [show 3 * (k / 3) = k by omega] at hres; exact hres
    · rw [show (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37) = 4 by split_ifs <;> omega]
      obtain ⟨c1, hs1, hn1⟩ := clique_free_1color 5 (by omega)
      have hprod := clique_free_product (241 ^ (k / 3)) 4 (3 * (k / 3)) 1 5 (by omega) (by omega) c0 hs0 hn0 c1 hs1 hn1
      rw [show 3 * (k / 3) + 1 = k by omega] at hprod; exact hprod
    · rw [show (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37) = 37 by split_ifs <;> omega]
      obtain ⟨c2, hs2, hn2⟩ := paley37_k5_free
      have hprod := clique_free_product (241 ^ (k / 3)) 37 (3 * (k / 3)) 2 5 (by omega) (by omega) c0 hs0 hn0 c2 hs2 hn2
      rw [show 3 * (k / 3) + 2 = k by omega] at hprod; exact hprod

/-- **`6.22308^k` all-`k` `p ≥ 4` Generalized Book Tower.** -/
private lemma gen_book_p4_all_k_base6223 (p k n : ℕ) (hp : 4 ≤ p) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (241 ^ ((k - 1) / 3) * (if (k - 1) % 3 = 0 then 1 else if (k - 1) % 3 = 1 then 4 else 37) * (n + p - 1)) →
            Fin (241 ^ ((k - 1) / 3) * (if (k - 1) % 3 = 0 then 1 else if (k - 1) % 3 = 1 then 4 else 37) * (n + p - 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoGenBookPK _ k col c p n := by
  obtain ⟨c1, hs1, hn1⟩ := k5_ramsey_all_k_base6223 (k - 1) (by omega)
  have hres := gen_book_p_of_clique_free _ (k - 1) p n (by omega) hn c1 hs1
    (fun c => clique_free_mono (show 5 ≤ p + 1 by omega) (hn1 c))
  rw [show k - 1 + 1 = k by omega] at hres; exact hres

/-! ## Part 5: `10.04988^k` `K_6`-Free Paley `K_101` Towers. -/

private def N1_101 : List ℕ := [5, 6, 14, 17, 20, 21, 22, 23, 24, 25, 31, 37, 65, 71, 77, 78, 79, 80, 81, 82, 85, 88, 96, 97]
private lemma p101_prime : Nat.Prime 101 := by norm_num
private lemma g101_ne : (2 : ZMod 101) ≠ 0 := by decide
private lemma dlog101_pow_b : allBin8 8 0 (fun n => if n < 101 then decide ((n : ZMod 101) = 0 ∨ (2 : ZMod 101) ^ (dlog101 (n : ZMod 101).val) = (n : ZMod 101)) else true) = true := by decide
private lemma dlog101_step_b : allBin8 8 0 (fun n => if n < 101 then decide ((n : ZMod 101) = 0 ∨ dlog101 ((2 : ZMod 101) * (n : ZMod 101)).val % 2 = (dlog101 (n : ZMod 101).val + 1) % 2) else true) = true := by decide
private lemma dlog101_neg_b : allBin8 8 0 (fun n => if n < 101 then decide ((n : ZMod 101) = 0 ∨ dlog101 (-(n : ZMod 101)).val % 2 = dlog101 (n : ZMod 101).val % 2) else true) = true := by decide
private lemma dlog101_N1_b : allBin8 8 0 (fun n => if n < 101 then decide ((n : ZMod 101) = 0 ∨ (n : ZMod 101) = 1 ∨ dlog101 (n : ZMod 101).val % 2 ≠ 0 ∨ dlog101 ((n : ZMod 101) - 1).val % 2 ≠ 0 ∨ (n : ZMod 101).val ∈ N1_101) else true) = true := by decide
private lemma dlog101_pow : ∀ x : ZMod 101, x ≠ 0 → (2 : ZMod 101) ^ (dlog101 x.val) = x := fun x hx => by
  have := allBin8_spec 8 0 _ dlog101_pow_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog101_step : ∀ x : ZMod 101, x ≠ 0 → dlog101 ((2 : ZMod 101) * x).val % 2 = (dlog101 x.val + 1) % 2 := fun x hx => by
  have := allBin8_spec 8 0 _ dlog101_step_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog101_neg : ∀ x : ZMod 101, x ≠ 0 → dlog101 (-x).val % 2 = dlog101 x.val % 2 := fun x hx => by
  have := allBin8_spec 8 0 _ dlog101_neg_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this; exact this.resolve_left hx
private lemma dlog101_N1 : ∀ x : ZMod 101, x ≠ 0 → x ≠ 1 → dlog101 x.val % 2 = 0 → dlog101 (x - 1).val % 2 = 0 → x.val ∈ N1_101 := fun x hx0 hx1 h0 h1 => by
  have := allBin8_spec 8 0 _ dlog101_N1_b x.val (Nat.zero_le _) (by have := x.val_lt; omega); simp only [x.val_lt, ↓reduceIte, ZMod.natCast_zmod_val] at this; rw [decide_eq_true_eq] at this
  rcases this with h | h | h | h | h
  · exact absurd h hx0
  · exact absurd h hx1
  · exact absurd h0 h
  · exact absurd h1 h
  · exact h
private lemma dlog101_no_K4 :
    N1_101.all (fun a => N1_101.all (fun b =>
      if a < b ∧ dlog101 ((b + 101 - a) % 101) % 2 = 0 then
        N1_101.all (fun c =>
          if b < c ∧ dlog101 ((c + 101 - a) % 101) % 2 = 0 ∧ dlog101 ((c + 101 - b) % 101) % 2 = 0 then
            N1_101.all (fun d => decide (¬ (c < d ∧ dlog101 ((d + 101 - a) % 101) % 2 = 0 ∧
                                            dlog101 ((d + 101 - b) % 101) % 2 = 0 ∧ dlog101 ((d + 101 - c) % 101) % 2 = 0)))
          else true)
      else true)) = true := by decide

/-- **Paley `K_101` 2-Color `K_6`-Free — `101^{1/2} = 10.04988^k`.** -/
private lemma paley101_k6_free :
    ∃ col : Fin 101 → Fin 101 → Fin 2,
      IsSymmK 101 2 col ∧ ∀ c : Fin 2, ¬ HasMonoCliqueK 101 2 col c 6 := by
  have : Fact (Nat.Prime 101) := ⟨p101_prime⟩
  apply cyclotomic_affine_reduce 101 2 6 (by omega) (by omega) (2 : ZMod 101) g101_ne dlog101 N1_101
    dlog101_pow dlog101_step dlog101_neg dlog101_N1
  intro t htinj htmem htdiff
  have hsub : ∀ i j : Fin 4, (t j - t i).val = ((t j).val + 101 - (t i).val) % 101 := by
    intro i j
    have hz : t i ≠ 0 := fun h => by have := htmem i; rw [h, ZMod.val_zero] at this; exact absurd this (by decide)
    have hv : (t j - t i).val = ((t j).val + (101 - (t i).val)) % 101 := by rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]; simp [hz]
    have hlt := (t i).val_lt; rw [hv, show (t j).val + (101 - (t i).val) = (t j).val + 101 - (t i).val by omega]
  let S : Finset ℕ := Finset.univ.image (fun i : Fin 4 => (t i).val)
  have hval_inj : Function.Injective (fun i : Fin 4 => (t i).val) :=
    fun i j e => htinj (ZMod.val_injective 101 e)
  have hScard : S.card = 4 := by
    dsimp only [S]; rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin 4 ↪o ℕ := S.orderEmbOfFin hScard
  have hmem_emb : ∀ r : Fin 4, ∃ i : Fin 4, (t i).val = emb r := by
    intro r
    have hm : emb r ∈ S := Finset.orderEmbOfFin_mem S hScard r
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hmem_emb 0; obtain ⟨i1, hi1⟩ := hmem_emb 1
  obtain ⟨i2, hi2⟩ := hmem_emb 2; obtain ⟨i3, hi3⟩ := hmem_emb 3
  have h01 : (t i0).val < (t i1).val := by rw [hi0, hi1]; exact emb.strictMono (by decide)
  have h12 : (t i1).val < (t i2).val := by rw [hi1, hi2]; exact emb.strictMono (by decide)
  have h23 : (t i2).val < (t i3).val := by rw [hi2, hi3]; exact emb.strictMono (by decide)
  have e01 := htdiff i0 i1 (fun e => by rw [e] at h01; omega); rw [hsub] at e01
  have e02 := htdiff i0 i2 (fun e => by rw [e] at h01; omega); rw [hsub] at e02
  have e03 := htdiff i0 i3 (fun e => by rw [e] at h01; omega); rw [hsub] at e03
  have e12 := htdiff i1 i2 (fun e => by rw [e] at h12; omega); rw [hsub] at e12
  have e13 := htdiff i1 i3 (fun e => by rw [e] at h12; omega); rw [hsub] at e13
  have e23 := htdiff i2 i3 (fun e => by rw [e] at h23; omega); rw [hsub] at e23
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp dlog101_no_K4 (t i0).val (htmem i0)) (t i1).val (htmem i1)
  simp only [h01, e01, and_self, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 (t i2).val (htmem i2)
  simp only [h12, e02, e12, and_self, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (t i3).val (htmem i3)
  rw [decide_eq_true_eq] at h3
  exact h3 ⟨h23, e03, e13, e23⟩

private lemma k6_101_pow (t : ℕ) (ht : 1 ≤ t) :
    ∃ col : Fin (101 ^ t) → Fin (101 ^ t) → Fin (2 * t),
      IsSymmK (101 ^ t) (2 * t) col ∧ ∀ c : Fin (2 * t), ¬ HasMonoCliqueK (101 ^ t) (2 * t) col c 6 := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simpa using paley101_k6_free
    | succ t' =>
      obtain ⟨cPrev, hsPrev, hnPrev⟩ := ih (by omega)
      obtain ⟨c101, hs101, hn101⟩ := paley101_k6_free
      have hprod := clique_free_product 101 (101 ^ (t' + 1)) 2 (2 * (t' + 1)) 6
        (Nat.pow_pos (by omega)) (by omega) c101 hs101 hn101 cPrev hsPrev hnPrev
      rw [show 101 * 101 ^ (t' + 1) = 101 ^ (t' + 2) by ring,
          show 2 + 2 * (t' + 1) = 2 * (t' + 2) by ring] at hprod
      exact hprod

/-- **`10.04988^k` all-`k` Multicolor `K_6` Ramsey Tower.** -/
private lemma k6_ramsey_all_k_base1005 (k : ℕ) (hk : 1 ≤ k) :
    ∃ col : Fin (101 ^ (k / 2) * (if k % 2 = 0 then 1 else 5)) →
            Fin (101 ^ (k / 2) * (if k % 2 = 0 then 1 else 5)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoCliqueK _ k col c 6 := by
  by_cases hlt2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1; simpa using clique_free_1color 6 (by omega)
  · obtain ⟨c0, hs0, hn0⟩ := k6_101_pow (k / 2) (by omega)
    by_cases h0 : k % 2 = 0
    · rw [show (if k % 2 = 0 then 1 else 5) = 1 by split_ifs; rfl, mul_one]
      have hres := (⟨c0, hs0, hn0⟩ : ∃ col : Fin (101 ^ (k / 2)) → Fin (101 ^ (k / 2)) → Fin (2 * (k / 2)),
        IsSymmK _ _ col ∧ ∀ c, ¬ HasMonoCliqueK _ _ col c 6)
      rw [show 2 * (k / 2) = k by omega] at hres; exact hres
    · rw [show (if k % 2 = 0 then 1 else 5) = 5 by split_ifs; omega]
      obtain ⟨c1, hs1, hn1⟩ := clique_free_1color 6 (by omega)
      have hprod := clique_free_product (101 ^ (k / 2)) 5 (2 * (k / 2)) 1 6 (by omega) (by omega) c0 hs0 hn0 c1 hs1 hn1
      rw [show 2 * (k / 2) + 1 = k by omega] at hprod; exact hprod



/-! ## Part 6: 3-Uniform Hypergraph Erdős–Hajnal Stepping-Up (`R_{2k}^{(3)}(q+1) ≥ 2^{R_k(q)-1} + 1`) -/

def IsSymm3K (N K : ℕ) (H : Fin N → Fin N → Fin N → Fin K) : Prop :=
  (∀ x y z, H x y z = H y x z) ∧ (∀ x y z, H x y z = H x z y)

def HasMonoHyperClique3K (N K : ℕ) (H : Fin N → Fin N → Fin N → Fin K) (c : Fin K) (q : ℕ) : Prop :=
  ∃ s : Fin q → Fin N, Function.Injective s ∧
    ∀ i j l : Fin q, i ≠ j → i ≠ l → j ≠ l → H (s i) (s j) (s l) = c

private lemma nat_eq_of_testBit_lt {M a b : ℕ} (ha : a < 2 ^ M) (hb : b < 2 ^ M)
    (h : ∀ i : Fin M, a.testBit i.1 = b.testBit i.1) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < M
  · exact h ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

private lemma nat_lt_of_highest_diff_bit {M a b m : ℕ} (_ha : a < 2 ^ M) (_hb : b < 2 ^ M) (_hm : m < M)
    (hhi : ∀ i : ℕ, m < i → a.testBit i = b.testBit i)
    (ham : a.testBit m = false) (hbm : b.testBit m = true) : a < b := by
  have hdiv_eq : a / 2 ^ (m + 1) = b / 2 ^ (m + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    rw [Nat.add_comm]; exact hhi (m + 1 + j) (by omega)
  have hmod_a : (a / 2 ^ m) % 2 = 0 := by
    have := @Nat.testBit_eq_decide_div_mod_eq m a
    rw [ham] at this
    have hne : (a / 2 ^ m) % 2 ≠ 1 := by intro h1; simp [h1] at this
    omega
  have hmod_b : (b / 2 ^ m) % 2 = 1 := by
    have := @Nat.testBit_eq_decide_div_mod_eq m b
    rw [hbm] at this
    simpa using this.symm
  have hda : a / 2 ^ m = 2 * (a / 2 ^ (m + 1)) := by
    have h1 : a / 2 ^ (m + 1) = (a / 2 ^ m) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [h1]; omega
  have hdb : b / 2 ^ m = 2 * (b / 2 ^ (m + 1)) + 1 := by
    have h1 : b / 2 ^ (m + 1) = (b / 2 ^ m) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [h1]; omega
  have hdiv_lt : a / 2 ^ m < b / 2 ^ m := by omega
  have h2m : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have ea := Nat.div_add_mod a (2 ^ m)
  have eb := Nat.div_add_mod b (2 ^ m)
  have hma := Nat.mod_lt a h2m
  have hmb := Nat.mod_lt b h2m
  have hmul : 2 ^ m * (a / 2 ^ m) + 2 ^ m ≤ 2 ^ m * (b / 2 ^ m) := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hdiv_lt
  omega

private def diffBits (M : ℕ) (a b : Fin (2 ^ M)) : Finset (Fin M) :=
  Finset.univ.filter (fun i : Fin M => a.1.testBit i.1 ≠ b.1.testBit i.1)

private lemma diffBits_nonempty {M : ℕ} {a b : Fin (2 ^ M)} (hab : a ≠ b) :
    (diffBits M a b).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hab; apply Fin.ext
  apply nat_eq_of_testBit_lt a.2 b.2
  intro i
  by_contra hne
  have hm : i ∈ diffBits M a b := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  rw [hemp] at hm; exact Finset.notMem_empty i hm

private def bitDelta (M : ℕ) (a b : Fin (2 ^ M)) (hM : 0 < M) : Fin M :=
  if h : a = b then ⟨0, hM⟩
  else (diffBits M a b).max' (diffBits_nonempty h)

private lemma bitDelta_spec {M : ℕ} (hM : 0 < M) {a b : Fin (2 ^ M)} (hab : a.1 < b.1) :
    let m := bitDelta M a b hM
    a.1.testBit m.1 = false ∧ b.1.testBit m.1 = true ∧
    ∀ i : ℕ, m.1 < i → a.1.testBit i = b.1.testBit i := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have hm_eq : bitDelta M a b hM = (diffBits M a b).max' (diffBits_nonempty hne) := by
    dsimp only [bitDelta]; simp [hne]
  set m := bitDelta M a b hM
  have hm_mem : m ∈ diffBits M a b := by rw [hm_eq]; exact Finset.max'_mem _ _
  have hm_diff : a.1.testBit m.1 ≠ b.1.testBit m.1 := (Finset.mem_filter.mp hm_mem).2
  have hhi : ∀ i : ℕ, m.1 < i → a.1.testBit i = b.1.testBit i := by
    intro i hi
    by_cases him : i < M
    · by_contra hdi
      have hm2 : (⟨i, him⟩ : Fin M) ∈ diffBits M a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
      have hle : (⟨i, him⟩ : Fin M) ≤ m := by rw [hm_eq]; exact Finset.le_max' _ _ hm2
      have : i ≤ m.1 := hle; omega
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.2 (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2 (Nat.pow_le_pow_right (by omega) (by omega)))]
  cases ha : a.1.testBit m.1 <;> cases hb : b.1.testBit m.1
  · exact absurd (ha.trans hb.symm) hm_diff
  · exact ⟨ha, hb, hhi⟩
  · exfalso
    have hlt := nat_lt_of_highest_diff_bit b.2 a.2 m.2 (fun i hi => (hhi i hi).symm) hb ha
    omega
  · exact absurd (ha.trans hb.symm) hm_diff

private lemma bitDelta_step_props {M : ℕ} (hM : 0 < M) {x y z : Fin (2 ^ M)}
    (hxy : x.1 < y.1) (hyz : y.1 < z.1) :
    bitDelta M x y hM ≠ bitDelta M y z hM ∧
    bitDelta M x z hM = max (bitDelta M x y hM) (bitDelta M y z hM) := by
  obtain ⟨hx1, hy1, hhi1⟩ := bitDelta_spec hM hxy
  obtain ⟨hy2, hz2, hhi2⟩ := bitDelta_spec hM hyz
  have hxz : x.1 < z.1 := lt_trans hxy hyz
  obtain ⟨hx3, hz3, hhi3⟩ := bitDelta_spec hM hxz
  have hne : bitDelta M x y hM ≠ bitDelta M y z hM := by
    intro heq; rw [heq] at hy1; rw [hy1] at hy2; exact Bool.noConfusion hy2
  refine ⟨hne, ?_⟩
  set d1 := bitDelta M x y hM
  set d2 := bitDelta M y z hM
  set d3 := bitDelta M x z hM
  have hle_max : d3 ≤ max d1 d2 := by
    by_contra hgt; push Not at hgt
    have h1 : d1.1 < d3.1 := lt_of_le_of_lt (le_max_left d1 d2) hgt
    have h2 : d2.1 < d3.1 := lt_of_le_of_lt (le_max_right d1 d2) hgt
    have heq := (hhi1 d3.1 h1).trans (hhi2 d3.1 h2)
    rw [hx3, hz3] at heq; exact Bool.noConfusion heq
  have hmax_le : max d1 d2 ≤ d3 := by
    by_contra hlt; push Not at hlt
    have hdiff_max : x.1.testBit (max d1 d2).1 ≠ z.1.testBit (max d1 d2).1 := by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hmx : max d1 d2 = d2 := max_eq_right (le_of_lt h12)
        rw [hmx, hhi1 d2.1 h12, hy2, hz2]; decide
      · have hmx : max d1 d2 = d1 := max_eq_left (le_of_lt h21)
        rw [hmx, ← hhi2 d1.1 h21, hx1, hy1]; decide
    exact hdiff_max (hhi3 (max d1 d2).1 hlt)
  exact le_antisymm hle_max hmax_le

/-- **3-Uniform Hypergraph Erdős–Hajnal Stepping-Up Theorem.** -/
theorem hyper3_stepping_up_2k (M k q : ℕ) (hM : 1 ≤ M) (_hk : 1 ≤ k) (hq : 3 ≤ q)
    (g : Fin M → Fin M → Fin k) (hsg : IsSymmK M k g)
    (hng : ∀ c : Fin k, ¬ HasMonoCliqueK M k g c q) :
    ∃ H : Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 * k),
      IsSymm3K (2 ^ M) (2 * k) H ∧ ∀ c : Fin (2 * k), ¬ HasMonoHyperClique3K (2 ^ M) (2 * k) H c (q + 1) := by
  have hMpos : 0 < M := by omega
  let orderedH : Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 * k) := fun a b c =>
    let d1 := bitDelta M a b hMpos
    let d2 := bitDelta M b c hMpos
    if d1.1 < d2.1 then ⟨(g d1 d2).1, by have := (g d1 d2).2; omega⟩
    else ⟨k + (g d1 d2).1, by have := (g d1 d2).2; omega⟩
  have orderedH_val : ∀ a b e, (orderedH a b e).1 =
      if (bitDelta M a b hMpos).1 < (bitDelta M b e hMpos).1 then (g (bitDelta M a b hMpos) (bitDelta M b e hMpos)).1
      else k + (g (bitDelta M a b hMpos) (bitDelta M b e hMpos)).1 := fun a b e => by
    dsimp only [orderedH]; split_ifs <;> rfl
  let sort3 : Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 ^ M) × Fin (2 ^ M) × Fin (2 ^ M) :=
    fun x y z =>
      let a := min x (min y z)
      let c := max x (max y z)
      let b := max (min x y) (min (max x y) z)
      (a, b, c)
  let H : Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 ^ M) → Fin (2 * k) := fun x y z =>
    let t := sort3 x y z
    orderedH t.1 t.2.1 t.2.2
  have hsort_xy : ∀ x y z, sort3 x y z = sort3 y x z := by
    intro x y z; dsimp only [sort3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← min_assoc, min_comm x y, min_assoc]
    · rw [min_comm x y, max_comm x y]
    · rw [← max_assoc, max_comm x y, max_assoc]
  have hsort_yz : ∀ x y z, sort3 x y z = sort3 x z y := by
    intro x y z; dsimp only [sort3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [min_comm y z]
    · apply le_antisymm <;> simp only [le_max_iff, max_le_iff, le_min_iff, min_le_iff] <;>
        rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;> rcases le_total x z with hxz | hzx <;>
        simp_all
    · rw [max_comm y z]
  have hsort_asc : ∀ x y z : Fin (2 ^ M), x ≤ y → y ≤ z → sort3 x y z = (x, y, z) := by
    intro x y z hxy hyz; have hxz := le_trans hxy hyz
    dsimp only [sort3]
    simp only [min_eq_left hyz, min_eq_left hxy, max_eq_right hyz, max_eq_right hxz, max_eq_right hxy]
  refine ⟨H, ⟨fun x y z => by dsimp only [H]; rw [hsort_xy], fun x y z => by dsimp only [H]; rw [hsort_yz]⟩, ?_⟩
  intro c ⟨s, hsinj, hsc⟩
  let S : Finset (Fin (2 ^ M)) := Finset.univ.image s
  have hScard : S.card = q + 1 := by
    dsimp only [S]; rw [Finset.card_image_of_injective _ hsinj, Finset.card_univ, Fintype.card_fin]
  let v : Fin (q + 1) ↪o Fin (2 ^ M) := S.orderEmbOfFin hScard
  have hv_col : ∀ i j l : Fin (q + 1), i < j → j < l → orderedH (v i) (v j) (v l) = c := by
    intro i j l hij hjl
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard i)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard j)
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard l)
    have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd (v.injective ha.symm) (ne_of_lt hij)
    have hae : a ≠ e := fun h => by rw [h, he] at ha; exact absurd (v.injective ha.symm) (ne_of_lt (lt_trans hij hjl))
    have hbe : b ≠ e := fun h => by rw [h, he] at hb; exact absurd (v.injective hb.symm) (ne_of_lt hjl)
    have hH := hsc a b e hab hae hbe
    rw [ha, hb, he] at hH; dsimp only [H] at hH
    rw [hsort_asc _ _ _ (le_of_lt (v.strictMono hij)) (le_of_lt (v.strictMono hjl))] at hH
    exact hH
  let d : Fin q → Fin M := fun i => bitDelta M (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) hMpos
  by_cases hc : c.1 < k
  · have hinc_step : ∀ i : ℕ, (hi : i + 1 < q) → (d ⟨i, by omega⟩).1 < (d ⟨i + 1, hi⟩).1 := by
      intro i hi
      have htr := hv_col ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (by show i < i + 1; omega) (by show i + 1 < i + 2; omega)
      dsimp only [orderedH] at htr
      by_cases hlt : (d ⟨i, by omega⟩).1 < (d ⟨i + 1, hi⟩).1
      · exact hlt
      · dsimp only [d] at hlt; simp only [hlt, ↓reduceIte] at htr
        have hv : k + (g _ _).1 = c.1 := congrArg Fin.val htr; omega
    have hinc : ∀ i j : Fin q, i.1 < j.1 → (d i).1 < (d j).1 := by
      intro i j hij
      obtain ⟨r, hr⟩ : ∃ r, j.1 = i.1 + 1 + r := ⟨j.1 - i.1 - 1, by omega⟩
      induction r generalizing j with
      | zero =>
        have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]; exact hinc_step i.1 (by omega)
      | succ r ih =>
        have hprev := ih ⟨i.1 + 1 + r, by omega⟩ (by dsimp only; omega) rfl
        have hstep := hinc_step (i.1 + 1 + r) (by omega)
        have hj : j = ⟨i.1 + 1 + r + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]; exact lt_trans hprev hstep
    have hspan_inc : ∀ a b : ℕ, (ha : a < b) → (hb : b ≤ q) →
        bitDelta M (v ⟨a, by omega⟩) (v ⟨b, by omega⟩) hMpos = d ⟨b - 1, by omega⟩ := by
      intro a b ha hb
      obtain ⟨r, hr⟩ : ∃ r, b = a + 1 + r := ⟨b - a - 1, by omega⟩
      induction r generalizing b with
      | zero =>
        have hb1 : b = a + 1 := by omega
        subst hb1; rfl
      | succ r ih =>
        have hprev := ih (a + 1 + r) (by omega) (by omega) rfl
        have h1 : (v ⟨a, by omega⟩).1 < (v ⟨a + 1 + r, by omega⟩).1 := v.strictMono (by show a < a + 1 + r; omega)
        have h2 : (v ⟨a + 1 + r, by omega⟩).1 < (v ⟨b, by omega⟩).1 := v.strictMono (by show a + 1 + r < b; omega)
        have hmax := (bitDelta_step_props hMpos h1 h2).2
        rw [hmax, hprev]
        have hlt : d ⟨a + 1 + r - 1, by omega⟩ < d ⟨b - 1, by omega⟩ :=
          hinc ⟨a + 1 + r - 1, by omega⟩ ⟨b - 1, by omega⟩ (by dsimp only; omega)
        have hlast : bitDelta M (v ⟨a + 1 + r, by omega⟩) (v ⟨b, by omega⟩) hMpos = d ⟨b - 1, by omega⟩ := by
          dsimp only [d]; congr 1
          · exact congrArg v (Fin.ext (by dsimp only; omega))
          · exact congrArg v (Fin.ext (by dsimp only; omega))
        rw [hlast, max_eq_right (le_of_lt hlt)]
    apply hng ⟨c.1, hc⟩
    refine ⟨d, fun i j hij => ?_, fun i j hne => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h1 | h2
      · have := hinc i j h1; rw [hij] at this; omega
      · have := hinc j i h2; rw [hij] at this; omega
    · rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hij | hji
      · have htr := hv_col ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
          (by show i.1 < i.1 + 1; omega) (by show i.1 + 1 < j.1 + 1; omega)
        have hsp := hspan_inc (i.1 + 1) (j.1 + 1) (by omega) (by omega)
        have hdj : (⟨j.1 + 1 - 1, by omega⟩ : Fin q) = j := Fin.ext (by dsimp only; omega)
        rw [hdj] at hsp
        have hlt : (d i).1 < (d j).1 := hinc i j hij
        have htrv : (if (d i).1 < (d j).1 then (g (d i) (d j)).1 else k + (g (d i) (d j)).1) = c.1 := by
          have hv := congrArg Fin.val htr; rw [orderedH_val, hsp] at hv; exact hv
        simp only [hlt, ↓reduceIte] at htrv; exact Fin.ext htrv
      · rw [hsg]
        have htr := hv_col ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩
          (by show j.1 < j.1 + 1; omega) (by show j.1 + 1 < i.1 + 1; omega)
        have hsp := hspan_inc (j.1 + 1) (i.1 + 1) (by omega) (by omega)
        have hdi : (⟨i.1 + 1 - 1, by omega⟩ : Fin q) = i := Fin.ext (by dsimp only; omega)
        rw [hdi] at hsp
        have hlt : (d j).1 < (d i).1 := hinc j i hji
        have htrv : (if (d j).1 < (d i).1 then (g (d j) (d i)).1 else k + (g (d j) (d i)).1) = c.1 := by
          have hv := congrArg Fin.val htr; rw [orderedH_val, hsp] at hv; exact hv
        simp only [hlt, ↓reduceIte] at htrv; exact Fin.ext htrv
  · have hdec_step : ∀ i : ℕ, (hi : i + 1 < q) → (d ⟨i + 1, hi⟩).1 < (d ⟨i, by omega⟩).1 := by
      intro i hi
      have htr := hv_col ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (by show i < i + 1; omega) (by show i + 1 < i + 2; omega)
      have h1 : (v ⟨i, by omega⟩).1 < (v ⟨i + 1, by omega⟩).1 := v.strictMono (by show i < i + 1; omega)
      have h2 : (v ⟨i + 1, by omega⟩).1 < (v ⟨i + 2, by omega⟩).1 := v.strictMono (by show i + 1 < i + 2; omega)
      have hne_d := (bitDelta_step_props hMpos h1 h2).1
      dsimp only [orderedH] at htr
      by_cases hlt : (d ⟨i, by omega⟩).1 < (d ⟨i + 1, hi⟩).1
      · dsimp only [d] at hlt; simp only [hlt, ↓reduceIte] at htr
        have hv : (g _ _).1 = c.1 := congrArg Fin.val htr
        have := (g (bitDelta M (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) hMpos) (bitDelta M (v ⟨i + 1, by omega⟩) (v ⟨i + 2, by omega⟩) hMpos)).2
        omega
      · have hne_val : (d ⟨i, by omega⟩).1 ≠ (d ⟨i + 1, hi⟩).1 := fun e => hne_d (Fin.ext e)
        omega
    have hdec : ∀ i j : Fin q, i.1 < j.1 → (d j).1 < (d i).1 := by
      intro i j hij
      obtain ⟨r, hr⟩ : ∃ r, j.1 = i.1 + 1 + r := ⟨j.1 - i.1 - 1, by omega⟩
      induction r generalizing j with
      | zero =>
        have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]; exact hdec_step i.1 (by omega)
      | succ r ih =>
        have hprev := ih ⟨i.1 + 1 + r, by omega⟩ (by dsimp only; omega) rfl
        have hstep := hdec_step (i.1 + 1 + r) (by omega)
        have hj : j = ⟨i.1 + 1 + r + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]; exact lt_trans hstep hprev
    have hspan_dec : ∀ a b : ℕ, (ha : a < b) → (hb : b ≤ q) →
        bitDelta M (v ⟨a, by omega⟩) (v ⟨b, by omega⟩) hMpos = d ⟨a, by omega⟩ := by
      intro a b ha hb
      obtain ⟨r, hr⟩ : ∃ r, b = a + 1 + r := ⟨b - a - 1, by omega⟩
      induction r generalizing b with
      | zero =>
        have hb1 : b = a + 1 := by omega
        subst hb1; rfl
      | succ r ih =>
        have hprev := ih (a + 1 + r) (by omega) (by omega) rfl
        have h1 : (v ⟨a, by omega⟩).1 < (v ⟨a + 1 + r, by omega⟩).1 := v.strictMono (by show a < a + 1 + r; omega)
        have h2 : (v ⟨a + 1 + r, by omega⟩).1 < (v ⟨b, by omega⟩).1 := v.strictMono (by show a + 1 + r < b; omega)
        have hmax := (bitDelta_step_props hMpos h1 h2).2
        rw [hmax, hprev]
        have hlast : bitDelta M (v ⟨a + 1 + r, by omega⟩) (v ⟨b, by omega⟩) hMpos = d ⟨a + 1 + r, by omega⟩ := by
          dsimp only [d]
          have hb' : (⟨b, by omega⟩ : Fin (q + 1)) = ⟨a + 1 + r + 1, by omega⟩ := Fin.ext (by omega)
          rw [hb']
        have hlt : d ⟨a + 1 + r, by omega⟩ < d ⟨a, by omega⟩ :=
          hdec ⟨a, by omega⟩ ⟨a + 1 + r, by omega⟩ (by dsimp only; omega)
        rw [hlast, max_eq_left (le_of_lt hlt)]
    apply hng ⟨c.1 - k, by omega⟩
    refine ⟨d, fun i j hij => ?_, fun i j hne => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h1 | h2
      · have := hdec i j h1; rw [hij] at this; omega
      · have := hdec j i h2; rw [hij] at this; omega
    · rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hij | hji
      · have htr := hv_col ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
          (by show i.1 < j.1; omega) (by show j.1 < j.1 + 1; omega)
        have hsp := hspan_dec i.1 j.1 hij (by omega)
        have hgt : ¬ (d i).1 < (d j).1 := by have := hdec i j hij; omega
        have htrv : (if (d i).1 < (d j).1 then (g (d i) (d j)).1 else k + (g (d i) (d j)).1) = c.1 := by
          have hv := congrArg Fin.val htr; rw [orderedH_val, hsp] at hv; exact hv
        simp only [hgt, ↓reduceIte] at htrv; exact Fin.ext (by dsimp only; omega)
      · rw [hsg]
        have htr := hv_col ⟨j.1, by omega⟩ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
          (by show j.1 < i.1; omega) (by show i.1 < i.1 + 1; omega)
        have hsp := hspan_dec j.1 i.1 hji (by omega)
        have hgt : ¬ (d j).1 < (d i).1 := by have := hdec j i hji; omega
        have htrv : (if (d j).1 < (d i).1 then (g (d j) (d i)).1 else k + (g (d j) (d i)).1) = c.1 := by
          have hv := congrArg Fin.val htr; rw [orderedH_val, hsp] at hv; exact hv
        simp only [hgt, ↓reduceIte] at htrv; exact Fin.ext (by dsimp only; omega)

/-- **Double-Exponential 3-Uniform `K_4^{(3)}` Ramsey Tower via Chung.** -/
theorem hyper3_k4_double_exp_chung (k : ℕ) (hk : 1 ≤ k) :
    ∃ H : Fin (2 ^ chungF k) → Fin (2 ^ chungF k) → Fin (2 ^ chungF k) → Fin (2 * k),
      IsSymm3K _ (2 * k) H ∧ ∀ c : Fin (2 * k), ¬ HasMonoHyperClique3K _ (2 * k) H c 4 := by
  obtain ⟨g, hsg, htfg⟩ := chung_tf_tower k hk
  have hM : 1 ≤ chungF k := by
    clear * -
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | k'
      · decide
      · decide
      · decide
      · decide
      · change 1 ≤ 3 * chungF (k' + 3) + chungF (k' + 1); have := ih (k' + 3) (by omega); omega
  have hng : ∀ c : Fin k, ¬ HasMonoCliqueK (chungF k) k g c 3 := by
    intro c ⟨s, hsinj, hsc⟩
    have h01 : s 0 ≠ s 1 := fun e => absurd (hsinj e) (by decide)
    have h12 : s 1 ≠ s 2 := fun e => absurd (hsinj e) (by decide)
    have h02 : s 0 ≠ s 2 := fun e => absurd (hsinj e) (by decide)
    exact htfg (s 0) (s 1) (s 2) h01 h12 h02
      ⟨(hsc 0 1 (by decide)).trans (hsc 1 2 (by decide)).symm,
       (hsc 1 2 (by decide)).trans (hsc 0 2 (by decide)).symm⟩
  exact hyper3_stepping_up_2k (chungF k) k 3 hM hk (le_refl 3) g hsg hng

/-- **Double-Exponential 3-Uniform `K_5^{(3)}` Ramsey Tower with `5.02653^k` Exponent.** -/
theorem hyper3_k5_double_exp_base5026 (k : ℕ) (hk : 3 ≤ k) :
    ∃ H : Fin (2 ^ (5 ^ (k % 3) * 127 ^ (k / 3))) →
            Fin (2 ^ (5 ^ (k % 3) * 127 ^ (k / 3))) →
            Fin (2 ^ (5 ^ (k % 3) * 127 ^ (k / 3))) → Fin (2 * k),
      IsSymm3K _ (2 * k) H ∧ ∀ c : Fin (2 * k), ¬ HasMonoHyperClique3K _ (2 * k) H c 5 := by
  obtain ⟨g, hsg, hng⟩ := k4_ramsey_all_k_base5026 k hk
  have hM : 1 ≤ 5 ^ (k % 3) * 127 ^ (k / 3) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  exact hyper3_stepping_up_2k _ k 4 hM (by omega) (by omega) g hsg hng

/-- **Double-Exponential 3-Uniform `K_6^{(3)}` Ramsey Tower with `6.22308^k` Exponent.** -/
theorem hyper3_k6_double_exp_base6223 (k : ℕ) (hk : 1 ≤ k) :
    ∃ H : Fin (2 ^ (241 ^ (k / 3) * (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37))) →
            Fin (2 ^ (241 ^ (k / 3) * (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37))) →
            Fin (2 ^ (241 ^ (k / 3) * (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37))) → Fin (2 * k),
      IsSymm3K _ (2 * k) H ∧ ∀ c : Fin (2 * k), ¬ HasMonoHyperClique3K _ (2 * k) H c 6 := by
  obtain ⟨g, hsg, hng⟩ := k5_ramsey_all_k_base6223 k hk
  have hM : 1 ≤ 241 ^ (k / 3) * (if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 37) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (by split_ifs <;> omega)
  exact hyper3_stepping_up_2k _ k 5 hM hk (by omega) g hsg hng

/-! ## Part 7: Multicolor Star & Star-Forest Ramsey `R_k(s · K_{1, 2r+1})` -/

def HasMonoStarForestK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (s d : ℕ) : Prop :=
  ∃ (ctr : Fin s → Fin N) (leaf : Fin s → Fin d → Fin N),
    Function.Injective ctr ∧
    (∀ i j a, leaf i a ≠ ctr j) ∧
    (∀ i1 a1 i2 a2, leaf i1 a1 = leaf i2 a2 → i1 = i2 ∧ a1 = a2) ∧
    (∀ i a, col (ctr i) (leaf i a) = c)

/-- **All-`k` star and star-forest lower bound.** -/
theorem star_forest_all_k_lower_bound (k r s : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ col : Fin (2 * k * r + s) → Fin (2 * k * r + s) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoStarForestK _ k col c s (2 * r + 1) := by
  let M : ℕ := 2 * k * r + 1
  have hMpos : 0 < M := by omega
  have hM2 : M = 2 * (k * r) + 1 := by dsimp only [M]; ring
  have hkr : 1 ≤ k * r := Nat.mul_pos hk hr
  let dcolB : Fin M → Fin k := fun d =>
    let sdist := min d.1 (M - d.1)
    if sdist = 0 then ⟨0, by omega⟩
    else ⟨(sdist - 1) / r, (Nat.div_lt_iff_lt_mul (by omega)).2 (by have := d.2; omega)⟩
  have hdcol_val : ∀ (x : ℕ) (hx0 : x ≠ 0) (hxM : x < M),
      (dcolB ⟨x, hxM⟩).1 = (min x (M - x) - 1) / r := by
    intro x hx0 hxM
    have hmin0 : min x (M - x) ≠ 0 := by omega
    dsimp only [dcolB]; simp only [hmin0, ↓reduceIte]
  let col : Fin (2 * k * r + s) → Fin (2 * k * r + s) → Fin k := fun x y =>
    if hx : x.1 < M then
      if hy : y.1 < M then dcolB ⟨(y.1 + M - x.1) % M, Nat.mod_lt _ hMpos⟩
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  have hdcol_symm : ∀ a b : ℕ, a < M → b < M →
      dcolB ⟨(b + M - a) % M, Nat.mod_lt _ hMpos⟩ = dcolB ⟨(a + M - b) % M, Nat.mod_lt _ hMpos⟩ := by
    intro a b ha hb
    have h1 : min ((b + M - a) % M) (M - (b + M - a) % M) = min ((a + M - b) % M) (M - (a + M - b) % M) := by
      by_cases hab : a = b
      · subst hab; simp
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · have m1 : (b + M - a) % M = b - a := by rw [show b + M - a = M + (b - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have m2 : (a + M - b) % M = M - (b - a) := by rw [show a + M - b = M - (b - a) by omega, Nat.mod_eq_of_lt (by omega)]
          rw [m1, m2, show M - (M - (b - a)) = b - a by omega, min_comm]
        · have m1 : (a + M - b) % M = a - b := by rw [show a + M - b = M + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have m2 : (b + M - a) % M = M - (a - b) := by rw [show b + M - a = M - (a - b) by omega, Nat.mod_eq_of_lt (by omega)]
          rw [m1, m2, show M - (M - (a - b)) = a - b by omega, min_comm]
    apply Fin.ext; dsimp only [dcolB]; split_ifs with ha0 hb0 hb0
    · rfl
    · exact absurd (h1.symm.trans ha0) hb0
    · exact absurd (h1.trans hb0) ha0
    · dsimp only; rw [h1]
  have hsym : IsSymmK (2 * k * r + s) k col := by
    intro x y; dsimp only [col]
    by_cases hx : x.1 < M <;> by_cases hy : y.1 < M <;> simp only [hx, hy, ↓reduceDIte]
    exact hdcol_symm x.1 y.1 hx hy
  have hmod_ne0 : ∀ a b : ℕ, a < M → b < M → a ≠ b → (b + M - a) % M ≠ 0 := by
    intro a b ha hb hab hz
    by_cases hle : a ≤ b
    · rw [show b + M - a = M + (b - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
    · rw [show b + M - a = M - (a - b) by omega, Nat.mod_eq_of_lt (by omega)] at hz; omega
  have hdegB : ∀ (c : Fin k) (u : Fin (2 * k * r + s)), u.1 < M →
      ∀ (lf : Fin (2 * r + 1) → Fin (2 * k * r + s)),
        Function.Injective lf → (∀ a, lf a ≠ u ∧ (lf a).1 < M ∧ col u (lf a) = c) → False := by
    intro c u hu lf hlfinj hlf
    have hdiv_eq : ∀ a : Fin (2 * r + 1),
        let dl := ((lf a).1 + M - u.1) % M
        dl ≠ 0 ∧ dl < M ∧ (min dl (M - dl) - 1) / r = c.1 := by
      intro a
      have hne : u.1 ≠ (lf a).1 := fun e => (hlf a).1 (Fin.ext e.symm)
      have h0 := hmod_ne0 u.1 (lf a).1 hu (hlf a).2.1 hne
      have hlt : ((lf a).1 + M - u.1) % M < M := Nat.mod_lt _ hMpos
      have hcol := (hlf a).2.2
      dsimp only [col] at hcol; simp only [hu, (hlf a).2.1, ↓reduceDIte] at hcol
      have hv := congrArg Fin.val hcol
      rw [hdcol_val _ h0 hlt] at hv
      exact ⟨h0, hlt, hv⟩
    have hlo_bnd : ∀ a : Fin (2 * r + 1), ((lf a).1 + M - u.1) % M ≤ k * r →
        c.1 * r + 1 ≤ ((lf a).1 + M - u.1) % M ∧ ((lf a).1 + M - u.1) % M < (c.1 + 1) * r + 1 := by
      intro a hle
      obtain ⟨h0, _, hdv⟩ := hdiv_eq a
      set dl := ((lf a).1 + M - u.1) % M
      have hm : min dl (M - dl) = dl := min_eq_left (by omega)
      rw [hm] at hdv
      have := Nat.div_add_mod (dl - 1) r; have := Nat.mod_lt (dl - 1) (show 0 < r by omega)
      have : r * ((dl - 1) / r) = r * c.1 := congrArg (r * ·) hdv
      have hcm : r * c.1 = c.1 * r := Nat.mul_comm r c.1
      have hcr : (c.1 + 1) * r = c.1 * r + r := by ring
      omega
    have hhi_bnd : ∀ a : Fin (2 * r + 1), ¬ ((lf a).1 + M - u.1) % M ≤ k * r →
        c.1 * r + 1 ≤ M - ((lf a).1 + M - u.1) % M ∧ M - ((lf a).1 + M - u.1) % M < (c.1 + 1) * r + 1 := by
      intro a hgt
      obtain ⟨_, hlt, hdv⟩ := hdiv_eq a
      set dl := ((lf a).1 + M - u.1) % M
      have hm : min dl (M - dl) = M - dl := min_eq_right (by omega)
      rw [hm] at hdv
      have := Nat.div_add_mod (M - dl - 1) r; have := Nat.mod_lt (M - dl - 1) (show 0 < r by omega)
      have : r * ((M - dl - 1) / r) = r * c.1 := congrArg (r * ·) hdv
      have hcm : r * c.1 = c.1 * r := Nat.mul_comm r c.1
      have hcr : (c.1 + 1) * r = c.1 * r + r := by ring
      omega
    let dist : Fin (2 * r + 1) → Fin (2 * r) := fun a =>
      let dl := ((lf a).1 + M - u.1) % M
      if hlo : dl ≤ k * r then ⟨dl - (c.1 * r + 1), by have := hlo_bnd a hlo; have := Nat.add_one_mul c.1 r; omega⟩
      else ⟨r + (M - dl - (c.1 * r + 1)), by have := hhi_bnd a hlo; have := Nat.add_one_mul c.1 r; omega⟩
    have hdinj : Function.Injective dist := by
      intro a b hab
      have hv := congrArg Fin.val hab
      dsimp only [dist] at hv
      have hdl_eq : ((lf a).1 + M - u.1) % M = ((lf b).1 + M - u.1) % M := by
        have hcr : (c.1 + 1) * r = c.1 * r + r := by ring
        by_cases h1 : ((lf a).1 + M - u.1) % M ≤ k * r <;> by_cases h2 : ((lf b).1 + M - u.1) % M ≤ k * r
        · simp only [h1, h2, ↓reduceDIte] at hv
          have := hlo_bnd a h1; have := hlo_bnd b h2; omega
        · simp only [h1, h2, ↓reduceDIte] at hv
          have := hlo_bnd a h1; have := hhi_bnd b h2; omega
        · simp only [h1, h2, ↓reduceDIte] at hv
          have := hhi_bnd a h1; have := hlo_bnd b h2; omega
        · simp only [h1, h2, ↓reduceDIte] at hv
          have := hhi_bnd a h1; have := hhi_bnd b h2
          have := (hdiv_eq a).2.1; have := (hdiv_eq b).2.1; omega
      apply hlfinj; apply Fin.ext
      have ha_lt := (hlf a).2.1; have hb_lt := (hlf b).2.1
      by_cases h1 : u.1 ≤ (lf a).1 <;> by_cases h2 : u.1 ≤ (lf b).1
      · rw [show (lf a).1 + M - u.1 = M + ((lf a).1 - u.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            show (lf b).1 + M - u.1 = M + ((lf b).1 - u.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdl_eq; omega
      · rw [show (lf a).1 + M - u.1 = M + ((lf a).1 - u.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            show (lf b).1 + M - u.1 = M - (u.1 - (lf b).1) by omega, Nat.mod_eq_of_lt (by omega)] at hdl_eq; omega
      · rw [show (lf a).1 + M - u.1 = M - (u.1 - (lf a).1) by omega, Nat.mod_eq_of_lt (by omega),
            show (lf b).1 + M - u.1 = M + ((lf b).1 - u.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdl_eq; omega
      · rw [show (lf a).1 + M - u.1 = M - (u.1 - (lf a).1) by omega, Nat.mod_eq_of_lt (by omega),
            show (lf b).1 + M - u.1 = M - (u.1 - (lf b).1) by omega, Nat.mod_eq_of_lt (by omega)] at hdl_eq; omega
    have hcard := Fintype.card_le_of_injective dist hdinj
    simp only [Fintype.card_fin] at hcard; omega
  refine ⟨col, hsym, fun c ⟨ctr, leaf, hcinj, hdisj, hlinj, hcl⟩ => ?_⟩
  have hex_pure : ∃ i0 : Fin s, (ctr i0).1 < M ∧ ∀ a : Fin (2 * r + 1), (leaf i0 a).1 < M := by
    by_contra hno; push Not at hno
    have hpick : ∀ i : Fin s, ∃ v : Fin (2 * k * r + s), M ≤ v.1 ∧ (v = ctr i ∨ ∃ a, v = leaf i a) := by
      intro i
      by_cases hc_in : (ctr i).1 < M
      · obtain ⟨a, ha⟩ := hno i hc_in; exact ⟨leaf i a, ha, Or.inr ⟨a, rfl⟩⟩
      · exact ⟨ctr i, by omega, Or.inl rfl⟩
    choose w hwM hwin using hpick
    let fA : Fin s → Fin (s - 1) := fun i => ⟨(w i).1 - M, by have := (w i).2; have := hwM i; omega⟩
    have hfA_inj : Function.Injective fA := by
      intro i j hij
      have hw_eq : w i = w j := Fin.ext (by have := congrArg Fin.val hij; dsimp only [fA] at this; have := hwM i; have := hwM j; omega)
      rcases hwin i with hi | ⟨a1, hi⟩ <;> rcases hwin j with hj | ⟨a2, hj⟩
      · exact hcinj (hi.symm.trans (hw_eq.trans hj))
      · exact absurd (hj.symm.trans (hw_eq.symm.trans hi)) (hdisj j i a2)
      · exact absurd (hi.symm.trans (hw_eq.trans hj)) (hdisj i j a1)
      · exact (hlinj i a1 j a2 (hi.symm.trans (hw_eq.trans hj))).1
    have hcard := Fintype.card_le_of_injective fA hfA_inj
    simp only [Fintype.card_fin] at hcard; omega
  obtain ⟨i0, hctrB, hleafB⟩ := hex_pure
  exact hdegB c (ctr i0) hctrB (leaf i0) (fun a1 a2 e => (hlinj i0 a1 i0 a2 e).2)
    (fun a => ⟨hdisj i0 i0 a, hleafB a, hcl i0 a⟩)

/-! ## Part 8: Goodman (1959) inequality. -/

def monoOrdTriCount (N : ℕ) (col : Fin N → Fin N → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
    (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
              col t.1 t.2.1 = col t.1 t.2.2 ∧ col t.1 t.2.2 = col t.2.1 t.2.2)).card

/-- **Goodman 1959 inequality.** -/
theorem goodman_ramsey_multiplicity (N : ℕ) (col : Fin N → Fin N → Bool)
    (hsym : ∀ u v : Fin N, col u v = col v u) :
    (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 5) ≤ 4 * (monoOrdTriCount N col : ℤ) := by
  let allTri : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  let monoTri : Finset (Fin N × Fin N × Fin N) :=
    allTri.filter (fun t => col t.1 t.2.1 = col t.1 t.2.2 ∧ col t.1 t.2.2 = col t.2.1 t.2.2)
  let cherryTri : Finset (Fin N × Fin N × Fin N) :=
    allTri.filter (fun t => col t.1 t.2.1 ≠ col t.1 t.2.2)
  have hmono_eq : monoTri.card = monoOrdTriCount N col := by
    unfold monoOrdTriCount; dsimp only [monoTri, allTri]; congr 1
    ext ⟨u, v, w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hall_card : (allTri.card : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
    have hsum : allTri.card = ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ((Finset.univ.erase u).erase v).card := by
      have h1 : allTri = Finset.univ.biUnion (fun u : Fin N =>
          (Finset.univ.erase u).biUnion (fun v : Fin N =>
            ((Finset.univ.erase u).erase v).image (fun w : Fin N => (u, v, w)))) := by
        ext ⟨u, v, w⟩; simp only [allTri, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨huv, huw, hvw⟩; exact ⟨u, ⟨v, huv.symm, ⟨w, ⟨hvw.symm, huw.symm⟩, rfl, rfl, rfl⟩⟩⟩
        · rintro ⟨u', ⟨v', hvu', ⟨w', ⟨hwv', hwu'⟩, rfl, rfl, rfl⟩⟩⟩; exact ⟨hvu'.symm, hwu'.symm, hwv'.symm⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun v _ => ?_)
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
        · intro v1 _ v2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
          exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
      · intro u1 _ u2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨v1, _, hx1'⟩ := Finset.mem_biUnion.mp hx1; obtain ⟨v2, _, hx2'⟩ := Finset.mem_biUnion.mp hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1'; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2'
        exact hne (Prod.mk.inj h2).1.symm
    have hinner : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, ((Finset.univ.erase u).erase v).card = (N - 1) * (N - 2) := by
      intro u
      have hpt : ∀ v ∈ Finset.univ.erase u, ((Finset.univ.erase u).erase v).card = N - 2 := by
        intro v hv
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum, Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases N with
    | zero => norm_num
    | succ n1 => cases n1 with
      | zero => norm_num
      | succ n2 => push_cast; ring
  have hgoodman_id : 2 * (monoTri.card : ℤ) + 3 * (cherryTri.card : ℤ) = 2 * (allTri.card : ℤ) := by
    let indM : Fin N × Fin N × Fin N → ℤ := fun t =>
      if col t.1 t.2.1 = col t.1 t.2.2 ∧ col t.1 t.2.2 = col t.2.1 t.2.2 then 1 else 0
    let indC : Fin N × Fin N × Fin N → ℤ := fun t =>
      if col t.1 t.2.1 ≠ col t.1 t.2.2 then 1 else 0
    have hM_sum : (monoTri.card : ℤ) = ∑ t ∈ allTri, indM t := by
      dsimp only [monoTri, indM]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hC_sum : (cherryTri.card : ℤ) = ∑ t ∈ allTri, indC t := by
      dsimp only [cherryTri, indC]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    let rot1 : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N := fun t => (t.2.1, t.2.2, t.1)
    let rot2 : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N := fun t => (t.2.2, t.1, t.2.1)
    have hC_r1 : ∑ t ∈ allTri, indC (rot1 t) = ∑ t ∈ allTri, indC t := by
      refine Finset.sum_bij (fun t _ => rot1 t) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨u, v, w⟩ ht; simp only [allTri, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.2.2, ht.1.symm, ht.2.1.symm⟩
      · rintro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h; simp only [rot1, Prod.mk.injEq] at h
        exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
      · rintro ⟨u, v, w⟩ ht; refine ⟨(w, u, v), ?_, rfl⟩
        simp only [allTri, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.2.1.symm, ht.2.2.symm, ht.1⟩
    have hC_r2 : ∑ t ∈ allTri, indC (rot2 t) = ∑ t ∈ allTri, indC t := by
      refine Finset.sum_bij (fun t _ => rot2 t) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨u, v, w⟩ ht; simp only [allTri, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.2.1.symm, ht.2.2.symm, ht.1⟩
      · rintro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h; simp only [rot2, Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
      · rintro ⟨u, v, w⟩ ht; refine ⟨(v, w, u), ?_, rfl⟩
        simp only [allTri, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.2.2, ht.1.symm, ht.2.1.symm⟩
    have hpt : ∀ t ∈ allTri, 2 * indM t + (indC t + indC (rot1 t) + indC (rot2 t)) = 2 := by
      rintro ⟨u, v, w⟩ _
      dsimp only [indM, indC, rot1, rot2]
      rw [hsym v u, hsym w u, hsym w v]
      cases col u v <;> cases col u w <;> cases col v w <;> decide
    have htot : ∑ t ∈ allTri, (2 * indM t + (indC t + indC (rot1 t) + indC (rot2 t))) = ∑ _ ∈ allTri, (2 : ℤ) :=
      Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at htot
    rw [hC_r1, hC_r2, ← hM_sum, ← hC_sum] at htot
    linarith
  have hcherry_le : 2 * (cherryTri.card : ℤ) ≤ (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 1) := by
    let dR : Fin N → ℕ := fun u => ((Finset.univ.erase u).filter (fun v => col u v = true)).card
    let dB : Fin N → ℕ := fun u => ((Finset.univ.erase u).filter (fun v => col u v = false)).card
    have hd_sum : ∀ u : Fin N, dR u + dB u = N - 1 := by
      intro u; dsimp only [dR, dB]
      have hdisj : Disjoint ((Finset.univ.erase u).filter (fun v => col u v = true))
                            ((Finset.univ.erase u).filter (fun v => col u v = false)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [a1] at a2; exact Bool.noConfusion a2
      have hun : (Finset.univ.erase u).filter (fun v => col u v = true) ∪
                 (Finset.univ.erase u).filter (fun v => col u v = false) = Finset.univ.erase u := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; cases hc : col u v
          · exact Or.inr ⟨h, rfl⟩
          · exact Or.inl ⟨h, rfl⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
    have hch_eq : cherryTri.card = ∑ u : Fin N, 2 * dR u * dB u := by
      have h1 : cherryTri = Finset.univ.biUnion (fun u : Fin N =>
          (((Finset.univ.erase u).filter (fun v => col u v = true)) ×ˢ
           ((Finset.univ.erase u).filter (fun w => col u w = false))).image (fun p => (u, p.1, p.2)) ∪
          (((Finset.univ.erase u).filter (fun v => col u v = false)) ×ˢ
           ((Finset.univ.erase u).filter (fun w => col u w = true))).image (fun p => (u, p.1, p.2))) := by
        ext ⟨u, v, w⟩
        simp only [cherryTri, allTri, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
          Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huv, huw, _⟩, hne⟩
          refine ⟨u, ?_⟩
          cases hcv : col u v <;> cases hcw : col u w
          · exact absurd (hcv.trans hcw.symm) hne
          · exact Or.inr ⟨(v, w), ⟨⟨huv.symm, hcv⟩, ⟨huw.symm, hcw⟩⟩, rfl, rfl, rfl⟩
          · exact Or.inl ⟨(v, w), ⟨⟨huv.symm, hcv⟩, ⟨huw.symm, hcw⟩⟩, rfl, rfl, rfl⟩
          · exact absurd (hcv.trans hcw.symm) hne
        · rintro ⟨u', ⟨⟨v', w'⟩, ⟨⟨hv, hcv⟩, ⟨hw, hcw⟩⟩, rfl, rfl, rfl⟩ | ⟨⟨v', w'⟩, ⟨⟨hv, hcv⟩, ⟨hw, hcw⟩⟩, rfl, rfl, rfl⟩⟩
          · have hvw : v' ≠ w' := fun e => by rw [e, hcw] at hcv; exact Bool.noConfusion hcv
            exact ⟨⟨hv.symm, hw.symm, hvw⟩, by rw [hcv, hcw]; decide⟩
          · have hvw : v' ≠ w' := fun e => by rw [e, hcw] at hcv; exact Bool.noConfusion hcv
            exact ⟨⟨hv.symm, hw.symm, hvw⟩, by rw [hcv, hcw]; decide⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun u _ => ?_)
        have hd_lr : Disjoint
            ((((Finset.univ.erase u).filter (fun v => col u v = true)) ×ˢ
              ((Finset.univ.erase u).filter (fun w => col u w = false))).image (fun p => (u, p.1, p.2)))
            ((((Finset.univ.erase u).filter (fun v => col u v = false)) ×ˢ
              ((Finset.univ.erase u).filter (fun w => col u w = true))).image (fun p => (u, p.1, p.2))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨⟨v1, w1⟩, hm1, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨⟨v2, w2⟩, hm2, heq⟩ := Finset.mem_image.mp hx2
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hm1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hm2).1).2
          have hv : v2 = v1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
          rw [hv, h1] at h2; exact Bool.noConfusion h2
        rw [Finset.card_union_of_disjoint hd_lr,
            Finset.card_image_of_injective _ (fun p1 p2 h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2),
            Finset.card_image_of_injective _ (fun p1 p2 h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2),
            Finset.card_product, Finset.card_product]
        dsimp only [dR, dB]; ring
      · intro u1 _ u2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_union.mp hx1 with h1 | h1 <;> rcases Finset.mem_union.mp hx2 with h2 | h2 <;>
          (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2;
           exact hne (Prod.mk.inj heq).1.symm)
    have hpt_amgm : ∀ u : Fin N, 2 * (2 * (dR u : ℤ) * (dB u : ℤ)) ≤ ((N : ℤ) - 1) * ((N : ℤ) - 1) := by
      intro u
      have hN1 : (dR u : ℤ) + (dB u : ℤ) = (N : ℤ) - 1 := by
        have h := hd_sum u
        cases N with
        | zero => exact Fin.elim0 u
        | succ m => have : dR u + dB u = m := h; omega
      have hsq : ((dR u : ℤ) - (dB u : ℤ)) * ((dR u : ℤ) - (dB u : ℤ)) ≥ 0 := mul_self_nonneg _
      nlinarith
    have hsum_le : ∑ u : Fin N, 2 * (2 * (dR u : ℤ) * (dB u : ℤ)) ≤ ∑ _ : Fin N, ((N : ℤ) - 1) * ((N : ℤ) - 1) :=
      Finset.sum_le_sum (fun u _ => hpt_amgm u)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
    have hch_cast : (cherryTri.card : ℤ) = ∑ u : Fin N, 2 * (dR u : ℤ) * (dB u : ℤ) := by
      rw [hch_eq]; push_cast; rfl
    rw [← hch_cast] at hsum_le; linarith
  rw [← hmono_eq]; nlinarith

/-! ## Part 9: `5.02653^k × all-n` `K_4`-vs-Book Off-Diagonal Tower. -/

/-- **`5.02653^k × all-n` `K_4`-vs-Book Off-Diagonal Tower.** -/
theorem k4_vs_all_n_book_offdiag_base5026 (k n : ℕ) (hk : 5 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (5 ^ ((k - 2) % 3) * 127 ^ ((k - 2) / 3) * ((7 * n) / 2)) →
            Fin (5 ^ ((k - 2) % 3) * 127 ^ ((k - 2) / 3) * ((7 * n) / 2)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 2 → ¬ HasMonoCliqueK _ k col c 4) ∧
      (∀ c : Fin k, k - 2 ≤ c.1 → ¬ HasMonoBookK _ k col c n) := by
  obtain ⟨c1, hs1, hn1⟩ := k4_ramsey_all_k_base5026 (k - 2) (by omega)
  obtain ⟨c2, hs2, hnb2⟩ := book_ramsey_2color_every_n n hn
  let M : ℕ := 5 ^ ((k - 2) % 3) * 127 ^ ((k - 2) / 3)
  let L : ℕ := (7 * n) / 2
  have hLpos : 0 < L := by omega
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hLpos).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hLpos⟩
  let col : Fin (M * L) → Fin (M * L) → Fin k := fun x y =>
    if blk x = blk y then ⟨k - 2 + (c2 (loc x) (loc y)).1, by have := (c2 (loc x) (loc y)).2; omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by have := (c1 (blk x) (blk y)).2; omega⟩
  have hsym : IsSymmK (M * L) k col := by
    intro x y; dsimp only [col]
    split_ifs with h1 h2 h2
    · exact Fin.ext (by dsimp only; rw [hs2])
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; rw [hs1])
  refine ⟨col, hsym, ?_, ?_⟩
  · intro c hc ⟨s, _, hsc⟩
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : k - 2 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy; omega
      · simp only [hb, ↓reduceIte] at hxy; exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    apply hn1 ⟨c.1, hc⟩
    exact ⟨fun i => blk (s i),
           fun i j hij => by by_contra hne; exact (hdiff _ _ (hsc i j hne)).1 hij,
           fun i j hne => (hdiff _ _ (hsc i j hne)).2⟩
  · intro c hc ⟨u, v, g, huv, hcuv, hginj, hpg⟩
    have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - (k - 2), by omega⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : k - 2 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy
        exact ⟨hb, Fin.ext (by dsimp only; omega)⟩
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hb; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L; have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'; omega
    obtain ⟨hbuv, hc2uv⟩ := hsame u v hcuv
    apply hnb2 ⟨c.1 - (k - 2), by omega⟩
    refine ⟨loc u, loc v, fun i => loc (g i), hloc_inj u v hbuv huv, hc2uv, ?_, fun i => ?_⟩
    · intro i j hij; by_contra hne
      have hb : blk (g i) = blk (g j) := (hsame u (g i) (hpg i).2.2.1).1.symm.trans (hsame u (g j) (hpg j).2.2.1).1
      exact hloc_inj (g i) (g j) hb (fun e => hne (hginj e)) hij
    · obtain ⟨hgu, hgv, h1, h2⟩ := hpg i
      obtain ⟨hb1, hc1'⟩ := hsame u (g i) h1
      obtain ⟨hb2, hc2'⟩ := hsame v (g i) h2
      exact ⟨hloc_inj (g i) u hb1.symm hgu, hloc_inj (g i) v hb2.symm hgv, hc1', hc2'⟩

end HypergraphGoodman

#print axioms HypergraphGoodman.hyper3_stepping_up_2k
#print axioms HypergraphGoodman.hyper3_k4_double_exp_chung
#print axioms HypergraphGoodman.hyper3_k5_double_exp_base5026
#print axioms HypergraphGoodman.hyper3_k6_double_exp_base6223
#print axioms HypergraphGoodman.star_forest_all_k_lower_bound
#print axioms HypergraphGoodman.goodman_ramsey_multiplicity
#print axioms HypergraphGoodman.k4_vs_all_n_book_offdiag_base5026

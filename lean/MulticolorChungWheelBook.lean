import Mathlib

/-!
# Chung's triangle-free recursion, even-order wheels, and books

* `chung_tf_step`, `chung_tf_tower`: formalization of Chung's 1973 recursion
  `f(k+1) = 3 f(k) + f(k-2)` for triangle-free `k`-colorings.
* `even_wheel_locbip_product`: a coloring whose color neighborhoods are all bipartite can
  serve as the outer factor in a product that avoids `W_{2m} = K_1 + C_{2m-1}`. This extends
  Theorem 1.3 of Li, Kashima and Mao (arXiv:2605.22116) from `K_4 - e`-free outer factors.
* `paley_book_free_prime`: Paley colorings of prime order `4n + 1` contain no monochromatic
  `B_n`. The bound is due to Rousseau and Sheehan (1978).
* `book_ramsey_all_k_*`: products of the two ingredients.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ChungWheelBook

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
theorem chung_tf_step (M L K : ℕ) (hK : 2 ≤ K)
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
theorem chung_tf_tower : ∀ k : ℕ, 1 ≤ k →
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

/-- Helper: 1-color `K_{2*n}` has no monochromatic `F_n` (by pigeonhole: `2*n + 1 > 2*n`). -/
lemma no_fan_1color (n : ℕ) : ¬ HasMonoFanK (2 * n) 1 (fun _ _ => 0) 0 n := by
  rintro ⟨f, hinj, _⟩
  have := Fintype.card_le_of_injective f hinj
  simp at this

/-- product theorem for multicolor Fan Ramsey. -/
theorem fan_ramsey_product
    (M L K1 K2 n : ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (col1 : Fin M → Fin M → Fin K1) (hsym1 : IsSymmK M K1 col1) (htf1 : IsTriFreeK M K1 col1)
    (col2 : Fin L → Fin L → Fin K2) (hsym2 : IsSymmK L K2 col2) (hnf2 : ∀ c : Fin K2, ¬ HasMonoFanK L K2 col2 c n) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧ ∀ c : Fin (K1 + K2), ¬ HasMonoFanK (M * L) (K1 + K2) col c n := by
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
  · intro c ⟨f, hinj, hcol⟩
    by_cases hc : c.1 < K1
    · have hc0 := hcol ⟨0, hn⟩
      have hne01 : blk (f ⟨0, by omega⟩) ≠ blk (f ⟨1, by omega⟩) := by
        intro heq; have h1 := hc0.1; dsimp only [col] at h1; simp only [heq, ite_true] at h1
        have := congrArg Fin.val h1; dsimp at this; omega
      have hne02 : blk (f ⟨0, by omega⟩) ≠ blk (f ⟨2, by omega⟩) := by
        intro heq; have h1 := hc0.2.1; dsimp only [col] at h1; simp only [heq, ite_true] at h1
        have := congrArg Fin.val h1; dsimp at this; omega
      have hne12 : blk (f ⟨1, by omega⟩) ≠ blk (f ⟨2, by omega⟩) := by
        intro heq; have h1 := hc0.2.2; dsimp only [col] at h1; simp only [heq, ite_true] at h1
        have := congrArg Fin.val h1; dsimp at this; omega
      have e01 : (col1 (blk (f ⟨0, by omega⟩)) (blk (f ⟨1, by omega⟩))).1 = c.1 := by
        have h1 := hc0.1; dsimp only [col] at h1; simp only [hne01, ite_false] at h1; exact congrArg Fin.val h1
      have e02 : (col1 (blk (f ⟨0, by omega⟩)) (blk (f ⟨2, by omega⟩))).1 = c.1 := by
        have h1 := hc0.2.1; dsimp only [col] at h1; simp only [hne02, ite_false] at h1; exact congrArg Fin.val h1
      have e12 : (col1 (blk (f ⟨1, by omega⟩)) (blk (f ⟨2, by omega⟩))).1 = c.1 := by
        have h1 := hc0.2.2; dsimp only [col] at h1; simp only [hne12, ite_false] at h1; exact congrArg Fin.val h1
      exact htf1 _ _ _ hne01 hne12 hne02 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · let c2 : Fin K2 := ⟨c.1 - K1, by omega⟩
      have hsame : ∀ k : Fin (2 * n + 1), blk (f k) = blk (f ⟨0, by omega⟩) := by
        intro k; by_cases hk0 : k.1 = 0
        · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]
        · have hci := hcol ⟨(k.1 - 1) / 2, by omega⟩
          have hcol_k : col (f ⟨0, by omega⟩) (f k) = c := by
            by_cases hpar : (k.1 - 1) % 2 = 0
            · have heq : (⟨2 * ((k.1 - 1) / 2) + 1, by omega⟩ : Fin (2 * n + 1)) = k := Fin.ext (by dsimp; omega)
              simpa [heq] using hci.1
            · have heq : (⟨2 * ((k.1 - 1) / 2) + 2, by omega⟩ : Fin (2 * n + 1)) = k := Fin.ext (by dsimp; omega)
              simpa [heq] using hci.2.1
          by_contra hne
          have hne' : blk (f ⟨0, by omega⟩) ≠ blk (f k) := fun h => hne h.symm
          dsimp only [col] at hcol_k; simp only [hne', ite_false] at hcol_k
          have hlt := (col1 (blk (f ⟨0, by omega⟩)) (blk (f k))).2
          have hv := congrArg Fin.val hcol_k; dsimp at hv; omega
      have hloc_inj : Function.Injective (fun k : Fin (2 * n + 1) => loc (f k)) := by
        intro x y hxy
        have hm : (f x).1 % L = (f y).1 % L := congrArg Fin.val hxy
        have hd : (f x).1 / L = (f y).1 / L := congrArg Fin.val ((hsame x).trans (hsame y).symm)
        have ex := Nat.div_add_mod (f x).1 L; have ey := Nat.div_add_mod (f y).1 L
        have hmul : L * ((f x).1 / L) = L * ((f y).1 / L) := congrArg (L * ·) hd
        exact hinj (Fin.ext (by omega))
      apply hnf2 c2
      refine ⟨fun k => loc (f k), hloc_inj, fun i => ?_⟩
      have hci := hcol i
      have hb1 := (hsame ⟨2 * i.1 + 1, by omega⟩).symm
      have hb2 := (hsame ⟨2 * i.1 + 2, by omega⟩).symm
      have hb12 := (hsame ⟨2 * i.1 + 1, by omega⟩).trans (hsame ⟨2 * i.1 + 2, by omega⟩).symm
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hci.1; dsimp only [col] at h1; simp only [hb1, ite_true] at h1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)
      · have h1 := hci.2.1; dsimp only [col] at h1; simp only [hb2, ite_true] at h1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)
      · have h1 := hci.2.2; dsimp only [col] at h1; simp only [hb12, ite_true] at h1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)

/-- **All-`k` Chung Exponential Fan Ramsey Tower.**
    For every `k ≥ 2` and every `n ≥ 1`, `R_k(F_n) ≥ 2 * chungF (k - 1) * n + 1`. -/
theorem fan_ramsey_all_k_chung (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (chungF (k - 1) * (2 * n)) → Fin (chungF (k - 1) * (2 * n)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoFanK _ k col c n := by
  obtain ⟨c1, hs1, htf1⟩ := chung_tf_tower (k - 1) (by omega)
  have hprod := fan_ramsey_product (chungF (k - 1)) (2 * n) (k - 1) 1 n (by omega) hn
    c1 hs1 htf1 (fun _ _ => 0) (fun _ _ => rfl) (fun c => by fin_cases c; exact no_fan_1color n)
  have hk_eq : k - 1 + 1 = k := by omega
  rcases hprod with ⟨col, hsym, hnf⟩
  refine ⟨fun u v => ⟨(col u v).1, by omega⟩, fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym u v)), fun c ⟨f, hf, hc⟩ => ?_⟩
  apply hnf ⟨c.1, by omega⟩
  refine ⟨f, hf, fun i => ?_⟩
  have hci := hc i
  exact ⟨Fin.ext (by simpa using congrArg Fin.val hci.1), Fin.ext (by simpa using congrArg Fin.val hci.2.1), Fin.ext (by simpa using congrArg Fin.val hci.2.2)⟩

/-! ## Part 2: Even-Order Wheel Locally-Bipartite Product & Exponential Base `70^{1/3} = 4.1213^k` -/

/-- No odd cycle `C_{2*m - 1}` admits a proper 2-coloring `g : Fin (2*m - 1) → Bool`
    satisfying `∀ i, g i ≠ g ((i + 1) % (2*m - 1))`. -/
lemma no_two_coloring_odd_cycle (m : ℕ) (hm : 2 ≤ m) (g : Fin (2 * m - 1) → Bool)
    (hstep : ∀ i : Fin (2 * m - 1),
      g i ≠ g ⟨(i.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩) : False := by
  -- Induction on k < 2*m - 1: g k = (if k % 2 = 0 then g 0 else !g 0)
  have hind : ∀ k (hk : k < 2 * m - 1),
      g ⟨k, hk⟩ = if k % 2 = 0 then g ⟨0, by omega⟩ else !(g ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < 2 * m - 1 := by omega
      have hne := hstep ⟨k, hk'⟩
      have hmod : (k + 1) % (2 * m - 1) = k + 1 := Nat.mod_eq_of_lt hk
      have hne' : g ⟨k, hk'⟩ ≠ g ⟨k + 1, hk⟩ := by
        convert hne using 2; exact Fin.ext (by dsimp; omega)
      have hprev := ih hk'
      rw [hprev] at hne'
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hp, ite_true] at hne'
        simp only [hp1, ite_false]
        cases h0 : g ⟨0, by omega⟩ <;> cases h1 : g ⟨k + 1, hk⟩ <;> simp_all
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, ite_false] at hne'
        simp only [hp1, ite_true]
        cases h0 : g ⟨0, by omega⟩ <;> cases h1 : g ⟨k + 1, hk⟩ <;> simp_all
  -- Apply hstep at the last index k = 2*m - 2 (which is EVEN), wrapping around to 0
  have hlast_lt : 2 * m - 2 < 2 * m - 1 := by omega
  have hlast_even : (2 * m - 2) % 2 = 0 := by omega
  have hglast : g ⟨2 * m - 2, hlast_lt⟩ = g ⟨0, by omega⟩ := by
    have := hind (2 * m - 2) hlast_lt; simp only [hlast_even, ite_true] at this; exact this
  have hwrap := hstep ⟨2 * m - 2, hlast_lt⟩
  have hmod0 : (2 * m - 2 + 1) % (2 * m - 1) = 0 := by
    have : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [this, Nat.mod_self]
  have hwrap' : g ⟨2 * m - 2, hlast_lt⟩ ≠ g ⟨0, by omega⟩ := by
    convert hwrap using 2; exact Fin.ext (by dsimp; exact hmod0.symm)
  exact hwrap' hglast

/-- **Locally-Bipartite Product Theorem for Even-Order Wheels `W_{2*m}`.**
    Compare Theorem 1.3 of Li, Kashima and Mao (arXiv:2605.22116), stated for `K_4 - e`-free hosts.
    If `K_M` has a `K1`-color locally-bipartite coloring and `K_L` has a `K2`-color `W_{2m}`-free coloring,
    then `K_{M * L}` has a `(K1 + K2)`-color `W_{2m}`-free coloring. -/
theorem even_wheel_locbip_product
    (M L K1 K2 m : ℕ) (hL : 0 < L) (hm : 2 ≤ m)
    (col1 : Fin M → Fin M → Fin K1) (hsym1 : IsSymmK M K1 col1) (hlb1 : IsLocBipK M K1 col1)
    (col2 : Fin L → Fin L → Fin K2) (hsym2 : IsSymmK L K2 col2)
    (hnw2 : ∀ c : Fin K2, ¬ HasMonoWheelK L K2 col2 c (2 * m - 1)) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧
      ∀ c : Fin (K1 + K2), ¬ HasMonoWheelK (M * L) (K1 + K2) col c (2 * m - 1) := by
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
  · intro c ⟨f, hinj, hspoke, hrim⟩
    by_cases hc : c.1 < K1
    · -- Outer color c: hub blob h = blk (f 0), rim blobs form an odd cycle inside N_c(h) — contradicting IsLocBipK
      obtain ⟨bip, hbip⟩ := hlb1
      let c1 : Fin K1 := ⟨c.1, hc⟩
      let h := blk (f ⟨0, by omega⟩)
      let g : Fin (2 * m - 1) → Bool := fun i => bip c1 h (blk (f ⟨i.1 + 1, by omega⟩))
      apply no_two_coloring_odd_cycle m hm g
      intro i
      let j : Fin (2 * m - 1) := ⟨(i.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩
      have hsi := hspoke i; have hsj := hspoke j; have hrij := hrim i
      have hne_hi : h ≠ blk (f ⟨i.1 + 1, by omega⟩) := by
        intro heq; dsimp only [col, h] at hsi heq; simp only [heq, ite_true] at hsi
        have := congrArg Fin.val hsi; dsimp at this; omega
      have hne_hj : h ≠ blk (f ⟨j.1 + 1, by omega⟩) := by
        intro heq; dsimp only [col, h] at hsj heq; simp only [heq, ite_true] at hsj
        have := congrArg Fin.val hsj; dsimp at this; omega
      have hne_ij : blk (f ⟨i.1 + 1, by omega⟩) ≠ blk (f ⟨j.1 + 1, by omega⟩) := by
        intro heq; dsimp only [col, j] at hrij heq; simp only [heq, ite_true] at hrij
        have := congrArg Fin.val hrij; dsimp at this; omega
      have e_hi : col1 h (blk (f ⟨i.1 + 1, by omega⟩)) = c1 := by
        dsimp only [col, h] at hsi hne_hi ⊢; simp only [hne_hi, ite_false] at hsi
        exact Fin.ext (by simpa [c1] using congrArg Fin.val hsi)
      have e_hj : col1 h (blk (f ⟨j.1 + 1, by omega⟩)) = c1 := by
        dsimp only [col, h] at hsj hne_hj ⊢; simp only [hne_hj, ite_false] at hsj
        exact Fin.ext (by simpa [c1] using congrArg Fin.val hsj)
      have e_ij : col1 (blk (f ⟨i.1 + 1, by omega⟩)) (blk (f ⟨j.1 + 1, by omega⟩)) = c1 := by
        dsimp only [col, j] at hrij hne_ij ⊢; simp only [hne_ij, ite_false] at hrij
        exact Fin.ext (by simpa [c1] using congrArg Fin.val hrij)
      exact hbip c1 h _ _ hne_hi hne_hj hne_ij e_hi e_hj e_ij
    · -- Inner color c ≥ K1: all vertices lie in the same blob blk (f 0), yielding a monochromatic W_{2m} in col2
      let c2 : Fin K2 := ⟨c.1 - K1, by omega⟩
      have hsame : ∀ k : Fin (2 * m - 1 + 1), blk (f k) = blk (f ⟨0, by omega⟩) := by
        intro k; by_cases hk0 : k.1 = 0
        · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]
        · have hsp := hspoke ⟨k.1 - 1, by omega⟩
          have heq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * m - 1 + 1)) = k := Fin.ext (by dsimp; omega)
          rw [heq] at hsp
          by_contra hne
          have hne' : blk (f ⟨0, by omega⟩) ≠ blk (f k) := fun e => hne e.symm
          dsimp only [col] at hsp; simp only [hne', ite_false] at hsp
          have hlt := (col1 (blk (f ⟨0, by omega⟩)) (blk (f k))).2
          have hv := congrArg Fin.val hsp; dsimp at hv; omega
      have hloc_inj : Function.Injective (fun k : Fin (2 * m - 1 + 1) => loc (f k)) := by
        intro x y hxy
        have hm' : (f x).1 % L = (f y).1 % L := congrArg Fin.val hxy
        have hd : (f x).1 / L = (f y).1 / L := congrArg Fin.val ((hsame x).trans (hsame y).symm)
        have ex := Nat.div_add_mod (f x).1 L; have ey := Nat.div_add_mod (f y).1 L
        have hmul : L * ((f x).1 / L) = L * ((f y).1 / L) := congrArg (L * ·) hd
        exact hinj (Fin.ext (by omega))
      apply hnw2 c2
      refine ⟨fun k => loc (f k), hloc_inj, ?_, ?_⟩
      · intro i; have hsp := hspoke i; have hb := (hsame ⟨i.1 + 1, by omega⟩).symm
        dsimp only [col] at hsp; simp only [hb, ite_true] at hsp
        exact Fin.ext (by have := congrArg Fin.val hsp; dsimp [c2] at this ⊢; omega)
      · intro i; have hr := hrim i
        have hb := (hsame ⟨i.1 + 1, by omega⟩).trans (hsame ⟨(i.1 + 1) % (2 * m - 1) + 1, by
          have := Nat.mod_lt (i.1 + 1) (by omega : 0 < 2 * m - 1); omega⟩).symm
        dsimp only [col] at hr; simp only [hb, ite_true] at hr
        exact Fin.ext (by have := congrArg Fin.val hr; dsimp [c2] at this ⊢; omega)

/-- Helper: 1-color `K_{2*m - 1}` has no `W_{2*m}` (pigeonhole: `2*m > 2*m - 1`). -/
lemma no_even_wheel_1color (m : ℕ) (_hm : 2 ≤ m) :
    ¬ HasMonoWheelK (2 * m - 1) 1 (fun _ _ => 0) 0 (2 * m - 1) := by
  rintro ⟨f, hinj, _, _⟩
  have := Fintype.card_le_of_injective f hinj
  simp at this

/-- Helper: 2-color `K_{3*(2*m - 1)}` (`3` disjoint red `K_{2*m-1}` + blue complete 3-partite) has no `W_{2*m}`. -/
lemma even_wheel_2color_3n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (3 * (2 * m - 1)) → Fin (3 * (2 * m - 1)) → Fin 2,
      IsSymmK _ 2 col ∧ ∀ c : Fin 2, ¬ HasMonoWheelK _ 2 col c (2 * m - 1) := by
  -- Literally `even_wheel_locbip_product` on 1-color K_3 (which is trivially locally bipartite: N(h) is K_2, 2-colorable) x 1-color K_{2m-1}
  have hlb3 : IsLocBipK 3 1 (fun _ _ => 0) := by
    refine ⟨fun _ h x => decide (x.1 = (h.1 + 1) % 3), ?_⟩
    intro c h a b hha hhb hab _ _ _
    fin_cases h <;> fin_cases a <;> fin_cases b <;> simp_all
  exact even_wheel_locbip_product 3 (2 * m - 1) 1 1 m (by omega) hm
    (fun _ _ => 0) (fun _ _ => rfl) hlb3
    (fun _ _ => 0) (fun _ _ => rfl) (fun c => by fin_cases c; exact no_even_wheel_1color m hm)

/-- Helper: circulant translation invariance lifts a vertex-0 bipartition witness `bip0` to full `IsLocBipK`. -/
lemma circulant_isLocBip (M K : ℕ) (hM : 0 < M) (dcol : Fin M → Fin K)
    (hsym_d : ∀ d : Fin M, dcol ⟨(M - d.1) % M, Nat.mod_lt _ hM⟩ = dcol d)
    (bip0 : Fin K → Fin M → Bool)
    (h0 : ∀ (c : Fin K) (x y : Fin M),
      x.1 ≠ 0 → y.1 ≠ 0 → x ≠ y →
      dcol x = c → dcol y = c →
      dcol ⟨(y.1 + M - x.1) % M, Nat.mod_lt _ hM⟩ = c →
      bip0 c x ≠ bip0 c y) :
    let col : Fin M → Fin M → Fin K := fun a b => dcol ⟨(b.1 + M - a.1) % M, Nat.mod_lt _ hM⟩
    IsSymmK M K col ∧ IsLocBipK M K col := by
  intro col
  have hsub_mod : ∀ a b : Fin M,
      (M - (b.1 + M - a.1) % M) % M = (a.1 + M - b.1) % M := by
    intro a b
    have ha := a.2; have hb := b.2
    by_cases h : a.1 ≤ b.1
    · have h1 : (b.1 + M - a.1) % M = b.1 - a.1 := by
        have : b.1 + M - a.1 = (b.1 - a.1) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      by_cases heq : a.1 = b.1
      · rw [heq]; simp
      · have h2 : M - (b.1 - a.1) = a.1 + M - b.1 := by omega
        rw [h2]
    · have h1 : (b.1 + M - a.1) % M = b.1 + M - a.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : M - (b.1 + M - a.1) = a.1 - b.1 := by omega
      have h3 : (a.1 + M - b.1) % M = a.1 - b.1 := by
        have : a.1 + M - b.1 = (a.1 - b.1) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2, h3, Nat.mod_eq_of_lt (by omega)]
  have hdiff_shift : ∀ h a b : Fin M,
      ((b.1 + M - h.1) % M + M - (a.1 + M - h.1) % M) % M = (b.1 + M - a.1) % M := by
    intro h a b
    have hh := h.2; have ha := a.2; have hb := b.2
    -- Pure ZMod M equality lifted to Nat % M
    have hz : (((b.1 + M - h.1) % M + M - (a.1 + M - h.1) % M : ℕ) : ZMod M) = ((b.1 + M - a.1 : ℕ) : ZMod M) := by
      have h1 : (a.1 + M - h.1) % M ≤ (b.1 + M - h.1) % M + M := by
        have := Nat.mod_lt (a.1 + M - h.1) hM; omega
      have h2 : h.1 ≤ b.1 + M := by omega
      have h3 : h.1 ≤ a.1 + M := by omega
      have h4 : a.1 ≤ b.1 + M := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
          Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4]
      simp only [Nat.cast_add, ZMod.natCast_self]
      ring
    have hmod_eq := congrArg ZMod.val hz
    have : NeZero M := ⟨by omega⟩
    simpa [ZMod.val_natCast] using hmod_eq
  refine ⟨?_, ?_⟩
  · intro a b; dsimp only [col]
    rw [← hsym_d ⟨(b.1 + M - a.1) % M, Nat.mod_lt _ hM⟩]
    congr 1; exact Fin.ext (by dsimp; exact hsub_mod a b)
  · refine ⟨fun c h x => bip0 c ⟨(x.1 + M - h.1) % M, Nat.mod_lt _ hM⟩, ?_⟩
    intro c h a b hha hhb hab eha ehb eab
    let x : Fin M := ⟨(a.1 + M - h.1) % M, Nat.mod_lt _ hM⟩
    let y : Fin M := ⟨(b.1 + M - h.1) % M, Nat.mod_lt _ hM⟩
    have hx0 : x.1 ≠ 0 := by
      intro h0'; apply hha; apply Fin.ext
      have ha := a.2; have hh := h.2
      by_cases hle : h.1 ≤ a.1
      · have : (a.1 + M - h.1) % M = a.1 - h.1 := by
          have e : a.1 + M - h.1 = (a.1 - h.1) + M := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp [x] at h0'; omega
      · have : (a.1 + M - h.1) % M = a.1 + M - h.1 := Nat.mod_eq_of_lt (by omega)
        dsimp [x] at h0'; omega
    have hy0 : y.1 ≠ 0 := by
      intro h0'; apply hhb; apply Fin.ext
      have hb := b.2; have hh := h.2
      by_cases hle : h.1 ≤ b.1
      · have : (b.1 + M - h.1) % M = b.1 - h.1 := by
          have e : b.1 + M - h.1 = (b.1 - h.1) + M := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp [y] at h0'; omega
      · have : (b.1 + M - h.1) % M = b.1 + M - h.1 := Nat.mod_eq_of_lt (by omega)
        dsimp [y] at h0'; omega
    have hxy : x ≠ y := by
      intro heq; apply hab; apply Fin.ext
      have h1 : (y.1 + M - x.1) % M = (b.1 + M - a.1) % M := hdiff_shift h a b
      rw [heq] at h1
      have h0' : (y.1 + M - y.1) % M = 0 := by
        have : y.1 + M - y.1 = M := by omega
        rw [this, Nat.mod_self]
      rw [h0'] at h1
      have ha := a.2; have hb := b.2
      by_cases hle : a.1 ≤ b.1
      · have : (b.1 + M - a.1) % M = b.1 - a.1 := by
          have e : b.1 + M - a.1 = (b.1 - a.1) + M := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (b.1 + M - a.1) % M = b.1 + M - a.1 := Nat.mod_eq_of_lt (by omega)
        omega
    have hxy_col : dcol ⟨(y.1 + M - x.1) % M, Nat.mod_lt _ hM⟩ = c := by
      have heq : (⟨(y.1 + M - x.1) % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨(b.1 + M - a.1) % M, Nat.mod_lt _ hM⟩ :=
        Fin.ext (hdiff_shift h a b)
      rw [heq]; exact eab
    exact h0 c x y hx0 hy0 hxy eha ehb hxy_col

/-! ## Concrete Locally-Bipartite Hosts: `K_13` (2-Color) & `K_70` (3-Color) -/

def dcol13 (d : Fin 13) : Fin 2 :=
  let s := min d.1 (13 - d.1)
  match s with | 1 | 2 | 4 => 0 | _ => 1

def bip0_13 (c : Fin 2) (x : Fin 13) : Bool :=
  match c.1, x.1 with
  | 0, 2 | 0, 9 | 0, 12 => true
  | 1, 6 | 1, 8 | 1, 10 => true
  | _, _ => false

lemma locbip13_symm_d : ∀ d : Fin 13, dcol13 ⟨(13 - d.1) % 13, Nat.mod_lt _ (by omega)⟩ = dcol13 d := by decide
lemma locbip13_h0 : ∀ (c : Fin 2) (x y : Fin 13),
    x.1 ≠ 0 → y.1 ≠ 0 → x ≠ y → dcol13 x = c → dcol13 y = c →
    dcol13 ⟨(y.1 + 13 - x.1) % 13, Nat.mod_lt _ (by omega)⟩ = c → bip0_13 c x ≠ bip0_13 c y := by decide

def col13 (a b : Fin 13) : Fin 2 := dcol13 ⟨(b.1 + 13 - a.1) % 13, Nat.mod_lt _ (by omega)⟩
lemma col13_spec : IsSymmK 13 2 col13 ∧ IsLocBipK 13 2 col13 :=
  circulant_isLocBip 13 2 (by omega) dcol13 locbip13_symm_d bip0_13 locbip13_h0

/-- 3-color locally-bipartite circulant on `K_70`. -/
def dcol70 (d : Fin 70) : Fin 3 :=
  let s := min d.1 (70 - d.1)
  match s with
  | 1 | 3 | 4 | 6 | 8 | 11 | 15 | 22 | 23 | 27 | 30 => 0
  | 7 | 10 | 14 | 17 | 20 | 26 | 29 | 31 | 32 | 33 | 34 | 35 => 1
  | _ => 2

def bip0_70 (c : Fin 3) (x : Fin 70) : Bool :=
  match c.1 with
  | 0 => x.1 ∈ ([4, 6, 11, 23, 30, 43, 48, 55, 62, 67, 69] : List ℕ)
  | 1 => x.1 ∈ ([14, 17, 20, 33, 36, 38, 39, 41, 44, 60, 63] : List ℕ)
  | _ => x.1 ∈ ([18, 21, 24, 25, 28, 51, 54, 57, 58, 61, 65, 68] : List ℕ)

lemma locbip70_symm_d : ∀ d : Fin 70, dcol70 ⟨(70 - d.1) % 70, Nat.mod_lt _ (by omega)⟩ = dcol70 d := by decide
lemma locbip70_h0 : ∀ (c : Fin 3) (x y : Fin 70),
    x.1 ≠ 0 → y.1 ≠ 0 → x ≠ y → dcol70 x = c → dcol70 y = c →
    dcol70 ⟨(y.1 + 70 - x.1) % 70, Nat.mod_lt _ (by omega)⟩ = c → bip0_70 c x ≠ bip0_70 c y := by decide

def col70 (a b : Fin 70) : Fin 3 := dcol70 ⟨(b.1 + 70 - a.1) % 70, Nat.mod_lt _ (by omega)⟩
lemma col70_spec : IsSymmK 70 3 col70 ∧ IsLocBipK 70 3 col70 :=
  circulant_isLocBip 70 3 (by omega) dcol70 locbip70_symm_d bip0_70 locbip70_h0

/-- **`R_3(W_{2m}) ≥ 13*(2m - 1) + 1`.** -/
theorem even_wheel_ramsey_3color_13n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (13 * (2 * m - 1)) → Fin (13 * (2 * m - 1)) → Fin 3,
      IsSymmK _ 3 col ∧ ∀ c : Fin 3, ¬ HasMonoWheelK _ 3 col c (2 * m - 1) :=
  even_wheel_locbip_product 13 (2 * m - 1) 2 1 m (by omega) hm
    col13 col13_spec.1 col13_spec.2
    (fun _ _ => 0) (fun _ _ => rfl) (fun c => by fin_cases c; exact no_even_wheel_1color m hm)

/-- **`R_4(W_{2m}) ≥ 70*(2m - 1) + 1`.** -/
theorem even_wheel_ramsey_4color_70n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (70 * (2 * m - 1)) → Fin (70 * (2 * m - 1)) → Fin 4,
      IsSymmK _ 4 col ∧ ∀ c : Fin 4, ¬ HasMonoWheelK _ 4 col c (2 * m - 1) :=
  even_wheel_locbip_product 70 (2 * m - 1) 3 1 m (by omega) hm
    col70 col70_spec.1 col70_spec.2
    (fun _ _ => 0) (fun _ _ => rfl) (fun c => by fin_cases c; exact no_even_wheel_1color m hm)

/-- **`R_5(W_{2m}) ≥ 210*(2m - 1) + 1`.** -/
theorem even_wheel_ramsey_5color_210n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (70 * (3 * (2 * m - 1))) → Fin (70 * (3 * (2 * m - 1))) → Fin 5,
      IsSymmK _ 5 col ∧ ∀ c : Fin 5, ¬ HasMonoWheelK _ 5 col c (2 * m - 1) := by
  obtain ⟨c2, hs2, hnw2⟩ := even_wheel_2color_3n m hm
  exact even_wheel_locbip_product 70 (3 * (2 * m - 1)) 3 2 m (by omega) hm
    col70 col70_spec.1 col70_spec.2 c2 hs2 hnw2

/-- **`R_6(W_{2m}) ≥ 910*(2m - 1) + 1`.** -/
theorem even_wheel_ramsey_6color_910n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (70 * (13 * (2 * m - 1))) → Fin (70 * (13 * (2 * m - 1))) → Fin 6,
      IsSymmK _ 6 col ∧ ∀ c : Fin 6, ¬ HasMonoWheelK _ 6 col c (2 * m - 1) := by
  obtain ⟨c3, hs3, hnw3⟩ := even_wheel_ramsey_3color_13n m hm
  exact even_wheel_locbip_product 70 (13 * (2 * m - 1)) 3 3 m (by omega) hm
    col70 col70_spec.1 col70_spec.2 c3 hs3 hnw3

/-- **Exponential base `3.0000^k -> 70^{k/3} = 4.1213^k` for all `t ≥ 0`.**
    For every `t ≥ 0` and every `m ≥ 2`, `R_{3*t + 1}(W_{2*m}) ≥ 70^t * (2*m - 1) + 1`. -/
theorem even_wheel_ramsey_all_k_70pow (t m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (70 ^ t * (2 * m - 1)) → Fin (70 ^ t * (2 * m - 1)) → Fin (3 * t + 1),
      IsSymmK _ (3 * t + 1) col ∧ ∀ c : Fin (3 * t + 1), ¬ HasMonoWheelK _ (3 * t + 1) col c (2 * m - 1) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun c => by fin_cases c; intro ⟨f, hf, _, _⟩; have := Fintype.card_le_of_injective f hf; simp at this⟩
  | succ t ih =>
    obtain ⟨cprev, hsprev, hnwprev⟩ := ih
    have hpos : 0 < 70 ^ t * (2 * m - 1) := Nat.mul_pos (pow_pos (by omega) t) (by omega)
    obtain ⟨col, hsym, hnw⟩ := even_wheel_locbip_product 70 (70 ^ t * (2 * m - 1)) 3 (3 * t + 1) m hpos hm
      col70 col70_spec.1 col70_spec.2 cprev hsprev hnwprev
    have hN : 70 ^ (t + 1) * (2 * m - 1) = 70 * (70 ^ t * (2 * m - 1)) := by ring
    have hK : 3 * (t + 1) + 1 = 3 + (3 * t + 1) := by omega
    refine ⟨fun u v => ⟨(col ⟨u.1, by omega⟩ ⟨v.1, by omega⟩).1, by omega⟩,
      fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym _ _)),
      fun c ⟨f, hf, hsp, hrm⟩ => ?_⟩
    apply hnw ⟨c.1, by omega⟩
    refine ⟨fun i => ⟨(f i).1, by omega⟩,
      fun x y hxy => hf (Fin.ext (by simpa using congrArg Fin.val hxy)),
      fun i => Fin.ext (by simpa using congrArg Fin.val (hsp i)),
      fun i => Fin.ext (by simpa using congrArg Fin.val (hrm i))⟩

/-! ## Part 3: Multicolor Book Ramsey Product & Exponential Chung–Paley Towers -/

/-- **Multiplicative Product Theorem for Multicolor Book Ramsey `R_k(B_n)`.**
    `R_{K1 + K2}(B_n) - 1 ≥ (R_{K1}(K_3) - 1) * (R_{K2}(B_n) - 1)`. -/
theorem book_ramsey_product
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
theorem book_ramsey_all_k_chung (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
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
theorem book_ramsey_all_k_of_2color (k n L : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) (hL : 0 < L)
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


/-!
### SECTION 4: Exact Algebraic Paley Book-Freeness (`∀ prime p = 4n + 1, R_2(B_n) ≥ 4n + 2`)
and All-`k` Paley–Chung Exponential Book Ramsey Tower (`R_k(B_n) ≥ f(k-2)*(4n+1) + 1`)
-/

private lemma zmod_mul_isSquare_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨ma, hma⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha0))
  obtain ⟨mb, hmb⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 b hb0))
  have ha_odd : ma % 2 ≠ 0 := by
    intro hev
    apply ha
    refine ⟨((g ^ (ma / 2) : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hm : ma / 2 + ma / 2 = ma := by omega
    have hu : (g ^ (ma / 2)) * (g ^ (ma / 2)) = Units.mk0 a ha0 := by
      rw [← zpow_add, hm, hma]
    have hval := congrArg Units.val hu
    simpa using hval.symm
  have hb_odd : mb % 2 ≠ 0 := by
    intro hev
    apply hb
    refine ⟨((g ^ (mb / 2) : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hm : mb / 2 + mb / 2 = mb := by omega
    have hu : (g ^ (mb / 2)) * (g ^ (mb / 2)) = Units.mk0 b hb0 := by
      rw [← zpow_add, hm, hmb]
    have hval := congrArg Units.val hu
    simpa using hval.symm
  refine ⟨((g ^ ((ma + mb) / 2) : (ZMod p)ˣ) : ZMod p), ?_⟩
  have hsum : (ma + mb) / 2 + (ma + mb) / 2 = ma + mb := by omega
  have hu : (g ^ ((ma + mb) / 2)) * (g ^ ((ma + mb) / 2)) = Units.mk0 a ha0 * Units.mk0 b hb0 := by
    rw [← zpow_add, hsum, zpow_add, hma, hmb]
  have hval := congrArg Units.val hu
  simpa using hval.symm

/-- **Paley `P(4n+1)` Book-Freeness for all Primes `p = 4n + 1`.**
    For every `n ≥ 1` with `4*n + 1` prime, the Paley 2-coloring of `K_{4n+1}` has no monochromatic book `B_n`
    (every edge has at most `n - 1` monochromatic common neighbors, proved by the exact 4-to-1 fiber map
    `y = a^2 = b^2 + 1 ↦ {a+b, a-b, -(a+b), -(a-b)} ⊆ (ZMod p) \ {0, 1, -1, i, -i}`). -/
theorem paley_book_free_prime (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (4 * n + 1)) :
    ∃ col : Fin (4 * n + 1) → Fin (4 * n + 1) → Fin 2,
      IsSymmK (4 * n + 1) 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK (4 * n + 1) 2 col c n := by
  classical
  let p := 4 * n + 1
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg1_sq : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by dsimp only [p]; omega)
  obtain ⟨ii, hii⟩ := hneg1_sq
  have hii_sq : ii * ii = -1 := hii.symm
  let toZ : Fin p → ZMod p := fun x => (x.1 : ZMod p)
  have toZ_inj : Function.Injective toZ := by
    intro x y hxy
    have h1 : x.1 % p = y.1 % p := by
      have := congrArg ZMod.val hxy
      simpa [toZ, ZMod.val_natCast] using this
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at h1)
  let col : Fin p → Fin p → Fin 2 := fun u v =>
    if IsSquare (toZ u - toZ v) then 0 else 1
  have hsym : IsSymmK p 2 col := by
    intro u v; dsimp only [col]
    have hsub : toZ v - toZ u = (-1 : ZMod p) * (toZ u - toZ v) := by ring
    have hiff : IsSquare (toZ u - toZ v) ↔ IsSquare (toZ v - toZ u) := by
      constructor
      · rintro ⟨r, hr⟩; refine ⟨ii * r, ?_⟩
        rw [hsub, hr]; calc (-1 : ZMod p) * (r * r) = (ii * ii) * (r * r) := by rw [hii_sq]
          _ = ii * r * (ii * r) := by ring
      · rintro ⟨r, hr⟩; refine ⟨ii * r, ?_⟩
        have hsub' : toZ u - toZ v = (-1 : ZMod p) * (toZ v - toZ u) := by ring
        rw [hsub', hr]; calc (-1 : ZMod p) * (r * r) = (ii * ii) * (r * r) := by rw [hii_sq]
          _ = ii * r * (ii * r) := by ring
    by_cases h : IsSquare (toZ u - toZ v)
    · simp only [h, hiff.mp h, ↓reduceIte]
    · simp only [h, show ¬ IsSquare (toZ v - toZ u) from fun h' => h (hiff.mpr h'), ↓reduceIte]
  let S : Finset (ZMod p) :=
    Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y - 1 ≠ 0 ∧ IsSquare y ∧ IsSquare (y - 1))
  have hS_le : S.card ≤ n - 1 := by
    let ra : ZMod p → ZMod p := fun y => if h : IsSquare y then Classical.choose h else 0
    let rb : ZMod p → ZMod p := fun y => if h : IsSquare (y - 1) then Classical.choose h else 0
    have hra : ∀ y ∈ S, ra y * ra y = y := fun y hy => by
      have h1 : IsSquare y := (Finset.mem_filter.mp hy).2.2.2.1
      dsimp only [ra]; simp only [h1, ↓reduceDIte]; exact (Classical.choose_spec h1).symm
    have hrb : ∀ y ∈ S, rb y * rb y = y - 1 := fun y hy => by
      have h1 : IsSquare (y - 1) := (Finset.mem_filter.mp hy).2.2.2.2
      dsimp only [rb]; simp only [h1, ↓reduceDIte]; exact (Classical.choose_spec h1).symm
    let fib : ZMod p → Finset (ZMod p) := fun y =>
      {ra y + rb y, ra y - rb y, -(ra y + rb y), -(ra y - rb y)}
    have hrec : ∀ y ∈ S, ∀ t ∈ fib y, t ≠ 0 ∧ ((t + t⁻¹) * (2 : ZMod p)⁻¹) * ((t + t⁻¹) * (2 : ZMod p)⁻¹) = y := by
      intro y hy t ht
      set a := ra y; set b := rb y
      have ha2 : a * a = y := hra y hy
      have hb2 : b * b = y - 1 := hrb y hy
      have hab1 : (a + b) * (a - b) = 1 := by linear_combination ha2 - hb2
      have hab_ne : a + b ≠ 0 := fun h => by rw [h, zero_mul] at hab1; exact zero_ne_one hab1
      have hba_ne : a - b ≠ 0 := fun h => by rw [h, mul_zero] at hab1; exact zero_ne_one hab1
      have hinv1 : (a + b)⁻¹ = a - b := inv_eq_of_mul_eq_one_right hab1
      have hinv2 : (a - b)⁻¹ = a + b := inv_eq_of_mul_eq_one_left hab1
      have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hp2
      simp only [fib, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · refine ⟨hab_ne, ?_⟩
        rw [hinv1]; have : (a + b + (a - b)) * (2 : ZMod p)⁻¹ = a := by linear_combination a * h2inv
        rw [this, ha2]
      · refine ⟨hba_ne, ?_⟩
        rw [hinv2]; have : (a - b + (a + b)) * (2 : ZMod p)⁻¹ = a := by linear_combination a * h2inv
        rw [this, ha2]
      · refine ⟨neg_ne_zero.mpr hab_ne, ?_⟩
        rw [inv_neg, hinv1]
        have : (-(a + b) + -(a - b)) * (2 : ZMod p)⁻¹ = -a := by linear_combination (-a) * h2inv
        rw [this]; linear_combination ha2
      · refine ⟨neg_ne_zero.mpr hba_ne, ?_⟩
        rw [inv_neg, hinv2]
        have : (-(a - b) + -(a + b)) * (2 : ZMod p)⁻¹ = -a := by linear_combination (-a) * h2inv
        rw [this]; linear_combination ha2
    have hfib_card : ∀ y ∈ S, (fib y).card = 4 := by
      intro y hy
      set a := ra y; set b := rb y
      have ha2 : a * a = y := hra y hy
      have hb2 : b * b = y - 1 := hrb y hy
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2.1
      have hy1 : y - 1 ≠ 0 := (Finset.mem_filter.mp hy).2.2.1
      have ha0 : a ≠ 0 := fun h => hy0 (by rw [← ha2, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => hy1 (by rw [← hb2, h, zero_mul])
      have hab1 : (a + b) * (a - b) = 1 := by linear_combination ha2 - hb2
      have hab_ne : a + b ≠ 0 := fun h => by rw [h, zero_mul] at hab1; exact zero_ne_one hab1
      have hba_ne : a - b ≠ 0 := fun h => by rw [h, mul_zero] at hab1; exact zero_ne_one hab1
      have h12 : a + b ≠ a - b := fun h => mul_ne_zero hp2 hb0 (by linear_combination h)
      have h13 : a + b ≠ -(a + b) := fun h => mul_ne_zero hp2 hab_ne (by linear_combination h)
      have h14 : a + b ≠ -(a - b) := fun h => mul_ne_zero hp2 ha0 (by linear_combination h)
      have h23 : a - b ≠ -(a + b) := fun h => mul_ne_zero hp2 ha0 (by linear_combination h)
      have h24 : a - b ≠ -(a - b) := fun h => mul_ne_zero hp2 hba_ne (by linear_combination h)
      have h34 : -(a + b) ≠ -(a - b) := fun h => h12 (neg_inj.mp h)
      dsimp only [fib]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact h34
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
    let E : Finset (ZMod p) := {0, 1, -1, ii, -ii}
    have hE_card : E.card = 5 := by
      have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      have h0n1 : (0 : ZMod p) ≠ -1 := fun h => zero_ne_one (by linear_combination -h)
      have h0i : (0 : ZMod p) ≠ ii := fun h => by
        rw [← h, zero_mul] at hii_sq; exact zero_ne_one (by linear_combination -hii_sq)
      have h0ni : (0 : ZMod p) ≠ -ii := fun h => h0i (by linear_combination -h)
      have h1n1 : (1 : ZMod p) ≠ -1 := fun h => hp2 (by linear_combination h)
      have h1i : (1 : ZMod p) ≠ ii := fun h => hp2 (by linear_combination (1 + ii) * h + hii_sq)
      have h1ni : (1 : ZMod p) ≠ -ii := fun h => hp2 (by linear_combination (1 - ii) * h + hii_sq)
      have hn1i : (-1 : ZMod p) ≠ ii := fun h => h1ni (by linear_combination -h)
      have hn1ni : (-1 : ZMod p) ≠ -ii := fun h => h1i (by linear_combination -h)
      have hini : ii ≠ -ii := fun h => mul_ne_zero hp2 h0i.symm (by linear_combination h)
      dsimp only [E]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hini
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hn1i, hn1ni⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1n1, h1i, h1ni⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h0n1, h0i, h0ni⟩
    have hi_inv : ii⁻¹ = -ii := inv_eq_of_mul_eq_one_right (by linear_combination -hii_sq)
    have hni_inv : (-ii)⁻¹ = ii := inv_eq_of_mul_eq_one_right (by linear_combination -hii_sq)
    have hsub_compl : S.biUnion fib ⊆ Finset.univ \ E := by
      intro t ht
      obtain ⟨y, hy, hty⟩ := Finset.mem_biUnion.mp ht
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun htE => ?_⟩
      obtain ⟨ht0, hty_eq⟩ := hrec y hy t hty
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2.1
      have hy1 : y - 1 ≠ 0 := (Finset.mem_filter.mp hy).2.2.1
      have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hp2
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at htE
      rcases htE with ht | ht | ht | ht | ht
      · exact ht0 ht
      · rw [ht, inv_one] at hty_eq
        have h1 : ((1 : ZMod p) + 1) * (2 : ZMod p)⁻¹ = 1 := by linear_combination h2inv
        rw [h1, mul_one] at hty_eq; exact hy1 (by rw [← hty_eq]; ring)
      · rw [ht, inv_neg, inv_one] at hty_eq
        have h1 : ((-1 : ZMod p) + -1) * (2 : ZMod p)⁻¹ = -1 := by linear_combination -h2inv
        rw [h1] at hty_eq; exact hy1 (by rw [← hty_eq]; ring)
      · rw [ht, hi_inv] at hty_eq; simp at hty_eq; exact hy0 hty_eq.symm
      · rw [ht, hni_inv] at hty_eq; simp at hty_eq; exact hy0 hty_eq.symm
    have hdisj : (S : Set (ZMod p)).PairwiseDisjoint fib := by
      intro y1 hy1 y2 hy2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t ht1 ht2
      have e1 := (hrec y1 hy1 t ht1).2
      have e2 := (hrec y2 hy2 t ht2).2
      exact hne (e1.symm.trans e2)
    have h4S : 4 * S.card = (S.biUnion fib).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun y hy => hfib_card y hy),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have hcompl_card : (Finset.univ \ E).card = p - 5 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hE_card]
    have hle := Finset.card_le_card hsub_compl
    rw [← h4S, hcompl_card] at hle
    dsimp only [p] at hle; omega
  refine ⟨col, hsym, fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
  have hduv : toZ v - toZ u ≠ 0 := sub_ne_zero.mpr (fun h => huv (toZ_inj h.symm))
  let phi : Fin n → ZMod p := fun i => (toZ (g i) - toZ u) * (toZ v - toZ u)⁻¹
  have hphi_inj : Function.Injective phi := by
    intro i j hij
    have h1 : toZ (g i) - toZ u = toZ (g j) - toZ u := by
      have := congrArg (· * (toZ v - toZ u)) hij
      simpa [phi, mul_assoc, inv_mul_cancel₀ hduv] using this
    exact hginj (toZ_inj (sub_left_inj.mp h1))
  have hphi_mem : ∀ i : Fin n, phi i ∈ S := by
    intro i
    obtain ⟨hgu, hgv, hcol1, hcol2⟩ := hpg i
    have hdu : toZ (g i) - toZ u ≠ 0 := sub_ne_zero.mpr (fun h => hgu (toZ_inj h))
    have hdv : toZ (g i) - toZ v ≠ 0 := sub_ne_zero.mpr (fun h => hgv (toZ_inj h))
    have hy0 : phi i ≠ 0 := mul_ne_zero hdu (inv_ne_zero hduv)
    have hy_sub : phi i - 1 = (toZ (g i) - toZ v) * (toZ v - toZ u)⁻¹ := by
      dsimp only [phi]
      have hinv : (toZ v - toZ u) * (toZ v - toZ u)⁻¹ = 1 := mul_inv_cancel₀ hduv
      linear_combination hinv
    have hy1 : phi i - 1 ≠ 0 := by rw [hy_sub]; exact mul_ne_zero hdv (inv_ne_zero hduv)
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hy0, hy1, ?_⟩
    fin_cases c
    · have hsq_uv : IsSquare (toZ v - toZ u) := by
        have hcol' : col v u = 0 := by rw [hsym]; exact hcuv
        dsimp only [col] at hcol'; by_contra h; simp only [h, ↓reduceIte] at hcol'; exact absurd hcol' (by decide)
      have hsq_inv : IsSquare (toZ v - toZ u)⁻¹ := by
        rcases hsq_uv with ⟨r, hr⟩; exact ⟨r⁻¹, by rw [hr, mul_inv]⟩
      have hsq_gu : IsSquare (toZ (g i) - toZ u) := by
        have hcol' : col (g i) u = 0 := by rw [hsym]; exact hcol1
        dsimp only [col] at hcol'; by_contra h; simp only [h, ↓reduceIte] at hcol'; exact absurd hcol' (by decide)
      have hsq_gv : IsSquare (toZ (g i) - toZ v) := by
        have hcol' : col (g i) v = 0 := by rw [hsym]; exact hcol2
        dsimp only [col] at hcol'; by_contra h; simp only [h, ↓reduceIte] at hcol'; exact absurd hcol' (by decide)
      exact ⟨hsq_gu.mul hsq_inv, by rw [hy_sub]; exact hsq_gv.mul hsq_inv⟩
    · have hnsq_uv : ¬ IsSquare (toZ v - toZ u) := by
        have hcol' : col v u = 1 := by rw [hsym]; exact hcuv
        dsimp only [col] at hcol'; intro h; simp only [h, ↓reduceIte] at hcol'; exact absurd hcol' (by decide)
      have hnsq_inv : ¬ IsSquare (toZ v - toZ u)⁻¹ := by
        rintro ⟨r, hr⟩; apply hnsq_uv; refine ⟨r⁻¹, ?_⟩
        have := congrArg Inv.inv hr; simpa [inv_inv, mul_inv] using this
      have hnsq_gu : ¬ IsSquare (toZ (g i) - toZ u) := by
        have hcol' : col (g i) u = 1 := by rw [hsym]; exact hcol1
        dsimp only [col] at hcol'; intro h; simp only [h, ↓reduceIte] at hcol'; exact absurd hcol' (by decide)
      have hnsq_gv : ¬ IsSquare (toZ (g i) - toZ v) := by
        have hcol' : col (g i) v = 1 := by rw [hsym]; exact hcol2
        dsimp only [col] at hcol'; intro h; simp only [h, ↓reduceIte] at hcol'; exact absurd hcol' (by decide)
      exact ⟨zmod_mul_isSquare_of_not_isSquare hdu (inv_ne_zero hduv) hnsq_gu hnsq_inv,
             by rw [hy_sub]; exact zmod_mul_isSquare_of_not_isSquare hdv (inv_ne_zero hduv) hnsq_gv hnsq_inv⟩
  have hcard : n ≤ S.card := by
    have h1 := Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hphi_mem i) : Finset.univ.image phi ⊆ S)
    rwa [Finset.card_image_of_injective _ hphi_inj, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **All-`k` Paley–Chung Exponential Book Ramsey Tower.**
    For every `k ≥ 3` and every prime `p = 4*n + 1` (`n ≥ 1`):
      `R_k(B_n) ≥ chungF (k - 2) * (4 * n + 1) + 1`
    Explicitly:
    - `k = 4`: `R_4(B_n) ≥ 20*n + 6`
    - `k = 5`: `R_5(B_n) ≥ 64*n + 17`
    - `k = 6`: `R_6(B_n) ≥ 200*n + 51`
    - `k = 7`: `R_7(B_n) ≥ 620*n + 156`
    - Asymptotically `0.4152 * 3.1038^k * n`. -/
theorem book_ramsey_all_k_paley (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) (hp : Nat.Prime (4 * n + 1)) :
    ∃ col : Fin (chungF (k - 2) * (4 * n + 1)) → Fin (chungF (k - 2) * (4 * n + 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoBookK _ k col c n := by
  obtain ⟨c2, hs2, hnb2⟩ := paley_book_free_prime n hn hp
  exact book_ramsey_all_k_of_2color k n (4 * n + 1) hk hn (by omega) c2 hs2 hnb2

end ChungWheelBook

#print axioms ChungWheelBook.chung_tf_step
#print axioms ChungWheelBook.chung_tf_tower
#print axioms ChungWheelBook.fan_ramsey_all_k_chung
#print axioms ChungWheelBook.even_wheel_locbip_product
#print axioms ChungWheelBook.even_wheel_ramsey_3color_13n
#print axioms ChungWheelBook.even_wheel_ramsey_4color_70n
#print axioms ChungWheelBook.even_wheel_ramsey_5color_210n
#print axioms ChungWheelBook.even_wheel_ramsey_6color_910n
#print axioms ChungWheelBook.even_wheel_ramsey_all_k_70pow
#print axioms ChungWheelBook.book_ramsey_product
#print axioms ChungWheelBook.book_ramsey_all_k_chung
#print axioms ChungWheelBook.book_ramsey_all_k_of_2color
#print axioms ChungWheelBook.paley_book_free_prime
#print axioms ChungWheelBook.book_ramsey_all_k_paley

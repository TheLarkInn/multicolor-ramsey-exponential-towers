import Mathlib

/-!
# Books for every `n ≥ 1` over finite fields, and odd cycles

* `paley_book_free_finfield`: for a finite field of order `q ≡ 1 (mod 4)`, every edge of the
  Paley coloring has `(q - 5)/4` common neighbors in its color.
* `book_ramsey_2color_every_n`: `R(B_n, B_n) ≥ ⌊7n/2⌋ + 1` for every `n ≥ 1`.
* `book_ramsey_all_k_every_n`: the product with Chung's triangle-free coloring.
* `odd_cycle_all_k_2pow`: `R_k(C_{2m+1}) ≥ 2^k m + 1`, a bound of Bondy and Erdős (1973).

`R(B_n, B_n) = (4 + o(1)) n` is known (Rousseau–Sheehan 1978; Nikiforov–Rousseau–Schelp 2005).
The value of the first bound is that it holds at every `n` with no arithmetic condition.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace PrimeFreeBook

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
theorem paley_book_free_finfield {F : Type*} [Field F] [Fintype F] (n : ℕ)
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
theorem paley_book_free_prime_power (p r n : ℕ) (hp : Nat.Prime p) (hr : r ≠ 0)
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
theorem book_ramsey_2color_every_n (n : ℕ) (hn : 1 ≤ n) :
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
theorem book_ramsey_all_k_every_n (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (chungF (k - 2) * ((7 * n) / 2)) → Fin (chungF (k - 2) * ((7 * n) / 2)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoBookK _ k col c n := by
  obtain ⟨c2, hs2, hnb2⟩ := book_ramsey_2color_every_n n hn
  exact book_ramsey_all_k_of_2color k n ((7 * n) / 2) hk hn (by omega) c2 hs2 hnb2

/-! ## Part 4: All-`k` Odd-Cycle & Non-Bipartite Theta Graph Ramsey Theorem (`2^k · m + 1`) -/

def HasMonoCycleK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (L : ℕ) : Prop :=
  ∃ v : Fin L → Fin N, Function.Injective v ∧
    ∀ a : Fin L, col (v a)
      (v ⟨(a.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a))⟩) = c

/-- **All-`k` Multicolor Odd-Cycle & Non-Bipartite Theta Ramsey Theorem.**
    For every `k ≥ 1` and every `m ≥ 1`, there exists a symmetric `k`-coloring of `K_{2^k * m}`
    with no monochromatic odd cycle `C_{2m+1}` (hence no monochromatic non-bipartite Theta graph
    containing `C_{2m+1}`), proving `R_k(C_{2m+1}) ≥ 2^k * m + 1`. -/
theorem odd_cycle_all_k_2pow (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ col : Fin (2 ^ k * m) → Fin (2 ^ k * m) → Fin k,
      IsSymmK (2 ^ k * m) k col ∧ ∀ c : Fin k, ¬ HasMonoCycleK (2 ^ k * m) k col c (2 * m + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun _ _ => 0, fun _ _ => rfl, fun c ⟨v, hvinj, _⟩ => ?_⟩
      have hle := Fintype.card_le_of_injective v hvinj
      simp only [Fintype.card_fin] at hle
      have : 2 ^ 1 * m = 2 * m := by ring
      omega
    | succ k' =>
      obtain ⟨cPrev, hsPrev, hncPrev⟩ := ih (by omega)
      let K : ℕ := k' + 1
      let M : ℕ := 2 ^ K * m
      have hMpos : 0 < M := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hN : 2 ^ (K + 1) * m = 2 * M := by dsimp only [M]; ring
      let blk : Fin (2 * M) → Bool := fun x => decide (x.1 < M)
      let loc : Fin (2 * M) → Fin M := fun x => ⟨x.1 % M, Nat.mod_lt x.1 hMpos⟩
      let col2 : Fin (2 * M) → Fin (2 * M) → Fin (K + 1) := fun x y =>
        if blk x = blk y then ⟨(cPrev (loc x) (loc y)).1, by omega⟩
        else ⟨K, by omega⟩
      have hsym2 : IsSymmK (2 * M) (K + 1) col2 := by
        intro x y; dsimp only [col2]
        split_ifs with h1 h2 h2
        · exact Fin.ext (by dsimp only; exact congrArg Fin.val (hsPrev _ _))
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rfl
      have hloc_inj : ∀ x y : Fin (2 * M), blk x = blk y → x ≠ y → loc x ≠ loc y := by
        intro x y hb hne heq
        apply hne; apply Fin.ext
        have hmv : x.1 % M = y.1 % M := congrArg Fin.val heq
        have hbx : (x.1 < M) ↔ (y.1 < M) := decide_eq_decide.mp hb
        by_cases hx : x.1 < M
        · have hy : y.1 < M := hbx.mp hx
          rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmv; exact hmv
        · have hy : ¬ y.1 < M := fun hy => hx (hbx.mpr hy)
          have hxm : x.1 % M = x.1 - M := by
            have := Nat.mod_eq_sub_mod (show M ≤ x.1 by omega)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hym : y.1 % M = y.1 - M := by
            have := Nat.mod_eq_sub_mod (show M ≤ y.1 by omega)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
      have hnc2 : ∀ c : Fin (K + 1), ¬ HasMonoCycleK (2 * M) (K + 1) col2 c (2 * m + 1) := by
        intro c ⟨v, hvinj, hrim⟩
        by_cases hc : c.1 < K
        · have hsame : ∀ x y : Fin (2 * M), col2 x y = c → blk x = blk y ∧ cPrev (loc x) (loc y) = ⟨c.1, hc⟩ := by
            intro x y hxy; dsimp only [col2] at hxy
            by_cases hb : blk x = blk y
            · simp only [hb, ↓reduceIte] at hxy
              exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
            · simp only [hb, ↓reduceIte] at hxy
              have : K = c.1 := congrArg Fin.val hxy; omega
          have hblk_const : ∀ j : ℕ, (hj : j < 2 * m + 1) → blk (v ⟨j, hj⟩) = blk (v ⟨0, by omega⟩) := by
            intro j
            induction j with
            | zero => intro _; rfl
            | succ j ihj =>
              intro hj
              have hprev := ihj (by omega)
              have hedge := hrim ⟨j, by omega⟩
              have hnxt : (⟨(j + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = ⟨j + 1, hj⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hj)
              rw [hnxt] at hedge
              exact (hsame _ _ hedge).1.symm.trans hprev
          apply hncPrev ⟨c.1, hc⟩
          refine ⟨fun a => loc (v a), ?_, fun a => ?_⟩
          · intro a b hab
            by_contra hne
            have hba : blk (v a) = blk (v b) :=
              (hblk_const a.1 a.2).trans (hblk_const b.1 b.2).symm
            exact hloc_inj (v a) (v b) hba (fun e => hne (hvinj e)) hab
          · exact (hsame _ _ (hrim a)).2
        · have hdiff : ∀ x y : Fin (2 * M), col2 x y = c → blk x ≠ blk y := by
            intro x y hxy hb; dsimp only [col2] at hxy
            simp only [hb, ↓reduceIte] at hxy
            have hv : (cPrev (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy
            have := (cPrev (loc x) (loc y)).2; omega
          have halt : ∀ j : ℕ, (hj : j < 2 * m + 1) →
              blk (v ⟨j, hj⟩) = if j % 2 = 0 then blk (v ⟨0, by omega⟩) else !blk (v ⟨0, by omega⟩) := by
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ihj =>
              intro hj
              have hprev := ihj (by omega)
              have hedge := hrim ⟨j, by omega⟩
              have hnxt : (⟨(j + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = ⟨j + 1, hj⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hj)
              rw [hnxt] at hedge
              have hne := hdiff _ _ hedge
              rw [hprev] at hne
              by_cases hp : j % 2 = 0
              · have hp1 : (j + 1) % 2 ≠ 0 := by omega
                simp only [hp, ↓reduceIte] at hne
                simp only [hp1, ↓reduceIte]
                cases h0 : blk (v ⟨0, by omega⟩) <;> cases h1 : blk (v ⟨j + 1, hj⟩) <;> simp_all
              · have hp1 : (j + 1) % 2 = 0 := by omega
                simp only [hp, ↓reduceIte] at hne
                simp only [hp1, ↓reduceIte]
                cases h0 : blk (v ⟨0, by omega⟩) <;> cases h1 : blk (v ⟨j + 1, hj⟩) <;> simp_all
          have hlast := halt (2 * m) (by omega)
          have heven : (2 * m) % 2 = 0 := by omega
          simp only [heven, ↓reduceIte] at hlast
          have hclose := hrim ⟨2 * m, by omega⟩
          have hwrap : (⟨(2 * m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (Nat.mod_self (2 * m + 1))
          rw [hwrap] at hclose
          exact hdiff _ _ hclose hlast
      refine ⟨fun u v => col2 (Fin.cast hN u) (Fin.cast hN v),
              fun u v => hsym2 _ _, fun c ⟨v, hvinj, hrim⟩ => ?_⟩
      exact hnc2 c ⟨fun a => Fin.cast hN (v a), fun a b e => hvinj (Fin.cast_injective hN e), hrim⟩

end PrimeFreeBook

#print axioms PrimeFreeBook.paley_book_free_finfield
#print axioms PrimeFreeBook.paley_book_free_prime_power
#print axioms PrimeFreeBook.book_ramsey_2color_every_n
#print axioms PrimeFreeBook.book_ramsey_all_k_every_n
#print axioms PrimeFreeBook.odd_cycle_all_k_2pow

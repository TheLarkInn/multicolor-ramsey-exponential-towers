import Mathlib

/-!
# A locally bipartite 4-coloring of `K_324`, 3-spine books, and books for all `n ≥ 65`

* `even_wheel_ramsey_*`: products with the circulant `K_324` avoid `W_{2m} = K_1 + C_{2m-1}`.
* `gen_book3_*`: the same hosts for `B_n^{(3)} = K_3 + n K_1`.
* `hadamard_paley_book_free`: the Kronecker product of a regular Hadamard matrix with a Paley
  matrix gives a `B_n`-free 2-coloring on `q 4^r` vertices.
* `book_ramsey_2color_all_n`: `R(B_n, B_n) ≥ ⌊(7n+1)/2⌋ + 1` for every `n ≥ 65`.

Rousseau and Sheehan (1978) and Nikiforov, Rousseau and Schelp (2005) give
`R(B_n, B_n) = (4 + o(1)) n`; the bound here is explicit for each `n` and smaller.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace EvenWheelBook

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


/-! ### 4-Color Locally-Bipartite `K_324` (`324^{1/4} = 3√2 = 4.24264^k`) -/

private def allBin8 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allBin8 d lo f && allBin8 d (lo + 2 ^ d) f

private lemma of_allBin8 : ∀ (d lo : ℕ) (f : ℕ → Bool),
    allBin8 d lo f = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f, h, k, hlo, hhi => by
    have hk : k = lo := by simp at hhi; omega
    subst hk; exact h
  | d + 1, lo, f, h, k, hlo, hhi => by
    simp only [allBin8, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hk : k < lo + 2 ^ d
    · exact of_allBin8 d lo f h.1 k hlo hk
    · exact of_allBin8 d (lo + 2 ^ d) f h.2 k (by omega) (by omega)

def dcol324Val (k : ℕ) : ℕ := (if k < 162 then (if k < 81 then (if k < 40 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then 0 else 1) else (if k < 3 then 2 else (if k < 4 then 1 else 2))) else (if k < 7 then (if k < 6 then 2 else 1) else (if k < 8 then 1 else (if k < 9 then 3 else 2)))) else (if k < 15 then (if k < 12 then (if k < 11 then 1 else 1) else (if k < 13 then 2 else (if k < 14 then 3 else 1))) else (if k < 17 then (if k < 16 then 3 else 1) else (if k < 18 then 3 else (if k < 19 then 1 else 2))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then 1 else 2) else (if k < 23 then 3 else (if k < 24 then 1 else 3))) else (if k < 27 then (if k < 26 then 2 else 2) else (if k < 28 then 2 else (if k < 29 then 2 else 3)))) else (if k < 35 then (if k < 32 then (if k < 31 then 3 else 3) else (if k < 33 then 2 else (if k < 34 then 3 else 3))) else (if k < 37 then (if k < 36 then 1 else 3) else (if k < 38 then 3 else (if k < 39 then 2 else 3)))))) else (if k < 60 then (if k < 50 then (if k < 45 then (if k < 42 then (if k < 41 then 3 else 3) else (if k < 43 then 2 else (if k < 44 then 2 else 2))) else (if k < 47 then (if k < 46 then 2 else 3) else (if k < 48 then 1 else (if k < 49 then 3 else 2)))) else (if k < 55 then (if k < 52 then (if k < 51 then 1 else 2) else (if k < 53 then 1 else (if k < 54 then 3 else 1))) else (if k < 57 then (if k < 56 then 3 else 1) else (if k < 58 then 3 else (if k < 59 then 2 else 1))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then 1 else 0) else (if k < 63 then 0 else (if k < 64 then 0 else 0))) else (if k < 67 then (if k < 66 then 0 else 0) else (if k < 68 then 0 else (if k < 69 then 0 else 0)))) else (if k < 75 then (if k < 72 then (if k < 71 then 0 else 0) else (if k < 73 then 0 else (if k < 74 then 0 else 0))) else (if k < 78 then (if k < 76 then 0 else (if k < 77 then 0 else 0)) else (if k < 79 then 0 else (if k < 80 then 0 else 0))))))) else (if k < 121 then (if k < 101 then (if k < 91 then (if k < 86 then (if k < 83 then (if k < 82 then 0 else 0) else (if k < 84 then 0 else (if k < 85 then 0 else 0))) else (if k < 88 then (if k < 87 then 0 else 0) else (if k < 89 then 0 else (if k < 90 then 0 else 0)))) else (if k < 96 then (if k < 93 then (if k < 92 then 0 else 0) else (if k < 94 then 0 else (if k < 95 then 0 else 0))) else (if k < 98 then (if k < 97 then 0 else 0) else (if k < 99 then 0 else (if k < 100 then 0 else 0))))) else (if k < 111 then (if k < 106 then (if k < 103 then (if k < 102 then 0 else 0) else (if k < 104 then 0 else (if k < 105 then 0 else 0))) else (if k < 108 then (if k < 107 then 0 else 0) else (if k < 109 then 0 else (if k < 110 then 0 else 0)))) else (if k < 116 then (if k < 113 then (if k < 112 then 0 else 0) else (if k < 114 then 0 else (if k < 115 then 0 else 0))) else (if k < 118 then (if k < 117 then 0 else 0) else (if k < 119 then 0 else (if k < 120 then 0 else 0)))))) else (if k < 141 then (if k < 131 then (if k < 126 then (if k < 123 then (if k < 122 then 0 else 0) else (if k < 124 then 0 else (if k < 125 then 0 else 0))) else (if k < 128 then (if k < 127 then 0 else 0) else (if k < 129 then 0 else (if k < 130 then 2 else 1)))) else (if k < 136 then (if k < 133 then (if k < 132 then 2 else 2) else (if k < 134 then 1 else (if k < 135 then 1 else 3))) else (if k < 138 then (if k < 137 then 2 else 1) else (if k < 139 then 1 else (if k < 140 then 2 else 3))))) else (if k < 151 then (if k < 146 then (if k < 143 then (if k < 142 then 1 else 3) else (if k < 144 then 1 else (if k < 145 then 3 else 1))) else (if k < 148 then (if k < 147 then 2 else 1) else (if k < 149 then 2 else (if k < 150 then 3 else 1)))) else (if k < 156 then (if k < 153 then (if k < 152 then 3 else 2) else (if k < 154 then 2 else (if k < 155 then 2 else 2))) else (if k < 159 then (if k < 157 then 3 else (if k < 158 then 3 else 3)) else (if k < 160 then 2 else (if k < 161 then 3 else 3)))))))) else (if k < 243 then (if k < 202 then (if k < 182 then (if k < 172 then (if k < 167 then (if k < 164 then (if k < 163 then 1 else 3) else (if k < 165 then 3 else (if k < 166 then 2 else 3))) else (if k < 169 then (if k < 168 then 3 else 3) else (if k < 170 then 2 else (if k < 171 then 2 else 2)))) else (if k < 177 then (if k < 174 then (if k < 173 then 2 else 3) else (if k < 175 then 1 else (if k < 176 then 3 else 2))) else (if k < 179 then (if k < 178 then 1 else 2) else (if k < 180 then 1 else (if k < 181 then 3 else 1))))) else (if k < 192 then (if k < 187 then (if k < 184 then (if k < 183 then 3 else 1) else (if k < 185 then 3 else (if k < 186 then 2 else 1))) else (if k < 189 then (if k < 188 then 1 else 2) else (if k < 190 then 3 else (if k < 191 then 1 else 1)))) else (if k < 197 then (if k < 194 then (if k < 193 then 2 else 2) else (if k < 195 then 1 else (if k < 196 then 2 else 0))) else (if k < 199 then (if k < 198 then 0 else 0) else (if k < 200 then 0 else (if k < 201 then 0 else 0)))))) else (if k < 222 then (if k < 212 then (if k < 207 then (if k < 204 then (if k < 203 then 0 else 0) else (if k < 205 then 0 else (if k < 206 then 0 else 0))) else (if k < 209 then (if k < 208 then 0 else 0) else (if k < 210 then 0 else (if k < 211 then 0 else 0)))) else (if k < 217 then (if k < 214 then (if k < 213 then 0 else 0) else (if k < 215 then 0 else (if k < 216 then 0 else 0))) else (if k < 219 then (if k < 218 then 0 else 0) else (if k < 220 then 0 else (if k < 221 then 0 else 0))))) else (if k < 232 then (if k < 227 then (if k < 224 then (if k < 223 then 0 else 0) else (if k < 225 then 0 else (if k < 226 then 0 else 0))) else (if k < 229 then (if k < 228 then 0 else 0) else (if k < 230 then 0 else (if k < 231 then 0 else 0)))) else (if k < 237 then (if k < 234 then (if k < 233 then 0 else 0) else (if k < 235 then 0 else (if k < 236 then 0 else 0))) else (if k < 240 then (if k < 238 then 0 else (if k < 239 then 0 else 0)) else (if k < 241 then 0 else (if k < 242 then 0 else 0))))))) else (if k < 283 then (if k < 263 then (if k < 253 then (if k < 248 then (if k < 245 then (if k < 244 then 0 else 0) else (if k < 246 then 0 else (if k < 247 then 0 else 0))) else (if k < 250 then (if k < 249 then 0 else 0) else (if k < 251 then 0 else (if k < 252 then 0 else 0)))) else (if k < 258 then (if k < 255 then (if k < 254 then 0 else 0) else (if k < 256 then 0 else (if k < 257 then 0 else 0))) else (if k < 260 then (if k < 259 then 0 else 0) else (if k < 261 then 0 else (if k < 262 then 0 else 0))))) else (if k < 273 then (if k < 268 then (if k < 265 then (if k < 264 then 0 else 1) else (if k < 266 then 1 else (if k < 267 then 2 else 3))) else (if k < 270 then (if k < 269 then 1 else 3) else (if k < 271 then 1 else (if k < 272 then 3 else 1)))) else (if k < 278 then (if k < 275 then (if k < 274 then 2 else 1) else (if k < 276 then 2 else (if k < 277 then 3 else 1))) else (if k < 280 then (if k < 279 then 3 else 2) else (if k < 281 then 2 else (if k < 282 then 2 else 2)))))) else (if k < 303 then (if k < 293 then (if k < 288 then (if k < 285 then (if k < 284 then 3 else 3) else (if k < 286 then 3 else (if k < 287 then 2 else 3))) else (if k < 290 then (if k < 289 then 3 else 1) else (if k < 291 then 3 else (if k < 292 then 3 else 2)))) else (if k < 298 then (if k < 295 then (if k < 294 then 3 else 3) else (if k < 296 then 3 else (if k < 297 then 2 else 2))) else (if k < 300 then (if k < 299 then 2 else 2) else (if k < 301 then 3 else (if k < 302 then 1 else 3))))) else (if k < 313 then (if k < 308 then (if k < 305 then (if k < 304 then 2 else 1) else (if k < 306 then 2 else (if k < 307 then 1 else 3))) else (if k < 310 then (if k < 309 then 1 else 3) else (if k < 311 then 1 else (if k < 312 then 3 else 2)))) else (if k < 318 then (if k < 315 then (if k < 314 then 1 else 1) else (if k < 316 then 2 else (if k < 317 then 3 else 1))) else (if k < 321 then (if k < 319 then 1 else (if k < 320 then 2 else 2)) else (if k < 322 then 1 else (if k < 323 then 2 else 1)))))))))
def bip0_324_c0 (k : ℕ) : Bool := (if k < 162 then (if k < 81 then (if k < 40 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then false else false) else (if k < 3 then false else (if k < 4 then false else false))) else (if k < 7 then (if k < 6 then false else false) else (if k < 8 then false else (if k < 9 then false else false)))) else (if k < 15 then (if k < 12 then (if k < 11 then false else false) else (if k < 13 then false else (if k < 14 then false else false))) else (if k < 17 then (if k < 16 then false else false) else (if k < 18 then false else (if k < 19 then false else false))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then false else false) else (if k < 23 then false else (if k < 24 then false else false))) else (if k < 27 then (if k < 26 then false else false) else (if k < 28 then false else (if k < 29 then false else false)))) else (if k < 35 then (if k < 32 then (if k < 31 then false else false) else (if k < 33 then false else (if k < 34 then false else false))) else (if k < 37 then (if k < 36 then false else false) else (if k < 38 then false else (if k < 39 then false else false)))))) else (if k < 60 then (if k < 50 then (if k < 45 then (if k < 42 then (if k < 41 then false else false) else (if k < 43 then false else (if k < 44 then false else false))) else (if k < 47 then (if k < 46 then false else false) else (if k < 48 then false else (if k < 49 then false else false)))) else (if k < 55 then (if k < 52 then (if k < 51 then false else false) else (if k < 53 then false else (if k < 54 then false else false))) else (if k < 57 then (if k < 56 then false else false) else (if k < 58 then false else (if k < 59 then false else false))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then false else false) else (if k < 63 then false else (if k < 64 then false else false))) else (if k < 67 then (if k < 66 then false else false) else (if k < 68 then false else (if k < 69 then true else true)))) else (if k < 75 then (if k < 72 then (if k < 71 then true else true) else (if k < 73 then true else (if k < 74 then true else true))) else (if k < 78 then (if k < 76 then true else (if k < 77 then true else true)) else (if k < 79 then true else (if k < 80 then true else true))))))) else (if k < 121 then (if k < 101 then (if k < 91 then (if k < 86 then (if k < 83 then (if k < 82 then true else true) else (if k < 84 then true else (if k < 85 then true else true))) else (if k < 88 then (if k < 87 then true else true) else (if k < 89 then true else (if k < 90 then true else true)))) else (if k < 96 then (if k < 93 then (if k < 92 then true else true) else (if k < 94 then true else (if k < 95 then true else true))) else (if k < 98 then (if k < 97 then true else true) else (if k < 99 then true else (if k < 100 then true else true))))) else (if k < 111 then (if k < 106 then (if k < 103 then (if k < 102 then true else true) else (if k < 104 then true else (if k < 105 then true else true))) else (if k < 108 then (if k < 107 then true else true) else (if k < 109 then true else (if k < 110 then true else true)))) else (if k < 116 then (if k < 113 then (if k < 112 then true else true) else (if k < 114 then true else (if k < 115 then true else true))) else (if k < 118 then (if k < 117 then true else true) else (if k < 119 then true else (if k < 120 then true else true)))))) else (if k < 141 then (if k < 131 then (if k < 126 then (if k < 123 then (if k < 122 then true else true) else (if k < 124 then true else (if k < 125 then true else true))) else (if k < 128 then (if k < 127 then true else true) else (if k < 129 then true else (if k < 130 then false else false)))) else (if k < 136 then (if k < 133 then (if k < 132 then false else false) else (if k < 134 then false else (if k < 135 then false else false))) else (if k < 138 then (if k < 137 then false else false) else (if k < 139 then false else (if k < 140 then false else false))))) else (if k < 151 then (if k < 146 then (if k < 143 then (if k < 142 then false else false) else (if k < 144 then false else (if k < 145 then false else false))) else (if k < 148 then (if k < 147 then false else false) else (if k < 149 then false else (if k < 150 then false else false)))) else (if k < 156 then (if k < 153 then (if k < 152 then false else false) else (if k < 154 then false else (if k < 155 then false else false))) else (if k < 159 then (if k < 157 then false else (if k < 158 then false else false)) else (if k < 160 then false else (if k < 161 then false else false)))))))) else (if k < 243 then (if k < 202 then (if k < 182 then (if k < 172 then (if k < 167 then (if k < 164 then (if k < 163 then false else false) else (if k < 165 then false else (if k < 166 then false else false))) else (if k < 169 then (if k < 168 then false else false) else (if k < 170 then false else (if k < 171 then false else false)))) else (if k < 177 then (if k < 174 then (if k < 173 then false else false) else (if k < 175 then false else (if k < 176 then false else false))) else (if k < 179 then (if k < 178 then false else false) else (if k < 180 then false else (if k < 181 then false else false))))) else (if k < 192 then (if k < 187 then (if k < 184 then (if k < 183 then false else false) else (if k < 185 then false else (if k < 186 then false else false))) else (if k < 189 then (if k < 188 then false else false) else (if k < 190 then false else (if k < 191 then false else false)))) else (if k < 197 then (if k < 194 then (if k < 193 then false else false) else (if k < 195 then false else (if k < 196 then false else false))) else (if k < 199 then (if k < 198 then false else false) else (if k < 200 then false else (if k < 201 then false else false)))))) else (if k < 222 then (if k < 212 then (if k < 207 then (if k < 204 then (if k < 203 then false else false) else (if k < 205 then false else (if k < 206 then false else false))) else (if k < 209 then (if k < 208 then false else false) else (if k < 210 then false else (if k < 211 then false else false)))) else (if k < 217 then (if k < 214 then (if k < 213 then false else false) else (if k < 215 then false else (if k < 216 then false else false))) else (if k < 219 then (if k < 218 then false else false) else (if k < 220 then false else (if k < 221 then false else false))))) else (if k < 232 then (if k < 227 then (if k < 224 then (if k < 223 then false else false) else (if k < 225 then false else (if k < 226 then false else false))) else (if k < 229 then (if k < 228 then false else false) else (if k < 230 then false else (if k < 231 then false else false)))) else (if k < 237 then (if k < 234 then (if k < 233 then false else false) else (if k < 235 then false else (if k < 236 then false else false))) else (if k < 240 then (if k < 238 then false else (if k < 239 then false else false)) else (if k < 241 then false else (if k < 242 then false else false))))))) else (if k < 283 then (if k < 263 then (if k < 253 then (if k < 248 then (if k < 245 then (if k < 244 then false else false) else (if k < 246 then false else (if k < 247 then false else false))) else (if k < 250 then (if k < 249 then false else false) else (if k < 251 then false else (if k < 252 then false else false)))) else (if k < 258 then (if k < 255 then (if k < 254 then false else false) else (if k < 256 then false else (if k < 257 then false else true))) else (if k < 260 then (if k < 259 then true else true) else (if k < 261 then true else (if k < 262 then true else true))))) else (if k < 273 then (if k < 268 then (if k < 265 then (if k < 264 then true else false) else (if k < 266 then false else (if k < 267 then false else false))) else (if k < 270 then (if k < 269 then false else false) else (if k < 271 then false else (if k < 272 then false else false)))) else (if k < 278 then (if k < 275 then (if k < 274 then false else false) else (if k < 276 then false else (if k < 277 then false else false))) else (if k < 280 then (if k < 279 then false else false) else (if k < 281 then false else (if k < 282 then false else false)))))) else (if k < 303 then (if k < 293 then (if k < 288 then (if k < 285 then (if k < 284 then false else false) else (if k < 286 then false else (if k < 287 then false else false))) else (if k < 290 then (if k < 289 then false else false) else (if k < 291 then false else (if k < 292 then false else false)))) else (if k < 298 then (if k < 295 then (if k < 294 then false else false) else (if k < 296 then false else (if k < 297 then false else false))) else (if k < 300 then (if k < 299 then false else false) else (if k < 301 then false else (if k < 302 then false else false))))) else (if k < 313 then (if k < 308 then (if k < 305 then (if k < 304 then false else false) else (if k < 306 then false else (if k < 307 then false else false))) else (if k < 310 then (if k < 309 then false else false) else (if k < 311 then false else (if k < 312 then false else false)))) else (if k < 318 then (if k < 315 then (if k < 314 then false else false) else (if k < 316 then false else (if k < 317 then false else false))) else (if k < 321 then (if k < 319 then false else (if k < 320 then false else false)) else (if k < 322 then false else (if k < 323 then false else false)))))))))
def bip0_324_c1 (k : ℕ) : Bool := (if k < 162 then (if k < 81 then (if k < 40 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then false else false) else (if k < 3 then false else (if k < 4 then true else false))) else (if k < 7 then (if k < 6 then false else false) else (if k < 8 then true else (if k < 9 then false else false)))) else (if k < 15 then (if k < 12 then (if k < 11 then false else true) else (if k < 13 then false else (if k < 14 then false else false))) else (if k < 17 then (if k < 16 then false else true) else (if k < 18 then false else (if k < 19 then false else false))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then true else false) else (if k < 23 then false else (if k < 24 then false else false))) else (if k < 27 then (if k < 26 then false else false) else (if k < 28 then false else (if k < 29 then false else false)))) else (if k < 35 then (if k < 32 then (if k < 31 then false else false) else (if k < 33 then false else (if k < 34 then false else false))) else (if k < 37 then (if k < 36 then false else false) else (if k < 38 then false else (if k < 39 then false else false)))))) else (if k < 60 then (if k < 50 then (if k < 45 then (if k < 42 then (if k < 41 then false else false) else (if k < 43 then false else (if k < 44 then false else false))) else (if k < 47 then (if k < 46 then false else false) else (if k < 48 then true else (if k < 49 then false else false)))) else (if k < 55 then (if k < 52 then (if k < 51 then false else false) else (if k < 53 then true else (if k < 54 then false else false))) else (if k < 57 then (if k < 56 then false else true) else (if k < 58 then false else (if k < 59 then false else false))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then true else false) else (if k < 63 then false else (if k < 64 then false else false))) else (if k < 67 then (if k < 66 then false else false) else (if k < 68 then false else (if k < 69 then false else false)))) else (if k < 75 then (if k < 72 then (if k < 71 then false else false) else (if k < 73 then false else (if k < 74 then false else false))) else (if k < 78 then (if k < 76 then false else (if k < 77 then false else false)) else (if k < 79 then false else (if k < 80 then false else false))))))) else (if k < 121 then (if k < 101 then (if k < 91 then (if k < 86 then (if k < 83 then (if k < 82 then false else false) else (if k < 84 then false else (if k < 85 then false else false))) else (if k < 88 then (if k < 87 then false else false) else (if k < 89 then false else (if k < 90 then false else false)))) else (if k < 96 then (if k < 93 then (if k < 92 then false else false) else (if k < 94 then false else (if k < 95 then false else false))) else (if k < 98 then (if k < 97 then false else false) else (if k < 99 then false else (if k < 100 then false else false))))) else (if k < 111 then (if k < 106 then (if k < 103 then (if k < 102 then false else false) else (if k < 104 then false else (if k < 105 then false else false))) else (if k < 108 then (if k < 107 then false else false) else (if k < 109 then false else (if k < 110 then false else false)))) else (if k < 116 then (if k < 113 then (if k < 112 then false else false) else (if k < 114 then false else (if k < 115 then false else false))) else (if k < 118 then (if k < 117 then false else false) else (if k < 119 then false else (if k < 120 then false else false)))))) else (if k < 141 then (if k < 131 then (if k < 126 then (if k < 123 then (if k < 122 then false else false) else (if k < 124 then false else (if k < 125 then false else false))) else (if k < 128 then (if k < 127 then false else false) else (if k < 129 then false else (if k < 130 then false else true)))) else (if k < 136 then (if k < 133 then (if k < 132 then false else false) else (if k < 134 then false else (if k < 135 then true else false))) else (if k < 138 then (if k < 137 then false else false) else (if k < 139 then true else (if k < 140 then false else false))))) else (if k < 151 then (if k < 146 then (if k < 143 then (if k < 142 then false else false) else (if k < 144 then true else (if k < 145 then false else false))) else (if k < 148 then (if k < 147 then false else true) else (if k < 149 then false else (if k < 150 then false else false)))) else (if k < 156 then (if k < 153 then (if k < 152 then false else false) else (if k < 154 then false else (if k < 155 then false else false))) else (if k < 159 then (if k < 157 then false else (if k < 158 then false else false)) else (if k < 160 then false else (if k < 161 then false else false)))))))) else (if k < 243 then (if k < 202 then (if k < 182 then (if k < 172 then (if k < 167 then (if k < 164 then (if k < 163 then false else false) else (if k < 165 then false else (if k < 166 then false else false))) else (if k < 169 then (if k < 168 then false else false) else (if k < 170 then false else (if k < 171 then false else false)))) else (if k < 177 then (if k < 174 then (if k < 173 then false else false) else (if k < 175 then true else (if k < 176 then false else false))) else (if k < 179 then (if k < 178 then false else false) else (if k < 180 then true else (if k < 181 then false else false))))) else (if k < 192 then (if k < 187 then (if k < 184 then (if k < 183 then false else true) else (if k < 185 then false else (if k < 186 then false else false))) else (if k < 189 then (if k < 188 then true else false) else (if k < 190 then false else (if k < 191 then false else true)))) else (if k < 197 then (if k < 194 then (if k < 193 then false else false) else (if k < 195 then false else (if k < 196 then false else false))) else (if k < 199 then (if k < 198 then false else false) else (if k < 200 then false else (if k < 201 then false else false)))))) else (if k < 222 then (if k < 212 then (if k < 207 then (if k < 204 then (if k < 203 then false else false) else (if k < 205 then false else (if k < 206 then false else false))) else (if k < 209 then (if k < 208 then false else false) else (if k < 210 then false else (if k < 211 then false else false)))) else (if k < 217 then (if k < 214 then (if k < 213 then false else false) else (if k < 215 then false else (if k < 216 then false else false))) else (if k < 219 then (if k < 218 then false else false) else (if k < 220 then false else (if k < 221 then false else false))))) else (if k < 232 then (if k < 227 then (if k < 224 then (if k < 223 then false else false) else (if k < 225 then false else (if k < 226 then false else false))) else (if k < 229 then (if k < 228 then false else false) else (if k < 230 then false else (if k < 231 then false else false)))) else (if k < 237 then (if k < 234 then (if k < 233 then false else false) else (if k < 235 then false else (if k < 236 then false else false))) else (if k < 240 then (if k < 238 then false else (if k < 239 then false else false)) else (if k < 241 then false else (if k < 242 then false else false))))))) else (if k < 283 then (if k < 263 then (if k < 253 then (if k < 248 then (if k < 245 then (if k < 244 then false else false) else (if k < 246 then false else (if k < 247 then false else false))) else (if k < 250 then (if k < 249 then false else false) else (if k < 251 then false else (if k < 252 then false else false)))) else (if k < 258 then (if k < 255 then (if k < 254 then false else false) else (if k < 256 then false else (if k < 257 then false else false))) else (if k < 260 then (if k < 259 then false else false) else (if k < 261 then false else (if k < 262 then false else false))))) else (if k < 273 then (if k < 268 then (if k < 265 then (if k < 264 then false else false) else (if k < 266 then true else (if k < 267 then false else false))) else (if k < 270 then (if k < 269 then false else false) else (if k < 271 then true else (if k < 272 then false else false)))) else (if k < 278 then (if k < 275 then (if k < 274 then false else true) else (if k < 276 then false else (if k < 277 then false else false))) else (if k < 280 then (if k < 279 then false else false) else (if k < 281 then false else (if k < 282 then false else false)))))) else (if k < 303 then (if k < 293 then (if k < 288 then (if k < 285 then (if k < 284 then false else false) else (if k < 286 then false else (if k < 287 then false else false))) else (if k < 290 then (if k < 289 then false else false) else (if k < 291 then false else (if k < 292 then false else false)))) else (if k < 298 then (if k < 295 then (if k < 294 then false else false) else (if k < 296 then false else (if k < 297 then false else false))) else (if k < 300 then (if k < 299 then false else false) else (if k < 301 then false else (if k < 302 then true else false))))) else (if k < 313 then (if k < 308 then (if k < 305 then (if k < 304 then false else false) else (if k < 306 then false else (if k < 307 then true else false))) else (if k < 310 then (if k < 309 then false else false) else (if k < 311 then true else (if k < 312 then false else false)))) else (if k < 318 then (if k < 315 then (if k < 314 then false else true) else (if k < 316 then false else (if k < 317 then false else false))) else (if k < 321 then (if k < 319 then true else (if k < 320 then false else false)) else (if k < 322 then false else (if k < 323 then false else true)))))))))
def bip0_324_c2 (k : ℕ) : Bool := (if k < 162 then (if k < 81 then (if k < 40 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then false else false) else (if k < 3 then false else (if k < 4 then false else true))) else (if k < 7 then (if k < 6 then true else false) else (if k < 8 then false else (if k < 9 then false else false)))) else (if k < 15 then (if k < 12 then (if k < 11 then false else false) else (if k < 13 then false else (if k < 14 then false else false))) else (if k < 17 then (if k < 16 then false else false) else (if k < 18 then false else (if k < 19 then false else false))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then false else true) else (if k < 23 then false else (if k < 24 then false else false))) else (if k < 27 then (if k < 26 then false else false) else (if k < 28 then true else (if k < 29 then true else false)))) else (if k < 35 then (if k < 32 then (if k < 31 then false else false) else (if k < 33 then false else (if k < 34 then false else false))) else (if k < 37 then (if k < 36 then false else false) else (if k < 38 then false else (if k < 39 then true else false)))))) else (if k < 60 then (if k < 50 then (if k < 45 then (if k < 42 then (if k < 41 then false else false) else (if k < 43 then false else (if k < 44 then false else true))) else (if k < 47 then (if k < 46 then true else false) else (if k < 48 then false else (if k < 49 then false else false)))) else (if k < 55 then (if k < 52 then (if k < 51 then false else true) else (if k < 53 then false else (if k < 54 then false else false))) else (if k < 57 then (if k < 56 then false else false) else (if k < 58 then false else (if k < 59 then true else false))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then false else false) else (if k < 63 then false else (if k < 64 then false else false))) else (if k < 67 then (if k < 66 then false else false) else (if k < 68 then false else (if k < 69 then false else false)))) else (if k < 75 then (if k < 72 then (if k < 71 then false else false) else (if k < 73 then false else (if k < 74 then false else false))) else (if k < 78 then (if k < 76 then false else (if k < 77 then false else false)) else (if k < 79 then false else (if k < 80 then false else false))))))) else (if k < 121 then (if k < 101 then (if k < 91 then (if k < 86 then (if k < 83 then (if k < 82 then false else false) else (if k < 84 then false else (if k < 85 then false else false))) else (if k < 88 then (if k < 87 then false else false) else (if k < 89 then false else (if k < 90 then false else false)))) else (if k < 96 then (if k < 93 then (if k < 92 then false else false) else (if k < 94 then false else (if k < 95 then false else false))) else (if k < 98 then (if k < 97 then false else false) else (if k < 99 then false else (if k < 100 then false else false))))) else (if k < 111 then (if k < 106 then (if k < 103 then (if k < 102 then false else false) else (if k < 104 then false else (if k < 105 then false else false))) else (if k < 108 then (if k < 107 then false else false) else (if k < 109 then false else (if k < 110 then false else false)))) else (if k < 116 then (if k < 113 then (if k < 112 then false else false) else (if k < 114 then false else (if k < 115 then false else false))) else (if k < 118 then (if k < 117 then false else false) else (if k < 119 then false else (if k < 120 then false else false)))))) else (if k < 141 then (if k < 131 then (if k < 126 then (if k < 123 then (if k < 122 then false else false) else (if k < 124 then false else (if k < 125 then false else false))) else (if k < 128 then (if k < 127 then false else false) else (if k < 129 then false else (if k < 130 then false else false)))) else (if k < 136 then (if k < 133 then (if k < 132 then true else true) else (if k < 134 then false else (if k < 135 then false else false))) else (if k < 138 then (if k < 137 then false else false) else (if k < 139 then false else (if k < 140 then false else false))))) else (if k < 151 then (if k < 146 then (if k < 143 then (if k < 142 then false else false) else (if k < 144 then false else (if k < 145 then false else false))) else (if k < 148 then (if k < 147 then false else false) else (if k < 149 then true else (if k < 150 then false else false)))) else (if k < 156 then (if k < 153 then (if k < 152 then false else false) else (if k < 154 then false else (if k < 155 then true else true))) else (if k < 159 then (if k < 157 then false else (if k < 158 then false else false)) else (if k < 160 then false else (if k < 161 then false else false)))))))) else (if k < 243 then (if k < 202 then (if k < 182 then (if k < 172 then (if k < 167 then (if k < 164 then (if k < 163 then false else false) else (if k < 165 then false else (if k < 166 then true else false))) else (if k < 169 then (if k < 168 then false else false) else (if k < 170 then false else (if k < 171 then false else true)))) else (if k < 177 then (if k < 174 then (if k < 173 then true else false) else (if k < 175 then false else (if k < 176 then false else false))) else (if k < 179 then (if k < 178 then false else true) else (if k < 180 then false else (if k < 181 then false else false))))) else (if k < 192 then (if k < 187 then (if k < 184 then (if k < 183 then false else false) else (if k < 185 then false else (if k < 186 then true else false))) else (if k < 189 then (if k < 188 then false else true) else (if k < 190 then false else (if k < 191 then false else false)))) else (if k < 197 then (if k < 194 then (if k < 193 then false else false) else (if k < 195 then false else (if k < 196 then true else false))) else (if k < 199 then (if k < 198 then false else false) else (if k < 200 then false else (if k < 201 then false else false)))))) else (if k < 222 then (if k < 212 then (if k < 207 then (if k < 204 then (if k < 203 then false else false) else (if k < 205 then false else (if k < 206 then false else false))) else (if k < 209 then (if k < 208 then false else false) else (if k < 210 then false else (if k < 211 then false else false)))) else (if k < 217 then (if k < 214 then (if k < 213 then false else false) else (if k < 215 then false else (if k < 216 then false else false))) else (if k < 219 then (if k < 218 then false else false) else (if k < 220 then false else (if k < 221 then false else false))))) else (if k < 232 then (if k < 227 then (if k < 224 then (if k < 223 then false else false) else (if k < 225 then false else (if k < 226 then false else false))) else (if k < 229 then (if k < 228 then false else false) else (if k < 230 then false else (if k < 231 then false else false)))) else (if k < 237 then (if k < 234 then (if k < 233 then false else false) else (if k < 235 then false else (if k < 236 then false else false))) else (if k < 240 then (if k < 238 then false else (if k < 239 then false else false)) else (if k < 241 then false else (if k < 242 then false else false))))))) else (if k < 283 then (if k < 263 then (if k < 253 then (if k < 248 then (if k < 245 then (if k < 244 then false else false) else (if k < 246 then false else (if k < 247 then false else false))) else (if k < 250 then (if k < 249 then false else false) else (if k < 251 then false else (if k < 252 then false else false)))) else (if k < 258 then (if k < 255 then (if k < 254 then false else false) else (if k < 256 then false else (if k < 257 then false else false))) else (if k < 260 then (if k < 259 then false else false) else (if k < 261 then false else (if k < 262 then false else false))))) else (if k < 273 then (if k < 268 then (if k < 265 then (if k < 264 then false else false) else (if k < 266 then false else (if k < 267 then false else false))) else (if k < 270 then (if k < 269 then false else false) else (if k < 271 then false else (if k < 272 then false else false)))) else (if k < 278 then (if k < 275 then (if k < 274 then false else false) else (if k < 276 then true else (if k < 277 then false else false))) else (if k < 280 then (if k < 279 then false else false) else (if k < 281 then false else (if k < 282 then true else true)))))) else (if k < 303 then (if k < 293 then (if k < 288 then (if k < 285 then (if k < 284 then false else false) else (if k < 286 then false else (if k < 287 then false else false))) else (if k < 290 then (if k < 289 then false else false) else (if k < 291 then false else (if k < 292 then false else true)))) else (if k < 298 then (if k < 295 then (if k < 294 then false else false) else (if k < 296 then false else (if k < 297 then false else false))) else (if k < 300 then (if k < 299 then true else true) else (if k < 301 then false else (if k < 302 then false else false))))) else (if k < 313 then (if k < 308 then (if k < 305 then (if k < 304 then false else false) else (if k < 306 then true else (if k < 307 then false else false))) else (if k < 310 then (if k < 309 then false else false) else (if k < 311 then false else (if k < 312 then false else true)))) else (if k < 318 then (if k < 315 then (if k < 314 then false else false) else (if k < 316 then true else (if k < 317 then false else false))) else (if k < 321 then (if k < 319 then false else (if k < 320 then false else false)) else (if k < 322 then false else (if k < 323 then true else false)))))))))
def bip0_324_c3 (k : ℕ) : Bool := (if k < 162 then (if k < 81 then (if k < 40 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then false else false) else (if k < 3 then false else (if k < 4 then false else false))) else (if k < 7 then (if k < 6 then false else false) else (if k < 8 then false else (if k < 9 then false else false)))) else (if k < 15 then (if k < 12 then (if k < 11 then false else false) else (if k < 13 then false else (if k < 14 then false else false))) else (if k < 17 then (if k < 16 then false else false) else (if k < 18 then false else (if k < 19 then false else false))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then false else false) else (if k < 23 then false else (if k < 24 then false else false))) else (if k < 27 then (if k < 26 then false else false) else (if k < 28 then false else (if k < 29 then false else false)))) else (if k < 35 then (if k < 32 then (if k < 31 then true else false) else (if k < 33 then false else (if k < 34 then false else true))) else (if k < 37 then (if k < 36 then false else false) else (if k < 38 then true else (if k < 39 then false else true)))))) else (if k < 60 then (if k < 50 then (if k < 45 then (if k < 42 then (if k < 41 then false else true) else (if k < 43 then false else (if k < 44 then false else false))) else (if k < 47 then (if k < 46 then false else true) else (if k < 48 then false else (if k < 49 then true else false)))) else (if k < 55 then (if k < 52 then (if k < 51 then false else false) else (if k < 53 then false else (if k < 54 then true else false))) else (if k < 57 then (if k < 56 then true else false) else (if k < 58 then true else (if k < 59 then false else false))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then false else false) else (if k < 63 then false else (if k < 64 then false else false))) else (if k < 67 then (if k < 66 then false else false) else (if k < 68 then false else (if k < 69 then false else false)))) else (if k < 75 then (if k < 72 then (if k < 71 then false else false) else (if k < 73 then false else (if k < 74 then false else false))) else (if k < 78 then (if k < 76 then false else (if k < 77 then false else false)) else (if k < 79 then false else (if k < 80 then false else false))))))) else (if k < 121 then (if k < 101 then (if k < 91 then (if k < 86 then (if k < 83 then (if k < 82 then false else false) else (if k < 84 then false else (if k < 85 then false else false))) else (if k < 88 then (if k < 87 then false else false) else (if k < 89 then false else (if k < 90 then false else false)))) else (if k < 96 then (if k < 93 then (if k < 92 then false else false) else (if k < 94 then false else (if k < 95 then false else false))) else (if k < 98 then (if k < 97 then false else false) else (if k < 99 then false else (if k < 100 then false else false))))) else (if k < 111 then (if k < 106 then (if k < 103 then (if k < 102 then false else false) else (if k < 104 then false else (if k < 105 then false else false))) else (if k < 108 then (if k < 107 then false else false) else (if k < 109 then false else (if k < 110 then false else false)))) else (if k < 116 then (if k < 113 then (if k < 112 then false else false) else (if k < 114 then false else (if k < 115 then false else false))) else (if k < 118 then (if k < 117 then false else false) else (if k < 119 then false else (if k < 120 then false else false)))))) else (if k < 141 then (if k < 131 then (if k < 126 then (if k < 123 then (if k < 122 then false else false) else (if k < 124 then false else (if k < 125 then false else false))) else (if k < 128 then (if k < 127 then false else false) else (if k < 129 then false else (if k < 130 then false else false)))) else (if k < 136 then (if k < 133 then (if k < 132 then false else false) else (if k < 134 then false else (if k < 135 then false else false))) else (if k < 138 then (if k < 137 then false else false) else (if k < 139 then false else (if k < 140 then false else false))))) else (if k < 151 then (if k < 146 then (if k < 143 then (if k < 142 then false else false) else (if k < 144 then false else (if k < 145 then false else false))) else (if k < 148 then (if k < 147 then false else false) else (if k < 149 then false else (if k < 150 then false else false)))) else (if k < 156 then (if k < 153 then (if k < 152 then false else false) else (if k < 154 then false else (if k < 155 then false else false))) else (if k < 159 then (if k < 157 then false else (if k < 158 then true else false)) else (if k < 160 then false else (if k < 161 then false else true)))))))) else (if k < 243 then (if k < 202 then (if k < 182 then (if k < 172 then (if k < 167 then (if k < 164 then (if k < 163 then false else false) else (if k < 165 then true else (if k < 166 then false else true))) else (if k < 169 then (if k < 168 then false else true) else (if k < 170 then false else (if k < 171 then false else false)))) else (if k < 177 then (if k < 174 then (if k < 173 then false else true) else (if k < 175 then false else (if k < 176 then true else false))) else (if k < 179 then (if k < 178 then false else false) else (if k < 180 then false else (if k < 181 then true else false))))) else (if k < 192 then (if k < 187 then (if k < 184 then (if k < 183 then true else false) else (if k < 185 then true else (if k < 186 then false else false))) else (if k < 189 then (if k < 188 then false else false) else (if k < 190 then true else (if k < 191 then false else false)))) else (if k < 197 then (if k < 194 then (if k < 193 then false else false) else (if k < 195 then false else (if k < 196 then false else false))) else (if k < 199 then (if k < 198 then false else false) else (if k < 200 then false else (if k < 201 then false else false)))))) else (if k < 222 then (if k < 212 then (if k < 207 then (if k < 204 then (if k < 203 then false else false) else (if k < 205 then false else (if k < 206 then false else false))) else (if k < 209 then (if k < 208 then false else false) else (if k < 210 then false else (if k < 211 then false else false)))) else (if k < 217 then (if k < 214 then (if k < 213 then false else false) else (if k < 215 then false else (if k < 216 then false else false))) else (if k < 219 then (if k < 218 then false else false) else (if k < 220 then false else (if k < 221 then false else false))))) else (if k < 232 then (if k < 227 then (if k < 224 then (if k < 223 then false else false) else (if k < 225 then false else (if k < 226 then false else false))) else (if k < 229 then (if k < 228 then false else false) else (if k < 230 then false else (if k < 231 then false else false)))) else (if k < 237 then (if k < 234 then (if k < 233 then false else false) else (if k < 235 then false else (if k < 236 then false else false))) else (if k < 240 then (if k < 238 then false else (if k < 239 then false else false)) else (if k < 241 then false else (if k < 242 then false else false))))))) else (if k < 283 then (if k < 263 then (if k < 253 then (if k < 248 then (if k < 245 then (if k < 244 then false else false) else (if k < 246 then false else (if k < 247 then false else false))) else (if k < 250 then (if k < 249 then false else false) else (if k < 251 then false else (if k < 252 then false else false)))) else (if k < 258 then (if k < 255 then (if k < 254 then false else false) else (if k < 256 then false else (if k < 257 then false else false))) else (if k < 260 then (if k < 259 then false else false) else (if k < 261 then false else (if k < 262 then false else false))))) else (if k < 273 then (if k < 268 then (if k < 265 then (if k < 264 then false else false) else (if k < 266 then false else (if k < 267 then false else false))) else (if k < 270 then (if k < 269 then false else false) else (if k < 271 then false else (if k < 272 then false else false)))) else (if k < 278 then (if k < 275 then (if k < 274 then false else false) else (if k < 276 then false else (if k < 277 then false else false))) else (if k < 280 then (if k < 279 then false else false) else (if k < 281 then false else (if k < 282 then false else false)))))) else (if k < 303 then (if k < 293 then (if k < 288 then (if k < 285 then (if k < 284 then false else true) else (if k < 286 then false else (if k < 287 then false else false))) else (if k < 290 then (if k < 289 then true else false) else (if k < 291 then false else (if k < 292 then true else false)))) else (if k < 298 then (if k < 295 then (if k < 294 then true else false) else (if k < 296 then true else (if k < 297 then false else false))) else (if k < 300 then (if k < 299 then false else false) else (if k < 301 then true else (if k < 302 then false else true))))) else (if k < 313 then (if k < 308 then (if k < 305 then (if k < 304 then false else false) else (if k < 306 then false else (if k < 307 then false else true))) else (if k < 310 then (if k < 309 then false else true) else (if k < 311 then false else (if k < 312 then true else false)))) else (if k < 318 then (if k < 315 then (if k < 314 then false else false) else (if k < 316 then false else (if k < 317 then true else false))) else (if k < 321 then (if k < 319 then false else (if k < 320 then false else false)) else (if k < 322 then false else (if k < 323 then false else false)))))))))

def bip0_324Val (c k : ℕ) : Bool :=
  match c with | 0 => bip0_324_c0 k | 1 => bip0_324_c1 k | 2 => bip0_324_c2 k | _ => bip0_324_c3 k


lemma dcol324Val_lt (d : Fin 324) : dcol324Val d.1 < 4 := by
  have h : allBin8 9 0 (fun x => decide (x ≥ 324 ∨ dcol324Val x < 4)) = true := by decide
  have hx := of_decide_eq_true (of_allBin8 9 0 _ h d.1 (Nat.zero_le _) (by omega)); omega

def dcol324 (d : Fin 324) : Fin 4 := ⟨dcol324Val d.1, dcol324Val_lt d⟩
def bip0_324 (c : Fin 4) (x : Fin 324) : Bool := bip0_324Val c.1 x.1

lemma locbip324_symm_d (d : Fin 324) :
    dcol324 ⟨(324 - d.1) % 324, Nat.mod_lt _ (by omega)⟩ = dcol324 d := by
  have h : allBin8 9 0 (fun x => decide (x ≥ 324 ∨ dcol324Val ((324 - x) % 324) = dcol324Val x)) = true := by decide
  have hx := of_decide_eq_true (of_allBin8 9 0 _ h d.1 (Nat.zero_le _) (by omega))
  apply Fin.ext; dsimp only [dcol324]
  rcases hx with hge | heq
  · omega
  · exact heq

-- Split x ∈ [0..127], [128..255], [256..383] so every color check runs well under 200k heartbeats
private lemma locbip324_h0_c (c : ℕ) (hc : c < 4)
    (hq0 : allBin8 7 0 (fun x => decide (x = 0 ∨ dcol324Val x ≠ c) ||
      allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ c ∨
        dcol324Val ((y + 324 - x) % 324) ≠ c ∨ bip0_324Val c x ≠ bip0_324Val c y))) = true)
    (hq1 : allBin8 7 128 (fun x => decide (dcol324Val x ≠ c) ||
      allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ c ∨
        dcol324Val ((y + 324 - x) % 324) ≠ c ∨ bip0_324Val c x ≠ bip0_324Val c y))) = true)
    (hq2 : allBin8 7 256 (fun x => decide (x ≥ 324 ∨ dcol324Val x ≠ c) ||
      allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ c ∨
        dcol324Val ((y + 324 - x) % 324) ≠ c ∨ bip0_324Val c x ≠ bip0_324Val c y))) = true)
    (x y : Fin 324) (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) (hxy : x ≠ y)
    (h1 : dcol324 x = ⟨c, hc⟩) (h2 : dcol324 y = ⟨c, hc⟩)
    (h3 : dcol324 ⟨(y.1 + 324 - x.1) % 324, Nat.mod_lt _ (by omega)⟩ = ⟨c, hc⟩) :
    bip0_324 ⟨c, hc⟩ x ≠ bip0_324 ⟨c, hc⟩ y := by
  have hv1 := congrArg Fin.val h1; dsimp [dcol324] at hv1
  have hv2 := congrArg Fin.val h2; dsimp [dcol324] at hv2
  have hv3 := congrArg Fin.val h3; dsimp [dcol324] at hv3
  have hxy_val : y.1 ≠ x.1 := fun h => hxy (Fin.ext h.symm)
  have hall_y : allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x.1 ∨ dcol324Val y ≠ c ∨
      dcol324Val ((y + 324 - x.1) % 324) ≠ c ∨ bip0_324Val c x.1 ≠ bip0_324Val c y)) = true := by
    by_cases hlt1 : x.1 < 128
    · have hx1 := of_allBin8 7 0 _ hq0 x.1 (Nat.zero_le _) (by omega)
      have hnx : ¬ (x.1 = 0 ∨ dcol324Val x.1 ≠ c) := by omega
      simp only [hnx, decide_false, Bool.false_or] at hx1; exact hx1
    · by_cases hlt2 : x.1 < 256
      · have hx1 := of_allBin8 7 128 _ hq1 x.1 (by omega) (by omega)
        have hnx : ¬ (dcol324Val x.1 ≠ c) := by omega
        simp only [hnx, decide_false, Bool.false_or] at hx1; exact hx1
      · have hx1 := of_allBin8 7 256 _ hq2 x.1 (by omega) (by omega)
        have hnx : ¬ (x.1 ≥ 324 ∨ dcol324Val x.1 ≠ c) := by omega
        simp only [hnx, decide_false, Bool.false_or] at hx1; exact hx1
  have hy1 := of_decide_eq_true (of_allBin8 9 0 _ hall_y y.1 (Nat.zero_le _) (by omega))
  rcases hy1 with h0 | hge | heq | hc2 | hc3 | hbip
  · exact absurd h0 hy
  · omega
  · exact absurd heq hxy_val
  · exact absurd hv2 hc2
  · exact absurd hv3 hc3
  · exact hbip

private lemma locbip324_c0_q0 : allBin8 7 0 (fun x => decide (x = 0 ∨ dcol324Val x ≠ 0) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 0 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 0 ∨ bip0_324Val 0 x ≠ bip0_324Val 0 y))) = true := by decide
private lemma locbip324_c0_q1 : allBin8 7 128 (fun x => decide (dcol324Val x ≠ 0) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 0 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 0 ∨ bip0_324Val 0 x ≠ bip0_324Val 0 y))) = true := by decide
private lemma locbip324_c0_q2 : allBin8 7 256 (fun x => decide (x ≥ 324 ∨ dcol324Val x ≠ 0) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 0 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 0 ∨ bip0_324Val 0 x ≠ bip0_324Val 0 y))) = true := by decide
private lemma locbip324_c1_q0 : allBin8 7 0 (fun x => decide (x = 0 ∨ dcol324Val x ≠ 1) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 1 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 1 ∨ bip0_324Val 1 x ≠ bip0_324Val 1 y))) = true := by decide
private lemma locbip324_c1_q1 : allBin8 7 128 (fun x => decide (dcol324Val x ≠ 1) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 1 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 1 ∨ bip0_324Val 1 x ≠ bip0_324Val 1 y))) = true := by decide
private lemma locbip324_c1_q2 : allBin8 7 256 (fun x => decide (x ≥ 324 ∨ dcol324Val x ≠ 1) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 1 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 1 ∨ bip0_324Val 1 x ≠ bip0_324Val 1 y))) = true := by decide
private lemma locbip324_c2_q0 : allBin8 7 0 (fun x => decide (x = 0 ∨ dcol324Val x ≠ 2) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 2 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 2 ∨ bip0_324Val 2 x ≠ bip0_324Val 2 y))) = true := by decide
private lemma locbip324_c2_q1 : allBin8 7 128 (fun x => decide (dcol324Val x ≠ 2) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 2 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 2 ∨ bip0_324Val 2 x ≠ bip0_324Val 2 y))) = true := by decide
private lemma locbip324_c2_q2 : allBin8 7 256 (fun x => decide (x ≥ 324 ∨ dcol324Val x ≠ 2) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 2 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 2 ∨ bip0_324Val 2 x ≠ bip0_324Val 2 y))) = true := by decide
private lemma locbip324_c3_q0 : allBin8 7 0 (fun x => decide (x = 0 ∨ dcol324Val x ≠ 3) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 3 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 3 ∨ bip0_324Val 3 x ≠ bip0_324Val 3 y))) = true := by decide
private lemma locbip324_c3_q1 : allBin8 7 128 (fun x => decide (dcol324Val x ≠ 3) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 3 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 3 ∨ bip0_324Val 3 x ≠ bip0_324Val 3 y))) = true := by decide
private lemma locbip324_c3_q2 : allBin8 7 256 (fun x => decide (x ≥ 324 ∨ dcol324Val x ≠ 3) ||
    allBin8 9 0 (fun y => decide (y = 0 ∨ y ≥ 324 ∨ y = x ∨ dcol324Val y ≠ 3 ∨
      dcol324Val ((y + 324 - x) % 324) ≠ 3 ∨ bip0_324Val 3 x ≠ bip0_324Val 3 y))) = true := by decide

lemma locbip324_h0 (c : Fin 4) (x y : Fin 324) (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) (hxy : x ≠ y)
    (h1 : dcol324 x = c) (h2 : dcol324 y = c)
    (h3 : dcol324 ⟨(y.1 + 324 - x.1) % 324, Nat.mod_lt _ (by omega)⟩ = c) :
    bip0_324 c x ≠ bip0_324 c y := by
  fin_cases c
  · exact locbip324_h0_c 0 (by omega) locbip324_c0_q0 locbip324_c0_q1 locbip324_c0_q2 x y hx hy hxy h1 h2 h3
  · exact locbip324_h0_c 1 (by omega) locbip324_c1_q0 locbip324_c1_q1 locbip324_c1_q2 x y hx hy hxy h1 h2 h3
  · exact locbip324_h0_c 2 (by omega) locbip324_c2_q0 locbip324_c2_q1 locbip324_c2_q2 x y hx hy hxy h1 h2 h3
  · exact locbip324_h0_c 3 (by omega) locbip324_c3_q0 locbip324_c3_q1 locbip324_c3_q2 x y hx hy hxy h1 h2 h3

def col324 (a b : Fin 324) : Fin 4 := dcol324 ⟨(b.1 + 324 - a.1) % 324, Nat.mod_lt _ (by omega)⟩
lemma col324_spec : IsSymmK 324 4 col324 ∧ IsLocBipK 324 4 col324 :=
  circulant_isLocBip 324 4 (by omega) dcol324 locbip324_symm_d bip0_324 locbip324_h0

/-- `R_5(W_{2m}) ≥ 324*(2m - 1) + 1`. -/
theorem even_wheel_ramsey_5color_324n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (324 * (2 * m - 1)) → Fin (324 * (2 * m - 1)) → Fin 5,
      IsSymmK _ 5 col ∧ ∀ c : Fin 5, ¬ HasMonoWheelK _ 5 col c (2 * m - 1) :=
  even_wheel_locbip_product 324 (2 * m - 1) 4 1 m (by omega) hm
    col324 col324_spec.1 col324_spec.2 (fun _ _ => 0) (fun _ _ => rfl)
    (fun c => by fin_cases c; exact no_even_wheel_1color m hm)

/-- `R_6(W_{2m}) ≥ 972*(2m - 1) + 1`. -/
theorem even_wheel_ramsey_6color_972n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (972 * (2 * m - 1)) → Fin (972 * (2 * m - 1)) → Fin 6,
      IsSymmK _ 6 col ∧ ∀ c : Fin 6, ¬ HasMonoWheelK _ 6 col c (2 * m - 1) := by
  rw [show 972 * (2 * m - 1) = 324 * (3 * (2 * m - 1)) by ring]
  obtain ⟨c2, hs2, hnw2⟩ := even_wheel_2color_3n m hm
  exact even_wheel_locbip_product 324 (3 * (2 * m - 1)) 4 2 m (by omega) hm
    col324 col324_spec.1 col324_spec.2 c2 hs2 hnw2

/-- `R_8(W_{2m}) ≥ 22,680*(2m - 1) + 1`. -/
theorem even_wheel_ramsey_8color_22680n (m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (22680 * (2 * m - 1)) → Fin (22680 * (2 * m - 1)) → Fin 8,
      IsSymmK _ 8 col ∧ ∀ c : Fin 8, ¬ HasMonoWheelK _ 8 col c (2 * m - 1) := by
  rw [show 22680 * (2 * m - 1) = 70 * (324 * (2 * m - 1)) by ring]
  obtain ⟨c5, hs5, hnw5⟩ := even_wheel_ramsey_5color_324n m hm
  exact even_wheel_locbip_product 70 (324 * (2 * m - 1)) 3 5 m (by omega) hm
    col70 col70_spec.1 col70_spec.2 c5 hs5 hnw5

/-- `R_{4*t + 1}(W_{2m}) ≥ 324^t * (2m - 1) + 1`. -/
theorem even_wheel_ramsey_all_k_324pow (t m : ℕ) (hm : 2 ≤ m) :
    ∃ col : Fin (324 ^ t * (2 * m - 1)) → Fin (324 ^ t * (2 * m - 1)) → Fin (4 * t + 1),
      IsSymmK _ (4 * t + 1) col ∧ ∀ c : Fin (4 * t + 1), ¬ HasMonoWheelK _ (4 * t + 1) col c (2 * m - 1) := by
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨fun _ _ => 0, fun _ _ => rfl, fun c => by fin_cases c; exact no_even_wheel_1color m hm⟩
  | succ t ih =>
    obtain ⟨cPrev, hsPrev, hnwPrev⟩ := ih
    have hL : 0 < 324 ^ t * (2 * m - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    obtain ⟨col, hsym, hnw⟩ := even_wheel_locbip_product 324 (324 ^ t * (2 * m - 1)) 4 (4 * t + 1) m hL hm
      col324 col324_spec.1 col324_spec.2 cPrev hsPrev hnwPrev
    have hN : 324 * (324 ^ t * (2 * m - 1)) = 324 ^ (t + 1) * (2 * m - 1) := by ring
    refine ⟨fun u v => ⟨(col (Fin.cast hN.symm u) (Fin.cast hN.symm v)).1, by omega⟩,
            fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym _ _)),
            fun c ⟨f, hf_inj, hhub, hrim⟩ => ?_⟩
    apply hnw ⟨c.1, by omega⟩
    exact ⟨fun i => Fin.cast hN.symm (f i), fun i j hij => hf_inj (Fin.cast_injective _ hij),
           fun i => Fin.ext (by simpa using congrArg Fin.val (hhub i)),
           fun i => Fin.ext (by simpa using congrArg Fin.val (hrim i))⟩

/-! ### Generalized 3-Spine Book Ramsey `B_n^{(3)} = K_3 + bar{K}_n` (`4.24264^k`) -/

def HasMonoGenBook3K (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (n : ℕ) : Prop :=
  ∃ (u v w : Fin N) (g : Fin n → Fin N),
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ col u v = c ∧ col v w = c ∧ col u w = c ∧
    Function.Injective g ∧
    ∀ i : Fin n, g i ≠ u ∧ g i ≠ v ∧ g i ≠ w ∧
      col u (g i) = c ∧ col v (g i) = c ∧ col w (g i) = c

/-- Locally-bipartite host × `B_n^{(3)}`-free inner graph preserves `B_n^{(3)}`-freeness. -/
theorem gen_book3_locbip_product
    (M L K1 K2 n : ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (c1 : Fin M → Fin M → Fin K1) (hs1 : IsSymmK M K1 c1) (hlb1 : IsLocBipK M K1 c1)
    (c2 : Fin L → Fin L → Fin K2) (hs2 : IsSymmK L K2 c2)
    (hnb2 : ∀ c : Fin K2, ¬ HasMonoGenBook3K L K2 c2 c n) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧
      ∀ c : Fin (K1 + K2), ¬ HasMonoGenBook3K (M * L) (K1 + K2) col c n := by
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).mpr x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2) := fun x y =>
    if blk x = blk y then ⟨K1 + (c2 (loc x) (loc y)).1, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by omega⟩
  have hsym : IsSymmK (M * L) (K1 + K2) col := by
    intro x y; dsimp only [col]
    by_cases h : blk x = blk y
    · have h' : blk y = blk x := h.symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h' hn)]
      exact Fin.ext (by dsimp only; exact congrArg (K1 + ·) (congrArg Fin.val (hs2 (loc x) (loc y))))
    · have h' : blk y ≠ blk x := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
      exact Fin.ext (by dsimp only; exact congrArg Fin.val (hs1 (blk x) (blk y)))
  refine ⟨col, hsym, fun c ⟨u, v, w, g, huv, hvw, huw, hcuv, hcvw, hcuw, hginj, hpg⟩ => ?_⟩
  by_cases hc : c.1 < K1
  · have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
      · simp only [hb, ↓reduceIte] at hxy
        exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    obtain ⟨hbuv, h1uv⟩ := hdiff u v hcuv
    obtain ⟨hbvw, h1vw⟩ := hdiff v w hcvw
    obtain ⟨hbuw, h1uw⟩ := hdiff u w hcuw
    let p0 : Fin n := ⟨0, by omega⟩
    obtain ⟨_, _, _, hcug, hcvg, hcwg⟩ := hpg p0
    obtain ⟨hbug, h1ug⟩ := hdiff u (g p0) hcug
    obtain ⟨hbvg, h1vg⟩ := hdiff v (g p0) hcvg
    obtain ⟨hbwg, h1wg⟩ := hdiff w (g p0) hcwg
    obtain ⟨bip, hbip⟩ := hlb1
    let cc : Fin K1 := ⟨c.1, hc⟩
    have e1 := hbip cc (blk u) (blk v) (blk w) hbuv hbuw hbvw h1uv h1uw h1vw
    have e2 := hbip cc (blk u) (blk v) (blk (g p0)) hbuv hbug hbvg h1uv h1ug h1vg
    have e3 := hbip cc (blk u) (blk w) (blk (g p0)) hbuw hbug hbwg h1uw h1ug h1wg
    cases hv : bip cc (blk u) (blk v) <;> cases hw : bip cc (blk u) (blk w) <;>
      cases hg : bip cc (blk u) (blk (g p0)) <;>
      rw [hv, hw] at e1 <;> rw [hv, hg] at e2 <;> rw [hw, hg] at e3 <;>
      first | exact e1 rfl | exact e2 rfl | exact e3 rfl
  · have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - K1, by omega⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : K1 + (c2 (loc x) (loc y)).1 = c.1 := by simpa using congrArg Fin.val hxy
        exact ⟨hb, Fin.ext (by dsimp only; omega)⟩
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := by simpa using congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_ne : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne hl; apply hne; apply Fin.ext
      have hdiv : x.1 / L = y.1 / L := congrArg Fin.val hb
      have hmod : x.1 % L = y.1 % L := congrArg Fin.val hl
      have hx := Nat.div_add_mod x.1 L; have hy := Nat.div_add_mod y.1 L
      rw [hdiv, hmod] at hx; omega
    obtain ⟨hbuv, h2uv⟩ := hsame u v hcuv
    obtain ⟨hbvw, h2vw⟩ := hsame v w hcvw
    obtain ⟨hbuw, h2uw⟩ := hsame u w hcuw
    apply hnb2 ⟨c.1 - K1, by omega⟩
    refine ⟨loc u, loc v, loc w, fun i => loc (g i),
            hloc_ne u v hbuv huv, hloc_ne v w hbvw hvw, hloc_ne u w hbuw huw,
            h2uv, h2vw, h2uw, ?_, ?_⟩
    · intro i j hij
      have hbi := (hsame u (g i) (hpg i).2.2.2.1).1
      have hbj := (hsame u (g j) (hpg j).2.2.2.1).1
      by_contra hne
      exact hloc_ne (g i) (g j) (hbi.symm.trans hbj) (fun h => hne (hginj h)) hij
    · intro i
      obtain ⟨hgu, hgv, hgw, h1, h2, h3⟩ := hpg i
      obtain ⟨hbu, hc1⟩ := hsame u (g i) h1
      obtain ⟨hbv, hc2⟩ := hsame v (g i) h2
      obtain ⟨hbw, hc3⟩ := hsame w (g i) h3
      exact ⟨hloc_ne (g i) u hbu.symm hgu, hloc_ne (g i) v hbv.symm hgv, hloc_ne (g i) w hbw.symm hgw, hc1, hc2, hc3⟩

private lemma no_gen_book3_1color (n : ℕ) : ¬ HasMonoGenBook3K (n + 2) 1 (fun _ _ => 0) 0 n := by
  rintro ⟨u, v, w, g, huv, hvw, huw, _, _, _, hginj, hpg⟩
  let S : Finset (Fin (n + 2)) := ((Finset.univ.erase u).erase v).erase w
  have himg : Finset.univ.image g ⊆ S := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, h3, _⟩ := hpg i
    exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hle
  have hw_mem : w ∈ (Finset.univ.erase u).erase v :=
    Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩⟩
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  have hS : S.card = n - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem hv_mem,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]; omega
  omega

/-- `R_{4*t + 1}(B_n^{(3)}) ≥ 324^t * (n + 2) + 1` (base `3√2 = 4.24264^k`). -/
theorem gen_book3_ramsey_all_k_324pow (t n : ℕ) (hn : 1 ≤ n) :
    ∃ col : Fin (324 ^ t * (n + 2)) → Fin (324 ^ t * (n + 2)) → Fin (4 * t + 1),
      IsSymmK _ (4 * t + 1) col ∧ ∀ c : Fin (4 * t + 1), ¬ HasMonoGenBook3K _ (4 * t + 1) col c n := by
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨fun _ _ => 0, fun _ _ => rfl, fun c => by fin_cases c; exact no_gen_book3_1color n⟩
  | succ t ih =>
    obtain ⟨cPrev, hsPrev, hnbPrev⟩ := ih
    have hL : 0 < 324 ^ t * (n + 2) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    obtain ⟨col, hsym, hnb⟩ := gen_book3_locbip_product 324 (324 ^ t * (n + 2)) 4 (4 * t + 1) n hL hn
      col324 col324_spec.1 col324_spec.2 cPrev hsPrev hnbPrev
    have hN : 324 * (324 ^ t * (n + 2)) = 324 ^ (t + 1) * (n + 2) := by ring
    refine ⟨fun u v => ⟨(col (Fin.cast hN.symm u) (Fin.cast hN.symm v)).1, by omega⟩,
            fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym _ _)),
            fun c ⟨u, v, w, g, huv, hvw, huw, h1, h2, h3, hginj, hpg⟩ => ?_⟩
    apply hnb ⟨c.1, by omega⟩
    refine ⟨Fin.cast hN.symm u, Fin.cast hN.symm v, Fin.cast hN.symm w, fun i => Fin.cast hN.symm (g i),
            fun h => huv (Fin.cast_injective _ h), fun h => hvw (Fin.cast_injective _ h),
            fun h => huw (Fin.cast_injective _ h),
            Fin.ext (by simpa using congrArg Fin.val h1), Fin.ext (by simpa using congrArg Fin.val h2),
            Fin.ext (by simpa using congrArg Fin.val h3),
            fun i j hij => hginj (Fin.cast_injective _ hij), fun i => ?_⟩
    obtain ⟨a1, a2, a3, b1, b2, b3⟩ := hpg i
    exact ⟨fun h => a1 (Fin.cast_injective _ h), fun h => a2 (Fin.cast_injective _ h),
           fun h => a3 (Fin.cast_injective _ h),
           Fin.ext (by simpa using congrArg Fin.val b1), Fin.ext (by simpa using congrArg Fin.val b2),
           Fin.ext (by simpa using congrArg Fin.val b3)⟩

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
  · subst hxy; rw [ite_eq_left rfl, Finset.prod_congr rfl (fun _ _ => ite_eq_left rfl), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin r, x i ≠ y i := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

-- Modular Paley ±1 quadratic character helpers on `ZMod q` (each tiny & fast)
open Classical in
private noncomputable def zmodChi (q : ℕ) (x : ZMod q) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

private lemma zmodChi_mul {q : ℕ} [Fact q.Prime] {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0) :
    zmodChi q (x * y) = zmodChi q x * zmodChi q y := by
  classical
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold zmodChi; simp only [hx, hy, hxy, ↓reduceIte]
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
  · simp only [hsx, hsy, zmod_mul_isSquare_of_not_isSquare hx hy hsx hsy, ↓reduceIte, mul_neg, neg_neg, mul_one]

private lemma zmodChi_sum_zero {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) :
    ∑ x : ZMod q, zmodChi q x = 0 := by
  classical
  have hq : Nat.Prime q := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hg_nsq : ¬ IsSquare (g : ZMod q) := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h => by rw [h, zero_mul] at hr; exact g.ne_zero hr
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 r hr0))
    have hpow : g ^ (2 * m) = g := by
      rw [mul_comm, zpow_mul, hm]; apply Units.ext; simpa [zpow_two, sq] using hr.symm
    have hord : orderOf g = q - 1 := by
      have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1; exact h1
    have hunit : g ^ (2 * m - 1) = 1 := by
      calc g ^ (2 * m - 1) = g ^ (2 * m) * g⁻¹ := by rw [zpow_sub_one]
        _ = g * g⁻¹ := by rw [hpow]
        _ = 1 := mul_inv_cancel g
    have hdvd : (orderOf g : ℤ) ∣ (2 * m - 1) := orderOf_dvd_iff_zpow_eq_one.mpr hunit
    rw [hord] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hq_even : ((q - 1 : ℕ) : ℤ) = 2 * ((2 * (q / 4) : ℕ) : ℤ) := by
      have : q - 1 = 2 * (2 * (q / 4)) := by omega
      exact_mod_cast this
    rw [hq_even] at hk; have h2z : 2 * (((2 * (q / 4) : ℕ) : ℤ) * k) = 2 * m - 1 := by linarith
    omega
  have hchi_g : zmodChi q (g : ZMod q) = -1 := by
    unfold zmodChi; simp only [g.ne_zero, hg_nsq, ↓reduceIte]
  have hsum_eq : ∑ x : ZMod q, zmodChi q ((g : ZMod q) * x) = ∑ x : ZMod q, zmodChi q x := by
    refine Finset.sum_bij (fun x _ => (g : ZMod q) * x) (fun _ _ => Finset.mem_univ _)
      (fun x1 _ x2 _ h => mul_left_cancel₀ g.ne_zero h) ?_ (fun _ _ => rfl)
    intro y _
    refine ⟨((g⁻¹ : (ZMod q)ˣ) : ZMod q) * y, Finset.mem_univ _, ?_⟩
    rw [← mul_assoc, show (g : ZMod q) * ((g⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 from Units.mul_inv g, one_mul]
  have hsum_neg : ∑ x : ZMod q, zmodChi q ((g : ZMod q) * x) = - ∑ x : ZMod q, zmodChi q x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x = 0
    · subst hx; simp [zmodChi]
    · rw [zmodChi_mul g.ne_zero hx, hchi_g, neg_one_mul]
  omega

private lemma zmodChi_dot {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) {a b : ZMod q} (hab : a ≠ b) :
    ∑ c ∈ (Finset.univ.erase a).erase b, zmodChi q (a - c) * zmodChi q (b - c) = -1 := by
  classical
  let S01 : Finset (ZMod q) := (Finset.univ.erase 0).erase 1
  let phi : ZMod q → ZMod q := fun c => (b - c) * (a - c)⁻¹
  have hbij : ∑ c ∈ (Finset.univ.erase a).erase b, zmodChi q (a - c) * zmodChi q (b - c) = ∑ u ∈ S01, zmodChi q u := by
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
      have hphi1 : phi c1 - 1 = (b - a) * (a - c1)⁻¹ := by
        dsimp only [phi]; have := mul_inv_cancel₀ hda1; linear_combination this
      have hphi2 : phi c2 - 1 = (b - a) * (a - c2)⁻¹ := by
        dsimp only [phi]; have := mul_inv_cancel₀ hda2; linear_combination this
      have heq : (b - a) * (a - c1)⁻¹ = (b - a) * (a - c2)⁻¹ := by rw [← hphi1, ← hphi2, h12]
      exact sub_right_inj.mp (inv_injective (mul_left_cancel₀ hdab heq))
    · intro u hu
      have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
      have hdab : a - b ≠ 0 := sub_ne_zero.mpr hab
      let c : ZMod q := a - (a - b) * (1 - u)⁻¹
      have hca : c ≠ a := fun h => mul_ne_zero hdab (inv_ne_zero h1u) (by linear_combination -h)
      have hcb : c ≠ b := by
        intro h
        have h2 : (a - b) * (1 - (1 - u)⁻¹) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2 with h3 | h4
        · exact hdab h3
        · have : 1 - u = 1 := inv_eq_one.mp (by linear_combination -h4)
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
      have hinv : zmodChi q (a - c)⁻¹ = zmodChi q (a - c) := by
        have h1 := zmodChi_mul hda (inv_ne_zero hda)
        rw [mul_inv_cancel₀ hda] at h1
        have hc1 : zmodChi q 1 = 1 := by unfold zmodChi; simp [IsSquare.one]
        rw [hc1] at h1
        have hcv : zmodChi q (a - c) = 1 ∨ zmodChi q (a - c) = -1 := by
          unfold zmodChi; simp only [hda, ↓reduceIte]; split_ifs <;> simp
        rcases hcv with h | h <;> rw [h] at h1 ⊢ <;> omega
      dsimp only [phi]
      rw [zmodChi_mul hdb (inv_ne_zero hda), hinv, mul_comm]
  rw [hbij]
  have htot := zmodChi_sum_zero (q := q) hq4
  have h1 := (Finset.add_sum_erase Finset.univ (zmodChi q) (Finset.mem_univ (0 : ZMod q))).symm
  have h1m : (1 : ZMod q) ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have h2 := (Finset.add_sum_erase (Finset.univ.erase 0) (zmodChi q) h1m).symm
  have hc0 : zmodChi q 0 = 0 := by simp [zmodChi]
  have hc1 : zmodChi q 1 = 1 := by unfold zmodChi; simp [IsSquare.one]
  rw [h1, h2, hc0, hc1] at htot
  dsimp only [S01]; omega

private lemma paley_pm1_props {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) :
    ∃ A : ZMod q → ZMod q → ℤ,
      (∀ a b, A a b = 1 ∨ A a b = -1) ∧
      (∀ a b, A a b = A b a) ∧
      (∀ a, A a a = 1) ∧
      (∀ a, ∑ b : ZMod q, A a b = 1) ∧
      (∀ a b, a ≠ b → ∑ c : ZMod q, A a c * A b c ≤ 1) := by
  classical
  obtain ⟨ii, hii⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have hii_sq : ii * ii = -1 := hii.symm
  let A : ZMod q → ZMod q → ℤ := fun a b => if a = b then 1 else zmodChi q (a - b)
  have hval : ∀ a b, A a b = 1 ∨ A a b = -1 := fun a b => by
    dsimp only [A, zmodChi]
    by_cases h : a = b
    · simp [h]
    · have hd : a - b ≠ 0 := sub_ne_zero.mpr h
      simp only [h, hd, ↓reduceIte]; split_ifs <;> simp
  have hdiag : ∀ a, A a a = 1 := fun a => by dsimp only [A]; simp
  have hsym : ∀ a b, A a b = A b a := fun a b => by
    dsimp only [A]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      have hd : a - b ≠ 0 := sub_ne_zero.mpr h
      have hchi_neg : zmodChi q (-1 : ZMod q) = 1 := by
        unfold zmodChi
        have hn1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        simp only [hn1, ↓reduceIte, show IsSquare (-1 : ZMod q) from ⟨ii, hii⟩, ↓reduceIte]
      simp only [h, h', ↓reduceIte]
      rw [show b - a = (-1 : ZMod q) * (a - b) by ring, zmodChi_mul (neg_ne_zero.mpr one_ne_zero) hd, hchi_neg, one_mul]
  have hrow : ∀ a : ZMod q, ∑ b : ZMod q, A a b = 1 := by
    intro a
    have hsplit : ∑ b : ZMod q, A a b = 1 + ∑ b ∈ Finset.univ.erase a, zmodChi q (a - b) := by
      rw [← Finset.add_sum_erase Finset.univ (fun b => A a b) (Finset.mem_univ a), hdiag]
      congr 1
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      dsimp only [A]; simp [hba.symm]
    have hsum0 : ∑ b ∈ Finset.univ.erase a, zmodChi q (a - b) = 0 := by
      have hbij : ∑ b : ZMod q, zmodChi q (a - b) = ∑ x : ZMod q, zmodChi q x :=
        Finset.sum_bij (fun b _ => a - b) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => sub_right_inj.mp h) (fun x _ => ⟨a - x, Finset.mem_univ _, by ring⟩) (fun _ _ => rfl)
      have htot := hbij.trans (zmodChi_sum_zero (q := q) hq4)
      rw [← Finset.add_sum_erase Finset.univ (fun b => zmodChi q (a - b)) (Finset.mem_univ a)] at htot
      have hz : zmodChi q (a - a) = 0 := by simp [zmodChi]
      rw [hz, zero_add] at htot; exact htot
    omega
  have hdot : ∀ a b : ZMod q, a ≠ b → ∑ c : ZMod q, A a c * A b c ≤ 1 := by
    intro a b hab
    have h1 := (Finset.add_sum_erase Finset.univ (fun c => A a c * A b c) (Finset.mem_univ a)).symm
    have hbm : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase a) (fun c => A a c * A b c) hbm).symm
    rw [h1, h2, hdiag a, hdiag b, hsym b a, one_mul, mul_one]
    have hcongr : ∑ c ∈ (Finset.univ.erase a).erase b, A a c * A b c =
        ∑ c ∈ (Finset.univ.erase a).erase b, zmodChi q (a - c) * zmodChi q (b - c) := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      dsimp only [A]; simp [hca.symm, hcb.symm]
    rw [hcongr, zmodChi_dot (q := q) hq4 hab]
    rcases hval a b with h | h <;> rw [h] <;> omega
  exact ⟨A, hval, hsym, hdiag, hrow, hdot⟩

/-- **Regular Hadamard `H_4^{⊗r}` ⊗ Paley `P(q)` Kronecker Book Theorem.**
    For every prime `q ≡ 1 (mod 4)`, every `r ≥ 0`, and every `n` with `(q + 3) * 4^r ≤ 4 * n`,
    there exists a symmetric 2-coloring of `K_{q * 4^r}` with no monochromatic book `B_n`. -/
theorem hadamard_paley_book_free (q r n : ℕ) (hq : Nat.Prime q) (hq4 : q % 4 = 1)
    (hbound : (q + 3) * 4 ^ r ≤ 4 * n) :
    ∃ col : Fin (q * 4 ^ r) → Fin (q * 4 ^ r) → Fin 2,
      IsSymmK (q * 4 ^ r) 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK (q * 4 ^ r) 2 col c n := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨A, hAval, hAsym, hAdiag, hArow, hAdot⟩ := paley_pm1_props (q := q) hq4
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
  have hsym : IsSymmK (q * 4 ^ r) 2 col := fun u v => by dsimp only [col]; rw [hMsym]
  refine ⟨col, hsym, fun c ⟨u, v, g, huv, hcuv, hginj, hpg⟩ => ?_⟩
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

/-- **All-`n` 2-Color Book Ramsey, no Prime Restriction.**
    For every integer `n ≥ 65`, `R_2(B_n) ≥ (7*n + 1)/2 + 1 ≈ 3.5*n + 1`. -/
theorem book_ramsey_2color_all_n (n : ℕ) (hn : 65 ≤ n) :
    ∃ col : Fin ((7 * n + 1) / 2) → Fin ((7 * n + 1) / 2) → Fin 2,
      IsSymmK _ 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK _ 2 col c n := by
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_pow4_bracket n hn
  have hclose : ∀ (q : ℕ), Nat.Prime q → q % 4 = 1 →
      (q + 3) * 4 ^ r ≤ 4 * n → (7 * n + 1) / 2 ≤ q * 4 ^ r →
      ∃ col : Fin ((7 * n + 1) / 2) → Fin ((7 * n + 1) / 2) → Fin 2,
        IsSymmK _ 2 col ∧ ∀ c : Fin 2, ¬ HasMonoBookK _ 2 col c n := by
    intro q hqp hq4 hb hlen
    obtain ⟨c0, hs0, hnb0⟩ := hadamard_paley_book_free q r n hqp hq4 hb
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

/-- **All-`k`, all-`n` Exponential Book Ramsey Tower — no Prime Restriction.**
    For every `k ≥ 3` and every integer `n ≥ 65`:
      `R_k(B_n) ≥ chungF (k - 2) * ((7 * n + 1) / 2) + 1` -/
theorem book_ramsey_all_k_all_n (k n : ℕ) (hk : 3 ≤ k) (hn : 65 ≤ n) :
    ∃ col : Fin (chungF (k - 2) * ((7 * n + 1) / 2)) → Fin (chungF (k - 2) * ((7 * n + 1) / 2)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoBookK _ k col c n := by
  obtain ⟨c2, hs2, hnb2⟩ := book_ramsey_2color_all_n n hn
  exact book_ramsey_all_k_of_2color k n ((7 * n + 1) / 2) hk (by omega) (by omega) c2 hs2 hnb2

end EvenWheelBook

#print axioms EvenWheelBook.even_wheel_ramsey_5color_324n
#print axioms EvenWheelBook.even_wheel_ramsey_6color_972n
#print axioms EvenWheelBook.even_wheel_ramsey_8color_22680n
#print axioms EvenWheelBook.even_wheel_ramsey_all_k_324pow
#print axioms EvenWheelBook.gen_book3_locbip_product
#print axioms EvenWheelBook.gen_book3_ramsey_all_k_324pow
#print axioms EvenWheelBook.hadamard_paley_book_free
#print axioms EvenWheelBook.book_ramsey_2color_all_n
#print axioms EvenWheelBook.book_ramsey_all_k_all_n

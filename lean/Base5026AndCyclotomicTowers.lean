import Mathlib

/-!
# The step `M ↦ 5M` for `K_4`-free colorings, and cyclotomic hosts

* `k4_chung_5M_step`: any symmetric `K_4`-free `K`-coloring of `K_M` with `K ≥ 2` extends to a
  `K_4`-free `(K+1)`-coloring of `K_{5M}`. The host need not be cyclic.
* `cubic127_k4_free`: the cubic-residue coloring of Hill and Irving (1982), `R_3(4) ≥ 128`.
* `cubic241_k5_free`: the cubic-residue coloring of order 241.
* `paley101_k6_free`: the quadratic-residue coloring of order 101 (Kalbfleisch 1965).
* the remaining theorems iterate these by products.

`R_4(4) ≥ 636` was obtained first by Beisel (draft of 29 November 2026) with a five-copy
template over the same cubic-residue coloring. For `K_4` with five or
more colors, `K_5` with two or more and `K_6` with three or more, the values known from
Radziszowski's survey DS1.18 (Tables Ia and XIa) are larger than the ones below.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace CyclotomicTowers

def IsSymmK (N K : ℕ) (col : Fin N → Fin N → Fin K) : Prop :=
  ∀ u v : Fin N, col u v = col v u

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
theorem k4_chung_5M_step (M K : ℕ) (hM : 1 ≤ M) (hK : 2 ≤ K)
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
theorem cubic127_k4_free :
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
theorem k4_ramsey_all_k_base5026 (k : ℕ) (hk : 3 ≤ k) :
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
theorem gen_book_p_all_k_base5026 (p k n : ℕ) (hp : 3 ≤ p) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (5 ^ ((k - 1) % 3) * 127 ^ ((k - 1) / 3) * (n + p - 1)) →
            Fin (5 ^ ((k - 1) % 3) * 127 ^ ((k - 1) / 3) * (n + p - 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoGenBookPK _ k col c p n := by
  obtain ⟨c1, hs1, hn1⟩ := k4_ramsey_all_k_base5026 (k - 1) (by omega)
  have hres := gen_book_p_of_clique_free _ (k - 1) p n (by omega) hn c1 hs1
    (fun c => clique_free_mono (show 4 ≤ p + 1 by omega) (hn1 c))
  rw [show k - 1 + 1 = k by omega] at hres; exact hres

/-- **`5.02653^k` all-`k` Generalized Windmill `W_d^{(s)}` Tower, `∀ d ≥ 4`.** -/
theorem windmill_all_k_base5026 (d k s : ℕ) (hd : 4 ≤ d) (hk : 4 ≤ k) (hs : 1 ≤ s) :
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
theorem cubic241_k5_free :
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
theorem k5_ramsey_all_k_base6223 (k : ℕ) (hk : 1 ≤ k) :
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
theorem gen_book_p4_all_k_base6223 (p k n : ℕ) (hp : 4 ≤ p) (hk : 2 ≤ k) (hn : 1 ≤ n) :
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
theorem paley101_k6_free :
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
theorem k6_ramsey_all_k_base1005 (k : ℕ) (hk : 1 ≤ k) :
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

end CyclotomicTowers

#print axioms CyclotomicTowers.k4_chung_5M_step
#print axioms CyclotomicTowers.cubic127_k4_free
#print axioms CyclotomicTowers.k4_ramsey_all_k_base5026
#print axioms CyclotomicTowers.gen_book_p_all_k_base5026
#print axioms CyclotomicTowers.windmill_all_k_base5026
#print axioms CyclotomicTowers.cubic241_k5_free
#print axioms CyclotomicTowers.k5_ramsey_all_k_base6223
#print axioms CyclotomicTowers.gen_book_p4_all_k_base6223
#print axioms CyclotomicTowers.paley101_k6_free
#print axioms CyclotomicTowers.k6_ramsey_all_k_base1005

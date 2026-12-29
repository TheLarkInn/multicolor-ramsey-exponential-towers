import Mathlib

/-!
# Multicolor fans and odd-order wheels

`W_{2m+1} = K_1 + C_{2m}` has `2m + 1` vertices and contains the fan `F_m`, so a fan-free
coloring is also free of that wheel. `HasMonoWheelK _ _ _ _ L` uses the rim length `L`.

* `fan_ramsey_product`             `R_{a+b}(F_n) - 1 ≥ (R_a(K_3) - 1)(R_b(F_n) - 1)`
* `fan_ramsey_tf_circular_blowup`  blow-up of a triangle-free host with circular-arc blobs
* `fan_ramsey_4color_sqrt17`       `n ≥ 5`: four colors, `≈ 34.2117 n`
* `fan_ramsey_5color_chung104`     `n ≥ 7`: five colors, `≈ 104.1506 n`
* `wheel_ramsey_4color_odd`, `wheel_ramsey_5color_odd`: the same orders for `W_{2m+1}`

The 50-vertex triangle-free host is Chung's (1973). The comparison baseline for wheels is
Theorem 1.3 of Li, Kashima and Mao (arXiv:2605.22116).

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace FanWheelMulticolor

/-- A monochromatic `m`-fan `F_m = K_1 + m K_2` of color `c : Fin K` in `K_N`. -/
def HasMonoFanK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (m : ℕ) : Prop :=
  ∃ f : Fin (2 * m + 1) → Fin N,
    Function.Injective f ∧
    ∀ i : Fin m,
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) = c ∧
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c ∧
      col (f ⟨2 * i.1 + 1, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c

/-- A monochromatic wheel `W_{L+1} = K_1 + C_L` (with `L + 1` vertices) of color `c : Fin K` in `K_N`. -/
def HasMonoWheelK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (L : ℕ) : Prop :=
  ∃ f : Fin (L + 1) → Fin N,
    Function.Injective f ∧
    (∀ i : Fin L, col (f ⟨0, by omega⟩) (f ⟨i.1 + 1, by omega⟩) = c) ∧
    (∀ i : Fin L, col (f ⟨i.1 + 1, by omega⟩) (f ⟨(i.1 + 1) % L + 1, Nat.succ_lt_succ (Nat.mod_lt (i.1 + 1) (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))⟩) = c)

/-- Symmetry predicate for a `K`-coloring of `K_N`. -/
def IsSymmK (N K : ℕ) (col : Fin N → Fin N → Fin K) : Prop :=
  ∀ u v : Fin N, col u v = col v u

/-- Triangle-free predicate for a `K`-coloring of `K_N`. -/
def IsTriFreeK (N K : ℕ) (col : Fin N → Fin N → Fin K) : Prop :=
  ∀ u v w : Fin N, u ≠ v → v ≠ w → u ≠ w → ¬ (col u v = col v w ∧ col v w = col u w)

/-- Every odd-order wheel `W_{2m+1} = K_1 + C_{2m}` contains the fan `F_m = K_1 + m K_2`
    as a spanning subgraph (`m` alternating rim edges form `m K_2`). -/
lemma hasMonoFanK_of_hasMonoWheelK {N K m : ℕ} {col : Fin N → Fin N → Fin K} {c : Fin K}
    (hw : HasMonoWheelK N K col c (2 * m)) : HasMonoFanK N K col c m := by
  rcases hw with ⟨f, hinj, hspoke, hrim⟩
  refine ⟨f, hinj, fun i => ?_⟩
  have h1 := hspoke ⟨2 * i.1, by omega⟩
  have h2 := hspoke ⟨2 * i.1 + 1, by omega⟩
  have h3 := hrim ⟨2 * i.1, by omega⟩
  have hmod : (2 * i.1 + 1) % (2 * m) = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
  have h3' : col (f ⟨2 * i.1 + 1, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c := by
    simpa [hmod] using h3
  exact ⟨h1, h2, h3'⟩

lemma no_mono_wheel_of_no_mono_fan {N K m : ℕ} {col : Fin N → Fin N → Fin K} {c : Fin K}
    (hf : ¬ HasMonoFanK N K col c m) : ¬ HasMonoWheelK N K col c (2 * m) :=
  fun hw => hf (hasMonoFanK_of_hasMonoWheelK hw)

/-- **Multiplicative Product Theorem for Multicolor Fan Ramsey.**
    If `K_M` has a symmetric `K1`-color triangle-free coloring and `K_L` has a symmetric
    `K2`-color `F_n`-free coloring, then `K_{M * L}` has a symmetric `(K1 + K2)`-color
    `F_n`-free coloring. Hence `R_{K1+K2}(F_n) - 1 ≥ (R_{K1}(K_3) - 1) * (R_{K2}(F_n) - 1)`. -/
theorem fan_ramsey_product
    (M L K1 K2 n : ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (col1 : Fin M → Fin M → Fin K1)
    (hsym1 : IsSymmK M K1 col1) (htf1 : IsTriFreeK M K1 col1)
    (col2 : Fin L → Fin L → Fin K2)
    (hsym2 : IsSymmK L K2 col2) (hnf2 : ∀ c : Fin K2, ¬ HasMonoFanK L K2 col2 c n) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧
      ∀ c : Fin (K1 + K2), ¬ HasMonoFanK (M * L) (K1 + K2) col c n := by
  let blk : Fin (M * L) → Fin M := fun x =>
    ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).mpr x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2) := fun u v =>
    if blk u = blk v then ⟨K1 + (col2 (loc u) (loc v)).1, by omega⟩
    else ⟨(col1 (blk u) (blk v)).1, by omega⟩
  refine ⟨col, ?_, ?_⟩
  · intro u v; dsimp only [col]
    by_cases h : blk u = blk v
    · simp only [h, ite_true]
      exact Fin.ext (by dsimp; rw [hsym2 (loc u) (loc v)])
    · have h' : blk v ≠ blk u := fun heq => h heq.symm
      simp only [h, h', ite_false]
      exact Fin.ext (by dsimp; rw [hsym1 (blk u) (blk v)])
  · intro c ⟨f, hinj, hcol⟩
    by_cases hc : c.1 < K1
    · -- Color c is an outer triangle-free color: edge (f 0, f 1, f 2) forms a triangle in col1
      have hc0 := hcol ⟨0, hn⟩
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
        have h1 := hc0.1; dsimp only [col] at h1; simp only [hne01, ite_false] at h1
        exact congrArg Fin.val h1
      have e02 : (col1 (blk (f ⟨0, by omega⟩)) (blk (f ⟨2, by omega⟩))).1 = c.1 := by
        have h1 := hc0.2.1; dsimp only [col] at h1; simp only [hne02, ite_false] at h1
        exact congrArg Fin.val h1
      have e12 : (col1 (blk (f ⟨1, by omega⟩)) (blk (f ⟨2, by omega⟩))).1 = c.1 := by
        have h1 := hc0.2.2; dsimp only [col] at h1; simp only [hne12, ite_false] at h1
        exact congrArg Fin.val h1
      exact htf1 _ _ _ hne01 hne12 hne02
        ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · -- Color c is an inner color (>= K1): all 2n+1 vertices lie in the same block blk (f 0)
      let c2 : Fin K2 := ⟨c.1 - K1, by omega⟩
      have hsame : ∀ k : Fin (2 * n + 1), blk (f k) = blk (f ⟨0, by omega⟩) := by
        intro k
        by_cases hk0 : k.1 = 0
        · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]
        · have hi : (k.1 - 1) / 2 < n := by omega
          have hci := hcol ⟨(k.1 - 1) / 2, hi⟩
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
        have ex := Nat.div_add_mod (f x).1 L
        have ey := Nat.div_add_mod (f y).1 L
        have hmul : L * ((f x).1 / L) = L * ((f y).1 / L) := congrArg (L * ·) hd
        exact hinj (Fin.ext (by omega))
      apply hnf2 c2
      refine ⟨fun k => loc (f k), hloc_inj, fun i => ?_⟩
      have hci := hcol i
      have hb1 : blk (f ⟨0, by omega⟩) = blk (f ⟨2 * i.1 + 1, by omega⟩) := (hsame _).symm
      have hb2 : blk (f ⟨0, by omega⟩) = blk (f ⟨2 * i.1 + 2, by omega⟩) := (hsame _).symm
      have hb12 : blk (f ⟨2 * i.1 + 1, by omega⟩) = blk (f ⟨2 * i.1 + 2, by omega⟩) :=
        (hsame _).trans (hsame _).symm
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hci.1; dsimp only [col] at h1; simp only [hb1, ite_true] at h1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)
      · have h1 := hci.2.1; dsimp only [col] at h1; simp only [hb2, ite_true] at h1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)
      · have h1 := hci.2.2; dsimp only [col] at h1; simp only [hb12, ite_true] at h1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp [c2] at this ⊢; omega)

/-! ## General K-Color Obstruction Lemmas -/

lemma no_mono_fanK_of_deg_lt {N K m : ℕ} {col : Fin N → Fin N → Fin K} {c : Fin K}
    (hdeg : ∀ hub : Fin N,
      (Finset.univ.filter (fun u : Fin N => u ≠ hub ∧ col hub u = c)).card < 2 * m) :
    ¬ HasMonoFanK N K col c m := by
  rintro ⟨f, hinj, hcol⟩
  let hub := f ⟨0, by omega⟩
  let S := Finset.univ.filter (fun u : Fin N => u ≠ hub ∧ col hub u = c)
  let g : Fin (2 * m) → Fin N := fun k => f ⟨k.1 + 1, by omega⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h1 : x.1 + 1 = y.1 + 1 := by simpa using congrArg Fin.val (hinj hxy)
    exact Fin.ext (by omega)
  have hg_mem : ∀ k : Fin (2 * m), g k ∈ S := by
    intro k; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro heq
      have h1 : k.1 + 1 = 0 := by simpa [g, hub] using congrArg Fin.val (hinj heq)
      omega
    · have hc := hcol ⟨k.1 / 2, by omega⟩
      by_cases hpar : k.1 % 2 = 0
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (k.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [g, hub, heq] using hc.1
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (k.1 / 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [g, hub, heq] using hc.2.1
  have hcard : 2 * m ≤ S.card := by
    have h1 : (Finset.univ.image g).card ≤ S.card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr (fun k _ => hg_mem k))
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at h1; exact h1
  exact absurd hcard (not_le_of_gt (hdeg hub))

lemma no_mono_fanK_of_vertex_cover {N K m : ℕ} {col : Fin N → Fin N → Fin K} {c : Fin K}
    (hvc : ∀ hub : Fin N, ∃ U : Finset (Fin N),
      U.card < m ∧
      ∀ u v : Fin N, u ≠ hub → v ≠ hub → u ≠ v →
        col hub u = c → col hub v = c → col u v = c → u ∈ U ∨ v ∈ U) :
    ¬ HasMonoFanK N K col c m := by
  rintro ⟨f, hinj, hcol⟩
  let hub := f ⟨0, by omega⟩
  obtain ⟨U, hUcard, hUcov⟩ := hvc hub
  have hedge : ∀ i : Fin m, f ⟨2 * i.1 + 1, by omega⟩ ∈ U ∨ f ⟨2 * i.1 + 2, by omega⟩ ∈ U := by
    intro i; have hc := hcol i
    apply hUcov _ _
    · intro h
      have h1 : 2 * i.1 + 1 = 0 := by simpa [hub] using congrArg Fin.val (hinj h)
      omega
    · intro h
      have h1 : 2 * i.1 + 2 = 0 := by simpa [hub] using congrArg Fin.val (hinj h)
      omega
    · intro h
      have h1 : 2 * i.1 + 1 = 2 * i.1 + 2 := by simpa using congrArg Fin.val (hinj h)
      omega
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  classical
  let pick : Fin m → Fin N := fun i =>
    if f ⟨2 * i.1 + 1, by omega⟩ ∈ U then f ⟨2 * i.1 + 1, by omega⟩ else f ⟨2 * i.1 + 2, by omega⟩
  have hpm : ∀ i, pick i ∈ U := fun i => by
    dsimp [pick]
    split_ifs with h
    · exact h
    · exact (hedge i).resolve_left h
  have hpi : Function.Injective pick := by
    intro i j hij; dsimp [pick] at hij
    split_ifs at hij with hi hj hj
    · have h1 : 2 * i.1 + 1 = 2 * j.1 + 1 := by simpa using congrArg Fin.val (hinj hij)
      exact Fin.ext (by omega)
    · have h1 : 2 * i.1 + 1 = 2 * j.1 + 2 := by simpa using congrArg Fin.val (hinj hij)
      omega
    · have h1 : 2 * i.1 + 2 = 2 * j.1 + 1 := by simpa using congrArg Fin.val (hinj hij)
      omega
    · have h1 : 2 * i.1 + 2 = 2 * j.1 + 2 := by simpa using congrArg Fin.val (hinj hij)
      exact Fin.ext (by omega)
  have hcard : m ≤ U.card := by
    have h1 : (Finset.univ.image pick).card ≤ U.card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hpm i))
    rw [Finset.card_image_of_injective _ hpi, Finset.card_fin] at h1; exact h1
  exact absurd hcard (not_le_of_gt hUcard)

/-! ## Circular-Arc Degree Bounds & Master `(k+1)`-Color Triangle-Free + Circular-Arc Blowup Theorem -/

def cArc (m b D : ℕ) (u : Fin m) (v : Fin b) : Bool :=
  decide ((v.1 * m + (m - 1 - u.1) * b) % (m * b) < D)

lemma cArc_quot_v_inj (m b c : ℕ) (hm : 0 < m) (_hb : 0 < b) :
    Function.Injective (fun v : Fin b => ((v.1 * m + c) % (m * b)) / m) := by
  intro v1 v2 hq
  have hmod : ∀ v : Fin b, ((v.1 * m + c) % (m * b)) % m = c % m := fun v => by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m b), Nat.mul_add_mod_self_right]
  have hval : (v1.1 * m + c) % (m * b) = (v2.1 * m + c) % (m * b) := by
    have e1 := Nat.div_add_mod ((v1.1 * m + c) % (m * b)) m
    have e2 := Nat.div_add_mod ((v2.1 * m + c) % (m * b)) m
    have m1 := hmod v1; have m2 := hmod v2
    have hq' : m * (((v1.1 * m + c) % (m * b)) / m) = m * (((v2.1 * m + c) % (m * b)) / m) := congrArg (m * ·) hq
    omega
  have hlt_eq : ∀ a b' : Fin b, a.1 < b'.1 →
      (a.1 * m + c) % (m * b) = (b'.1 * m + c) % (m * b) → False := by
    intro a b' hab hmeq
    have e1 := Nat.div_add_mod (a.1 * m + c) (m * b)
    have e2 := Nat.div_add_mod (b'.1 * m + c) (m * b)
    have hlt : a.1 * m + c < b'.1 * m + c := by nlinarith
    have hqlt : (a.1 * m + c) / (m * b) < (b'.1 * m + c) / (m * b) := by
      by_contra hge
      have hge' : (b'.1 * m + c) / (m * b) ≤ (a.1 * m + c) / (m * b) := by omega
      have := Nat.mul_le_mul_left (m * b) hge'
      omega
    have hstep := Nat.mul_le_mul_left (m * b) hqlt
    have hb' : b'.1 < b := b'.2
    nlinarith
  rcases lt_trichotomy v1.1 v2.1 with h | h | h
  · exact (hlt_eq v1 v2 h hval).elim
  · exact Fin.ext h
  · exact (hlt_eq v2 v1 h hval.symm).elim

lemma cArc_quot_u_inj (m b : ℕ) (hm : 0 < m) (hb : 0 < b) (v : Fin b) :
    Function.Injective (fun u : Fin m => ((v.1 * m + (m - 1 - u.1) * b) % (m * b)) / b) := by
  intro u1 u2 hq
  let rev : Fin m → Fin m := fun u => ⟨m - 1 - u.1, by omega⟩
  have hrev_inj : Function.Injective rev := fun a b' hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [rev] at this; omega)
  have hcomm : ∀ u : Fin m,
      ((v.1 * m + (m - 1 - u.1) * b) % (m * b)) / b =
      (((rev u).1 * b + v.1 * m) % (b * m)) / b := fun u => by
    rw [Nat.mul_comm m b]
    have ha : v.1 * m + (m - 1 - u.1) * b = (rev u).1 * b + v.1 * m := by dsimp [rev]; ring
    rw [ha]
  have hq' : (((rev u1).1 * b + v.1 * m) % (b * m)) / b = (((rev u2).1 * b + v.1 * m) % (b * m)) / b := by
    rw [← hcomm u1, ← hcomm u2]; exact hq
  exact hrev_inj (cArc_quot_v_inj b m (v.1 * m) hb hm hq')

lemma cArc_true_A_le {m b D k : ℕ} (hm : 0 < m) (hb : 0 < b) (hD : D ≤ m * k) (u : Fin m) :
    (Finset.univ.filter (fun v : Fin b => cArc m b D u v = true)).card ≤ k := by
  let q : Fin b → ℕ := fun v => ((v.1 * m + (m - 1 - u.1) * b) % (m * b)) / m
  have hsub : (Finset.univ.filter (fun v : Fin b => cArc m b D u v = true)).image q ⊆ Finset.range k := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv; rw [Finset.mem_range]
    have hlt : (v.1 * m + (m - 1 - u.1) * b) % (m * b) < D := by simpa [cArc] using hv.2
    exact (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (cArc_quot_v_inj m b _ hm hb), Finset.card_range] at hc
  exact hc

lemma cArc_false_A_le {m b D l : ℕ} (hm : 0 < m) (hb : 0 < b) (hD : m * l ≤ D) (u : Fin m) :
    (Finset.univ.filter (fun v : Fin b => cArc m b D u v = false)).card ≤ b - l := by
  let q : Fin b → ℕ := fun v => ((v.1 * m + (m - 1 - u.1) * b) % (m * b)) / m
  have hsub : (Finset.univ.filter (fun v : Fin b => cArc m b D u v = false)).image q ⊆ Finset.Ico l b := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv; rw [Finset.mem_Ico]
    have hge : D ≤ (v.1 * m + (m - 1 - u.1) * b) % (m * b) := by
      have : ¬ ((v.1 * m + (m - 1 - u.1) * b) % (m * b) < D) := by simpa [cArc] using hv.2
      omega
    refine ⟨(Nat.le_div_iff_mul_le hm).mpr (by nlinarith), ?_⟩
    have h0 := Nat.mod_lt (v.1 * m + (m - 1 - u.1) * b) (Nat.mul_pos hm hb)
    exact (Nat.div_lt_iff_lt_mul hm).mpr (lt_of_lt_of_eq h0 (Nat.mul_comm m b))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (cArc_quot_v_inj m b _ hm hb), Nat.card_Ico] at hc
  exact hc

lemma cArc_false_B_le {m b D l : ℕ} (hm : 0 < m) (hb : 0 < b) (hD : b * l ≤ D) (v : Fin b) :
    (Finset.univ.filter (fun u : Fin m => cArc m b D u v = false)).card ≤ m - l := by
  let q : Fin m → ℕ := fun u => ((v.1 * m + (m - 1 - u.1) * b) % (m * b)) / b
  have hsub : (Finset.univ.filter (fun u : Fin m => cArc m b D u v = false)).image q ⊆ Finset.Ico l m := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu; rw [Finset.mem_Ico]
    have hge : D ≤ (v.1 * m + (m - 1 - u.1) * b) % (m * b) := by
      have : ¬ ((v.1 * m + (m - 1 - u.1) * b) % (m * b) < D) := by simpa [cArc] using hu.2
      omega
    refine ⟨(Nat.le_div_iff_mul_le hb).mpr (by nlinarith), ?_⟩
    exact (Nat.div_lt_iff_lt_mul hb).mpr (Nat.mod_lt _ (Nat.mul_pos hm hb))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (cArc_quot_u_inj m b hm hb v), Nat.card_Ico] at hc
  exact hc

/-- Helper: cardinality of an interval subset `{v : Fin N | lo ≤ v.1 ∧ v.1 < hi}` is `≤ hi - lo`. -/
lemma card_ico_le {N : ℕ} (lo hi : ℕ) :
    (Finset.univ.filter (fun v : Fin N => lo ≤ v.1 ∧ v.1 < hi)).card ≤ hi - lo := by
  have h := Finset.card_le_card
    (s := (Finset.univ.filter (fun v : Fin N => lo ≤ v.1 ∧ v.1 < hi)).image Fin.val)
    (t := Finset.Ico lo hi) (by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv; exact Finset.mem_Ico.mpr hv.2)
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h
  exact h

/-- Helper: projecting an interval `[off, off + L)` inside `Fin N` into `Fin L` preserves filter cardinality. -/
lemma card_shift_le {N L : ℕ} (off : ℕ) (hL : 0 < L) (P : Fin L → Bool) (val : Bool) :
    (Finset.univ.filter (fun x : Fin N => ∃ h : off ≤ x.1 ∧ x.1 < off + L, P ⟨x.1 - off, by omega⟩ = val)).card ≤
    (Finset.univ.filter (fun v : Fin L => P v = val)).card := by
  let proj : Fin N → Fin L := fun x => if h : off ≤ x.1 ∧ x.1 < off + L then ⟨x.1 - off, by omega⟩ else ⟨0, hL⟩
  let S := Finset.univ.filter (fun x : Fin N => ∃ h : off ≤ x.1 ∧ x.1 < off + L, P ⟨x.1 - off, by omega⟩ = val)
  have hinj : Set.InjOn proj S := by
    intro x1 hx1 x2 hx2 hpeq
    rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
    rcases hx1.2 with ⟨h1, _⟩; rcases hx2.2 with ⟨h2, _⟩
    simp only [proj, h1, h2] at hpeq
    have hv : x1.1 - off = x2.1 - off := by simpa using congrArg Fin.val hpeq
    exact Fin.ext (by omega)
  have himg : S.image proj ⊆ Finset.univ.filter (fun v : Fin L => P v = val) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx ⊢; rcases hx.2 with ⟨h1, hp⟩
    simp only [proj, h1]; exact ⟨Finset.mem_univ _, hp⟩
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj] at hc
  exact hc

/-- **Master `(K + 1)`-Color Triangle-Free + Circular-Arc Blowup Theorem.**
    Given any symmetric `K`-color triangle-free host `host : Fin M → Fin M → Fin K` whose first
    `nAct ≤ M` vertices are active with self-color `sc : Fin nAct → Fin K` (and the remaining
    `M - nAct` vertices are pure Color-0 blobs of size `2*n`), such that:
    - No two active blobs `i ≠ j` with `sc i = sc j = c` satisfy `host i j = c` (own-color independence),
    - For every vertex `h : Fin M` and every color `c : Fin K` (with `h` not having `sc h = c`),
      at most `Kmax` active neighbors `j ∈ N_c(h)` have `sc j = c`,
    and given `n, m, b` with `0 < m`, `n - 1 ≤ b`, `m + b ≤ 3*n - 1`,
    `b * (m + b - 2*n) ≤ m * (n - 1)`, and `Kmax * m < n`,
    there exists an explicit symmetric `(K + 1)`-coloring of `K_{nAct * (m + b) + (M - nAct) * (2 * n)}`
    with no monochromatic `F_n` in any of the `K + 1` colors. -/
theorem fan_ramsey_tf_circular_blowup
    (M nAct K Kmax n m b : ℕ)
    (hnAct : nAct ≤ M) (hn : 2 ≤ n) (hm : 0 < m) (hb_ge : n - 1 ≤ b)
    (hsum_hi : m + b ≤ 3 * n - 1)
    (hquad : b * (m + b - 2 * n) ≤ m * (n - 1))
    (hKmax : 1 ≤ Kmax) (hKm : Kmax * m < n)
    (host : Fin M → Fin M → Fin K)
    (hsym : IsSymmK M K host) (htf : IsTriFreeK M K host)
    (sc : Fin nAct → Fin K)
    (hown_indep : ∀ i j : Fin nAct, i ≠ j → sc i = sc j →
      host ⟨i.1, lt_of_lt_of_le i.2 hnAct⟩ ⟨j.1, lt_of_lt_of_le j.2 hnAct⟩ ≠ sc i)
    (hcross_le : ∀ (h : Fin M) (c : Fin K),
      (∀ hi : h.1 < nAct, sc ⟨h.1, hi⟩ ≠ c) →
      (Finset.univ.filter (fun j : Fin nAct =>
        j.1 ≠ h.1 ∧ host h ⟨j.1, lt_of_lt_of_le j.2 hnAct⟩ = c ∧ sc j = c)).card ≤ Kmax) :
    ∃ col : Fin (nAct * (m + b) + (M - nAct) * (2 * n)) →
            Fin (nAct * (m + b) + (M - nAct) * (2 * n)) → Fin (K + 1),
      IsSymmK _ (K + 1) col ∧
      ∀ c : Fin (K + 1), ¬ HasMonoFanK _ (K + 1) col c n := by
  let W := m + b
  let N := nAct * W + (M - nAct) * (2 * n)
  let D := m * (n - 1)
  have hW : 0 < W := by omega
  have hb_pos : 0 < b := by omega
  have h2n_pos : 0 < 2 * n := by omega
  -- Map each vertex x : Fin N to its host blob blk x : Fin M
  let blk : Fin N → Fin M := fun x =>
    if h1 : x.1 < nAct * W then
      ⟨x.1 / W, lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hW).mpr h1) hnAct⟩
    else
      ⟨nAct + (x.1 - nAct * W) / (2 * n), by
        have hlt : (x.1 - nAct * W) / (2 * n) < M - nAct :=
          (Nat.div_lt_iff_lt_mul h2n_pos).mpr (by have hx2 : x.1 < nAct * W + (M - nAct) * (2 * n) := x.2; omega)
        omega⟩
  -- Local offset inside an active blob (when x.1 < nAct * W): loc x = x.1 % W < m + b
  let loc : Fin N → ℕ := fun x => x.1 % W
  -- Color 0 = new base color (inner cliques + non-arc edges); colors 1..K = host colors (c + 1)
  let col : Fin N → Fin N → Fin (K + 1) := fun x y =>
    if hbx : blk x = blk y then
      if hact : x.1 < nAct * W then
        let i : Fin nAct := ⟨x.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hact⟩
        let lx := loc x; let ly := loc y
        if hxA : lx < m then
          if hyA : ly < m then ⟨0, by omega⟩
          else if cArc m b D ⟨lx, hxA⟩ ⟨ly - m, by have := Nat.mod_lt y.1 hW; dsimp only [ly, loc, W] at this ⊢; omega⟩
               then ⟨(sc i).1 + 1, by omega⟩ else ⟨0, by omega⟩
        else
          if hyA : ly < m then
            if cArc m b D ⟨ly, hyA⟩ ⟨lx - m, by have := Nat.mod_lt x.1 hW; dsimp only [lx, loc, W] at this ⊢; omega⟩
            then ⟨(sc i).1 + 1, by omega⟩ else ⟨0, by omega⟩
          else ⟨0, by omega⟩
      else ⟨0, by omega⟩
    else ⟨(host (blk x) (blk y)).1 + 1, by omega⟩
  have hblk_lt_iff : ∀ x : Fin N, (blk x).1 < nAct ↔ x.1 < nAct * W := by
    intro x; dsimp only [blk]; split_ifs with h1
    · exact ⟨fun _ => h1, fun _ => (Nat.div_lt_iff_lt_mul hW).mpr h1⟩
    · dsimp only
      have hge : nAct ≤ nAct + (x.1 - nAct * W) / (2 * n) := Nat.le_add_right _ _
      constructor <;> intro h <;> omega
  have hblk_same_act : ∀ x y : Fin N, blk x = blk y → (x.1 < nAct * W ↔ y.1 < nAct * W) := by
    intro x y hxy; rw [← hblk_lt_iff x, ← hblk_lt_iff y, hxy]
  have hblk_div_eq : ∀ x y : Fin N, blk x = blk y → x.1 < nAct * W → y.1 < nAct * W → x.1 / W = y.1 / W := by
    intro x y hxy hx hy
    have hv := congrArg Fin.val hxy
    dsimp only [blk] at hv; simp only [hx, hy, dite_true] at hv; exact hv
  have hsym_col : IsSymmK N (K + 1) col := by
    intro x y; dsimp only [col]
    by_cases hbx : blk x = blk y
    · simp only [hbx, dite_true]
      by_cases hx : x.1 < nAct * W
      · have hy : y.1 < nAct * W := (hblk_same_act x y hbx).mp hx
        have hd : x.1 / W = y.1 / W := hblk_div_eq x y hbx hx hy
        simp only [hx, hy, dite_true]
        have hi : (⟨x.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hx⟩ : Fin nAct) =
                  ⟨y.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hy⟩ := Fin.ext hd
        by_cases hxA : loc x < m <;> by_cases hyA : loc y < m <;> simp [hxA, hyA, hi]
      · have hy : ¬ y.1 < nAct * W := mt (hblk_same_act x y hbx).mpr hx
        simp only [hx, hy, dite_false]
    · have hbx' : blk y ≠ blk x := fun h => hbx h.symm
      simp only [hbx, hbx', dite_false]
      exact Fin.ext (by simp [hsym (blk x) (blk y)])
  refine ⟨col, hsym_col, fun c => ?_⟩
  by_cases hc0 : c.1 = 0
  · -- CASE 1: COLOR 0 (NO F_n by Color-0 neighborhood size < 2 * n)
    have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
    rw [hc_eq]
    apply no_mono_fanK_of_deg_lt
    intro x
    let R := Finset.univ.filter (fun y : Fin N => y ≠ x ∧ col x y = ⟨0, by omega⟩)
    -- Every Color-0 neighbor y of x MUST lie in the SAME blob blk y = blk x
    have hsame_blk : ∀ y ∈ R, blk y = blk x := by
      intro y hy; rw [Finset.mem_filter] at hy
      by_contra hne
      have hne' : blk x ≠ blk y := fun h => hne h.symm
      have hcy := hy.2.2; dsimp only [col] at hcy; simp only [hne', dite_false] at hcy
      have hv := congrArg Fin.val hcy; dsimp at hv; omega
    by_cases hx : x.1 < nAct * W
    · -- x is in active blob i = x.1 / W (interval [off, off + m + b), where off = i * W)
      let i := x.1 / W
      let off := i * W
      have hi_lt : i < nAct := (Nat.div_lt_iff_lt_mul hW).mpr hx
      have hx_in : off ≤ x.1 ∧ x.1 < off + W := by
        have e := Nat.div_add_mod x.1 W; have hm' := Nat.mod_lt x.1 hW
        rw [Nat.mul_comm] at e; dsimp only [off, i]; omega
      have hy_in_off : ∀ y : Fin N, blk y = blk x → off ≤ y.1 ∧ y.1 < off + W := by
        intro y hy
        have hy_act : y.1 < nAct * W := (hblk_same_act x y hy.symm).mp hx
        have hd : y.1 / W = i := (hblk_div_eq x y hy.symm hx hy_act).symm
        have e := Nat.div_add_mod y.1 W; have hm' := Nat.mod_lt y.1 hW
        rw [hd, Nat.mul_comm] at e; dsimp only [off]; omega
      have hloc_sub : ∀ y : Fin N, off ≤ y.1 → y.1 < off + W → loc y = y.1 - off := by
        intro y h1 h2
        have hq : y.1 / W = i := by
          have h1' : i * W ≤ y.1 := h1
          have h2' : y.1 < (i + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; exact h2
          exact Nat.div_eq_of_lt_le h1' h2'
        have e := Nat.div_add_mod y.1 W; rw [hq, Nat.mul_comm] at e
        dsimp only [loc, off]; omega
      by_cases hxA : loc x < m
      · -- x in A_i: Color-0 neighbors split into (A_i \ {x}) of size ≤ m - 1, and false-arc neighbors in B_i of size ≤ b - (n - 1)
        let R1 := Finset.univ.filter (fun y : Fin N => y ≠ x ∧ off ≤ y.1 ∧ y.1 < off + m)
        let R2 := Finset.univ.filter (fun y : Fin N =>
          ∃ h : off + m ≤ y.1 ∧ y.1 < off + m + b, cArc m b D ⟨loc x, hxA⟩ ⟨y.1 - (off + m), by omega⟩ = false)
        have hsub : R ⊆ R1 ∪ R2 := by
          intro y hy
          have hby := hsame_blk y hy
          have hyo := hy_in_off y hby
          have hyloc := hloc_sub y hyo.1 hyo.2
          rw [Finset.mem_filter] at hy; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hyA : loc y < m
          · left; exact ⟨Finset.mem_univ _, hy.2.1, hyo.1, by omega⟩
          · right
            have hcy := hy.2.2; dsimp only [col] at hcy
            simp only [hby.symm, hx, hxA, hyA, dite_true, dite_false] at hcy
            have hcf : cArc m b D ⟨loc x, hxA⟩ ⟨loc y - m, by have := Nat.mod_lt y.1 hW; omega⟩ = false := by
              by_contra hnt
              have hct : cArc m b D ⟨loc x, hxA⟩ ⟨loc y - m, by have := Nat.mod_lt y.1 hW; omega⟩ = true := by
                cases h : cArc m b D ⟨loc x, hxA⟩ ⟨loc y - m, by have := Nat.mod_lt y.1 hW; omega⟩
                · exact (hnt h).elim
                · rfl
              simp only [hct, ite_true] at hcy
              have hv := congrArg Fin.val hcy; dsimp at hv; omega
            have hfeq : (⟨y.1 - (off + m), by omega⟩ : Fin b) = ⟨loc y - m, by have := Nat.mod_lt y.1 hW; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [← hfeq] at hcf
            exact ⟨Finset.mem_univ _, ⟨by omega, by omega⟩, hcf⟩
        have hR1 : R1.card ≤ m - 1 := by
          let I := Finset.univ.filter (fun y : Fin N => off ≤ y.1 ∧ y.1 < off + m)
          have h1 : R1 ⊆ I.erase x := fun y hy => by
            rw [Finset.mem_erase, Finset.mem_filter]; rw [Finset.mem_filter] at hy; exact ⟨hy.2.1, Finset.mem_univ _, hy.2.2⟩
          have hxm : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in.1, by have := hloc_sub x hx_in.1 hx_in.2; omega⟩
          have h2 : I.card ≤ m := le_trans (card_ico_le (N := N) off (off + m)) (by omega)
          have h3 : (I.erase x).card = I.card - 1 := Finset.card_erase_of_mem hxm
          have h4 : R1.card ≤ (I.erase x).card := Finset.card_le_card h1
          omega
        have hR2 : R2.card ≤ b - (n - 1) :=
          le_trans (card_shift_le (N := N) (off + m) hb_pos (cArc m b D ⟨loc x, hxA⟩) false)
            (cArc_false_A_le hm hb_pos (le_refl D) ⟨loc x, hxA⟩)
        have htot : R.card ≤ R1.card + R2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le R1 R2)
        change R.card < 2 * n; omega
      · -- x in B_i: Color-0 neighbors split into (B_i \ {x}) of size ≤ b - 1, and false-arc neighbors in A_i of size ≤ m - (m + b - 2*n)
        let R1 := Finset.univ.filter (fun y : Fin N => y ≠ x ∧ off + m ≤ y.1 ∧ y.1 < off + m + b)
        let R2 := Finset.univ.filter (fun y : Fin N =>
          ∃ h : off ≤ y.1 ∧ y.1 < off + m,
            cArc m b D ⟨y.1 - off, by omega⟩ ⟨loc x - m, by have := Nat.mod_lt x.1 hW; dsimp only [loc, W] at this ⊢; omega⟩ = false)
        have hsub : R ⊆ R1 ∪ R2 := by
          intro y hy
          have hby := hsame_blk y hy
          have hyo := hy_in_off y hby
          have hyloc := hloc_sub y hyo.1 hyo.2
          rw [Finset.mem_filter] at hy; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hyA : loc y < m
          · right
            have hcy := hy.2.2; dsimp only [col] at hcy
            simp only [hby.symm, hx, hxA, hyA, dite_true, dite_false] at hcy
            have hcf : cArc m b D ⟨loc y, hyA⟩ ⟨loc x - m, by have := Nat.mod_lt x.1 hW; dsimp only [loc, W] at this ⊢; omega⟩ = false := by
              by_contra hnt
              have hct : cArc m b D ⟨loc y, hyA⟩ ⟨loc x - m, by have := Nat.mod_lt x.1 hW; dsimp only [loc, W] at this ⊢; omega⟩ = true := by
                cases h : cArc m b D ⟨loc y, hyA⟩ ⟨loc x - m, by have := Nat.mod_lt x.1 hW; dsimp only [loc, W] at this ⊢; omega⟩
                · exact (hnt h).elim
                · rfl
              simp only [hct, ite_true] at hcy
              have hv := congrArg Fin.val hcy; dsimp at hv; omega
            have hfeq : (⟨y.1 - off, by omega⟩ : Fin m) = ⟨loc y, hyA⟩ := Fin.ext (by dsimp; omega)
            rw [← hfeq] at hcf
            exact ⟨Finset.mem_univ _, ⟨hyo.1, by omega⟩, hcf⟩
          · left; exact ⟨Finset.mem_univ _, hy.2.1, by omega, by omega⟩
        have hR1 : R1.card ≤ b - 1 := by
          let I := Finset.univ.filter (fun y : Fin N => off + m ≤ y.1 ∧ y.1 < off + m + b)
          have h1 : R1 ⊆ I.erase x := fun y hy => by
            rw [Finset.mem_erase, Finset.mem_filter]; rw [Finset.mem_filter] at hy; exact ⟨hy.2.1, Finset.mem_univ _, hy.2.2⟩
          have hxm : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hloc_sub x hx_in.1 hx_in.2; omega, by have := hx_in.2; dsimp only [W] at this; omega⟩
          have h2 : I.card ≤ b := le_trans (card_ico_le (N := N) (off + m) (off + m + b)) (by omega)
          have h3 : (I.erase x).card = I.card - 1 := Finset.card_erase_of_mem hxm
          have h4 : R1.card ≤ (I.erase x).card := Finset.card_le_card h1
          omega
        have hR2 : R2.card ≤ m - (m + b - 2 * n) :=
          le_trans (card_shift_le (N := N) off hm (fun u => cArc m b D u ⟨loc x - m, by have := Nat.mod_lt x.1 hW; dsimp only [loc, W] at this ⊢; omega⟩) false)
            (cArc_false_B_le hm hb_pos hquad ⟨loc x - m, by have := Nat.mod_lt x.1 hW; dsimp only [loc, W] at this ⊢; omega⟩)
        have hb_le2n : b ≤ 2 * n := by
          by_contra hgt; push Not at hgt
          have h1 : m + 1 ≤ m + b - 2 * n := by omega
          have h2 : (2 * n + 1) * (m + 1) ≤ b * (m + b - 2 * n) := Nat.mul_le_mul (by omega) h1
          nlinarith
        have htot : R.card ≤ R1.card + R2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le R1 R2)
        change R.card < 2 * n; omega
    · -- x is in a pure Color-0 blob of size 2*n: R ⊆ (that blob) \ {x} has size ≤ 2*n - 1 < 2*n
      let q := (x.1 - nAct * W) / (2 * n)
      let off := nAct * W + q * (2 * n)
      have hx_in : off ≤ x.1 ∧ x.1 < off + 2 * n := by
        have e := Nat.div_add_mod (x.1 - nAct * W) (2 * n)
        have hm' := Nat.mod_lt (x.1 - nAct * W) h2n_pos
        rw [Nat.mul_comm] at e; dsimp only [off, q]; omega
      let I := Finset.univ.filter (fun y : Fin N => off ≤ y.1 ∧ y.1 < off + 2 * n)
      have hsub : R ⊆ I.erase x := by
        intro y hy
        have hby := hsame_blk y hy
        rw [Finset.mem_filter] at hy; rw [Finset.mem_erase, Finset.mem_filter]
        have hny : ¬ y.1 < nAct * W := mt (hblk_same_act x y hby.symm).mpr hx
        have hv := congrArg Fin.val hby; dsimp only [blk] at hv; simp only [hx, hny, dite_false] at hv
        have hqy : (y.1 - nAct * W) / (2 * n) = q := by dsimp only [q]; omega
        have e := Nat.div_add_mod (y.1 - nAct * W) (2 * n)
        have hm' := Nat.mod_lt (y.1 - nAct * W) h2n_pos
        rw [hqy, Nat.mul_comm] at e
        have hyle : nAct * W ≤ y.1 := by omega
        exact ⟨hy.2.1, Finset.mem_univ _, by dsimp only [off]; omega, by dsimp only [off]; omega⟩
      have hxm : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in⟩
      have h2 : I.card ≤ 2 * n := le_trans (card_ico_le (N := N) off (off + 2 * n)) (by omega)
      have h3 : (I.erase x).card = I.card - 1 := Finset.card_erase_of_mem hxm
      have h4 : R.card ≤ (I.erase x).card := Finset.card_le_card hsub
      change R.card < 2 * n; omega
  · -- CASE 2: HOST COLOR c = c_h + 1 (1 ≤ c.1 ≤ K): no F_n by explicit vertex cover U of size < n
    let ch : Fin K := ⟨c.1 - 1, by omega⟩
    have hc_eq : c = ⟨ch.1 + 1, by omega⟩ := Fin.ext (by dsimp [ch]; omega)
    apply no_mono_fanK_of_vertex_cover
    intro hub
    -- Key fact: if col u v = c and blk u = blk v, then u.1 < nAct * W, sc(blk u) = ch, and one of u, v is in A_{blk u}
    have hsame_edge : ∀ u v : Fin N, blk u = blk v → col u v = c →
        ∃ hu : u.1 < nAct * W,
          sc ⟨u.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hu⟩ = ch ∧ (loc u < m ∨ loc v < m) := by
      intro u v huv hcuv
      dsimp only [col] at hcuv; simp only [huv, dite_true] at hcuv
      by_cases hu : u.1 < nAct * W
      · simp only [hu, dite_true] at hcuv
        by_cases huA : loc u < m
        · simp only [huA, dite_true] at hcuv
          by_cases hvA : loc v < m
          · simp only [hvA, dite_true] at hcuv; rw [hc_eq] at hcuv; have := congrArg Fin.val hcuv; dsimp at this; omega
          · simp only [hvA, dite_false] at hcuv
            split_ifs at hcuv with harc
            · rw [hc_eq] at hcuv; exact ⟨hu, Fin.ext (by have := congrArg Fin.val hcuv; dsimp at this; omega), Or.inl huA⟩
            · rw [hc_eq] at hcuv; have := congrArg Fin.val hcuv; dsimp at this; omega
        · simp only [huA, dite_false] at hcuv
          by_cases hvA : loc v < m
          · simp only [hvA, dite_true] at hcuv
            split_ifs at hcuv with harc
            · rw [hc_eq] at hcuv; exact ⟨hu, Fin.ext (by have := congrArg Fin.val hcuv; dsimp at this; omega), Or.inr hvA⟩
            · rw [hc_eq] at hcuv; have := congrArg Fin.val hcuv; dsimp at this; omega
          · simp only [hvA, dite_false] at hcuv; rw [hc_eq] at hcuv; have := congrArg Fin.val hcuv; dsimp at this; omega
      · simp only [hu, dite_false] at hcuv; rw [hc_eq] at hcuv; have := congrArg Fin.val hcuv; dsimp at this; omega
    -- Helper: if col u v = c and blk u ≠ blk v, then host (blk u) (blk v) = ch
    have hdiff_edge : ∀ u v : Fin N, blk u ≠ blk v → col u v = c → host (blk u) (blk v) = ch := by
      intro u v hne hcuv; dsimp only [col] at hcuv; simp only [hne, dite_false] at hcuv
      rw [hc_eq] at hcuv; exact Fin.ext (by have := congrArg Fin.val hcuv; dsimp at this; omega)
    -- Now split on whether hub is in an active blob with sc(blk hub) = ch
    by_cases hhub_own : ∃ hact : hub.1 < nAct * W, sc ⟨hub.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hact⟩ = ch
    · -- SUBCASE 2a: hub has OWN color ch
      -- Then U = {y ∈ B_{blk hub} : y ≠ hub ∧ col hub y = c} is a vertex cover of G_c[N_c(hub)] of size ≤ n - 1 < n
      rcases hhub_own with ⟨hhact, hsc_eq⟩
      let i := hub.1 / W
      let off := i * W
      let U := Finset.univ.filter (fun y : Fin N => blk y = blk hub ∧ y ≠ hub ∧ col hub y = c)
      refine ⟨U, ?_, ?_⟩
      · -- Bound U.card ≤ n - 1 < n
        have hh_in : off ≤ hub.1 ∧ hub.1 < off + W := by
          have e := Nat.div_add_mod hub.1 W; have hm' := Nat.mod_lt hub.1 hW
          rw [Nat.mul_comm] at e; dsimp only [off, i]; omega
        have hy_in_off : ∀ y : Fin N, blk y = blk hub → off ≤ y.1 ∧ y.1 < off + W := by
          intro y hy
          have hy_act : y.1 < nAct * W := (hblk_same_act hub y hy.symm).mp hhact
          have hd : y.1 / W = i := (hblk_div_eq hub y hy.symm hhact hy_act).symm
          have e := Nat.div_add_mod y.1 W; have hm' := Nat.mod_lt y.1 hW
          rw [hd, Nat.mul_comm] at e; dsimp only [off]; omega
        have hloc_sub : ∀ y : Fin N, off ≤ y.1 → y.1 < off + W → loc y = y.1 - off := by
          intro y h1 h2
          have hq : y.1 / W = i := Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul, Nat.one_mul]; exact h2)
          have e := Nat.div_add_mod y.1 W; rw [hq, Nat.mul_comm] at e; dsimp only [loc, off]; omega
        by_cases hhA : loc hub < m
        · -- hub ∈ A_i: U ⊆ {y ∈ B_i : cArc (loc hub) (y - off - m) = true}, card ≤ n - 1
          let U2 := Finset.univ.filter (fun y : Fin N =>
            ∃ h : off + m ≤ y.1 ∧ y.1 < off + m + b, cArc m b D ⟨loc hub, hhA⟩ ⟨y.1 - (off + m), by omega⟩ = true)
          have hsub : U ⊆ U2 := by
            intro y hy; rw [Finset.mem_filter] at hy ⊢
            have hyo := hy_in_off y hy.2.1; have hyloc := hloc_sub y hyo.1 hyo.2
            have hcy := hy.2.2.2; dsimp only [col] at hcy
            simp only [hy.2.1.symm, hhact, hhA, dite_true] at hcy
            by_cases hyA : loc y < m
            · simp only [hyA, dite_true] at hcy; rw [hc_eq] at hcy; have := congrArg Fin.val hcy; dsimp at this; omega
            · simp only [hyA, dite_false] at hcy
              have hct : cArc m b D ⟨loc hub, hhA⟩ ⟨loc y - m, by have := Nat.mod_lt y.1 hW; omega⟩ = true := by
                split_ifs at hcy with ht
                · exact ht
                · rw [hc_eq] at hcy; have := congrArg Fin.val hcy; dsimp at this; omega
              have hfeq : (⟨y.1 - (off + m), by omega⟩ : Fin b) = ⟨loc y - m, by have := Nat.mod_lt y.1 hW; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [← hfeq] at hct
              exact ⟨Finset.mem_univ _, ⟨by omega, by omega⟩, hct⟩
          have hU2 : U2.card ≤ n - 1 :=
            le_trans (card_shift_le (N := N) (off + m) hb_pos (cArc m b D ⟨loc hub, hhA⟩) true)
              (cArc_true_A_le hm hb_pos (le_refl D) ⟨loc hub, hhA⟩)
          have := Finset.card_le_card hsub; omega
        · -- hub ∈ B_i: every color-c neighbor in B_i lies in A_i (size ≤ m < n)
          have hsub : U ⊆ Finset.univ.filter (fun y : Fin N => off ≤ y.1 ∧ y.1 < off + m) := by
            intro y hy; rw [Finset.mem_filter] at hy ⊢
            have hyo := hy_in_off y hy.2.1; have hyloc := hloc_sub y hyo.1 hyo.2
            obtain ⟨_, _, hor⟩ := hsame_edge hub y hy.2.1.symm hy.2.2.2
            have hyA : loc y < m := hor.resolve_left hhA
            exact ⟨Finset.mem_univ _, hyo.1, by omega⟩
          have h1 := le_trans (Finset.card_le_card hsub) (card_ico_le (N := N) off (off + m))
          have hm_lt : m < n := by nlinarith
          omega
      · -- Proof that U covers every color-c edge (u, v) inside N_c(hub):
        intro u v hu hv _ hhu hhv huv
        by_cases hbu : blk u = blk hub
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hu, hhu⟩
        · by_cases hbv : blk v = blk hub
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv, hv, hhv⟩
          · -- Neither u nor v is in blk hub:
            exfalso
            by_cases hbuv : blk u = blk v
            · -- Both in the same neighbor blob j != blk hub, with sc j = ch, contradicting hown_indep
              obtain ⟨huact, hsc_u, _⟩ := hsame_edge u v hbuv huv
              have hhost : host (blk hub) (blk u) = ch := hdiff_edge hub u (fun h => hbu h.symm) hhu
              let i_hub : Fin nAct := ⟨hub.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hhact⟩
              let j_u : Fin nAct := ⟨u.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr huact⟩
              have hij : i_hub ≠ j_u := fun heq => hbu (by
                have hv' := congrArg Fin.val heq; dsimp [i_hub, j_u] at hv'
                apply Fin.ext; dsimp only [blk]; simp only [hhact, huact, dite_true]; exact hv'.symm)
              have hbh : blk hub = ⟨i_hub.1, lt_of_lt_of_le i_hub.2 hnAct⟩ := by
                apply Fin.ext; dsimp only [blk, i_hub]; simp only [hhact, dite_true]
              have hbu' : blk u = ⟨j_u.1, lt_of_lt_of_le j_u.2 hnAct⟩ := by
                apply Fin.ext; dsimp only [blk, j_u]; simp only [huact, dite_true]
              rw [hbh, hbu'] at hhost
              exact hown_indep i_hub j_u hij (hsc_eq.trans hsc_u.symm) (by rw [hsc_eq]; exact hhost)
            · -- Distinct neighbor blobs blk u ≠ blk v: forms a color-ch triangle in host
              have h1 := hdiff_edge hub u (fun h => hbu h.symm) hhu
              have h2 := hdiff_edge u v hbuv huv
              have h3 := hdiff_edge hub v (fun h => hbv h.symm) hhv
              exact htf (blk hub) (blk u) (blk v) (fun h => hbu h.symm) hbuv (fun h => hbv h.symm)
                ⟨h1.trans h2.symm, h2.trans h3.symm⟩
    · -- SUBCASE 2b: hub does NOT have self-color ch
      -- Every color-c edge (u, v) inside N_c(hub) MUST have blk u = blk v = j (an active neighbor with sc j = ch)
      -- AND at least one of u, v lies in A_j (size m)
      -- So U = union over the ≤ Kmax such blobs j of A_j has size ≤ Kmax * m < n
      let J := Finset.univ.filter (fun j : Fin nAct =>
        j.1 ≠ (blk hub).1 ∧ host (blk hub) ⟨j.1, lt_of_lt_of_le j.2 hnAct⟩ = ch ∧ sc j = ch)
      let Aset : Fin nAct → Finset (Fin N) := fun j =>
        Finset.univ.filter (fun y : Fin N => j.1 * W ≤ y.1 ∧ y.1 < j.1 * W + m)
      let U := J.biUnion Aset
      refine ⟨U, ?_, ?_⟩
      · have hJcard : J.card ≤ Kmax := hcross_le (blk hub) ch (fun hlt => by
          intro hsc; apply hhub_own
          have hhact : hub.1 < nAct * W := (hblk_lt_iff hub).mp hlt
          refine ⟨hhact, ?_⟩
          have heq : (⟨hub.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr hhact⟩ : Fin nAct) = ⟨(blk hub).1, hlt⟩ := by
            apply Fin.ext; dsimp only [blk]; simp only [hhact, dite_true]
          rw [heq]; exact hsc)
        have hAcard : ∀ j : Fin nAct, (Aset j).card ≤ m := fun j =>
          le_trans (card_ico_le (N := N) (j.1 * W) (j.1 * W + m)) (by omega)
        have h1 : U.card ≤ ∑ j ∈ J, (Aset j).card := Finset.card_biUnion_le
        have h2 : ∑ j ∈ J, (Aset j).card ≤ ∑ _j ∈ J, m := Finset.sum_le_sum (fun j _ => hAcard j)
        rw [Finset.sum_const, smul_eq_mul] at h2
        have h3 : J.card * m ≤ Kmax * m := Nat.mul_le_mul_right m hJcard
        omega
      · intro u v _ _ _ hhu hhv huv
        -- First show blk u ≠ blk hub and blk v ≠ blk hub
        have hbu : blk u ≠ blk hub := by
          intro heq
          obtain ⟨hhact, hsc, _⟩ := hsame_edge hub u heq.symm hhu
          exact hhub_own ⟨hhact, hsc⟩
        have hbv : blk v ≠ blk hub := by
          intro heq
          obtain ⟨hhact, hsc, _⟩ := hsame_edge hub v heq.symm hhv
          exact hhub_own ⟨hhact, hsc⟩
        -- Next show blk u = blk v (otherwise triangle in host)
        have hbuv : blk u = blk v := by
          by_contra hne
          have h1 := hdiff_edge hub u (fun h => hbu h.symm) hhu
          have h2 := hdiff_edge u v hne huv
          have h3 := hdiff_edge hub v (fun h => hbv h.symm) hhv
          exact htf (blk hub) (blk u) (blk v) (fun h => hbu h.symm) hne (fun h => hbv h.symm)
            ⟨h1.trans h2.symm, h2.trans h3.symm⟩
        obtain ⟨huact, hsc_u, hor⟩ := hsame_edge u v hbuv huv
        let ju : Fin nAct := ⟨u.1 / W, (Nat.div_lt_iff_lt_mul hW).mpr huact⟩
        have hju_mem : ju ∈ J := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_, hsc_u⟩
          · intro heq; apply hbu; apply Fin.ext; dsimp only [blk, ju] at heq ⊢; simp only [huact, dite_true]; exact heq
          · have h1 := hdiff_edge hub u (fun h => hbu h.symm) hhu
            have h2 : blk u = ⟨ju.1, lt_of_lt_of_le ju.2 hnAct⟩ := by
              apply Fin.ext; dsimp only [blk, ju]; simp only [huact, dite_true]
            rw [h2] at h1; exact h1
        have hvact : v.1 < nAct * W := (hblk_same_act u v hbuv).mp huact
        have hdv : v.1 / W = ju.1 := (hblk_div_eq u v hbuv huact hvact).symm
        rcases hor with huA | hvA
        · left; rw [Finset.mem_biUnion]; refine ⟨ju, hju_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have e := Nat.div_add_mod u.1 W; rw [Nat.mul_comm] at e; dsimp only [ju, loc] at huA ⊢; omega
        · right; rw [Finset.mem_biUnion]; refine ⟨ju, hju_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have e := Nat.div_add_mod v.1 W; rw [hdv, Nat.mul_comm] at e; dsimp only [loc] at hvA; omega

/-! ## Concrete Hosts: `F_16^*` (15 Blobs, `K=3`) & Chung `K_50` (50 Blobs, `K=4`) -/

def ggCoset (x : Fin 16) : Fin 3 :=
  match x.1 with
  | 1 | 8 | 12 | 10 | 15 => 0
  | 2 | 3 | 11 | 7  | 13 => 1
  | 4 | 6 | 5  | 14 | 9  => 2
  | _ => 0

/-- Full 16-vertex Greenwood–Gleason 3-color triangle-free coloring of `K_16`. -/
def gg16 (a b : Fin 16) : Fin 3 :=
  ggCoset ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 4) a.2 b.2⟩

lemma gg16_symm : IsSymmK 16 3 gg16 := by unfold IsSymmK; decide
lemma gg16_triFree : IsTriFreeK 16 3 gg16 := by unfold IsTriFreeK; decide

/-- 15-vertex `F_16^*` host (`a ↦ a + 1`) with self-color `gg15_sc a = ggCoset (a + 1)`. -/
def gg15 (a b : Fin 15) : Fin 3 :=
  gg16 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩

def gg15_sc (a : Fin 15) : Fin 3 :=
  ggCoset ⟨a.1 + 1, by omega⟩

lemma gg15_symm : IsSymmK 15 3 gg15 := by unfold IsSymmK; decide
lemma gg15_triFree : IsTriFreeK 15 3 gg15 := by unfold IsTriFreeK; decide
lemma gg15_own_indep : ∀ i j : Fin 15, i ≠ j → gg15_sc i = gg15_sc j → gg15 i j ≠ gg15_sc i := by decide
lemma gg15_cross_le : ∀ (h : Fin 15) (c : Fin 3),
    (∀ hi : h.1 < 15, gg15_sc ⟨h.1, hi⟩ ≠ c) →
    (Finset.univ.filter (fun j : Fin 15 => j.1 ≠ h.1 ∧ gg15 h j = c ∧ gg15_sc j = c)).card ≤ 2 := by decide

/-- **4-Color Fan Ramsey, `∀ n ≥ 5`, both even and odd `n`.**
    `R_4(F_n, F_n, F_n, F_n) ≥ 15 * (⌊(n-1)/2⌋ + ⌊(3n + √(17n²) - 4)/4⌋) + 1 ≈ (75 + 15√17)/4 * n ≈ 34.21165 n`. -/
theorem fan_ramsey_4color_sqrt17 (n : ℕ) (hn : 5 ≤ n) :
    let m := (n - 1) / 2
    let b := (3 * n + Nat.sqrt (17 * n * n) - 4) / 4
    ∃ col : Fin (15 * (m + b)) → Fin (15 * (m + b)) → Fin 4,
      IsSymmK _ 4 col ∧ ∀ c : Fin 4, ¬ HasMonoFanK _ 4 col c n := by
  intro m b
  let r := Nat.sqrt (17 * n * n)
  have hr_le : r * r ≤ 17 * n * n := Nat.sqrt_le _
  have hr_gt : 17 * n * n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hr_lo : 4 * n ≤ r := by nlinarith
  have hr_hi : r < 5 * n := by nlinarith
  have hm_pos : 0 < m := by omega
  have hb_ge : n - 1 ≤ b := by omega
  have hsum_hi : m + b ≤ 3 * n - 1 := by omega
  have hKm : 2 * m < n := by omega
  -- Prove the single quadratic inequality b * (m + b - 2*n) ≤ m * (n - 1) via ℤ
  have hquad : b * (m + b - 2 * n) ≤ m * (n - 1) := by
    by_cases hmb : m + b ≤ 2 * n
    · rw [Nat.sub_eq_zero_of_le hmb, Nat.mul_zero]; exact Nat.zero_le _
    · have h2n_le : 2 * n ≤ m + b := by omega
      -- Multiply by 16 to clear /4 and /2:
      have h16 : 16 * (b * (m + b - 2 * n)) ≤ 16 * (m * (n - 1)) := by
        zify [h2n_le, show 1 ≤ n by omega]
        have hzb_le : 4 * (b : ℤ) ≤ 3 * n + r - 4 := by omega
        have hzb_ge : 3 * (n : ℤ) + r - 7 ≤ 4 * b := by omega
        have hzm_le : 2 * (m : ℤ) ≤ n - 1 := by omega
        have hzm_ge : (n : ℤ) - 2 ≤ 2 * m := by omega
        have hzr_le : (r : ℤ) * r ≤ 17 * n * n := by exact_mod_cast hr_le
        have hzr_lo : 4 * (n : ℤ) ≤ r := by exact_mod_cast hr_lo
        -- Key algebraic bound: let u = 4*b ≤ 3n + r - 4, v = 2*m ∈ {n-2, n-1}.
        -- 16*b*(m+b-2n) = u*(u + 2v - 8n) and 16*m*(n-1) = 8*v*(n-1)
        -- Check RHS - LHS = 8*v*(n-1) - u*(u + 2v - 8n)
        -- Since u + 2v - 8n ≥ 0 (from 2n ≤ m+b) and u ≤ 3n + r - 4:
        --   u*(u + 2v - 8n) ≤ (3n + r - 4)*(3n + r - 4 + 2v - 8n) = (3n + r - 4)*(r - 5n + 2v - 4).
        -- Also check sign of u + 2v - 8n = 4*(m+b-2n) ≥ 0
        have hu_pos : 0 ≤ 4 * (b : ℤ) := by omega
        have hterm_nn : 0 ≤ 4 * (b : ℤ) + 4 * m - 8 * n := by omega
        have hstep1 : (4 * (b : ℤ)) * (4 * b + 4 * m - 8 * n) ≤ (3 * n + r - 4) * (3 * n + r - 4 + 4 * m - 8 * n) := by
          nlinarith
        -- Now prove (3n + r - 4)*(r - 5n + 4m - 4) ≤ 16*m*(n-1) for both 2m = n-1 and 2m = n-2
        have hpar : 2 * (m : ℤ) = n - 1 ∨ 2 * (m : ℤ) = n - 2 := by omega
        rcases hpar with hm1 | hm2
        · have hid : 16 * ((m : ℤ) * (n - 1)) - (3 * n + r - 4) * (3 * n + r - 4 + 4 * m - 8 * n) =
              17 * (n : ℤ) * n - r * r + 10 * r - 10 * n - 16 := by
            linear_combination (8 * (n : ℤ) - 8 - 2 * (3 * n + r - 4)) * hm1
          linarith
        · have hid : 16 * ((m : ℤ) * (n - 1)) - (3 * n + r - 4) * (3 * n + r - 4 + 4 * m - 8 * n) =
              17 * (n : ℤ) * n - r * r + 12 * r - 12 * n - 16 := by
            linear_combination (8 * (n : ℤ) - 8 - 2 * (3 * n + r - 4)) * hm2
          linarith
      omega
  obtain ⟨col, hsym, hnf⟩ := fan_ramsey_tf_circular_blowup 15 15 3 2 n m b (le_refl 15) (by omega) hm_pos hb_ge
    hsum_hi hquad (by omega) hKm gg15 gg15_symm gg15_triFree gg15_sc gg15_own_indep gg15_cross_le
  have hN : 15 * (m + b) + (15 - 15) * (2 * n) = 15 * (m + b) := by omega
  refine ⟨fun u v => col ⟨u.1, by omega⟩ ⟨v.1, by omega⟩, fun u v => hsym _ _, fun c ⟨f, hf, hc⟩ => hnf c ?_⟩
  exact ⟨fun i => ⟨(f i).1, by omega⟩, fun x y hxy => hf (Fin.ext (by simpa using congrArg Fin.val hxy)), hc⟩

/-! ## Chung's Exact 50-Vertex 4-Color Triangle-Free `K_50` & 5-Color Fan Ramsey `R_5(F_n) ≥ 104.1506 n` -/

/-- 28-orbit table for Chung's 4-color triangle-free `K_50` (found via `F_16`-equivariant SAT). -/
def chungOcol (o : Fin 28) : Fin 4 :=
  match o.1 with
  | 0 => 2  | 1 => 3  | 2 => 1  | 3 => 1  | 4 => 3  | 5 => 0  | 6 => 0
  | 7 => 3  | 8 => 2  | 9 => 2  | 10 => 3 | 11 => 0 | 12 => 1 | 13 => 1
  | 14 => 3 | 15 => 2 | 16 => 0 | 17 => 0 | 18 => 3 | 19 => 1 | 20 => 2
  | 21 => 0 | 22 => 2 | 23 => 1 | 24 => 0 | 25 => 2 | 26 => 1 | _ => 3

def chungOrbRaw (a b : Fin 50) : Fin 28 :=
  let x := min a.1 b.1
  let y := max a.1 b.1
  if hy : y < 48 then
    let ga := x / 16; let ia := x % 16
    let gb := y / 16; let ib := y % 16
    let cs := (ggCoset ⟨ia ^^^ ib, Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))⟩).1
    if ga = gb then ⟨3 * ga + cs, by omega⟩
    else if ga = 0 ∧ gb = 1 then if ia = ib then ⟨12, by omega⟩ else ⟨9 + cs, by omega⟩
    else if ga = 1 ∧ gb = 2 then if ia = ib then ⟨16, by omega⟩ else ⟨13 + cs, by omega⟩
    else if ia = ib then ⟨20, by omega⟩ else ⟨17 + cs, by omega⟩
  else if hx : x < 48 then
    let ga := x / 16
    have hga : ga < 3 := by dsimp [ga]; omega
    if y = 48 then ⟨21 + ga, by omega⟩ else ⟨24 + ga, by omega⟩
  else ⟨27, by omega⟩

def chung50Raw (a b : Fin 50) : Fin 4 := chungOcol (chungOrbRaw a b)

/-- `F_16` translation symmetry on the 3 copies of `K_16` inside Chung `K_50` (fixing 48, 49). -/
def shift50 (d : Fin 16) (a : Fin 50) : Fin 50 :=
  if h : a.1 < 48 then ⟨(a.1 / 16) * 16 + ((a.1 % 16) ^^^ d.1), by
    have h1 : (a.1 % 16) ^^^ d.1 < 16 := Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt a.1 (by omega)) d.2
    have hdiv : a.1 / 16 < 3 := by omega
    omega⟩
  else a

lemma chung50Raw_symm : IsSymmK 50 4 chung50Raw := by
  intro a b; unfold chung50Raw chungOrbRaw; simp [Nat.min_comm, Nat.max_comm]

lemma chung50Raw_shift : ∀ (d : Fin 16) (a b : Fin 50),
    chung50Raw (shift50 d a) (shift50 d b) = chung50Raw a b := by
  -- Proof via algebraic XOR invariance (a % 16 ^^^ d) ^^^ (b % 16 ^^^ d) = a % 16 ^^^ b % 16
  intro d a b
  have hdiv_mod : ∀ x : Fin 50, x.1 < 48 →
      (shift50 d x).1 < 48 ∧ (shift50 d x).1 / 16 = x.1 / 16 ∧ (shift50 d x).1 % 16 = (x.1 % 16) ^^^ d.1 := by
    intro x hx
    have hxor : (x.1 % 16) ^^^ d.1 < 16 := Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt x.1 (by omega)) d.2
    have hdiv : x.1 / 16 < 3 := by omega
    unfold shift50; simp only [hx, dite_true]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxor, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxor]
  have hxor_cancel : ∀ p q r : ℕ, (p ^^^ r) ^^^ (q ^^^ r) = p ^^^ q := by
    intro p q r; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]; cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl
  have hxor_inj : ∀ p q r : ℕ, (p ^^^ r = q ^^^ r) ↔ p = q := by
    intro p q r; constructor
    · intro h; have := congrArg (· ^^^ r) h; simpa [hxor_cancel] using this
    · intro h; rw [h]
  -- WLOG assume a.1 ≤ b.1 by symmetry
  suffices hle : ∀ u v : Fin 50, u.1 ≤ v.1 → chung50Raw (shift50 d u) (shift50 d v) = chung50Raw u v by
    rcases le_total a.1 b.1 with h | h
    · exact hle a b h
    · rw [chung50Raw_symm, hle b a h, chung50Raw_symm]
  intro u v huv
  by_cases hv : v.1 < 48
  · have hu : u.1 < 48 := by omega
    obtain ⟨hu1, hu2, hu3⟩ := hdiv_mod u hu
    obtain ⟨hv1, hv2, hv3⟩ := hdiv_mod v hv
    have hmin_max : ∀ p q : Fin 50, p.1 < 48 → q.1 < 48 →
        (p.1 / 16 < q.1 / 16 → (shift50 d p).1 ≤ (shift50 d q).1) := by
      intro p q hp hq hlt
      obtain ⟨_, hp2, _⟩ := hdiv_mod p hp; obtain ⟨_, hq2, _⟩ := hdiv_mod q hq; omega
    -- Simply compare chungOrbRaw using symmetry of min/max
    -- Even easier: if u/16 = v/16, both sides reduce to 3*(u/16) + cs(u%16 ^^^ v%16);
    -- if u/16 < v/16, shift50 preserves order (shift50 d u).1 < (shift50 d v).1
    by_cases hsame : u.1 / 16 = v.1 / 16
    · have h1 : (shift50 d u).1 / 16 = (shift50 d v).1 / 16 := by omega
      unfold chung50Raw chungOrbRaw
      have hmax1 : max (shift50 d u).1 (shift50 d v).1 < 48 := by omega
      have hmax2 : max u.1 v.1 < 48 := by omega
      simp only [hmax1, hmax2, dite_true]
      -- min/max have same /16 and XOR is symmetric
      rcases le_total (shift50 d u).1 (shift50 d v).1 with hle' | hle'
      · have hmn1 : min (shift50 d u).1 (shift50 d v).1 = (shift50 d u).1 := Nat.min_eq_left hle'
        have hmx1 : max (shift50 d u).1 (shift50 d v).1 = (shift50 d v).1 := Nat.max_eq_right hle'
        have hmn2 : min u.1 v.1 = u.1 := Nat.min_eq_left huv
        have hmx2 : max u.1 v.1 = v.1 := Nat.max_eq_right huv
        simp only [hmn1, hmx1, hmn2, hmx2, hu2, hv2, hu3, hv3, hsame, ite_true, hxor_cancel]
      · have hmn1 : min (shift50 d u).1 (shift50 d v).1 = (shift50 d v).1 := Nat.min_eq_right hle'
        have hmx1 : max (shift50 d u).1 (shift50 d v).1 = (shift50 d u).1 := Nat.max_eq_left hle'
        have hmn2 : min u.1 v.1 = u.1 := Nat.min_eq_left huv
        have hmx2 : max u.1 v.1 = v.1 := Nat.max_eq_right huv
        have hcomm : v.1 % 16 ^^^ u.1 % 16 = u.1 % 16 ^^^ v.1 % 16 := Nat.xor_comm _ _
        simp only [hmn1, hmx1, hmn2, hmx2, hu2, hv2, hu3, hv3, hsame, ite_true, hxor_cancel, hcomm]
    · have hlt_g : u.1 / 16 < v.1 / 16 := by omega
      have hle' : (shift50 d u).1 ≤ (shift50 d v).1 := hmin_max u v hu hv hlt_g
      have hmn1 : min (shift50 d u).1 (shift50 d v).1 = (shift50 d u).1 := Nat.min_eq_left hle'
      have hmx1 : max (shift50 d u).1 (shift50 d v).1 = (shift50 d v).1 := Nat.max_eq_right hle'
      have hmn2 : min u.1 v.1 = u.1 := Nat.min_eq_left huv
      have hmx2 : max u.1 v.1 = v.1 := Nat.max_eq_right huv
      unfold chung50Raw chungOrbRaw
      simp only [hmn1, hmx1, hmn2, hmx2, hu1, hv1, hu, hv, dite_true, hu2, hv2, hu3, hv3, hsame, ite_false,
        hxor_cancel, hxor_inj]
  · -- v ≥ 48: shift50 d v = v
    have hsv : shift50 d v = v := by unfold shift50; simp only [hv, dite_false]
    by_cases hu : u.1 < 48
    · obtain ⟨hu1, hu2, _⟩ := hdiv_mod u hu
      have hle' : (shift50 d u).1 ≤ v.1 := by omega
      have hmn1 : min (shift50 d u).1 v.1 = (shift50 d u).1 := Nat.min_eq_left hle'
      have hmx1 : max (shift50 d u).1 v.1 = v.1 := Nat.max_eq_right hle'
      have hmn2 : min u.1 v.1 = u.1 := Nat.min_eq_left huv
      have hmx2 : max u.1 v.1 = v.1 := Nat.max_eq_right huv
      unfold chung50Raw chungOrbRaw
      rw [hsv]
      simp only [hmn1, hmx1, hmn2, hmx2, hv, hu1, hu, dite_false, dite_true, hu2]
    · have hsu : shift50 d u = u := by unfold shift50; simp only [hu, dite_false]
      rw [hsu, hsv]

lemma shift50_inj (d : Fin 16) : Function.Injective (shift50 d) := by
  intro a b hab
  have h1 : ∀ x : Fin 50, shift50 d (shift50 d x) = x := by
    intro x; unfold shift50
    by_cases hx : x.1 < 48
    · simp only [hx, dite_true]
      have hxor : (x.1 % 16) ^^^ d.1 < 16 := Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt x.1 (by omega)) d.2
      have hdiv : x.1 / 16 < 3 := by omega
      have hlt : (x.1 / 16) * 16 + (x.1 % 16 ^^^ d.1) < 48 := by omega
      simp only [hlt, dite_true]
      have hd : ((x.1 / 16) * 16 + (x.1 % 16 ^^^ d.1)) / 16 = x.1 / 16 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxor, Nat.add_zero]
      have hm : ((x.1 / 16) * 16 + (x.1 % 16 ^^^ d.1)) % 16 = x.1 % 16 ^^^ d.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxor]
      have hcancel : (x.1 % 16 ^^^ d.1) ^^^ d.1 = x.1 % 16 := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor]
        cases (x.1 % 16).testBit k <;> cases d.1.testBit k <;> rfl
      apply Fin.ext; dsimp only
      rw [hd, hm, hcancel]
      have e := Nat.div_add_mod x.1 16; rw [Nat.mul_comm] at e
      omega
    · simp only [hx, dite_false]
  rw [← h1 a, ← h1 b, hab]

/-- Fast kernel `decide` check of triangle-freeness on ONLY the 5 orbit representatives `(0, 16, 32, 48, 49)`. -/
lemma chung50Raw_triFree_reps :
    ∀ u : Fin 5, ∀ v w : Fin 50,
      let u0 : Fin 50 := match u.1 with | 0 => 0 | 1 => 16 | 2 => 32 | 3 => 48 | _ => 49
      u0 ≠ v → v ≠ w → u0 ≠ w → ¬ (chung50Raw u0 v = chung50Raw v w ∧ chung50Raw v w = chung50Raw u0 w) := by
  decide

lemma chung50Raw_triFree : IsTriFreeK 50 4 chung50Raw := by
  intro u v w huv hvw huw htri
  let d : Fin 16 := if u.1 < 48 then ⟨u.1 % 16, Nat.mod_lt _ (by omega)⟩ else ⟨0, by omega⟩
  let u' := shift50 d u; let v' := shift50 d v; let w' := shift50 d w
  have huv' : u' ≠ v' := fun h => huv (shift50_inj d h)
  have hvw' : v' ≠ w' := fun h => hvw (shift50_inj d h)
  have huw' : u' ≠ w' := fun h => huw (shift50_inj d h)
  have htri' : chung50Raw u' v' = chung50Raw v' w' ∧ chung50Raw v' w' = chung50Raw u' w' := by
    simpa [u', v', w', chung50Raw_shift] using htri
  have hu'_rep : u' = 0 ∨ u' = 16 ∨ u' = 32 ∨ u' = 48 ∨ u' = 49 := by
    dsimp only [u', d, shift50]
    by_cases hu : u.1 < 48
    · simp only [hu, ite_true, dite_true]
      have hdiv : u.1 / 16 = 0 ∨ u.1 / 16 = 1 ∨ u.1 / 16 = 2 := by omega
      rcases hdiv with h | h | h
      · left; apply Fin.ext; dsimp only; rw [Nat.xor_self, Nat.add_zero, h]; rfl
      · right; left; apply Fin.ext; dsimp only; rw [Nat.xor_self, Nat.add_zero, h]; rfl
      · right; right; left; apply Fin.ext; dsimp only; rw [Nat.xor_self, Nat.add_zero, h]; rfl
    · simp only [hu, ite_false, dite_false]
      have : u.1 = 48 ∨ u.1 = 49 := by omega
      rcases this with h | h
      · right; right; right; left; exact Fin.ext h
      · right; right; right; right; exact Fin.ext h
  rcases hu'_rep with h | h | h | h | h
  · rw [h] at huv' huw' htri'; exact chung50Raw_triFree_reps 0 v' w' huv' hvw' huw' htri'
  · rw [h] at huv' huw' htri'; exact chung50Raw_triFree_reps 1 v' w' huv' hvw' huw' htri'
  · rw [h] at huv' huw' htri'; exact chung50Raw_triFree_reps 2 v' w' huv' hvw' huw' htri'
  · rw [h] at huv' huw' htri'; exact chung50Raw_triFree_reps 3 v' w' huv' hvw' huw' htri'
  · rw [h] at huv' huw' htri'; exact chung50Raw_triFree_reps 4 v' w' huv' hvw' huw' htri'

/-- Reordering permutation of Chung `K_50`: first 23 vertices = active blobs (`Kmax = 3`), last 27 = pure Color-0 blobs. -/
def chungPerm (k : Fin 50) : Fin 50 :=
  match k.1 with
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 8 | 5 => 11 | 6 => 15 | 7 => 20 | 8 => 23 | 9 => 26 | 10 => 28 | 11 => 29 | 12 => 31 | 13 => 32 | 14 => 33 | 15 => 36 | 16 => 38 | 17 => 40 | 18 => 41 | 19 => 42 | 20 => 44 | 21 => 45 | 22 => 49 | 23 => 0 | 24 => 1 | 25 => 6 | 26 => 7 | 27 => 9 | 28 => 10 | 29 => 12 | 30 => 13 | 31 => 14 | 32 => 16 | 33 => 17 | 34 => 18 | 35 => 19 | 36 => 21 | 37 => 22 | 38 => 24 | 39 => 25 | 40 => 27 | 41 => 30 | 42 => 34 | 43 => 35 | 44 => 37 | 45 => 39 | 46 => 43 | 47 => 46 | 48 => 47 | 49 => 48
  | _ => 0

lemma chungPerm_inj : Function.Injective chungPerm := by decide

def chung50 (a b : Fin 50) : Fin 4 := chung50Raw (chungPerm a) (chungPerm b)

def chung50_sc (i : Fin 23) : Fin 4 :=
  match i.1 with
  | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 2 | 12 => 0 | 13 => 2 | 14 => 2 | 15 => 3 | 16 => 0 | 17 => 0 | 18 => 1 | 19 => 3 | 20 => 3 | 21 => 0 | 22 => 3
  | _ => 0

lemma chung50_symm : IsSymmK 50 4 chung50 := fun _ _ => chung50Raw_symm _ _
lemma chung50_triFree : IsTriFreeK 50 4 chung50 := fun _ _ _ huv hvw huw =>
  chung50Raw_triFree _ _ _ (fun h => huv (chungPerm_inj h)) (fun h => hvw (chungPerm_inj h)) (fun h => huw (chungPerm_inj h))
lemma chung50_own_indep : ∀ i j : Fin 23, i ≠ j → chung50_sc i = chung50_sc j →
    chung50 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ≠ chung50_sc i := by decide
lemma chung50_cross_le : ∀ (h : Fin 50) (c : Fin 4),
    (∀ hi : h.1 < 23, chung50_sc ⟨h.1, hi⟩ ≠ c) →
    (Finset.univ.filter (fun j : Fin 23 =>
      j.1 ≠ h.1 ∧ chung50 h ⟨j.1, by omega⟩ = c ∧ chung50_sc j = c)).card ≤ 3 := by decide

/-- **5-Color Fan Ramsey on Chung `K_50`, `∀ n ≥ 7`, both even and odd `n`.**
    `R_5(F_n) ≥ 54*n + 23 * (⌊(n-1)/3⌋ + ⌊(5n + √(37n²) - 4)/6⌋) + 1 ≈ (485 + 23√37)/6 * n ≈ 104.15059 n`. -/
theorem fan_ramsey_5color_chung104 (n : ℕ) (hn : 7 ≤ n) :
    let m := (n - 1) / 3
    let b := (5 * n + Nat.sqrt (37 * n * n) - 4) / 6
    ∃ col : Fin (23 * (m + b) + 27 * (2 * n)) → Fin (23 * (m + b) + 27 * (2 * n)) → Fin 5,
      IsSymmK _ 5 col ∧ ∀ c : Fin 5, ¬ HasMonoFanK _ 5 col c n := by
  intro m b
  let r := Nat.sqrt (37 * n * n)
  have hr_le : r * r ≤ 37 * n * n := Nat.sqrt_le _
  have hr_gt : 37 * n * n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hr_lo : 6 * n ≤ r := by nlinarith
  have hr_hi : r < 7 * n := by nlinarith
  have hm_pos : 0 < m := by omega
  have hb_ge : n - 1 ≤ b := by omega
  have hsum_hi : m + b ≤ 3 * n - 1 := by omega
  have hKm : 3 * m < n := by omega
  have hquad : b * (m + b - 2 * n) ≤ m * (n - 1) := by
    by_cases hmb : m + b ≤ 2 * n
    · rw [Nat.sub_eq_zero_of_le hmb, Nat.mul_zero]; exact Nat.zero_le _
    · have h2n_le : 2 * n ≤ m + b := by omega
      have h36 : 36 * (b * (m + b - 2 * n)) ≤ 36 * (m * (n - 1)) := by
        zify [h2n_le, show 1 ≤ n by omega]
        have hzb_le : 6 * (b : ℤ) ≤ 5 * n + r - 4 := by omega
        have hzr_le : (r : ℤ) * r ≤ 37 * n * n := by exact_mod_cast hr_le
        have hzr_lo : 6 * (n : ℤ) ≤ r := by exact_mod_cast hr_lo
        have hterm_nn : 0 ≤ 6 * (b : ℤ) + 6 * m - 12 * n := by omega
        have hstep1 : (6 * (b : ℤ)) * (6 * b + 6 * m - 12 * n) ≤
            (5 * n + r - 4) * (5 * n + r - 4 + 6 * m - 12 * n) := by nlinarith
        have hpar : 3 * (m : ℤ) = n - 1 ∨ 3 * (m : ℤ) = n - 2 ∨ 3 * (m : ℤ) = n - 3 := by omega
        rcases hpar with hm1 | hm2 | hm3
        · have hid : 36 * ((m : ℤ) * (n - 1)) - (5 * n + r - 4) * (5 * n + r - 4 + 6 * m - 12 * n) =
              37 * (n : ℤ) * n - r * r + 10 * r - 14 * n - 12 := by
            linear_combination (12 * (n : ℤ) - 12 - 2 * (5 * n + r - 4)) * hm1
          linarith
        · have hid : 36 * ((m : ℤ) * (n - 1)) - (5 * n + r - 4) * (5 * n + r - 4 + 6 * m - 12 * n) =
              37 * (n : ℤ) * n - r * r + 12 * r - 16 * n - 8 := by
            linear_combination (12 * (n : ℤ) - 12 - 2 * (5 * n + r - 4)) * hm2
          linarith
        · have hid : 36 * ((m : ℤ) * (n - 1)) - (5 * n + r - 4) * (5 * n + r - 4 + 6 * m - 12 * n) =
              37 * (n : ℤ) * n - r * r + 14 * r - 18 * n - 4 := by
            linear_combination (12 * (n : ℤ) - 12 - 2 * (5 * n + r - 4)) * hm3
          linarith
      omega
  have hmain := fan_ramsey_tf_circular_blowup 50 23 4 3 n m b (by omega) (by omega) hm_pos hb_ge
    hsum_hi hquad (by omega) hKm chung50 chung50_symm chung50_triFree chung50_sc chung50_own_indep chung50_cross_le
  simpa using hmain

/-! ## Odd-Order Wheel Ramsey Lower Bounds compared with Li–Kashima–Mao (`arXiv:2605.22116`) -/

/-- **4-Color Odd-Order Wheel Ramsey, `∀ m ≥ 5`.**
    `R_4(W_{2m+1}) ≥ 15*(⌊(m-1)/2⌋ + ⌊(3m + √(17m²) - 4)/4⌋) + 1 ≈ 17.1058 * (2m+1)`. -/
theorem wheel_ramsey_4color_odd (m : ℕ) (hm : 5 ≤ m) :
    let a := (m - 1) / 2
    let b := (3 * m + Nat.sqrt (17 * m * m) - 4) / 4
    ∃ col : Fin (15 * (a + b)) → Fin (15 * (a + b)) → Fin 4,
      IsSymmK _ 4 col ∧ ∀ c : Fin 4, ¬ HasMonoWheelK _ 4 col c (2 * m) := by
  obtain ⟨col, hsym, hnf⟩ := fan_ramsey_4color_sqrt17 m hm
  exact ⟨col, hsym, fun c => no_mono_wheel_of_no_mono_fan (hnf c)⟩

/-- **5-Color Odd-Order Wheel Ramsey, `∀ m ≥ 7`.**
    `R_5(W_{2m+1}) ≥ 54*m + 23*(⌊(m-1)/3⌋ + ⌊(5m + √(37m²) - 4)/6⌋) + 1 ≈ 52.0753 * (2m+1)`. -/
theorem wheel_ramsey_5color_odd (m : ℕ) (hm : 7 ≤ m) :
    let a := (m - 1) / 3
    let b := (5 * m + Nat.sqrt (37 * m * m) - 4) / 6
    ∃ col : Fin (23 * (a + b) + 27 * (2 * m)) → Fin (23 * (a + b) + 27 * (2 * m)) → Fin 5,
      IsSymmK _ 5 col ∧ ∀ c : Fin 5, ¬ HasMonoWheelK _ 5 col c (2 * m) := by
  obtain ⟨col, hsym, hnf⟩ := fan_ramsey_5color_chung104 m hm
  exact ⟨col, hsym, fun c => no_mono_wheel_of_no_mono_fan (hnf c)⟩

/-- **6-Color & 7-Color Fan Ramsey via Product Theorem.**
    Combining `fan_ramsey_product` with Greenwood–Gleason `K_16` / Chung `K_50` and `R_3(F_n) ≥ 15n + 1`
    gives `R_6(F_n) ≥ 240*n + 1` and `R_7(F_n) ≥ 750*n + 1`. -/
theorem fan_ramsey_6color_of_3color (n L : ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (col3 : Fin L → Fin L → Fin 3) (hsym3 : IsSymmK L 3 col3)
    (hnf3 : ∀ c : Fin 3, ¬ HasMonoFanK L 3 col3 c n) :
    ∃ col : Fin (16 * L) → Fin (16 * L) → Fin 6,
      IsSymmK (16 * L) 6 col ∧ ∀ c : Fin 6, ¬ HasMonoFanK (16 * L) 6 col c n :=
  fan_ramsey_product 16 L 3 3 n hL hn gg16 gg16_symm gg16_triFree col3 hsym3 hnf3

theorem fan_ramsey_7color_of_3color (n L : ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (col3 : Fin L → Fin L → Fin 3) (hsym3 : IsSymmK L 3 col3)
    (hnf3 : ∀ c : Fin 3, ¬ HasMonoFanK L 3 col3 c n) :
    ∃ col : Fin (50 * L) → Fin (50 * L) → Fin 7,
      IsSymmK (50 * L) 7 col ∧ ∀ c : Fin 7, ¬ HasMonoFanK (50 * L) 7 col c n :=
  fan_ramsey_product 50 L 4 3 n hL hn chung50Raw chung50Raw_symm chung50Raw_triFree col3 hsym3 hnf3

end FanWheelMulticolor

#print axioms FanWheelMulticolor.hasMonoFanK_of_hasMonoWheelK
#print axioms FanWheelMulticolor.fan_ramsey_product
#print axioms FanWheelMulticolor.fan_ramsey_tf_circular_blowup
#print axioms FanWheelMulticolor.fan_ramsey_4color_sqrt17
#print axioms FanWheelMulticolor.fan_ramsey_5color_chung104
#print axioms FanWheelMulticolor.wheel_ramsey_4color_odd
#print axioms FanWheelMulticolor.wheel_ramsey_5color_odd
#print axioms FanWheelMulticolor.fan_ramsey_6color_of_3color
#print axioms FanWheelMulticolor.fan_ramsey_7color_of_3color

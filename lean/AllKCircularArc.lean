import Mathlib

/-!
# Circular-arc fans over Chung's recursion, for every `k ≥ 4`

`chung_active_blob_step` carries a set of active blobs through Chung's recursion.
`fan_ramsey_all_k_circular_arc` and `odd_wheel_ramsey_all_k_circular_arc` apply the blow-up at
every level.

The comparison is with the product over the same Chung host. Triangle-free colorings larger
than Chung's are known from five colors onwards, and `R_k(3)` grows superexponentially in `k`
(OpenAI, August 2026), so these towers are not asymptotically best in `k`.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace CircularArc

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
def chungStepCol (M L K : ℕ) (hK : 2 ≤ K)
    (cM : Fin M → Fin M → Fin K) (cL : Fin L → Fin L → Fin (K - 2)) :
    Fin (3 * M + L) → Fin (3 * M + L) → Fin (K + 1) :=
  fun x y => chungSumCol M L K hK cM cL (decode3ML M L x) (decode3ML M L y)

theorem chung_tf_step_explicit (M L K : ℕ) (hK : 2 ≤ K)
    (cM : Fin M → Fin M → Fin K) (hsM : IsSymmK M K cM) (htfM : IsTriFreeK M K cM)
    (cL : Fin L → Fin L → Fin (K - 2)) (hsL : IsSymmK L (K - 2) cL) (htfL : IsTriFreeK L (K - 2) cL) :
    IsSymmK (3 * M + L) (K + 1) (chungStepCol M L K hK cM cL) ∧
    IsTriFreeK (3 * M + L) (K + 1) (chungStepCol M L K hK cM cL) := by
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
  refine ⟨fun u v => hsum_symm _ _, ?_⟩
  intro u v w huv hvw huw ⟨h12, h23⟩
  have hne1 : decode3ML M L u ≠ decode3ML M L v := fun h => huv (decode3ML_inj M L h)
  have hne2 : decode3ML M L v ≠ decode3ML M L w := fun h => hvw (decode3ML_inj M L h)
  have hne3 : decode3ML M L u ≠ decode3ML M L w := fun h => huw (decode3ML_inj M L h)
  dsimp only [chungStepCol] at h12 h23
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


/-! ## Explicit Chung `K_50` and `K_155` (Proved Triangle-Free algebraically) -/

def chung50Raw : Fin 50 → Fin 50 → Fin 4 :=
  chungStepCol 16 2 3 (by omega) gg16 (fun _ _ => 0)

lemma chung50Raw_spec : IsSymmK 50 4 chung50Raw ∧ IsTriFreeK 50 4 chung50Raw :=
  chung_tf_step_explicit 16 2 3 (by omega) gg16 gg16_symm gg16_triFree
    (fun _ _ => 0) (fun _ _ => rfl) (fun u v w huv hvw huw _ => by omega)

def chung155Raw : Fin 155 → Fin 155 → Fin 5 :=
  chungStepCol 50 5 4 (by omega) chung50Raw c5Col

lemma chung155Raw_spec : IsSymmK 155 5 chung155Raw ∧ IsTriFreeK 155 5 chung155Raw :=
  chung_tf_step_explicit 50 5 4 (by omega) chung50Raw chung50Raw_spec.1 chung50Raw_spec.2
    c5Col c5Col_symm c5Col_triFree

-- Depth-8 binary decision trees for O(log N) kernel reduction
def perm155Val (k : ℕ) : ℕ := (if k < 77 then (if k < 38 then (if k < 19 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then 6 else 18) else (if k < 3 then 26 else 27)) else (if k < 6 then (if k < 5 then 28 else 31) else (if k < 7 then 37 else (if k < 8 then 40 else 49)))) else (if k < 14 then (if k < 11 then (if k < 10 then 54 else 56) else (if k < 12 then 57 else (if k < 13 then 58 else 60))) else (if k < 16 then (if k < 15 then 61 else 62) else (if k < 17 then 68 else (if k < 18 then 71 else 78))))) else (if k < 28 then (if k < 23 then (if k < 21 then (if k < 20 then 86 else 91) else (if k < 22 then 95 else 96)) else (if k < 25 then (if k < 24 then 99 else 103) else (if k < 26 then 106 else (if k < 27 then 110 else 113)))) else (if k < 33 then (if k < 30 then (if k < 29 then 115 else 116) else (if k < 31 then 117 else (if k < 32 then 118 else 119))) else (if k < 35 then (if k < 34 then 120 else 123) else (if k < 36 then 127 else (if k < 37 then 129 else 136)))))) else (if k < 57 then (if k < 47 then (if k < 42 then (if k < 40 then (if k < 39 then 149 else 150) else (if k < 41 then 151 else 152)) else (if k < 44 then (if k < 43 then 153 else 0) else (if k < 45 then 1 else (if k < 46 then 2 else 3)))) else (if k < 52 then (if k < 49 then (if k < 48 then 4 else 5) else (if k < 50 then 7 else (if k < 51 then 8 else 9))) else (if k < 54 then (if k < 53 then 10 else 11) else (if k < 55 then 12 else (if k < 56 then 13 else 14))))) else (if k < 67 then (if k < 62 then (if k < 59 then (if k < 58 then 15 else 16) else (if k < 60 then 17 else (if k < 61 then 19 else 20))) else (if k < 64 then (if k < 63 then 21 else 22) else (if k < 65 then 23 else (if k < 66 then 24 else 25)))) else (if k < 72 then (if k < 69 then (if k < 68 then 29 else 30) else (if k < 70 then 32 else (if k < 71 then 33 else 34))) else (if k < 74 then (if k < 73 then 35 else 36) else (if k < 75 then 38 else (if k < 76 then 39 else 41))))))) else (if k < 116 then (if k < 96 then (if k < 86 then (if k < 81 then (if k < 79 then (if k < 78 then 42 else 43) else (if k < 80 then 44 else 45)) else (if k < 83 then (if k < 82 then 46 else 47) else (if k < 84 then 48 else (if k < 85 then 50 else 51)))) else (if k < 91 then (if k < 88 then (if k < 87 then 52 else 53) else (if k < 89 then 55 else (if k < 90 then 59 else 63))) else (if k < 93 then (if k < 92 then 64 else 65) else (if k < 94 then 66 else (if k < 95 then 67 else 69))))) else (if k < 106 then (if k < 101 then (if k < 98 then (if k < 97 then 70 else 72) else (if k < 99 then 73 else (if k < 100 then 74 else 75))) else (if k < 103 then (if k < 102 then 76 else 77) else (if k < 104 then 79 else (if k < 105 then 80 else 81)))) else (if k < 111 then (if k < 108 then (if k < 107 then 82 else 83) else (if k < 109 then 84 else (if k < 110 then 85 else 87))) else (if k < 113 then (if k < 112 then 88 else 89) else (if k < 114 then 90 else (if k < 115 then 92 else 93)))))) else (if k < 135 then (if k < 125 then (if k < 120 then (if k < 118 then (if k < 117 then 94 else 97) else (if k < 119 then 98 else 100)) else (if k < 122 then (if k < 121 then 101 else 102) else (if k < 123 then 104 else (if k < 124 then 105 else 107)))) else (if k < 130 then (if k < 127 then (if k < 126 then 108 else 109) else (if k < 128 then 111 else (if k < 129 then 112 else 114))) else (if k < 132 then (if k < 131 then 121 else 122) else (if k < 133 then 124 else (if k < 134 then 125 else 126))))) else (if k < 145 then (if k < 140 then (if k < 137 then (if k < 136 then 128 else 130) else (if k < 138 then 131 else (if k < 139 then 132 else 133))) else (if k < 142 then (if k < 141 then 134 else 135) else (if k < 143 then 137 else (if k < 144 then 138 else 139)))) else (if k < 150 then (if k < 147 then (if k < 146 then 140 else 141) else (if k < 148 then 142 else (if k < 149 then 143 else 144))) else (if k < 152 then (if k < 151 then 145 else 146) else (if k < 153 then 147 else (if k < 154 then 148 else 154))))))))
def inv155Val (k : ℕ) : ℕ := (if k < 77 then (if k < 38 then (if k < 19 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then 43 else 44) else (if k < 3 then 45 else 46)) else (if k < 6 then (if k < 5 then 47 else 48) else (if k < 7 then 0 else (if k < 8 then 49 else 50)))) else (if k < 14 then (if k < 11 then (if k < 10 then 51 else 52) else (if k < 12 then 53 else (if k < 13 then 54 else 55))) else (if k < 16 then (if k < 15 then 56 else 57) else (if k < 17 then 58 else (if k < 18 then 59 else 1))))) else (if k < 28 then (if k < 23 then (if k < 21 then (if k < 20 then 60 else 61) else (if k < 22 then 62 else 63)) else (if k < 25 then (if k < 24 then 64 else 65) else (if k < 26 then 66 else (if k < 27 then 2 else 3)))) else (if k < 33 then (if k < 30 then (if k < 29 then 4 else 67) else (if k < 31 then 68 else (if k < 32 then 5 else 69))) else (if k < 35 then (if k < 34 then 70 else 71) else (if k < 36 then 72 else (if k < 37 then 73 else 6)))))) else (if k < 57 then (if k < 47 then (if k < 42 then (if k < 40 then (if k < 39 then 74 else 75) else (if k < 41 then 7 else 76)) else (if k < 44 then (if k < 43 then 77 else 78) else (if k < 45 then 79 else (if k < 46 then 80 else 81)))) else (if k < 52 then (if k < 49 then (if k < 48 then 82 else 83) else (if k < 50 then 8 else (if k < 51 then 84 else 85))) else (if k < 54 then (if k < 53 then 86 else 87) else (if k < 55 then 9 else (if k < 56 then 88 else 10))))) else (if k < 67 then (if k < 62 then (if k < 59 then (if k < 58 then 11 else 12) else (if k < 60 then 89 else (if k < 61 then 13 else 14))) else (if k < 64 then (if k < 63 then 15 else 90) else (if k < 65 then 91 else (if k < 66 then 92 else 93)))) else (if k < 72 then (if k < 69 then (if k < 68 then 94 else 16) else (if k < 70 then 95 else (if k < 71 then 96 else 17))) else (if k < 74 then (if k < 73 then 97 else 98) else (if k < 75 then 99 else (if k < 76 then 100 else 101))))))) else (if k < 116 then (if k < 96 then (if k < 86 then (if k < 81 then (if k < 79 then (if k < 78 then 102 else 18) else (if k < 80 then 103 else 104)) else (if k < 83 then (if k < 82 then 105 else 106) else (if k < 84 then 107 else (if k < 85 then 108 else 109)))) else (if k < 91 then (if k < 88 then (if k < 87 then 19 else 110) else (if k < 89 then 111 else (if k < 90 then 112 else 113))) else (if k < 93 then (if k < 92 then 20 else 114) else (if k < 94 then 115 else (if k < 95 then 116 else 21))))) else (if k < 106 then (if k < 101 then (if k < 98 then (if k < 97 then 22 else 117) else (if k < 99 then 118 else (if k < 100 then 23 else 119))) else (if k < 103 then (if k < 102 then 120 else 121) else (if k < 104 then 24 else (if k < 105 then 122 else 123)))) else (if k < 111 then (if k < 108 then (if k < 107 then 25 else 124) else (if k < 109 then 125 else (if k < 110 then 126 else 26))) else (if k < 113 then (if k < 112 then 127 else 128) else (if k < 114 then 27 else (if k < 115 then 129 else 28)))))) else (if k < 135 then (if k < 125 then (if k < 120 then (if k < 118 then (if k < 117 then 29 else 30) else (if k < 119 then 31 else 32)) else (if k < 122 then (if k < 121 then 33 else 130) else (if k < 123 then 131 else (if k < 124 then 34 else 132)))) else (if k < 130 then (if k < 127 then (if k < 126 then 133 else 134) else (if k < 128 then 35 else (if k < 129 then 135 else 36))) else (if k < 132 then (if k < 131 then 136 else 137) else (if k < 133 then 138 else (if k < 134 then 139 else 140))))) else (if k < 145 then (if k < 140 then (if k < 137 then (if k < 136 then 141 else 37) else (if k < 138 then 142 else (if k < 139 then 143 else 144))) else (if k < 142 then (if k < 141 then 145 else 146) else (if k < 143 then 147 else (if k < 144 then 148 else 149)))) else (if k < 150 then (if k < 147 then (if k < 146 then 150 else 151) else (if k < 148 then 152 else (if k < 149 then 153 else 38))) else (if k < 152 then (if k < 151 then 39 else 40) else (if k < 153 then 41 else (if k < 154 then 42 else 154))))))))
def sc43Val (k : ℕ) : ℕ := (if k < 21 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then 1 else 0) else (if k < 3 then 2 else (if k < 4 then 1 else 2))) else (if k < 7 then (if k < 6 then 4 else 2) else (if k < 8 then 2 else (if k < 9 then 4 else 0)))) else (if k < 15 then (if k < 12 then (if k < 11 then 2 else 1) else (if k < 13 then 3 else (if k < 14 then 3 else 0))) else (if k < 18 then (if k < 16 then 1 else (if k < 17 then 0 else 0)) else (if k < 19 then 4 else (if k < 20 then 3 else 1))))) else (if k < 32 then (if k < 26 then (if k < 23 then (if k < 22 then 3 else 2) else (if k < 24 then 4 else (if k < 25 then 3 else 2))) else (if k < 29 then (if k < 27 then 0 else (if k < 28 then 0 else 1)) else (if k < 30 then 2 else (if k < 31 then 3 else 1)))) else (if k < 37 then (if k < 34 then (if k < 33 then 2 else 4) else (if k < 35 then 4 else (if k < 36 then 0 else 1))) else (if k < 40 then (if k < 38 then 0 else (if k < 39 then 4 else 3)) else (if k < 41 then 4 else (if k < 42 then 4 else 3))))))

-- Structural depth-`d` binary range checker (`2^d` leaves): no WellFounded.fix, fast kernel reduction
private def allBin : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allBin d lo f && allBin d (lo + 2 ^ d) f

private lemma of_allBin : ∀ (d lo : ℕ) (f : ℕ → Bool),
    allBin d lo f = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f, h, k, hlo, hhi => by
    have hk : k = lo := by simp at hhi; omega
    subst hk; exact h
  | d + 1, lo, f, h, k, hlo, hhi => by
    simp only [allBin, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hk : k < lo + 2 ^ d
    · exact of_allBin d lo f h.1 k hlo hk
    · exact of_allBin d (lo + 2 ^ d) f h.2 k (by omega) (by omega)

-- Structural depth-`d` binary counter for `|{k ∈ [lo, lo + 2^d) : f k = true}|`
private def countBin : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, lo, f => if f lo then 1 else 0
  | d + 1, lo, f => countBin d lo f + countBin d (lo + 2 ^ d) f

private lemma countBin_eq_card : ∀ (d lo : ℕ) (f : ℕ → Bool),
    countBin d lo f = ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => f k = true)).card
  | 0, lo, f => by
    have hico : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by simp
    rw [hico]; dsimp only [countBin]
    by_cases h : f lo = true <;> simp [Finset.filter_singleton, h]
  | d + 1, lo, f => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ (d + 1)) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right lo (2 ^ d)) (by rw [hpow, ← Nat.add_assoc]; exact Nat.le_add_right _ _)).symm
    have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d)) (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ (d + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive lo (lo + 2 ^ d) (lo + 2 ^ (d + 1))
    dsimp only [countBin]
    rw [countBin_eq_card d lo f, countBin_eq_card d (lo + 2 ^ d) f,
        show lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) by omega,
        hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

lemma perm155Val_lt (k : Fin 155) : perm155Val k.1 < 155 := by
  have h : allBin 8 0 (fun x => decide (x ≥ 155 ∨ perm155Val x < 155)) = true := by decide
  have hx := of_decide_eq_true (of_allBin 8 0 _ h k.1 (Nat.zero_le _) (by omega))
  omega

lemma sc43Val_lt (k : Fin 43) : sc43Val k.1 < 5 := by
  have h : allBin 6 0 (fun x => decide (x ≥ 43 ∨ sc43Val x < 5)) = true := by decide
  have hx := of_decide_eq_true (of_allBin 6 0 _ h k.1 (Nat.zero_le _) (by omega))
  omega

lemma perm155_left_inv (k : Fin 155) : inv155Val (perm155Val k.1) = k.1 := by
  have h : allBin 8 0 (fun x => decide (x ≥ 155 ∨ inv155Val (perm155Val x) = x)) = true := by decide
  have hx := of_decide_eq_true (of_allBin 8 0 _ h k.1 (Nat.zero_le _) (by omega))
  rcases hx with hge | heq
  · omega
  · exact heq

def perm155 (k : Fin 155) : Fin 155 := ⟨perm155Val k.1, perm155Val_lt k⟩

lemma perm155_inj : Function.Injective perm155 := by
  intro a b hab
  have hv : perm155Val a.1 = perm155Val b.1 := congrArg Fin.val hab
  have h1 := perm155_left_inv a
  have h2 := perm155_left_inv b
  exact Fin.ext (by rw [← h1, hv, h2])

def chung155 (a b : Fin 155) : Fin 5 := chung155Raw (perm155 a) (perm155 b)
def chung155_sc (i : Fin 43) : Fin 5 := ⟨sc43Val i.1, sc43Val_lt i⟩

lemma chung155_symm : IsSymmK 155 5 chung155 := fun _ _ => chung155Raw_spec.1 _ _
lemma chung155_triFree : IsTriFreeK 155 5 chung155 := fun _ _ _ huv hvw huw =>
  chung155Raw_spec.2 _ _ _ (fun h => huv (perm155_inj h)) (fun h => hvw (perm155_inj h)) (fun h => huw (perm155_inj h))

private def chung155Val (a b : ℕ) : ℕ :=
  if ha : a < 155 then if hb : b < 155 then (chung155 ⟨a, ha⟩ ⟨b, hb⟩).1 else 0 else 0

private lemma chung155_own_indep : ∀ i j : Fin 43, i ≠ j → chung155_sc i = chung155_sc j →
    chung155 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ≠ chung155_sc i := by
  have hall : allBin 6 0 (fun i => decide (i ≥ 43) || allBin 6 0 (fun j =>
      decide (j ≥ 43) || decide (i = j) || decide (sc43Val i ≠ sc43Val j) || decide (chung155Val i j ≠ sc43Val i))) = true := by
    decide
  intro i j hij hsc heq
  have hi := of_allBin 6 0 _ hall i.1 (Nat.zero_le _) (by omega)
  have hni : ¬ (i.1 ≥ 43) := by omega
  simp only [hni, decide_false, Bool.false_or] at hi
  have hj := of_allBin 6 0 _ hi j.1 (Nat.zero_le _) (by omega)
  have hnj : ¬ (j.1 ≥ 43) := by omega
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hscv : sc43Val i.1 = sc43Val j.1 := congrArg Fin.val hsc
  have heqv : chung155Val i.1 j.1 = sc43Val i.1 := by
    dsimp only [chung155Val]
    simp only [show i.1 < 155 by omega, show j.1 < 155 by omega, ↓reduceDIte]
    exact congrArg Fin.val heq
  simp [hnj, hne, hscv, heqv] at hj

private lemma chung155_cross_le : ∀ (h : Fin 155) (c : Fin 5),
    (∀ hi : h.1 < 43, chung155_sc ⟨h.1, hi⟩ ≠ c) →
    (Finset.univ.filter (fun j : Fin 43 =>
      j.1 ≠ h.1 ∧ chung155 h ⟨j.1, by omega⟩ = c ∧ chung155_sc j = c)).card ≤ 3 := by
  have hall : allBin 8 0 (fun h => decide (h ≥ 155) || allBin 3 0 (fun c =>
      decide (c ≥ 5) || decide (h < 43 ∧ sc43Val h = c) ||
      decide (countBin 6 0 (fun j => decide (j < 43 ∧ j ≠ h ∧ chung155Val h j = c ∧ sc43Val j = c)) ≤ 3))) = true := by
    decide
  intro h c hnc
  have hh := of_allBin 8 0 _ hall h.1 (Nat.zero_le _) (by omega)
  have hnh : ¬ (h.1 ≥ 155) := by omega
  simp only [hnh, decide_false, Bool.false_or] at hh
  have h1 := of_allBin 3 0 _ hh c.1 (Nat.zero_le _) (by omega)
  have hnc5 : ¬ (c.1 ≥ 5) := by omega
  have hnot : ¬ (h.1 < 43 ∧ sc43Val h.1 = c.1) := fun ⟨hi, heq⟩ => hnc hi (Fin.ext heq)
  simp only [hnc5, hnot, decide_false, Bool.false_or, decide_eq_true_eq] at h1
  rw [countBin_eq_card, Nat.zero_add] at h1
  let S1 := Finset.univ.filter (fun j : Fin 43 => j.1 ≠ h.1 ∧ chung155 h ⟨j.1, by omega⟩ = c ∧ chung155_sc j = c)
  let S2 := (Finset.Ico 0 (2 ^ 6)).filter (fun j => decide (j < 43 ∧ j ≠ h.1 ∧ chung155Val h.1 j = c.1 ∧ sc43Val j = c.1) = true)
  have hcard : S1.card ≤ S2.card := by
    have himg : S1.image Fin.val ⊆ S2 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hne, hcol, hsc⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
      refine ⟨⟨Nat.zero_le _, by omega⟩, j.2, hne, ?_, congrArg Fin.val hsc⟩
      dsimp only [chung155Val]
      simp only [h.2, show j.1 < 155 by omega, ↓reduceDIte]
      exact congrArg Fin.val hcol
    have hle := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ Fin.val_injective] at hle
  exact le_trans hcard h1

/-- **6-Color Circular-Arc Fan Ramsey on Chung `K_155`, `∀ n ≥ 7`.**
    `R_6(F_n) ≥ 224*n + 43*(⌊(n-1)/3⌋ + ⌊(5n + √(37n²) - 4)/6⌋) + 1 ≈ ((1535 + 43√37)/6)*n ≈ 317.7598 * n`. -/
theorem fan_ramsey_6color_chung155 (n : ℕ) (hn : 7 ≤ n) :
    let m := (n - 1) / 3
    let b := (5 * n + Nat.sqrt (37 * n * n) - 4) / 6
    ∃ col : Fin (43 * (m + b) + 112 * (2 * n)) → Fin (43 * (m + b) + 112 * (2 * n)) → Fin 6,
      IsSymmK _ 6 col ∧ ∀ c : Fin 6, ¬ HasMonoFanK _ 6 col c n := by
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
  have hmain := fan_ramsey_tf_circular_blowup 155 43 5 3 n m b (by omega) (by omega) hm_pos hb_ge
    hsum_hi hquad (by omega) hKm chung155 chung155_symm chung155_triFree chung155_sc chung155_own_indep chung155_cross_le
  simpa using hmain

/-- **6-Color Odd-Order Wheel Ramsey on Chung `K_155`, `∀ m ≥ 7`.**
    `R_6(W_{2m+1}) ≥ 224*m + 43*(⌊(m-1)/3⌋ + ⌊(5m + √(37m²) - 4)/6⌋) + 1 ≈ 158.88 * (2m+1)`. -/
theorem odd_wheel_ramsey_6color_chung155 (m : ℕ) (hm : 7 ≤ m) :
    let a := (m - 1) / 3
    let b := (5 * m + Nat.sqrt (37 * m * m) - 4) / 6
    ∃ col : Fin (43 * (a + b) + 112 * (2 * m)) → Fin (43 * (a + b) + 112 * (2 * m)) → Fin 6,
      IsSymmK _ 6 col ∧ ∀ c : Fin 6, ¬ HasMonoWheelK _ 6 col c (2 * m) := by
  obtain ⟨col, hsym, hnf⟩ := fan_ramsey_6color_chung155 m hm
  exact ⟨col, hsym, fun c => no_mono_wheel_of_no_mono_fan (hnf c)⟩


private lemma kmax3_quad (n : ℕ) (hn : 7 ≤ n) :
    let m := (n - 1) / 3
    let b := (5 * n + Nat.sqrt (37 * n * n) - 4) / 6
    0 < m ∧ n - 1 ≤ b ∧ m + b ≤ 3 * n - 1 ∧ 3 * m < n ∧ b * (m + b - 2 * n) ≤ m * (n - 1) := by
  intro m b
  let r := Nat.sqrt (37 * n * n)
  have hr_le : r * r ≤ 37 * n * n := Nat.sqrt_le _
  have hr_gt : 37 * n * n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hr_lo : 6 * n ≤ r := by nlinarith
  have hr_hi : r < 7 * n := by nlinarith
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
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

/-! ### All-`k` circular-arc Chung tower (`∀ k ≥ 4`) -/

structure ActiveTFHost (M K : ℕ) where
  host : Fin M → Fin M → Fin K
  hsym : IsSymmK M K host
  htf : IsTriFreeK M K host
  sc : Fin M → Option (Fin K)
  hown : ∀ i j : Fin M, i ≠ j → ∀ c : Fin K, sc i = some c → sc j = some c → host i j ≠ c
  hcross : ∀ (h : Fin M) (c : Fin K), sc h ≠ some c →
    (Finset.univ.filter (fun j : Fin M => j ≠ h ∧ host h j = c ∧ sc j = some c)).card ≤ 3

def ActiveTFHost.nAct {M K : ℕ} (H : ActiveTFHost M K) : ℕ :=
  (Finset.univ.filter (fun i : Fin M => (H.sc i).isSome)).card

lemma ActiveTFHost.nAct_le {M K : ℕ} (H : ActiveTFHost M K) : H.nAct ≤ M := by
  unfold ActiveTFHost.nAct
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma activeTFHost_to_ordered {M K : ℕ} (H : ActiveTFHost M K) :
    ∃ (host' : Fin M → Fin M → Fin K) (sc' : Fin H.nAct → Fin K),
      H.nAct ≤ M ∧ IsSymmK M K host' ∧ IsTriFreeK M K host' ∧
      (∀ i j : Fin H.nAct, i ≠ j → sc' i = sc' j →
        host' ⟨i.1, lt_of_lt_of_le i.2 H.nAct_le⟩
              ⟨j.1, lt_of_lt_of_le j.2 H.nAct_le⟩ ≠ sc' i) ∧
      (∀ (h : Fin M) (c : Fin K), (∀ hi : h.1 < H.nAct, sc' ⟨h.1, hi⟩ ≠ c) →
        (Finset.univ.filter (fun j : Fin H.nAct =>
          j.1 ≠ h.1 ∧ host' h ⟨j.1, lt_of_lt_of_le j.2 H.nAct_le⟩ = c ∧ sc' j = c)).card ≤ 3) := by
  classical
  let A : Finset (Fin M) := Finset.univ.filter (fun i => (H.sc i).isSome)
  let B : Finset (Fin M) := Finset.univ.filter (fun i => ¬ (H.sc i).isSome)
  have hAcard : A.card = H.nAct := rfl
  have hAB : A.card + B.card = M := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M))) (p := fun i => (H.sc i).isSome = true)
    simpa [A, B] using this
  have hnle : H.nAct ≤ M := H.nAct_le
  let eA : Fin H.nAct ≃ {x : Fin M // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let eB : Fin (M - H.nAct) ≃ {x : Fin M // x ∈ B} := (Fintype.equivFinOfCardEq (by simp; omega)).symm
  let perm : Fin M → Fin M := fun k =>
    if hk : k.1 < H.nAct then (eA ⟨k.1, hk⟩).1 else (eB ⟨k.1 - H.nAct, by omega⟩).1
  have hperm_inj : Function.Injective perm := by
    intro x y hxy; dsimp only [perm] at hxy
    by_cases hx : x.1 < H.nAct <;> by_cases hy : y.1 < H.nAct
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have := eA.injective (Subtype.ext hxy)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have h1 := (Finset.mem_filter.mp (eA ⟨x.1, hx⟩).2).2
      have h2 := (Finset.mem_filter.mp (eB ⟨y.1 - H.nAct, by omega⟩).2).2
      rw [hxy] at h1; exact absurd h1 h2
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have h1 := (Finset.mem_filter.mp (eA ⟨y.1, hy⟩).2).2
      have h2 := (Finset.mem_filter.mp (eB ⟨x.1 - H.nAct, by omega⟩).2).2
      rw [← hxy] at h1; exact absurd h1 h2
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have := eB.injective (Subtype.ext hxy); have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
  let host' : Fin M → Fin M → Fin K := fun x y => H.host (perm x) (perm y)
  let sc' : Fin H.nAct → Fin K := fun i =>
    Option.get (H.sc (eA i).1) (Finset.mem_filter.mp (eA i).2).2
  have hsc'_eq : ∀ i : Fin H.nAct, H.sc (perm ⟨i.1, lt_of_lt_of_le i.2 hnle⟩) = some (sc' i) := by
    intro i; dsimp only [perm, sc']; simp only [i.2, ↓reduceDIte, Option.some_get]
  refine ⟨host', sc', hnle, fun _ _ => H.hsym _ _,
          fun _ _ _ h1 h2 h3 => H.htf _ _ _ (fun h => h1 (hperm_inj h)) (fun h => h2 (hperm_inj h)) (fun h => h3 (hperm_inj h)),
          ?_, ?_⟩
  · intro i j hij hsc
    have hne : perm ⟨i.1, lt_of_lt_of_le i.2 hnle⟩ ≠ perm ⟨j.1, lt_of_lt_of_le j.2 hnle⟩ := fun h =>
      hij (Fin.ext (by simpa using congrArg Fin.val (hperm_inj h)))
    exact H.hown _ _ hne (sc' i) (hsc'_eq i) (by rw [hsc'_eq j, hsc])
  · intro h c hnc
    have hsc_ne : H.sc (perm h) ≠ some c := by
      dsimp only [perm]
      by_cases hh : h.1 < H.nAct
      · simp only [hh, ↓reduceDIte]
        have heq : H.sc (eA ⟨h.1, hh⟩).1 = some (sc' ⟨h.1, hh⟩) := by dsimp [sc']; simp
        rw [heq]; intro h2; exact hnc hh (Option.some.inj h2)
      · simp only [hh, ↓reduceDIte]
        have hnot : ¬ (H.sc (eB ⟨h.1 - H.nAct, by omega⟩).1).isSome := (Finset.mem_filter.mp (eB _).2).2
        intro h2; rw [h2] at hnot; simp at hnot
    let S1 := Finset.univ.filter (fun j : Fin H.nAct =>
      j.1 ≠ h.1 ∧ host' h ⟨j.1, lt_of_lt_of_le j.2 hnle⟩ = c ∧ sc' j = c)
    let S2 := Finset.univ.filter (fun u : Fin M => u ≠ perm h ∧ H.host (perm h) u = c ∧ H.sc u = some c)
    let emb : Fin H.nAct → Fin M := fun j => perm ⟨j.1, lt_of_lt_of_le j.2 hnle⟩
    have hemb_inj : Function.Injective emb := fun j1 j2 heq =>
      Fin.ext (by simpa using congrArg Fin.val (hperm_inj heq))
    have himg : S1.image emb ⊆ S2 := by
      intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, hne, hcol, hsc⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, hcol, by rw [hsc'_eq j, hsc]⟩
      intro heq; exact hne (by simpa using congrArg Fin.val (hperm_inj heq))
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hemb_inj] at hle
    exact le_trans hle (H.hcross (perm h) c hsc_ne)

private def ActiveTFHost.permuteColors {M K : ℕ} (H : ActiveTFHost M K) (σ : Fin K ≃ Fin K) : ActiveTFHost M K where
  host := fun x y => σ (H.host x y)
  hsym := fun x y => congrArg σ (H.hsym x y)
  htf := fun u v w h1 h2 h3 ⟨e1, e2⟩ => H.htf u v w h1 h2 h3 ⟨σ.injective e1, σ.injective e2⟩
  sc := fun i => (H.sc i).map σ
  hown := fun i j hij c hi hj heq => by
    cases hsi : H.sc i with
    | none => simp [hsi] at hi
    | some ci =>
      cases hsj : H.sc j with
      | none => simp [hsj] at hj
      | some cj =>
        simp [hsi] at hi; simp [hsj] at hj
        have hcj : ci = cj := σ.injective (hi.trans hj.symm)
        subst hcj; exact H.hown i j hij ci hsi hsj (σ.injective (heq.trans hi.symm))
  hcross := fun h c hnc => by
    have hnc' : H.sc h ≠ some (σ.symm c) := fun heq => hnc (by rw [heq]; simp)
    have hfilt : Finset.univ.filter (fun j : Fin M => j ≠ h ∧ σ (H.host h j) = c ∧ (H.sc j).map σ = some c) =
        Finset.univ.filter (fun j : Fin M => j ≠ h ∧ H.host h j = σ.symm c ∧ H.sc j = some (σ.symm c)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hc1, hc2⟩
        refine ⟨hne, by rw [← hc1, Equiv.symm_apply_apply], ?_⟩
        cases hsj : H.sc j with
        | none => simp [hsj] at hc2
        | some cj => simp [hsj] at hc2; rw [← hc2, Equiv.symm_apply_apply]
      · rintro ⟨hne, hc1, hc2⟩; simp [hne, hc1, hc2]
    rw [hfilt]; exact H.hcross h (σ.symm c) hnc'

private lemma exists_high_color_perm {M K : ℕ} (hK : 3 ≤ K) (H : ActiveTFHost M K) :
    ∃ σ : Fin K ≃ Fin K,
      H.nAct - (2 * H.nAct) / K ≤
        (Finset.univ.filter (fun i : Fin M => ∃ c : Fin K, (H.sc i).map σ = some c ∧ 2 ≤ c.1)).card := by
  classical
  let cnt : Fin K → ℕ := fun c => (Finset.univ.filter (fun i : Fin M => H.sc i = some c)).card
  have hsum : ∑ c : Fin K, cnt c = H.nAct := by
    unfold ActiveTFHost.nAct
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      cases H.sc i <;> simp
    · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (Option.some.inj (h1.2.symm.trans h2.2))
  have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨c0, _, hc0_min⟩ := Finset.exists_min_image Finset.univ cnt hne_univ
  have hne_er : (Finset.univ.erase c0 : Finset (Fin K)).Nonempty := by
    by_cases h0 : c0.1 = 0
    · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega, Finset.mem_univ _⟩⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega, Finset.mem_univ _⟩⟩
  obtain ⟨c1, hc1_mem, hc1_min⟩ := Finset.exists_min_image (Finset.univ.erase c0) cnt hne_er
  have hc01 : c0 ≠ c1 := (Finset.mem_erase.mp hc1_mem).1.symm
  have h2le : K * (cnt c0 + cnt c1) ≤ 2 * H.nAct := by
    have hrest_sum : ∑ c ∈ (Finset.univ.erase c0).erase c1, cnt c + cnt c0 + cnt c1 = H.nAct := by
      have h1 := Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ c0)
      have h2 := Finset.add_sum_erase (Finset.univ.erase c0) cnt hc1_mem
      omega
    have hrest_ge : (K - 2) * cnt c1 ≤ ∑ c ∈ (Finset.univ.erase c0).erase c1, cnt c := by
      have hcard : ((Finset.univ.erase c0).erase c1 : Finset (Fin K)).card = K - 2 := by
        rw [Finset.card_erase_of_mem hc1_mem, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_fin]; omega
      have hbound : ∑ c ∈ (Finset.univ.erase c0).erase c1, cnt c1 ≤ ∑ c ∈ (Finset.univ.erase c0).erase c1, cnt c :=
        Finset.sum_le_sum (fun c hc => hc1_min c (Finset.mem_erase.mp hc).2)
      rw [Finset.sum_const, smul_eq_mul, hcard] at hbound; exact hbound
    have hc0_le_c1 : cnt c0 ≤ cnt c1 := hc0_min c1 (Finset.mem_univ _)
    have hK2 : K = 2 + (K - 2) := by omega
    nlinarith
  have hlow_le : cnt c0 + cnt c1 ≤ (2 * H.nAct) / K :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2le)
  let z0 : Fin K := ⟨0, by omega⟩
  let z1 : Fin K := ⟨1, by omega⟩
  let σ1 : Fin K ≃ Fin K := Equiv.swap c0 z0
  let σ2 : Fin K ≃ Fin K := Equiv.swap (σ1 c1) z1
  let σ : Fin K ≃ Fin K := σ1.trans σ2
  have hσ_c0 : σ c0 = z0 := by
    dsimp only [σ, σ1, σ2, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    have hne : σ1 c1 ≠ z0 := fun h => hc01 (σ1.injective (by rw [Equiv.swap_apply_left]; exact h.symm))
    have hne01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hne01
  have hσ_c1 : σ c1 = z1 := by
    dsimp only [σ, σ1, σ2, Equiv.trans_apply]; exact Equiv.swap_apply_left _ _
  refine ⟨σ, ?_⟩
  let Hi := Finset.univ.filter (fun i : Fin M => ∃ c : Fin K, (H.sc i).map σ = some c ∧ 2 ≤ c.1)
  let Lo := Finset.univ.filter (fun i : Fin M => H.sc i = some c0 ∨ H.sc i = some c1)
  have hLo_le : Lo.card ≤ cnt c0 + cnt c1 := by
    have hsub : Lo ⊆ Finset.univ.filter (fun i => H.sc i = some c0) ∪ Finset.univ.filter (fun i => H.sc i = some c1) := by
      intro i hi; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      obtain ⟨_, h0 | h1⟩ := Finset.mem_filter.mp hi <;> [left; right] <;> exact ⟨Finset.mem_univ _, by assumption⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hAct_sub : Finset.univ.filter (fun i : Fin M => (H.sc i).isSome) ⊆ Hi ∪ Lo := by
    intro i hi; rw [Finset.mem_union]
    have hsome := (Finset.mem_filter.mp hi).2
    cases hsi : H.sc i with
    | none => simp [hsi] at hsome
    | some ci =>
      by_cases h0 : ci = c0
      · right; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl (by rw [hsi, h0])⟩
      · by_cases h1 : ci = c1
        · right; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (by rw [hsi, h1])⟩
        · left; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, σ ci, by simp [hsi], ?_⟩
          have hn0 : σ ci ≠ z0 := fun h => h0 (σ.injective (h.trans hσ_c0.symm))
          have hn1 : σ ci ≠ z1 := fun h => h1 (σ.injective (h.trans hσ_c1.symm))
          have hv0 : (σ ci).1 ≠ 0 := fun h => hn0 (Fin.ext h)
          have hv1 : (σ ci).1 ≠ 1 := fun h => hn1 (Fin.ext h)
          omega
  have hcard_le : H.nAct ≤ Hi.card + Lo.card :=
    le_trans (Finset.card_le_card hAct_sub) (Finset.card_union_le _ _)
  change H.nAct - (2 * H.nAct) / K ≤ Hi.card; omega

/-- **Algebraic Active-Blob Lift Inside Chung's Recursion, `∀ K ≥ 3`.**
    Given `ActiveTFHost M K` and `ActiveTFHost L (K - 2)`, constructs `ActiveTFHost (3*M + L) (K + 1)`
    with `nAct ≥ (HM.nAct - (2 * HM.nAct) / K) + HL.nAct` and `K_max = 3` preserved. -/
theorem chung_active_blob_step (M L K : ℕ) (hK : 3 ≤ K)
    (HM : ActiveTFHost M K) (HL : ActiveTFHost L (K - 2)) :
    ∃ H : ActiveTFHost (3 * M + L) (K + 1),
      (HM.nAct - (2 * HM.nAct) / K) + HL.nAct ≤ H.nAct := by
  classical
  obtain ⟨σ, hσ_cnt⟩ := exists_high_color_perm hK HM
  let HM' := HM.permuteColors σ
  let col := chungStepCol M L K (by omega) HM'.host HL.host
  have hspec := chung_tf_step_explicit M L K (by omega) HM'.host HM'.hsym HM'.htf HL.host HL.hsym HL.htf
  let scSum : (Fin 3 × Fin M) ⊕ Fin L → Option (Fin (K + 1)) := fun s =>
    match s with
    | Sum.inl (g, i) =>
      if g.1 = 0 then
        match HM'.sc i with
        | some c => if 2 ≤ c.1 then some ⟨c.1 + 1, by omega⟩ else none
        | none => none
      else none
    | Sum.inr d =>
      match HL.sc d with
      | some c => some ⟨c.1 + 3, by omega⟩
      | none => none
  let scNew : Fin (3 * M + L) → Option (Fin (K + 1)) := fun x => scSum (decode3ML M L x)
  have hscSum_ge3 : ∀ s c, scSum s = some c → 3 ≤ c.1 := by
    intro s c hsc; cases s with
    | inl p =>
      rcases p with ⟨g, i⟩; dsimp only [scSum] at hsc
      by_cases hg : g.1 = 0
      · simp only [hg, ↓reduceIte] at hsc
        cases hsi : HM'.sc i with
        | none => rw [hsi] at hsc; simp at hsc
        | some ci =>
          rw [hsi] at hsc; dsimp only at hsc
          by_cases h2 : 2 ≤ ci.1
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hsc
            have hv : ci.1 + 1 = c.1 := congrArg Fin.val hsc; omega
          · simp only [h2, ↓reduceIte] at hsc; simp at hsc
      · simp only [hg, ↓reduceIte] at hsc; simp at hsc
    | inr d =>
      dsimp only [scSum] at hsc
      cases hsd : HL.sc d with
      | none => rw [hsd] at hsc; simp at hsc
      | some cd =>
        rw [hsd] at hsc; dsimp only at hsc
        have hv : cd.1 + 3 = c.1 := congrArg Fin.val (Option.some.inj hsc); omega
  have hown : ∀ x y : Fin (3 * M + L), x ≠ y → ∀ c : Fin (K + 1),
      scNew x = some c → scNew y = some c → col x y ≠ c := by
    intro x y hxy c hx hy heq
    have hc3 := hscSum_ge3 _ c hx
    have hne : decode3ML M L x ≠ decode3ML M L y := fun h => hxy (decode3ML_inj M L h)
    dsimp only [col, chungStepCol, scNew] at heq hx hy
    generalize decode3ML M L x = sx at hne hx heq hc3
    generalize decode3ML M L y = sy at hne hy heq
    cases sx with
    | inl px =>
      cases sy with
      | inl py =>
        rcases px with ⟨gx, ix⟩; rcases py with ⟨gy, iy⟩
        dsimp only [scSum] at hx hy
        by_cases hgx : gx.1 = 0
        · by_cases hgy : gy.1 = 0
          · have hg_eq : gx = gy := Fin.ext (by omega)
            have hixy : ix ≠ iy := fun h => hne (by rw [hg_eq, h])
            simp only [hgx, hgy, ↓reduceIte] at hx hy
            cases hsx : HM'.sc ix with
            | none => rw [hsx] at hx; simp at hx
            | some cx =>
              cases hsy : HM'.sc iy with
              | none => rw [hsy] at hy; simp at hy
              | some cy =>
                rw [hsx] at hx; rw [hsy] at hy; dsimp only at hx hy
                by_cases h2x : 2 ≤ cx.1
                · by_cases h2y : 2 ≤ cy.1
                  · simp only [h2x, h2y, ↓reduceIte, Option.some.injEq] at hx hy
                    have hcxy : cx = cy := Fin.ext (by have := congrArg Fin.val (hx.trans hy.symm); dsimp at this; omega)
                    subst hcxy
                    dsimp only [chungSumCol] at heq; simp only [hixy, ↓reduceIte] at heq
                    by_cases hlt : (HM'.host ix iy).1 < 2
                    · simp only [hlt, ↓reduceDIte] at heq
                      have hv := congrArg Fin.val heq; dsimp at hv; have := (chungMapLow gx gy ⟨_, hlt⟩).2; omega
                    · simp only [hlt, ↓reduceDIte] at heq
                      have hv : (HM'.host ix iy).1 + 1 = c.1 := by simpa using congrArg Fin.val heq
                      have hv2 : cx.1 + 1 = c.1 := congrArg Fin.val hx
                      exact HM'.hown ix iy hixy cx hsx hsy (Fin.ext (by omega))
                  · simp only [h2y, ↓reduceIte] at hy; simp at hy
                · simp only [h2x, ↓reduceIte] at hx; simp at hx
          · simp only [hgy, ↓reduceIte] at hy; simp at hy
        · simp only [hgx, ↓reduceIte] at hx; simp at hx
      | inr dy =>
        dsimp only [chungSumCol] at heq
        have hv := congrArg Fin.val heq; dsimp at hv; have := (chungDCol px.1).2; omega
    | inr dx =>
      cases sy with
      | inl py =>
        dsimp only [chungSumCol] at heq
        have hv := congrArg Fin.val heq; dsimp at hv; have := (chungDCol py.1).2; omega
      | inr dy =>
        have hdxy : dx ≠ dy := fun h => hne (by rw [h])
        dsimp only [scSum] at hx hy
        cases hsx : HL.sc dx with
        | none => rw [hsx] at hx; simp at hx
        | some cx =>
          cases hsy : HL.sc dy with
          | none => rw [hsy] at hy; simp at hy
          | some cy =>
            rw [hsx] at hx; rw [hsy] at hy; dsimp only at hx hy
            have hcxy : cx = cy := Fin.ext (by have := congrArg Fin.val (Option.some.inj (hx.trans hy.symm)); dsimp at this; omega)
            subst hcxy
            dsimp only [chungSumCol] at heq
            have hv1 : (HL.host dx dy).1 + 3 = c.1 := by simpa using congrArg Fin.val heq
            have hv2 : cx.1 + 3 = c.1 := congrArg Fin.val (Option.some.inj hx)
            exact HL.hown dx dy hdxy cx hsx hsy (Fin.ext (by omega))
  have hcross : ∀ (h : Fin (3 * M + L)) (c : Fin (K + 1)), scNew h ≠ some c →
      (Finset.univ.filter (fun j : Fin (3 * M + L) => j ≠ h ∧ col h j = c ∧ scNew j = some c)).card ≤ 3 := by
    intro h c hnc
    by_cases hc3 : c.1 < 3
    · have hemp : Finset.univ.filter (fun j : Fin (3 * M + L) => j ≠ h ∧ col h j = c ∧ scNew j = some c) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hscj⟩; have := hscSum_ge3 _ c hscj; omega
      rw [hemp]; simp
    · let S := Finset.univ.filter (fun j : Fin (3 * M + L) => j ≠ h ∧ col h j = c ∧ scNew j = some c)
      cases hdh : decode3ML M L h with
      | inl ph =>
        rcases ph with ⟨gh, ih⟩
        let cM : Fin K := ⟨c.1 - 1, by omega⟩
        let SM := Finset.univ.filter (fun ij : Fin M => ij ≠ ih ∧ HM'.host ih ij = cM ∧ HM'.sc ij = some cM)
        have hproj : ∀ j ∈ S, ∃ ij : Fin M, decode3ML M L j = Sum.inl (⟨0, by omega⟩, ij) ∧ ij ∈ SM := by
          intro j hj; obtain ⟨_, hne, hcol, hscj⟩ := Finset.mem_filter.mp hj
          dsimp only [col, chungStepCol, scNew] at hcol hscj; rw [hdh] at hcol
          cases hdj : decode3ML M L j with
          | inr dj =>
            rw [hdj] at hcol; dsimp only [chungSumCol] at hcol
            have hv := congrArg Fin.val hcol; dsimp at hv; have := (chungDCol gh).2; omega
          | inl pj =>
            rcases pj with ⟨gj, ij⟩; rw [hdj] at hcol hscj; dsimp only [scSum] at hscj
            by_cases hgj : gj.1 = 0
            · have hgj0 : gj = ⟨0, by omega⟩ := Fin.ext hgj
              simp only [hgj, ↓reduceIte] at hscj
              cases hsj : HM'.sc ij with
              | none => rw [hsj] at hscj; simp at hscj
              | some cj =>
                rw [hsj] at hscj; dsimp only at hscj
                by_cases h2j : 2 ≤ cj.1
                · simp only [h2j, ↓reduceIte, Option.some.injEq] at hscj
                  have hcj : cj = cM := Fin.ext (by have := congrArg Fin.val hscj; dsimp [cM] at this ⊢; omega)
                  dsimp only [chungSumCol] at hcol
                  by_cases hij : ih = ij
                  · simp only [hij, ↓reduceIte] at hcol
                    have hv := congrArg Fin.val hcol; dsimp at hv; have := (chungDiag gh gj).2; omega
                  · simp only [hij, ↓reduceIte] at hcol
                    by_cases hlt : (HM'.host ih ij).1 < 2
                    · simp only [hlt, ↓reduceDIte] at hcol
                      have hv := congrArg Fin.val hcol; dsimp at hv; have := (chungMapLow gh gj ⟨_, hlt⟩).2; omega
                    · simp only [hlt, ↓reduceDIte] at hcol
                      have hhc : HM'.host ih ij = cM := Fin.ext (by have := congrArg Fin.val hcol; dsimp [cM] at this ⊢; omega)
                      exact ⟨ij, by rw [hgj0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hij, hhc, by rw [hsj, hcj]⟩⟩
                · simp only [h2j, ↓reduceIte] at hscj; simp at hscj
            · simp only [hgj, ↓reduceIte] at hscj; simp at hscj
        have hSM_le : SM.card ≤ 3 := by
          by_cases hih : HM'.sc ih = some cM
          · have hemp : SM = ∅ := by
              ext ij; simp only [SM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨hne, h1, h2⟩; exact HM'.hown ih ij hne.symm cM hih h2 h1
            rw [hemp]; simp
          · exact HM'.hcross ih cM hih
        let encA : Fin M → Fin (3 * M + L) := fun ij => ⟨ij.1, by omega⟩
        have hencA_dec : ∀ ij : Fin M, decode3ML M L (encA ij) = Sum.inl (⟨0, by omega⟩, ij) := by
          intro ij; unfold decode3ML encA
          simp only [show ij.1 < 3 * M by omega, ↓reduceDIte]
          congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp
          · exact Nat.div_eq_of_lt ij.2
          · exact Nat.mod_eq_of_lt ij.2
        have hS_sub : S ⊆ SM.image encA := by
          intro j hj; obtain ⟨ij, hdec, hij⟩ := hproj j hj
          rw [Finset.mem_image]; exact ⟨ij, hij, decode3ML_inj M L (by rw [hencA_dec, hdec])⟩
        exact le_trans (Finset.card_le_card hS_sub) (le_trans Finset.card_image_le hSM_le)
      | inr dh =>
        let cL : Fin (K - 2) := ⟨c.1 - 3, by omega⟩
        let SL := Finset.univ.filter (fun dj : Fin L => dj ≠ dh ∧ HL.host dh dj = cL ∧ HL.sc dj = some cL)
        have hdh_ne : HL.sc dh ≠ some cL := by
          intro heq; apply hnc; dsimp only [scNew]; rw [hdh]; dsimp only [scSum]; rw [heq]; dsimp only
          congr 1; apply Fin.ext; dsimp [cL]; omega
        let encD : Fin L → Fin (3 * M + L) := fun dj => ⟨3 * M + dj.1, by omega⟩
        have hencD_dec : ∀ dj : Fin L, decode3ML M L (encD dj) = Sum.inr dj := by
          intro dj; unfold decode3ML encD
          simp only [show ¬ (3 * M + dj.1 < 3 * M) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        have hS_sub : S ⊆ SL.image encD := by
          intro j hj; obtain ⟨_, hne, hcol, hscj⟩ := Finset.mem_filter.mp hj
          dsimp only [col, chungStepCol, scNew] at hcol hscj; rw [hdh] at hcol
          cases hdj : decode3ML M L j with
          | inl pj =>
            rw [hdj] at hcol; dsimp only [chungSumCol] at hcol
            have hv := congrArg Fin.val hcol; dsimp at hv; have := (chungDCol pj.1).2; omega
          | inr dj =>
            rw [hdj] at hcol hscj; dsimp only [chungSumCol] at hcol; dsimp only [scSum] at hscj
            have hne_d : dj ≠ dh := fun h => hne (decode3ML_inj M L (by rw [hdj, hdh, h]))
            have hhc : HL.host dh dj = cL := Fin.ext (by have := congrArg Fin.val hcol; dsimp [cL] at this ⊢; omega)
            cases hsj : HL.sc dj with
            | none => rw [hsj] at hscj; simp at hscj
            | some cj =>
              rw [hsj] at hscj; dsimp only at hscj
              have hcj : cj = cL := Fin.ext (by have := congrArg Fin.val (Option.some.inj hscj); dsimp [cL] at this ⊢; omega)
              rw [Finset.mem_image]
              exact ⟨dj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_d, hhc, by rw [hsj, hcj]⟩,
                     decode3ML_inj M L (by rw [hencD_dec, hdj])⟩
        exact le_trans (Finset.card_le_card hS_sub) (le_trans Finset.card_image_le (HL.hcross dh cL hdh_ne))
  let H : ActiveTFHost (3 * M + L) (K + 1) := ⟨col, hspec.1, hspec.2, scNew, hown, hcross⟩
  refine ⟨H, ?_⟩
  let HiM := Finset.univ.filter (fun i : Fin M => ∃ c : Fin K, HM'.sc i = some c ∧ 2 ≤ c.1)
  let ActL := Finset.univ.filter (fun d : Fin L => (HL.sc d).isSome)
  let encA : Fin M → Fin (3 * M + L) := fun i => ⟨i.1, by omega⟩
  let encD : Fin L → Fin (3 * M + L) := fun d => ⟨3 * M + d.1, by omega⟩
  have hA_inj : Function.Injective encA := fun a b h => Fin.ext (by simpa [encA] using congrArg Fin.val h)
  have hD_inj : Function.Injective encD := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [encD] at this; omega)
  have hdisj : Disjoint (HiM.image encA) (ActL.image encD) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hx2
    have := congrArg Fin.val hd; dsimp [encA, encD] at this; omega
  have hsub : HiM.image encA ∪ ActL.image encD ⊆ Finset.univ.filter (fun x : Fin (3 * M + L) => (scNew x).isSome) := by
    intro x hx; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, c, hsc, h2c⟩ := Finset.mem_filter.mp hi
      have hdec : decode3ML M L (encA i) = Sum.inl (⟨0, by omega⟩, i) := by
        unfold decode3ML encA; simp only [show i.1 < 3 * M by omega, ↓reduceDIte]
        congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp
        · exact Nat.div_eq_of_lt i.2
        · exact Nat.mod_eq_of_lt i.2
      dsimp only [scNew]; rw [hdec]; dsimp only [scSum]; simp [hsc, h2c]
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      have hsome := (Finset.mem_filter.mp hd).2
      have hdec : decode3ML M L (encD d) = Sum.inr d := by
        unfold decode3ML encD; simp only [show ¬ (3 * M + d.1 < 3 * M) by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      dsimp only [scNew]; rw [hdec]; dsimp only [scSum]
      cases hsd : HL.sc d with
      | none => rw [hsd] at hsome; simp at hsome
      | some _ => simp
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hA_inj,
      Finset.card_image_of_injective _ hD_inj] at hle
  change (HM.nAct - (2 * HM.nAct) / K) + ActL.card ≤ (Finset.univ.filter (fun x => (scNew x).isSome)).card
  have hHiM : HM.nAct - (2 * HM.nAct) / K ≤ HiM.card := hσ_cnt
  omega

def chungF2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 16
  | k + 4 => 3 * chungF2 (k + 3) + chungF2 (k + 1)

def chungAct : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 9 | 4 => 3 | 5 => 43
  | k + 6 => (chungAct (k + 5) - (2 * chungAct (k + 5)) / (k + 5)) + chungAct (k + 3)

lemma chungAct_pos : ∀ K : ℕ, 3 ≤ K → 3 ≤ chungAct K := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro hK
    match K with
    | 0 | 1 | 2 => omega
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | k + 6 =>
      unfold chungAct
      have h3 := ih (k + 3) (by omega) (by omega); omega

private def gg16Val (a b : ℕ) : ℕ :=
  if ha : a < 16 then if hb : b < 16 then (gg16 ⟨a, ha⟩ ⟨b, hb⟩).1 else 0 else 0

private def isAct9 (x : ℕ) : Bool := decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8 ∨ x = 9)

private def hostGG16 : ActiveTFHost 16 3 where
  host := gg16
  hsym := gg16_symm
  htf := gg16_triFree
  sc := fun i => if isAct9 i.1 then some (gg16 i ⟨15, by omega⟩) else none
  hown := by
    have h : allBin 4 0 (fun i => allBin 4 0 (fun j =>
        decide (i = j) || !isAct9 i || !isAct9 j ||
        decide (gg16Val i 15 ≠ gg16Val j 15) || decide (gg16Val i j ≠ gg16Val i 15))) = true := by decide
    intro i j hij c hi hj heq
    by_cases hi9 : isAct9 i.1 = true <;> by_cases hj9 : isAct9 j.1 = true
    · simp only [hi9, hj9, ↓reduceIte, Option.some.injEq] at hi hj
      have h1 := of_allBin 4 0 _ (of_allBin 4 0 _ h i.1 (Nat.zero_le _) i.2) j.1 (Nat.zero_le _) j.2
      have hne : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
      have hv1 : gg16Val i.1 15 = c.1 := by
        dsimp only [gg16Val]; simp only [i.2, show (15 : ℕ) < 16 by omega, ↓reduceDIte]; exact congrArg Fin.val hi
      have hv2 : gg16Val j.1 15 = c.1 := by
        dsimp only [gg16Val]; simp only [j.2, show (15 : ℕ) < 16 by omega, ↓reduceDIte]; exact congrArg Fin.val hj
      have hv3 : gg16Val i.1 j.1 = c.1 := by
        dsimp only [gg16Val]; simp only [i.2, j.2, ↓reduceDIte]; exact congrArg Fin.val heq
      simp [hne, hi9, hj9, hv1, hv2, hv3] at h1
    · simp [hj9] at hj
    · simp [hi9] at hi
    · simp [hi9] at hi
  hcross := by
    have hall : allBin 4 0 (fun h => allBin 2 0 (fun c =>
        decide (c ≥ 3) || (isAct9 h && decide (gg16Val h 15 = c)) ||
        decide (countBin 4 0 (fun j => isAct9 j && decide (j ≠ h) && decide (gg16Val j 15 = c) && decide (gg16Val h j = c)) ≤ 3))) = true := by
      decide
    intro h c hnc
    have hh := of_allBin 2 0 _ (of_allBin 4 0 _ hall h.1 (Nat.zero_le _) h.2) c.1 (Nat.zero_le _) (by omega)
    have hnc3 : ¬ (c.1 ≥ 3) := by omega
    have hnot : (isAct9 h.1 && decide (gg16Val h.1 15 = c.1)) = false := by
      by_cases h9 : isAct9 h.1 = true
      · simp only [h9, Bool.true_and, decide_eq_false_iff_not]; intro heq; apply hnc
        simp only [h9, ↓reduceIte, Option.some.injEq]; apply Fin.ext
        dsimp only [gg16Val] at heq; simp only [h.2, show (15 : ℕ) < 16 by omega, ↓reduceDIte] at heq; exact heq
      · simp [h9]
    simp only [hnc3, decide_false, hnot, Bool.false_or, decide_eq_true_eq] at hh
    rw [countBin_eq_card, Nat.zero_add] at hh
    let S1 := Finset.univ.filter (fun j : Fin 16 => j ≠ h ∧ gg16 h j = c ∧ (if isAct9 j.1 then some (gg16 j ⟨15, by omega⟩) else none) = some c)
    let S2 := (Finset.Ico 0 (2 ^ 4)).filter (fun j => (isAct9 j && decide (j ≠ h.1) && decide (gg16Val j 15 = c.1) && decide (gg16Val h.1 j = c.1)) = true)
    have himg : S1.image Fin.val ⊆ S2 := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hne, hcol, hsc⟩ := Finset.mem_filter.mp hj
      by_cases hj9 : isAct9 j.1 = true
      · simp only [hj9, ↓reduceIte, Option.some.injEq] at hsc
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hj9, fun e => hne (Fin.ext e)⟩, ?_⟩, ?_⟩
        · dsimp only [gg16Val]; simp only [j.2, show (15 : ℕ) < 16 by omega, ↓reduceDIte]; exact congrArg Fin.val hsc
        · dsimp only [gg16Val]; simp only [h.2, j.2, ↓reduceDIte]; exact congrArg Fin.val hcol
      · simp [hj9] at hsc
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hle
    exact le_trans hle hh

private lemma hostGG16_nAct : hostGG16.nAct = 9 := by
  have h1 : countBin 4 0 isAct9 = 9 := by decide
  rw [countBin_eq_card, Nat.zero_add] at h1
  let S1 := Finset.univ.filter (fun i : Fin 16 => (hostGG16.sc i).isSome = true)
  have himg : S1.image Fin.val = (Finset.Ico 0 (2 ^ 4)).filter (fun k => isAct9 k = true) := by
    ext x; simp only [S1, hostGG16, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
      by_cases h9 : isAct9 i.1 = true
      · exact h9
      · simp [h9] at hi
    · rintro ⟨⟨_, hx⟩, h9⟩
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩; simp [h9]
  change S1.card = 9
  rw [← Finset.card_image_of_injective S1 Fin.val_injective, himg, h1]

private def hostK2 : ActiveTFHost 2 1 where
  host := fun _ _ => 0
  hsym := fun _ _ => rfl
  htf := fun u v w h1 h2 h3 _ => by omega
  sc := fun _ => none
  hown := fun _ _ _ _ h => by simp at h
  hcross := fun _ _ _ => by simp

private def hostChung155 : ActiveTFHost 155 5 where
  host := chung155
  hsym := chung155_symm
  htf := chung155_triFree
  sc := fun i => if hi : i.1 < 43 then some (chung155_sc ⟨i.1, hi⟩) else none
  hown := by
    intro i j hij c hi hj
    by_cases h1 : i.1 < 43 <;> by_cases h2 : j.1 < 43
    · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hi hj
      have hne : (⟨i.1, h1⟩ : Fin 43) ≠ ⟨j.1, h2⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      have := chung155_own_indep ⟨i.1, h1⟩ ⟨j.1, h2⟩ hne (hi.trans hj.symm)
      rw [← hi]; exact this
    · simp [h2] at hj
    · simp [h1] at hi
    · simp [h1] at hi
  hcross := by
    intro h c hnc
    have hnc' : ∀ hi : h.1 < 43, chung155_sc ⟨h.1, hi⟩ ≠ c := fun hi heq => by apply hnc; simp [hi, heq]
    have hle := chung155_cross_le h c hnc'
    let S1 := Finset.univ.filter (fun j : Fin 155 => j ≠ h ∧ chung155 h j = c ∧
      (if hi : j.1 < 43 then some (chung155_sc ⟨j.1, hi⟩) else none) = some c)
    let S2 := Finset.univ.filter (fun j : Fin 43 => j.1 ≠ h.1 ∧ chung155 h ⟨j.1, by omega⟩ = c ∧ chung155_sc j = c)
    have hsub : S1 ⊆ S2.image (fun j : Fin 43 => (⟨j.1, by omega⟩ : Fin 155)) := by
      intro j hj; obtain ⟨_, hne, hcol, hsc⟩ := Finset.mem_filter.mp hj
      by_cases h43 : j.1 < 43
      · simp only [h43, ↓reduceDIte, Option.some.injEq] at hsc
        rw [Finset.mem_image]
        exact ⟨⟨j.1, h43⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => hne (Fin.ext e), hcol, hsc⟩, rfl⟩
      · simp [h43] at hsc
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hle)

private lemma hostChung155_nAct : hostChung155.nAct = 43 := by
  let S1 := Finset.univ.filter (fun i : Fin 155 => (hostChung155.sc i).isSome = true)
  have hbij : S1.image Fin.val = Finset.range 43 := by
    ext x; simp only [S1, hostChung155, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h43 : i.1 < 43
      · exact h43
      · simp [h43] at hi
    · intro hx; refine ⟨⟨x, by omega⟩, ?_, rfl⟩; simp [hx]
  change S1.card = 43
  rw [← Finset.card_image_of_injective S1 Fin.val_injective, hbij, Finset.card_range]

private lemma chung_active_tower : ∀ K : ℕ, 3 ≤ K →
    ∃ H : ActiveTFHost (chungF2 K) K, chungAct K ≤ H.nAct := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro hK
    match K with
    | 0 | 1 | 2 => omega
    | 3 =>
      dsimp only [chungF2, chungAct]
      exact ⟨hostGG16, by rw [hostGG16_nAct]⟩
    | 4 =>
      dsimp only [chungF2, chungAct]
      obtain ⟨H4, h4⟩ := chung_active_blob_step 16 2 3 (by omega) hostGG16 hostK2
      rw [hostGG16_nAct] at h4
      exact ⟨H4, by omega⟩
    | 5 =>
      dsimp only [chungF2, chungAct]
      exact ⟨hostChung155, by rw [hostChung155_nAct]⟩
    | k + 6 =>
      obtain ⟨HM, hM⟩ := ih (k + 5) (by omega) (by omega)
      obtain ⟨HL, hL⟩ := ih (k + 3) (by omega) (by omega)
      obtain ⟨H, hH⟩ := chung_active_blob_step (chungF2 (k + 5)) (chungF2 (k + 3)) (k + 5) (by omega) HM HL
      refine ⟨H, ?_⟩
      dsimp only [chungAct]
      have hmono : chungAct (k + 5) - (2 * chungAct (k + 5)) / (k + 5) ≤ HM.nAct - (2 * HM.nAct) / (k + 5) := by
        set a := chungAct (k + 5); set b := HM.nAct; set D := k + 5
        have hdiv : (2 * b) / D ≤ (2 * a) / D + (b - a) := by
          have h1 : 2 * b = 2 * a + 2 * (b - a) := by omega
          have h2 : 2 * (b - a) ≤ D * (b - a) := Nat.mul_le_mul_right _ (by omega)
          have h3 : 2 * b < ((2 * a) / D + (b - a) + 1) * D := by
            have hrem := Nat.lt_mul_div_succ (2 * a) (show 0 < D by omega); nlinarith
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (show 0 < D by omega)).mpr h3)
        omega
      exact le_trans (Nat.add_le_add hmono hL) hH

/-- **All-`k` Circular-Arc Chung Fan Ramsey Tower, `∀ k ≥ 4, ∀ n ≥ 7`.** -/
theorem fan_ramsey_all_k_circular_arc (k n : ℕ) (hk : 4 ≤ k) (hn : 7 ≤ n) :
    let m := (n - 1) / 3
    let b := (5 * n + Nat.sqrt (37 * n * n) - 4) / 6
    ∃ nAct : ℕ, chungAct (k - 1) ≤ nAct ∧ nAct ≤ chungF2 (k - 1) ∧
      ∃ col : Fin (nAct * (m + b) + (chungF2 (k - 1) - nAct) * (2 * n)) →
              Fin (nAct * (m + b) + (chungF2 (k - 1) - nAct) * (2 * n)) → Fin k,
        IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoFanK _ k col c n := by
  intro m b
  obtain ⟨H, hH⟩ := chung_active_tower (k - 1) (by omega)
  obtain ⟨host', sc', hnle, hsym', htf', hown', hcross'⟩ := activeTFHost_to_ordered H
  obtain ⟨hm, hb, hs, hKm, hq⟩ := kmax3_quad n hn
  obtain ⟨col, hsym, hnf⟩ := fan_ramsey_tf_circular_blowup (chungF2 (k - 1)) H.nAct (k - 1) 3 n m b
    hnle (by omega) hm hb hs hq (by omega) hKm host' hsym' htf' sc' hown' hcross'
  refine ⟨H.nAct, hH, hnle,
          fun u v => ⟨(col u v).1, by omega⟩,
          fun u v => Fin.ext (by simpa using congrArg Fin.val (hsym u v)),
          fun c ⟨f, hfi, hff⟩ => hnf ⟨c.1, by omega⟩ ⟨f, hfi, fun i =>
            ⟨Fin.ext (by simpa using congrArg Fin.val (hff i).1),
             Fin.ext (by simpa using congrArg Fin.val (hff i).2.1),
             Fin.ext (by simpa using congrArg Fin.val (hff i).2.2)⟩⟩⟩

/-- **All-`k` Circular-Arc Odd-Wheel Ramsey Tower, `∀ k ≥ 4, ∀ m ≥ 7`.** -/
theorem odd_wheel_ramsey_all_k_circular_arc (k m : ℕ) (hk : 4 ≤ k) (hm : 7 ≤ m) :
    let a := (m - 1) / 3
    let b := (5 * m + Nat.sqrt (37 * m * m) - 4) / 6
    ∃ nAct : ℕ, chungAct (k - 1) ≤ nAct ∧ nAct ≤ chungF2 (k - 1) ∧
      ∃ col : Fin (nAct * (a + b) + (chungF2 (k - 1) - nAct) * (2 * m)) →
              Fin (nAct * (a + b) + (chungF2 (k - 1) - nAct) * (2 * m)) → Fin k,
        IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoWheelK _ k col c (2 * m) := by
  intro a b
  obtain ⟨nAct, h1, h2, col, hsym, hnf⟩ := fan_ramsey_all_k_circular_arc k m hk hm
  exact ⟨nAct, h1, h2, col, hsym, fun c => no_mono_wheel_of_no_mono_fan (hnf c)⟩

end CircularArc

#print axioms CircularArc.chung_active_blob_step
#print axioms CircularArc.fan_ramsey_all_k_circular_arc
#print axioms CircularArc.odd_wheel_ramsey_all_k_circular_arc

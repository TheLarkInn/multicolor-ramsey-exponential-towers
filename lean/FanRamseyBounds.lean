import Mathlib

/-!
# Lower bounds for two- and three-color fan Ramsey numbers

`F_n = K_1 + n K_2` is the fan on `2n + 1` vertices. Each theorem exhibits a symmetric
coloring of `K_N` without a monochromatic fan, which gives the bound `N + 1`.

1. `fan_ramsey_32_over_7`         `n ≥ 7`:       `R(F_n, F_n) ≥ 4n + ⌊4n/7⌋ + 1`
2. `fan_ramsey_circulant_master`  parametric circular-arc coloring of `K_{2S + 2T}`
3. `fan_ramsey_3_plus_sqrt3`      `n ≥ 5`:       `R(F_n, F_n) ≥ 3n + ⌊√(3n²)⌋ - 2`
4. `fan_ramsey_offdiag_sqrt`      `4 ≤ m ≤ n`:   `R(F_m, F_n) ≥ 3n + ⌊√(n² + 2m²)⌋ - 3`
5. `fan_ramsey_3color_offdiag`    three colors, arbitrary fan sizes
6. `fan_ramsey_3color_15n_odd`    odd `n`:       `R_3(F_n) ≥ 15n + 1`

Prior work: the constant `3 + √3` is due to DeBiasio and Wimbish (arXiv:2603.27110), and
Mi and Wang (arXiv:2612.12879) prove the matching asymptotic upper bound. The 16-vertex host
in items 5 and 6 is the Greenwood–Gleason coloring (1955).

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace FanRamsey

def HasMonoFan (N : ℕ) (col : Fin N → Fin N → Bool) (b : Bool) (m : ℕ) : Prop :=
  ∃ f : Fin (2 * m + 1) → Fin N,
    Function.Injective f ∧
    ∀ i : Fin m,
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) = b ∧
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = b ∧
      col (f ⟨2 * i.1 + 1, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = b

def IsSymmetric (N : ℕ) (col : Fin N → Fin N → Bool) : Prop :=
  ∀ u v : Fin N, col u v = col v u

lemma no_mono_fan_of_deg_lt {N m : ℕ} {col : Fin N → Fin N → Bool} {b : Bool}
    (hdeg : ∀ hub : Fin N,
      (Finset.univ.filter (fun u : Fin N => u ≠ hub ∧ col hub u = b)).card < 2 * m) :
    ¬ HasMonoFan N col b m := by
  rintro ⟨f, hinj, hcol⟩
  let hub := f ⟨0, by omega⟩
  let S := Finset.univ.filter (fun u : Fin N => u ≠ hub ∧ col hub u = b)
  let g : Fin (2 * m) → Fin N := fun k => f ⟨k.1 + 1, by omega⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h1 : x.1 + 1 = y.1 + 1 := by simpa using congrArg Fin.val (hinj hxy)
    exact Fin.ext (by omega)
  have hg_mem : ∀ k : Fin (2 * m), g k ∈ S := by
    intro k
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro heq
      have h1 : k.1 + 1 = 0 := by simpa [g, hub] using congrArg Fin.val (hinj heq)
      omega
    · have hc := hcol ⟨k.1 / 2, by omega⟩
      by_cases hpar : k.1 % 2 = 0
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (k.1 / 2) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [g, hub, heq] using hc.1
      · have heq : (⟨k.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (k.1 / 2) + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [g, hub, heq] using hc.2.1
  have hcard : 2 * m ≤ S.card := by
    have h1 : (Finset.univ.image g).card ≤ S.card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr (fun k _ => hg_mem k))
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at h1
    exact h1
  exact absurd hcard (not_le_of_gt (hdeg hub))

lemma no_mono_fan_of_vertex_cover {N m : ℕ} {col : Fin N → Fin N → Bool} {b : Bool}
    (hvc : ∀ hub : Fin N, ∃ U : Finset (Fin N),
      U.card < m ∧
      ∀ u v : Fin N, u ≠ hub → v ≠ hub → u ≠ v →
        col hub u = b → col hub v = b → col u v = b → u ∈ U ∨ v ∈ U) :
    ¬ HasMonoFan N col b m := by
  rintro ⟨f, hinj, hcol⟩
  let hub := f ⟨0, by omega⟩
  obtain ⟨U, hUcard, hUcov⟩ := hvc hub
  have hedge : ∀ i : Fin m,
      f ⟨2 * i.1 + 1, by omega⟩ ∈ U ∨ f ⟨2 * i.1 + 2, by omega⟩ ∈ U := by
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
    if f ⟨2 * i.1 + 1, by omega⟩ ∈ U then f ⟨2 * i.1 + 1, by omega⟩
    else f ⟨2 * i.1 + 2, by omega⟩
  have hpick_mem : ∀ i : Fin m, pick i ∈ U := by
    intro i; dsimp [pick]; split_ifs with h
    · exact h
    · exact (hedge i).resolve_left h
  have hpick_inj : Function.Injective pick := by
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
      Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hpick_mem i))
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin] at h1
    exact h1
  exact absurd hcard (not_le_of_gt hUcard)

def circArc (S T D : ℕ) (u : Fin S) (v : Fin T) : Bool :=
  decide ((v.1 * S + (S - 1 - u.1) * T) % (S * T) < D)

lemma circArc_quot_v_inj (S T c : ℕ) (hS : 0 < S) (_hT : 0 < T) :
    Function.Injective (fun v : Fin T => ((v.1 * S + c) % (S * T)) / S) := by
  intro v1 v2 hq
  have hmod : ∀ v : Fin T, ((v.1 * S + c) % (S * T)) % S = c % S := fun v => by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right S T), Nat.mul_add_mod_self_right]
  have hval : (v1.1 * S + c) % (S * T) = (v2.1 * S + c) % (S * T) := by
    have e1 := Nat.div_add_mod ((v1.1 * S + c) % (S * T)) S
    have e2 := Nat.div_add_mod ((v2.1 * S + c) % (S * T)) S
    have m1 := hmod v1
    have m2 := hmod v2
    have hq' : S * (((v1.1 * S + c) % (S * T)) / S) = S * (((v2.1 * S + c) % (S * T)) / S) :=
      congrArg (S * ·) hq
    omega
  have hlt_eq : ∀ a b : Fin T, a.1 < b.1 →
      (a.1 * S + c) % (S * T) = (b.1 * S + c) % (S * T) → False := by
    intro a b hab hm
    have e1 := Nat.div_add_mod (a.1 * S + c) (S * T)
    have e2 := Nat.div_add_mod (b.1 * S + c) (S * T)
    have ha_lt_b : a.1 * S + c < b.1 * S + c := by nlinarith
    have hq12 : (a.1 * S + c) / (S * T) < (b.1 * S + c) / (S * T) := by
      by_contra hge
      have hge' : (b.1 * S + c) / (S * T) ≤ (a.1 * S + c) / (S * T) := by omega
      have : S * T * ((b.1 * S + c) / (S * T)) ≤ S * T * ((a.1 * S + c) / (S * T)) :=
        Nat.mul_le_mul_left (S * T) hge'
      omega
    have hstep : S * T * ((a.1 * S + c) / (S * T) + 1) ≤ S * T * ((b.1 * S + c) / (S * T)) :=
      Nat.mul_le_mul_left (S * T) hq12
    have hdiff_ge : S * T + (a.1 * S + c) ≤ b.1 * S + c := by nlinarith
    have hb : b.1 < T := b.2
    nlinarith
  rcases lt_trichotomy v1.1 v2.1 with h | h | h
  · exact (hlt_eq v1 v2 h hval).elim
  · exact Fin.ext h
  · exact (hlt_eq v2 v1 h hval.symm).elim

lemma circArc_quot_u_inj (S T : ℕ) (hS : 0 < S) (hT : 0 < T) (v : Fin T) :
    Function.Injective (fun u : Fin S => ((v.1 * S + (S - 1 - u.1) * T) % (S * T)) / T) := by
  intro u1 u2 hq
  let rev : Fin S → Fin S := fun u => ⟨S - 1 - u.1, by omega⟩
  have hrev_inj : Function.Injective rev := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [rev] at this; omega)
  have hcomm : ∀ u : Fin S,
      ((v.1 * S + (S - 1 - u.1) * T) % (S * T)) / T =
      (((rev u).1 * T + v.1 * S) % (T * S)) / T := fun u => by
    have hm : S * T = T * S := Nat.mul_comm S T
    have ha : v.1 * S + (S - 1 - u.1) * T = (rev u).1 * T + v.1 * S := by dsimp [rev]; ring
    rw [hm, ha]
  have hq' : (((rev u1).1 * T + v.1 * S) % (T * S)) / T =
             (((rev u2).1 * T + v.1 * S) % (T * S)) / T := by
    rw [← hcomm u1, ← hcomm u2]; exact hq
  exact hrev_inj (circArc_quot_v_inj T S (v.1 * S) hT hS hq')

lemma circArc_red_deg_X_le {S T D k : ℕ} (hS : 0 < S) (hT : 0 < T)
    (hD : D ≤ S * k) (u : Fin S) :
    (Finset.univ.filter (fun v : Fin T => circArc S T D u v = true)).card ≤ k := by
  let q : Fin T → ℕ := fun v => ((v.1 * S + (S - 1 - u.1) * T) % (S * T)) / S
  have hq_inj : Function.Injective q := circArc_quot_v_inj S T ((S - 1 - u.1) * T) hS hT
  have hsub : (Finset.univ.filter (fun v : Fin T => circArc S T D u v = true)).image q ⊆ Finset.range k := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv; rw [Finset.mem_range]
    have hlt : (v.1 * S + (S - 1 - u.1) * T) % (S * T) < D := by simpa [circArc] using hv.2
    have hlt2 : (v.1 * S + (S - 1 - u.1) * T) % (S * T) < k * S := by nlinarith
    exact (Nat.div_lt_iff_lt_mul hS).mpr hlt2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hq_inj, Finset.card_range] at hc
  exact hc

lemma circArc_blue_deg_X_le {S T D l : ℕ} (hS : 0 < S) (hT : 0 < T)
    (hD : S * l ≤ D) (u : Fin S) :
    (Finset.univ.filter (fun v : Fin T => circArc S T D u v = false)).card ≤ T - l := by
  let q : Fin T → ℕ := fun v => ((v.1 * S + (S - 1 - u.1) * T) % (S * T)) / S
  have hq_inj : Function.Injective q := circArc_quot_v_inj S T ((S - 1 - u.1) * T) hS hT
  have hsub : (Finset.univ.filter (fun v : Fin T => circArc S T D u v = false)).image q ⊆ Finset.Ico l T := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv; rw [Finset.mem_Ico]
    have hge : D ≤ (v.1 * S + (S - 1 - u.1) * T) % (S * T) := by
      have : ¬ ((v.1 * S + (S - 1 - u.1) * T) % (S * T) < D) := by simpa [circArc] using hv.2
      omega
    refine ⟨?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hS).mpr (by rw [Nat.mul_comm]; exact le_trans hD hge)
    · have hm : (v.1 * S + (S - 1 - u.1) * T) % (S * T) < T * S := by
        have h0 := Nat.mod_lt (v.1 * S + (S - 1 - u.1) * T) (Nat.mul_pos hS hT); exact lt_of_lt_of_eq h0 (Nat.mul_comm S T)
      exact (Nat.div_lt_iff_lt_mul hS).mpr hm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hq_inj, Nat.card_Ico] at hc
  exact hc

lemma circArc_red_deg_K_le {S T D k : ℕ} (hS : 0 < S) (hT : 0 < T)
    (hD : D ≤ T * k) (v : Fin T) :
    (Finset.univ.filter (fun u : Fin S => circArc S T D u v = true)).card ≤ k := by
  let q : Fin S → ℕ := fun u => ((v.1 * S + (S - 1 - u.1) * T) % (S * T)) / T
  have hq_inj : Function.Injective q := circArc_quot_u_inj S T hS hT v
  have hsub : (Finset.univ.filter (fun u : Fin S => circArc S T D u v = true)).image q ⊆ Finset.range k := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu; rw [Finset.mem_range]
    have hlt : (v.1 * S + (S - 1 - u.1) * T) % (S * T) < D := by simpa [circArc] using hu.2
    have hlt2 : (v.1 * S + (S - 1 - u.1) * T) % (S * T) < k * T := by nlinarith
    exact (Nat.div_lt_iff_lt_mul hT).mpr hlt2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hq_inj, Finset.card_range] at hc
  exact hc

lemma circArc_blue_deg_K_le {S T D l : ℕ} (hS : 0 < S) (hT : 0 < T)
    (hD : T * l ≤ D) (v : Fin T) :
    (Finset.univ.filter (fun u : Fin S => circArc S T D u v = false)).card ≤ S - l := by
  let q : Fin S → ℕ := fun u => ((v.1 * S + (S - 1 - u.1) * T) % (S * T)) / T
  have hq_inj : Function.Injective q := circArc_quot_u_inj S T hS hT v
  have hsub : (Finset.univ.filter (fun u : Fin S => circArc S T D u v = false)).image q ⊆ Finset.Ico l S := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu; rw [Finset.mem_Ico]
    have hge : D ≤ (v.1 * S + (S - 1 - u.1) * T) % (S * T) := by
      have : ¬ ((v.1 * S + (S - 1 - u.1) * T) % (S * T) < D) := by simpa [circArc] using hu.2
      omega
    refine ⟨?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hT).mpr (by rw [Nat.mul_comm]; exact le_trans hD hge)
    · exact (Nat.div_lt_iff_lt_mul hT).mpr (Nat.mod_lt _ (Nat.mul_pos hS hT))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hq_inj, Nat.card_Ico] at hc
  exact hc

def circCol (S T D : ℕ) (a b : Fin (2 * S + 2 * T)) : Bool :=
  if ha1 : a.1 < S then
    if hb1 : b.1 < S then true
    else if hb2 : b.1 < 2 * S then false
    else if hb3 : b.1 < 2 * S + T then circArc S T D ⟨a.1, ha1⟩ ⟨b.1 - 2 * S, by omega⟩
    else false
  else if ha2 : a.1 < 2 * S then
    if hb1 : b.1 < S then false
    else if hb2 : b.1 < 2 * S then true
    else if hb3 : b.1 < 2 * S + T then false
    else circArc S T D ⟨a.1 - S, by omega⟩ ⟨b.1 - (2 * S + T), by omega⟩
  else if ha3 : a.1 < 2 * S + T then
    if hb1 : b.1 < S then circArc S T D ⟨b.1, hb1⟩ ⟨a.1 - 2 * S, by omega⟩
    else if hb2 : b.1 < 2 * S then false
    else true
  else
    if hb1 : b.1 < S then false
    else if hb2 : b.1 < 2 * S then circArc S T D ⟨b.1 - S, by omega⟩ ⟨a.1 - (2 * S + T), by omega⟩
    else true

lemma circCol_symm (S T D : ℕ) : IsSymmetric (2 * S + 2 * T) (circCol S T D) := by
  intro a b; unfold circCol; split_ifs <;> rfl

lemma card_fin_ico_le {N : ℕ} (lo hi : ℕ) :
    (Finset.univ.filter (fun v : Fin N => lo ≤ v.1 ∧ v.1 < hi)).card ≤ hi - lo := by
  have h := Finset.card_le_card
    (s := (Finset.univ.filter (fun v : Fin N => lo ≤ v.1 ∧ v.1 < hi)).image Fin.val)
    (t := Finset.Ico lo hi) (by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv; exact Finset.mem_Ico.mpr hv.2)
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h
  exact h

/-- Helper: cardinality of a filtered interval with `a` erased is at most `hi - lo - 1`. -/
lemma card_fin_ico_erase_le {N : ℕ} (lo hi : ℕ) (a : Fin N) (ha : lo ≤ a.1 ∧ a.1 < hi) :
    (Finset.univ.filter (fun b : Fin N => b ≠ a ∧ lo ≤ b.1 ∧ b.1 < hi)).card ≤ hi - lo - 1 := by
  let I := Finset.univ.filter (fun b : Fin N => lo ≤ b.1 ∧ b.1 < hi)
  have h1 : Finset.univ.filter (fun b : Fin N => b ≠ a ∧ lo ≤ b.1 ∧ b.1 < hi) ⊆ I.erase a := by
    intro b hb; rw [Finset.mem_erase, Finset.mem_filter]; rw [Finset.mem_filter] at hb
    exact ⟨hb.2.1, Finset.mem_univ _, hb.2.2⟩
  have ham : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have h2 : I.card ≤ hi - lo := card_fin_ico_le (N := N) lo hi
  have h3 : (I.erase a).card = I.card - 1 := Finset.card_erase_of_mem ham
  have h4 : (Finset.univ.filter (fun b : Fin N => b ≠ a ∧ lo ≤ b.1 ∧ b.1 < hi)).card ≤ (I.erase a).card := Finset.card_le_card h1
  omega

/-- Helper: projecting an interval `[off, off + M)` inside `Fin N` into `Fin M` preserves filter cardinality. -/
lemma card_shifted_filter_le {N M : ℕ} (off : ℕ) (hM : 0 < M) (P : Fin M → Bool) (val : Bool) :
    (Finset.univ.filter (fun b : Fin N => ∃ h : off ≤ b.1 ∧ b.1 < off + M, P ⟨b.1 - off, by omega⟩ = val)).card ≤
    (Finset.univ.filter (fun v : Fin M => P v = val)).card := by
  let proj : Fin N → Fin M := fun b => if h : off ≤ b.1 ∧ b.1 < off + M then ⟨b.1 - off, by omega⟩ else ⟨0, hM⟩
  let S := Finset.univ.filter (fun b : Fin N => ∃ h : off ≤ b.1 ∧ b.1 < off + M, P ⟨b.1 - off, by omega⟩ = val)
  have hinj : Set.InjOn proj S := by
    intro b1 hb1 b2 hb2 hpeq
    rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
    rcases hb1.2 with ⟨h1, _⟩
    rcases hb2.2 with ⟨h2, _⟩
    simp only [proj, h1, h2] at hpeq
    have hv : b1.1 - off = b2.1 - off := by simpa using congrArg Fin.val hpeq
    exact Fin.ext (by omega)
  have himg : S.image proj ⊆ Finset.univ.filter (fun v : Fin M => P v = val) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    rw [Finset.mem_filter] at hb ⊢
    rcases hb.2 with ⟨h1, hp⟩
    simp only [proj, h1]
    exact ⟨Finset.mem_univ _, hp⟩
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj] at hc
  exact hc

/-- **Master Circular-Arc Theorem.**
    For any `n, m, S, T, D : ℕ` satisfying the four elementary inequalities,
    `circCol S T D` is a symmetric 2-coloring of `K_{2*S + 2*T}` avoiding red `F_n` and blue `F_m`. -/
theorem fan_ramsey_circulant_master
    (n m S T D : ℕ)
    (hS : 0 < S) (hT : 0 < T) (hm : 0 < m)
    (hSn : S ≤ 2 * n) (hTn : T ≤ n) (hTm : T < m)
    (hR1 : D ≤ S * (2 * n - S))
    (hR2 : D ≤ T * (2 * n - 2 * T))
    (hB1 : S * (2 * T + 1 - m) ≤ D)
    (hB2 : T * (S + 1 - m) ≤ D) :
    IsSymmetric (2 * S + 2 * T) (circCol S T D) ∧
    ¬ HasMonoFan (2 * S + 2 * T) (circCol S T D) true n ∧
    ¬ HasMonoFan (2 * S + 2 * T) (circCol S T D) false m := by
  refine ⟨circCol_symm S T D, ?_, ?_⟩
  · apply no_mono_fan_of_deg_lt
    intro a
    let N := 2 * S + 2 * T
    let R := Finset.univ.filter (fun b : Fin N => b ≠ a ∧ circCol S T D a b = true)
    by_cases ha1 : a.1 < S
    · let R1 := Finset.univ.filter (fun b : Fin N => b ≠ a ∧ 0 ≤ b.1 ∧ b.1 < S)
      let R2 := Finset.univ.filter (fun b : Fin N =>
        ∃ h : 2 * S ≤ b.1 ∧ b.1 < 2 * S + T, circArc S T D ⟨a.1, ha1⟩ ⟨b.1 - 2 * S, by omega⟩ = true)
      have hsub : R ⊆ R1 ∪ R2 := by
        intro b hb; rw [Finset.mem_filter] at hb
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        have hc := hb.2.2; unfold circCol at hc; simp only [ha1, dite_true] at hc
        by_cases hb1 : b.1 < S
        · left; exact ⟨Finset.mem_univ _, hb.2.1, Nat.zero_le _, hb1⟩
        · simp only [hb1, dite_false] at hc
          by_cases hb2 : b.1 < 2 * S
          · simp only [hb2, dite_true] at hc; exact absurd hc (by decide)
          · simp only [hb2, dite_false] at hc
            by_cases hb3 : b.1 < 2 * S + T
            · simp only [hb3, dite_true] at hc; right; exact ⟨Finset.mem_univ _, ⟨by omega, hb3⟩, hc⟩
            · simp only [hb3, dite_false] at hc; exact absurd hc (by decide)
      have hR1c : R1.card ≤ S - 0 - 1 := card_fin_ico_erase_le (N := N) 0 S a ⟨Nat.zero_le _, ha1⟩
      have hR2c : R2.card ≤ 2 * n - S := le_trans (card_shifted_filter_le (N := N) (2 * S) hT (circArc S T D ⟨a.1, ha1⟩) true)
        (circArc_red_deg_X_le hS hT hR1 ⟨a.1, ha1⟩)
      have htot : R.card ≤ R1.card + R2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le R1 R2)
      change R.card < 2 * n; omega
    · by_cases ha2 : a.1 < 2 * S
      · let R1 := Finset.univ.filter (fun b : Fin N => b ≠ a ∧ S ≤ b.1 ∧ b.1 < 2 * S)
        let R2 := Finset.univ.filter (fun b : Fin N =>
          ∃ h : 2 * S + T ≤ b.1 ∧ b.1 < 2 * S + T + T,
            circArc S T D ⟨a.1 - S, by omega⟩ ⟨b.1 - (2 * S + T), by omega⟩ = true)
        have hsub : R ⊆ R1 ∪ R2 := by
          intro b hb; rw [Finset.mem_filter] at hb
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          have hc := hb.2.2; unfold circCol at hc; simp only [ha1, ha2, dite_false, dite_true] at hc
          by_cases hb1 : b.1 < S
          · simp only [hb1, dite_true] at hc; exact absurd hc (by decide)
          · simp only [hb1, dite_false] at hc
            by_cases hb2 : b.1 < 2 * S
            · left; exact ⟨Finset.mem_univ _, hb.2.1, by omega, hb2⟩
            · simp only [hb2, dite_false] at hc
              by_cases hb3 : b.1 < 2 * S + T
              · simp only [hb3, dite_true] at hc; exact absurd hc (by decide)
              · simp only [hb3, dite_false] at hc; right; exact ⟨Finset.mem_univ _, ⟨by omega, by omega⟩, hc⟩
        have hR1c : R1.card ≤ 2 * S - S - 1 := card_fin_ico_erase_le (N := N) S (2 * S) a ⟨by omega, ha2⟩
        have hR2c : R2.card ≤ 2 * n - S := le_trans (card_shifted_filter_le (N := N) (2 * S + T) hT (circArc S T D ⟨a.1 - S, by omega⟩) true)
          (circArc_red_deg_X_le hS hT hR1 ⟨a.1 - S, by omega⟩)
        have htot : R.card ≤ R1.card + R2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le R1 R2)
        change R.card < 2 * n; omega
      · by_cases ha3 : a.1 < 2 * S + T
        · let R1 := Finset.univ.filter (fun b : Fin N => b ≠ a ∧ 2 * S ≤ b.1 ∧ b.1 < N)
          let R2 := Finset.univ.filter (fun b : Fin N =>
            ∃ h : 0 ≤ b.1 ∧ b.1 < 0 + S,
              circArc S T D ⟨b.1 - 0, by omega⟩ ⟨a.1 - 2 * S, by omega⟩ = true)
          have hsub : R ⊆ R1 ∪ R2 := by
            intro b hb; rw [Finset.mem_filter] at hb
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            have hc := hb.2.2; unfold circCol at hc; simp only [ha1, ha2, ha3, dite_false, dite_true] at hc
            by_cases hb1 : b.1 < S
            · simp only [hb1, dite_true] at hc; right; exact ⟨Finset.mem_univ _, ⟨Nat.zero_le _, by omega⟩, by simpa using hc⟩
            · simp only [hb1, dite_false] at hc
              by_cases hb2 : b.1 < 2 * S
              · simp only [hb2, dite_true] at hc; exact absurd hc (by decide)
              · left; exact ⟨Finset.mem_univ _, hb.2.1, by omega, b.2⟩
          have hR1c : R1.card ≤ N - 2 * S - 1 := card_fin_ico_erase_le (N := N) (2 * S) N a ⟨by omega, a.2⟩
          have hR2c : R2.card ≤ 2 * n - 2 * T := le_trans
            (card_shifted_filter_le (N := N) 0 hS (fun u => circArc S T D u ⟨a.1 - 2 * S, by omega⟩) true)
            (circArc_red_deg_K_le hS hT hR2 ⟨a.1 - 2 * S, by omega⟩)
          have htot : R.card ≤ R1.card + R2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le R1 R2)
          change R.card < 2 * n; omega
        · let R1 := Finset.univ.filter (fun b : Fin N => b ≠ a ∧ 2 * S ≤ b.1 ∧ b.1 < N)
          let R2 := Finset.univ.filter (fun b : Fin N =>
            ∃ h : S ≤ b.1 ∧ b.1 < S + S,
              circArc S T D ⟨b.1 - S, by omega⟩ ⟨a.1 - (2 * S + T), by omega⟩ = true)
          have hsub : R ⊆ R1 ∪ R2 := by
            intro b hb; rw [Finset.mem_filter] at hb
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            have hc := hb.2.2; unfold circCol at hc; simp only [ha1, ha2, ha3, dite_false] at hc
            by_cases hb1 : b.1 < S
            · simp only [hb1, dite_true] at hc; exact absurd hc (by decide)
            · simp only [hb1, dite_false] at hc
              by_cases hb2 : b.1 < 2 * S
              · simp only [hb2, dite_true] at hc; right; exact ⟨Finset.mem_univ _, ⟨by omega, by omega⟩, hc⟩
              · left; exact ⟨Finset.mem_univ _, hb.2.1, by omega, b.2⟩
          have hR1c : R1.card ≤ N - 2 * S - 1 := card_fin_ico_erase_le (N := N) (2 * S) N a ⟨by omega, a.2⟩
          have hR2c : R2.card ≤ 2 * n - 2 * T := le_trans
            (card_shifted_filter_le (N := N) S hS (fun u => circArc S T D u ⟨a.1 - (2 * S + T), by omega⟩) true)
            (circArc_red_deg_K_le hS hT hR2 ⟨a.1 - (2 * S + T), by omega⟩)
          have htot : R.card ≤ R1.card + R2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le R1 R2)
          change R.card < 2 * n; omega
  · apply no_mono_fan_of_vertex_cover
    intro a
    let N := 2 * S + 2 * T
    by_cases ha1 : a.1 < S
    · let U := Finset.univ.filter (fun b : Fin N => 2 * S ≤ b.1 ∧ circCol S T D a b = false)
      refine ⟨U, ?_, ?_⟩
      · let U1 := Finset.univ.filter (fun b : Fin N => 2 * S + T ≤ b.1 ∧ b.1 < N)
        let U2 := Finset.univ.filter (fun b : Fin N =>
          ∃ h : 2 * S ≤ b.1 ∧ b.1 < 2 * S + T, circArc S T D ⟨a.1, ha1⟩ ⟨b.1 - 2 * S, by omega⟩ = false)
        have hsub : U ⊆ U1 ∪ U2 := by
          intro b hb; rw [Finset.mem_filter] at hb; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h3 : b.1 < 2 * S + T
          · right
            have hc := hb.2.2; unfold circCol at hc
            have hb1 : ¬ b.1 < S := by omega
            have hb2 : ¬ b.1 < 2 * S := by omega
            simp only [ha1, hb1, hb2, h3, dite_true, dite_false] at hc
            exact ⟨Finset.mem_univ _, ⟨hb.2.1, h3⟩, hc⟩
          · left; exact ⟨Finset.mem_univ _, by omega, b.2⟩
        have hU1 : U1.card ≤ T := le_trans (card_fin_ico_le (N := N) (2 * S + T) N) (by dsimp [N]; omega)
        have hU2 : U2.card ≤ T - (2 * T + 1 - m) := le_trans (card_shifted_filter_le (N := N) (2 * S) hT (circArc S T D ⟨a.1, ha1⟩) false)
          (circArc_blue_deg_X_le hS hT hB1 ⟨a.1, ha1⟩)
        have htot : U.card ≤ U1.card + U2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le U1 U2)
        omega
      · intro u v _ _ _ hbu hbv huv
        by_cases huK : 2 * S ≤ u.1
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, hbu⟩
        · by_cases hvK : 2 * S ≤ v.1
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, hbv⟩
          · exfalso
            have hu1 : ¬ u.1 < S := by
              intro h; unfold circCol at hbu; simp only [ha1, h, dite_true] at hbu; exact absurd hbu (by decide)
            have hv1 : ¬ v.1 < S := by
              intro h; unfold circCol at hbv; simp only [ha1, h, dite_true] at hbv; exact absurd hbv (by decide)
            have hu2 : u.1 < 2 * S := by omega
            have hv2 : v.1 < 2 * S := by omega
            unfold circCol at huv
            simp only [hu1, hu2, hv1, hv2, dite_false, dite_true] at huv
            exact absurd huv (by decide)
    · by_cases ha2 : a.1 < 2 * S
      · let U := Finset.univ.filter (fun b : Fin N => 2 * S ≤ b.1 ∧ circCol S T D a b = false)
        refine ⟨U, ?_, ?_⟩
        · let U1 := Finset.univ.filter (fun b : Fin N => 2 * S ≤ b.1 ∧ b.1 < 2 * S + T)
          let U2 := Finset.univ.filter (fun b : Fin N =>
            ∃ h : 2 * S + T ≤ b.1 ∧ b.1 < 2 * S + T + T,
              circArc S T D ⟨a.1 - S, by omega⟩ ⟨b.1 - (2 * S + T), by omega⟩ = false)
          have hsub : U ⊆ U1 ∪ U2 := by
            intro b hb; rw [Finset.mem_filter] at hb; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases h3 : b.1 < 2 * S + T
            · left; exact ⟨Finset.mem_univ _, hb.2.1, h3⟩
            · right
              have hc := hb.2.2; unfold circCol at hc
              have hb1 : ¬ b.1 < S := by omega
              have hb2 : ¬ b.1 < 2 * S := by omega
              simp only [ha1, ha2, hb1, hb2, h3, dite_true, dite_false] at hc
              exact ⟨Finset.mem_univ _, ⟨by omega, by omega⟩, hc⟩
          have hU1 : U1.card ≤ T := le_trans (card_fin_ico_le (N := N) (2 * S) (2 * S + T)) (by omega)
          have hU2 : U2.card ≤ T - (2 * T + 1 - m) := le_trans (card_shifted_filter_le (N := N) (2 * S + T) hT (circArc S T D ⟨a.1 - S, by omega⟩) false)
            (circArc_blue_deg_X_le hS hT hB1 ⟨a.1 - S, by omega⟩)
          have htot : U.card ≤ U1.card + U2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le U1 U2)
          omega
        · intro u v _ _ _ hbu hbv huv
          by_cases huK : 2 * S ≤ u.1
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, hbu⟩
          · by_cases hvK : 2 * S ≤ v.1
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, hbv⟩
            · exfalso
              have hu1 : u.1 < S := by
                by_contra h
                have hu2 : u.1 < 2 * S := by omega
                unfold circCol at hbu
                simp only [ha1, ha2, h, hu2, dite_false, dite_true] at hbu
                exact absurd hbu (by decide)
              have hv1 : v.1 < S := by
                by_contra h
                have hv2 : v.1 < 2 * S := by omega
                unfold circCol at hbv
                simp only [ha1, ha2, h, hv2, dite_false, dite_true] at hbv
                exact absurd hbv (by decide)
              unfold circCol at huv
              simp only [hu1, hv1, dite_true] at huv
              exact absurd huv (by decide)
      · by_cases ha3 : a.1 < 2 * S + T
        · let U := Finset.univ.filter (fun b : Fin N =>
            ∃ h : 0 ≤ b.1 ∧ b.1 < 0 + S,
              circArc S T D ⟨b.1 - 0, by omega⟩ ⟨a.1 - 2 * S, by omega⟩ = false)
          refine ⟨U, ?_, ?_⟩
          · have hU : U.card ≤ S - (S + 1 - m) := le_trans
              (card_shifted_filter_le (N := N) 0 hS (fun u => circArc S T D u ⟨a.1 - 2 * S, by omega⟩) false)
              (circArc_blue_deg_K_le hS hT hB2 ⟨a.1 - 2 * S, by omega⟩)
            omega
          · intro u v _ _ _ hbu hbv huv
            by_cases hu0 : u.1 < S
            · left
              have hc := hbu; unfold circCol at hc; simp only [ha1, ha2, ha3, hu0, dite_false, dite_true] at hc
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.zero_le _, by omega⟩, by simpa using hc⟩
            · by_cases hv0 : v.1 < S
              · right
                have hc := hbv; unfold circCol at hc; simp only [ha1, ha2, ha3, hv0, dite_false, dite_true] at hc
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.zero_le _, by omega⟩, by simpa using hc⟩
              · exfalso
                have hu2 : u.1 < 2 * S := by
                  by_contra h; unfold circCol at hbu; simp only [ha1, ha2, ha3, hu0, h, dite_false, dite_true] at hbu
                  exact absurd hbu (by decide)
                have hv2 : v.1 < 2 * S := by
                  by_contra h; unfold circCol at hbv; simp only [ha1, ha2, ha3, hv0, h, dite_false, dite_true] at hbv
                  exact absurd hbv (by decide)
                unfold circCol at huv; simp only [hu0, hu2, hv0, hv2, dite_false, dite_true] at huv
                exact absurd huv (by decide)
        · let U := Finset.univ.filter (fun b : Fin N =>
            ∃ h : S ≤ b.1 ∧ b.1 < S + S,
              circArc S T D ⟨b.1 - S, by omega⟩ ⟨a.1 - (2 * S + T), by omega⟩ = false)
          refine ⟨U, ?_, ?_⟩
          · have hU : U.card ≤ S - (S + 1 - m) := le_trans
              (card_shifted_filter_le (N := N) S hS (fun u => circArc S T D u ⟨a.1 - (2 * S + T), by omega⟩) false)
              (circArc_blue_deg_K_le hS hT hB2 ⟨a.1 - (2 * S + T), by omega⟩)
            omega
          · intro u v _ _ _ hbu hbv huv
            by_cases hu1 : S ≤ u.1 ∧ u.1 < 2 * S
            · left
              have hu0 : ¬ u.1 < S := by omega
              have hc := hbu; unfold circCol at hc
              simp only [ha1, ha2, ha3, hu0, hu1.2, dite_false, dite_true] at hc
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu1.1, by omega⟩, hc⟩
            · by_cases hv1 : S ≤ v.1 ∧ v.1 < 2 * S
              · right
                have hv0 : ¬ v.1 < S := by omega
                have hc := hbv; unfold circCol at hc
                simp only [ha1, ha2, ha3, hv0, hv1.2, dite_false, dite_true] at hc
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hv1.1, by omega⟩, hc⟩
              · exfalso
                have hu0 : u.1 < S := by
                  by_contra h
                  have hu2 : ¬ u.1 < 2 * S := by omega
                  unfold circCol at hbu
                  simp only [ha1, ha2, ha3, h, hu2, dite_false] at hbu
                  exact absurd hbu (by decide)
                have hv0 : v.1 < S := by
                  by_contra h
                  have hv2 : ¬ v.1 < 2 * S := by omega
                  unfold circCol at hbv
                  simp only [ha1, ha2, ha3, h, hv2, dite_false] at hbv
                  exact absurd hbv (by decide)
                unfold circCol at huv; simp only [hu0, hv0, dite_true] at huv
                exact absurd huv (by decide)

lemma restrict_coloring {M N m n : ℕ} (hNM : N ≤ M)
    (col : Fin M → Fin M → Bool)
    (hsym : IsSymmetric M col)
    (hR : ¬ HasMonoFan M col true n)
    (hB : ¬ HasMonoFan M col false m) :
    ∃ col' : Fin N → Fin N → Bool,
      IsSymmetric N col' ∧ ¬ HasMonoFan N col' true n ∧ ¬ HasMonoFan N col' false m := by
  let emb : Fin N → Fin M := fun x => ⟨x.1, lt_of_lt_of_le x.2 hNM⟩
  have hemb : Function.Injective emb := fun x y h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  refine ⟨fun u v => col (emb u) (emb v), fun u v => hsym _ _, ?_, ?_⟩
  · rintro ⟨f, hf, hc⟩; exact hR ⟨emb ∘ f, hemb.comp hf, hc⟩
  · rintro ⟨f, hf, hc⟩; exact hB ⟨emb ∘ f, hemb.comp hf, hc⟩

/-- **Diagonal `(3 + √3) n` Asymptotic, `∀ n ≥ 5`.**
    For every `n ≥ 5`, `R(F_n, F_n) ≥ 3*n + ⌊√(3*n²)⌋ - 2 = (3 + √3) n - O(1) ≈ 4.73205 n`. -/
theorem fan_ramsey_3_plus_sqrt3 (n : ℕ) (hn : 5 ≤ n) :
    ∃ col : Fin (3 * n + Nat.sqrt (3 * n * n) - 3) → Fin (3 * n + Nat.sqrt (3 * n * n) - 3) → Bool,
      IsSymmetric _ col ∧
      ¬ HasMonoFan _ col true n ∧
      ¬ HasMonoFan _ col false n := by
  let r := Nat.sqrt (3 * n * n)
  have hr_le : r * r ≤ 3 * n * n := Nat.sqrt_le (3 * n * n)
  have hr_gt : 3 * n * n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (3 * n * n)
  have hr_hi : r < 2 * n := by nlinarith
  have hr_lo : 5 * n ≤ 3 * r + 2 := by nlinarith
  have hr_lo2 : n < r := by nlinarith
  have hr_hi2 : 4 * r + 4 ≤ 8 * n := by nlinarith
  let S := r
  let T := (3 * n - r - 2) / 2
  let e := (3 * n - r - 2) % 2
  have he : e = 0 ∨ e = 1 := by omega
  have h2T : 2 * T + e = 3 * n - r - 2 := by omega
  have hS_pos : 0 < S := by omega
  have hr_le3n : r + 4 ≤ 3 * n := by nlinarith
  have hT_pos : 0 < T := by omega
  have hSn : S ≤ 2 * n := by omega
  have hTn : T ≤ n := by omega
  have hr_hi3 : r + 2 ≤ 2 * n := by nlinarith
  have h2T_ge : n ≤ 2 * T + 1 := by omega
  let D := min (S * (2 * n - S)) (T * (2 * n - 2 * T))
  have hR1 : D ≤ S * (2 * n - S) := min_le_left _ _
  have hR2 : D ≤ T * (2 * n - 2 * T) := min_le_right _ _
  have hB1 : S * (2 * T + 1 - n) ≤ D := by
    apply le_min
    · exact Nat.mul_le_mul_left S (by omega)
    · have h1 : 2 * (S * (2 * T + 1 - n)) ≤ 2 * (T * (2 * n - 2 * T)) := by
        have h2Tn : 2 * T ≤ 2 * n := by omega
        zify [h2T_ge, h2Tn]
        have hz_le : (r : ℤ) * r ≤ 3 * n * n := by exact_mod_cast hr_le
        have hz_gt : 3 * (n : ℤ) * n < (r + 1) * (r + 1) := by exact_mod_cast hr_gt
        have hz_hi2 : 4 * (r : ℤ) + 4 ≤ 8 * n := by exact_mod_cast hr_hi2
        have hzS : (S : ℤ) = r := rfl
        rcases he with he0 | he1
        · have hT0 : 2 * (T : ℤ) - (3 * n - r - 2) = 0 := by omega
          have hid : 2 * ((T : ℤ) * (2 * n - 2 * T)) - 2 * ((S : ℤ) * (2 * T + 1 - n)) =
              (r : ℤ) * r - 3 * n * n + 8 * n - 2 * r - 4 := by
            rw [hzS]; linear_combination (-n - r + 2 - 2 * (T : ℤ)) * hT0
          linarith
        · have hT1 : 2 * (T : ℤ) - (3 * n - r - 3) = 0 := by omega
          have hid : 2 * ((T : ℤ) * (2 * n - 2 * T)) - 2 * ((S : ℤ) * (2 * T + 1 - n)) =
              (r : ℤ) * r - 3 * n * n + 12 * n - 2 * r - 9 := by
            rw [hzS]; linear_combination (-n - r + 3 - 2 * (T : ℤ)) * hT1
          linarith
      omega
  have hB2 : T * (S + 1 - n) ≤ D := by
    apply le_min
    · have h1 : 2 * (T * (S + 1 - n)) ≤ 2 * (S * (2 * n - S)) := by
        zify [show n ≤ S + 1 by omega, hSn]
        have hz_le : (r : ℤ) * r ≤ 3 * n * n := by exact_mod_cast hr_le
        have hz_lo : 5 * (n : ℤ) ≤ 3 * r + 2 := by exact_mod_cast hr_lo
        have hz_lo2 : (n : ℤ) < r := by exact_mod_cast hr_lo2
        have hzS : (S : ℤ) = r := rfl
        rcases he with he0 | he1
        · have hT0 : 2 * (T : ℤ) - (3 * n - r - 2) = 0 := by omega
          have hid : 2 * ((S : ℤ) * (2 * n - S)) - 2 * ((T : ℤ) * (S + 1 - n)) =
              3 * n * n - (r : ℤ) * r + 3 * r - 5 * n + 2 := by
            rw [hzS]; linear_combination -(r + 1 - n) * hT0
          linarith
        · have hT1 : 2 * (T : ℤ) - (3 * n - r - 3) = 0 := by omega
          have hid : 2 * ((S : ℤ) * (2 * n - S)) - 2 * ((T : ℤ) * (S + 1 - n)) =
              3 * n * n - (r : ℤ) * r + 4 * r - 6 * n + 3 := by
            rw [hzS]; linear_combination -(r + 1 - n) * hT1
          linarith
      omega
    · exact Nat.mul_le_mul_left T (by omega)
  have hmaster := fan_ramsey_circulant_master n n S T D hS_pos hT_pos (by omega) hSn hTn (by omega) hR1 hR2 hB1 hB2
  have hNM : 3 * n + r - 3 ≤ 2 * S + 2 * T := by omega
  exact restrict_coloring hNM (circCol S T D) hmaster.1 hmaster.2.1 hmaster.2.2

/-- **Off-Diagonal `3n + √(n² + 2m²)`, `∀ 4 ≤ m ≤ n`.**
    For all `4 ≤ m ≤ n`, `R(F_m, F_n) ≥ 3*n + ⌊√(n² + 2*m²)⌋ - 3`. -/
theorem fan_ramsey_offdiag_sqrt (m n : ℕ) (hm : 4 ≤ m) (hmn : m ≤ n) :
    ∃ col : Fin (3 * n + Nat.sqrt (n * n + 2 * m * m) - 4) →
            Fin (3 * n + Nat.sqrt (n * n + 2 * m * m) - 4) → Bool,
      IsSymmetric _ col ∧
      ¬ HasMonoFan _ col true n ∧
      ¬ HasMonoFan _ col false m := by
  let r := Nat.sqrt (n * n + 2 * m * m)
  have hr_le : r * r ≤ n * n + 2 * m * m := Nat.sqrt_le _
  have hr_gt : n * n + 2 * m * m < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hr_lo : n ≤ r := by nlinarith
  have hr_hi : r < n + m := by nlinarith
  let S := n - m + r
  let T := (2 * n + m - S - 3) / 2
  let e := (2 * n + m - S - 3) % 2
  have he : e = 0 ∨ e = 1 := by omega
  have h2T : 2 * T + e = n + 2 * m - r - 3 := by omega
  have hS_pos : 0 < S := by omega
  have hT_pos : 0 < T := by
    have : r + 5 ≤ n + 2 * m := by nlinarith
    omega
  have hSn : S ≤ 2 * n := by omega
  have hTn : T ≤ n := by omega
  let D := min (S * (2 * n - S)) (T * (2 * n - 2 * T))
  have hR1 : D ≤ S * (2 * n - S) := min_le_left _ _
  have hR2 : D ≤ T * (2 * n - 2 * T) := min_le_right _ _
  have hB1 : S * (2 * T + 1 - m) ≤ D := by
    apply le_min
    · exact Nat.mul_le_mul_left S (by omega)
    · have h1 : 2 * (S * (2 * T + 1 - m)) ≤ 2 * (T * (2 * n - 2 * T)) := by
        by_cases h2Tm : 2 * T + 1 ≤ m
        · simp [Nat.sub_eq_zero_of_le h2Tm]
        · have h2Tm' : m ≤ 2 * T + 1 := by omega
          have h2Tn : 2 * T ≤ 2 * n := by omega
          have hn5 : 5 ≤ n := by
            by_contra hlt
            have hn4 : n = 4 := by omega
            have hm4 : m = 4 := by omega
            have hr6 : r = 6 := by
              have hle' : r * r ≤ 48 := by rw [hn4, hm4] at hr_le; exact hr_le
              have hgt' : 48 < (r + 1) * (r + 1) := by rw [hn4, hm4] at hr_gt; exact hr_gt
              nlinarith
            omega
          zify [h2Tm', h2Tn]
          have hz_gt : (n : ℤ) * n + 2 * m * m < (r + 1) * (r + 1) := by exact_mod_cast hr_gt
          have hz_hi : (r : ℤ) < n + m := by exact_mod_cast hr_hi
          have hzS : (S : ℤ) = n - m + r := by omega
          rcases he with he0 | he1
          · have hT0 : 2 * (T : ℤ) - (n + 2 * m - r - 3) = 0 := by omega
            have hid : 2 * ((T : ℤ) * (2 * n - 2 * T)) - 2 * ((S : ℤ) * (2 * T + 1 - m)) =
                (r : ℤ) * r - n * n - 2 * m * m + 4 * n + 8 * m - 2 * r - 9 := by
              rw [hzS]; linear_combination (-n - r + 3 - 2 * (T : ℤ)) * hT0
            linarith
          · have hT1 : 2 * (T : ℤ) - (n + 2 * m - r - 4) = 0 := by omega
            have hid : 2 * ((T : ℤ) * (2 * n - 2 * T)) - 2 * ((S : ℤ) * (2 * T + 1 - m)) =
                (r : ℤ) * r - n * n - 2 * m * m + 6 * n + 10 * m - 2 * r - 16 := by
              rw [hzS]; linear_combination (-n - r + 4 - 2 * (T : ℤ)) * hT1
            linarith
      omega
  have hB2 : T * (S + 1 - m) ≤ D := by
    apply le_min
    · have h1 : 2 * (T * (S + 1 - m)) ≤ 2 * (S * (2 * n - S)) := by
        zify [show m ≤ S + 1 by omega, hSn]
        have hz_le : (r : ℤ) * r ≤ n * n + 2 * m * m := by exact_mod_cast hr_le
        have hzS : (S : ℤ) = n - m + r := by omega
        have hnr : (n : ℤ) ≤ r := by exact_mod_cast hr_lo
        have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
        have hr_gt_z : (n : ℤ) * n + 2 * m * m < (r + 1) * (r + 1) := by exact_mod_cast hr_gt
        have h4r : 6 * (m : ℤ) ≤ 4 * r + 3 := by nlinarith
        have h5r : 8 * (m : ℤ) ≤ 5 * r + 4 := by nlinarith
        rcases he with he0 | he1
        · have hT0 : 2 * (T : ℤ) - (n + 2 * m - r - 3) = 0 := by omega
          have hid : 2 * ((S : ℤ) * (2 * n - S)) - 2 * ((T : ℤ) * (S + 1 - m)) =
              (n : ℤ) * n + 2 * m * m - r * r + 4 * r + 2 * n - 8 * m + 3 := by
            rw [hzS]; linear_combination -(n - 2 * m + r + 1) * hT0
          linarith
        · have hT1 : 2 * (T : ℤ) - (n + 2 * m - r - 4) = 0 := by omega
          have hid : 2 * ((S : ℤ) * (2 * n - S)) - 2 * ((T : ℤ) * (S + 1 - m)) =
              (n : ℤ) * n + 2 * m * m - r * r + 5 * r + 3 * n - 10 * m + 4 := by
            rw [hzS]; linear_combination -(n - 2 * m + r + 1) * hT1
          linarith
      omega
    · exact Nat.mul_le_mul_left T (by omega)
  have hmaster := fan_ramsey_circulant_master n m S T D hS_pos hT_pos (by omega) hSn hTn (by omega) hR1 hR2 hB1 hB2
  have hNM : 3 * n + r - 4 ≤ 2 * S + 2 * T := by omega
  exact restrict_coloring hNM (circCol S T D) hmaster.1 hmaster.2.1 hmaster.2.2

/-! ## Part 2: Small-`n` `R(F_n, F_n) ≥ 4n + ⌊4n/7⌋ + 1` (`∀ n ≥ 7`) -/

def blk32 (n : ℕ) (v : Fin (4 * n + 4 * n / 7)) : Fin 8 :=
  let r0 := 2 * (n / 7)
  let r1 := 4 * n / 7 - r0
  let d01 := (2 * n - r0) / 2
  let d11 := (2 * n - r1) / 2
  let s0 := 2 * n + r0
  if v.1 < r0 then 0
  else if v.1 < 2 * r0 then 1
  else if v.1 < 2 * r0 + d01 then 2
  else if v.1 < s0 then 3
  else if v.1 < s0 + r1 then 4
  else if v.1 < s0 + 2 * r1 then 5
  else if v.1 < s0 + 2 * r1 + d11 then 6
  else 7

def col32Blk : Fin 8 → Fin 8 → Bool
  | 0, 2 => true | 2, 0 => true
  | 1, 3 => true | 3, 1 => true
  | 4, 6 => true | 6, 4 => true
  | 5, 7 => true | 7, 5 => true
  | a, b =>
      let sa := a.1 / 4
      let sb := b.1 / 4
      if sa == sb then false
      else if a.1 % 4 < 2 && b.1 % 4 < 2 then false
      else true

def col32 (n : ℕ) (u v : Fin (4 * n + 4 * n / 7)) : Bool :=
  col32Blk (blk32 n u) (blk32 n v)

lemma col32Blk_symm : ∀ a b : Fin 8, col32Blk a b = col32Blk b a := by decide
lemma col32_symm (n : ℕ) : IsSymmetric (4 * n + 4 * n / 7) (col32 n) :=
  fun _ _ => col32Blk_symm _ _

lemma blk32_range (n : ℕ) (v : Fin (4 * n + 4 * n / 7)) :
    let r0 := 2 * (n / 7)
    let r1 := 4 * n / 7 - r0
    let d01 := (2 * n - r0) / 2
    let d11 := (2 * n - r1) / 2
    let s0 := 2 * n + r0
    let N := 4 * n + 4 * n / 7
    (blk32 n v = 0 → v.1 < r0) ∧
    (blk32 n v = 1 → r0 ≤ v.1 ∧ v.1 < 2 * r0) ∧
    (blk32 n v = 2 → 2 * r0 ≤ v.1 ∧ v.1 < 2 * r0 + d01) ∧
    (blk32 n v = 3 → 2 * r0 + d01 ≤ v.1 ∧ v.1 < s0) ∧
    (blk32 n v = 4 → s0 ≤ v.1 ∧ v.1 < s0 + r1) ∧
    (blk32 n v = 5 → s0 + r1 ≤ v.1 ∧ v.1 < s0 + 2 * r1) ∧
    (blk32 n v = 6 → s0 + 2 * r1 ≤ v.1 ∧ v.1 < s0 + 2 * r1 + d11) ∧
    (blk32 n v = 7 → s0 + 2 * r1 + d11 ≤ v.1 ∧ v.1 < N) := by
  dsimp only
  unfold blk32
  dsimp only
  have hvN : v.1 < 4 * n + 4 * n / 7 := v.2
  by_cases h0 : v.1 < 2 * (n / 7)
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases h1 : v.1 < 2 * (2 * (n / 7))
    · simp [h1]; omega
    · simp only [h1, ite_false]
      by_cases h2 : v.1 < 2 * (2 * (n / 7)) + (2 * n - 2 * (n / 7)) / 2
      · simp [h2]; omega
      · simp only [h2, ite_false]
        by_cases h3 : v.1 < 2 * n + 2 * (n / 7)
        · simp [h3]; omega
        · simp only [h3, ite_false]
          by_cases h4 : v.1 < 2 * n + 2 * (n / 7) + (4 * n / 7 - 2 * (n / 7))
          · simp [h4]; omega
          · simp only [h4, ite_false]
            by_cases h5 : v.1 < 2 * n + 2 * (n / 7) + 2 * (4 * n / 7 - 2 * (n / 7))
            · simp [h5]; omega
            · simp only [h5, ite_false]
              by_cases h6 : v.1 < 2 * n + 2 * (n / 7) + 2 * (4 * n / 7 - 2 * (n / 7)) + (2 * n - (4 * n / 7 - 2 * (n / 7))) / 2
              · simp [h6]; omega
              · simp [h6]; omega

lemma blk32_card_bound (n lo hi : ℕ) (k : Fin 8)
    (h : ∀ v : Fin (4 * n + 4 * n / 7), blk32 n v = k → lo ≤ v.1 ∧ v.1 < hi) :
    (Finset.univ.filter (fun v : Fin (4 * n + 4 * n / 7) => blk32 n v = k)).card ≤ hi - lo :=
  le_trans (Finset.card_le_card (fun v hv => by
    rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, h v hv.2⟩))
    (card_fin_ico_le lo hi)

/-- **Exact Small-`n`, `∀ n ≥ 7`.**
    For every integer `n ≥ 7`, `R(F_n, F_n) ≥ 4*n + ⌊4*n/7⌋ + 1`. -/
theorem fan_ramsey_32_over_7 (n : ℕ) (hn : 7 ≤ n) :
    IsSymmetric (4 * n + 4 * n / 7) (col32 n) ∧
    ¬ HasMonoFan (4 * n + 4 * n / 7) (col32 n) true n ∧
    ¬ HasMonoFan (4 * n + 4 * n / 7) (col32 n) false n := by
  let N := 4 * n + 4 * n / 7
  let r0 := 2 * (n / 7)
  let r1 := 4 * n / 7 - r0
  let d01 := (2 * n - r0) / 2
  let d02 := 2 * n - r0 - d01
  let d11 := (2 * n - r1) / 2
  let d12 := 2 * n - r1 - d11
  let B : Fin 8 → Finset (Fin N) := fun k => Finset.univ.filter (fun v : Fin N => blk32 n v = k)
  let s0 := 2 * n + r0
  have hb0 : (B 0).card ≤ r0 := le_trans (blk32_card_bound n 0 r0 0 (fun v hv => ⟨Nat.zero_le _, (blk32_range n v).1 hv⟩)) (by omega)
  have hb1 : (B 1).card ≤ r0 := le_trans (blk32_card_bound n r0 (2 * r0) 1 (fun v hv => (blk32_range n v).2.1 hv)) (by omega)
  have hb2 : (B 2).card ≤ d01 := le_trans (blk32_card_bound n (2 * r0) (2 * r0 + d01) 2 (fun v hv => (blk32_range n v).2.2.1 hv)) (by omega)
  have hb3 : (B 3).card ≤ d02 := le_trans (blk32_card_bound n (2 * r0 + d01) s0 3 (fun v hv => (blk32_range n v).2.2.2.1 hv)) (by omega)
  have hb4 : (B 4).card ≤ r1 := le_trans (blk32_card_bound n s0 (s0 + r1) 4 (fun v hv => (blk32_range n v).2.2.2.2.1 hv)) (by omega)
  have hb5 : (B 5).card ≤ r1 := le_trans (blk32_card_bound n (s0 + r1) (s0 + 2 * r1) 5 (fun v hv => (blk32_range n v).2.2.2.2.2.1 hv)) (by omega)
  have hb6 : (B 6).card ≤ d11 := le_trans (blk32_card_bound n (s0 + 2 * r1) (s0 + 2 * r1 + d11) 6 (fun v hv => (blk32_range n v).2.2.2.2.2.2.1 hv)) (by omega)
  have hb7 : (B 7).card ≤ d12 := le_trans (blk32_card_bound n (s0 + 2 * r1 + d11) N 7 (fun v hv => (blk32_range n v).2.2.2.2.2.2.2 hv)) (by omega)
  refine ⟨col32_symm n, ?_, ?_⟩
  · apply no_mono_fan_of_vertex_cover
    intro hub
    let Ublk : Fin 8 → Finset (Fin 8) := fun h =>
      match h with
      | 0 => {2} | 1 => {3} | 2 => {0, 4, 5} | 3 => {1, 4, 5}
      | 4 => {6} | 5 => {7} | 6 => {4, 0, 1} | 7 => {5, 0, 1}
    have hcov_blk : ∀ h a b : Fin 8,
        col32Blk h a = true → col32Blk h b = true → col32Blk a b = true →
        a ∈ Ublk h ∨ b ∈ Ublk h := by decide
    let U := Finset.univ.filter (fun v : Fin N => blk32 n v ∈ Ublk (blk32 n hub))
    refine ⟨U, ?_, ?_⟩
    · have hcard_le : ∀ S : Finset (Fin 8),
          (Finset.univ.filter (fun v : Fin N => blk32 n v ∈ S)).card ≤ ∑ k ∈ S, (B k).card := by
        intro S
        have hsub : Finset.univ.filter (fun v : Fin N => blk32 n v ∈ S) ⊆ S.biUnion B := by
          intro v hv; rw [Finset.mem_filter] at hv; rw [Finset.mem_biUnion]
          exact ⟨blk32 n v, hv.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hU : U.card ≤ ∑ k ∈ Ublk (blk32 n hub), (B k).card := hcard_le (Ublk (blk32 n hub))
      generalize blk32 n hub = kh at hU
      fin_cases kh <;>
        (dsimp only [Ublk] at hU
         simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
           Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hU
         omega)
    · intro u v _ _ _ hhu hhv huv
      rcases hcov_blk (blk32 n hub) (blk32 n u) (blk32 n v) hhu hhv huv with hu | hv
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · apply no_mono_fan_of_deg_lt
    intro hub
    let S := Finset.univ.filter (fun v : Fin N => v ≠ hub ∧ col32 n hub v = false)
    let K := Finset.univ.filter (fun k : Fin 8 => col32Blk (blk32 n hub) k = false)
    have hsub : S ⊆ (K.biUnion B).erase hub := by
      intro v hv; rw [Finset.mem_filter] at hv; rw [Finset.mem_erase, Finset.mem_biUnion]
      exact ⟨hv.2.1, blk32 n v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hhub_mem : hub ∈ K.biUnion B := by
      rw [Finset.mem_biUnion]
      refine ⟨blk32 n hub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have : ∀ k : Fin 8, col32Blk k k = false := by decide
      exact this _
    have h1 : S.card ≤ (K.biUnion B).card - 1 := by
      have h1' := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhub_mem] at h1'
      exact h1'
    have h2 : (K.biUnion B).card ≤ ∑ k ∈ K, (B k).card := Finset.card_biUnion_le
    have hK_pos : 0 < (K.biUnion B).card := Finset.card_pos.mpr ⟨hub, hhub_mem⟩
    have hsum_le : ∑ k ∈ K, (B k).card ≤ 2 * n := by
      dsimp only [K]
      generalize blk32 n hub = kh
      fin_cases kh
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 0 k = false) = {0, 1, 3, 4, 5} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 0 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 1 k = false) = {0, 1, 2, 4, 5} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 1 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 2 k = false) = {1, 2, 3} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 2 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 3 k = false) = {0, 2, 3} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 3 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 4 k = false) = {0, 1, 4, 5, 7} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 4 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 5 k = false) = {0, 1, 4, 5, 6} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 5 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 6 k = false) = {5, 6, 7} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 6 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
      · have hKeq : Finset.univ.filter (fun k : Fin 8 => col32Blk 7 k = false) = {4, 6, 7} := by decide
        change ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => col32Blk 7 k = false), (B k).card ≤ 2 * n
        rw [hKeq]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]; omega
    change S.card < 2 * n; omega


/-! ## Part 3: 3-Color Multicolor Fan Ramsey Theorem (`F_16^*` Greenwood–Gleason Blowup) -/

/-- Monochromatic `m`-fan of color `c : Fin 3` in a 3-coloring `col : Fin N → Fin N → Fin 3`. -/
def HasMonoFan3 (N : ℕ) (col : Fin N → Fin N → Fin 3) (c : Fin 3) (m : ℕ) : Prop :=
  ∃ f : Fin (2 * m + 1) → Fin N,
    Function.Injective f ∧
    ∀ i : Fin m,
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩) = c ∧
      col (f ⟨0, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c ∧
      col (f ⟨2 * i.1 + 1, by omega⟩) (f ⟨2 * i.1 + 2, by omega⟩) = c

def IsSymmetric3 (N : ℕ) (col : Fin N → Fin N → Fin 3) : Prop :=
  ∀ u v : Fin N, col u v = col v u

/-- General 3-color obstruction combining vertex-cover (own color) and disjoint 2-cliques (other colors). -/
lemma no_mono_fan3_of_two_cliques {N m w : ℕ} {col : Fin N → Fin N → Fin 3} {c : Fin 3}
    (hw : 2 * (w / 2) < m)
    (hub_cond : ∀ hub : Fin N,
      (∃ U : Finset (Fin N), U.card < m ∧
        ∀ u v : Fin N, u ≠ hub → v ≠ hub → u ≠ v →
          col hub u = c → col hub v = c → col u v = c → u ∈ U ∨ v ∈ U) ∨
      (∃ A B : Finset (Fin N), Disjoint A B ∧ A.card ≤ w ∧ B.card ≤ w ∧
        ∀ u v : Fin N, u ≠ hub → v ≠ hub → u ≠ v →
          col hub u = c → col hub v = c → col u v = c →
          (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))) :
    ¬ HasMonoFan3 N col c m := by
  rintro ⟨f, hinj, hcol⟩
  let hub := f ⟨0, by omega⟩
  have hne1 : ∀ i : Fin m, f ⟨2 * i.1 + 1, by omega⟩ ≠ hub := by
    intro i h
    have h1 : 2 * i.1 + 1 = 0 := by simpa [hub] using congrArg Fin.val (hinj h)
    omega
  have hne2 : ∀ i : Fin m, f ⟨2 * i.1 + 2, by omega⟩ ≠ hub := by
    intro i h
    have h1 : 2 * i.1 + 2 = 0 := by simpa [hub] using congrArg Fin.val (hinj h)
    omega
  have hne12 : ∀ i : Fin m, f ⟨2 * i.1 + 1, by omega⟩ ≠ f ⟨2 * i.1 + 2, by omega⟩ := by
    intro i h
    have h1 : 2 * i.1 + 1 = 2 * i.1 + 2 := by simpa using congrArg Fin.val (hinj h)
    omega
  have hinj1 : Function.Injective (fun i : Fin m => f ⟨2 * i.1 + 1, by omega⟩) := by
    intro i j hij
    have h1 : 2 * i.1 + 1 = 2 * j.1 + 1 := by simpa using congrArg Fin.val (hinj hij)
    exact Fin.ext (by omega)
  have hinj2 : Function.Injective (fun i : Fin m => f ⟨2 * i.1 + 2, by omega⟩) := by
    intro i j hij
    have h1 : 2 * i.1 + 2 = 2 * j.1 + 2 := by simpa using congrArg Fin.val (hinj hij)
    exact Fin.ext (by omega)
  rcases hub_cond hub with ⟨U, hUcard, hUcov⟩ | ⟨A, B, _, hAc, hBc, hAB⟩
  · have hedge : ∀ i : Fin m, f ⟨2 * i.1 + 1, by omega⟩ ∈ U ∨ f ⟨2 * i.1 + 2, by omega⟩ ∈ U := fun i =>
      hUcov _ _ (hne1 i) (hne2 i) (hne12 i) (hcol i).1 (hcol i).2.1 (hcol i).2.2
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
      · exact hinj1 hij
      · have h1 : 2 * i.1 + 1 = 2 * j.1 + 2 := by simpa using congrArg Fin.val (hinj hij)
        omega
      · have h1 : 2 * i.1 + 2 = 2 * j.1 + 1 := by simpa using congrArg Fin.val (hinj hij)
        omega
      · exact hinj2 hij
    have hcard : m ≤ U.card := by
      have h1 : (Finset.univ.image pick).card ≤ U.card := Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hpm i))
      rw [Finset.card_image_of_injective _ hpi, Finset.card_fin] at h1
      exact h1
    omega
  · classical
    let IA := Finset.univ.filter (fun i : Fin m => f ⟨2 * i.1 + 1, by omega⟩ ∈ A ∧ f ⟨2 * i.1 + 2, by omega⟩ ∈ A)
    let IB := Finset.univ.filter (fun i : Fin m => f ⟨2 * i.1 + 1, by omega⟩ ∈ B ∧ f ⟨2 * i.1 + 2, by omega⟩ ∈ B)
    have hcover : (Finset.univ : Finset (Fin m)) ⊆ IA ∪ IB := by
      intro i _
      have hpair := hAB _ _ (hne1 i) (hne2 i) (hne12 i) (hcol i).1 (hcol i).2.1 (hcol i).2.2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hpair with hA | hB
      · left; exact ⟨Finset.mem_univ _, hA⟩
      · right; exact ⟨Finset.mem_univ _, hB⟩
    have h2_bound : ∀ (S : Finset (Fin N)) (I : Finset (Fin m)),
        (∀ i ∈ I, f ⟨2 * i.1 + 1, by omega⟩ ∈ S ∧ f ⟨2 * i.1 + 2, by omega⟩ ∈ S) →
        2 * I.card ≤ S.card := by
      intro S I hI
      let S1 := I.image (fun i : Fin m => f ⟨2 * i.1 + 1, by omega⟩)
      let S2 := I.image (fun i : Fin m => f ⟨2 * i.1 + 2, by omega⟩)
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
        have h1 : 2 * j.1 + 2 = 2 * i.1 + 1 := by simpa using congrArg Fin.val (hinj hj)
        omega
      have hsub12 : S1 ∪ S2 ⊆ S := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩; exact (hI i hi).1
        · rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩; exact (hI i hi).2
      have hc := Finset.card_le_card hsub12
      rw [Finset.card_union_of_disjoint hdisj12, Finset.card_image_of_injective _ hinj1,
          Finset.card_image_of_injective _ hinj2] at hc
      omega
    have h2IA : 2 * IA.card ≤ A.card := h2_bound A IA (fun i hi => (Finset.mem_filter.mp hi).2)
    have h2IB : 2 * IB.card ≤ B.card := h2_bound B IB (fun i hi => (Finset.mem_filter.mp hi).2)
    have htot : m ≤ IA.card + IB.card := by
      have h1 := le_trans (Finset.card_le_card hcover) (Finset.card_union_le IA IB)
      rw [Finset.card_fin] at h1
      exact h1
    omega

/-- Cubic-residue coset coloring on `F_16^* = {1..15}` in `F_2[x]/(x^4 + x + 1)`. -/
def ggCoset (x : Fin 16) : Fin 3 :=
  match x.1 with
  | 1 | 8 | 12 | 10 | 15 => 0
  | 2 | 3 | 11 | 7  | 13 => 1
  | 4 | 6 | 5  | 14 | 9  => 2
  | _ => 0

/-- 15 vertices of `F_16^*` grouped by self-color (`0..4` -> 0, `5..9` -> 1, `10..14` -> 2). -/
def ggVert (a : Fin 15) : Fin 16 :=
  match a.1 with
  | 0 => 1  | 1 => 8  | 2 => 12 | 3 => 10 | 4 => 15
  | 5 => 2  | 6 => 3  | 7 => 11 | 8 => 7  | 9 => 13
  | 10 => 4 | 11 => 6 | 12 => 5 | 13 => 14 | _ => 9

def ggCol15 (a b : Fin 15) : Fin 3 :=
  if a = b then ggCoset (ggVert a)
  else ggCoset ⟨(ggVert a).1 ^^^ (ggVert b).1, by
    have ha := (ggVert a).2; have hb := (ggVert b).2
    exact Nat.xor_lt_two_pow (n := 4) ha hb⟩

lemma ggCol15_symm : ∀ a b : Fin 15, ggCol15 a b = ggCol15 b a := by decide

lemma ggCol15_diag : ∀ h : Fin 15, (ggCol15 h h).1 = h.1 / 5 := by decide

lemma ggCol15_own_cover : ∀ h a b : Fin 15,
    let c := ggCol15 h h
    ggCol15 h a = c → ggCol15 h b = c → ggCol15 a b = c → a = h ∨ b = h := by decide

/-- Computable witness of the 2 self-color-`c` blobs inside `N_c(h)` for `c ≠ ggCol15 h h`. -/
def ggOtherCliques (h : Fin 15) (c : Fin 3) : List (Fin 15) :=
  (List.finRange 15).filter (fun p => ggCol15 h p == c && ggCol15 p p == c)

lemma ggOtherCliques_spec : ∀ (h : Fin 15) (c : Fin 3),
    ggCol15 h h ≠ c →
    (ggOtherCliques h c).length = 2 ∧
    ∀ a b : Fin 15, ggCol15 h a = c → ggCol15 h b = c → ggCol15 a b = c →
      (a = b ∧ a ∈ ggOtherCliques h c) := by decide

lemma ggCol15_other_two_cliques (h : Fin 15) (c : Fin 3) (hne : ggCol15 h h ≠ c) :
    ∃ p q : Fin 15, p ≠ q ∧ p.1 / 5 = c.1 ∧ q.1 / 5 = c.1 ∧
      ∀ a b : Fin 15, ggCol15 h a = c → ggCol15 h b = c → ggCol15 a b = c →
        (a = p ∧ b = p) ∨ (a = q ∧ b = q) := by
  have hspec := ggOtherCliques_spec h c hne
  have hnodup : (ggOtherCliques h c).Nodup := (List.nodup_finRange 15).filter _
  rcases List.length_eq_two.mp hspec.1 with ⟨p, q, hlist⟩
  rw [hlist] at hnodup
  have hpq : p ≠ q := by simpa using hnodup
  have hmem_c : ∀ x ∈ ggOtherCliques h c, x.1 / 5 = c.1 := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := ggCol15_diag x
    rw [h1.2] at h2
    exact h2.symm
  refine ⟨p, q, hpq, hmem_c p (by rw [hlist]; simp), hmem_c q (by rw [hlist]; simp), ?_⟩
  intro a b hha hhb hab
  obtain ⟨rfl, hmem⟩ := hspec.2 a b hha hhb hab
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-- Blowup map `Fin (5*w0 + 5*w1 + 5*w2) → Fin 15`. -/
def ggBlk (w0 w1 w2 : ℕ) (v : Fin (5 * w0 + 5 * w1 + 5 * w2)) : Fin 15 :=
  if h0 : v.1 < 5 * w0 then ⟨v.1 / w0, by
    have hw : 0 < w0 := by omega
    have : v.1 / w0 < 5 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    omega⟩
  else if h1 : v.1 < 5 * w0 + 5 * w1 then ⟨5 + (v.1 - 5 * w0) / w1, by
    have hw : 0 < w1 := by omega
    have : (v.1 - 5 * w0) / w1 < 5 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    omega⟩
  else ⟨10 + (v.1 - (5 * w0 + 5 * w1)) / w2, by
    have hw : 0 < w2 := by omega
    have : (v.1 - (5 * w0 + 5 * w1)) / w2 < 5 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    omega⟩

def ggBlowCol (w0 w1 w2 : ℕ) (u v : Fin (5 * w0 + 5 * w1 + 5 * w2)) : Fin 3 :=
  ggCol15 (ggBlk w0 w1 w2 u) (ggBlk w0 w1 w2 v)

lemma ggBlk_card_le (w0 w1 w2 : ℕ) (k : Fin 15) :
    (Finset.univ.filter (fun v : Fin (5 * w0 + 5 * w1 + 5 * w2) => ggBlk w0 w1 w2 v = k)).card ≤
    if k.1 < 5 then w0 else if k.1 < 10 then w1 else w2 := by
  let N := 5 * w0 + 5 * w1 + 5 * w2
  by_cases hk0 : k.1 < 5
  · simp only [hk0, ite_true]
    have hsub : Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = k) ⊆
        Finset.univ.filter (fun v : Fin N => k.1 * w0 ≤ v.1 ∧ v.1 < (k.1 + 1) * w0) := by
      intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have heq := congrArg Fin.val hv.2; unfold ggBlk at heq
      by_cases h0 : v.1 < 5 * w0
      · simp only [h0, dite_true] at heq
        have hw : 0 < w0 := by omega
        have hq : v.1 / w0 = k.1 := heq
        have e := Nat.div_add_mod v.1 w0
        have hm := Nat.mod_lt v.1 hw
        rw [hq, Nat.mul_comm] at e
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [h0, dite_false] at heq
        by_cases h1 : v.1 < 5 * w0 + 5 * w1
        · simp only [h1, dite_true] at heq
          have hnn := Nat.zero_le ((v.1 - 5 * w0) / w1); have : 5 ≤ k.1 := by omega
          omega
        · simp only [h1, dite_false] at heq
          have hnn := Nat.zero_le ((v.1 - (5 * w0 + 5 * w1)) / w2); have : 10 ≤ k.1 := by omega
          omega
    have h1 := le_trans (Finset.card_le_card hsub) (card_fin_ico_le (N := N) (k.1 * w0) ((k.1 + 1) * w0))
    have h2 : (k.1 + 1) * w0 - k.1 * w0 = w0 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    rw [h2] at h1; exact h1
  · by_cases hk1 : k.1 < 10
    · simp only [hk0, hk1, ite_false, ite_true]
      have hsub : Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = k) ⊆
          Finset.univ.filter (fun v : Fin N =>
            5 * w0 + (k.1 - 5) * w1 ≤ v.1 ∧ v.1 < 5 * w0 + (k.1 - 5 + 1) * w1) := by
        intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        have heq := congrArg Fin.val hv.2; unfold ggBlk at heq
        by_cases h0 : v.1 < 5 * w0
        · simp only [h0, dite_true] at heq
          have hw : 0 < w0 := by omega
          have : v.1 / w0 < 5 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
          omega
        · simp only [h0, dite_false] at heq
          by_cases h1 : v.1 < 5 * w0 + 5 * w1
          · simp only [h1, dite_true] at heq
            have hw : 0 < w1 := by omega
            have hq : (v.1 - 5 * w0) / w1 = k.1 - 5 := by omega
            have e := Nat.div_add_mod (v.1 - 5 * w0) w1
            have hm := Nat.mod_lt (v.1 - 5 * w0) hw
            rw [hq, Nat.mul_comm] at e
            rw [Nat.add_mul, Nat.one_mul]
            omega
          · simp only [h1, dite_false] at heq
            have hnn := Nat.zero_le ((v.1 - (5 * w0 + 5 * w1)) / w2); have : 10 ≤ k.1 := by omega
            omega
      have h1 := le_trans (Finset.card_le_card hsub)
        (card_fin_ico_le (N := N) (5 * w0 + (k.1 - 5) * w1) (5 * w0 + (k.1 - 5 + 1) * w1))
      have h2 : (5 * w0 + (k.1 - 5 + 1) * w1) - (5 * w0 + (k.1 - 5) * w1) = w1 := by
        rw [Nat.add_sub_add_left, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      rw [h2] at h1; exact h1
    · simp only [hk0, hk1, ite_false]
      have hsub : Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = k) ⊆
          Finset.univ.filter (fun v : Fin N =>
            5 * w0 + 5 * w1 + (k.1 - 10) * w2 ≤ v.1 ∧ v.1 < 5 * w0 + 5 * w1 + (k.1 - 10 + 1) * w2) := by
        intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        have heq := congrArg Fin.val hv.2; unfold ggBlk at heq
        by_cases h0 : v.1 < 5 * w0
        · simp only [h0, dite_true] at heq
          have hw : 0 < w0 := by omega
          have : v.1 / w0 < 5 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
          omega
        · simp only [h0, dite_false] at heq
          by_cases h1 : v.1 < 5 * w0 + 5 * w1
          · simp only [h1, dite_true] at heq
            have hw : 0 < w1 := by omega
            have : (v.1 - 5 * w0) / w1 < 5 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
            omega
          · simp only [h1, dite_false] at heq
            have hw : 0 < w2 := by omega
            have hq : (v.1 - (5 * w0 + 5 * w1)) / w2 = k.1 - 10 := by omega
            have e := Nat.div_add_mod (v.1 - (5 * w0 + 5 * w1)) w2
            have hm := Nat.mod_lt (v.1 - (5 * w0 + 5 * w1)) hw
            rw [hq, Nat.mul_comm] at e
            rw [Nat.add_mul, Nat.one_mul]
            omega
      have h1 := le_trans (Finset.card_le_card hsub)
        (card_fin_ico_le (N := N) (5 * w0 + 5 * w1 + (k.1 - 10) * w2) (5 * w0 + 5 * w1 + (k.1 - 10 + 1) * w2))
      have h2 : (5 * w0 + 5 * w1 + (k.1 - 10 + 1) * w2) - (5 * w0 + 5 * w1 + (k.1 - 10) * w2) = w2 := by
        rw [Nat.add_sub_add_left, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      rw [h2] at h1; exact h1

/-- **General 3-Color Fan Ramsey Theorem via `F_16^*` Greenwood–Gleason.**
    For any `m0, m1, m2 ≥ 1`, setting `w(t) = 2 * ((t - 1) / 2) + 1`,
    there is an explicit symmetric 3-coloring of `K_{5*w(m0) + 5*w(m1) + 5*w(m2)}` avoiding
    `F_{m0}` in color 0, `F_{m1}` in color 1, and `F_{m2}` in color 2. -/
theorem fan_ramsey_3color_offdiag (m0 m1 m2 : ℕ) (h0 : 1 ≤ m0) (h1 : 1 ≤ m1) (h2 : 1 ≤ m2) :
    let w0 := 2 * ((m0 - 1) / 2) + 1
    let w1 := 2 * ((m1 - 1) / 2) + 1
    let w2 := 2 * ((m2 - 1) / 2) + 1
    IsSymmetric3 (5 * w0 + 5 * w1 + 5 * w2) (ggBlowCol w0 w1 w2) ∧
    ¬ HasMonoFan3 (5 * w0 + 5 * w1 + 5 * w2) (ggBlowCol w0 w1 w2) 0 m0 ∧
    ¬ HasMonoFan3 (5 * w0 + 5 * w1 + 5 * w2) (ggBlowCol w0 w1 w2) 1 m1 ∧
    ¬ HasMonoFan3 (5 * w0 + 5 * w1 + 5 * w2) (ggBlowCol w0 w1 w2) 2 m2 := by
  intro w0 w1 w2
  let N := 5 * w0 + 5 * w1 + 5 * w2
  have hcheck : ∀ (c : Fin 3) (mc wc : ℕ),
      (c.1 = 0 → wc = w0) →
      (c.1 = 1 → wc = w1) →
      (c.1 = 2 → wc = w2) →
      wc ≤ mc → 2 * (wc / 2) < mc →
      ¬ HasMonoFan3 N (ggBlowCol w0 w1 w2) c mc := by
    intro c mc wc hc0 hc1 hc2 hwm h2w
    apply no_mono_fan3_of_two_cliques (w := wc) h2w
    intro hub
    let kh := ggBlk w0 w1 w2 hub
    have hblk_wc : ∀ p : Fin 15, p.1 / 5 = c.1 →
        (Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = p)).card ≤ wc := by
      intro p hp
      have hle := ggBlk_card_le w0 w1 w2 p
      have hc_lt := c.2
      by_cases hc0' : c.1 = 0
      · have hp5 : p.1 < 5 := by omega
        have hwc := hc0 hc0'; simp only [hp5, ite_true] at hle; rw [hwc]; exact hle
      · by_cases hc1' : c.1 = 1
        · have hp1 : ¬ p.1 < 5 := by omega
          have hp2 : p.1 < 10 := by omega
          have hwc := hc1 hc1'; simp only [hp1, hp2, ite_false, ite_true] at hle; rw [hwc]; exact hle
        · have hc2' : c.1 = 2 := by omega
          have hp1 : ¬ p.1 < 5 := by omega
          have hp2 : ¬ p.1 < 10 := by omega
          have hwc := hc2 hc2'; simp only [hp1, hp2, ite_false] at hle; rw [hwc]; exact hle
    by_cases hown : ggCol15 kh kh = c
    · left
      let U := (Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = kh)).erase hub
      refine ⟨U, ?_, ?_⟩
      · have hmem : hub ∈ Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = kh) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have h1 : U.card = (Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = kh)).card - 1 :=
          Finset.card_erase_of_mem hmem
        have h2 := hblk_wc kh (by have := ggCol15_diag kh; rw [hown] at this; exact this.symm)
        have hpos : 0 < (Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = kh)).card :=
          Finset.card_pos.mpr ⟨hub, hmem⟩
        omega
      · intro u v hu hv _ hhu hhv huv
        have := ggCol15_own_cover kh (ggBlk w0 w1 w2 u) (ggBlk w0 w1 w2 v)
          (by simpa [ggBlowCol, hown] using hhu)
          (by simpa [ggBlowCol, hown] using hhv)
          (by simpa [ggBlowCol, hown] using huv)
        rcases this with hu' | hv'
        · left; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩⟩
        · right; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩⟩
    · right
      obtain ⟨p, q, hpq, hp5, hq5, hcov⟩ := ggCol15_other_two_cliques kh c hown
      let A := Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = p)
      let B := Finset.univ.filter (fun v : Fin N => ggBlk w0 w1 w2 v = q)
      refine ⟨A, B, ?_, hblk_wc p hp5, hblk_wc q hq5, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxA hxB; rw [Finset.mem_filter] at hxA hxB
        exact hpq (hxA.2.symm.trans hxB.2)
      · intro u v _ _ _ hhu hhv huv
        rcases hcov (ggBlk w0 w1 w2 u) (ggBlk w0 w1 w2 v) hhu hhv huv with ⟨hup, hvp⟩ | ⟨huq, hvq⟩
        · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩⟩
        · right; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvq⟩⟩
  refine ⟨fun _ _ => ggCol15_symm _ _, ?_, ?_, ?_⟩
  · exact hcheck 0 m0 w0 (fun _ => rfl) (fun h => by omega) (fun h => by omega) (by omega) (by omega)
  · exact hcheck 1 m1 w1 (fun h => by omega) (fun _ => rfl) (fun h => by omega) (by omega) (by omega)
  · exact hcheck 2 m2 w2 (fun h => by omega) (fun h => by omega) (fun _ => rfl) (by omega) (by omega)

/-- **Diagonal 3-Color Fan Ramsey `R_3(F_n) ≥ 15*n + 1` for all odd `n ≥ 1`.** -/
theorem fan_ramsey_3color_15n_odd (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ col : Fin (15 * n) → Fin (15 * n) → Fin 3,
      IsSymmetric3 (15 * n) col ∧
      ¬ HasMonoFan3 (15 * n) col 0 n ∧
      ¬ HasMonoFan3 (15 * n) col 1 n ∧
      ¬ HasMonoFan3 (15 * n) col 2 n := by
  have h := fan_ramsey_3color_offdiag n n n hn hn hn
  have hw : 2 * ((n - 1) / 2) + 1 = n := by omega
  dsimp only at h
  rw [hw] at h
  exact ⟨fun u v => ggBlowCol n n n ⟨u.1, by omega⟩ ⟨v.1, by omega⟩,
    fun u v => h.1 ⟨u.1, by omega⟩ ⟨v.1, by omega⟩,
    fun ⟨f, hf, hc⟩ => h.2.1 ⟨fun i => ⟨(f i).1, by omega⟩,
      fun x y hxy => hf (Fin.ext (by simpa using congrArg Fin.val hxy)), hc⟩,
    fun ⟨f, hf, hc⟩ => h.2.2.1 ⟨fun i => ⟨(f i).1, by omega⟩,
      fun x y hxy => hf (Fin.ext (by simpa using congrArg Fin.val hxy)), hc⟩,
    fun ⟨f, hf, hc⟩ => h.2.2.2 ⟨fun i => ⟨(f i).1, by omega⟩,
      fun x y hxy => hf (Fin.ext (by simpa using congrArg Fin.val hxy)), hc⟩⟩

end FanRamsey

#print axioms FanRamsey.fan_ramsey_32_over_7
#print axioms FanRamsey.fan_ramsey_circulant_master
#print axioms FanRamsey.fan_ramsey_3_plus_sqrt3
#print axioms FanRamsey.fan_ramsey_offdiag_sqrt
#print axioms FanRamsey.fan_ramsey_3color_offdiag
#print axioms FanRamsey.fan_ramsey_3color_15n_odd

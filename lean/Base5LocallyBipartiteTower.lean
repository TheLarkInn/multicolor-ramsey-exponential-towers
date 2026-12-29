import Mathlib

/-!
# The lift `M ↦ 5M - 2` keeps color neighborhoods bipartite

`circ_locbip_5m_minus_2` takes a circulant `K`-coloring of `K_M` in which every color
neighborhood is bipartite and returns one with `K + 1` colors on `5M - 2` vertices.

As a construction of `K_4`-free cyclic colorings, `M ↦ 5M - 2` is Giraud's recursion (1968);
see Theorem 1 of Xu, Xie, Exoo and Radziszowski (2004) and Rowley (2017). What is proved here
is that the lift also preserves local bipartiteness, which excludes every even-order wheel
`W_{2m} = K_1 + C_{2m-1}`.

Starting from `K_3` the orders are `(5^k + 1)/2`; starting from `K_70` they are
`L(k) = (139 · 5^(k-3) + 1)/2 = 70, 348, 1738, 8688, 43438, …`.

For `K_4`, for books with `p ≥ 3` and for windmills with `d ≥ 4` the literature gives larger
bounds, since `K_4`-free hosts suffice.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Base5Tower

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
private lemma even_wheel_locbip_product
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


def HasMonoCliqueK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (q : ℕ) : Prop :=
  ∃ s : Fin q → Fin N, Function.Injective s ∧ ∀ i j : Fin q, i ≠ j → col (s i) (s j) = c

/-- Monochromatic generalized `p`-spine book `B_n^{(p)} = K_p + bar{K}_n` in color `c`:
    a `p`-clique spine `s : Fin p → Fin N` plus `n` distinct pages `g : Fin n → Fin N`
    all disjoint from `s` and joined in color `c` to every spine vertex. -/
def HasMonoGenBookPK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (p n : ℕ) : Prop :=
  ∃ (s : Fin p → Fin N) (g : Fin n → Fin N),
    Function.Injective s ∧
    (∀ i j : Fin p, i ≠ j → col (s i) (s j) = c) ∧
    Function.Injective g ∧
    (∀ a : Fin n, ∀ i : Fin p, g a ≠ s i ∧ col (s i) (g a) = c)

private lemma triFree_no_clique {M K q : ℕ} (hq : 3 ≤ q) {c1 : Fin M → Fin M → Fin K}
    (htf : IsTriFreeK M K c1) (c : Fin K) : ¬ HasMonoCliqueK M K c1 c q := by
  rintro ⟨s, hsinj, hsc⟩
  let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩; let i2 : Fin q := ⟨2, by omega⟩
  have h01 : s i0 ≠ s i1 := fun e => by have := congrArg Fin.val (hsinj e); dsimp [i0, i1] at this; omega
  have h12 : s i1 ≠ s i2 := fun e => by have := congrArg Fin.val (hsinj e); dsimp [i1, i2] at this; omega
  have h02 : s i0 ≠ s i2 := fun e => by have := congrArg Fin.val (hsinj e); dsimp [i0, i2] at this; omega
  have e01 : c1 (s i0) (s i1) = c := hsc i0 i1 (fun e => by have := congrArg Fin.val e; dsimp [i0, i1] at this; omega)
  have e12 : c1 (s i1) (s i2) = c := hsc i1 i2 (fun e => by have := congrArg Fin.val e; dsimp [i1, i2] at this; omega)
  have e02 : c1 (s i0) (s i2) = c := hsc i0 i2 (fun e => by have := congrArg Fin.val e; dsimp [i0, i2] at this; omega)
  exact htf (s i0) (s i1) (s i2) h01 h12 h02 ⟨e01.trans e12.symm, e12.trans e02.symm⟩

private lemma locBip_no_clique {M K q : ℕ} (hq : 4 ≤ q) {c1 : Fin M → Fin M → Fin K}
    (hlb : IsLocBipK M K c1) (c : Fin K) : ¬ HasMonoCliqueK M K c1 c q := by
  rintro ⟨s, hsinj, hsc⟩
  obtain ⟨bip, hbip⟩ := hlb
  let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩
  let i2 : Fin q := ⟨2, by omega⟩; let i3 : Fin q := ⟨3, by omega⟩
  have hne : ∀ a b : Fin q, a.1 ≠ b.1 → s a ≠ s b := fun a b hab e => hab (congrArg Fin.val (hsinj e))
  have hc : ∀ a b : Fin q, a.1 ≠ b.1 → c1 (s a) (s b) = c := fun a b hab => hsc a b (fun e => hab (congrArg Fin.val e))
  have e1 := hbip c (s i0) (s i1) (s i2) (hne i0 i1 (by dsimp [i0, i1, i2, i3]; omega)) (hne i0 i2 (by dsimp [i0, i1, i2, i3]; omega)) (hne i1 i2 (by dsimp [i0, i1, i2, i3]; omega))
    (hc i0 i1 (by dsimp [i0, i1, i2, i3]; omega)) (hc i0 i2 (by dsimp [i0, i1, i2, i3]; omega)) (hc i1 i2 (by dsimp [i0, i1, i2, i3]; omega))
  have e2 := hbip c (s i0) (s i1) (s i3) (hne i0 i1 (by dsimp [i0, i1, i2, i3]; omega)) (hne i0 i3 (by dsimp [i0, i1, i2, i3]; omega)) (hne i1 i3 (by dsimp [i0, i1, i2, i3]; omega))
    (hc i0 i1 (by dsimp [i0, i1, i2, i3]; omega)) (hc i0 i3 (by dsimp [i0, i1, i2, i3]; omega)) (hc i1 i3 (by dsimp [i0, i1, i2, i3]; omega))
  have e3 := hbip c (s i0) (s i2) (s i3) (hne i0 i2 (by dsimp [i0, i1, i2, i3]; omega)) (hne i0 i3 (by dsimp [i0, i1, i2, i3]; omega)) (hne i2 i3 (by dsimp [i0, i1, i2, i3]; omega))
    (hc i0 i2 (by dsimp [i0, i1, i2, i3]; omega)) (hc i0 i3 (by dsimp [i0, i1, i2, i3]; omega)) (hc i2 i3 (by dsimp [i0, i1, i2, i3]; omega))
  cases h1 : bip c (s i0) (s i1) <;> cases h2 : bip c (s i0) (s i2) <;> cases h3 : bip c (s i0) (s i3) <;>
    rw [h1, h2] at e1 <;> rw [h1, h3] at e2 <;> rw [h2, h3] at e3 <;>
    first | exact e1 rfl | exact e2 rfl | exact e3 rfl

/-- **General `p`-Spine Book Product Theorem, `∀ p ≥ 2`.**
    For any `K_{p+1}`-free host `c1` and `B_n^{(p)}`-free inner graph `c2`, `c1 × c2` is `B_n^{(p)}`-free. -/
private lemma gen_book_p_clique_free_product
    (M L K1 K2 p n : ℕ) (hL : 0 < L) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (c1 : Fin M → Fin M → Fin K1) (hs1 : IsSymmK M K1 c1)
    (hnc1 : ∀ c : Fin K1, ¬ HasMonoCliqueK M K1 c1 c (p + 1))
    (c2 : Fin L → Fin L → Fin K2) (hs2 : IsSymmK L K2 c2)
    (hnb2 : ∀ c : Fin K2, ¬ HasMonoGenBookPK L K2 c2 c p n) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧
      ∀ c : Fin (K1 + K2), ¬ HasMonoGenBookPK (M * L) (K1 + K2) col c p n := by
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
  refine ⟨col, hsym, fun c ⟨s, g, hsinj, hsc, hginj, hpg⟩ => ?_⟩
  by_cases hc : c.1 < K1
  · -- Host color `c < K1`: `{blk (s 0), ..., blk (s (p-1)), blk (g 0)}` is a monochromatic `K_{p+1}` in `c1`
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
      · simp only [hb, ↓reduceIte] at hxy; exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let qv : Fin (p + 1) → Fin M := fun k =>
      if hk : k.1 < p then blk (s ⟨k.1, hk⟩) else blk (g ⟨0, by omega⟩)
    apply hnc1 ⟨c.1, hc⟩
    refine ⟨qv, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [qv, ha, hb, ↓reduceDIte] at hab
        by_contra hne
        have hne' : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun e => hne (Fin.ext (by simpa using congrArg Fin.val e))
        exact (hdiff _ _ (hsc _ _ hne')).1 hab
      · simp only [qv, ha, hb, ↓reduceDIte] at hab
        exact absurd hab (hdiff _ _ (hpg ⟨0, by omega⟩ ⟨a.1, ha⟩).2).1
      · simp only [qv, ha, hb, ↓reduceDIte] at hab
        exact absurd hab.symm (hdiff _ _ (hpg ⟨0, by omega⟩ ⟨b.1, hb⟩).2).1
      · exact Fin.ext (by omega)
    · intro a b hab
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [qv, ha, hb, ↓reduceDIte]
        have hne' : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun e => hab (Fin.ext (by simpa using congrArg Fin.val e))
        exact (hdiff _ _ (hsc _ _ hne')).2
      · simp only [qv, ha, hb, ↓reduceDIte]
        exact (hdiff _ _ (hpg ⟨0, by omega⟩ ⟨a.1, ha⟩).2).2
      · simp only [qv, ha, hb, ↓reduceDIte]
        rw [hs1]; exact (hdiff _ _ (hpg ⟨0, by omega⟩ ⟨b.1, hb⟩).2).2
      · exact absurd (Fin.ext (by omega)) hab
  · -- Inner color `c ≥ K1`: all spine and page vertices lie in the SAME block
    have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - K1, by omega⟩ := by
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
      have hx := Nat.div_add_mod x.1 L; have hy := Nat.div_add_mod y.1 L; rw [hdiv, hmod] at hx; omega
    let i0 : Fin p := ⟨0, by omega⟩
    have hbs : ∀ i : Fin p, blk (s i) = blk (s i0) := fun i => by
      by_cases hi : i = i0
      · rw [hi]
      · exact (hsame (s i) (s i0) (hsc i i0 hi)).1
    have hbg : ∀ a : Fin n, blk (g a) = blk (s i0) := fun a => (hsame (s i0) (g a) (hpg a i0).2).1.symm
    apply hnb2 ⟨c.1 - K1, by omega⟩
    refine ⟨fun i => loc (s i), fun a => loc (g a), ?_, ?_, ?_, ?_⟩
    · intro i j hij; by_contra hne
      exact hloc_ne (s i) (s j) ((hbs i).trans (hbs j).symm) (fun e => hne (hsinj e)) hij
    · intro i j hij; exact (hsame (s i) (s j) (hsc i j hij)).2
    · intro a b hab; by_contra hne
      exact hloc_ne (g a) (g b) ((hbg a).trans (hbg b).symm) (fun e => hne (hginj e)) hab
    · intro a i
      obtain ⟨hne, hcol⟩ := hpg a i
      exact ⟨hloc_ne (g a) (s i) ((hbg a).trans (hbs i).symm) hne, (hsame (s i) (g a) hcol).2⟩

private lemma no_gen_book_p_1color (p n : ℕ) (hp : 1 ≤ p) : ¬ HasMonoGenBookPK (n + p - 1) 1 (fun _ _ => 0) 0 p n := by
  rintro ⟨s, g, hsinj, _, hginj, hpg⟩
  let S := Finset.univ.image s; let G := Finset.univ.image g
  have hdisj : Disjoint S G := by
    rw [Finset.disjoint_left]; intro x hxS hxG
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxG
    exact (hpg a i).1 ha
  have hcard : S.card + G.card ≤ (Finset.univ : Finset (Fin (n + p - 1))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_image_of_injective _ hsinj, Finset.card_image_of_injective _ hginj,
      Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- **All-`p`, All-`k` Chung Exponential `p`-Book Tower, `∀ p ≥ 2, k ≥ 2, n ≥ 1`.**
    `R_k(B_n^{(p)}) ≥ chungF (k - 1) * (n + p - 1) + 1` (exponential `3.1038^k`). -/

def HasMonoStarWheelK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (r L : ℕ) : Prop :=
  ∃ (h : Fin r → Fin N) (v : Fin L → Fin N),
    Function.Injective h ∧
    (∀ i j : Fin r, i ≠ j → col (h i) (h j) = c) ∧
    Function.Injective v ∧
    (∀ a : Fin L, ∀ i : Fin r, v a ≠ h i ∧ col (h i) (v a) = c) ∧
    (∀ a : Fin L, col (v a) (v ⟨(a.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a))⟩) = c)

/-- **Locally-Bipartite Product Theorem for Generalized Star-Wheels `K_r + C_{2m-1}`.**
    Generalizes `even_wheel_locbip_product` (`r = 1`) to all hub clique sizes `r ≥ 1`. -/
private lemma star_wheel_locbip_product
    (M L K1 K2 r m : ℕ) (hL : 0 < L) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (c1 : Fin M → Fin M → Fin K1) (hs1 : IsSymmK M K1 c1) (hlb1 : IsLocBipK M K1 c1)
    (c2 : Fin L → Fin L → Fin K2) (hs2 : IsSymmK L K2 c2)
    (hnw2 : ∀ c : Fin K2, ¬ HasMonoStarWheelK L K2 c2 c r (2 * m - 1)) :
    ∃ col : Fin (M * L) → Fin (M * L) → Fin (K1 + K2),
      IsSymmK (M * L) (K1 + K2) col ∧
      ∀ c : Fin (K1 + K2), ¬ HasMonoStarWheelK (M * L) (K1 + K2) col c r (2 * m - 1) := by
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
  refine ⟨col, hsym, fun c ⟨h, v, hhinj, hhc, hvinj, hhv, hrim⟩ => ?_⟩
  let i0 : Fin r := ⟨0, by omega⟩
  by_cases hc : c.1 < K1
  · -- Host color `c < K1`: hub `h i0` + rim `v` projects to an odd closed walk in `G_c[N_c(blk (h i0))]`
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
      · simp only [hb, ↓reduceIte] at hxy; exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    obtain ⟨bip, hbip⟩ := hlb1
    let cc : Fin K1 := ⟨c.1, hc⟩
    apply no_two_coloring_odd_cycle m hm (fun a => bip cc (blk (h i0)) (blk (v a)))
    intro a
    let b : Fin (2 * m - 1) := ⟨(a.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩
    obtain ⟨hba, hc1a⟩ := hdiff (h i0) (v a) (hhv a i0).2
    obtain ⟨hbb, hc1b⟩ := hdiff (h i0) (v b) (hhv b i0).2
    obtain ⟨hab, hc1ab⟩ := hdiff (v a) (v b) (hrim a)
    exact hbip cc (blk (h i0)) (blk (v a)) (blk (v b)) hba hbb hab hc1a hc1b hc1ab
  · -- Inner color `c ≥ K1`: all hub and rim vertices lie in the same block
    have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - K1, by omega⟩ := by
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
      have hx := Nat.div_add_mod x.1 L; have hy := Nat.div_add_mod y.1 L; rw [hdiv, hmod] at hx; omega
    have hbh : ∀ i : Fin r, blk (h i) = blk (h i0) := fun i => by
      by_cases hi : i = i0
      · rw [hi]
      · exact (hsame (h i) (h i0) (hhc i i0 hi)).1
    have hbv : ∀ a : Fin (2 * m - 1), blk (v a) = blk (h i0) := fun a => (hsame (h i0) (v a) (hhv a i0).2).1.symm
    apply hnw2 ⟨c.1 - K1, by omega⟩
    refine ⟨fun i => loc (h i), fun a => loc (v a), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; by_contra hne
      exact hloc_ne (h i) (h j) ((hbh i).trans (hbh j).symm) (fun e => hne (hhinj e)) hij
    · intro i j hij; exact (hsame (h i) (h j) (hhc i j hij)).2
    · intro a b hab; by_contra hne
      exact hloc_ne (v a) (v b) ((hbv a).trans (hbv b).symm) (fun e => hne (hvinj e)) hab
    · intro a i; obtain ⟨hne, hcol⟩ := hhv a i
      exact ⟨hloc_ne (v a) (h i) ((hbv a).trans (hbh i).symm) hne, (hsame (h i) (v a) hcol).2⟩
    · intro a; exact (hsame _ _ (hrim a)).2

private lemma no_star_wheel_1color (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ¬ HasMonoStarWheelK (2 * m + r - 2) 1 (fun _ _ => 0) 0 r (2 * m - 1) := by
  rintro ⟨h, v, hhinj, _, hvinj, hhv, _⟩
  let H := Finset.univ.image h; let V := Finset.univ.image v
  have hdisj : Disjoint H V := by
    rw [Finset.disjoint_left]; intro x hxH hxV
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxH
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxV
    exact (hhv a i).1 ha
  have hcard : H.card + V.card ≤ (Finset.univ : Finset (Fin (2 * m + r - 2))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_image_of_injective _ hhinj, Finset.card_image_of_injective _ hvinj,
      Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcard
  omega



/-! ## Part 1: Pure-Arithmetic `M ↦ 5*M - 2` Locally-Bipartite Circulant Recursion (`Base = 5^k`) -/

def IsLocBipCirc (M K : ℕ) (dcol : Fin M → Fin K) : Prop :=
  (∀ d : Fin M, dcol ⟨(M - d.1) % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 d))⟩ = dcol d) ∧
  ∃ bip : Fin K → Fin M → Bool,
    ∀ (c : Fin K) (x y : Fin M),
      x.1 ≠ 0 → y.1 ≠ 0 → x ≠ y →
      dcol x = c → dcol y = c →
      dcol ⟨(y.1 + M - x.1) % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 x))⟩ = c →
      bip c x ≠ bip c y

/-- **`M ↦ 5*M - 2` Locally-Bipartite Circulant Lift — pure arithmetic.** -/
theorem circ_locbip_5m_minus_2 (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K)
    (dcol : Fin M → Fin K) (hcirc : IsLocBipCirc M K dcol) :
    ∃ dcol' : Fin (5 * M - 2) → Fin (K + 1), IsLocBipCirc (5 * M - 2) (K + 1) dcol' := by
  obtain ⟨hsym, bip, hbip⟩ := hcirc
  let N : ℕ := 5 * M - 2
  have hNpos : 0 < N := by omega
  let dcol' : Fin N → Fin (K + 1) := fun d =>
    if h0 : d.1 = 0 then ⟨0, by omega⟩
    else if h1 : d.1 < M then ⟨(dcol ⟨d.1, h1⟩).1, by omega⟩
    else if h2 : d.1 < 2 * M then ⟨K, by omega⟩
    else if h3 : d.1 < 3 * M - 1 then ⟨(dcol ⟨d.1 - (2 * M - 1), by omega⟩).1, by omega⟩
    else if h4 : d.1 < 4 * M - 1 then ⟨K, by omega⟩
    else ⟨(dcol ⟨N - d.1, by omega⟩).1, by omega⟩
  have hsym' : ∀ d : Fin N, dcol' ⟨(N - d.1) % N, Nat.mod_lt _ hNpos⟩ = dcol' d := by
    intro d
    by_cases h0 : d.1 = 0
    · have hm : (N - d.1) % N = 0 := by rw [h0, Nat.sub_zero, Nat.mod_self]
      have heq : (⟨(N - d.1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = d := Fin.ext (by dsimp only; omega)
      rw [heq]
    · have hm : (N - d.1) % N = N - d.1 := Nat.mod_eq_of_lt (by omega)
      have heq : (⟨(N - d.1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = ⟨N - d.1, by omega⟩ := Fin.ext hm
      rw [heq]
      dsimp only [dcol']
      by_cases h1 : d.1 < M
      · have a0 : N - d.1 ≠ 0 := by omega
        have a1 : ¬ N - d.1 < M := by omega
        have a2 : ¬ N - d.1 < 2 * M := by omega
        have a3 : ¬ N - d.1 < 3 * M - 1 := by omega
        have a4 : ¬ N - d.1 < 4 * M - 1 := by omega
        simp only [h0, h1, a0, a1, a2, a3, a4, ↓reduceDIte]
        apply Fin.ext
        dsimp only
        have hi : (⟨N - (N - d.1), by omega⟩ : Fin M) = ⟨d.1, h1⟩ := Fin.ext (by dsimp only; omega)
        rw [hi]
      · by_cases h2 : d.1 < 2 * M
        · have a0 : N - d.1 ≠ 0 := by omega
          have a1 : ¬ N - d.1 < M := by omega
          have a2 : ¬ N - d.1 < 2 * M := by omega
          have a3 : ¬ N - d.1 < 3 * M - 1 := by omega
          have a4 : N - d.1 < 4 * M - 1 := by omega
          simp only [h0, h1, h2, a0, a1, a2, a3, a4, ↓reduceDIte]
        · by_cases h3 : d.1 < 3 * M - 1
          · have a0 : N - d.1 ≠ 0 := by omega
            have a1 : ¬ N - d.1 < M := by omega
            have a2 : ¬ N - d.1 < 2 * M := by omega
            have a3 : N - d.1 < 3 * M - 1 := by omega
            simp only [h0, h1, h2, h3, a0, a1, a2, a3, ↓reduceDIte]
            apply Fin.ext
            dsimp only
            let r : Fin M := ⟨d.1 - (2 * M - 1), by omega⟩
            have hsym_r := congrArg Fin.val (hsym r)
            have hmr : (M - r.1) % M = N - d.1 - (2 * M - 1) := by
              rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega)]
              dsimp only [r, N]
              omega
            have hi : (⟨N - d.1 - (2 * M - 1), by omega⟩ : Fin M) = ⟨(M - r.1) % M, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext hmr.symm
            rw [hi]
            exact hsym_r
          · by_cases h4 : d.1 < 4 * M - 1
            · have a0 : N - d.1 ≠ 0 := by omega
              have a1 : ¬ N - d.1 < M := by omega
              have a2 : N - d.1 < 2 * M := by omega
              simp only [h0, h1, h2, h3, h4, a0, a1, a2, ↓reduceDIte]
            · have a0 : N - d.1 ≠ 0 := by omega
              have a1 : N - d.1 < M := by omega
              simp only [h0, h1, h2, h3, h4, a0, a1, ↓reduceDIte]
  have hreg5 : ∀ (d : Fin N), 4 * M - 1 ≤ d.1 →
      dcol' d = ⟨(dcol ⟨d.1 - (4 * M - 2), by omega⟩).1, by omega⟩ := by
    intro d hd
    have h0 : d.1 ≠ 0 := by omega
    have h1 : ¬ d.1 < M := by omega
    have h2 : ¬ d.1 < 2 * M := by omega
    have h3 : ¬ d.1 < 3 * M - 1 := by omega
    have h4 : ¬ d.1 < 4 * M - 1 := by omega
    dsimp only [dcol']
    simp only [h0, h1, h2, h3, h4, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    let r : Fin M := ⟨d.1 - (4 * M - 2), by omega⟩
    have hmr : (M - r.1) % M = N - d.1 := by
      rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega)]
      dsimp only [r, N]
      omega
    have hi : (⟨N - d.1, by omega⟩ : Fin M) = ⟨(M - r.1) % M, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmr.symm
    rw [hi]
    exact congrArg Fin.val (hsym r)
  let regR : Fin N → Fin M := fun x =>
    if h1 : x.1 < M then ⟨x.1, h1⟩
    else if h3 : x.1 < 3 * M - 1 then ⟨x.1 - (2 * M - 1), by omega⟩
    else ⟨x.1 - (4 * M - 2), by omega⟩
  let bip' : Fin (K + 1) → Fin N → Bool := fun c x =>
    if hc : c.1 < K then bip ⟨c.1, hc⟩ (regR x)
    else decide (x.1 < 2 * M)
  have hlt_case : ∀ (c : Fin (K + 1)) (x y : Fin N),
      x.1 ≠ 0 → y.1 ≠ 0 → x.1 < y.1 →
      dcol' x = c → dcol' y = c →
      dcol' ⟨y.1 - x.1, by omega⟩ = c →
      bip' c x ≠ bip' c y := by
    intro c x y hx0 hy0 hxy hcx hcy hcz
    by_cases hc : c.1 < K
    · have hnot_gap : ∀ (u : Fin N), u.1 ≠ 0 → dcol' u = c →
          (u.1 < M ∨ (2 * M ≤ u.1 ∧ u.1 < 3 * M - 1) ∨ (4 * M - 1 ≤ u.1)) := by
        intro u hu0 hcu
        by_contra hbad
        have hgap : (M ≤ u.1 ∧ u.1 < 2 * M) ∨ (3 * M - 1 ≤ u.1 ∧ u.1 < 4 * M - 1) := by omega
        dsimp only [dcol'] at hcu
        rcases hgap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have a1 : ¬ u.1 < M := by omega
          simp only [hu0, a1, hb, ↓reduceDIte] at hcu
          have hv : K = c.1 := congrArg Fin.val hcu
          omega
        · have a1 : ¬ u.1 < M := by omega
          have a2 : ¬ u.1 < 2 * M := by omega
          have a3 : ¬ u.1 < 3 * M - 1 := by omega
          simp only [hu0, a1, a2, a3, hb, ↓reduceDIte] at hcu
          have hv : K = c.1 := congrArg Fin.val hcu
          omega
      have hcol_reg : ∀ (u : Fin N), u.1 ≠ 0 → dcol' u = c →
          (regR u).1 ≠ 0 ∧ dcol (regR u) = ⟨c.1, hc⟩ := by
        intro u hu0 hcu
        rcases hnot_gap u hu0 hcu with h1 | ⟨h2a, h2b⟩ | h3
        · dsimp only [regR]
          simp only [h1, ↓reduceDIte]
          dsimp only [dcol'] at hcu
          simp only [hu0, h1, ↓reduceDIte] at hcu
          exact ⟨hu0, Fin.ext (by simpa using congrArg Fin.val hcu)⟩
        · have a1 : ¬ u.1 < M := by omega
          have a2 : ¬ u.1 < 2 * M := by omega
          dsimp only [regR]
          simp only [a1, h2b, ↓reduceDIte]
          dsimp only [dcol'] at hcu
          simp only [hu0, a1, a2, h2b, ↓reduceDIte] at hcu
          exact ⟨by omega, Fin.ext (by simpa using congrArg Fin.val hcu)⟩
        · have a1 : ¬ u.1 < M := by omega
          have a3 : ¬ u.1 < 3 * M - 1 := by omega
          dsimp only [regR]
          simp only [a1, a3, ↓reduceDIte]
          rw [hreg5 u h3] at hcu
          exact ⟨by omega, Fin.ext (by simpa using congrArg Fin.val hcu)⟩
      have hx_reg := hcol_reg x hx0 hcx
      have hy_reg := hcol_reg y hy0 hcy
      have hz0 : (⟨y.1 - x.1, by omega⟩ : Fin N).1 ≠ 0 := by dsimp only; omega
      have hz_reg := hcol_reg ⟨y.1 - x.1, by omega⟩ hz0 hcz
      have hr_diff : (regR x).1 < (regR y).1 ∧
          regR ⟨y.1 - x.1, by omega⟩ = ⟨((regR y).1 + M - (regR x).1) % M, Nat.mod_lt _ (by omega)⟩ := by
        have hgap_z := hnot_gap ⟨y.1 - x.1, by omega⟩ hz0 hcz
        rcases hnot_gap x hx0 hcx with hx1 | ⟨hx2a, hx2b⟩ | hx3 <;>
          rcases hnot_gap y hy0 hcy with hy1 | ⟨hy2a, hy2b⟩ | hy3
        · have hz1 : y.1 - x.1 < M := by omega
          dsimp only [regR]
          simp only [hx1, hy1, hz1, ↓reduceDIte]
          refine ⟨by omega, Fin.ext (by dsimp only; rw [show y.1 + M - x.1 = M + (y.1 - x.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])⟩
        · have a1y : ¬ y.1 < M := by omega
          dsimp only [regR]
          simp only [hx1, a1y, hy2b, ↓reduceDIte]
          dsimp only at hgap_z
          have hlt : x.1 < y.1 - (2 * M - 1) := by omega
          have hz1 : ¬ y.1 - x.1 < M := by omega
          have hz3 : y.1 - x.1 < 3 * M - 1 := by omega
          simp only [hz1, hz3, ↓reduceDIte]
          refine ⟨hlt, Fin.ext ?_⟩
          dsimp only
          rw [show y.1 - (2 * M - 1) + M - x.1 = M + (y.1 - x.1 - (2 * M - 1)) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have a1y : ¬ y.1 < M := by omega
          have a3y : ¬ y.1 < 3 * M - 1 := by omega
          dsimp only [regR]
          simp only [hx1, a1y, a3y, ↓reduceDIte]
          dsimp only at hgap_z
          have hlt : x.1 < y.1 - (4 * M - 2) := by omega
          have hz1 : ¬ y.1 - x.1 < M := by omega
          have hz3 : ¬ y.1 - x.1 < 3 * M - 1 := by omega
          simp only [hz1, hz3, ↓reduceDIte]
          refine ⟨hlt, Fin.ext ?_⟩
          dsimp only
          rw [show y.1 - (4 * M - 2) + M - x.1 = M + (y.1 - x.1 - (4 * M - 2)) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · omega
        · have a1x : ¬ x.1 < M := by omega
          have a1y : ¬ y.1 < M := by omega
          have hz1 : y.1 - x.1 < M := by omega
          dsimp only [regR]
          simp only [a1x, hx2b, a1y, hy2b, hz1, ↓reduceDIte]
          refine ⟨by omega, Fin.ext ?_⟩
          dsimp only
          rw [show y.1 - (2 * M - 1) + M - (x.1 - (2 * M - 1)) = M + (y.1 - x.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have a1x : ¬ x.1 < M := by omega
          have a1y : ¬ y.1 < M := by omega
          have a3y : ¬ y.1 < 3 * M - 1 := by omega
          dsimp only [regR]
          simp only [a1x, hx2b, a1y, a3y, ↓reduceDIte]
          dsimp only at hgap_z
          have hlt : x.1 - (2 * M - 1) < y.1 - (4 * M - 2) := by omega
          have hz1 : ¬ y.1 - x.1 < M := by omega
          have hz3 : y.1 - x.1 < 3 * M - 1 := by omega
          simp only [hz1, hz3, ↓reduceDIte]
          refine ⟨hlt, Fin.ext ?_⟩
          dsimp only
          rw [show y.1 - (4 * M - 2) + M - (x.1 - (2 * M - 1)) = M + (y.1 - x.1 - (2 * M - 1)) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · omega
        · omega
        · have a1x : ¬ x.1 < M := by omega
          have a3x : ¬ x.1 < 3 * M - 1 := by omega
          have a1y : ¬ y.1 < M := by omega
          have a3y : ¬ y.1 < 3 * M - 1 := by omega
          have hz1 : y.1 - x.1 < M := by omega
          dsimp only [regR]
          simp only [a1x, a3x, a1y, a3y, hz1, ↓reduceDIte]
          refine ⟨by omega, Fin.ext ?_⟩
          dsimp only
          rw [show y.1 - (4 * M - 2) + M - (x.1 - (4 * M - 2)) = M + (y.1 - x.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      dsimp only [bip']
      simp only [hc, ↓reduceDIte]
      have hne_r : regR x ≠ regR y := fun e => by have := congrArg Fin.val e; omega
      have hdz := hz_reg.2
      rw [hr_diff.2] at hdz
      exact hbip ⟨c.1, hc⟩ (regR x) (regR y) hx_reg.1 hy_reg.1 hne_r hx_reg.2 hy_reg.2 hdz
    · have hin_gap : ∀ (u : Fin N), u.1 ≠ 0 → dcol' u = c →
          (M ≤ u.1 ∧ u.1 < 2 * M) ∨ (3 * M - 1 ≤ u.1 ∧ u.1 < 4 * M - 1) := by
        intro u hu0 hcu
        by_contra hbad
        dsimp only [dcol'] at hcu
        by_cases h1 : u.1 < M
        · simp only [hu0, h1, ↓reduceDIte] at hcu
          have hv : (dcol ⟨u.1, h1⟩).1 = c.1 := congrArg Fin.val hcu
          have := (dcol ⟨u.1, h1⟩).2
          omega
        · have h2 : ¬ u.1 < 2 * M := by omega
          by_cases h3 : u.1 < 3 * M - 1
          · simp only [hu0, h1, h2, h3, ↓reduceDIte] at hcu
            have hv : (dcol ⟨u.1 - (2 * M - 1), by omega⟩).1 = c.1 := congrArg Fin.val hcu
            have := (dcol ⟨u.1 - (2 * M - 1), by omega⟩).2
            omega
          · have h4 : ¬ u.1 < 4 * M - 1 := by omega
            simp only [hu0, h1, h2, h3, h4, ↓reduceDIte] at hcu
            have hv : (dcol ⟨N - u.1, by omega⟩).1 = c.1 := congrArg Fin.val hcu
            have := (dcol ⟨N - u.1, by omega⟩).2
            omega
      have gx := hin_gap x hx0 hcx
      have gy := hin_gap y hy0 hcy
      have gz := hin_gap ⟨y.1 - x.1, by omega⟩ (by dsimp only; omega) hcz
      dsimp only at gz
      dsimp only [bip']
      simp only [hc, ↓reduceDIte]
      rcases gx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases gy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · omega
      · have a1 : x.1 < 2 * M := hx2
        have a2 : ¬ y.1 < 2 * M := by omega
        simp [a1, a2]
      · omega
      · omega
  refine ⟨dcol', hsym', bip', ?_⟩
  intro c x y hx0 hy0 hxy hcx hcy hcz
  rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt | hgt
  · have hm : (y.1 + N - x.1) % N = y.1 - x.1 := by
      rw [show y.1 + N - x.1 = N + (y.1 - x.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have heq : (⟨(y.1 + N - x.1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = ⟨y.1 - x.1, by omega⟩ := Fin.ext hm
    rw [heq] at hcz
    exact hlt_case c x y hx0 hy0 hlt hcx hcy hcz
  · have hm1 : (y.1 + N - x.1) % N = N - (x.1 - y.1) := by
      rw [show y.1 + N - x.1 = N - (x.1 - y.1) by omega, Nat.mod_eq_of_lt (by omega)]
    have hsym_z := hsym' ⟨x.1 - y.1, by omega⟩
    have hm2 : (N - (x.1 - y.1)) % N = N - (x.1 - y.1) := Nat.mod_eq_of_lt (by omega)
    have heq : (⟨(y.1 + N - x.1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) =
        ⟨(N - (x.1 - y.1)) % N, Nat.mod_lt _ hNpos⟩ := Fin.ext (hm1.trans hm2.symm)
    rw [heq, hsym_z] at hcz
    exact (hlt_case c y x hy0 hx0 hgt hcy hcx hcz).symm

private lemma isLocBip_of_circ {M K : ℕ} (hM : 0 < M) (dcol : Fin M → Fin K) (hc : IsLocBipCirc M K dcol) :
    ∃ col : Fin M → Fin M → Fin K, IsSymmK M K col ∧ IsLocBipK M K col := by
  obtain ⟨hsym, bip, hbip⟩ := hc
  exact ⟨fun a b => dcol ⟨(b.1 + M - a.1) % M, Nat.mod_lt _ hM⟩,
         circulant_isLocBip M K hM dcol hsym bip hbip⟩

private lemma k3_circ_locbip : IsLocBipCirc 3 1 (fun _ => 0) := by
  refine ⟨fun _ => rfl, fun _ x => decide (x.1 = 1), fun c x y hx0 hy0 hxy _ _ _ => ?_⟩
  fin_cases x <;> fin_cases y <;> simp_all

private lemma k70_circ_locbip : IsLocBipCirc 70 3 dcol70 :=
  ⟨locbip70_symm_d, bip0_70, locbip70_h0⟩

private lemma pow5_odd (n : ℕ) : (5 ^ n) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- **Table-Free Pure-Algebraic `5^k` Locally-Bipartite Tower.**
    Starting solely from `K_3` (`1` color) for every `k ≥ 1`, there exists
    a symmetric `k`-color locally-bipartite circulant on `(5^k + 1) / 2` vertices. -/
theorem locbip_all_k_base5_pure (k : ℕ) (hk : 1 ≤ k) :
    ∃ dcol : Fin ((5 ^ k + 1) / 2) → Fin k, IsLocBipCirc ((5 ^ k + 1) / 2) k dcol := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa using (⟨fun _ => 0, k3_circ_locbip⟩ : ∃ dcol : Fin 3 → Fin 1, IsLocBipCirc 3 1 dcol)
    | succ k' =>
      obtain ⟨dPrev, hPrev⟩ := ih (by omega)
      have hodd := pow5_odd (k' + 1)
      have hMge : 2 ≤ (5 ^ (k' + 1) + 1) / 2 := by
        have h1 : 5 ≤ 5 ^ (k' + 1) := by
          calc 5 = 5 ^ 1 := by norm_num
            _ ≤ 5 ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hstep := circ_locbip_5m_minus_2 _ (k' + 1) hMge (by omega) dPrev hPrev
      have hN : 5 * ((5 ^ (k' + 1) + 1) / 2) - 2 = (5 ^ (k' + 2) + 1) / 2 := by
        have hpow : 5 ^ (k' + 2) = 5 * 5 ^ (k' + 1) := by ring
        omega
      rw [hN] at hstep
      exact hstep

/-- **Bootstrapped `K_{70} ↦ 5*M - 2` `5^k` Locally-Bipartite Tower.**
    For every `k ≥ 3`, there exists a symmetric `k`-color locally-bipartite circulant on
    `L(k) = (139 * 5^(k - 3) + 1) / 2` vertices (`70, 348, 1738, 8688, 43438, ...`). -/
theorem locbip_all_k_base5_from70 (k : ℕ) (hk : 3 ≤ k) :
    ∃ dcol : Fin ((139 * 5 ^ (k - 3) + 1) / 2) → Fin k,
      IsLocBipCirc ((139 * 5 ^ (k - 3) + 1) / 2) k dcol := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [Nat.add_sub_cancel]
  induction r with
  | zero =>
    simpa using (⟨dcol70, k70_circ_locbip⟩ : ∃ dcol : Fin 70 → Fin 3, IsLocBipCirc 70 3 dcol)
  | succ r ih =>
    obtain ⟨dPrev, hPrev⟩ := ih (by omega)
    have hodd := pow5_odd r
    have hp1 : 1 ≤ 5 ^ r := Nat.one_le_pow r 5 (by omega)
    have hMge : 2 ≤ (139 * 5 ^ r + 1) / 2 := by omega
    have hstep := circ_locbip_5m_minus_2 _ (r + 3) hMge (by omega) dPrev hPrev
    have hN : 5 * ((139 * 5 ^ r + 1) / 2) - 2 = (139 * 5 ^ (r + 1) + 1) / 2 := by
      have hpow : 5 ^ (r + 1) = 5 * 5 ^ r := by ring
      omega
    rw [hN] at hstep
    exact hstep

private lemma locbip_from70_graph (k : ℕ) (hk : 3 ≤ k) :
    ∃ col : Fin ((139 * 5 ^ (k - 3) + 1) / 2) → Fin ((139 * 5 ^ (k - 3) + 1) / 2) → Fin k,
      IsSymmK _ k col ∧ IsLocBipK _ k col := by
  obtain ⟨dcol, hcirc⟩ := locbip_all_k_base5_from70 k hk
  have hp1 : 1 ≤ 5 ^ (k - 3) := Nat.one_le_pow _ 5 (by omega)
  exact isLocBip_of_circ (by omega) dcol hcirc

/-! ## Part 2: `5^k` Infinite Ramsey Towers Across 7 Distinct Graph Families. -/

/-- **All-`k` `5^k` Even-Wheel Ramsey Theorem.** -/
theorem even_wheel_ramsey_all_k_base5 (k m : ℕ) (hk : 4 ≤ k) (hm : 2 ≤ m) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (2 * m - 1)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (2 * m - 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoWheelK _ k col c (2 * m - 1) := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  have hprod := even_wheel_locbip_product _ (2 * m - 1) (k - 1) 1 m (by omega) hm
    c1 hs1 hlb1 (fun _ _ => 0) (fun _ _ => rfl) (fun c => by fin_cases c; exact no_even_wheel_1color m hm)
  rw [show k - 1 + 1 = k by omega] at hprod
  exact hprod

/-- **All-`k` `5^k` Generalized `p`-Spine Book Ramsey Theorem.** -/
theorem gen_book_p_all_k_base5 (p k n : ℕ) (hp : 3 ≤ p) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (n + p - 1)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (n + p - 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoGenBookPK _ k col c p n := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  have hnc1 : ∀ c : Fin (k - 1), ¬ HasMonoCliqueK _ (k - 1) c1 c (p + 1) :=
    fun c => locBip_no_clique (show 4 ≤ p + 1 by omega) hlb1 c
  have hprod := gen_book_p_clique_free_product _ (n + p - 1) (k - 1) 1 p n
    (by omega) (by omega) hn c1 hs1 hnc1 (fun _ _ => 0) (fun _ _ => rfl)
    (fun c => by fin_cases c; exact no_gen_book_p_1color p n (by omega))
  rw [show k - 1 + 1 = k by omega] at hprod
  exact hprod

/-- **All-`k` `5^k` Generalized Star-Wheel `K_r + C_{2m-1}` Ramsey Theorem.** -/
theorem star_wheel_all_k_base5 (k r m : ℕ) (hk : 4 ≤ k) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (2 * m + r - 2)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (2 * m + r - 2)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoStarWheelK _ k col c r (2 * m - 1) := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  have hprod := star_wheel_locbip_product _ (2 * m + r - 2) (k - 1) 1 r m
    (by omega) hr hm c1 hs1 hlb1 (fun _ _ => 0) (fun _ _ => rfl)
    (fun c => by fin_cases c; exact no_star_wheel_1color r m hr hm)
  rw [show k - 1 + 1 = k by omega] at hprod
  exact hprod

def HasMonoWindmillK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (d s : ℕ) : Prop :=
  ∃ (h : Fin N) (b : Fin s → Fin (d - 1) → Fin N),
    (∀ i a, b i a ≠ h) ∧
    (∀ i1 a1 i2 a2, b i1 a1 = b i2 a2 → i1 = i2 ∧ a1 = a2) ∧
    (∀ i a, col h (b i a) = c) ∧
    (∀ i a1 a2, a1 ≠ a2 → col (b i a1) (b i a2) = c)

/-- **All-`k` `5^k` Generalized Windmill `W_d^{(s)}` Ramsey Theorem.** -/
theorem windmill_all_k_base5 (d k s : ℕ) (hd : 4 ≤ d) (hk : 4 ≤ k) (hs : 1 ≤ s) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * ((d - 1) * s)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * ((d - 1) * s)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoWindmillK _ k col c d s := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  let M : ℕ := (139 * 5 ^ (k - 4) + 1) / 2
  set L := (d - 1) * s
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin k := fun x y =>
    if blk x = blk y then ⟨k - 1, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by omega⟩
  have hsym : IsSymmK (M * L) k col := by
    intro x y
    dsimp only [col]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; exact congrArg Fin.val (hs1 _ _))
  refine ⟨col, hsym, fun c ⟨h, b, hbh, hbinj, hhb, hbb⟩ => ?_⟩
  by_cases hc : c.1 < k - 1
  · have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy
      dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : k - 1 = c.1 := congrArg Fin.val hxy
        omega
      · simp only [hb, ↓reduceIte] at hxy
        exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let i0 : Fin s := ⟨0, by omega⟩
    let clq : Fin 4 → Fin M := fun t =>
      if t.1 = 0 then blk h else blk (b i0 ⟨t.1 - 1, by omega⟩)
    apply locBip_no_clique (le_refl 4) hlb1 ⟨c.1, hc⟩
    refine ⟨clq, ?_, ?_⟩
    · intro t1 t2 ht
      by_contra hne
      rcases t1 with ⟨v1, hv1⟩
      rcases t2 with ⟨v2, hv2⟩
      dsimp only [clq] at ht
      by_cases z1 : v1 = 0 <;> by_cases z2 : v2 = 0
      · exact hne (Fin.ext (by dsimp only; omega))
      · simp only [z1, z2, ↓reduceIte] at ht
        exact (hdiff h (b i0 ⟨v2 - 1, by omega⟩) (hhb i0 _)).1 ht
      · simp only [z1, z2, ↓reduceIte] at ht
        exact (hdiff h (b i0 ⟨v1 - 1, by omega⟩) (hhb i0 _)).1 ht.symm
      · simp only [z1, z2, ↓reduceIte] at ht
        have ha : (⟨v1 - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨v2 - 1, by omega⟩ :=
          fun e => hne (Fin.ext (by have he : v1 - 1 = v2 - 1 := congrArg Fin.val e; dsimp only; omega))
        exact (hdiff _ _ (hbb i0 _ _ ha)).1 ht
    · intro t1 t2 hne
      rcases t1 with ⟨v1, hv1⟩
      rcases t2 with ⟨v2, hv2⟩
      dsimp only [clq]
      by_cases z1 : v1 = 0 <;> by_cases z2 : v2 = 0
      · exact absurd (Fin.ext (by dsimp only; omega)) hne
      · simp only [z1, z2, ↓reduceIte]
        exact (hdiff h _ (hhb i0 _)).2
      · simp only [z1, z2, ↓reduceIte]
        rw [hs1]
        exact (hdiff h _ (hhb i0 _)).2
      · simp only [z1, z2, ↓reduceIte]
        have ha : (⟨v1 - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨v2 - 1, by omega⟩ :=
          fun e => hne (Fin.ext (by have he : v1 - 1 = v2 - 1 := congrArg Fin.val e; dsimp only; omega))
        exact (hdiff _ _ (hbb i0 _ _ ha)).2
  · have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y := by
      intro x y hxy
      dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · exact hb
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2
        omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne heq
      apply hne
      apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hb
      have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L
      have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'
      omega
    let g : Option (Fin s × Fin (d - 1)) → Fin L
      | none => loc h
      | some (i, a) => loc (b i a)
    have hginj : Function.Injective g := by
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
            obtain ⟨e1, e2⟩ := hbinj _ _ _ _ e
            exact hne (congrArg some (Prod.ext e1 e2))
          exact hloc_inj _ _ hb hne_v hu
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at hcard
    have : s * (d - 1) = L := Nat.mul_comm s (d - 1)
    omega

/-- **All-`k` `5^k` Classical Multicolor `K_4` Ramsey Lower Bound.** -/
theorem k4_ramsey_all_k_base5 (k : ℕ) (hk : 3 ≤ k) :
    ∃ col : Fin ((139 * 5 ^ (k - 3) + 1) / 2) → Fin ((139 * 5 ^ (k - 3) + 1) / 2) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoCliqueK _ k col c 4 := by
  obtain ⟨col, hsym, hlb⟩ := locbip_from70_graph k hk
  exact ⟨col, hsym, fun c => locBip_no_clique (le_refl 4) hlb c⟩

/-- **All-`k` `5^k` Off-Diagonal Even-Wheel vs Clique Ramsey.** -/
theorem wheel_vs_clique_offdiag_all_k_base5 (k m q : ℕ) (hk : 4 ≤ k) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (q - 1)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (q - 1)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 1 → ¬ HasMonoWheelK _ k col c (2 * m - 1)) ∧
      ¬ HasMonoCliqueK _ k col ⟨k - 1, by omega⟩ q := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  let M : ℕ := (139 * 5 ^ (k - 4) + 1) / 2
  set L := q - 1
  have hL : 0 < L := by omega
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hL).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hL⟩
  let col : Fin (M * L) → Fin (M * L) → Fin k := fun x y =>
    if blk x = blk y then ⟨k - 1, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by omega⟩
  have hsym : IsSymmK (M * L) k col := by
    intro x y
    dsimp only [col]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; exact congrArg Fin.val (hs1 _ _))
  refine ⟨col, hsym, ?_, ?_⟩
  · intro c hc ⟨f, _, hspokes, hrim⟩
    obtain ⟨bip, hbip⟩ := hlb1
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy
      dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : k - 1 = c.1 := congrArg Fin.val hxy
        omega
      · simp only [hb, ↓reduceIte] at hxy
        exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let hub : Fin M := blk (f ⟨0, by omega⟩)
    apply no_two_coloring_odd_cycle m hm (fun i => bip ⟨c.1, hc⟩ hub (blk (f ⟨i.1 + 1, by omega⟩)))
    intro i
    have hs1' := hdiff _ _ (hspokes i)
    have hs2' := hdiff _ _ (hspokes ⟨(i.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩)
    have hr' := hdiff _ _ (hrim i)
    exact hbip ⟨c.1, hc⟩ hub _ _ hs1'.1 hs2'.1 hr'.1 hs1'.2 hs2'.2 hr'.2
  · intro ⟨s, hsinj, hsc⟩
    have hsame : ∀ x y : Fin (M * L), col x y = ⟨k - 1, by omega⟩ → blk x = blk y := by
      intro x y hxy
      dsimp only [col] at hxy
      by_cases hb : blk x = blk y
      · exact hb
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = k - 1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2
        omega
    let i0 : Fin q := ⟨0, by omega⟩
    have hblk_eq : ∀ i : Fin q, blk (s i) = blk (s i0) := by
      intro i
      by_cases hi : i = i0
      · rw [hi]
      · exact hsame (s i) (s i0) (hsc i i0 hi)
    have hlinj : Function.Injective (fun i => loc (s i)) := by
      intro i j hij
      by_contra hne
      have hne_s : s i ≠ s j := fun e => hne (hsinj e)
      have hb : blk (s i) = blk (s j) := (hblk_eq i).trans (hblk_eq j).symm
      apply hne_s
      apply Fin.ext
      have hd' : (s i).1 / L = (s j).1 / L := congrArg Fin.val hb
      have hm' : (s i).1 % L = (s j).1 % L := congrArg Fin.val hij
      have ex := Nat.div_add_mod (s i).1 L
      have ey := Nat.div_add_mod (s j).1 L
      have hmul : L * ((s i).1 / L) = L * ((s j).1 / L) := congrArg (L * ·) hd'
      omega
    have hcard := Fintype.card_le_of_injective _ hlinj
    simp only [Fintype.card_fin] at hcard
    omega

def HasMonoKstK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (s t : ℕ) : Prop :=
  ∃ (a : Fin s → Fin N) (b : Fin t → Fin N),
    Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ (∀ i j, col (a i) (b j) = c)

/-- **All-`k` `5^k` Off-Diagonal Even-Wheel vs Complete Bipartite `K_{s,t}`.** -/
theorem wheel_vs_bipartite_offdiag_all_k_base5 (k m s t : ℕ) (hk : 4 ≤ k) (hm : 2 ≤ m)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (s + t - 1)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (s + t - 1)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 1 → ¬ HasMonoWheelK _ k col c (2 * m - 1)) ∧
      ¬ HasMonoKstK _ k col ⟨k - 1, by omega⟩ s t := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  let M : ℕ := (139 * 5 ^ (k - 4) + 1) / 2
  set L := s + t - 1
  have hLpos : 0 < L := by omega
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hLpos).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hLpos⟩
  let col2 : Fin (M * L) → Fin (M * L) → Fin k := fun x y =>
    if blk x = blk y then ⟨k - 1, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by omega⟩
  have hsym2 : IsSymmK (M * L) k col2 := by
    intro x y
    dsimp only [col2]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; exact congrArg Fin.val (hs1 _ _))
  refine ⟨col2, hsym2, ?_, ?_⟩
  · intro c hc ⟨f, _, hspokes, hrim⟩
    obtain ⟨bip, hbip⟩ := hlb1
    have hdiff : ∀ x y : Fin (M * L), col2 x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy
      dsimp only [col2] at hxy
      by_cases hb : blk x = blk y
      · simp only [hb, ↓reduceIte] at hxy
        have hv : k - 1 = c.1 := congrArg Fin.val hxy
        omega
      · simp only [hb, ↓reduceIte] at hxy
        exact ⟨hb, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let hub : Fin M := blk (f ⟨0, by omega⟩)
    apply no_two_coloring_odd_cycle m hm (fun i => bip ⟨c.1, hc⟩ hub (blk (f ⟨i.1 + 1, by omega⟩)))
    intro i
    have hs1' := hdiff _ _ (hspokes i)
    have hs2' := hdiff _ _ (hspokes ⟨(i.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩)
    have hr' := hdiff _ _ (hrim i)
    exact hbip ⟨c.1, hc⟩ hub _ _ hs1'.1 hs2'.1 hr'.1 hs1'.2 hs2'.2 hr'.2
  · intro ⟨a, b, hainj, hbinj, hdisj, habc⟩
    have hsame : ∀ x y : Fin (M * L), col2 x y = ⟨k - 1, by omega⟩ → blk x = blk y := by
      intro x y hxy
      dsimp only [col2] at hxy
      by_cases hb : blk x = blk y
      · exact hb
      · simp only [hb, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = k - 1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2
        omega
    let i0 : Fin s := ⟨0, by omega⟩
    let j0 : Fin t := ⟨0, by omega⟩
    have hblk_b : ∀ j : Fin t, blk (b j) = blk (a i0) := fun j => (hsame _ _ (habc i0 j)).symm
    have hblk_a : ∀ i : Fin s, blk (a i) = blk (a i0) := fun i => (hsame _ _ (habc i j0)).trans (hblk_b j0)
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hb hne heq
      apply hne
      apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hb
      have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L
      have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'
      omega
    let g : Fin s ⊕ Fin t → Fin L
      | Sum.inl i => loc (a i)
      | Sum.inr j => loc (b j)
    have hginj : Function.Injective g := by
      intro u1 u2 hu
      cases u1 with
      | inl i1 => cases u2 with
        | inl i2 =>
          by_contra hne
          exact hloc_inj _ _ ((hblk_a i1).trans (hblk_a i2).symm) (fun e => hne (congrArg Sum.inl (hainj e))) hu
        | inr j2 => exact absurd hu (hloc_inj _ _ ((hblk_a i1).trans (hblk_b j2).symm) (hdisj i1 j2))
      | inr j1 => cases u2 with
        | inl i2 => exact absurd hu (hloc_inj _ _ ((hblk_b j1).trans (hblk_a i2).symm) (hdisj i2 j1).symm)
        | inr j2 =>
          by_contra hne
          exact hloc_inj _ _ ((hblk_b j1).trans (hblk_b j2).symm) (fun e => hne (congrArg Sum.inr (hbinj e))) hu
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega

end Base5Tower

#print axioms Base5Tower.circ_locbip_5m_minus_2
#print axioms Base5Tower.locbip_all_k_base5_pure
#print axioms Base5Tower.locbip_all_k_base5_from70
#print axioms Base5Tower.even_wheel_ramsey_all_k_base5
#print axioms Base5Tower.gen_book_p_all_k_base5
#print axioms Base5Tower.star_wheel_all_k_base5
#print axioms Base5Tower.windmill_all_k_base5
#print axioms Base5Tower.k4_ramsey_all_k_base5
#print axioms Base5Tower.wheel_vs_clique_offdiag_all_k_base5
#print axioms Base5Tower.wheel_vs_bipartite_offdiag_all_k_base5

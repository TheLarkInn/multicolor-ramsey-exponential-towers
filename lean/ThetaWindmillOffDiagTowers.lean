import Mathlib

/-!
# Theta graphs, theta-wheels, and off-diagonal products

`Θ_{a,b,d}` consists of two poles joined by internally disjoint paths of lengths `a`, `b`, `d`.

* `theta_nonbip_all_k_2pow`: `a + b` odd, `R_k(Θ_{a,b,d}) ≥ 2^k ⌊(a+b)/2⌋ + 1`
* `theta_wheel_all_k_base5`: `R_k(K_1 + Θ_{a,b,d}) ≥ L(k-1)(a + b + d - 1) + 1`
* `wheel_vs_book_offdiag_all_k_base5`, `gen_book_p_vs_book_offdiag_all_k_base5`
* `wheel_vs_fan_offdiag_all_k_base5`, `even_vs_odd_wheel_offdiag_all_k_base5`

Here `L(k) = (139 · 5^(k-3) + 1)/2` is the order of the locally bipartite host.

Checked with Lean 4.36.0 and Mathlib. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ThetaOffDiag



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
private lemma circ_locbip_5m_minus_2 (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K)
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
private lemma locbip_all_k_base5_pure (k : ℕ) (hk : 1 ≤ k) :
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
private lemma locbip_all_k_base5_from70 (k : ℕ) (hk : 3 ≤ k) :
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

/-! ## Part 4: All-`k` Odd-Cycle & Non-Bipartite Theta Graph Ramsey Theorem (`2^k · m + 1`) -/

def HasMonoCycleK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (L : ℕ) : Prop :=
  ∃ v : Fin L → Fin N, Function.Injective v ∧
    ∀ a : Fin L, col (v a)
      (v ⟨(a.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a))⟩) = c

/-- **All-`k` Multicolor Odd-Cycle & Non-Bipartite Theta Ramsey Theorem.**
    For every `k ≥ 1` and every `m ≥ 1`, there exists a symmetric `k`-coloring of `K_{2^k * m}`
    with no monochromatic odd cycle `C_{2m+1}` (hence no monochromatic non-bipartite Theta graph
    containing `C_{2m+1}`), proving `R_k(C_{2m+1}) ≥ 2^k * m + 1`. -/
private lemma odd_cycle_all_k_2pow (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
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
private lemma fan_ramsey_32_over_7 (n : ℕ) (hn : 7 ≤ n) :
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



/-! ## Part 5: Explicit Generalized Theta `Θ_{a,b,d}`, `5^k` Theta-Wheels, and Hybrid Off-Diagonal Towers. -/

/-- Vertex `i` along a path of length `L` from `u` (`i = 0`) to `v` (`i = L`) via internal vertices `p : Fin (L - 1) → Fin N`. -/
def pathVert {N : ℕ} (L : ℕ) (u v : Fin N) (p : Fin (L - 1) → Fin N) (i : Fin (L + 1)) : Fin N :=
  if h0 : i.1 = 0 then u
  else if hL : i.1 = L then v
  else p ⟨i.1 - 1, by omega⟩

/-- Monochromatic generalized Theta graph `Θ_{a, b, d}` in color `c`:
    two distinct poles `u ≠ v` joined by three internally vertex-disjoint paths of lengths `a, b, d`
    (total order `a + b + d - 1`). -/
def HasMonoThetaK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (a b d : ℕ) : Prop :=
  ∃ (u v : Fin N) (pA : Fin (a - 1) → Fin N) (pB : Fin (b - 1) → Fin N) (pD : Fin (d - 1) → Fin N),
    u ≠ v ∧
    Function.Injective pA ∧ Function.Injective pB ∧ Function.Injective pD ∧
    (∀ i, pA i ≠ u ∧ pA i ≠ v) ∧
    (∀ i, pB i ≠ u ∧ pB i ≠ v) ∧
    (∀ i, pD i ≠ u ∧ pD i ≠ v) ∧
    (∀ i j, pA i ≠ pB j) ∧ (∀ i j, pA i ≠ pD j) ∧ (∀ i j, pB i ≠ pD j) ∧
    (∀ i : Fin a, col (pathVert a u v pA ⟨i.1, by omega⟩) (pathVert a u v pA ⟨i.1 + 1, by omega⟩) = c) ∧
    (∀ i : Fin b, col (pathVert b u v pB ⟨i.1, by omega⟩) (pathVert b u v pB ⟨i.1 + 1, by omega⟩) = c) ∧
    (∀ i : Fin d, col (pathVert d u v pD ⟨i.1, by omega⟩) (pathVert d u v pD ⟨i.1 + 1, by omega⟩) = c)

/-- Every monochromatic `Θ_{a, b, d}` contains an explicit monochromatic cycle `C_{a + b}`. -/
private lemma theta_has_cycle {N K a b d : ℕ} {col : Fin N → Fin N → Fin K} {c : Fin K}
    (hsym : IsSymmK N K col) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hth : HasMonoThetaK N K col c a b d) :
    HasMonoCycleK N K col c (a + b) := by
  obtain ⟨u, v, pA, pB, pD, huv, hAi, hBi, _, hAuv, hBuv, _, hAB, _, _, heA, heB, _⟩ := hth
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  let cyc : Fin (a + b) → Fin N := fun t =>
    if ht : t.1 < a then pathVert a u v pA ⟨t.1, by omega⟩
    else pathVert b u v pB ⟨a + b - t.1, by omega⟩
  have hcinj : Function.Injective cyc := by
    intro t1 t2 ht
    by_contra hne
    have hval_ne : t1.1 ≠ t2.1 := fun e => hne (Fin.ext e)
    dsimp only [cyc] at ht
    by_cases h1 : t1.1 < a <;> by_cases h2 : t2.1 < a
    · simp only [h1, h2, ↓reduceDIte] at ht
      unfold pathVert at ht
      by_cases z1 : t1.1 = 0 <;> by_cases z2 : t2.1 = 0
      · exact hval_ne (by omega)
      · have l2 : t2.1 ≠ a := by omega
        simp only [z1, z2, l2, ↓reduceDIte] at ht
        exact (hAuv ⟨t2.1 - 1, by omega⟩).1 ht.symm
      · have l1 : t1.1 ≠ a := by omega
        simp only [z1, z2, l1, ↓reduceDIte] at ht
        exact (hAuv ⟨t1.1 - 1, by omega⟩).1 ht
      · have l1 : t1.1 ≠ a := by omega
        have l2 : t2.1 ≠ a := by omega
        simp only [z1, z2, l1, l2, ↓reduceDIte] at ht
        have he := congrArg Fin.val (hAi ht)
        dsimp only at he; omega
    · simp only [h1, h2, ↓reduceDIte] at ht
      unfold pathVert at ht
      have zb2 : a + b - t2.1 ≠ 0 := by omega
      by_cases z1 : t1.1 = 0 <;> by_cases lb2 : a + b - t2.1 = b
      · simp only [z1, lb2, hb0, ↓reduceDIte] at ht; exact huv ht
      · simp only [z1, lb2, zb2, ↓reduceDIte] at ht; exact (hBuv ⟨a + b - t2.1 - 1, by omega⟩).1 ht.symm
      · have l1 : t1.1 ≠ a := by omega
        simp only [z1, l1, lb2, hb0, ↓reduceDIte] at ht; exact (hAuv ⟨t1.1 - 1, by omega⟩).2 ht
      · have l1 : t1.1 ≠ a := by omega
        simp only [z1, l1, lb2, zb2, ↓reduceDIte] at ht
        exact hAB ⟨t1.1 - 1, by omega⟩ ⟨a + b - t2.1 - 1, by omega⟩ ht
    · simp only [h1, h2, ↓reduceDIte] at ht
      unfold pathVert at ht
      have zb1 : a + b - t1.1 ≠ 0 := by omega
      by_cases z2 : t2.1 = 0 <;> by_cases lb1 : a + b - t1.1 = b
      · simp only [z2, lb1, hb0, ↓reduceDIte] at ht; exact huv ht.symm
      · simp only [z2, lb1, zb1, ↓reduceDIte] at ht; exact (hBuv ⟨a + b - t1.1 - 1, by omega⟩).1 ht
      · have l2 : t2.1 ≠ a := by omega
        simp only [z2, l2, lb1, hb0, ↓reduceDIte] at ht; exact (hAuv ⟨t2.1 - 1, by omega⟩).2 ht.symm
      · have l2 : t2.1 ≠ a := by omega
        simp only [z2, l2, lb1, zb1, ↓reduceDIte] at ht
        exact hAB ⟨t2.1 - 1, by omega⟩ ⟨a + b - t1.1 - 1, by omega⟩ ht.symm
    · simp only [h1, h2, ↓reduceDIte] at ht
      unfold pathVert at ht
      have zb1 : a + b - t1.1 ≠ 0 := by omega
      have zb2 : a + b - t2.1 ≠ 0 := by omega
      by_cases lb1 : a + b - t1.1 = b <;> by_cases lb2 : a + b - t2.1 = b
      · exact hval_ne (by omega)
      · simp only [lb1, lb2, hb0, zb2, ↓reduceDIte] at ht; exact (hBuv ⟨a + b - t2.1 - 1, by omega⟩).2 ht.symm
      · simp only [lb1, lb2, hb0, zb1, ↓reduceDIte] at ht; exact (hBuv ⟨a + b - t1.1 - 1, by omega⟩).2 ht
      · simp only [lb1, lb2, zb1, zb2, ↓reduceDIte] at ht
        have he := congrArg Fin.val (hBi ht)
        dsimp only at he; omega
  refine ⟨cyc, hcinj, fun t => ?_⟩
  by_cases h1 : t.1 + 1 < a
  · have ht1 : t.1 < a := by omega
    have hmod : (t.1 + 1) % (a + b) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨t.1 + 1, by omega⟩ := Fin.ext hmod
    rw [hnx]; dsimp only [cyc]; simp only [ht1, h1, ↓reduceDIte]
    exact heA ⟨t.1, ht1⟩
  · by_cases h2 : t.1 < a
    · -- t.1 = a - 1: edge from pathVert a (a - 1) to cyc a = v = pathVert a a
      have hmod : (t.1 + 1) % (a + b) = a := by rw [show t.1 + 1 = a by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨a, by omega⟩ := Fin.ext hmod
      rw [hnx]; dsimp only [cyc]
      have ha_n : ¬ a < a := Nat.lt_irrefl a
      simp only [h2, ha_n, ↓reduceDIte]
      have hv_eq : pathVert b u v pB ⟨a + b - a, by omega⟩ = pathVert a u v pA ⟨t.1 + 1, by omega⟩ := by
        unfold pathVert
        have bL : a + b - a = b := by omega
        have aL : t.1 + 1 = a := by omega
        have ha0' : a ≠ 0 := by omega
        have hb0' : b ≠ 0 := by omega
        simp only [bL, aL, ha0', hb0', ↓reduceDIte]
      rw [hv_eq]; exact heA ⟨t.1, h2⟩
    · by_cases h3 : t.1 + 1 < a + b
      · -- a ≤ t.1 < a + b - 1: edge along path B in reverse
        have hmod : (t.1 + 1) % (a + b) = t.1 + 1 := Nat.mod_eq_of_lt h3
        have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨t.1 + 1, h3⟩ := Fin.ext hmod
        rw [hnx]; dsimp only [cyc]
        have hn1 : ¬ t.1 + 1 < a := by omega
        simp only [h2, hn1, ↓reduceDIte]
        rw [hsym]
        have hi : (⟨a + b - (t.1 + 1), by omega⟩ : Fin (b + 1)) = ⟨(a + b - t.1 - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj : (⟨a + b - t.1, by omega⟩ : Fin (b + 1)) = ⟨(a + b - t.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi, hj]; exact heB ⟨a + b - t.1 - 1, by omega⟩
      · -- t.1 = a + b - 1: wraps to 0 = u = pathVert b 0
        have hmod : (t.1 + 1) % (a + b) = 0 := by rw [show t.1 + 1 = a + b by omega]; exact Nat.mod_self _
        have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [hnx]; dsimp only [cyc]
        have h0a : (0 : ℕ) < a := by omega
        simp only [h2, h0a, ↓reduceDIte]
        have hu_eq : pathVert a u v pA ⟨0, by omega⟩ = pathVert b u v pB ⟨0, by omega⟩ := by
          unfold pathVert; simp
        have h1_eq : (⟨a + b - t.1, by omega⟩ : Fin (b + 1)) = ⟨0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hu_eq, h1_eq, hsym]; exact heB ⟨0, by omega⟩

/-- **All-`k` Non-Bipartite Generalized Theta `Θ_{a,b,d}` Ramsey Theorem.**
    For every `k ≥ 1` and every non-bipartite Theta graph `Θ_{a, b, d}` (`a, b, d ≥ 1`, `a + b ≥ 3` odd):
      `R_k(Θ_{a, b, d}) ≥ 2^k * ((a + b) / 2) + 1`. -/
theorem theta_nonbip_all_k_2pow (k a b d : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsum : 3 ≤ a + b) (hodd : (a + b) % 2 = 1) :
    ∃ col : Fin (2 ^ k * ((a + b) / 2)) → Fin (2 ^ k * ((a + b) / 2)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoThetaK _ k col c a b d := by
  obtain ⟨col, hsym, hnc⟩ := odd_cycle_all_k_2pow k ((a + b) / 2) hk (by omega)
  refine ⟨col, hsym, fun c hth => ?_⟩
  have hcyc := theta_has_cycle hsym ha hb hth
  have hcyc' : HasMonoCycleK (2 ^ k * ((a + b) / 2)) k col c (2 * ((a + b) / 2) + 1) := by
    convert hcyc using 1; omega
  exact hnc c hcyc'

/-- Monochromatic Theta-Wheel `K_1 + Θ_{a, b, d}` (hub `h` connected to all `a + b + d - 1` vertices of `Θ_{a, b, d}`;
    total order `a + b + d`). -/
def HasMonoThetaWheelK (N K : ℕ) (col : Fin N → Fin N → Fin K) (c : Fin K) (a b d : ℕ) : Prop :=
  ∃ (h u v : Fin N) (pA : Fin (a - 1) → Fin N) (pB : Fin (b - 1) → Fin N) (pD : Fin (d - 1) → Fin N),
    h ≠ u ∧ h ≠ v ∧ u ≠ v ∧
    col h u = c ∧ col h v = c ∧
    Function.Injective pA ∧ Function.Injective pB ∧ Function.Injective pD ∧
    (∀ i, pA i ≠ h ∧ pA i ≠ u ∧ pA i ≠ v ∧ col h (pA i) = c) ∧
    (∀ i, pB i ≠ h ∧ pB i ≠ u ∧ pB i ≠ v ∧ col h (pB i) = c) ∧
    (∀ i, pD i ≠ h ∧ pD i ≠ u ∧ pD i ≠ v ∧ col h (pD i) = c) ∧
    (∀ i j, pA i ≠ pB j) ∧ (∀ i j, pA i ≠ pD j) ∧ (∀ i j, pB i ≠ pD j) ∧
    (∀ i : Fin a, col (pathVert a u v pA ⟨i.1, by omega⟩) (pathVert a u v pA ⟨i.1 + 1, by omega⟩) = c) ∧
    (∀ i : Fin b, col (pathVert b u v pB ⟨i.1, by omega⟩) (pathVert b u v pB ⟨i.1 + 1, by omega⟩) = c) ∧
    (∀ i : Fin d, col (pathVert d u v pD ⟨i.1, by omega⟩) (pathVert d u v pD ⟨i.1 + 1, by omega⟩) = c)

/-- **All-`k` `5^k` Theta-Wheel `K_1 + Θ_{a,b,d}` Ramsey Theorem.**
    For every `k ≥ 4` and every non-bipartite `Θ_{a,b,d}` (`a, b, d ≥ 1`, `a + b ≥ 3` odd):
      `R_k(K_1 + Θ_{a, b, d}) ≥ ((139 * 5^(k - 4) + 1) / 2) * (a + b + d - 1) + 1`. -/
theorem theta_wheel_all_k_base5 (k a b d : ℕ) (hk : 4 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hsum : 3 ≤ a + b) (hodd : (a + b) % 2 = 1) :
    ∃ col : Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (a + b + d - 1)) →
            Fin (((139 * 5 ^ (k - 4) + 1) / 2) * (a + b + d - 1)) → Fin k,
      IsSymmK _ k col ∧ ∀ c : Fin k, ¬ HasMonoThetaWheelK _ k col c a b d := by
  have hloc := locbip_from70_graph (k - 1) (by omega)
  rw [show k - 1 - 3 = k - 4 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  let M : ℕ := (139 * 5 ^ (k - 4) + 1) / 2
  let L : ℕ := a + b + d - 1
  have hLpos : 0 < L := by omega
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hLpos).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hLpos⟩
  let col : Fin (M * L) → Fin (M * L) → Fin k := fun x y =>
    if blk x = blk y then ⟨k - 1, by omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by omega⟩
  have hsym : IsSymmK (M * L) k col := by
    intro x y; dsimp only [col]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact Fin.ext (by dsimp only; exact congrArg Fin.val (hs1 _ _))
  refine ⟨col, hsym, fun c ⟨h, u, v, pA, pB, pD, hhu, hhv, huv, hchu, hchv,
                          hAi, hBi, hDi, hAp, hBp, hDp, hAB, hAD, hBD, heA, heB, heD⟩ => ?_⟩
  by_cases hc : c.1 < k - 1
  · -- Cross-block color `c < k - 1`: `cyc` gives an odd cycle `C_{a+b}` inside `N_c(blk h)`
    obtain ⟨bip, hbip⟩ := hlb1
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy; have hv : k - 1 = c.1 := congrArg Fin.val hxy; omega
      · simp only [hbe, ↓reduceIte] at hxy; exact ⟨hbe, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let cyc : Fin (a + b) → Fin (M * L) := fun t =>
      if ht : t.1 < a then pathVert a u v pA ⟨t.1, by omega⟩
      else pathVert b u v pB ⟨a + b - t.1, by omega⟩
    have hspoke : ∀ t : Fin (a + b), col h (cyc t) = c := by
      intro t; dsimp only [cyc]; split_ifs with ht
      · unfold pathVert; split_ifs
        · exact hchu
        · exact hchv
        · exact (hAp _).2.2.2
      · unfold pathVert; split_ifs
        · exact hchu
        · exact hchv
        · exact (hBp _).2.2.2
    have hrim : ∀ t : Fin (a + b), col (cyc t) (cyc ⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩) = c := by
      intro t
      by_cases h1 : t.1 + 1 < a
      · have ht1 : t.1 < a := by omega
        have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨t.1 + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hnx]; dsimp only [cyc]; simp only [ht1, h1, ↓reduceDIte]; exact heA ⟨t.1, ht1⟩
      · by_cases h2 : t.1 < a
        · have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨a, by omega⟩ :=
            Fin.ext (by rw [show t.1 + 1 = a by omega]; exact Nat.mod_eq_of_lt (by omega))
          rw [hnx]; dsimp only [cyc]
          have ha_n : ¬ a < a := Nat.lt_irrefl a
          simp only [h2, ha_n, ↓reduceDIte]
          have hv_eq : pathVert b u v pB ⟨a + b - a, by omega⟩ = pathVert a u v pA ⟨t.1 + 1, by omega⟩ := by
            unfold pathVert
            have bL : a + b - a = b := by omega
            have aL : t.1 + 1 = a := by omega
            have ha0' : a ≠ 0 := by omega
            have hb0' : b ≠ 0 := by omega
            simp only [bL, aL, ha0', hb0', ↓reduceDIte]
          rw [hv_eq]; exact heA ⟨t.1, h2⟩
        · by_cases h3 : t.1 + 1 < a + b
          · have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨t.1 + 1, h3⟩ :=
              Fin.ext (Nat.mod_eq_of_lt h3)
            rw [hnx]; dsimp only [cyc]
            have hn1 : ¬ t.1 + 1 < a := by omega
            simp only [h2, hn1, ↓reduceDIte]; rw [hsym]
            have hi : (⟨a + b - (t.1 + 1), by omega⟩ : Fin (b + 1)) = ⟨a + b - t.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hj : (⟨a + b - t.1, by omega⟩ : Fin (b + 1)) = ⟨(a + b - t.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi, hj]; exact heB ⟨a + b - t.1 - 1, by omega⟩
          · have hnx : (⟨(t.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨0, by omega⟩ :=
              Fin.ext (by rw [show t.1 + 1 = a + b by omega]; exact Nat.mod_self _)
            rw [hnx]; dsimp only [cyc]
            have h0a : (0 : ℕ) < a := by omega
            simp only [h2, h0a, ↓reduceDIte]
            have hu_eq : pathVert a u v pA ⟨0, by omega⟩ = pathVert b u v pB ⟨0, by omega⟩ := by unfold pathVert; simp
            have h1_eq : (⟨a + b - t.1, by omega⟩ : Fin (b + 1)) = ⟨0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu_eq, h1_eq, hsym]; exact heB ⟨0, by omega⟩
    let m : ℕ := (a + b + 1) / 2
    have hm : 2 ≤ m := by omega
    have h2m : 2 * m - 1 = a + b := by omega
    apply no_two_coloring_odd_cycle m hm (fun i => bip ⟨c.1, hc⟩ (blk h) (blk (cyc ⟨i.1, by omega⟩)))
    intro i
    have hs1' := hdiff h (cyc ⟨i.1, by omega⟩) (hspoke ⟨i.1, by omega⟩)
    have hs2' := hdiff h (cyc ⟨(i.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩) (hspoke ⟨(i.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩)
    have hr' := hdiff _ _ (hrim ⟨i.1, by omega⟩)
    have hmod_eq : (i.1 + 1) % (2 * m - 1) = (i.1 + 1) % (a + b) := congrArg ((i.1 + 1) % ·) h2m
    have hlt_ab : (i.1 + 1) % (2 * m - 1) < a + b := by rw [hmod_eq]; exact Nat.mod_lt _ (by omega)
    have hcast : (⟨(i.1 + 1) % (2 * m - 1), hlt_ab⟩ : Fin (a + b)) = ⟨(i.1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext hmod_eq
    rw [hcast]
    exact hbip ⟨c.1, hc⟩ (blk h) _ _ hs1'.1 hs2'.1 hr'.1 hs1'.2 hs2'.2 hr'.2
  · -- Last color `k - 1`: all `a + b + d = L + 1` vertices (`h, u, v, pA, pB, pD`) share `blk h`, contradicting `Fin L`
    have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · exact hbe
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hbe hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hbe
      have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L; have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'; omega
    let raw : Fin 3 ⊕ (Fin (a - 1) ⊕ (Fin (b - 1) ⊕ Fin (d - 1))) → Fin (M * L)
      | Sum.inl ⟨0, _⟩ => h
      | Sum.inl ⟨1, _⟩ => u
      | Sum.inl ⟨_, _⟩ => v
      | Sum.inr (Sum.inl i) => pA i
      | Sum.inr (Sum.inr (Sum.inl i)) => pB i
      | Sum.inr (Sum.inr (Sum.inr i)) => pD i
    have hraw_blk : ∀ z, blk (raw z) = blk h := by
      intro z
      rcases z with j | iA | iB | iD
      · fin_cases j
        · rfl
        · exact (hsame h u hchu).symm
        · exact (hsame h v hchv).symm
      · exact (hsame h (pA iA) (hAp iA).2.2.2).symm
      · exact (hsame h (pB iB) (hBp iB).2.2.2).symm
      · exact (hsame h (pD iD) (hDp iD).2.2.2).symm
    have hraw_inj : Function.Injective raw := by
      intro z1 z2 hz
      rcases z1 with j1 | iA1 | iB1 | iD1 <;> rcases z2 with j2 | iA2 | iB2 | iD2
      · fin_cases j1 <;> fin_cases j2 <;> dsimp only [raw] at hz
        · rfl
        · exact absurd hz hhu
        · exact absurd hz hhv
        · exact absurd hz.symm hhu
        · rfl
        · exact absurd hz huv
        · exact absurd hz.symm hhv
        · exact absurd hz.symm huv
        · rfl
      · fin_cases j1
        · exact absurd hz.symm (hAp iA2).1
        · exact absurd hz.symm (hAp iA2).2.1
        · exact absurd hz.symm (hAp iA2).2.2.1
      · fin_cases j1
        · exact absurd hz.symm (hBp iB2).1
        · exact absurd hz.symm (hBp iB2).2.1
        · exact absurd hz.symm (hBp iB2).2.2.1
      · fin_cases j1
        · exact absurd hz.symm (hDp iD2).1
        · exact absurd hz.symm (hDp iD2).2.1
        · exact absurd hz.symm (hDp iD2).2.2.1
      · fin_cases j2
        · exact absurd hz (hAp iA1).1
        · exact absurd hz (hAp iA1).2.1
        · exact absurd hz (hAp iA1).2.2.1
      · exact congrArg (Sum.inr ∘ Sum.inl) (hAi hz)
      · exact absurd hz (hAB iA1 iB2)
      · exact absurd hz (hAD iA1 iD2)
      · fin_cases j2
        · exact absurd hz (hBp iB1).1
        · exact absurd hz (hBp iB1).2.1
        · exact absurd hz (hBp iB1).2.2.1
      · exact absurd hz.symm (hAB iA2 iB1)
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (hBi hz)
      · exact absurd hz (hBD iB1 iD2)
      · fin_cases j2
        · exact absurd hz (hDp iD1).1
        · exact absurd hz (hDp iD1).2.1
        · exact absurd hz (hDp iD1).2.2.1
      · exact absurd hz.symm (hAD iA2 iD1)
      · exact absurd hz.symm (hBD iB2 iD1)
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (hDi hz)
    have hginj : Function.Injective (fun z => loc (raw z)) := by
      intro z1 z2 hz; by_contra hne
      exact hloc_inj (raw z1) (raw z2) ((hraw_blk z1).trans (hraw_blk z2).symm)
        (fun e => hne (hraw_inj e)) hz
    have hcard := Fintype.card_le_of_injective _ hginj
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega


/-! ## Part 6: `5^k` Hybrid Off-Diagonal Towers (Even-Wheel / p-Book vs all-`n` Book / `(32/7)n` Fan / Odd-Wheel) -/

/-- **`5^k` × all-`n` Book Off-Diagonal Tower — no Prime Restriction, no Threshold.**
    For every `k ≥ 5`, every `m ≥ 2`, and every `n ≥ 1`:
      `R(W_{2m}^{k-2}, B_n, B_n) ≥ ((139 * 5^(k - 5) + 1) / 2) * ((7 * n) / 2) + 1`. -/
theorem wheel_vs_book_offdiag_all_k_base5 (k m n : ℕ) (hk : 5 ≤ k) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ col : Fin (((139 * 5 ^ (k - 5) + 1) / 2) * ((7 * n) / 2)) →
            Fin (((139 * 5 ^ (k - 5) + 1) / 2) * ((7 * n) / 2)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 2 → ¬ HasMonoWheelK _ k col c (2 * m - 1)) ∧
      (∀ c : Fin k, k - 2 ≤ c.1 → ¬ HasMonoBookK _ k col c n) := by
  have hloc := locbip_from70_graph (k - 2) (by omega)
  rw [show k - 2 - 3 = k - 5 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  obtain ⟨c2, hs2, hnb2⟩ := book_ramsey_2color_every_n n hn
  let M : ℕ := (139 * 5 ^ (k - 5) + 1) / 2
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
  · intro c hc ⟨f, _, hspokes, hrim⟩
    obtain ⟨bip, hbip⟩ := hlb1
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : k - 2 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy; omega
      · simp only [hbe, ↓reduceIte] at hxy; exact ⟨hbe, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let hub : Fin M := blk (f ⟨0, by omega⟩)
    apply no_two_coloring_odd_cycle m hm (fun i => bip ⟨c.1, hc⟩ hub (blk (f ⟨i.1 + 1, by omega⟩)))
    intro i
    have hs1' := hdiff _ _ (hspokes i)
    have hs2' := hdiff _ _ (hspokes ⟨(i.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩)
    have hr' := hdiff _ _ (hrim i)
    exact hbip ⟨c.1, hc⟩ hub _ _ hs1'.1 hs2'.1 hr'.1 hs1'.2 hs2'.2 hr'.2
  · intro c hc ⟨u, v, g, huv, hcuv, hginj, hpg⟩
    have hsame : ∀ x y : Fin (M * L), col x y = c →
        blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - (k - 2), by omega⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : k - 2 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy
        exact ⟨hbe, Fin.ext (by dsimp only; omega)⟩
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hbe hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hbe; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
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

/-- **`5^k` Generalized `p`-Spine Book × all-`n` Book Off-Diagonal Tower.**
    For every `p ≥ 3`, every `k ≥ 5`, every `m ≥ 1`, and every `n ≥ 1`:
      `R((B_m^{(p)})^{k-2}, B_n, B_n) ≥ ((139 * 5^(k - 5) + 1) / 2) * ((7 * n) / 2) + 1`. -/
theorem gen_book_p_vs_book_offdiag_all_k_base5 (p k m n : ℕ) (hp : 3 ≤ p) (hk : 5 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ col : Fin (((139 * 5 ^ (k - 5) + 1) / 2) * ((7 * n) / 2)) →
            Fin (((139 * 5 ^ (k - 5) + 1) / 2) * ((7 * n) / 2)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 2 → ¬ HasMonoGenBookPK _ k col c p m) ∧
      (∀ c : Fin k, k - 2 ≤ c.1 → ¬ HasMonoBookK _ k col c n) := by
  have hloc := locbip_from70_graph (k - 2) (by omega)
  rw [show k - 2 - 3 = k - 5 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  obtain ⟨c2, hs2, hnb2⟩ := book_ramsey_2color_every_n n hn
  let M : ℕ := (139 * 5 ^ (k - 5) + 1) / 2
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
  · intro c hc ⟨s, g, _, hsc, _, hpg⟩
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : k - 2 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy; omega
      · simp only [hbe, ↓reduceIte] at hxy; exact ⟨hbe, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let j0 : Fin m := ⟨0, by omega⟩
    let clq : Fin (p + 1) → Fin M := fun t =>
      if ht : t.1 < p then blk (s ⟨t.1, ht⟩) else blk (g j0)
    apply locBip_no_clique (show 4 ≤ p + 1 by omega) hlb1 ⟨c.1, hc⟩
    refine ⟨clq, ?_, ?_⟩
    · intro a b hab; by_contra hne
      dsimp only [clq] at hab
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hne' : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun e => hne (Fin.ext (by simpa using congrArg Fin.val e))
        exact (hdiff _ _ (hsc _ _ hne')).1 hab
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact (hdiff _ _ (hpg j0 ⟨a.1, ha⟩).2).1 hab
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact (hdiff _ _ (hpg j0 ⟨b.1, hb⟩).2).1 hab.symm
      · exact hne (Fin.ext (by omega))
    · intro a b hne; dsimp only [clq]
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte]
        have hne' : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun e => hne (Fin.ext (by simpa using congrArg Fin.val e))
        exact (hdiff _ _ (hsc _ _ hne')).2
      · simp only [ha, hb, ↓reduceDIte]; exact (hdiff _ _ (hpg j0 ⟨a.1, ha⟩).2).2
      · simp only [ha, hb, ↓reduceDIte]; rw [hs1]; exact (hdiff _ _ (hpg j0 ⟨b.1, hb⟩).2).2
      · exact absurd (Fin.ext (by omega)) hne
  · intro c hc ⟨u, v, g, huv, hcuv, hginj, hpg⟩
    have hsame : ∀ x y : Fin (M * L), col x y = c →
        blk x = blk y ∧ c2 (loc x) (loc y) = ⟨c.1 - (k - 2), by omega⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : k - 2 + (c2 (loc x) (loc y)).1 = c.1 := congrArg Fin.val hxy
        exact ⟨hbe, Fin.ext (by dsimp only; omega)⟩
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hbe hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hbe; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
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

/-- **`5^k` × `(32/7)n` Even-Wheel vs Fan/Friendship `F_n = W_3^{(n)}` Hybrid Tower.**
    For every `k ≥ 5`, every `m ≥ 2`, and every `n ≥ 7`:
      `R(W_{2m}^{k-2}, F_n, F_n) ≥ ((139 * 5^(k - 5) + 1) / 2) * (4*n + 4*n/7) + 1`. -/
theorem wheel_vs_fan_offdiag_all_k_base5 (k m n : ℕ) (hk : 5 ≤ k) (hm : 2 ≤ m) (hn : 7 ≤ n) :
    ∃ col : Fin (((139 * 5 ^ (k - 5) + 1) / 2) * (4 * n + 4 * n / 7)) →
            Fin (((139 * 5 ^ (k - 5) + 1) / 2) * (4 * n + 4 * n / 7)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 2 → ¬ HasMonoWheelK _ k col c (2 * m - 1)) ∧
      (∀ c : Fin k, k - 2 ≤ c.1 → ¬ HasMonoFanK _ k col c n) := by
  have hloc := locbip_from70_graph (k - 2) (by omega)
  rw [show k - 2 - 3 = k - 5 by omega] at hloc
  obtain ⟨c1, hs1, hlb1⟩ := hloc
  obtain ⟨hs2b, hnf2b_r, hnf2b_b⟩ := fan_ramsey_32_over_7 n hn
  let c2b := col32 n
  let M : ℕ := (139 * 5 ^ (k - 5) + 1) / 2
  let L : ℕ := 4 * n + 4 * n / 7
  have hLpos : 0 < L := by omega
  let blk : Fin (M * L) → Fin M := fun x => ⟨x.1 / L, (Nat.div_lt_iff_lt_mul hLpos).2 x.2⟩
  let loc : Fin (M * L) → Fin L := fun x => ⟨x.1 % L, Nat.mod_lt x.1 hLpos⟩
  let col : Fin (M * L) → Fin (M * L) → Fin k := fun x y =>
    if blk x = blk y then ⟨k - 2 + (if c2b (loc x) (loc y) then 0 else 1), by split_ifs <;> omega⟩
    else ⟨(c1 (blk x) (blk y)).1, by have := (c1 (blk x) (blk y)).2; omega⟩
  have hsym : IsSymmK (M * L) k col := by
    intro x y; dsimp only [col]
    by_cases h1 : blk x = blk y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1.symm)]
      exact Fin.ext (by dsimp only [c2b]; exact congrArg (fun b : Bool => k - 2 + if b then 0 else 1) (hs2b (loc x) (loc y)))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h1))]
      exact Fin.ext (by dsimp only; rw [hs1])
  refine ⟨col, hsym, ?_, ?_⟩
  · intro c hc ⟨f, _, hspokes, hrim⟩
    obtain ⟨bip, hbip⟩ := hlb1
    have hdiff : ∀ x y : Fin (M * L), col x y = c → blk x ≠ blk y ∧ c1 (blk x) (blk y) = ⟨c.1, hc⟩ := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : k - 2 + (if c2b (loc x) (loc y) then 0 else 1) = c.1 := congrArg Fin.val hxy; omega
      · simp only [hbe, ↓reduceIte] at hxy; exact ⟨hbe, Fin.ext (by simpa using congrArg Fin.val hxy)⟩
    let hub : Fin M := blk (f ⟨0, by omega⟩)
    apply no_two_coloring_odd_cycle m hm (fun i => bip ⟨c.1, hc⟩ hub (blk (f ⟨i.1 + 1, by omega⟩)))
    intro i
    have hs1' := hdiff _ _ (hspokes i)
    have hs2' := hdiff _ _ (hspokes ⟨(i.1 + 1) % (2 * m - 1), Nat.mod_lt _ (by omega)⟩)
    have hr' := hdiff _ _ (hrim i)
    exact hbip ⟨c.1, hc⟩ hub _ _ hs1'.1 hs2'.1 hr'.1 hs1'.2 hs2'.2 hr'.2
  · intro c hc ⟨f, hfinj, hfan⟩
    let bval : Bool := decide (c.1 = k - 2)
    have hsame : ∀ x y : Fin (M * L), col x y = c → blk x = blk y ∧ c2b (loc x) (loc y) = bval := by
      intro x y hxy; dsimp only [col] at hxy
      by_cases hbe : blk x = blk y
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : k - 2 + (if c2b (loc x) (loc y) then 0 else 1) = c.1 := congrArg Fin.val hxy
        refine ⟨hbe, ?_⟩
        cases hcb : c2b (loc x) (loc y) <;> simp [hcb] at hv <;> dsimp only [bval]
        · have : c.1 ≠ k - 2 := by omega
          simp [this]
        · have : c.1 = k - 2 := by omega
          simp [this]
      · simp only [hbe, ↓reduceIte] at hxy
        have hv : (c1 (blk x) (blk y)).1 = c.1 := congrArg Fin.val hxy
        have := (c1 (blk x) (blk y)).2; omega
    have hloc_inj : ∀ x y : Fin (M * L), blk x = blk y → x ≠ y → loc x ≠ loc y := by
      intro x y hbe hne heq; apply hne; apply Fin.ext
      have hd' : x.1 / L = y.1 / L := congrArg Fin.val hbe; have hm' : x.1 % L = y.1 % L := congrArg Fin.val heq
      have ex := Nat.div_add_mod x.1 L; have ey := Nat.div_add_mod y.1 L
      have hmul : L * (x.1 / L) = L * (y.1 / L) := congrArg (L * ·) hd'; omega
    have hblk_f : ∀ t : Fin (2 * n + 1), blk (f t) = blk (f ⟨0, by omega⟩) := by
      intro t
      by_cases ht : t.1 = 0
      · have : t = ⟨0, by omega⟩ := Fin.ext ht; rw [this]
      · let i : Fin n := ⟨(t.1 - 1) / 2, by omega⟩
        by_cases hp : (t.1 - 1) % 2 = 0
        · have heq : t = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          rw [heq]; exact (hsame _ _ (hfan i).1).1.symm
        · have heq : t = ⟨2 * i.1 + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          rw [heq]; exact (hsame _ _ (hfan i).2.1).1.symm
    have hfm : HasMonoFan L c2b bval n := by
      refine ⟨fun t => loc (f t), ?_, fun i => ?_⟩
      · intro t1 t2 ht; by_contra hne
        exact hloc_inj (f t1) (f t2) ((hblk_f t1).trans (hblk_f t2).symm) (fun e => hne (hfinj e)) ht
      · exact ⟨(hsame _ _ (hfan i).1).2, (hsame _ _ (hfan i).2.1).2, (hsame _ _ (hfan i).2.2).2⟩
    cases hb : bval
    · rw [hb] at hfm; exact hnf2b_b hfm
    · rw [hb] at hfm; exact hnf2b_r hfm

/-- **`5^k` × `(32/7)n` Even-Wheels vs Odd-Wheels `W_{2n+1}` Hybrid Tower.**
    Every odd wheel `W_{2n+1} = K_1 + C_{2n}` contains the fan `F_n = K_1 + n · K_2` via alternate
    rim edges, yielding for every `k ≥ 5`, every `m ≥ 2`, and every `n ≥ 7`:
      `R(W_{2m}^{k-2}, W_{2n+1}, W_{2n+1}) ≥ ((139 * 5^(k - 5) + 1) / 2) * (4*n + 4*n/7) + 1`. -/
theorem even_vs_odd_wheel_offdiag_all_k_base5 (k m n : ℕ) (hk : 5 ≤ k) (hm : 2 ≤ m) (hn : 7 ≤ n) :
    ∃ col : Fin (((139 * 5 ^ (k - 5) + 1) / 2) * (4 * n + 4 * n / 7)) →
            Fin (((139 * 5 ^ (k - 5) + 1) / 2) * (4 * n + 4 * n / 7)) → Fin k,
      IsSymmK _ k col ∧
      (∀ c : Fin k, c.1 < k - 2 → ¬ HasMonoWheelK _ k col c (2 * m - 1)) ∧
      (∀ c : Fin k, k - 2 ≤ c.1 → ¬ HasMonoWheelK _ k col c (2 * n)) := by
  obtain ⟨col, hsym, hnw, hnf⟩ := wheel_vs_fan_offdiag_all_k_base5 k m n hk hm hn
  refine ⟨col, hsym, hnw, fun c hc ⟨f, hfinj, hspokes, hrim⟩ => ?_⟩
  apply hnf c hc
  refine ⟨f, hfinj, fun i => ?_⟩
  have h1 := hspokes ⟨2 * i.1, by omega⟩
  have h2 := hspokes ⟨2 * i.1 + 1, by omega⟩
  have h3 := hrim ⟨2 * i.1, by omega⟩
  have hmod : (2 * i.1 + 1) % (2 * n) = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
  have hidx : (⟨(2 * i.1 + 1) % (2 * n) + 1, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * i.1 + 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx] at h3
  exact ⟨h1, h2, h3⟩

end ThetaOffDiag

#print axioms ThetaOffDiag.theta_nonbip_all_k_2pow
#print axioms ThetaOffDiag.theta_wheel_all_k_base5
#print axioms ThetaOffDiag.wheel_vs_book_offdiag_all_k_base5
#print axioms ThetaOffDiag.gen_book_p_vs_book_offdiag_all_k_base5
#print axioms ThetaOffDiag.wheel_vs_fan_offdiag_all_k_base5
#print axioms ThetaOffDiag.even_vs_odd_wheel_offdiag_all_k_base5

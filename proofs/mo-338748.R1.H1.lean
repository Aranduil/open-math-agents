import OMAReductions.R_mo_338748_R1
import Mathlib

-- Credit: @bigdegenenergy

-- u = inv p is an involution on s = range p with fixed points 0, 1 and p - 1. The total displacement
-- is a double sum over pairs (i, j), and (i, j) to (u j, u i) preserves double sums over s, so it is
-- enough to check a pointwise identity for the symmetrised summand.
open Finset OMA.S_mo_338748 in
theorem OMA.solution : OMA.R_mo_338748_R1.H1 :=
  by
  intro p hp h5 u s
  have : Fact p.Prime := ⟨hp⟩
  have hsum := OMA.R_mo_338748_R1.sum_inverse p hp
  have hlt : ∀ i, u i ∈ s := fun i => mem_range.2 (ZMod.val_lt _)
  have huu : ∀ i < p, u (u i) = i := fun i hi => by simp [u, inv, Nat.mod_eq_of_lt hi]
  -- the three fixed points
  have h3 : (s.filter fun i => u i = i).card = 3 :=
    card_eq_three.2 ⟨0, 1, p - 1, by omega, by omega, by omega, by
      have c : ∀ a < p, ∀ b < p, ((a : ZMod p) = b ↔ a = b) := fun a ha b hb =>
        ⟨CharP.natCast_injOn_Iio (ZMod p) p ha hb, congrArg _⟩
      ext i
      have : i < p → (u i = i ↔ i = p - 1 ∨ i = 0 ∨ i = 1) := fun hi => by
        rw [← c _ (mem_range.1 (hlt i)) i hi, ← c i hi (p - 1) (by omega), ← c i hi 0 hp.pos,
          ← c i hi 1 hp.one_lt]
        simp [u, inv, inv_eq_self₀, Nat.cast_pred hp.pos]
      simp [s]
      omega⟩
  -- crossings as a double sum over s; pairs through 0 contribute nothing
  have hc : (cr p : ℤ) = ∑ i ∈ s, ∑ j ∈ s,
      if i < j ∧ ((j ≤ u i ∧ u i < u j) ∨ (u i < u j ∧ u j < i)) then (1 : ℤ) else 0 := by
    rw [← sum_product', sum_boole, cr]
    congr 2
    ext ⟨i, j⟩
    have h0 : i = 0 → inv p i = 0 := fun h => by simp [inv, h]
    simp [u, s]
    omega
  -- the number of two-cycles
  have htr : ∑ i ∈ s, ∑ j ∈ s, (if u i = j ∧ i < j then (1 : ℤ) else 0) = ((p - 3) / 2 : ℕ) := by
    simp only [ite_and, sum_ite_eq, hlt, if_true]
    have : ∑ i ∈ s, ((if i < u i then (1 : ℤ) else 0) + (if u i < u (u i) then 1 else 0) +
        if u i = i then 1 else 0) = ∑ i ∈ s, 1 := sum_congr rfl fun i hi => by
      rw [huu i (mem_range.1 hi)]
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, hsum fun i => if i < u i then 1 else 0,
      sum_boole (fun i => u i = i), h3, sum_const, card_range, nsmul_one] at this
    simp only [s] at this ⊢
    omega
  -- the symmetrisation principle
  have sym : ∀ f : ℕ → ℕ → ℤ, (∀ i < p, ∀ j < p, f i j + f (u j) (u i) = 0) →
      ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := fun f h => by
    have e : ∑ i ∈ s, ∑ j ∈ s, f (u j) (u i) = ∑ i ∈ s, ∑ j ∈ s, f i j :=
      sum_comm.trans <| (sum_congr rfl fun j _ => hsum (f (u j))).trans <|
        hsum fun j => ∑ i ∈ s, f j i
    have h' := sum_eq_zero (s := s) fun i hi =>
      sum_eq_zero (s := s) fun j hj => h i (mem_range.1 hi) j (mem_range.1 hj)
    simp only [sum_add_distrib, e] at h'
    omega
  -- each displacement as two interval counts
  have hterm : ∀ i ∈ s, |(i : ℤ) - u i| = (∑ j ∈ s, if i < j ∧ j ≤ u i then (1 : ℤ) else 0) +
      ∑ j ∈ s, if j < i ∧ u i ≤ j then (1 : ℤ) else 0 := fun i hi => by
    have := mem_range.1 hi
    have := mem_range.1 (hlt i)
    rw [sum_boole, sum_boole,
      show s.filter (fun j => i < j ∧ j ≤ u i) = Ioc i (u i) by ext; simp [s]; omega,
      show s.filter (fun j => j < i ∧ u i ≤ j) = Ico (u i) i by ext; simp [s]; omega]
    simp [abs_eq_max_neg]
    omega
  rw [sum_congr rfl hterm, sum_add_distrib, hc, ← htr]
  nth_rw 5 [sum_comm]
  rw [← sub_eq_zero]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sym
  intro i hi j hj
  have : u i = j ↔ u j = i := ⟨fun h => h ▸ huu i hi, fun h => h ▸ huu j hj⟩
  have : u i = u j ↔ i = j := ⟨fun h => by rw [← huu i hi, h, huu j hj], congrArg u⟩
  rw [huu i hi, huu j hj]
  by_cases h : i < j <;> simp [*] <;> split_ifs <;> omega

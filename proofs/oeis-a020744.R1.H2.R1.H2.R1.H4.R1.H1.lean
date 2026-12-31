import OMAReductions.R_oeis_a020744_R1_H2_R1_H2_R1_H4_R1

-- Credit: @artnoage
-- Source: https://oeis.org/A020744
open Finset
open scoped ComplexConjugate

theorem OMA.solution : OMA.R_oeis_a020744_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro M _ P bound
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, ← AddChar.map_neg_eq_conj, sum_mul, mul_sum]
  rw [sum_comm]
  have diag (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      (p : ZMod M) - q = 0 ↔ p = q := by
    rw [sub_eq_zero]
    constructor
    · intro he
      have hh := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt (bound p hp), ZMod.val_natCast_of_lt (bound q hq)] at hh
    · exact fun he ↦ by rw [he]
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_comm,
    ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_comm]
  simp only [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  rw [sum_eq_single_of_mem p hp]
  · simp
  · intro q hq hne
    rw [if_neg (mt (diag q hq p hp).mp hne), Nat.cast_zero]

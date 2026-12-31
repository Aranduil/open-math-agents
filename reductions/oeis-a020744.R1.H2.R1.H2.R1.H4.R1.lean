import OMAReductions.R_oeis_a020744_R1_H2_R1_H2_R1

-- Credit: @artnoage
-- Source: https://oeis.org/A020744
-- Finite circle method. A modulus larger than three times the cutoff
-- prevents a congruence of three primes from wrapping around.
namespace OMA.R_oeis_a020744_R1_H2_R1_H2_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (P : Finset ℕ), (∀ p ∈ P, p < M) →
    ∑ k : ZMod M, ‖∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod M))‖^2 = (M : ℝ) * P.card

-- Only a lower bound on the large Fourier coefficients is needed.
-- The omitted frequencies cost at most B times the total quadratic energy.
def H2 : Prop :=
  ∀ n : ℕ, 400000 < n → Odd n →
    let P := (range (n+1)).filter Nat.Prime
    let S := fun k : ZMod (3*n+1) ↦ ∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (3*n+1)))
    ∃ B : ℝ, (n : ℝ) / Real.log n ^ 4 ≤ B ∧
      B * ((3*n+1 : ℕ) : ℝ) * P.card <
        ∑ k ∈ univ.filter (fun k ↦ B < ‖S k‖),
          (S k ^ 3 * ZMod.stdAddChar (k * -(n : ZMod (3*n+1)))).re

private lemma vanish (M : ℕ) [NeZero M] (P : Finset ℕ) (n : ℕ)
    (h : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, (p : ZMod M) + q + r ≠ n) :
    (∑ k : ZMod M, (∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod M))) ^ 3 *
      ZMod.stdAddChar (k * -(n : ZMod M))) = 0 := by
  simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun p hp ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun q hq ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun r hr ↦ ?_
  simp only [← AddChar.map_add_eq_mul, ← mul_add, ← sub_eq_add_neg]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M),
    if_neg (sub_ne_zero.mpr (h r hr q hq p hp)), Nat.cast_zero]

theorem main : H1 → H2 → OMA.R_oeis_a020744_R1_H2_R1_H2_R1.H4 := by
  intro energy spectrum n hn odd
  let P := (range (n+1)).filter Nat.Prime
  let S := fun k : ZMod (3*n+1) ↦ ∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (3*n+1)))
  let F := fun k : ZMod (3*n+1) ↦ S k ^ 3 * ZMod.stdAddChar (k * -(n : ZMod (3*n+1)))
  obtain ⟨B,hB,major⟩ := spectrum n hn odd
  have pos : 0 ≤ B := le_trans (by positivity) hB
  let A := univ.filter (fun k ↦ B < ‖S k‖)
  change B * ((3*n+1 : ℕ) : ℝ) * P.card < ∑ k ∈ A, (F k).re at major
  have mem (p) (hp : p ∈ P) : p < n+1 ∧ Nat.Prime p :=
    ⟨mem_range.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have en := energy (3*n+1) P (fun p hp ↦ by have := (mem p hp).1; omega)
  have minor : -(∑ k ∈ Aᶜ, (F k).re) ≤ B * ((3*n+1 : ℕ) : ℝ) * P.card := by
    rw [mul_assoc, ← en, mul_sum, ← sum_neg_distrib]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ)
      (fun _ _ _ ↦ mul_nonneg pos (sq_nonneg _)))
    apply sum_le_sum
    intro k hk
    have small : ‖S k‖ ≤ B := le_of_not_gt fun h ↦
      mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,h⟩)
    calc
      -(F k).re ≤ ‖F k‖ := by simpa using Complex.re_le_norm (-F k)
      _ = ‖S k‖ * ‖S k‖^2 := by
        unfold F
        rw [norm_mul, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, pow_succ']
      _ ≤ B * ‖S k‖^2 := mul_le_mul_of_nonneg_right small (sq_nonneg _)
  by_contra fail
  have zero : ∑ k, F k = 0 := by
    apply vanish (3*n+1) P n
    intro p hp q hq r hr he
    have lp := (mem p hp).1
    have lq := (mem q hq).1
    have lr := (mem r hr).1
    rw [← Nat.cast_add, ← Nat.cast_add] at he
    have e := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : p+q+r < 3*n+1),
        ZMod.val_natCast_of_lt (by omega : n < 3*n+1)] at e
    exact fail ⟨p,q,r,(mem p hp).2,(mem q hq).2,(mem r hr).2,e.symm⟩
  have tot := sum_add_sum_compl A (fun k ↦ (F k).re)
  rw [← Complex.re_sum univ F, zero, Complex.zero_re] at tot
  linarith only [tot,minor,major]

end OMA.R_oeis_a020744_R1_H2_R1_H2_R1_H4_R1

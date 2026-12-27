import OMAStatements.S_oeis_a005430
import Mathlib.Tactic

/-! A shorter form of @KoaOkano's coefficient proof. Both marked sums use
the same identity for a binomial coefficient multiplied by its index. -/

open OMA.S_oeis_a005430 Finset Polynomial

namespace AperyMotzkin

private lemma lifted (p w : ℤ[X]) (c : ℤ) (m : ℕ) :
    (p*(w+C c*X)^m).coeff m =
      ∑ j ∈ range (m+1), (m.choose j : ℤ)*c^(m-j)*(p*w^j).coeff j := by
  rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ m := by have := mem_range.mp hj; omega
  have rearrange : p * (w^j * (C c * X)^(m-j) * (m.choose j : ℤ[X])) =
      C ((m.choose j : ℤ)*c^(m-j)) * ((p*w^j)*X^(m-j)) := by
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [rearrange, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show m-(m-j) = j by omega]

private lemma evenCoe (j d : ℕ) :
    (((1+X^2)^j : ℤ[X]).coeff d) = if 2 ∣ d then (j.choose (d/2) : ℤ) else 0 := by
  have e : (1+X^2)^j = expand ℤ 2 ((1+X)^j : ℤ[X]) := by simp [expand_X]
  rw [e, coeff_expand (by decide : 0 < 2), coeff_one_add_X_pow]

private lemma middle (j : ℕ) :
    (((1+X)*(1+X^2)^j : ℤ[X]).coeff j) = (j.choose (j/2) : ℤ) := by
  cases j with
  | zero => simp
  | succ m =>
    rw [add_mul, one_mul, coeff_add, coeff_X_mul, evenCoe, evenCoe]
    split_ifs <;> first | omega | simp [show m/2 = (m+1)/2 by omega]

private lemma firstCoe (j : ℕ) :
    (((1+X)*((1+X)^2)^j : ℤ[X]).coeff j) = ((2*j+1).choose j : ℤ) := by
  rw [← pow_mul, ← pow_succ', coeff_one_add_X_pow]

private lemma identity (m : ℕ) :
    (∑ j ∈ range (m+1), (m.choose j : ℤ)*(-1 : ℤ)^(m-j)*((2*j+1).choose j : ℤ)) =
      ∑ j ∈ range (m+1), (m.choose j : ℤ)*(j.choose (j/2) : ℤ) := by
  have lhs := lifted (1+X) ((1+X)^2) (-1) m
  have rhs := lifted (1+X) (1+X^2) 1 m
  simp only [firstCoe] at lhs
  simp only [middle, one_pow, mul_one] at rhs
  have same : ((1+X)^2 + C (-1)*X : ℤ[X]) = (1+X^2)+C 1*X := by simp; ring
  rw [← lhs, same, rhs]

private lemma central (j : ℕ) : ((2*(j+1)).choose (j+1) : ℤ) = 2*((2*j+1).choose j : ℤ) := by
  have h : (2*(j+1)).choose (j+1) = 2*(2*j+1).choose j := by
    rw [show 2*(j+1) = (2*j+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
    omega
  exact_mod_cast h

end AperyMotzkin

open AperyMotzkin in
theorem OMA.solution : type_of% @OMA.S_oeis_a005430.main := by
  rintro (_|m)
  · simp [a, A132894]
  have mark (j : ℕ) : ((m : ℤ)+1) * (m.choose j : ℤ) =
      ((m+1).choose (j+1) : ℤ) * ((j:ℤ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m j
  have h := identity m
  conv_rhs at h => rw [← sum_range_reflect _ (m+1)]
  refine Eq.trans ?_ ((congrArg (fun z => 2*((m:ℤ)+1)*z) h).trans ?_)
  · rw [sum_range_succ', mul_sum]
    simp only [a, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
    refine sum_congr rfl fun j _ => ?_
    rw [central]
    push_cast
    linear_combination -2 * (-1:ℤ)^(m-j) * ((2*j+1).choose j : ℤ) * mark j
  · rw [A132894, sum_range_succ' (fun k => (k:ℤ) * ((m+1).choose k : ℤ) *
        ((m+1-k).choose ((m+1-k)/2):ℤ)) (m+1)]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hj))]
    push_cast
    linear_combination 2 * ((m-j).choose ((m-j)/2):ℤ) * mark j

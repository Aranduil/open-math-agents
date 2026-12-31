import OMAStatements.S_oeis_a342645
open OMA.S_oeis_a342645

open Polynomial Finset
namespace A342645Aux

/-- Extract the initial power of X before reading a coefficient. -/
lemma shiftAux (A B : ℚ[X]) (m j : ℕ) :
    (A * (X * B)^j).coeff m = if j ≤ m then (A * B^j).coeff (m-j) else 0 := by
  rw [mul_pow, mul_left_comm, coeff_X_pow_mul']

lemma coeff_binomial (A B : ℚ[X]) (m N : ℕ) :
    (A * (1 + X * B) ^ N).coeff m =
      ∑ j ∈ range (m + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m := by
  rw [add_comm, add_pow, mul_sum, finsetSum_coeff]
  simp only [one_pow, mul_one, ← mul_assoc, coeff_mul_natCast]
  refine sum_congr_of_eq_on_inter ?_ ?_ λ _ _ _ ↦ mul_comm _ _
  · intro j _ hj
    simp only [mem_range] at hj
    rw [shiftAux, if_neg (by omega), zero_mul]
  · intro j _ hj
    simp only [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The coefficients `c_j = [X^m] (euler m * (X * logTail m)^j)`. -/
noncomputable def cc (m j : ℕ) : ℚ :=
  (euler m * (X * logTail m) ^ j).coeff m

/-- The diagonal polynomial `P_m = ∑_{j ≤ m} (c_j / j!) * descPochhammer_{m+j}`. -/
noncomputable def PP (m : ℕ) : ℚ[X] :=
  ∑ j ∈ range (m + 1), C (cc m j / (j.factorial : ℚ)) * descPochhammer ℚ (m + j)

end A342645Aux

open A342645Aux
theorem OMA.solution : type_of% @OMA.S_oeis_a342645.main := by
  intro m
  have L : (PP m).natDegree ≤ 2*m := by
    unfold PP
    refine natDegree_sum_le_of_forall_le _ _ λ j hj ↦ ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    have := mem_range.mp hj
    omega
  have top : (PP m).coeff (2*m) = ((2 : ℚ)^m * m.factorial)⁻¹ := by
    have e : (euler m).eval 0 = 1 := by
      rw [euler, eval_prod]
      exact prod_eq_one λ j _ ↦ by simp
    have t : (logTail m).eval 0 = 2⁻¹ := by
      rw [logTail, eval_finsetSum, sum_range_succ']
      simp
    have h1 : (descPochhammer ℚ (m + m)).coeff (2 * m) = 1 := by
      simpa [two_mul,descPochhammer_natDegree] using (monic_descPochhammer ℚ (m + m)).coeff_natDegree
    rw [PP, finsetSum_coeff, sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul, h1,
      mul_one, cc, shiftAux, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_mul,
      eval_pow, e, t, one_mul, inv_pow, div_eq_mul_inv, mul_inv]
    intro j hj
    have := mem_range.mp hj
    have hd : (descPochhammer ℚ (m+j)).natDegree < 2*m := by rw [descPochhammer_natDegree]; omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  have D := natDegree_eq_of_le_of_coeff_ne_zero L (by rw [top]; positivity)
  refine ⟨PP m, D, by rw [leadingCoeff, D, top], ?_⟩
  intro n h
  unfold triangle
  rw [if_pos (Nat.sub_le n m), Nat.sub_sub_self h, coeff_binomial, mul_sum]
  unfold PP
  rw [eval_finsetSum]
  refine sum_congr rfl λ j _ ↦ ?_
  have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  unfold cc
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right m j), Nat.add_sub_cancel_left,
    Nat.descFactorial_eq_factorial_mul_choose (n - m) j]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hf]
  ring

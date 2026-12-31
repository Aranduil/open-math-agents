import OMAStatements.S_oeis_a098348

open Finset Nat OMA.S_oeis_a098348 Polynomial

private noncomputable def P : ℕ[X] := 1 + X
private noncomputable def Q : ℕ[X] := X + C 2

private lemma wt (N b : ℕ) : (P * Q ^ N).coeff b = ∑ l ∈ range (N + 1), (l + 1).choose b * N.choose l := by
  rw [show Q = P + 1 by unfold Q P; rw [map_ofNat C 2]; ring, add_pow, mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun l _ => ?_
  rw [one_pow, mul_one, show P * (P ^ l * (N.choose l : ℕ[X])) = C (N.choose l) * P ^ (l + 1) by
      have hc : C (N.choose l) = (N.choose l : ℕ[X]) := C_eq_natCast _; rw [hc, pow_succ]; ring, coeff_C_mul]
  simp [P, coeff_one_add_X_pow, mul_comm]

private lemma rc (b j : ℕ) (hj : j ≤ b) : (P * Q ^ b).coeff (b - j) = 2 ^ j * ((b + 1).choose (j + 1) + b.choose (j + 1)) := by
  unfold P; rw [add_mul, one_mul, coeff_add]
  have hm : (Q ^ b).coeff (b - j) = 2 ^ j * b.choose j := by
    unfold Q; rw [coeff_X_add_C_pow, Nat.sub_sub_self hj, choose_symm hj]; rfl
  rw [hm]
  by_cases he : j = b
  · subst j; simp [choose_succ_self]
  · have hjs : j + 1 ≤ b := by omega
    conv_lhs => rw [show b - j = (b - (j + 1)) + 1 by omega]
    rw [coeff_X_mul]; unfold Q
    rw [coeff_X_add_C_pow, Nat.sub_sub_self hjs, choose_symm hjs, choose_succ_succ']
    simp only [cast_id, pow_succ]; ring

private lemma oe (m b : ℕ) : ontoWays m b = b.factorial * stirlingSecond m b := by
  induction m generalizing b with
  | zero => cases b <;> simp [ontoWays]
  | succ m ih => cases b with
    | zero => simp [ontoWays]
    | succ b => rw [ontoWays, ih, ih, stirlingSecond_succ_succ, factorial_succ]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a098348.main := fun r m => by
  have isp : ∀ b, ∑ l ∈ range (r + b + 1), (l + 1).choose b * (r + b).choose l =
      ∑ j ∈ range (r + 1), (2 ^ (r - j) * r.choose j) * (2 ^ j * ((b + 1).choose (j + 1) + b.choose (j + 1))) := fun b => by
    rw [← wt, pow_add, show Q ^ r = ∑ j ∈ range (r + 1), C (2 ^ (r - j) * r.choose j) * X ^ j by
        conv_lhs => rw [Q, add_pow]
        exact sum_congr rfl fun j _ => by
          have hc : C (r.choose j) = (r.choose j : ℕ[X]) := C_eq_natCast _
          rw [map_mul, map_pow, hc]; ring,
      ← mul_assoc, mul_sum, sum_mul, finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [show P * (C (2 ^ (r - j) * r.choose j) * X ^ j) * Q ^ b = C (2 ^ (r - j) * r.choose j) * (X ^ j * (P * Q ^ b)) by ring,
      coeff_C_mul, coeff_X_pow_mul']
    by_cases hj : j ≤ b
    · simp only [if_pos hj, rc b j hj]
    · simp [hj, choose_eq_zero_of_lt (by omega : b + 1 < j + 1), choose_eq_zero_of_lt (by omega : b < j + 1)]
  have sp : ∀ j, ∑ i ∈ range (m + 1), (i + 1).choose (j + 1) * i.factorial * stirlingSecond (m + 1) (i + 1) =
      ∑ i ∈ range (m + 1), ((i + 1).choose (j + 1) + i.choose (j + 1)) * ontoWays m i := fun j => by
    have pe : ∀ i, i.factorial * stirlingSecond (m + 1) (i + 1) = ontoWays m i + ontoWays m (i + 1) := fun i => by
      rw [oe, oe, stirlingSecond_succ_succ, factorial_succ]; ring
    simp_rw [mul_assoc, pe, mul_add, add_mul]; rw [sum_add_distrib, sum_add_distrib]; congr 1
    rw [sum_range_succ (fun i => (i + 1).choose (j + 1) * ontoWays m (i + 1)),
      sum_range_succ' (fun i => i.choose (j + 1) * ontoWays m i)]
    simp [show ontoWays m (m + 1) = 0 by rw [oe, stirlingSecond_eq_zero_of_lt (by omega), mul_zero],
      choose_eq_zero_of_lt (by omega : 0 < j + 1)]
  unfold hookCount; simp_rw [isp, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← mul_sum, ← mul_sum, sp, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

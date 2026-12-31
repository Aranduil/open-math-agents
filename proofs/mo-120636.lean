import OMAStatements.S_mo_120636

-- Source: https://mathoverflow.net/questions/120636 (Josh, original question, CC BY-SA)
-- Credit: user39430, derivative formula in comment 541537. Statement by @dwilfand-sys.
-- Credit: @Genbox, original proof. Earlier shortenings by @AmitPinchasi and @dreadloop.
-- Credit: @hb6026-blip, shorter reindexing using the zero terminal weight.

open Polynomial Finset bernsteinPolynomial

noncomputable def P (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (f j) * bernsteinPolynomial ℝ n j

theorem OMA.solution : type_of% @OMA.S_mo_120636.main := by
  refine ⟨fun f n p => ?_, fun x => max 1 (x + 1), 1,
    fun x => zero_lt_one.trans_le (le_max_left _ _),
    (convexOn_const 1 convex_univ).sup ((convexOn_id convex_univ).add_const 1),
    fun p _ => by norm_num [sum_range_succ, bernsteinPolynomial]; ring⟩
  have hd : (P n f).derivative = (n : ℝ[X]) * P (n - 1) (fun j => f (j + 1) - f j) := by
    cases n with
    | zero => simp [P, bernsteinPolynomial]
    | succ n =>
      -- Split the same weighted sum at both ends. Its last weight has index n+1.
      have shift := sum_range_succ' (fun j => C (f j) * bernsteinPolynomial ℝ n j) (n + 1)
      rw [sum_range_succ _ (n + 1), eq_zero_of_lt ℝ (Nat.lt_succ_self n),
        mul_zero, add_zero] at shift
      unfold P
      rw [derivative_sum, sum_range_succ' _ (n + 1)]
      simp only [derivative_C_mul, derivative_succ,
        bernsteinPolynomial.derivative_zero, Nat.succ_sub_one, map_sub, sub_mul,
        mul_left_comm (C _) ((n + 1 : ℕ) : ℝ[X]), mul_sub, sum_sub_distrib, ← mul_sum]
      rw [shift]
      ring
  have h := (P n f).hasDerivAt p
  rw [hd] at h
  simpa only [P, eval_mul, eval_natCast, eval_C, eval_finsetSum] using h

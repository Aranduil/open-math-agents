import OMAStatements.S_oeis_a185943

open PowerSeries

-- Problem: A185943: Riordan array ((1/(1-x))^m, x*A000108(x)), m = 2.
-- Upstream: formal-conjectures statements/oeis-a185943.lean:0 (declaration OMA.S_oeis_a185943.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: (1-x)^(-1) is the series with all coefficients 1, so multiplying by it takes
-- partial sums, and multiplying by (1-x)^(-2) takes partial sums twice. Column 1 is
-- (1-x)^(-2) x C(x), so R(n+1,1) is the double partial sum of the Catalan numbers up to n.
-- Column 2 is (1-x)^(-2) x^2 C(x)^2, and the coefficient of x^k in C(x)^2 is catalan(k+1)
-- (the Catalan recurrence), so R(n+2,2) is the double partial sum of catalan(k+1), which is A014143(n).

open OMA.S_oeis_a185943 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a185943.main := by
  have hinv : ((1 : ℚ⟦X⟧) - X)⁻¹ = mk 1 :=
    ((eq_inv_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)).symm
  have psum (F : ℚ⟦X⟧) n : coeff n ((1 - X)⁻¹ * F) = ∑ k ∈ Finset.range (n + 1), coeff k F := by
    rw [hinv, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp
  have psum2 (F : ℚ⟦X⟧) n : coeff n ((1 - X)⁻¹ ^ 2 * F) =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), coeff k F := by
    simp_rw [sq, mul_assoc, psum]
  have hC k : coeff k catGF = catalan k := coeff_mk _ _
  have hCC k : coeff k (catGF * catGF) = catalan (k + 1) := by
    rw [coeff_mul, catalan_succ', Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hC, hC, Nat.cast_mul]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    show coeff (N + 1) (((1 : ℚ⟦X⟧) - X)⁻¹ ^ 2 * (X * catGF) ^ 1) = _
    rw [show ((1 : ℚ⟦X⟧) - X)⁻¹ ^ 2 * (X * catGF) ^ 1 = X * ((1 - X)⁻¹ ^ 2 * catGF) by ring,
      coeff_succ_X_mul, psum2]
    simp [A014140, hC]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + 1 := ⟨n - 2, by omega⟩
    rw [show N + 1 + 1 - 2 = N by omega]
    show coeff (N + 1 + 1) (((1 : ℚ⟦X⟧) - X)⁻¹ ^ 2 * (X * catGF) ^ 2) = _
    rw [show ((1 : ℚ⟦X⟧) - X)⁻¹ ^ 2 * (X * catGF) ^ 2 = X * (X * ((1 - X)⁻¹ ^ 2 * (catGF * catGF))) by ring,
      coeff_succ_X_mul, coeff_succ_X_mul, psum2]
    simp [A014143, A014138, hCC]

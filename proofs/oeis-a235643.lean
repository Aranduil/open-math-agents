import OMAStatements.S_oeis_a235643
open PowerSeries

-- Problem: A235643: Total number of sides of a tetraflake-like fractal after n iterations, a(1) = 16 (see comments).
-- Upstream: formal-conjectures statements/oeis-a235643.lean:0 (declaration OMA.S_oeis_a235643.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: with T(n) = Sum_{i=3..n} 2*3^(n-i+1)*a(i-3) one has T(n+1) = 3 T(n) + 6 a(n-2),
-- and eliminating T from the rules at n and n+1 gives a(n+1) = 6 a(n) - 7 a(n-1) for n >= 2.
-- The closed form satisfies the same recurrence because (3 -+ sqrt 2)^2 = 6 (3 -+ sqrt 2) - 7,
-- and agrees at n = 1, 2 (a(1) = 16, a(2) = 68); the g.f. follows by comparing coefficients.

open OMA.S_oeis_a235643 in
theorem OMA.solution : type_of% @OMA.S_oeis_a235643.main := by
  intro a h0 h1 hrec
  have hR : ∀ m, a (m + 3) + 7 * a (m + 1) = 6 * a (m + 2) := by
    intro m
    have e2 := hrec (m + 2) (by omega)
    have e3 := hrec (m + 2 + 1) (by omega)
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero] at e2
    rw [show m + 2 + 1 - 1 = m + 2 by omega, show m + 2 + 1 - 2 = m + 1 by omega,
      Finset.sum_Icc_succ_top (show 3 ≤ m + 2 + 1 by omega)] at e3
    have hs : ∑ i ∈ Finset.Icc 3 (m + 2), 2 * 3 ^ (m + 2 + 1 - i + 1) * a (i - 3) =
        3 * ∑ i ∈ Finset.Icc 3 (m + 2), 2 * 3 ^ (m + 2 - i + 1) * a (i - 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show m + 2 + 1 - i + 1 = m + 2 - i + 1 + 1 by omega]
      ring
    rw [hs, show m + 2 + 1 - (m + 2 + 1) + 1 = 1 by omega, show m + 2 + 1 - 3 = m by omega,
      pow_one] at e3
    show a (m + 2 + 1) + 7 * a (m + 1) = 6 * a (m + 2)
    omega
  have ha2 : a 2 = 68 := by simp_all
  obtain ⟨F, hF_def⟩ : ∃ F : ℕ → ℝ, ∀ n, F n = Real.sqrt 2 * ((3 - Real.sqrt 2) ^ n *
      (-1 + Real.sqrt 2) + (1 + Real.sqrt 2) * (3 + Real.sqrt 2) ^ n) := ⟨_, fun _ => rfl⟩
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hF : ∀ n, F (n + 2) = 6 * F (n + 1) - 7 * F n := by grind
  have hR' : ∀ m, (a (m + 3) : ℝ) = 6 * (a (m + 2) : ℝ) - 7 * (a (m + 1) : ℝ) := by
    intro m
    have h := congrArg (fun x : ℕ => (x : ℝ)) (hR m)
    push_cast at h
    linarith
  have hcl : ∀ k : ℕ, (a (k + 1) : ℝ) = F (k + 1) ∧ (a (k + 2) : ℝ) = F (k + 2) := by
    intro k
    induction k with
    | zero =>
      show (a 1 : ℝ) = F 1 ∧ (a 2 : ℝ) = F 2
      constructor
      · rw [h1, hF_def]
        push_cast
        grind
      · rw [ha2, hF_def]
        push_cast
        grind
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e := hF (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at e
      show (a (k + 3) : ℝ) = F (k + 3)
      rw [hR' k, ih.1, ih.2, e]
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    grind
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
    have h := congrArg (fun x : ℕ => (x : ℤ)) (hR m)
    push_cast at h
    linarith
  · have hq : ∀ k : ℕ, (a (k + 3) : ℚ) = 6 * (a (k + 2) : ℚ) - 7 * (a (k + 1) : ℚ) := by
      intro k
      have h := congrArg (fun x : ℕ => (x : ℚ)) (hR k)
      push_cast at h
      linarith
    have e : mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (7 * X ^ 2 - 6 * X + 1) =
        (C : ℚ →+* PowerSeries ℚ) 7 *
            (mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 2)
          - (C : ℚ →+* PowerSeries ℚ) 6 *
            (mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 1)
          + mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) := by
      simp only [map_ofNat]
      ring
    have e2 : (4 * X * (-7 * X + 4) : PowerSeries ℚ) =
        X ^ 1 * (C : ℚ →+* PowerSeries ℚ) 16
          - X ^ 2 * (C : ℚ →+* PowerSeries ℚ) 28 := by
      simp only [map_ofNat]
      ring
    rw [e, e2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C,
      coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n
      · norm_num
      · norm_num [h1]
      · norm_num [h1, ha2]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
      linear_combination hq k

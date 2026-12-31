import OMAStatements.S_oeis_a145656

open MeasureTheory Finset OMA.S_oeis_a145656

private noncomputable def ratio (x : ℝ) := x ^ 2 / (1 + x ^ 2)
private noncomputable def ker (k : ℕ) (x : ℝ) := x ^ (2 * k + 1) / (1 + x ^ 2) ^ (k + 1)
private noncomputable def mom (k : ℕ) := ∫ x in (0 : ℝ)..1, ker k x

theorem OMA.solution : type_of% @OMA.S_oeis_a145656.main := by
  have cK (k : ℕ) : Continuous (ker k) := (continuous_id.pow _).div ((continuous_const.add (continuous_id.pow 2)).pow _) fun _ => by positivity
  have eAt (k : ℕ) : expression (k + 1) = (2 : ℝ) ^ (k + 1) * Real.log 2 - 2 ^ (k + 2) * mom k := by
    unfold expression mom ker; rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have val : ∀ k, expression (k + 1) = (polynomialValue (k + 1) : ℝ) := fun k => by
    induction k with
    | zero =>
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun x _ => (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).log (by positivity : (1 : ℝ) + x ^ 2 ≠ 0) |>.div_const 2).congr_deriv (by simp [ker]; ring))
        ((cK 0).intervalIntegrable _ _)
      rw [eAt, show mom 0 = Real.log 2 / 2 by norm_num [mom] at hi ⊢; exact hi]; norm_num [polynomialValue]; ring
    | succ k ih =>
      have kAlt (j : ℕ) (x : ℝ) : ker j x = x / (1 + x ^ 2) * ratio x ^ j := by
        simp only [ker, ratio, div_pow, ← mul_div_mul_comm, pow_succ (1 + x ^ 2) j, pow_succ x (2 * j), pow_mul x 2 j]; congr 1 <;> ring
      have mStep : mom (k + 1) = mom k - (1 / 2 : ℝ) ^ (k + 1) / (2 * ((k : ℝ) + 1)) := by
        have pD (x : ℝ) : HasDerivAt (fun t : ℝ => ratio t ^ (k + 1) / (2 * ((k : ℝ) + 1))) (ker k x - ker (k + 1) x) x := by
          have rD : HasDerivAt ratio (2 * x / (1 + x ^ 2) ^ 2) x :=
            (((hasDerivAt_id x).pow 2).div ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)) (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)).congr_deriv (by simp; ring)
          apply ((rD.pow (k + 1)).div_const (2 * ((k : ℝ) + 1))).congr_deriv
          rw [kAlt k x, kAlt (k + 1) x, pow_succ (ratio x) k]; simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
          generalize ratio x ^ k = R; unfold ratio
          have : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
          have : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun x _ => pD x)
          (((cK k).sub (cK (k + 1))).intervalIntegrable _ _)
        rw [intervalIntegral.integral_sub ((cK k).intervalIntegrable _ _) ((cK (k + 1)).intervalIntegrable _ _)] at hi
        change mom k - mom (k + 1) = _ at hi; norm_num [ratio] at hi; linarith
      have eStep : expression (k + 2) = 2 * expression (k + 1) + 2 / ((k : ℝ) + 1) := by
        rw [eAt (k + 1), eAt, mStep, one_div_pow]; have : (k : ℝ) + 1 ≠ 0 := by positivity
        simp only [pow_succ]; field_simp; ring
      have pStep : polynomialValue (k + 2) = 2 * polynomialValue (k + 1) + 2 / ((k : ℚ) + 1) := by
        simp only [polynomialValue, show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
        rw [sum_range_succ, mul_sum]; congr 1
        · exact sum_congr rfl fun i hi => by rw [show k + 1 - i = k - i + 1 by have := mem_range.mp hi; omega, pow_succ]; ring
        · simp
      rw [eStep, pStep, ih]; push_cast; ring
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨polynomialValue (k + 1), (val k).symm, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, show polynomialValue (k + 1) = (2 : ℚ) ^ (k + 1) * harmonicPart k by
      simp only [polynomialValue, harmonicPart, Nat.add_sub_cancel, mul_sum]
      exact sum_congr rfl fun i hi => by
        rw [show (2 : ℚ) ^ (k + 1) = 2 ^ (k - i) * 2 ^ (i + 1) by rw [← pow_add]; congr 1; have := mem_range.mp hi; omega]; field_simp]
    have h := Rat.mul_num_den' ((2 ^ (k + 1) : ℕ) : ℚ) (harmonicPart k)
    simp at h
    exact (harmonicPart k).isCoprime_num_den.dvd_of_dvd_mul_right ⟨(2 : ℤ) ^ (k + 1) * ((2 : ℚ) ^ (k + 1) * harmonicPart k).den, by linear_combination h⟩

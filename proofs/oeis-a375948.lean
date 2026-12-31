import OMAStatements.S_oeis_a375948

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a375948.main := by
  rintro a b ⟨h, g⟩ h₀ hb (_ | n) hn
  · omega
  -- Pascal's identity identifies b with the binomial transform of a.
  let T (f : ℕ → ℚ) (m : ℕ) := ∑ j ∈ range (m + 1), (m.choose j : ℚ) * f j
  have B (m : ℕ) : b m = T a m := by
    induction m with
    | zero => simp [T, h, h₀]
    | succ m ih =>
      rw [hb _ (by omega), Nat.add_sub_cancel, ih]
      exact (sum_choose_succ_mul (fun i _ => a i) m).symm
  let F (f : ℕ → ℚ) := PowerSeries.mk fun i => f i / (i.factorial : ℚ)
  -- Coefficient argument adapted from proofs/oeis-a379459.lean.
  have exp_mul (f : ℕ → ℚ) :
      coeff n (F f * exp ℚ) = T f n / (n.factorial : ℚ) := by
    unfold T F
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [coeff_mk, coeff_exp, Nat.cast_choose ℚ (mem_range_succ_iff.mp hk)]
    simp
    field_simp
  change F a ^ 2 * (3 - 2 * exp ℚ) ^ 3 = 1 at g
  have dg := congrArg (d⁄dX ℚ) g
  simp [derivative_exp, show d⁄dX ℚ 2 = 0 from Derivation.map_natCast _ 2,
    show d⁄dX ℚ 3 = 0 from Derivation.map_natCast _ 3] at dg
  have ode : 3 * d⁄dX ℚ (F a) = 2 * (d⁄dX ℚ (F a) * exp ℚ) + 3 * (F a * exp ℚ) := by
    apply mul_left_cancel₀ (a := 2 * F a * (3 - 2 * exp ℚ)^2) (by
      intro e
      have := congrArg (coeff 0) e
      norm_num [coeff_zero_eq_constantCoeff_apply, F, h, map_ofNat] at this)
    linear_combination dg
  have df : d⁄dX ℚ (F a) = F (fun i => a (i + 1)) := by
    ext k
    simp [F, coeff_derivative, Nat.factorial_succ]
    field_simp
  rw [df] at ode
  apply_fun coeff n at ode
  simp [← map_ofNat (C (R := ℚ)), exp_mul] at ode
  unfold F at ode
  rw [coeff_mk] at ode
  field_simp at ode
  rw [Nat.add_sub_cancel, B]
  have t := (B (n+1)).symm.trans (hb _ (by omega))
  rw [Nat.add_sub_cancel, B] at t
  unfold T at *
  rw [sum_range_succ] at t
  simp at t
  linarith

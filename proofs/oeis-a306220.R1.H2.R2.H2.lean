import OMAReductions.R_oeis_a306220_R1_H2_R2

-- Proof of step oeis-a306220.R1.H2.R2.H2
-- Credit: @kkvirani

open Filter Real

/-- `ω q · log 2 ≤ log q`, because `2 ^ ω q ≤ ∏ p ∣ q, p ≤ q`. -/
private lemma omega_log_le {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
  have h1 : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h2 : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at h3

theorem OMA.solution : OMA.R_oeis_a306220_R1_H2_R2.H2 := by
  unfold OMA.R_oeis_a306220_R1_H2_R2.H2
  intro A B k hk
  -- `u = log (4n)` tends to infinity along `n`
  have hcast : ∀ n : ℕ, ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by intro n; push_cast; ring
  have htop : Tendsto (fun n : ℕ => ((4 * n : ℕ) : ℝ)) atTop atTop := by
    simp only [hcast]
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  -- (1) the polylogarithmic bound `log x ^ (4k) ≤ x / 8`
  have hlit : ∀ᶠ x : ℝ in atTop, Real.log x ^ (4 * k) ≤ x / 8 := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 4 * k)).def (c := (1 : ℝ) / 8) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    calc Real.log x ^ (4 * k) ≤ |Real.log x ^ (4 * k)| := le_abs_self _
      _ ≤ (1 / 8) * ‖id x‖ := by simpa using hx
      _ = x / 8 := by simp [abs_of_nonneg hx0]; ring
  -- (2) the inner bound `u + max 0 (2 log u + 3 + 2 (log u)^2 / log 2) ≤ u ^ 2`
  have hinner : ∀ᶠ u : ℝ in atTop,
      u + max 0 (2 * Real.log u + 3 + 2 * Real.log u ^ 2 / Real.log 2) ≤ u ^ 2 := by
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := Real.log 2 / 16) (by positivity)
    have h2 := (Real.isLittleO_pow_log_id_atTop (n := 1)).def (c := (1 : ℝ) / 16) (by norm_num)
    filter_upwards [h1, h2, eventually_ge_atTop (24 : ℝ)] with u hu1 hu2 hu
    have hu0 : (0 : ℝ) < u := by linarith
    have e1 : 2 * Real.log u ^ 2 / Real.log 2 ≤ u / 8 := by
      have : Real.log u ^ 2 ≤ (Real.log 2 / 16) * u := by
        calc Real.log u ^ 2 ≤ |Real.log u ^ 2| := le_abs_self _
          _ ≤ (Real.log 2 / 16) * ‖id u‖ := by simpa using hu1
          _ = (Real.log 2 / 16) * u := by simp [abs_of_nonneg hu0.le]
      rw [div_le_iff₀ hl2] at *
      nlinarith [hl2]
    have e2 : 2 * Real.log u ≤ u / 8 := by
      have : Real.log u ^ 1 ≤ (1 / 16 : ℝ) * u := by
        calc Real.log u ^ 1 ≤ |Real.log u ^ 1| := le_abs_self _
          _ ≤ (1 / 16 : ℝ) * ‖id u‖ := by simpa using hu2
          _ = (1 / 16 : ℝ) * u := by simp [abs_of_nonneg hu0.le]
      simp only [pow_one] at this
      linarith
    have e3 : (3 : ℝ) ≤ u / 8 := by linarith
    have hmax : max 0 (2 * Real.log u + 3 + 2 * Real.log u ^ 2 / Real.log 2) ≤ 3 * u / 8 := by
      apply max_le (by linarith) (by linarith)
    nlinarith [hu, hu0]
  -- assemble
  filter_upwards [htop.eventually hlit, htop.eventually (tendsto_log_atTop.eventually hinner),
    eventually_ge_atTop 1] with n hn1 hn2 hn3
  set q : ℕ := 4 * n with hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    rw [hq, hcast]; positivity
  have hqpos : 0 < q := by omega
  have hlogq : (0 : ℝ) ≤ Real.log q := by
    apply Real.log_nonneg
    rw [hq, hcast]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  -- B q is at most the simplified maximum
  have hA : (0 : ℝ) ≤ A q := le_max_left _ _
  have hB : B q ≤ max 0 (2 * Real.log (Real.log q) + 3
      + 2 * Real.log (Real.log q) ^ 2 / Real.log 2) := by
    show max 0 _ ≤ _
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have homega := omega_log_le hqpos
    have hdiv : 2 * (q.primeFactors.card : ℝ) * Real.log (Real.log q) ^ 2 / Real.log q
        ≤ 2 * Real.log (Real.log q) ^ 2 / Real.log 2 := by
      rcases eq_or_lt_of_le hlogq with h | h
      · simp [← h]
      · rw [div_le_div_iff₀ h (Real.log_pos (by norm_num))]
        nlinarith [sq_nonneg (Real.log (Real.log q)), Real.log_pos (show (1:ℝ) < 2 by norm_num)]
    linarith
  -- the main chain
  have hLnn : (0 : ℝ) ≤ Real.log (q : ℝ) + B q := by
    have : (0 : ℝ) ≤ B q := le_max_left _ _
    linarith
  have hL : Real.log (q : ℝ) + B q ≤ Real.log (q : ℝ) ^ 2 := by
    calc Real.log (q : ℝ) + B q
        ≤ Real.log (q : ℝ) + max 0 (2 * Real.log (Real.log q) + 3
            + 2 * Real.log (Real.log q) ^ 2 / Real.log 2) := by linarith
      _ ≤ Real.log (q : ℝ) ^ 2 := hn2
  calc ((Real.log ((4 * n : ℕ) : ℝ) + B (4 * n)) ^ 2) ^ k
      ≤ ((Real.log (q : ℝ) ^ 2) ^ 2) ^ k := by
        gcongr
    _ = Real.log (q : ℝ) ^ (4 * k) := by ring
    _ ≤ (q : ℝ) / 8 := hn1
    _ ≤ (n : ℝ) := by rw [hq, hcast]; linarith [Nat.cast_nonneg (α := ℝ) n]


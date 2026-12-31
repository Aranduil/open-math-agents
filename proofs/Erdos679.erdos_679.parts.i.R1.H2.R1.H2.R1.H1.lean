import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1

open scoped BigOperators

namespace Erd679

private theorem factorial_card_succ_le_prod (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) → (s.card + 1).factorial ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro htwo
    have ha : a ∉ s := fun hm => (Nat.lt_irrefl a) (hlt a hm)
    have hs (p : ℕ) (hp : p ∈ s) : 2 ≤ p := htwo p (Finset.mem_insert_of_mem hp)
    have hsub : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨hs p hp, hlt p hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have ha2 := htwo a (Finset.mem_insert_self a s)
    have hb : s.card + 1 + 1 ≤ a := by omega
    rw [Finset.card_insert_of_notMem ha, Nat.factorial_succ, Finset.prod_insert ha]
    exact Nat.mul_le_mul hb (ih hs)

theorem factorial_primeFactors_card_le {x : ℕ} (hx : 0 < x) :
    (x.primeFactors.card + 1).factorial ≤ x :=
  (factorial_card_succ_le_prod x.primeFactors fun _ hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))

theorem pow_sub_le_factorial {a r : ℕ} (har : a ≤ r) :
    a ^ (r - a) ≤ r.factorial := by
  have h : a ^ (r - a) ≤ a.factorial * a ^ (r - a) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (a ^ (r - a)) (Nat.factorial_pos a)
  exact h.trans (Nat.factorial_mul_pow_sub_le_factorial har)

theorem pow_sub_add_one_le_factorial {a r : ℕ} (har : a ≤ r) :
    a ^ (r - a + 1) ≤ r.factorial := by
  rw [pow_succ, Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.self_le_factorial a)).trans
    (Nat.factorial_mul_pow_sub_le_factorial har)

end Erd679

open Filter
open scoped Topology

namespace Erd679

/-- The factorial and size bounds give a power saving uniformly in `r` and `x`. -/
theorem eventually_small_shift_power (m : ℕ) (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop, ∀ r x : ℕ, (r + 1).factorial ≤ x →
      x ^ (2 * m) ≤ k ^ (2 * m + 1) → (Nat.log 2 k + 1) ^ (m * r) < k ^ (m + 1) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let W (k : ℕ) : ℝ := ((Nat.log 2 k + 1 : ℕ) : ℝ)
  let p : ℝ := ((m : ℝ) + 3 / 4) / ((m : ℝ) + 1)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp_lt : p < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hp_mul : p * ((m : ℝ) + 1) = (m : ℝ) + 3 / 4 :=
    div_mul_cancel₀ _ (by positivity)
  have hW_tendsto : Tendsto W atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 ?_)
    intro b
    refine ⟨2 ^ b, fun k hk ↦ ?_⟩
    have hk_ne : k ≠ 0 := (Nat.pow_pos (by decide : 0 < 2) |>.trans_le hk).ne'
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hk_ne).2 hk |>.trans (Nat.le_succ _)
  have hlog_tendsto : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun k : ℕ ↦ W k ^ (p - 1)) atTop (𝓝 0) := by
    rw [show p - 1 = -(1 - p) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp_lt)).comp hW_tendsto
  have hsmall := hratio.eventually_lt_const (show (0 : ℝ) < 1 / (24 * (m : ℝ)) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog_tendsto.eventually_ge_atTop 1, hsmall]
    with k hk hk_log hk_small
  intro r x hfactorial hsize
  have hk_pos : 0 < k := Nat.zero_lt_one.trans_le hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk_pos
  have hW : 0 < W k := by dsimp [W]; positivity
  have hW_le : W k ≤ 3 * Real.log (k : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hk_pos.ne'
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 k) hpow
    rw [Real.log_pow] at hlog
    have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcompare := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (Nat.log 2 k) :
      0 ≤ (Nat.log 2 k : ℝ))
    simp only [W, Nat.cast_add, Nat.cast_one]
    linarith only [hlog, hcompare, hk_log]
  let t : ℝ := W k ^ p
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hW _
  have ht_mul : W k * W k ^ (p - 1) = t := by
    calc
      W k * W k ^ (p - 1) = W k ^ ((1 : ℝ) + (p - 1)) := by
        rw [Real.rpow_add hW, Real.rpow_one]
      _ = t := by rw [show (1 : ℝ) + (p - 1) = p by ring]
  have ht_small : 8 * (m : ℝ) * t < Real.log (k : ℝ) := by
    have hscaled := (lt_div_iff₀ (show 0 < 24 * (m : ℝ) by positivity)).mp hk_small
    have hproduct := mul_lt_mul_of_pos_left hscaled hW
    rw [mul_one] at hproduct
    rw [← ht_mul]
    linarith only [hproduct, hW_le]
  have hfact_pos : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hfact_le : (r.factorial : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (Nat.factorial_le (Nat.le_succ r)).trans hfactorial
  have hx_pos : 0 < (x : ℝ) := hfact_pos.trans_le hfact_le
  have hlog_fact := Real.log_le_log hfact_pos hfact_le
  have hlog_size := Real.log_le_log (pow_pos hx_pos (2 * m))
    (show (x : ℝ) ^ (2 * m) ≤ (k : ℝ) ^ (2 * m + 1) by exact_mod_cast hsize)
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hlog_size
  -- The single term of the exponential series bounds `t ^ r / r!`.
  have hterm := (div_le_iff₀ hfact_pos).mp (Real.pow_div_factorial_le_exp t ht_pos.le r)
  have hlog_term := Real.log_le_log (pow_pos ht_pos r) hterm
  have hlog_t : Real.log t = p * Real.log (W k) := Real.log_rpow hW p
  rw [Real.log_pow, Real.log_mul (Real.exp_pos t).ne' hfact_pos.ne', Real.log_exp,
    hlog_t] at hlog_term
  have hscaled_term := mul_le_mul_of_nonneg_left hlog_term (show 0 ≤ 2 * (m : ℝ) by positivity)
  have hscaled_fact := mul_le_mul_of_nonneg_left hlog_fact (show 0 ≤ 2 * (m : ℝ) by positivity)
  have hscaled_goal : p * (((m : ℝ) * (r : ℝ)) * Real.log (W k)) <
      ((m : ℝ) + 3 / 4) * Real.log (k : ℝ) := by
    linarith only [hscaled_term, hscaled_fact, hlog_size, ht_small, hk_log]
  have hlog_goal : ((m : ℝ) * (r : ℝ)) * Real.log (W k) <
      ((m : ℝ) + 1) * Real.log (k : ℝ) := by
    refine lt_of_mul_lt_mul_left ?_ hp.le
    simpa only [← mul_assoc, hp_mul] using hscaled_goal
  have hreal : W k ^ (m * r) < (k : ℝ) ^ (m + 1) := by
    apply (Real.log_lt_log_iff (pow_pos hW _) (pow_pos hkR _)).mp
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hlog_goal
  change ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (m * r) < (k : ℝ) ^ (m + 1) at hreal
  exact_mod_cast hreal

end Erd679

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  obtain ⟨T,ht⟩ := Filter.eventually_atTop.mp (Erd679.eventually_small_shift_power m hm)
  exact ⟨T,fun k hk x hx h => ht k hk _ x (Erd679.factorial_primeFactors_card_le hx) h⟩

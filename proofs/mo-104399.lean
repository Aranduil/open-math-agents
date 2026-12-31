import OMAStatements.S_mo_104399
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p _
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hdiv : ∀ k n : ℕ, k * p ≤ n → p ^ k ∣ n.factorial := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro n hn
      have hpos : 0 < (k + 1) * p := by positivity
      have h1 : p ^ k ∣ ((k + 1) * p - 1).factorial := ih _ (by
        have : k * p + p = (k + 1) * p := by ring
        omega)
      have h2 : ((k + 1) * p).factorial = (k + 1) * p * ((k + 1) * p - 1).factorial :=
        (Nat.mul_factorial_pred hpos.ne').symm
      calc p ^ (k + 1) = p * p ^ k := by ring
        _ ∣ ((k + 1) * p) * ((k + 1) * p - 1).factorial :=
          mul_dvd_mul (dvd_mul_left p (k + 1)) h1
        _ = ((k + 1) * p).factorial := h2.symm
        _ ∣ n.factorial := Nat.factorial_dvd_factorial hn
  have hnorm : ∀ k n : ℕ, k * p ≤ n →
      ‖((-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    intro k n h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have := (Padic.norm_int_le_pow_iff_dvd (n.factorial : ℤ) k).2
      (by exact_mod_cast hdiv k n h)
    simpa using this
  refine ⟨_, (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum⟩
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε := by
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
    obtain ⟨k, hk⟩ := (this.eventually (gt_mem_nhds hε)).exists
    exact ⟨k, by rwa [zpow_neg, zpow_natCast, ← inv_pow]⟩
  refine ⟨k * p, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (hnorm k n hn) hk

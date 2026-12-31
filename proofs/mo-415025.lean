import OMAStatements.S_mo_415025
import Mathlib.Analysis.SpecificLimits.Basic

-- Problem: ∑ n · n! = -1 in ℚ_[p] (MathOverflow 415025)
-- Upstream: formal-conjectures statements/mo-415025.lean (declaration OMA.S_mo_415025.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Partial sums are N! - 1 and N! (N - 1) + 1; N! → 0 in ℚ_[p] since p^k ∣ N! for N ≥ p^k.

namespace OMA.P415025

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum1 (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]) = (N.factorial : ℚ_[p]) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem sum2 (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]) =
      (N.factorial : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem norm_fact_le (k N : ℕ) (hN : p ^ k ≤ N) :
    ‖(N.factorial : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
  have hd : p ^ k ∣ N.factorial :=
    Nat.dvd_factorial (pow_pos hp.out.pos k) hN
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) (N.factorial : ℤ) k).2
    (by exact_mod_cast hd)
  simpa using this

theorem fact_tendsto :
    Filter.Tendsto (fun N : ℕ => (N.factorial : ℚ_[p])) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨p ^ k, fun N hN => ?_⟩
  rw [dist_zero_right]
  calc ‖(N.factorial : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k : ℤ) := norm_fact_le k N hN
    _ = (p : ℝ)⁻¹ ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hk

theorem tendsto2 :
    Filter.Tendsto (fun N : ℕ => (N.factorial : ℚ_[p]) * ((N : ℚ_[p]) - 1)) Filter.atTop
      (nhds 0) := by
  have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 (fact_tendsto (p := p)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h0
  rw [norm_mul]
  have h1 : ‖((N : ℚ_[p]) - 1)‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
    simpa using this
  calc ‖(N.factorial : ℚ_[p])‖ * ‖((N : ℚ_[p]) - 1)‖ ≤ ‖(N.factorial : ℚ_[p])‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖(N.factorial : ℚ_[p])‖ := mul_one _

end OMA.P415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  constructor
  · simp only [OMA.P415025.sum1]
    simpa using (OMA.P415025.fact_tendsto (p := p)).sub_const 1
  · simp only [OMA.P415025.sum2]
    simpa using (OMA.P415025.tendsto2 (p := p)).add_const 1

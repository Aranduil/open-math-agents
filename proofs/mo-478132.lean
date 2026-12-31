import OMAStatements.S_mo_478132
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

namespace PartitionBound

private lemma ratio_limit (f : ℕ → ℝ)
    (hf : ∀ᶠ d in atTop, 0 ≤ f d ∧ f d ≤ (3 * (d : ℝ)) ^ d) :
    Tendsto (fun d : ℕ => f d / ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · filter_upwards [hf] with d hd
    exact div_nonneg hd.1 (by positivity)
  · filter_upwards [hf, eventually_ge_atTop 1] with d hd hd1
    have h : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hpow : d + 1 ≤ 3 * d ^ 3 + 3 * d ^ 2 := by
      have := le_self_pow₀ hd1 (show (2 : ℕ) ≠ 0 by decide)
      omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      f d * (d : ℝ) ≤ (3 * (d : ℝ)) ^ d * (3 * d) :=
        mul_le_mul hd.2 (by linarith) (by positivity) (by positivity)
      _ = (3 * (d : ℝ)) ^ (d + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hpow

end PartitionBound

theorem OMA.solution : type_of% @OMA.S_mo_478132.main := by
  constructor
  · apply PartitionBound.ratio_limit
    filter_upwards [eventually_ge_atTop 1] with d hd
    refine ⟨by positivity, ?_⟩
    have hc := Fintype.card_le_of_surjective (Nat.Partition.ofComposition d)
      Nat.Partition.ofComposition_surj
    rw [composition_card] at hc
    have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc
      (Fintype.card (Nat.Partition d) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast hc
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) d
  · apply PartitionBound.ratio_limit
    have he : ∀ᶠ d : ℕ in atTop, Real.exp Real.pi ≤ (d : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [he, eventually_ge_atTop 1] with d he' hd
    have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hs : Real.sqrt (2 * (d : ℝ) / 3) ≤ d :=
      (Real.sqrt_le_sqrt (by linarith : 2 * (d : ℝ) / 3 ≤ d)).trans
        (Real.sqrt_le_self_iff.mpr (.inr h))
    have hc : 1 / (4 * (d : ℝ) * Real.sqrt 3) ≤ 1 := by
      have h3 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (by linarith) h3)
        (by positivity)
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3)) :=
        mul_le_of_le_one_left (Real.exp_pos _).le hc
      _ ≤ Real.exp ((d : ℝ) * Real.pi) := by
        rw [mul_comm (d : ℝ)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs Real.pi_pos.le)
      _ = Real.exp Real.pi ^ d := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) d

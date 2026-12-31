import OMAStatements.S_mo_94143
import Mathlib

theorem OMA.p94143 (k : ℕ) : ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
    ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have e : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [h, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [e, pow_add]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  refine ⟨OMA.p94143, ?_⟩
  have hf : (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
      fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := funext OMA.p94143
  rw [hf]
  have hg : Summable fun k : ℕ => ((2 : ℝ)⁻¹) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rcases k with _ | k
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith

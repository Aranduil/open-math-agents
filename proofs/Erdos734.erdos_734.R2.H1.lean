import OMAReductions.R_Erdos734_erdos_734_R2
import Mathlib

/-! If `count² ≤ C n`, then `count ≤ √C √n ≤ (√C + 1) √n`. -/

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, h1, h2, h3⟩ := hn
  refine ⟨H, h1, h2, fun t => ?_⟩
  have h := h3 t
  have hc : (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) * n := by exact_mod_cast h
  have h4 : (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ≤ Real.sqrt ((C : ℝ) * n) :=
    Real.le_sqrt_of_sq_le hc
  rw [Real.sqrt_mul (by positivity)] at h4
  have : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  nlinarith

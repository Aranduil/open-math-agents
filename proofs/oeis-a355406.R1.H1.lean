import OMAReductions.R_oeis_a355406_R1
import Mathlib

/-!
Bridge for the limit 1/16: the integer bound (k+1)|16C - N| < 16N forces N > 0 and gives
|C/N - 1/16| = |16C - N|/(16N) < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

open Filter

theorem OMA.solution : OMA.R_oeis_a355406_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun N hn => ?_⟩
  have h2 : ((k : ℝ) + 1) * |16 * (((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ OMA.S_oeis_a355406.maxPow2 k ≠ 16}) : ℝ)) : ℝ) - 1 * ((N : ℝ) : ℝ)| < 16 * ((N : ℝ) : ℝ) := by
    exact_mod_cast hN N hn
  show dist ((((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ OMA.S_oeis_a355406.maxPow2 k ≠ 16}) : ℝ)) : ℝ) / ((N : ℝ) : ℝ)) _ < ε
  generalize (((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ OMA.S_oeis_a355406.maxPow2 k ≠ 16}) : ℝ)) : ℝ) = c at h2 ⊢
  generalize ((N : ℝ) : ℝ) = d at h2 ⊢
  have hd : 0 < d := by nlinarith [abs_nonneg (16 * c - 1 * d)]
  rw [Real.dist_eq, show c / d - 1 / 16 = (16 * c - 1 * d) / (16 * d) by field_simp, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 16 * d), div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith [mul_pos hd (sub_pos.2 hk), (by positivity : (0 : ℝ) < (k : ℝ) + 1)]

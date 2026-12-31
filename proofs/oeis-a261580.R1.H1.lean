import OMAReductions.R_oeis_a261580_R1
import Mathlib

/-!
Bridge for the limit 7/24: the integer bound (k+1)|24E - 7pi| < 24pi forces pi > 0 and gives
|E/pi - 7/24| = |24E - 7pi|/(24pi) < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

open Filter

theorem OMA.solution : OMA.R_oeis_a261580_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun x hn => ?_⟩
  have h2 : ((k : ℝ) + 1) * |24 * (({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard : ℝ) : ℝ) - 7 * ((Nat.primeCounting x : ℝ) : ℝ)| < 24 * ((Nat.primeCounting x : ℝ) : ℝ) := by
    exact_mod_cast hN x hn
  show dist ((({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard : ℝ) : ℝ) / ((Nat.primeCounting x : ℝ) : ℝ)) _ < ε
  generalize (({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard : ℝ) : ℝ) = c at h2 ⊢
  generalize ((Nat.primeCounting x : ℝ) : ℝ) = d at h2 ⊢
  have hd : 0 < d := by nlinarith [abs_nonneg (24 * c - 7 * d)]
  rw [Real.dist_eq, show c / d - 7 / 24 = (24 * c - 7 * d) / (24 * d) by field_simp, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 24 * d), div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith [mul_pos hd (sub_pos.2 hk), (by positivity : (0 : ℝ) < (k : ℝ) + 1)]

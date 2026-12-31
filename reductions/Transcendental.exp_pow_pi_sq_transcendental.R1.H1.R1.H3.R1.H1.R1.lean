import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H3_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∀ (q : ℚ), 3 ≤ k → 1 < q → (k : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ (q : ℚ), 3 ≤ k → 1 < q → (k : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

theorem main : H1 → H2 → OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H3_R1_H1_R1

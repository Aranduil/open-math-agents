import OMAReductions.R_oeis_a237453_R1_H3_R1

/-!
Bisect H1 band (0, 300] at n = 150.
-/

namespace OMA.R_oeis_a237453_R1_H3_R1_H1_R1

open OMA.S_oeis_a237453

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → ∃ p : ℕ, p.Prime ∧
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (p * n + Nat.primeCounting p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∃ p : ℕ, p.Prime ∧
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (p * n + Nat.primeCounting p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237453_R1_H3_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a237453_R1_H3_R1_H1_R1

import OMAReductions.R_oeis_a236567_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1480.
-/

namespace OMA.R_oeis_a236567_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 740 < n → n ≤ 1480 → n ≠ 150 → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + 2) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k + Nat.totient (n-k))

def H2 : Prop :=
  ∀ n : ℕ, 1480 < n → n ≠ 150 → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + 2) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k + Nat.totient (n-k))

theorem main : H1 → H2 → OMA.R_oeis_a236567_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1480
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236567_R1_H2_R1_H3_R1_H2_R1_H2_R1

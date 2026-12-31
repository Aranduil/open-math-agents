import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H4.R1.H1.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H4.R1.H1
-- Credit: @adavidzh


namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k ≤ 300 → 11 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k ≤ 300 → 11 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1

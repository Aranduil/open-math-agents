import OMAReductions.R_Erdos141_erdos_141_R1_H2_R3_H2_R1

-- Reduction Erdos141.erdos_141.R1.H2.R3.H2.R1.H2.R1 of step Erdos141.erdos_141.R1.H2.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos141_erdos_141_R1_H2_R3_H2_R1_H2_R1

open Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 11 ≤ k → ∀ a M : ℕ, 0 < M →
    (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < k, ¬ q ∣ a + i * k.factorial) →
    ∃ p : ℕ, M < p ∧ p ≡ a [MOD M] ∧ ∀ i < k, (p + i * k.factorial).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 11 ≤ k → ∀ a M : ℕ, 0 < M →
    (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < k, ¬ q ∣ a + i * k.factorial) →
    ∃ p : ℕ, M < p ∧ p ≡ a [MOD M] ∧ ∀ i < k, (p + i * k.factorial).Prime

theorem main : H1 → H2 →
    OMA.R_Erdos141_erdos_141_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos141_erdos_141_R1_H2_R3_H2_R1_H2_R1

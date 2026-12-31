import OMAReductions.R_Erdos124_erdos124_ne_zero_R1_H2_R1_H2_R1

-- Reduction Erdos124.erdos124.ne_zero.R1.H2.R1.H2.R1.H2.R1 of step Erdos124.erdos124.ne_zero.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ m B : ℕ, 0 < m ∧ ∀ f : ℕ → Finset ℕ,
      B ≤ ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) →
      ∃ g : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ g d, d ^ j) =
        (∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j)) + m

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ m B : ℕ, 0 < m ∧ ∀ f : ℕ → Finset ℕ,
      B ≤ ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) →
      ∃ g : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ g d, d ^ j) =
        (∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j)) + m

theorem main : H1 → H2 →
    OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1_H2_R1_H2_R1

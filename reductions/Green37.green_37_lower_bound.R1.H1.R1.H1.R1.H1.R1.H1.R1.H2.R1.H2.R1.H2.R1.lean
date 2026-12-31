import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → 302 < m → ∃ K : ℕ, 0 < K ∧ ∃ Q₀ : ℕ,
    ∀ P : ℕ, Nat.Prime P → Q₀ ≤ P →
      ∀ A : Finset (ZMod P),
        (∀ d : ZMod P, d ≠ 0 → ∃ a : ZMod P, ∀ j : ℕ, j < K → a + j • d ∈ A) →
        P ^ (m - 1) ≤ A.card ^ m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → 302 < m → ∃ K : ℕ, 0 < K ∧ ∃ Q₀ : ℕ,
    ∀ P : ℕ, Nat.Prime P → Q₀ ≤ P →
      ∀ A : Finset (ZMod P),
        (∀ d : ZMod P, d ≠ 0 → ∃ a : ZMod P, ∀ j : ℕ, j < K → a + j • d ∈ A) →
        P ^ (m - 1) ≤ A.card ^ m

theorem main : H1 → H2 →
    OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

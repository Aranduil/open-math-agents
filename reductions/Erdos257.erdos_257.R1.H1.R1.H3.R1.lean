import OMAReductions.R_Erdos257_erdos_257_R1_H1_R1

-- Reduction Erdos257.erdos_257.R1.H1.R1.H3.R1 of step Erdos257.erdos_257.R1.H1.R1.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos257_erdos_257_R1_H1_R1_H3_R1

open OMA.R_Erdos257_erdos_257_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ), A.Nonempty → A.Infinite → ¬ Summable (fun a : A => 1 / (a : ℝ)) →
    ∀ q : ℕ, 0 < q → ∃ X L : ℕ, 0 < X ∧ L ≤ X ∧
      8 * q * X * (Nat.log 2 X + 1) <
        ∑ n ∈ Finset.range X, (2 ^ L - (q * (∑ i ∈ Finset.range L, (A ∩ ↑(Nat.divisors (n + i + 1))).ncard * 2 ^ (L - (i + 1)) : ℕ)) % 2 ^ L) % 2 ^ L

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ), ¬ A.Nonempty → A.Infinite → ¬ Summable (fun a : A => 1 / (a : ℝ)) →
    ∀ q : ℕ, 0 < q → ∃ X L : ℕ, 0 < X ∧ L ≤ X ∧
      8 * q * X * (Nat.log 2 X + 1) <
        ∑ n ∈ Finset.range X, (2 ^ L - (q * (∑ i ∈ Finset.range L, (A ∩ ↑(Nat.divisors (n + i + 1))).ncard * 2 ^ (L - (i + 1)) : ℕ)) % 2 ^ L) % 2 ^ L

theorem main : H1 → H2 →
    OMA.R_Erdos257_erdos_257_R1_H1_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos257_erdos_257_R1_H1_R1_H3_R1

import OMAReductions.R_oeis_a108069_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at i₁ = 450.
-/

namespace OMA.R_oeis_a108069_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a108069

def H1 : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ, 300 < i₁ → i₁ ≤ 450 → 1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →
    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →
    ¬ (j₁ = j₂ + 1 ∧ j₂ = j₃ + 1) →
    (∀ p : ℕ, Nat.Prime p → j₃ < p → p ≤ j₁ → False) →
    False

def H2 : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ, 450 < i₁ → i₁ ≤ 600 → 1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →
    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →
    ¬ (j₁ = j₂ + 1 ∧ j₂ = j₃ + 1) →
    (∀ p : ℕ, Nat.Prime p → j₃ < p → p ≤ j₁ → False) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a108069_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 i₁ i₂ i₃ j₁ j₂ j₃ hlo hhi
  by_cases h : i₁ ≤ 450
  · exact h1 i₁ i₂ i₃ j₁ j₂ j₃ hlo h
  · exact h2 i₁ i₂ i₃ j₁ j₂ j₃ (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a108069_R1_H2_R1_H3_R1_H2_R1_H1_R1

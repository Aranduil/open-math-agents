import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3_H1_R1_H2_R1

/-!
Refine H2 at x₁ = 1200.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ, 600 < x₁ → x₁ ≤ 1200 → 0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < y →
    Nat.gcd x₁ (Nat.gcd x₂ x₃) = 1 → 40 < y →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

def H2 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ, 1200 < x₁ → 0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < y →
    Nat.gcd x₁ (Nat.gcd x₂ x₃) = 1 → 40 < y →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

theorem main : H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 x₁ x₂ x₃ y hlo
  by_cases h : x₁ ≤ 1200
  · exact h1 x₁ x₂ x₃ y hlo h
  · exact h2 x₁ x₂ x₃ y (Nat.lt_of_not_ge h)

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3_H1_R1_H2_R1_H2_R1

import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c d : ℕ, 600 < a → a ≤ 1200 → 0 < a → 0 < b → 0 < c → 0 < d → (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a ↔ p ∣ b) ↔ (p ∣ c ↔ p ∣ d))) →
    ¬5 ∣ a → ¬5 ∣ b → ¬5 ∣ c → ¬5 ∣ d →
    a < d → a % 5 = d % 5 → 5 ∣ b + c →
    emultiplicity 5 (d - a) = emultiplicity 5 (b + c) →
    a ^ 5 + b ^ 5 + c ^ 5 ≠ d ^ 5

def H2 : Prop :=
  ∀ a b c d : ℕ, 1200 < a → 0 < a → 0 < b → 0 < c → 0 < d → (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a ↔ p ∣ b) ↔ (p ∣ c ↔ p ∣ d))) →
    ¬5 ∣ a → ¬5 ∣ b → ¬5 ∣ c → ¬5 ∣ d →
    a < d → a % 5 = d % 5 → 5 ∣ b + c →
    emultiplicity 5 (d - a) = emultiplicity 5 (b + c) →
    a ^ 5 + b ^ 5 + c ^ 5 ≠ d ^ 5

theorem main : H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b c d hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1_H2_R1_H1_R1_H2_R1_H2_R1

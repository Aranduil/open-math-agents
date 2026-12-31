import OMAReductions.R_oeis_a216276_R1_H1_R1

/-!
Refine H2 at a = 600.
-/

namespace OMA.R_oeis_a216276_R1_H1_R1_H2_R1

open OMA.S_oeis_a216276

def H1 : Prop :=
  ∀ a : ℕ, 300 < a → a ≤ 600 → IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

def H2 : Prop :=
  ∀ a : ℕ, 600 < a → IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

theorem main : H1 → H2 → OMA.R_oeis_a216276_R1_H1_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 600
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a216276_R1_H1_R1_H2_R1

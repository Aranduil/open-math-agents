import OMAReductions.R_oeis_a035050_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at level = 1200.
-/

namespace OMA.R_oeis_a035050_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ level least : ℕ, 600 < level → level ≤ 1200 → 20909 ≤ level → 1 ≤ least → least < 2 ^ level → Odd least →
    (least * 2 ^ level + 1).Prime →
    (∀ smaller : ℕ, 1 ≤ smaller → smaller < least → ¬ (smaller * 2 ^ level + 1).Prime) →
    ¬ 3 ∣ 2 * least * 2 ^ level + 1 → ¬ (2 * least * 2 ^ level + 1).Prime →
    ¬ (4 * least * 2 ^ level + 1).Prime →
    ∃ replacement : ℕ, least < replacement ∧ Even replacement ∧ replacement < 4 * 2 ^ level ∧
      (replacement * 2 ^ level + 1).Prime

def H2 : Prop :=
  ∀ level least : ℕ, 1200 < level → 20909 ≤ level → 1 ≤ least → least < 2 ^ level → Odd least →
    (least * 2 ^ level + 1).Prime →
    (∀ smaller : ℕ, 1 ≤ smaller → smaller < least → ¬ (smaller * 2 ^ level + 1).Prime) →
    ¬ 3 ∣ 2 * least * 2 ^ level + 1 → ¬ (2 * least * 2 ^ level + 1).Prime →
    ¬ (4 * least * 2 ^ level + 1).Prime →
    ∃ replacement : ℕ, least < replacement ∧ Even replacement ∧ replacement < 4 * 2 ^ level ∧
      (replacement * 2 ^ level + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a035050_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 level least hlo
  by_cases h : level ≤ 1200
  · exact h1 level least hlo h
  · exact h2 level least (Nat.lt_of_not_ge h)

end OMA.R_oeis_a035050_R1_H2_R1_H2_R1_H2_R1_H2_R1

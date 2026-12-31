import OMAReductions.R_oeis_a087564_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1208.
-/

namespace OMA.R_oeis_a087564_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ, 604 < a → a ≤ 1208 → (∀ j : ℕ, a < j → j < 2 * a → ¬ (j.factorial / a.factorial + 1).Prime) →
    ∃ m : ℕ, 2 * a ≤ m ∧
      ∀ r : ℕ, (m + r + 1).Prime →
        (m + r + 1)^2 * a.factorial ≤ m.factorial + a.factorial →
        (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) ≠ (-1)^r

def H2 : Prop :=
  ∀ a : ℕ, 1208 < a → (∀ j : ℕ, a < j → j < 2 * a → ¬ (j.factorial / a.factorial + 1).Prime) →
    ∃ m : ℕ, 2 * a ≤ m ∧
      ∀ r : ℕ, (m + r + 1).Prime →
        (m + r + 1)^2 * a.factorial ≤ m.factorial + a.factorial →
        (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) ≠ (-1)^r

theorem main : H1 → H2 → OMA.R_oeis_a087564_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 1208
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087564_R1_H1_R1_H2_R1_H2_R1

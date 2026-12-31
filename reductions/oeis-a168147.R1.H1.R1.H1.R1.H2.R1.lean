import OMAReductions.R_oeis_a168147_R1_H1_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_oeis_a168147_R1_H1_R1_H1_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 300 → 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a168147_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 300
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a168147_R1_H1_R1_H1_R1_H2_R1

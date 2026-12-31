import OMAReductions.R_oeis_a168147_R1_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_oeis_a168147_R1_H1_R1_H1_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 75 → 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

def H2 : Prop :=
  ∀ a b : ℕ, 75 < a → a ≤ 150 → 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a168147_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 75
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a168147_R1_H1_R1_H1_R1_H1_R1

import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a087713

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H1_R1

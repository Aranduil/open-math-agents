import OMAReductions.R_oeis_a247225_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a247225_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a247225 (a)

def H1 : Prop :=
  ∀ p q s t : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime → p < q → 0 < s → 0 < t →
    (∀ i, 1 ≤ i → a i ≠ p ^ s * q ^ t) →
    ∀ N, ∃ i ≥ N, Nat.Coprime (p * q) (a i) ∧ Nat.Coprime (p * q) (a (i + 1))

def H2 : Prop :=
  ∀ p q s t : ℕ, 1200 < p → p.Prime → q.Prime → p < q → 0 < s → 0 < t →
    (∀ i, 1 ≤ i → a i ≠ p ^ s * q ^ t) →
    ∀ N, ∃ i ≥ N, Nat.Coprime (p * q) (a i) ∧ Nat.Coprime (p * q) (a (i + 1))

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p q s t hlo
  by_cases h : p ≤ 1200
  · exact h1 p q s t hlo h
  · exact h2 p q s t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247225_R1_H1_R1_H1_R1_H2_R1_H2_R1

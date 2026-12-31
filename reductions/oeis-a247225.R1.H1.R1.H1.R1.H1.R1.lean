import OMAReductions.R_oeis_a247225_R1_H1_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a247225_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a247225 (a)

def H1 : Prop :=
  ∀ p q s t : ℕ, p ≤ 150 → p.Prime → q.Prime → p < q → 0 < s → 0 < t →
    (∀ i, 1 ≤ i → a i ≠ p ^ s * q ^ t) →
    ∀ N, ∃ i ≥ N, Nat.Coprime (p * q) (a i) ∧ Nat.Coprime (p * q) (a (i + 1))

def H2 : Prop :=
  ∀ p q s t : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → p < q → 0 < s → 0 < t →
    (∀ i, 1 ≤ i → a i ≠ p ^ s * q ^ t) →
    ∀ N, ∃ i ≥ N, Nat.Coprime (p * q) (a i) ∧ Nat.Coprime (p * q) (a (i + 1))

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p q s t hhi
  by_cases h : p ≤ 150
  · exact h1 p q s t h
  · exact h2 p q s t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a247225_R1_H1_R1_H1_R1_H1_R1

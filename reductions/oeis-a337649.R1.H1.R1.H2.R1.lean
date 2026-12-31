import OMAReductions.R_oeis_a337649_R1_H1_R1

/-!
Refine H2 at p = 2446.
-/

namespace OMA.R_oeis_a337649_R1_H1_R1_H2_R1

open OMA.S_oeis_a337649

def H1 : Prop :=
  ∀ p i : ℕ, 1223 < p → p ≤ 2446 → p.Prime → 3 ≤ i → p ∣ a i →
    (∀ j, 3 ≤ j → j < i → ¬ p ∣ a j) →
    2 < ((Finset.range p).filter fun q =>
      q.Prime ∧ p < 3*q ∧ ∀ j ∈ Finset.Ico 1 i, a j ≠ 3*q).card

def H2 : Prop :=
  ∀ p i : ℕ, 2446 < p → p.Prime → 3 ≤ i → p ∣ a i →
    (∀ j, 3 ≤ j → j < i → ¬ p ∣ a j) →
    2 < ((Finset.range p).filter fun q =>
      q.Prime ∧ p < 3*q ∧ ∀ j ∈ Finset.Ico 1 i, a j ≠ 3*q).card

theorem main : H1 → H2 → OMA.R_oeis_a337649_R1_H1_R1.H2 := by
  intro h1 h2 p i hlo
  by_cases h : p ≤ 2446
  · exact h1 p i hlo h
  · exact h2 p i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a337649_R1_H1_R1_H2_R1

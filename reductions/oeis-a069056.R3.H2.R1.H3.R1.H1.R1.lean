import OMAReductions.R_oeis_a069056_R3_H2_R1_H3_R1

/-!
Bisect H1 at l = 150.
-/

namespace OMA.R_oeis_a069056_R3_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ l : ℕ, l ≤ 150 → l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

def H2 : Prop :=
  ∀ l : ℕ, 150 < l → l ≤ 300 → l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3_H2_R1_H3_R1.H1 := by
  intro h1 h2 l hhi
  by_cases h : l ≤ 150
  · exact h1 l h
  · exact h2 l (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a069056_R3_H2_R1_H3_R1_H1_R1

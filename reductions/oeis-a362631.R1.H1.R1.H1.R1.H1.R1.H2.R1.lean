import OMAReductions.R_oeis_a362631_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a362631_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a362631

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → ∀ i : ℕ, 2 ≤ i → p*p ≤ a i →
    p ∣ a i → (¬ p ∣ a (i+1)) →
    (∀ q : ℕ, q.Prime → q ∣ a i → (¬ q ∣ a (i+1)) → q ≤ p) →
    ∃ j > i, p*p ≤ a j ∧
      ∀ q : ℕ, q.Prime → q ∣ a j → (¬ q ∣ a (j+1)) →
        p ∣ a j ∧ (¬ p ∣ a (j+1)) ∧ q ≤ p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → ∀ i : ℕ, 2 ≤ i → p*p ≤ a i →
    p ∣ a i → (¬ p ∣ a (i+1)) →
    (∀ q : ℕ, q.Prime → q ∣ a i → (¬ q ∣ a (i+1)) → q ≤ p) →
    ∃ j > i, p*p ≤ a j ∧
      ∀ q : ℕ, q.Prime → q ∣ a j → (¬ q ∣ a (j+1)) →
        p ∣ a j ∧ (¬ p ∣ a (j+1)) ∧ q ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a362631_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a362631_R1_H1_R1_H1_R1_H1_R1_H2_R1

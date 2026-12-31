import OMAReductions.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at r = 300.
-/

namespace OMA.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → r ≤ 300 → r.Prime → 2 < r →
    ∀ S : Finset ℕ, 4 ≤ S.card → r ∈ S →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p = r ∨ r ∣ p - 1)) →
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ S) →
      False

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 300 → r.Prime → 2 < r →
    ∀ S : Finset ℕ, 4 ≤ S.card → r ∈ S →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p = r ∨ r ∣ p - 1)) →
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ S) →
      False

theorem main : H1 → H2 → OMA.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 300
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1_H2_R1

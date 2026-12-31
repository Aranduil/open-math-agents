import OMAReductions.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 75 → r.Prime → 2 < r →
    ∀ S : Finset ℕ, 4 ≤ S.card → r ∈ S →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p = r ∨ r ∣ p - 1)) →
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ S) →
      False

def H2 : Prop :=
  ∀ r : ℕ, 75 < r → r ≤ 150 → r.Prime → 2 < r →
    ∀ S : Finset ℕ, 4 ≤ S.card → r ∈ S →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p = r ∨ r ∣ p - 1)) →
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ Finset.range r, p ^ i → q ∈ S) →
      False

theorem main : H1 → H2 → OMA.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 75
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3534503_R3_H2_R1_H2_R1_H1_R1_H1_R1

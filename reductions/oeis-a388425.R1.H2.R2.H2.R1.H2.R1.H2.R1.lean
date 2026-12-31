import OMAReductions.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at t = 1200.
-/

namespace OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a388425

def H1 : Prop :=
  ∀ t : ℕ, 600 < t → t ≤ 1200 → (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j) - 1)/11 + 1) →
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3)

def H2 : Prop :=
  ∀ t : ℕ, 1200 < t → (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j) - 1)/11 + 1) →
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3)

theorem main : H1 → H2 → OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 1200
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1_H2_R1

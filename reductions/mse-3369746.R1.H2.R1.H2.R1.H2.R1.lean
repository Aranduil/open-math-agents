import OMAReductions.R_mse_3369746_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 1204.
-/

namespace OMA.R_mse_3369746_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mse_3369746 Filter

def H1 : Prop :=
  ∀ j : ℕ, 602 < j → j ≤ 1204 → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

def H2 : Prop :=
  ∀ j : ℕ, 1204 < j → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

theorem main : H1 → H2 → OMA.R_mse_3369746_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 1204
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_mse_3369746_R1_H2_R1_H2_R1_H2_R1

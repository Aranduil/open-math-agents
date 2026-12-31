import OMAReductions.R_mse_3369746_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at j = 451.
-/

namespace OMA.R_mse_3369746_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mse_3369746 Filter

def H1 : Prop :=
  ∀ j : ℕ, 301 < j → j ≤ 451 → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

def H2 : Prop :=
  ∀ j : ℕ, 451 < j → j ≤ 602 → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

theorem main : H1 → H2 → OMA.R_mse_3369746_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hlo hhi
  by_cases h : j ≤ 451
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3369746_R1_H2_R1_H2_R1_H1_R1

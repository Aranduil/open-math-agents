import OMAReductions.R_mse_3230707_R1_H2_R1_H1_R1

/-!
Bisect H1 at L = 75.
-/

namespace OMA.R_mse_3230707_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mse_3230707

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 75 → ∃ j : ℕ, ∀ i < L,
    (sexy (j + i)).Prime ∧ (sexy (j + i) + 6).Prime ∧ (sexy (j + i)) % 5 = 2

def H2 : Prop :=
  ∀ L : ℕ, 75 < L → L ≤ 150 → ∃ j : ℕ, ∀ i < L,
    (sexy (j + i)).Prime ∧ (sexy (j + i) + 6).Prime ∧ (sexy (j + i)) % 5 = 2

theorem main : H1 → H2 → OMA.R_mse_3230707_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 L hhi
  by_cases h : L ≤ 75
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3230707_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_mse_3206134_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at length = 75.
-/

namespace OMA.R_mse_3206134_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset OMA.S_mse_3206134

def H1 : Prop :=
  ∀ length step : ℕ, length ≤ 75 → 21 ≤ length → length ≤ 40 → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

def H2 : Prop :=
  ∀ length step : ℕ, 75 < length → length ≤ 150 → 21 ≤ length → length ≤ 40 → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

theorem main : H1 → H2 → OMA.R_mse_3206134_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 length step hhi
  by_cases h : length ≤ 75
  · exact h1 length step h
  · exact h2 length step (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3206134_R2_H2_R1_H2_R1_H1_R1_H1_R1

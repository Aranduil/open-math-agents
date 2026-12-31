import OMAReductions.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1280.
-/

namespace OMA.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a232502

def H1 : Prop :=
  ∀ n : ℕ, 640 < n → n ≤ 1280 → ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1280 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1280
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1_H2_R1

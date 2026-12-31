import OMAReductions.R_oeis_a240697_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 8000.
-/

namespace OMA.R_oeis_a240697_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a240697

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 8000 → ¬ 3 ∣ n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → ¬ 3 ∣ n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

theorem main : H1 → H2 → OMA.R_oeis_a240697_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a240697_R2_H2_R1_H2_R1_H2_R1

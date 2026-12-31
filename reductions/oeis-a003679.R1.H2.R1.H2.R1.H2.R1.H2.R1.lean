import OMAReductions.R_oeis_a003679_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 4001200.
-/

namespace OMA.R_oeis_a003679_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a003679
open OMA.S_oeis_a003679
open OMA.S_oeis_a003679
open OMA.S_oeis_a003679

def H1 : Prop :=
  ∀ n : ℕ, 2000600 < n → n ≤ 4001200 → ¬ Squarefree (8*n+1) →
    ¬ 121 ∣ 8*n+1 → ¬ 625 ∣ 8*n+1 →
    (¬ ∃ m s : ℕ, 33067 ≤ m ∧ m ≤ 1000000 ∧ (s%6=1 ∨ s%6=5) ∧
      8*n+1=(8*m+1)*s^2) →
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

def H2 : Prop :=
  ∀ n : ℕ, 4001200 < n → ¬ Squarefree (8*n+1) →
    ¬ 121 ∣ 8*n+1 → ¬ 625 ∣ 8*n+1 →
    (¬ ∃ m s : ℕ, 33067 ≤ m ∧ m ≤ 1000000 ∧ (s%6=1 ∨ s%6=5) ∧
      8*n+1=(8*m+1)*s^2) →
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

theorem main : H1 → H2 → OMA.R_oeis_a003679_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4001200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a003679_R1_H2_R1_H2_R1_H2_R1_H2_R1

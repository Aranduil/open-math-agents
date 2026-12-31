import OMAReductions.R_oeis_a309132_R2_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a309132_R2_H2_R1_H2_R1

open OMA.S_oeis_a309132 Finset

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → ¬ n.Prime → Squarefree n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → ¬ n.Prime → Squarefree n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a309132_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a309132_R2_H2_R1_H2_R1

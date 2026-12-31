import OMAReductions.R_oeis_a248136_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a248136_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a248136

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n ≠ 2 → n ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ OMA.S_oeis_a248136.D (n - 1) + OMA.S_oeis_a248136.D n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n ≠ 2 → n ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ OMA.S_oeis_a248136.D (n - 1) + OMA.S_oeis_a248136.D n

theorem main : H1 → H2 → OMA.R_oeis_a248136_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a248136_R1_H2_R1_H2_R1_H2_R1

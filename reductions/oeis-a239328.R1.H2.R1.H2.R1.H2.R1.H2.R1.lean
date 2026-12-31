import OMAReductions.R_oeis_a239328_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1296.
-/

namespace OMA.R_oeis_a239328_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 648 < n → n ≤ 1296 → ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1296 < n → ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239328_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1296
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a239328_R1_H2_R1_H2_R1_H2_R1_H2_R1

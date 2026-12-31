import OMAReductions.R_mo_332147_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 612.
-/

namespace OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 612 → n ≠ 7 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

def H2 : Prop :=
  ∀ n : ℕ, 612 < n → n ≠ 7 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

theorem main : H1 → H2 → OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 612
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1_H2_R1

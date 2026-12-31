import OMAReductions.R_oeis_a236306_R1_H1_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_oeis_a236306_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q r : ℕ, 600 < q → q ≤ 1200 → q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ((p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((p : ℕ) : ZMod q) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((Nat.factorial p : ℕ) : ZMod q)

def H2 : Prop :=
  ∀ q r : ℕ, 1200 < q → q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ((p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((p : ℕ) : ZMod q) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((Nat.factorial p : ℕ) : ZMod q)

theorem main : H1 → H2 → OMA.R_oeis_a236306_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q r hlo
  by_cases h : q ≤ 1200
  · exact h1 q r hlo h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236306_R1_H1_R1_H2_R1_H2_R1

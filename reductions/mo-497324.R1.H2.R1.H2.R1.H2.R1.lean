import OMAReductions.R_mo_497324_R1_H2_R1_H2_R1

/-!
Refine H2 at N = 1200.
-/

namespace OMA.R_mo_497324_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 600 < N → N ≤ 1200 → Odd N → ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
    Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))

def H2 : Prop :=
  ∀ N : ℕ, 1200 < N → Odd N → ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
    Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))

theorem main : H1 → H2 → OMA.R_mo_497324_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1200
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_mo_497324_R1_H2_R1_H2_R1_H2_R1

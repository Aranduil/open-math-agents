import OMAReductions.R_oeis_a355518_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a355518_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n) →
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n) →
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137)

theorem main : H1 → H2 → OMA.R_oeis_a355518_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a355518_R1_H1_R1_H2_R1_H2_R1

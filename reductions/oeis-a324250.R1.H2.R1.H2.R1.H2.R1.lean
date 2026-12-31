import OMAReductions.R_oeis_a324250_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a324250_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a324250

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → IsMarkoff m → 2 < m → ¬ Even m → ∀ p q : ℕ × ℕ,
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) →
    (0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2) →
    p = q

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → IsMarkoff m → 2 < m → ¬ Even m → ∀ p q : ℕ × ℕ,
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) →
    (0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2) →
    p = q

theorem main : H1 → H2 → OMA.R_oeis_a324250_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a324250_R1_H2_R1_H2_R1_H2_R1

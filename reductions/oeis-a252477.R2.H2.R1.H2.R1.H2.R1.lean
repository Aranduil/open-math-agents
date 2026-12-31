import OMAReductions.R_oeis_a252477_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a252477_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m q : ℕ, 600 < m → m ≤ 1200 → 2 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    (∀ t : ℕ, m ^ 2 < t → t < q → ¬ t.Prime) →
    ∃ p : ℕ, p.Prime ∧ p < m ^ 2 ∧ q ≤ p + 2 * m

def H2 : Prop :=
  ∀ m q : ℕ, 1200 < m → 2 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    (∀ t : ℕ, m ^ 2 < t → t < q → ¬ t.Prime) →
    ∃ p : ℕ, p.Prime ∧ p < m ^ 2 ∧ q ≤ p + 2 * m

theorem main : H1 → H2 → OMA.R_oeis_a252477_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m q hlo
  by_cases h : m ≤ 1200
  · exact h1 m q hlo h
  · exact h2 m q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a252477_R2_H2_R1_H2_R1_H2_R1

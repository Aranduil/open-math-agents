import OMAReductions.R_oeis_a070542_R1_H2_R1_H2_R1

/-!
Bisect H1 band [50, 350] at n = 200.
-/

namespace OMA.R_oeis_a070542_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≤ 200 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < 2 * p ∧ 3 * p ≤ 2 * n ∧ q = 2 * n - p

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < 2 * p ∧ 3 * p ≤ 2 * n ∧ q = 2 * n - p

theorem main : H1 → H2 → OMA.R_oeis_a070542_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a070542_R1_H2_R1_H2_R1_H1_R1

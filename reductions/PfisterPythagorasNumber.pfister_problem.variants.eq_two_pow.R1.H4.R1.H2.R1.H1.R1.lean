import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1

/-!
Bisect H1 band [3, 303] at n = 153.
-/

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1_H1_R1

open scoped nonZeroDivisors

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 153 → ∃ f : MvPolynomial (Fin n) ℝ,
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) ∧
    ∀ d : MvPolynomial (Fin n) ℝ, d ≠ 0 → ¬ IsSumSqOfLength (2 ^ n - 1) (d ^ 2 * f)

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → ∃ f : MvPolynomial (Fin n) ℝ,
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) ∧
    ∀ d : MvPolynomial (Fin n) ℝ, d ≠ 0 → ¬ IsSumSqOfLength (2 ^ n - 1) (d ^ 2 * f)

theorem main : H1 → H2 → OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 153
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1_H1_R1

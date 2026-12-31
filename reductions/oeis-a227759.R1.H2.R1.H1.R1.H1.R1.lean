import OMAReductions.R_oeis_a227759_R1_H2_R1_H1_R1

/-!
Use the parity of the iterated divisor sum to restrict possible zeros at
even indices, including a modulo-four obstruction in the odd-sum case.
-/

namespace OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction OMA.S_oeis_a227759

private def candidate (n : ℕ) : Prop :=
  let s := sigma 1 n
  let v := n / 2^(n.factorization 2)
  (Odd s ∧ IsSquare v ∧ IsSquare s ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 1) ∨
  (∃ a r : ℕ, 0 < a ∧ Odd r ∧ 1 < r ∧ s = 2^a * r ∧
      ¬ IsSquare v ∧ ¬ IsSquare r ∧
      s + (2 * 2^a - 1) ≤ n + r ∧ s < 2*n)

/-- Every zero at a positive even index passes the two divisor-sum tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → f n = 0 → candidate n

/-- Exclude zeros among the two types which pass the necessary tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ¬ n.Prime → candidate n → f n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a227759_R1_H2_R1_H1_R1.H1 := by
  intro shape residual n hn he hnp hz
  exact residual n hn he hnp (shape n hn he hz) hz

end OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H1_R1

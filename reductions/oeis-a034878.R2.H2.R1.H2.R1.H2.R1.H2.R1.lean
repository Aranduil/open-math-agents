import OMAReductions.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a034878

def H1 : Prop :=
  ∀ k d : ℕ, 600 < k → k ≤ 1200 → 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k.descFactorial d ∧ 19 < p) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

def H2 : Prop :=
  ∀ k d : ℕ, 1200 < k → 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k.descFactorial d ∧ 19 < p) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k d hlo
  by_cases h : k ≤ 1200
  · exact h1 k d hlo h
  · exact h2 k d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a034878_R2_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a237523_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 30.
-/

namespace OMA.R_oeis_a237523_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 30 → n ≠ 10 → n ≠ 15 → n ≠ 20 → n ≠ 60 → n ≠ 105 → n ≠ 16 →
    (¬ ∃ k l u : ℕ, 0 < k ∧ k < l ∧ 1 < u ∧ u.primeFactors ⊆ (k*l).primeFactors ∧
      IsSquare (Nat.totient (k*l)) ∧ n = u*(k+l)) →
    ∃ j, 0 < j ∧ 2*j < n ∧ IsSquare (Nat.totient (j*(n-j)))

def H2 : Prop :=
  ∀ n : ℕ, 30 < n → n ≠ 10 → n ≠ 15 → n ≠ 20 → n ≠ 60 → n ≠ 105 → n ≠ 16 →
    (¬ ∃ k l u : ℕ, 0 < k ∧ k < l ∧ 1 < u ∧ u.primeFactors ⊆ (k*l).primeFactors ∧
      IsSquare (Nat.totient (k*l)) ∧ n = u*(k+l)) →
    ∃ j, 0 < j ∧ 2*j < n ∧ IsSquare (Nat.totient (j*(n-j)))

theorem main : H1 → H2 → OMA.R_oeis_a237523_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 30
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237523_R1_H3_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at R = 150.
-/

namespace OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u N M K : ℕ, R ≤ 150 → 4 ≤ R → 0 < u → N ≤ M → M + 1 ≤ 2 * K →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1) →
    (∀ k ≥ K, 2 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    (∀ k ≥ K, 2 * k + 2 + R ≤ sequence R u (2 * k) ∧
      sequence R u (2 * k) ≤ 4 * k + 2 * R - 2) →
    (∀ M' ≥ K, ∃ k ≥ M', 4 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    False

def H2 : Prop :=
  ∀ R u N M K : ℕ, 150 < R → R ≤ 300 → 4 ≤ R → 0 < u → N ≤ M → M + 1 ≤ 2 * K →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1) →
    (∀ k ≥ K, 2 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    (∀ k ≥ K, 2 * k + 2 + R ≤ sequence R u (2 * k) ∧
      sequence R u (2 * k) ≤ 4 * k + 2 * R - 2) →
    (∀ M' ≥ K, ∃ k ≥ M', 4 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 R u N M K hhi
  by_cases h : R ≤ 150
  · exact h1 R u N M K h
  · exact h2 R u N M K (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

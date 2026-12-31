import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at R = 150.
-/

namespace OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u N : ℕ, R ≤ 150 → 4 ≤ R → 0 < u →
    (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1))) →
    (∀ k ≥ N,
      ((sequence R u (4 * k)).gcd (4 * k + 2) = 1 ∧
          sequence R u (4 * k + 1) < sequence R u (4 * k + 5)) ∧
        ((sequence R u (4 * k + 2)).gcd (4 * k + 4) ≠ 1 ∨
          sequence R u (4 * k + 7) ≤ sequence R u (4 * k + 3))) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)) →
    False

def H2 : Prop :=
  ∀ R u N : ℕ, 150 < R → R ≤ 300 → 4 ≤ R → 0 < u →
    (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1))) →
    (∀ k ≥ N,
      ((sequence R u (4 * k)).gcd (4 * k + 2) = 1 ∧
          sequence R u (4 * k + 1) < sequence R u (4 * k + 5)) ∧
        ((sequence R u (4 * k + 2)).gcd (4 * k + 4) ≠ 1 ∨
          sequence R u (4 * k + 7) ≤ sequence R u (4 * k + 3))) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 R u N hhi
  by_cases h : R ≤ 150
  · exact h1 R u N h
  · exact h2 R u N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

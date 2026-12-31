import OMAReductions.R_mo_490214_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at M = 75.
-/

namespace OMA.R_mo_490214_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Polynomial OMA.S_mo_490214

def H1 : Prop :=
  ∀ M N : ℕ, M ≤ 75 → 4 ≤ M → M < N → Even M → Even N →
    ∀ z : AlgebraicClosure ℚ_[2],
      aeval z (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval z (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 →
      z ≠ 0 → z ≠ 1 →
      N < 12*M ∧ padicValNat 2 M = padicValNat 2 N ∧
        spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) z = 1 ∧
        spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-z) = 1

def H2 : Prop :=
  ∀ M N : ℕ, 75 < M → M ≤ 150 → 4 ≤ M → M < N → Even M → Even N →
    ∀ z : AlgebraicClosure ℚ_[2],
      aeval z (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval z (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 →
      z ≠ 0 → z ≠ 1 →
      N < 12*M ∧ padicValNat 2 M = padicValNat 2 N ∧
        spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) z = 1 ∧
        spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-z) = 1

theorem main : H1 → H2 → OMA.R_mo_490214_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 M N hhi
  by_cases h : M ≤ 75
  · exact h1 M N h
  · exact h2 M N (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_490214_R1_H1_R1_H1_R1_H1_R1_H1_R1

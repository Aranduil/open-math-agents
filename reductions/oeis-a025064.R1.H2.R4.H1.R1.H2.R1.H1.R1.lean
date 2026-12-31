import OMAReductions.R_oeis_a025064_R1_H2_R4_H1_R1_H2_R1

/-!
Bisect H1 band (201000, 402000] at N = 301500.
-/

namespace OMA.R_oeis_a025064_R1_H2_R4_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a025064 Finset

def H1 : Prop :=
  ∀ N : ℕ, 201000 < N → N ≤ 301500 → N ≤ 75 * 10 ^ 18 → N % 4 = 2 → Squarefree N →
    2 ^ (N.primeFactors.card - 1) <
      ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
        -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
          (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
          ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card

def H2 : Prop :=
  ∀ N : ℕ, 301500 < N → N ≤ 402000 → N ≤ 75 * 10 ^ 18 → N % 4 = 2 → Squarefree N →
    2 ^ (N.primeFactors.card - 1) <
      ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
        -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
          (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
          ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R4_H1_R1_H2_R1.H1 := by
  intro h1 h2 N hlo hhi
  by_cases h : N ≤ 301500
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a025064_R1_H2_R4_H1_R1_H2_R1_H1_R1

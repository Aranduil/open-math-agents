import OMAReductions.R_oeis_a131658_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a131658_R1_H2_R1_H1_R1

open PowerSeries OMA.S_oeis_a131658
open OMA.S_oeis_a131658 MirrorPrimeExtensions

def H1 : Prop :=
  ∀ n u : ℕ, n ≤ 150 → 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

def H2 : Prop :=
  ∀ n u : ℕ, 150 < n → n ≤ 300 → 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a131658_R1_H2_R1.H1 := by
  intro h1 h2 n u hhi
  by_cases h : n ≤ 150
  · exact h1 n u h
  · exact h2 n u (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a131658_R1_H2_R1_H1_R1

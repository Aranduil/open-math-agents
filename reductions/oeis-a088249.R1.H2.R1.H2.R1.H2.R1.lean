import OMAReductions.R_oeis_a088249_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 48.
-/

namespace OMA.R_oeis_a088249_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a088249

def H1 : Prop :=
  ∀ n : ℕ, 24 < n → n ≤ 48 → msd10 (nthPrime n) ∉ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p

def H2 : Prop :=
  ∀ n : ℕ, 48 < n → msd10 (nthPrime n) ∉ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p

theorem main : H1 → H2 → OMA.R_oeis_a088249_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 48
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a088249_R1_H2_R1_H2_R1_H2_R1

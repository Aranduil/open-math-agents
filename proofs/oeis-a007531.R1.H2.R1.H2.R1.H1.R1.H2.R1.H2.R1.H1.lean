import OMAReductions.R_oeis_a007531_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
The stated constraints 4096 < k and k+1 < n <= 1200 are incompatible.
The following stronger gap holds for every factorial index k and for
342 <= n <= 1839, with none of the factorization assumptions.
Only 12! can enter the band. It falls strictly between the values of
n^3 - n at the adjacent indices 782 and 783.
-/

namespace FactorialGap

theorem avoid (n k : ℕ) (lo : 342 ≤ n) (hi : n ≤ 1839) :
    n ^ 3 - n ≠ k.factorial := by
  have small : 11 < k ∨ k.factorial ≤ 39916800 := by
    by_cases h : k ≤ 11
    · exact Or.inr ((Nat.factorial_le h).trans (by decide +kernel))
    · exact Or.inl (by omega)
  have large : k < 13 ∨ 6227020800 ≤ k.factorial := by
    by_cases h : 13 ≤ k
    · exact Or.inr (le_trans (by decide +kernel : 6227020800 ≤ Nat.factorial 13)
        (Nat.factorial_le h))
    · exact Or.inl (by omega)
  have a := Nat.pow_le_pow_left lo 3
  have b := Nat.pow_le_pow_left hi 3
  intro eq
  have : k = 12 := by omega
  subst k
  rw [show Nat.factorial 12 = 479001600 by decide +kernel] at eq
  by_cases h : n ≤ 782
  · have c := Nat.pow_le_pow_left h 3
    omega
  · have c := Nat.pow_le_pow_left (show 783 ≤ n by omega) 3
    omega

end FactorialGap

theorem OMA.solution : OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k lo hi _ _ _ _
  exact FactorialGap.avoid n k (by omega) (by omega)

import OMAReductions.R_oeis_a384537_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_oeis_a384537_R1_H2_R1_H4_R1

open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.A384537H2Skel

def H1 : Prop :=
  ∀ {n b c : ℕ}, n ≤ 300 → 3 ≤ n.primeFactors.card →
    b < c →
    n.factorization (n.primeFactors.sup id) ≠ 1 →
    ¬ (Odd n ∧ IsSquare n ∧ Even n.primeFactors.card) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail,
      (Nat.digits b t).length ≠ (Nat.digits c t).length) →
    False

open OMA.A384537H2Skel

def H2 : Prop :=
  ∀ {n b c : ℕ}, 300 < n → 3 ≤ n.primeFactors.card →
    b < c →
    n.factorization (n.primeFactors.sup id) ≠ 1 →
    ¬ (Odd n ∧ IsSquare n ∧ Even n.primeFactors.card) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail,
      (Nat.digits b t).length ≠ (Nat.digits c t).length) →
    False

open OMA.A384537H2Skel

theorem main : H1 → H2 → OMA.R_oeis_a384537_R1_H2_R1.H4 := by
  intro h1 h2 n b c
  by_cases h : n ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_oeis_a384537_R1_H2_R1_H4_R1

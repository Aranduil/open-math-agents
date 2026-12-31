import OMAReductions.R_oeis_a303363_R1_H2_R1

/-!
Use the sum-of-two-squares criterion to eliminate both triangular variables.
The two smallest powers of two already handle every case where the criterion
applies to the residual n − 2.
-/

namespace OMA.R_oeis_a303363_R1_H2_R1_H2_R1

open OMA.S_oeis_a303363

/-- Positivity is exactly the existence of two powers meeting the prime-factor criterion. -/
def H1 : Prop := ∀ n : ℕ, 0 < a n ↔
  ∃ c d : ℕ, c ≤ d ∧ 2 ∣ c ∧ 2^c+2^d ≤ n ∧
    let m := 4 * (n - (2^c+2^d)) + 1
    ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

/-- Search for other powers only when the two powers equal to one fail. -/
def H2 : Prop :=
  ∀ n : ℕ, 130 < n →
    (¬ ∀ p ∈ (4*(n-2)+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*(n-2)+1))) →
    ∃ c d : ℕ, c ≤ d ∧ 2 ∣ c ∧ 2^c+2^d ≤ n ∧
      let m := 4 * (n - (2^c+2^d)) + 1
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

theorem main : H1 → H2 → OMA.R_oeis_a303363_R1_H2_R1.H2 := by
  intro equivalence remainder n hn _
  apply (equivalence n).mpr
  by_cases h : ∀ p ∈ (4*(n-2)+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*(n-2)+1))
  · refine ⟨0, 0, by decide, dvd_zero _, by norm_num; omega, ?_⟩
    simpa using h
  · exact remainder n hn h

end OMA.R_oeis_a303363_R1_H2_R1_H2_R1

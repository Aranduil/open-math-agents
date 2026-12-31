import OMAReductions.R_oeis_a002145_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a002145_R1_H1_R1_H2_R1

open OMA.S_oeis_a002145 (SumOfThreePrimesOneModFour)
open OMA.R_oeis_a002145_R1 (of_prime_remainder)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 100000000 < p → p % 24 = 11 →
    ¬ (p - 10).Prime → ¬ (p - 18).Prime → ¬ (p - 22).Prime → ¬ (p - 30).Prime → ¬ (p - 34).Prime → ¬ (p - 42).Prime → ¬ (p - 46).Prime → ¬ (p - 54).Prime → ¬ (p - 58).Prime → ¬ (p - 66).Prime → ¬ (p - 70).Prime → ¬ (p - 78).Prime →
    SumOfThreePrimesOneModFour p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 100000000 < p → p % 24 = 11 →
    ¬ (p - 10).Prime → ¬ (p - 18).Prime → ¬ (p - 22).Prime → ¬ (p - 30).Prime → ¬ (p - 34).Prime → ¬ (p - 42).Prime → ¬ (p - 46).Prime → ¬ (p - 54).Prime → ¬ (p - 58).Prime → ¬ (p - 66).Prime → ¬ (p - 70).Prime → ¬ (p - 78).Prime →
    SumOfThreePrimesOneModFour p

theorem main : H1 → H2 → OMA.R_oeis_a002145_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002145_R1_H1_R1_H2_R1

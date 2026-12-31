import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H2_R1_H2_R1_H1_R1

open RowlandSequence

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → 19 ≤ p → p % 4 = 3 → p ≠ 23 → p ≠ 47 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → 19 ≤ p → p % 4 = 3 → p ≠ 23 → p ≠ 47 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

theorem main : H1 → H2 → OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H2_R1_H2_R1_H1_R1

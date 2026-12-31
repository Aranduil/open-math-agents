import OMAReductions.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a397903 ParallelA397903 Finset

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 4 * 10 ^ 18 < p → p ≤ 10 ^ 27 → p % 3 = 2 →
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 4 * 10 ^ 18 < p → p ≤ 10 ^ 27 → p % 3 = 2 →
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

theorem main : H1 → H2 → OMA.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a397903_R1_H2_R1_H3_R1_H2_R1_H2_R1

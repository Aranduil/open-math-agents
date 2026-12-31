import OMAReductions.R_oeis_a120292_R2_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_oeis_a120292_R2_H2_R1_H1_R1

open OMA.S_oeis_a120292 Matrix

def H1 : Prop :=
  ∀ q k : ℕ, q ≤ 150 → q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

def H2 : Prop :=
  ∀ q k : ℕ, 150 < q → q ≤ 300 → q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

theorem main : H1 → H2 → OMA.R_oeis_a120292_R2_H2_R1.H1 := by
  intro h1 h2 q k hhi
  by_cases h : q ≤ 150
  · exact h1 q k h
  · exact h2 q k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a120292_R2_H2_R1_H1_R1

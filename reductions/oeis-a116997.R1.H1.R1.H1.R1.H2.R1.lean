import OMAReductions.R_oeis_a116997_R1_H1_R1_H1_R1

/-!
Refine H2 at L = 314.
-/

namespace OMA.R_oeis_a116997_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a116997

def H1 : Prop :=
  ∀ L : ℕ, 157 < L → L ≤ 314 → L ≤ 307 → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

def H2 : Prop :=
  ∀ L : ℕ, 314 < L → L ≤ 307 → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

theorem main : H1 → H2 → OMA.R_oeis_a116997_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 L hlo
  by_cases h : L ≤ 314
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_oeis_a116997_R1_H1_R1_H1_R1_H2_R1

import OMAReductions.R_oeis_a116997_R1_H1_R1_H2_R1

/-!
Bisect H1 band (307, 614] at L = 460.
-/

namespace OMA.R_oeis_a116997_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a116997

def H1 : Prop :=
  ∀ L : ℕ, 307 < L → L ≤ 460 → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

def H2 : Prop :=
  ∀ L : ℕ, 460 < L → L ≤ 614 → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

theorem main : H1 → H2 → OMA.R_oeis_a116997_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 L hlo hhi
  by_cases h : L ≤ 460
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a116997_R1_H1_R1_H2_R1_H1_R1

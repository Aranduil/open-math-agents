import OMAReductions.R_oeis_a227202_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a227202_R1_H1_R1

open OMA.S_oeis_a227202

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r.Prime → 200 < r → r % 4 = 1 → ∃ m n : ℕ, next^[m] r = next^[n] 2

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r.Prime → 200 < r → r % 4 = 1 → ∃ m n : ℕ, next^[m] r = next^[n] 2

theorem main : H1 → H2 → OMA.R_oeis_a227202_R1.H1 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227202_R1_H1_R1

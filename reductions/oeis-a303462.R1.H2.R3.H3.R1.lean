import OMAReductions.R_oeis_a303462_R1_H2_R3

/-!
Refine H3 at x = 10.
-/

namespace OMA.R_oeis_a303462_R1_H2_R3_H3_R1

open OMA.S_oeis_a303462

def H1 : Prop :=
  ∀ x z k : ℕ, 0 < x → x ≤ 10 → 0 < z →
    a (k+1) = 10^(Nat.digits 10 z).length * x + z → ∃ i < k, a (i+1) = x

def H2 : Prop :=
  ∀ x z k : ℕ, 10 < x → 0 < z →
    a (k+1) = 10^(Nat.digits 10 z).length * x + z → ∃ i < k, a (i+1) = x

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1_H2_R3.H3 := by
  intro h1 h2 x z k hlo
  by_cases h : x ≤ 10
  · exact h1 x z k hlo h
  · exact h2 x z k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a303462_R1_H2_R3_H3_R1

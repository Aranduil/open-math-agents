import OMAReductions.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a000978

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 14 ≤ n → ¬ k.Prime → Odd k → a n < k.minFac → k < a (n + 1) →
    (W k).minFac ≤ W (a n)

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 14 ≤ n → ¬ k.Prime → Odd k → a n < k.minFac → k < a (n + 1) →
    (W k).minFac ≤ W (a n)

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

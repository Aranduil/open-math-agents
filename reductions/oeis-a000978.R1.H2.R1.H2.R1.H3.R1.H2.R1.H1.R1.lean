import OMAReductions.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a000978

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 450 → 14 ≤ n → ¬ k.Prime → Odd k → a n < k.minFac → k < a (n + 1) →
    (W k).minFac ≤ W (a n)

def H2 : Prop :=
  ∀ n k : ℕ, 450 < n → n ≤ 600 → 14 ≤ n → ¬ k.Prime → Odd k → a n < k.minFac → k < a (n + 1) →
    (W k).minFac ≤ W (a n)

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n k hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000978_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

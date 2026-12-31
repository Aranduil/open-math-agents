import OMAReductions.R_oeis_a217498_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a217498_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a217498

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a217498_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217498_R1_H1_R1_H1_R1_H2_R1

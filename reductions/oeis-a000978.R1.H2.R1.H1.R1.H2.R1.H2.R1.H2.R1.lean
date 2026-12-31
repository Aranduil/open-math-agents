import OMAReductions.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a000978

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 79 ≤ p → p % 4 = 1 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 3 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 79 ≤ p → p % 4 = 1 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 3 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

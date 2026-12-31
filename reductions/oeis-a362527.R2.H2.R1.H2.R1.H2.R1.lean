import OMAReductions.R_oeis_a362527_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a362527_R2_H2_R1_H2_R1_H2_R1

open Nat OMA.S_oeis_a362527

def H1 : Prop :=
  ∀ k s : ℕ, 600 < k → k ≤ 1200 → nth Nat.Prime (k+1) - nth Nat.Prime k = 2*(s+1) → 2048 < 2*(s+1) →
    (∀ j < k, nth Nat.Prime (j+1) - nth Nat.Prime j < 2*s+1) →
    nth Nat.Prime k ≤ 3 + 2*s^2 → a (2*s+1) < nth Nat.Prime k

def H2 : Prop :=
  ∀ k s : ℕ, 1200 < k → nth Nat.Prime (k+1) - nth Nat.Prime k = 2*(s+1) → 2048 < 2*(s+1) →
    (∀ j < k, nth Nat.Prime (j+1) - nth Nat.Prime j < 2*s+1) →
    nth Nat.Prime k ≤ 3 + 2*s^2 → a (2*s+1) < nth Nat.Prime k

theorem main : H1 → H2 → OMA.R_oeis_a362527_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k s hlo
  by_cases h : k ≤ 1200
  · exact h1 k s hlo h
  · exact h2 k s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a362527_R2_H2_R1_H2_R1_H2_R1

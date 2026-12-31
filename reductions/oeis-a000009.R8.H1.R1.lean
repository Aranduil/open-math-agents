import OMAReductions.R_oeis_a000009_R8

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a000009_R8_H1_R1

open OMA.S_oeis_a000009
open PowerSeries PowerSeries.WithPiTopology in
open PowerSeries PowerSeries.WithPiTopology in

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → 1900360634358457428632022870866610 / 2 + 1 ≤ x → ∃ a : ℕ, (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
    x ≤ a ∧ 2 * a ≤ 3 * x ∧ ∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) →
      18 ≤ s → 2 * s ≤ a → ¬ s ∣ a

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → 1900360634358457428632022870866610 / 2 + 1 ≤ x → ∃ a : ℕ, (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
    x ≤ a ∧ 2 * a ≤ 3 * x ∧ ∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) →
      18 ≤ s → 2 * s ≤ a → ¬ s ∣ a

theorem main : H1 → H2 → OMA.R_oeis_a000009_R8.H1 := by
  intro h1 h2 x
  by_cases h : x ≤ 300
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000009_R8_H1_R1

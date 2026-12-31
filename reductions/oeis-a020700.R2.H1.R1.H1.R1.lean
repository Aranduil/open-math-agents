import OMAReductions.R_oeis_a020700_R2_H1_R1
import Mathlib

/-!
Threshold split for H1 of oeis-a020700.R2.H1.R1 at B = 7.
For B ≤ 7, N = 165 works: t = 5, 8, 13, 59, 94, 139, 149, 164 all pass the sieve
condition (checked by norm_num). The leftover is the same statement for B > 7.
-/

namespace OMA.R_oeis_a020700_R2_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 7 → ∃ N : ℕ,
    let v := fun t : ℕ => [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19]
    let S := (range N).filter fun t => ∀ m ∈ v t, m^2 < m.minFac^5
    B < S.card

def H2 : Prop :=
  ∀ B : ℕ, 7 < B → ∃ N : ℕ,
    let v := fun t : ℕ => [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19]
    let S := (range N).filter fun t => ∀ m ∈ v t, m^2 < m.minFac^5
    B < S.card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨165, ?_⟩
  show B < ((range 165).filter fun t =>
    ∀ m ∈ [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19], m^2 < m.minFac^5).card
  have hS : ({5, 8, 13, 59, 94, 139, 149, 164} : Finset ℕ) ⊆ (range 165).filter fun t =>
      ∀ m ∈ [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19], m^2 < m.minFac^5 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_range, List.forall_mem_cons,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] <;> norm_num
  exact lt_of_le_of_lt hB (lt_of_lt_of_le (by decide) (Finset.card_le_card hS))

theorem main : H1 → H2 → OMA.R_oeis_a020700_R2_H1_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 7 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a020700_R2_H1_R1_H1_R1

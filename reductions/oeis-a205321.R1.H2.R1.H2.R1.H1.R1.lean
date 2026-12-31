import OMAReductions.R_oeis_a205321_R1_H2_R1_H2_R1
import Mathlib

/-!
Threshold split for H1 of oeis-a205321.R1.H2.R1.H2.R1 at B = 14.
For B ≤ 14, X = 199 works: the 15 twin prime centers 4, 6, 12, 18, 30, 42, 60, 72,
102, 108, 138, 150, 180, 192, 198 lie below it. The leftover is the same statement
for B > 14.
-/

namespace OMA.R_oeis_a205321_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop := ∀ B : ℕ, B ≤ 14 → ∃ X : ℕ,
  B < ((range X).filter fun c => (c - 1).Prime ∧ (c + 1).Prime).card

def H2 : Prop := ∀ B : ℕ, 14 < B → ∃ X : ℕ,
  B < ((range X).filter fun c => (c - 1).Prime ∧ (c + 1).Prime).card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨199, ?_⟩
  have hS : ({4, 6, 12, 18, 30, 42, 60, 72, 102, 108, 138, 150, 180, 192, 198} : Finset ℕ) ⊆
      (range 199).filter fun c => (c - 1).Prime ∧ (c + 1).Prime := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp only [Finset.mem_filter, Finset.mem_range] <;> norm_num
  exact lt_of_le_of_lt hB (lt_of_lt_of_le (by decide) (Finset.card_le_card hS))

theorem main : H1 → H2 → OMA.R_oeis_a205321_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 14 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a205321_R1_H2_R1_H2_R1_H1_R1

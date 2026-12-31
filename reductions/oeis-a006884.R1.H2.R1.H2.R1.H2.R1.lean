import OMAReductions.R_oeis_a006884_R1_H2_R1_H2_R1
import Mathlib

/-!
Threshold split for H2 of oeis-a006884.R1.H2.R1.H2.R1 at j = 349.
For 250 ≤ j ≤ 349 an explicit number of Collatz steps reaches 1 from 81 * j + 38
(checked by kernel evaluation). The leftover is the same statement for j > 349.
-/

namespace OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a006884

def H1 : Prop :=
  ∀ j : ℕ, 250 ≤ j → j ≤ 349 → ∃ t : ℕ, collatz^[t] (81 * j + 38) = 1

def H2 : Prop :=
  ∀ j : ℕ, 349 < j → ∃ t : ℕ, collatz^[t] (81 * j + 38) = 1

theorem H1_holds : H1 := by
  intro j hlo hhi
  interval_cases j
  · exact ⟨43, by decide +kernel⟩
  · exact ⟨35, by decide +kernel⟩
  · exact ⟨61, by decide +kernel⟩
  · exact ⟨136, by decide +kernel⟩
  · exact ⟨149, by decide +kernel⟩
  · exact ⟨105, by decide +kernel⟩
  · exact ⟨87, by decide +kernel⟩
  · exact ⟨110, by decide +kernel⟩
  · exact ⟨87, by decide +kernel⟩
  · exact ⟨149, by decide +kernel⟩
  · exact ⟨56, by decide +kernel⟩
  · exact ⟨118, by decide +kernel⟩
  · exact ⟨56, by decide +kernel⟩
  · exact ⟨48, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨193, by decide +kernel⟩
  · exact ⟨118, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨131, by decide +kernel⟩
  · exact ⟨131, by decide +kernel⟩
  · exact ⟨43, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨193, by decide +kernel⟩
  · exact ⟨162, by decide +kernel⟩
  · exact ⟨162, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨162, by decide +kernel⟩
  · exact ⟨87, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨162, by decide +kernel⟩
  · exact ⟨56, by decide +kernel⟩
  · exact ⟨30, by decide +kernel⟩
  · exact ⟨82, by decide +kernel⟩
  · exact ⟨175, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨82, by decide +kernel⟩
  · exact ⟨144, by decide +kernel⟩
  · exact ⟨82, by decide +kernel⟩
  · exact ⟨131, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨56, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨232, by decide +kernel⟩
  · exact ⟨95, by decide +kernel⟩
  · exact ⟨144, by decide +kernel⟩
  · exact ⟨157, by decide +kernel⟩
  · exact ⟨113, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨188, by decide +kernel⟩
  · exact ⟨144, by decide +kernel⟩
  · exact ⟨95, by decide +kernel⟩
  · exact ⟨157, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨139, by decide +kernel⟩
  · exact ⟨108, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨56, by decide +kernel⟩
  · exact ⟨108, by decide +kernel⟩
  · exact ⟨126, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨170, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨170, by decide +kernel⟩
  · exact ⟨139, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨33, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩
  · exact ⟨139, by decide +kernel⟩
  · exact ⟨46, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨95, by decide +kernel⟩
  · exact ⟨121, by decide +kernel⟩
  · exact ⟨90, by decide +kernel⟩
  · exact ⟨77, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨77, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨64, by decide +kernel⟩
  · exact ⟨33, by decide +kernel⟩
  · exact ⟨90, by decide +kernel⟩
  · exact ⟨59, by decide +kernel⟩
  · exact ⟨46, by decide +kernel⟩
  · exact ⟨152, by decide +kernel⟩
  · exact ⟨152, by decide +kernel⟩
  · exact ⟨90, by decide +kernel⟩
  · exact ⟨90, by decide +kernel⟩
  · exact ⟨59, by decide +kernel⟩
  · exact ⟨152, by decide +kernel⟩
  · exact ⟨152, by decide +kernel⟩
  · exact ⟨152, by decide +kernel⟩

theorem main : H1 → H2 → OMA.R_oeis_a006884_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hj
  rcases Nat.lt_or_ge 349 j with h | h
  · exact h2 j h
  · exact h1 j hj h

end OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a006884_R1_H2_R1_H2_R1
import Mathlib

/-!
Threshold split for H3 of oeis-a006884.R1.H2.R1.H2.R1 at j = 349.
For 250 ≤ j ≤ 349 an explicit number of Collatz steps reaches 1 from 243 * j + 175
(checked by kernel evaluation). The leftover is the same statement for j > 349.
-/

namespace OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a006884

def H1 : Prop :=
  ∀ j : ℕ, 250 ≤ j → j ≤ 349 → ∃ t : ℕ, collatz^[t] (243 * j + 175) = 1

def H2 : Prop :=
  ∀ j : ℕ, 349 < j → ∃ t : ℕ, collatz^[t] (243 * j + 175) = 1

theorem H1_holds : H1 := by
  intro j hlo hhi
  interval_cases j
  · exact ⟨60, by decide +kernel⟩
  · exact ⟨179, by decide +kernel⟩
  · exact ⟨135, by decide +kernel⟩
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨179, by decide +kernel⟩
  · exact ⟨117, by decide +kernel⟩
  · exact ⟨148, by decide +kernel⟩
  · exact ⟨86, by decide +kernel⟩
  · exact ⟨104, by decide +kernel⟩
  · exact ⟨104, by decide +kernel⟩
  · exact ⟨223, by decide +kernel⟩
  · exact ⟨161, by decide +kernel⟩
  · exact ⟨223, by decide +kernel⟩
  · exact ⟨148, by decide +kernel⟩
  · exact ⟨99, by decide +kernel⟩
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨117, by decide +kernel⟩
  · exact ⟨130, by decide +kernel⟩
  · exact ⟨55, by decide +kernel⟩
  · exact ⟨122, by decide +kernel⟩
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨99, by decide +kernel⟩
  · exact ⟨192, by decide +kernel⟩
  · exact ⟨117, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨112, by decide +kernel⟩
  · exact ⟨60, by decide +kernel⟩
  · exact ⟨205, by decide +kernel⟩
  · exact ⟨86, by decide +kernel⟩
  · exact ⟨130, by decide +kernel⟩
  · exact ⟨81, by decide +kernel⟩
  · exact ⟨130, by decide +kernel⟩
  · exact ⟨37, by decide +kernel⟩
  · exact ⟨174, by decide +kernel⟩
  · exact ⟨135, by decide +kernel⟩
  · exact ⟨156, by decide +kernel⟩
  · exact ⟨174, by decide +kernel⟩
  · exact ⟨104, by decide +kernel⟩
  · exact ⟨143, by decide +kernel⟩
  · exact ⟨174, by decide +kernel⟩
  · exact ⟨125, by decide +kernel⟩
  · exact ⟨187, by decide +kernel⟩
  · exact ⟨125, by decide +kernel⟩
  · exact ⟨143, by decide +kernel⟩
  · exact ⟨187, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨187, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨81, by decide +kernel⟩
  · exact ⟨37, by decide +kernel⟩
  · exact ⟨156, by decide +kernel⟩
  · exact ⟨231, by decide +kernel⟩
  · exact ⟨187, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨156, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨86, by decide +kernel⟩
  · exact ⟨86, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨81, by decide +kernel⟩
  · exact ⟨169, by decide +kernel⟩
  · exact ⟨76, by decide +kernel⟩
  · exact ⟨169, by decide +kernel⟩
  · exact ⟨200, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨130, by decide +kernel⟩
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨138, by decide +kernel⟩
  · exact ⟨50, by decide +kernel⟩
  · exact ⟨63, by decide +kernel⟩
  · exact ⟨125, by decide +kernel⟩
  · exact ⟨120, by decide +kernel⟩
  · exact ⟨94, by decide +kernel⟩
  · exact ⟨138, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨45, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨182, by decide +kernel⟩
  · exact ⟨37, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨182, by decide +kernel⟩
  · exact ⟨120, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨151, by decide +kernel⟩
  · exact ⟨58, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨195, by decide +kernel⟩
  · exact ⟨58, by decide +kernel⟩
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨102, by decide +kernel⟩

theorem main : H1 → H2 → OMA.R_oeis_a006884_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 j hj
  rcases Nat.lt_or_ge 349 j with h | h
  · exact h2 j h
  · exact h1 j hj h

end OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H3_R1

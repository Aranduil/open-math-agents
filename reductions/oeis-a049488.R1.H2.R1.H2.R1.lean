import OMAReductions.R_oeis_a049488_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a049488_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2593 ≤ M → M < 2617 → ∃ p : ℕ, M < p ∧ Nat.Prime p ∧ Nat.Prime (p + 16)

def H2 : Prop := ∀ M : ℕ, 2617 ≤ M → ∃ p : ℕ, M < p ∧ Nat.Prime p ∧ Nat.Prime (p + 16)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2617, hhi, ?_, ?_⟩ <;> norm_num

theorem main : H1 → H2 → OMA.R_oeis_a049488_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2617
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a049488_R1_H2_R1_H2_R1

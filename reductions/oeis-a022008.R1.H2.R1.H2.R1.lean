import OMAReductions.R_oeis_a022008_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a022008_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 1091257 ≤ M → M < 1615837 → ∃ p : ℕ, M < p ∧ (Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 10) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 16))

def H2 : Prop := ∀ M : ℕ, 1615837 ≤ M → ∃ p : ℕ, M < p ∧ (Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 10) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 16))

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨1615837, hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem main : H1 → H2 → OMA.R_oeis_a022008_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 1615837
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a022008_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a028870_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a028870_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2507 ≤ M → M < 2511 → ∃ k : ℕ, M < k ∧ (k ^ 2 - 2).Prime

def H2 : Prop := ∀ M : ℕ, 2511 ≤ M → ∃ k : ℕ, M < k ∧ (k ^ 2 - 2).Prime

theorem H1_holds : H1 := by
  intro M hlo hhi
  exact ⟨2511, hhi, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a028870_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2511
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a028870_R1_H2_R1_H2_R1

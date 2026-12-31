import OMAReductions.R_wp_weight_monodromy_conjecture_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open scoped Padic

noncomputable section

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2.H3 := by
  intro ℓ d _ N T A hN hA k
  obtain ⟨C, hc, hcn⟩ := hN
  obtain ⟨U, hu, hua⟩ := hA
  apply Submodule.finrank_mono
  rw [hua, hu.mul_pow k, Module.End.mul_eq_comp]
  apply le_trans (LinearMap.range_comp_le_range _ _)
  rw [hcn, hc.mul_pow k, Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

end

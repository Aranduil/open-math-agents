import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open scoped Padic

noncomputable section

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1.H2 := by
  intro ℓ d _ N M filt m a C
  constructor
  · exact Commute.sum_right _ _ _ fun i _ => ((Commute.refl N).pow_right i).smul_right (a i)
  intro j x hx
  have poly : C x ∈ M j := by
    unfold C
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun t ht => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    clear ht
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact filt.1 (show j - 2 ≤ j by omega) (filt.2.2.1 _ _ ih)
  rw [sq, Module.End.mul_apply, Module.End.mul_apply, show j-4 = j-2-2 by omega]
  exact filt.2.2.1 _ _ (filt.2.2.1 _ _ poly)

end

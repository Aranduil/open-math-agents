import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open WeierstrassCurve
open scoped Classical

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1.H4 := by
  intro W P
  cases P with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | some x y h =>
    refine ⟨{x,y},fun σ τ agree => ?_⟩
    have hx := agree x (by simp)
    have hy := agree y (by simp)
    simp [Affine.Point.map_some,hx,hy]

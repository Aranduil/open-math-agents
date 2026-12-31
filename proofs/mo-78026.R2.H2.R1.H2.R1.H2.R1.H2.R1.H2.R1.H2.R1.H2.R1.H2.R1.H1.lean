import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/
open OAI.SR OAI.SR.FS
open scoped Topology
open Filter
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (I₂ I₄)

theorem OMA.solution : OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M _ _ _ _ _ _ g A
  intro p w a b
  apply closure_mono
  intro x hx
  change zd5 p w a b x ≠ 0 at hx
  change w x ≠ 0
  intro hz
  exact hx (by simp only [zd5,hz,zero_mul])

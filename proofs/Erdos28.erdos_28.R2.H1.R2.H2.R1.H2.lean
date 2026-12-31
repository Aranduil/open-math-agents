import OMAReductions.R_Erdos28_erdos_28_R2_H1_R2_H2_R1

/-!
Proof of `Erdos28.erdos_28.R2.H1.R2.H2.R1.H2` from the contradiction between `¬ B.Nonempty`
and `1 ≤ sumRep B 0`.
-/

open AdditiveCombinatorics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H1_R2_H2_R1.H2 := by
  intro B M hne hrep
  have h0 : 1 ≤ sumRep B 0 := (hrep 0).1
  rw [Set.not_nonempty_iff_eq_empty.mp hne, sumRep_def] at h0
  simp at h0

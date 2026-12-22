import OMAReductions.R_WeakTiling_problem_4_2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_WeakTiling_problem_4_2_R1_H2_R1_H2_R1.H1 := by
  intro A h hcard hd2 _
  exfalso
  have hsub : A ⊆ Finset.Icc (A.min' h) (A.max' h) := fun x hx =>
    Finset.mem_Icc.mpr ⟨A.min'_le x hx, A.le_max' x hx⟩
  have hle_minmax : A.min' h ≤ A.max' h := A.min'_le _ (A.max'_mem h)
  have hcard_le : A.card ≤ (Finset.Icc (A.min' h) (A.max' h)).card :=
    Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard_le
  omega

import OMAReductions.R_Erdos402_erdos_402_R3_H2_R1_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3_H2_R1_H4_R1.H1 := by
  intro A h1 h0 _ hc _ _ _ _ _
  have hne : A.Nonempty := ⟨1, h1⟩
  refine ⟨A.max' hne, A.max'_mem hne, 1, h1, ?_⟩
  rw [Nat.gcd_one_right, mul_one]
  have hsub : A ⊆ Finset.Icc 1 (A.max' hne) := by
    intro x hx
    rw [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, A.le_max' x hx⟩
    rintro rfl
    exact h0 hx
  have := Finset.card_le_card hsub
  simpa using this

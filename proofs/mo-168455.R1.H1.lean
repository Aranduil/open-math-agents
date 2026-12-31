import OMAReductions.R_mo_168455_R1

open OMA.S_mo_168455

theorem OMA.solution : OMA.R_mo_168455_R1.H1 := by
  intro A₁ A₂ hsub x ⟨hIcc, hh, hall⟩
  refine ⟨hIcc, hh, ?_⟩
  intro i
  obtain ⟨a, ha, hget⟩ := hall i
  exact ⟨a, hsub ha, hget⟩

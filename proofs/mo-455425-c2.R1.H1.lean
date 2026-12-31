import OMAReductions.R_mo_455425_c2_R1

open OMA.S_mo_455425_c2

theorem OMA.solution : OMA.R_mo_455425_c2_R1.H1 := by
  intro g ⟨σ, _, hσ, _, _⟩
  have h01 : σ 0 = σ 1 := by
    rw [hσ 0, hσ 1]
    rfl
  exact zero_ne_one (σ.injective h01)

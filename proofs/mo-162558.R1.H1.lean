import OMAReductions.R_mo_162558_R1

open OMA.S_mo_162558

theorem OMA.solution : OMA.R_mo_162558_R1.H1 := by
  intro N b₁ b₂ hle hfin
  unfold representationCount
  refine Set.ncard_le_ncard ?_ hfin
  rintro ⟨p, q₁, q₂⟩ ⟨hp, hq₁, hq₂, heq, hb⟩
  exact ⟨hp, hq₁, hq₂, heq, hb.trans hle⟩

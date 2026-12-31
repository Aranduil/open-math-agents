import OMAStatements.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  constructor
  · intro h
    have hp_pos : 0 < p := hp.pos
    rcases b with _ | _ | b
    · left
      simp only [mul_zero, add_zero] at h
      exact ⟨h, rfl⟩
    · right
      have ha : a = 0 := by nlinarith
      exact ⟨ha, rfl⟩
    · exfalso
      nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

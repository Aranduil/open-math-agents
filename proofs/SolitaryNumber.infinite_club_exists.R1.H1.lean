import OMAReductions.R_SolitaryNumber_infinite_club_exists_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_SolitaryNumber_infinite_club_exists_R1.H1 := by
  intro a b hb hinf
  obtain ⟨n, hn, hnEq⟩ := hinf.nonempty
  refine ⟨n, hn, hinf.mono ?_⟩
  intro m ⟨hmPos, hmEq⟩
  refine ⟨hmPos, hn, Nat.eq_of_mul_eq_mul_right hb ?_⟩
  nlinarith [congrArg (· * n) hmEq, congrArg (· * m) hnEq]

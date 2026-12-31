import OMAReductions.R_oeis_a326228_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a326228_R1.H1 := by
  intro p he hp h5
  rcases hp.eq_two_or_odd with h | h <;> omega

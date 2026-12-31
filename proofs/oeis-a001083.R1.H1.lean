import OMAReductions.R_oeis_a001083_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a001083_R1.H1 := by
  intro K hinj hK
  have hpos : 0 < K 1 := by
    rcases hK.1 1 with h | h <;> omega
  have h1 : K 1 = 2 := by
    simpa [hK.2.1] using hK.2.2 1 0 hpos
  have h2 : K 2 = 2 := by
    simpa [hK.2.1] using hK.2.2 1 1 (by omega)
  exact absurd (hinj (h1.trans h2.symm)) (by decide)

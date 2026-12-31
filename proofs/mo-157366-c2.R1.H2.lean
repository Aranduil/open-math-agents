import OMAReductions.R_mo_157366_c2_R1

open OMA.S_mo_157366_c2

theorem OMA.solution : OMA.R_mo_157366_c2_R1.H2 := by
  intro M q hq
  unfold pairs at hq
  rw [Finset.mem_offDiag] at hq
  obtain ⟨h1, h2, hne⟩ := hq
  exact ⟨hne, Nat.pos_of_mem_divisors h1, Nat.pos_of_mem_divisors h2⟩

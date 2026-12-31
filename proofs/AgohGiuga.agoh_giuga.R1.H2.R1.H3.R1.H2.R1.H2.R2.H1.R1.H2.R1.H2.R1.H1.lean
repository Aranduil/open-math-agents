import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Credit: @s618392
-- Same prime-factor obstruction as the merged proof of the band 300 < n ≤ 600
-- (AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1, by @cubeysoft), now for n ≤ 1200.
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k _ hn _ _ _ _ _ _ _ _ _ _ _ ⟨p, hp, hlarge⟩ _
  have hle : p ≤ 1200 := (Nat.le_of_mem_primeFactors hp).trans hn
  exact (by decide : ¬ 10 ^ 42 < (1200 : ℕ)) (hlarge.trans_le hle)

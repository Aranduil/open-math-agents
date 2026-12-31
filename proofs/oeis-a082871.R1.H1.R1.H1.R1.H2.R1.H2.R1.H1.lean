import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

-- Extends the residue check of @jmillertasirio in #382987.
set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
private theorem residues : ∀ i : Fin 863,
    (1 + Nat.factorial (863 + i.val)) % (864 + i.val)^2 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ hd
  have h := residues ⟨p - 864, by omega⟩
  dsimp only at h
  rw [show 863 + (p - 864) = p - 1 by omega, show 864 + (p - 864) = p by omega] at h
  exact (h (Nat.mod_eq_zero_of_dvd hd)).elim

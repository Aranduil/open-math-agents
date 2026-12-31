import OMAReductions.R_surjective_ca_dense_periodic_R1_H2_R1_H1_R1

-- Credit: @sashaMSU
theorem OMA.solution : OMA.R_surjective_ca_dense_periodic_R1_H2_R1_H1_R1.H2 := by
  intro k m hk i
  have hd : 0 < 2 * m + 1 := Nat.succ_pos _
  have : NeZero (k * (2 * m + 1)) := ⟨(Nat.mul_pos hk hd).ne'⟩
  refine ⟨⟨i.val / (2*m+1), (Nat.div_lt_iff_lt_mul hd).mpr i.val_lt⟩,
    ⟨i.val % (2*m+1), Nat.mod_lt _ hd⟩, ?_⟩
  have he := Nat.div_add_mod i.val (2*m+1)
  rw [Nat.mul_comm] at he
  have hz : ((↑(i.val / (2*m+1) * (2*m+1) + m) : ℤ) +
      (↑(i.val % (2*m+1)) - (m : ℤ))) = (i.val : ℤ) := by omega
  exact (congrArg (fun z : ℤ => (z : ZMod (k * (2*m+1)))) hz).trans (by simp)

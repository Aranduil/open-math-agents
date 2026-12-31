import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1

-- Source: reductions/Erdos1052.erdos_1052.R1.lean (Apache-2.0).
open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1.H1 := by
  obtain ⟨M, hM⟩ := ((Set.finite_Iic 16).biUnion fun k _ => finite_card_primeFactors k).bddAbove
  refine ⟨M, ?_⟩
  intro n hn hk _ S _ _ _ _
  exact (Nat.div_le_self _ _).trans (hM (Set.mem_biUnion (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩))

import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro V _ _ G _
  dsimp only
  intro hne _ hTF _ _ _ hdense _ hind
  exfalso
  haveI : Nonempty V := hne
  have hdeg (v : V) : 5 * G.degree v < 2 * Fintype.card V := by
    have h := hind _ (OMA.R_Erdos128_erdos_128_R3_H2_R3.neighborFinset_isIndepSet G hTF v)
    rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  have hsum : (∑ v : V, 5 * G.degree v) < ∑ _v : V, 2 * Fintype.card V :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hdeg v)
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hsum
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hdense
  nlinarith only [hdense, hsum]

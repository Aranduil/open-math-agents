import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158265
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [12123, 12135, 12379, 12399, 12891, 12927, 13159, 13183, 13403, 13415, 13423, 13439, 14183, 14191, 14427, 14447, 14463, 14695, 14719, 14951, 14959, 14975, 15231, 15463, 15471, 15719, 15975, 15999, 16219, 16231, 16255, 28519, 28763, 28783, 29275, 29295, 29543, 29567, 29787, 30811, 30823, 30831, 30847, 31103, 31131, 31343, 31847, 31855, 32127, 32359, 32383, 32615, 32639, 44903, 45147, 45167, 45659, 45695, 45927, 45951, 46171, 46183, 46191, 46207, 46439, 46719, 46951, 46959, 47195, 47215, 47463, 47515, 47727, 47743, 47975, 47999, 48231, 48239, 48255, 48283, 48487, 48539, 48743, 48767, 48999, 49023, 61275, 61287, 61295, 61551, 62043, 62079, 62311, 62335, 62555, 62567, 62591, 62823, 62847, 63103, 63579, 63615, 63847, 63871, 63899, 64103, 64111, 64127, 64359, 64383, 64615, 64623, 64639, 64895, 65151, 65383, 77659, 77671, 77915]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

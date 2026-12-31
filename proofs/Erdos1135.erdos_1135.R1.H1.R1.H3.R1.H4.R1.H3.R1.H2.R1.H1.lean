import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [130751, 130767, 131007, 143527, 143551, 143775, 143807, 144027, 144031, 144063, 144319, 144543, 144551, 144575, 144799, 144831, 144847, 145055, 145319, 145567, 145631, 145855, 146075, 146087, 146111, 146127, 146591, 146599, 146623, 146847, 147103, 147135, 147151, 147391, 159911, 159935, 160191, 160411, 160415, 160423, 160447, 160463, 160927, 161183, 161215, 161231, 161439, 161951, 162015, 162239, 162459, 162495, 162975, 162983, 163007, 163231, 163263, 163487, 163519, 163535, 163743, 176319, 176795, 176799, 176831, 177087, 177311, 177343, 177375, 177567, 177599, 177615, 177823, 177855, 178087, 178335, 178343, 178383, 178623, 178843, 178855, 178895, 179359, 179391, 179615, 179647, 179871, 179903, 179919, 180159, 192679, 192927, 192959, 193179, 193183, 193215, 193471, 193695, 193727, 193759, 193951, 193983, 193999, 194207, 194239, 194255, 194471, 194495, 194719, 194767, 194783, 195007, 195227, 195263, 195743, 195751, 195775]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

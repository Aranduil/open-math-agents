import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158278
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [73951, 74175, 74395, 74431, 74687, 75167, 75199, 75419, 75423, 75679, 75935, 75943, 75983, 76223, 76455, 76479, 76495, 76711, 76735, 76959, 76991, 77247, 77467, 77471, 77519, 77735, 77759, 77983, 90279, 90335, 90527, 90559, 90779, 90815, 91071, 91295, 91583, 91807, 91855, 92319, 92327, 92367, 92607, 92623, 92831, 92863, 93119, 93343, 93351, 93599, 93647, 93851, 93903, 94111, 94119, 94143, 94367, 106663, 106911, 106943, 107167, 107199, 107423, 107455, 107935, 107967, 108191, 108455, 108703, 108711, 108991, 109215, 109247, 109479, 109727, 110015, 110031, 110239, 110287, 110503, 110527, 110751, 123047, 123103, 123327, 123547, 123583, 123839, 124351, 124575, 124623, 125087, 125135, 125343, 125375, 125607, 125631, 125647, 125887, 126111, 126119, 126399, 126415, 126619, 126655, 127135, 139431, 139487]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

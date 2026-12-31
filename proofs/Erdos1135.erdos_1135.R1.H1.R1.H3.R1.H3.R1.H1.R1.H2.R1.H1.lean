import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158277
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [8359, 8415, 8607, 8639, 8859, 8895, 9151, 9631, 9663, 9887, 10143, 10407, 10687, 10703, 10911, 10919, 10943, 10959, 11175, 11199, 11471, 11711, 11931, 11935, 11983, 12191, 12223, 12447, 24743, 24799, 25023, 25243, 25279, 25535, 26047, 26271, 26319, 26783, 26791, 26831, 27071, 27087, 27327, 27583, 27807, 27815, 28111, 28315, 28367, 28575, 28583, 28607, 28831, 41127, 41375, 41407, 41631, 41663, 41919, 42399, 42431, 42655, 42703, 42919, 43167, 43175, 43675, 43679, 43687, 43711, 43727, 43943, 44191, 44199, 44495, 44703, 44751, 44967, 44991, 45215, 57511, 57567, 57791, 58011, 58047, 58303, 58783, 58815, 58831, 59039, 59087, 59551, 59807, 59839, 59855, 60095, 60327, 60351, 60575, 60583, 60863, 60879, 61083, 61087, 61095, 61343, 61599, 73895]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158281
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [12455, 12703, 12735, 12955, 12959, 12991, 13247, 13503, 13759, 13775, 13983, 14247, 14495, 14559, 14783, 15003, 15015, 15039, 15055, 15519, 15527, 15551, 15807, 16063, 16079, 16319, 28839, 28863, 28895, 29119, 29339, 29343, 29351, 29375, 29391, 29855, 29919, 30111, 30143, 30159, 30367, 30399, 30631, 30879, 30927, 30943, 31167, 31387, 31399, 31423, 31439, 31679, 31903, 31911, 31935, 32159, 32191, 32411, 32415, 32447, 32463, 45247, 45263, 45471, 45723, 45727, 46239, 46271, 46303, 46495, 46527, 46543, 46751, 46783, 47015, 47263, 47271, 47311, 47551, 47771, 47783, 47823, 48287, 48319, 48543, 48575, 48799, 61607, 61855, 61887, 62107, 62111, 62143, 62399, 62623, 62687, 62879, 62911, 62927, 63135, 63167, 63399, 63647, 63695, 63711, 63935, 64155, 64191, 64679, 64703, 64927, 64959, 65215, 65231, 65471, 77991, 78015]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [201151, 201371, 201375, 201887, 201895, 202143, 202175, 202399, 202447, 202663, 202687, 202911, 202919, 202959, 202975, 203199, 203431, 203455, 203471, 203935, 203943, 203967, 204191, 204223, 204447, 204495, 204959, 217247, 217255, 217279, 217311, 217503, 217755, 217759, 217791, 218047, 218271, 218527, 218559, 218783, 218831, 219071, 219295, 219343, 219583, 219803, 219815, 219855, 220095, 220327, 220575, 220607, 220827, 220831, 220863, 220879, 221087, 221119, 233631, 233639, 233679, 233695, 233887, 234139, 234143, 234151, 234175, 234191, 234431, 234663, 234719, 234911, 234943, 234959, 235167, 235199, 235431, 235679, 235687, 235727, 235967, 236187, 236199, 236239, 236479, 236703, 236711, 236735, 236991, 237211, 237215, 237247, 237263, 237503, 237727, 250015, 250023, 250063, 250079, 250271, 250523, 250535, 250559, 250575, 250815, 251039, 251071, 251295, 251343, 251551, 251599, 251839, 252063, 252071, 252111, 252583, 252623, 252863, 253087, 253095, 253119, 253343, 253375, 253595, 253599, 253631, 253647, 253855, 253887, 254111]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

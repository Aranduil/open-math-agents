import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [135647, 135655, 135663, 135679, 135911, 135919, 135935, 136191, 136423, 136431, 136959, 137183, 137211, 137215, 137455, 137467, 137471, 137727, 137959, 137967, 137983, 138207, 138239, 138479, 138491, 138495, 138719, 138735, 138751, 139007, 139247, 139263, 151551, 151791, 151803, 151807, 152031, 152039, 152047, 152063, 152303, 152319, 152575, 152815, 152831, 153319, 153343, 153595, 153599, 153839, 153851, 153855, 154079, 154095, 154111, 154343, 154351, 154363, 154367, 154607, 154619, 154623, 154863, 154879, 155103, 155135, 155387, 155391, 155647, 167935, 168175, 168187, 168415, 168423, 168431, 168447, 168687, 168703, 168927, 168959, 169199, 169727, 169951, 169979, 169983, 170223, 170235, 170239, 170463, 170479, 170495, 170727, 170735, 170751, 170975, 171007, 171247, 171263, 171503, 171519, 171775, 172031, 184319, 184559, 184571, 184575, 184799, 184807, 184815, 184831, 185071, 185087, 185343, 185575, 185583, 185599, 185855, 186087, 186111, 186335, 186367, 186619, 186623, 186847, 186863, 186879, 187111, 187119, 187135, 187391, 187631, 187647, 187871, 187903, 188155, 188159, 188411, 188415]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

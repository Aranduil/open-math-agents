import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158272
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [197535, 197567, 198047, 198079, 198095, 198299, 198303, 198351, 198559, 198567, 198815, 198823, 198863, 199071, 199119, 199323, 199359, 199615, 199839, 199871, 199887, 200347, 200359, 200383, 200399, 200607, 213151, 213159, 213215, 213407, 213659, 213695, 213951, 214175, 214431, 214463, 214479, 214687, 214735, 214943, 215199, 215207, 215455, 215487, 215711, 215999, 216223, 216271, 216479, 216511, 216731, 216743, 216767, 216783, 216991, 216999, 229535, 229543, 229599, 229823, 230043, 230079, 230303, 230335, 230815, 230847, 231067, 231071, 231119, 231327, 231335, 231583, 231591, 231871, 232091, 232127, 232383, 232607, 232615, 232639, 232655, 232895, 233115, 233167, 233375, 245927, 245983, 246207, 246427, 246431, 246463, 246719, 246943, 247199, 247231, 247247, 247503, 247719, 247967, 247975, 248223, 248255, 248475, 248487, 248511, 248527, 248743, 248767, 248991, 249247, 249279, 249499, 249503, 249511, 249535, 249551, 249759]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

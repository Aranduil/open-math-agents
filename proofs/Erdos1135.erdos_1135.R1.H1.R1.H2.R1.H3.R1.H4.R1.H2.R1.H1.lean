import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158264
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [191579, 191591, 191615, 191847, 192111, 192127, 204891, 204927, 205211, 205439, 205671, 205951, 206183, 206439, 206463, 206695, 206703, 206719, 206939, 206951, 206975, 207207, 207259, 207487, 207719, 207743, 207963, 207975, 207983, 207999, 208231, 208511, 221275, 221295, 221543, 221787, 221823, 222055, 222335, 222567, 222591, 222811, 222823, 222847, 223079, 223103, 223323, 223335, 223343, 223359, 223591, 223643, 223835, 223871, 224103, 224111, 224127, 224359, 224383, 224411, 224615, 224895, 237659, 237679, 237695, 237927, 237979, 238439, 238695, 238719, 238975, 239195, 239207, 239231, 239463, 239471, 239487, 239707, 239727, 239743, 240027, 240487, 240731, 240743, 240767, 240795, 240999, 241263, 241279, 254043, 254063, 254107, 254311, 254591, 254823, 255335, 255359, 255579, 255615, 255835, 255847, 256091, 256103, 256111, 256127, 256359, 256411, 256639, 256871, 256895, 257127, 257151, 257383, 257647, 257663]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

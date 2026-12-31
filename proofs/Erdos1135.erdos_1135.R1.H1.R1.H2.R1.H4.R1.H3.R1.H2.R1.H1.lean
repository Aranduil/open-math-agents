import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H3.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [143207, 143471, 143983, 143999, 144231, 144255, 144475, 144487, 144495, 144511, 145255, 145263, 145499, 145519, 145767, 145791, 146023, 146031, 146047, 146303, 146535, 146543, 146791, 147071, 147291, 147303, 159591, 159835, 159855, 160347, 160367, 160383, 160615, 160639, 160859, 160871, 161127, 161407, 161639, 161883, 161895, 161919, 162175, 162415, 162663, 162687, 162919, 162927, 162943, 163175, 163199, 163431, 163455, 163687, 163711, 175963, 175975, 176219, 176239, 176731, 176767, 176999, 177023, 177243, 177255, 177263, 177279, 177511, 177767, 177791, 178023, 178031, 178047, 178267, 178287, 178535, 178587, 178791, 178799, 178815, 179047, 179071, 179303, 179311, 179327, 179355, 179559, 179583, 179815, 179839, 180071, 180095, 192347, 192359, 192367, 192623, 193115, 193135, 193151, 193383, 193407, 193639, 193647, 193895, 193919, 194175, 194415, 194651, 194943, 194971, 195175, 195183, 195431, 195455, 195687, 195695, 195711, 195967]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158271
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [132031, 132511, 132543, 132559, 132763, 132767, 132815, 133031, 133279, 133287, 133327, 133787, 133823, 134079, 134303, 134335, 134351, 134591, 134811, 134823, 134847, 134863, 135071, 147615, 147623, 147871, 148159, 148639, 148895, 148927, 148943, 149147, 149151, 149199, 149407, 149663, 149671, 149919, 150175, 150687, 150719, 150735, 150943, 150975, 151207, 151231, 151247, 151455, 151463, 151487, 163999, 164007, 164063, 164287, 164507, 164511, 164543, 164767, 164799, 165023, 165279, 165311, 165531, 165535, 165583, 165791, 166047, 166055, 166335, 166555, 166591, 166847, 167071, 167103, 167119, 167327, 167359, 167375, 167579, 167631, 167839, 180391, 180447, 180671, 180891, 180927, 181151, 181183, 181407, 181663, 181695, 181711, 181967, 182183, 182431, 182439, 182719, 182939, 182951, 182975, 182991, 183231, 183455, 183711, 183743, 183963, 183975, 183999, 184015, 184223, 196767, 196775, 196831, 197055, 197275, 197279, 197311]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

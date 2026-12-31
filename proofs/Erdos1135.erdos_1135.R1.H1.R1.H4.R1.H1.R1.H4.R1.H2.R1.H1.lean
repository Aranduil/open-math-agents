import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H4.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [196847, 196859, 197095, 197103, 197119, 197351, 197359, 197371, 197615, 197631, 197863, 197871, 197887, 198119, 198375, 198399, 198651, 198655, 198895, 199135, 199143, 199151, 199167, 199419, 199423, 199663, 199679, 199919, 199931, 199935, 200175, 200191, 200431, 200447, 213231, 213487, 213503, 213983, 214015, 214247, 214255, 214495, 214503, 214511, 214759, 214783, 215035, 215039, 215271, 215279, 215295, 215519, 215535, 215551, 215791, 215803, 216047, 216063, 216303, 216319, 216559, 216831, 229627, 229855, 229887, 230119, 230143, 230367, 230383, 230399, 230631, 230639, 230655, 230887, 230895, 230911, 231167, 231419, 231423, 231663, 231903, 231935, 232167, 232431, 232447, 232687, 232699, 232703, 232959, 233215, 245999, 246011, 246255, 246271, 246503, 246511, 246527, 246783, 247023, 247035, 247039, 247279, 247295, 247527, 247551, 247803, 247807, 248047, 248287, 248295, 248303, 248319, 248551, 248571, 248815, 248831, 249063, 249071, 249083, 249087, 249327, 249583, 249599]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

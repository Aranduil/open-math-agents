import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158268
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [196223, 196455, 208731, 208743, 208987, 209007, 209499, 209519, 209535, 209767, 209791, 210011, 210023, 210031, 210047, 210791, 210799, 211035, 211071, 211303, 211559, 211583, 211839, 212071, 212079, 212327, 212583, 212607, 212839, 212863, 225127, 225371, 225391, 225883, 225903, 225919, 226151, 226175, 226395, 226407, 226663, 226943, 227175, 227419, 227431, 227439, 227455, 227711, 227739, 227951, 228199, 228223, 228455, 228463, 228479, 228711, 228735, 228967, 228991, 229223, 229247, 241499, 241511, 241755, 241775, 242267, 242303, 242535, 242779, 242791, 242799, 243303, 243559, 243567, 243583, 243803, 243823, 244123, 244327, 244335, 244607, 244839, 244847, 244891, 245095, 245119, 245147, 245351, 245375, 245607, 245631, 257895, 257903, 258651, 258671, 258687, 258919, 258943, 259163, 259175, 259183, 259199, 259431, 259711, 259951, 260187, 260223, 260455, 260507, 260719, 260735, 260967, 260991, 261223, 261247, 261503, 261759, 261991]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

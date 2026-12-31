import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [69467, 69479, 69743, 70235, 70271, 70503, 70747, 70759, 70783, 71015, 71039, 71271, 71295, 71527, 71535, 71551, 71771, 71807, 72063, 72303, 72575, 72807, 72815, 72831, 72859, 73063, 73115, 73343, 73563, 73575, 85851, 85863, 85871, 86107, 86619, 86887, 87167, 87399, 87423, 87679, 87911, 87919, 88155, 88175, 88687, 89191, 89215, 89447, 89703, 89727, 89947, 89959, 89983, 102235, 102247, 103039, 103295, 103515, 103527, 103551, 103783, 104039, 104063, 104295, 104303, 104319, 104539, 104551, 104859, 105319, 105343, 105599, 105831, 105883, 106111, 106331, 106343, 118619, 118631, 118895, 119387, 119655, 119679, 119899, 119935, 120167, 120191, 120423, 120447, 120679, 120687, 120703, 120923, 120935, 121191, 121447, 121455, 121471, 121959, 121967, 121983, 122011, 122215]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

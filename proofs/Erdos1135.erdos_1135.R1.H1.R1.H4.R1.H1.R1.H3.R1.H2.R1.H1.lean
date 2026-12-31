import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H3.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [131323, 131567, 131583, 131815, 131823, 131835, 132063, 132079, 132095, 132327, 132335, 132351, 132575, 132839, 132863, 133115, 133119, 133359, 133599, 133607, 133631, 133883, 133887, 134127, 134143, 134383, 134395, 134399, 134639, 134655, 134895, 134911, 147695, 147951, 147967, 148223, 148479, 148711, 148719, 148735, 148959, 148967, 148975, 148991, 149223, 149247, 149499, 149503, 149735, 149743, 149755, 149759, 149983, 149999, 150015, 150247, 150255, 150267, 150511, 150527, 150767, 150783, 151023, 151039, 151295, 164091, 164319, 164335, 164351, 164591, 164831, 164847, 164863, 165095, 165103, 165119, 165351, 165359, 165631, 165883, 165887, 166127, 166367, 166375, 166399, 166895, 166911, 167151, 167163, 167167, 167407, 167423, 167655, 167663, 167679, 180475, 180719, 180735, 180967, 180991, 181231, 181247, 181487, 181499, 181503, 181727, 181743, 181759, 181991, 181999, 182015, 182267, 182271, 182511, 182751, 182783, 183015, 183035, 183295, 183535, 183547, 183551, 183791, 184063]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

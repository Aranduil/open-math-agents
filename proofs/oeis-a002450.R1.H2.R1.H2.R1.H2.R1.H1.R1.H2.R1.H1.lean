import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [3931, 3943, 3951, 4207, 4699, 4719, 4735, 4967, 5211, 5223, 5247, 5479, 5503, 5735, 5759, 5991, 6015, 6235, 6271, 7039, 7271, 7279, 7295, 7323, 7527, 7579, 7807, 8027, 8039, 20315, 20327, 20335, 20571, 21083, 21119, 21351, 21375, 21607, 21631, 21863, 21887, 22143, 22375, 22383, 22619, 22631, 22639, 23151, 23423, 23655, 23679, 23911, 24167, 24191, 24411, 24447, 36699, 36711, 36975, 37503, 37991, 38015, 38247, 38527, 38759, 38767, 39003, 39323, 39807, 40047, 40063, 40091, 40295, 40319, 40347, 40575, 40795, 40807, 53083, 53095, 53103, 53851, 54119, 54143, 54363, 54383, 54399, 54631, 54655, 54887, 54911, 55143, 55151, 55167, 55387, 55399, 55655, 55935, 56423, 56447, 56679, 56731, 56959, 57191]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

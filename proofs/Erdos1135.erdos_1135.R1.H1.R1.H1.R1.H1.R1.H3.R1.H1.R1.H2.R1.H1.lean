import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/157734
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h _
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

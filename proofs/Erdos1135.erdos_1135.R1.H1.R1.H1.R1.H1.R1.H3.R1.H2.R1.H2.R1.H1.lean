import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/157735
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h _
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

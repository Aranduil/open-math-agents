import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158594
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [106975, 106991, 107007, 107239, 107247, 107263, 107487, 107503, 107519, 107759, 107771, 107999, 108031, 108271, 108287, 108539, 108543, 108775, 108783, 108795, 108799, 109023, 109031, 109055, 109287, 109295, 109307, 109551, 109567, 109799, 109807, 109819, 109823, 110063, 110079, 110311, 110319, 110335, 123119, 123131, 123359, 123367, 123391, 123623, 123631, 123643, 123647, 123871, 123903, 124143, 124155, 124159, 124383, 124415, 124647, 124655, 124671, 124923, 124927, 125167, 125407, 125423, 125439, 125671, 125691, 125695, 125935, 125951, 126183, 126191, 126203, 126207, 126463, 126695, 126703, 126719]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 131072)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

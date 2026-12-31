import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158263
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [125823, 126043, 126055, 126079, 126311, 126575, 126591, 139367, 139375, 139391, 139675, 139903, 140135, 140379, 140927, 141159, 141167, 141403, 141423, 141439, 141671, 141723, 141915, 141951, 142183, 142207, 142427, 142439, 142447, 142463, 142491, 142695, 142975, 155739, 155759, 156007, 156059, 156287, 156507, 156519, 156799, 156827, 157031, 157055, 157287, 157311, 157543, 157551, 157567, 157787, 157799, 157807, 157823, 158055, 158299, 158319, 158335, 158567, 158575, 158591, 158823, 158847, 159079, 159343, 159359, 172123, 172143, 172159, 172391, 172443, 172671, 172903, 173159, 173183, 173439, 173659, 173671, 173695, 173927, 173935, 173951, 174171, 174191, 174207, 174439, 174491, 174719, 174951, 174975, 175195, 175207, 175231, 175259, 175463, 175743, 188507, 188527, 188543, 188571, 188775, 189055, 189287, 189311, 189823, 190043, 190079, 190299, 190311, 190575, 190823, 190875, 191067, 191103, 191335, 191359]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

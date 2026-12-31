import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [140539, 140543, 140799, 141039, 141055, 141307, 141311, 141543, 141551, 141563, 141567, 141791, 141823, 142055, 142063, 142075, 142079, 142335, 142567, 142575, 142587, 142591, 142831, 142847, 143087, 143103, 155899, 156127, 156135, 156143, 156159, 156391, 156399, 156411, 156415, 156639, 156911, 156927, 157151, 157167, 157183, 157695, 157927, 157935, 157951, 158175, 158207, 158439, 158447, 158459, 158463, 158703, 158719, 158959, 158971, 159215, 159463, 159471, 159487, 172283, 172511, 172527, 172543, 172775, 172783, 172799, 173023, 173039, 173055, 173307, 173535, 173567, 173807, 173823, 174075, 174079, 174311, 174331, 174335, 174559, 174567, 174591, 174823, 174831, 174843, 175087, 175103, 175343, 175355, 175359, 175599, 175615, 175855, 175871, 188667, 188895, 188903, 188927, 189159, 189167, 189179, 189183, 189407, 189439, 189679, 189691, 189695, 189919, 189951, 190183, 190207, 190459, 190463, 190703, 190943, 190975, 191207, 191227, 191231, 191471, 191487, 191719, 191727, 191739, 191743, 191999, 192231, 192239, 192255, 205051, 205287, 205295, 205311, 205543, 205551, 205563]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

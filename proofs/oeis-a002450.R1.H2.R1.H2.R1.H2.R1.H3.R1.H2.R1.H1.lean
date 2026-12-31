import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002450.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [122495, 122727, 135003, 135015, 135023, 135279, 135771, 135791, 136283, 136551, 136575, 136807, 136831, 137063, 137071, 137087, 137343, 137599, 137839, 138351, 138367, 138395, 138599, 138651, 138879, 139099, 139111, 151387, 151399, 151407, 152155, 152191, 152423, 152447, 152679, 152703, 152935, 152959, 153215, 153447, 153455, 153691, 153703, 153711, 154223, 154495, 154727, 154751, 154983, 155263, 155495, 167771, 167783, 168047, 168575, 168831, 169051, 169063, 169087, 169319, 169575, 169599, 169831, 169839, 169855, 170075, 170087, 170855, 170879, 171119, 171135, 171163, 171367, 171391, 171647, 171867, 171879, 184155, 184167, 184175, 184431, 184923, 185215, 185435, 185455, 185471, 185727, 185959, 186215, 186223, 186239, 186459, 186471, 186727, 186983, 186991, 187007, 187503, 187547, 187751, 187803, 188031, 188263]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158262
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [73819, 73831, 73839, 73855, 74139, 74367, 74599, 74843, 74879, 75111, 75367, 75391, 75623, 75631, 75647, 75867, 75879, 75887, 75903, 76135, 76187, 76379, 76415, 76647, 76671, 76891, 76903, 76911, 76927, 76955, 77159, 77439, 90203, 90223, 90523, 90715, 90751, 90971, 90983, 91291, 91495, 91739, 91775, 92007, 92015, 92251, 92263, 92271, 92287, 92519, 92571, 92763, 92783, 92799, 93031, 93039, 93055, 93287, 93311, 93339, 93543, 93807, 93823, 106587, 106607, 106623, 106855, 106907, 107135, 107367, 107623, 107647, 107903, 108135, 108159, 108391, 108399, 108415, 108635, 108655, 108671, 108903, 108955, 109183, 109415, 109439, 109659, 109671, 109695, 109723, 109927, 110191, 110207, 122971, 122991, 123007, 123239, 123519, 123751, 123775, 124263, 124287, 124507, 124543, 124763, 124775, 125019, 125031, 125039, 125055, 125287, 125339, 125531, 125567, 125799]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

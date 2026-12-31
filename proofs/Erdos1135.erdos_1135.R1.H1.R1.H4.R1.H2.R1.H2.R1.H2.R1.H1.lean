import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [57343, 69631, 69883, 70111, 70119, 70127, 70143, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71931, 71935, 72159, 72191, 72423, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727, 86015, 86255, 86267, 86271, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303, 88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855, 90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103423, 103655, 103663, 103679, 104167, 104191, 104443, 104687, 104699, 104703, 104927, 104943, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 106235, 106239, 106495, 118783, 119023, 119035, 119263, 119279, 119295, 119535, 119551, 119807, 120047, 120063, 120551, 120575, 120799, 120831, 121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122111, 122335, 122351, 122367, 122619, 122623, 122879, 135167, 135419, 135423]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

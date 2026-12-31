import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [4255, 4263, 4303, 4511, 4763, 4767, 5055, 5279, 5535, 5567, 5791, 6303, 6311, 6351, 6591, 6811, 6823, 6863, 7327, 7335, 7359, 7583, 7615, 7839, 7887, 8127, 8351, 20639, 20647, 20703, 20895, 21147, 21159, 21183, 21199, 21439, 21663, 21671, 21919, 21951, 21967, 22175, 22223, 22439, 22463, 22687, 22735, 22975, 23195, 23207, 23247, 23487, 23719, 23967, 23999, 24219, 24223, 24255, 24271, 24511, 24735, 37023, 37031, 37071, 37087, 37279, 37531, 37535, 37543, 37567, 37583, 37823, 38055, 38111, 38303, 38335, 38351, 38559, 38591, 38823, 39071, 39079, 39119, 39359, 39579, 39591, 39631, 39871, 40095, 40103, 40127, 40383, 40603, 40607, 40639, 40655, 40863, 40895, 41119, 53407, 53415, 53455, 53471, 53663, 53915, 53927, 53951, 53967, 54207, 54431, 54463, 54687, 54719, 54735, 54943, 55455, 55743, 55975, 56015, 56255, 56479, 56487, 56735, 56767, 56987, 56991, 57023, 57039, 57247, 57279, 57503]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [69791, 69799, 69839, 70079, 70299, 70591, 70823, 71071, 71103, 71327, 71375, 71591, 71615, 71839, 71847, 71887, 71903, 72127, 72347, 72359, 72383, 72399, 72863, 72871, 72895, 73151, 73375, 73423, 73663, 73887, 86175, 86183, 86207, 86239, 86431, 86683, 86687, 86695, 86719, 86735, 86975, 87199, 87207, 87455, 87487, 87503, 87711, 87759, 87975, 87999, 88223, 88271, 88511, 88731, 88743, 88783, 89023, 89255, 89503, 89535, 89755, 89759, 89791, 89807, 90015, 90047, 90271, 102559, 102567, 102607, 102815, 103067, 103071, 103079, 103119, 103359, 103591, 103647, 103839, 103871, 103887, 104095, 104127, 104359, 104607, 104655, 104895, 105115, 105631, 105639, 105919, 106143, 106191, 106399, 106431, 106655, 118943, 118951, 119007, 119199, 119451, 119463, 119487, 119503, 119743, 120223, 120255, 120271, 120479, 120527, 120767, 120991, 120999, 121039, 121279, 121511, 121551, 121791, 122023, 122047, 122303, 122523, 122527, 122559, 122575, 122783, 122815, 123039, 135327, 135335]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

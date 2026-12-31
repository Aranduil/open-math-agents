import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158018
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [91, 103, 111, 127, 155, 359, 411, 603, 639, 859, 871, 895]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (301 < x ∧ x ≤ 602 ∧ x % 2 = 1)) = [359, 411] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hsmall h _
  rw [Nat.mod_eq_of_lt (by omega : n < 16384)] at h
  have hmem : n ∈ residues.filter (fun x => decide (301 < x ∧ x ≤ 602 ∧ x % 2 = 1)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true ⟨lo, hi, hsmall⟩⟩
  rw [checked] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨26, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩

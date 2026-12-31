import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/157794
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [8319, 8795, 9087, 9371, 9831, 10095, 10351, 10843, 11119, 11375, 11887]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi _ h _
  rw [Nat.mod_eq_of_lt (by omega : n < 16384)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

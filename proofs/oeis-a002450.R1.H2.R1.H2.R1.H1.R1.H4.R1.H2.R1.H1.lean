import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158021
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [2919, 2927, 2943, 3163, 3175, 3183, 3199, 3227, 3431, 3695, 3711]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h _
  rw [Nat.mod_eq_of_lt (by omega : n < 16384)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)

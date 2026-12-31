import OMAReductions.R_oeis_a137998_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a137998.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a137998.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a137998.R1.H2.R1.H2.R1.H2.R1.lean
-- Residues are the exponents themselves on this interval.
private def exponents : List ℕ :=
  [162, 164, 168, 172, 179, 185, 200, 210, 214, 225, 229, 243, 247, 250, 259, 262, 265, 268, 275, 299, 303, 304, 305, 310, 314, 318, 322]

private theorem remaining :
    exponents.filter (fun m => decide (302 < m)) = [303, 304, 305, 310, 314, 318, 322] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hn _
  rw [Nat.mod_eq_of_lt (by omega : n < 625)] at hn
  have h : n ∈ exponents.filter (fun m => decide (302 < m)) :=
    List.mem_filter.mpr ⟨hn, decide_eq_true lo⟩
  rw [remaining] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩

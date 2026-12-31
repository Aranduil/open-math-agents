import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/737dbb61013e4eedc6f2bd99258342df6d2c98bf/reductions/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean
private def residues : List ℕ := [9936, 10206, 10422, 10692, 12042, 12852, 14256, 14796, 15066, 15444, 15714, 16686, 17226, 17874, 18144]

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu h
  have hm : n % 39366 ∈ residues.filter (fun x => decide (x ≤ 616)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true ((Nat.mod_le n 39366).trans hu)⟩
  have empty : residues.filter (fun x => decide (x ≤ 616)) = [] := by decide +kernel
  rw [empty] at hm
  exact False.elim (List.not_mem_nil hm)

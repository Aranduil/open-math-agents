import OMAReductions.R_opg_double_critical_graph_conjecture_R1_H3_R2_H2_R1

-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/153439
-- Credit: @sashaMSU for the simplified counting argument.
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro V _ G k hn hk hdc _ hcl hd hw
  obtain ⟨x⟩ := hdc.1.nonempty
  apply ((show k < k+4 by omega).trans_le (hd x)).not_ge
  apply hcl
  intro y hy z hz hyz
  by_contra h
  obtain ⟨t, hty, _, hyt, hzt⟩ :=
    (hw x y (mem_filter.mp hy).2).2 z hyz.symm (mem_filter.mp hz).2 h
  have sub : ({y,z,t} : Finset V) ⊆ univ.filter (fun w => ¬ G.Adj y w) := by
    simp [insert_subset_iff, h, hyt]
  have lb := card_le_card sub
  have eq := card_filter_add_card_filter_not (s := univ) (G.Adj y)
  rw [card_univ] at eq
  have := hd y
  simp [hyz,hty.symm,hzt.ne] at lb
  omega

import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @s618392
-- Same argument as the merged proof of the sibling band Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- (original Credit: @huurou). Here n ≤ 616 < 864, the smallest listed residue.

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn hMem
  -- nは法より小さく、候補リストのどの値よりも小さい
  rw [Nat.mod_eq_of_lt (show n < 39366 by omega)] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  exfalso
  omega

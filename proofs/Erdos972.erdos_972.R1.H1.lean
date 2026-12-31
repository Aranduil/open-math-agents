import OMAReductions.R_Erdos972_erdos_972_R1

-- Credit: @s618392
theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1.H1 := by
  intro h α a i
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  obtain ⟨p, n, q, r, s, l, u⟩ := h α a (fun x y b e => i ⟨x / y, by
    push_cast; rw [div_eq_iff (by norm_cast; omega)]; exact e.symm⟩) (N + 1)
  have := hN ⟨q, by rwa [(Nat.floor_eq_iff (by positivity)).2 ⟨l, u⟩]⟩
  omega

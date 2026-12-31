import OMAStatements.S_mse_2271294

open OMA.S_mse_2271294

private theorem snocCost {V : Type} (D : V → V → ℝ) (x y z : V) (xs : List V) :
    cost D z x (xs ++ [y]) = cost D y x xs + D y z := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, cost, ih]
    ring

private theorem reverseCost {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a)
    (x y : V) (xs : List V) :
    cost D y x xs.reverse = cost D x y xs := by
  induction xs generalizing x y with
  | nil => exact hs x y
  | cons a as ih =>
    simp only [List.reverse_cons, snocCost, ih, cost]
    rw [hs a y, add_comm]

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨l, m, rfl⟩ := List.append_of_mem h
    refine ⟨_, List.reverse_perm _, ⟨c.reverse, m.reverse, l.reverse, ?_⟩, reverseCost D hs _ _ _⟩
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  · rcases List.mem_cons.mp h with he | hc
    · exact (hne he.symm).elim
    · obtain ⟨l, m, rfl⟩ := List.append_of_mem hc
      exact ⟨_, List.Perm.refl _, ⟨a, l, m, rfl⟩, rfl⟩
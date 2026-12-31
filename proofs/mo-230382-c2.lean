import OMAStatements.S_mo_230382_c2

-- Credit: @yhay81
-- Source: https://mathoverflow.net/questions/230382
-- Generalize the witness of receipt 189806 to every N = k + 1 with k ≥ 4999.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230382_c2.main) := by
  intro h
  suffices ∀ k : ℕ, 4999 ≤ k → False from this 4999 le_rfl
  intro k hk
  have hp : 1 ≤ k := by omega
  have hu : k ≤ k.choose k := by
    apply (h (k + 1) k (by omega) hp (Nat.lt_succ_self k)).2
    exact ⟨1, k, 1, le_rfl, hp, Nat.add_comm .., hp, by simp [Nat.choose_symm hp]⟩
  rw [Nat.choose_self] at hu
  omega

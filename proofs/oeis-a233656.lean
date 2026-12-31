import OMAStatements.S_oeis_a233656

open OMA.S_oeis_a233656

-- Verify the cyclic transition table, then induct directly on the index.
theorem OMA.solution : type_of% @OMA.S_oeis_a233656.main := by
  refine ⟨?_, by decide⟩
  have next : ∀ i < 20, pattern.getD ((i + 1) % 20) 0 =
      (3 * pattern.getD i 0 - 2 * (i : ℤ)) % 10 := by decide
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a, ← Nat.mod_add_mod, next _ (by omega)]
    omega

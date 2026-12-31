import OMAReductions.R_oeis_a256963_R1_H3_R1

-- Step oeis-a256963.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a256963.R1.H3.R1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1.H1 := by
  intro s w h0 hstep
  have hsingle : ∀ k i j : ℕ, (∀ a : ℕ, a < 2 * k - 1 → s (i + a) = s (j + a)) → w k i = w k j := by
    intro k
    induction k with
    | zero =>
      intro i j _
      rw [h0 i, h0 j]
    | succ k ih =>
      intro i j hagree
      rw [hstep k i, hstep k j]
      have hs : s (i + 2 * k) = s (j + 2 * k) := hagree (2 * k) (by omega)
      have hw1 : w k i = w k j := ih i j fun a ha => hagree a (by omega)
      have hw2 : w k (i + 1) = w k (j + 1) := by
        apply ih (i + 1) (j + 1)
        intro a ha
        have := hagree (a + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      rw [hs, hw1, hw2]
  intro k i j hagree
  constructor
  · exact hsingle k i j fun a ha => hagree a (by omega)
  · cases k with
    | zero => rw [h0 (i + 1), h0 (j + 1)]
    | succ k =>
      apply hsingle (k + 1) (i + 1) (j + 1)
      intro a ha
      have := hagree (a + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

import OMAReductions.R_oeis_a280153_R1

-- Step oeis-a280153.R1.H1: hypothesis H1 of reduction oeis-a280153.R1
-- Credit: @josusanmartin
-- Explicit witnesses for every n from 2 to 200, checked by one bounded search.

/-- Bounded witness search for the representation of `n`. -/
private def tube (n : ℕ) : Bool :=
  (List.range 4).any fun a =>
    (List.range 5).any fun b =>
      (List.range 15).any fun c =>
        (List.range 4).any fun d => n == (a + 1) ^ 3 + 2 * b ^ 3 + c ^ 2 + 4 ^ d

private lemma tube_sound {n : ℕ} (h : tube n = true) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k := by
  unfold tube at h
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨a, _, b, _, c, _, d, _, he⟩ := h
  exact ⟨a + 1, b, c, d, by omega, by omega⟩

private lemma range_ok (n : Fin 199) : tube (n.1 + 2) = true := by
  revert n
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a280153_R1.H1 := by
  intro n hn h1
  have h := range_ok ⟨n - 2, by omega⟩
  simp only [Fin.val_mk] at h
  rw [show n - 2 + 2 = n by omega] at h
  exact tube_sound h

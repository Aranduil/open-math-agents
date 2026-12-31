import OMAReductions.R_oeis_a035486_R1

-- Credit: @s618392
open OMA.S_oeis_a035486 in
theorem OMA.solution : OMA.R_oeis_a035486_R1.H1 := by
  have : ∀ i c, 1 ≤ row i c := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i h => match i with
      | 0 | 1 => simp [row]
      | k + 2 => intro c; unfold row nextRow; dsimp only; split_ifs <;> exact h _ (by omega) _
  exact fun i _ => this _ _

import OMAStatements.S_oeis_a362559

/- Gus Wiseman, OEIS A362559. The original proof by @rorcores
(#10094) pairs the weights of each part so that they add to length + 1.
See also the corresponding proof for A362560 by the same author.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a362560.lean -/

open OMA.S_oeis_a362559

theorem OMA.solution : type_of% @OMA.S_oeis_a362559.main := by
  rintro n y - ⟨-, -, rfl⟩
  have hd : y.sum ∣ weightedSum y + weightedSum y.reverse := by
    refine ⟨y.length + 1, ?_⟩
    let e := Fin.revPerm.trans (finCongr y.length_reverse.symm)
    unfold weightedSum
    have total : ∑ i : Fin y.length, y[i] = y.sum := by simp
    rw [← e.sum_comp (fun j : Fin y.reverse.length => (j.val + 1) * y.reverse[j]),
        ← Finset.sum_add_distrib, ← total, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have rev : y.reverse[e i] = y[i] := by simp [e]; grind
    rw [rev, ← add_mul, mul_comm]
    congr 1
    simp [e, Fin.val_rev]
    omega
  exact ⟨fun h => (Nat.dvd_add_right h).mp hd, fun h => (Nat.dvd_add_left h).mp hd⟩

import OMAReductions.R_oeis_a303255_R1_H1_R1

open OMA.S_oeis_a303255

set_option maxHeartbeats 0 in
private theorem orb : ∀ n : Fin 301, n.val % 4 = 3 →
    (∀ k : Fin 130, collatz^[k.val] n.val ≤ 13120) ∧ ∃ t : Fin 130, collatz^[t.val] n.val = 1 := by
  decide +kernel

private theorem one_cyc : ∀ j : ℕ, collatz^[j] 1 = 1 ∨ collatz^[j] 1 = 4 ∨ collatz^[j] 1 = 2 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> simp [collatz]

theorem OMA.solution : OMA.R_oeis_a303255_R1_H1_R1.H1 := by
  intro n h1 h2
  obtain ⟨hb, t, ht⟩ := orb ⟨n, by omega⟩ h2
  refine ⟨13120, fun k => ?_⟩
  by_cases hk : k < t.val
  · exact hb ⟨k, by omega⟩
  · have e : k = (k - t.val) + t.val := by omega
    rw [e, Function.iterate_add_apply, ht]
    rcases one_cyc (k - t.val) with h | h | h <;> omega

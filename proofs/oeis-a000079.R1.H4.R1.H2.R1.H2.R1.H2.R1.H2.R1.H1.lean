import OMAReductions.R_oeis_a000079_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a000079.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000079.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://lefttosolve.com/r/192939#proofs/oeis-a002450.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.lean (@huurou)

open OMA.S_oeis_a000079

-- 初期値を下回った時点で反復を打ち切る。
private def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | k + 1, x => if x < n then true else drops n k (hailstoneStep x)

private theorem drops_sound (n k x : ℕ) (h : drops n k x = true) :
    ∃ t ≤ k, hailstoneStep^[t] x < n := by
  induction k generalizing x with
  | zero =>
    simp only [drops, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    by_cases hx : x < n
    · exact ⟨0, Nat.zero_le _, hx⟩
    · rw [drops, if_neg hx] at h
      obtain ⟨t, ht, hdrop⟩ := ih (hailstoneStep x) h
      exact ⟨t + 1, Nat.succ_le_succ ht, hdrop⟩

-- 剰余の条件を課さず、605から1208までの全604個を判定する。
set_option maxRecDepth 4096 in
private theorem check_interval : ∀ i : Fin 604, drops (605 + i.val) 132 (605 + i.val) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000079_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  have h := check_interval ⟨n - 605, by omega⟩
  change drops (605 + (n - 605)) 132 (605 + (n - 605)) = true at h
  rw [show 605 + (n - 605) = n by omega] at h
  obtain ⟨t, _, ht⟩ := drops_sound n 132 n h
  exact ⟨t, ht⟩

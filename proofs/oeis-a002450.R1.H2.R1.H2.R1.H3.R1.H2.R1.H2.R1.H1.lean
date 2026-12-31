import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 → n % 16384 ∈ ([8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087, 9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087, 10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879, 11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903] : List ℕ) →     ∃ t : ℕ, collatz^[t] n < n

open OMA.S_oeis_a002450

-- 初期値を下回った時点で反復を打ち切る。
private def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | k + 1, x => if x < n then true else drops n k (collatz x)

private theorem drops_sound (n k x : ℕ) (h : drops n k x = true) :
    ∃ t ≤ k, collatz^[t] x < n := by
  induction k generalizing x with
  | zero =>
    simp only [drops, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    by_cases hx : x < n
    · exact ⟨0, Nat.zero_le _, hx⟩
    · rw [drops, if_neg hx] at h
      obtain ⟨t, ht, hdrop⟩ := ih (collatz x) h
      exact ⟨t + 1, Nat.succ_le_succ ht, hdrop⟩

-- 剰余や奇偶に関係なく、603から1204までは132回以内に降下する。
set_option maxRecDepth 4096 in
private theorem check_interval : ∀ i : Fin 602, drops (603 + i.val) 132 (603 + i.val) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  have h := check_interval ⟨n - 603, by omega⟩
  change drops (603 + (n - 603)) 132 (603 + (n - 603)) = true at h
  rw [show 603 + (n - 603) = n by omega] at h
  obtain ⟨t, _, ht⟩ := drops_sound n 132 n h
  exact ⟨t, ht⟩

import OMAStatements.S_oeis_a080239

-- Credit: @YevhenDiachenko0 (original proof), @hb6026-blip (product shift).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1766c459142ecfafaaf2ca916ca61a74f65544d1/proofs/oeis-a080239.lean
-- Gary Detlefs's formula, OEIS A080239. Moving both Fibonacci indices
-- forward by two adds F(n+4) to the product in every residue class.
open Nat Finset OMA.S_oeis_a080239

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a080239.main := by
  intro n hn
  clear hn
  suffices a n + (if n%4=3 then 1 else 0) = fib (p n) * fib (p n-q n) by
    rw [← this, Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases b : n < 4
    · interval_cases n <;> decide
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n-4, by omega⟩
    have s : a (n+4) = a n + fib (n+4) := by
      unfold a
      rw [show (n+4)/4 = n/4+1 by omega, sum_range_succ']
      congr 1
      apply sum_congr rfl
      intros
      congr 1
      omega
    have e : p n+1+(p n-q n)+1 = n+4 ∧ q n ≤ p n := by
      have h : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
      rcases h with h|h|h|h <;> simp [q,h,p] <;> omega
    have r : (n+4)%4 = n%4 := by omega
    rw [s, add_right_comm, r, ih n (by omega),
      show p (n+4) = p n + 2 by unfold p; omega,
      show q (n+4) = q n by unfold q; rw [r],
      show p n+2-q n = p n-q n+2 by omega, ← e.1, fib_add]
    simp only [add_assoc, reduceAdd, fib_add_two]
    ring

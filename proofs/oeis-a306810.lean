import OMAStatements.S_oeis_a306810
-- Credit: @caa1982 (related positive transform A306809)
-- Source: https://oeis.org/A306809
import Mathlib
open Finset OMA.S_oeis_a306810

-- Successive forward differences preserve the second step-three difference
-- identity away from the exceptional initial term of the continued fraction.
private def D (j n : ℕ) : ℤ := (fwdDiff 1)^[n] (fun k => (b k : ℤ)) j

private lemma shift (j n : ℕ) : D (j+1) n = D j (n+1) + D j n := by
  simp [D, Function.iterate_succ_apply', fwdDiff]

private lemma step (n k : ℕ) : D (k+7) n - 2 * D (k+4) n + D (k+1) n = 0 := by
  induction n generalizing k with
  | zero => simp [D, b]; split_ifs <;> omega
  | succ n ih =>
    have h := ih (k+1)
    simp only [D, Function.iterate_succ_apply', fwdDiff] at *
    linear_combination h - ih k

theorem OMA.solution : type_of% @OMA.S_oeis_a306810.main := by
  have ha (n : ℕ) : a n = D 0 n := by
    simp [a, D, fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
    norm_num
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ n from hn)
  have h := step m 0
  simp only [shift, ha, Nat.reduceSubDiff, Nat.zero_add] at h ⊢
  linear_combination h

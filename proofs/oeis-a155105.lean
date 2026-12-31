import OMAStatements.S_oeis_a155105
import Mathlib

open Finset
open OMA.S_oeis_a155105

theorem L (n : ℕ) : B n 3 = (if n = 3 then 1 else 0) - if 3 ≤ n / 2 then T n (n / 2) * B (n / 2) 3 else 0 := by
  rw [B, sum_fin_eq_sum_range, sum_eq_single (n / 2)] <;> grind [T]

theorem N (n) (p : B n 3 ≠ 0) : ∃ j, 3 * 2 ^ j = n := by
  by_contra! q
  obtain ⟨j, e⟩ := N (n / 2) (by grind [L, q 0])
  grind [L, T, q (j + 1)]
decreasing_by grind [L]

theorem OMA.solution : type_of% @OMA.S_oeis_a155105.main := by
  have M j : B (3 * 2 ^ j) 3 = ∏ k ∈ Icc 1 j, (1 + 3 * 2 ^ (k - 1)) := by
    induction j with
    | zero => simp [L]
    | succ j h =>
      rw [L, show 3 * 2 ^ (j + 1) / 2 = 3 * 2 ^ j by grind, prod_Icc_succ_top (by simp), ← h]
      grind [T, Nat.two_pow_pos j]
  have h n : a n = ∏ k ∈ Icc 1 (n - 1), (1 + 3 * 2 ^ (k - 1)) := by
    have f : StrictMono fun j => 3 * 2 ^ j := fun _ _ _ => by simp_all [Nat.pow_lt_pow_iff_right]
    have p j : 0 < B (3 * 2 ^ j) 3 := by rw [M]; positivity
    rw [a, ← Nat.nth_comp_of_strictMono f (fun n h => N n h.ne') fun h => (Set.infinite_of_injective_forall_mem f.injective p h).elim, M]
    simp [p]
  refine ⟨⟨by simp [h], by rintro (_ | _ | m) <;> simp [h, prod_Icc_succ_top]⟩, by simp [h]⟩

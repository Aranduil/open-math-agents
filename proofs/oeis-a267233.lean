import OMAStatements.S_oeis_a267233
import Mathlib

open Finset PowerSeries
open OMA.S_oeis_a267233

theorem OMA.solution : type_of% @OMA.S_oeis_a267233.main := by
  have h n : count n = n ^ 4 + 17 / 6 * n ^ 3 + 2 * n ^ 2 + 1 / 6 * n := by
    have k (m : ℕ) : ∑ b ∈ range m, ((b : ℚ) ^ 2 + n * (b + n * (n + 1))) = m * (m - 1) * (2 * m - 1) / 6 + n * (m * (m - 1) / 2 + m * n * (n + 1) : ℚ) := by
      induction m <;> simp_all [sum_range_succ]
      grind
    trans ∑ b ∈ range (n + 1), ((b : ℚ) ^ 2 + n * (b + n * (n + 1)))
    · apply sum_congr rfl
      intro b h
      have e : {d ∈ range (n + 1) | d < b} = range b := by grind
      have t (f g : ℚ) : ∑ a ∈ range (n + 1), (if b = a then f else g) = f + n * g := by
        simp_all [sum_ite, filter_eq, filter_ne]
      rw [← t]
      congr! 1 with a
      rcases em (b = a) with rfl | p
      · simp [allowed, ite_and, ← sum_filter, e]
        ring
      rw [if_neg p, ← t]
      congr! 1 with c
      rcases em (b = c) with rfl | q <;> simp [allowed, Ne.symm p, *]
    simp [k]
    ring
  refine ⟨h, by grind [terms], ?_⟩
  rw [mul_comm]
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C] <;> grind [terms]

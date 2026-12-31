import OMAStatements.S_mse_3089560
import Mathlib

namespace P11j0W3089560
open OMA.S_mse_3089560


theorem mainP : ∀ (n : ℕ),
    (∀ i ≤ n, label n i ≤ n) ∧
    (∀ i j, i ≤ n → j ≤ n → label n i = label n j → i = j) ∧
    (∀ v ≤ n, ∃ i ≤ n, label n i = v) ∧
    (∀ i < n,
      ((label n (i+1) : ℤ) - label n i).natAbs = n-i) := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; unfold label; split_ifs <;> omega
  · intro i j hi hj h; unfold label at h; split_ifs at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · exact ⟨2 * v, h, by unfold label; split_ifs <;> omega⟩
    · exact ⟨2 * (n - v) + 1, by omega, by unfold label; split_ifs <;> omega⟩
  · intro i hi
    rcases Nat.even_or_odd i with ⟨b, hb⟩ | ⟨b, hb⟩
    · have e1 : label n i = b := by unfold label; split_ifs <;> omega
      have e2 : label n (i + 1) = n - b := by unfold label; split_ifs <;> omega
      rw [e1, e2]
      have : ((n - b : ℕ) : ℤ) - (b : ℤ) = ((n - i : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_natCast]
    · have e1 : label n i = n - b := by unfold label; split_ifs <;> omega
      have e2 : label n (i + 1) = b + 1 := by unfold label; split_ifs <;> omega
      rw [e1, e2]
      have : ((b + 1 : ℕ) : ℤ) - ((n - b : ℕ) : ℤ) = -((n - i : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]

end P11j0W3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := P11j0W3089560.mainP

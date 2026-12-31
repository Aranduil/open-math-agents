import OMAReductions.R_Erdos287_erdos_287_R2_H3_R1
import Mathlib

/-! Sub-split of `Erdos287.erdos_287.R2.H3.R1.H1`: explicit witnesses for `38 ≤ m ≤ 1000`, open tail above. -/

namespace OMA.R_Erdos287_erdos_287_R2_H3_R1_H1_R1

private theorem block_38 (m : ℕ) (hlo : 38 ≤ m) (hhi : m ≤ 62) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_63 (m : ℕ) (hlo : 63 ≤ m) (hhi : m ≤ 87) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_88 (m : ℕ) (hlo : 88 ≤ m) (hhi : m ≤ 112) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨46, by norm_num, by norm_num, ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_113 (m : ℕ) (hlo : 113 ≤ m) (hhi : m ≤ 137) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨58, by norm_num, by norm_num, ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨61, by norm_num, by norm_num, ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_138 (m : ℕ) (hlo : 138 ≤ m) (hhi : m ≤ 162) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨73, by norm_num, by norm_num, ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_163 (m : ℕ) (hlo : 163 ≤ m) (hhi : m ≤ 187) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨82, by norm_num, by norm_num, ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_188 (m : ℕ) (hlo : 188 ≤ m) (hhi : m ≤ 212) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨106, by norm_num, by norm_num, ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_213 (m : ℕ) (hlo : 213 ≤ m) (hhi : m ≤ 237) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_238 (m : ℕ) (hlo : 238 ≤ m) (hhi : m ≤ 262) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_263 (m : ℕ) (hlo : 263 ≤ m) (hhi : m ≤ 287) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_288 (m : ℕ) (hlo : 288 ≤ m) (hhi : m ≤ 312) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_313 (m : ℕ) (hlo : 313 ≤ m) (hhi : m ≤ 337) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨157, by norm_num, by norm_num, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨166, by norm_num, by norm_num, ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_338 (m : ℕ) (hlo : 338 ≤ m) (hhi : m ≤ 362) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨178, by norm_num, by norm_num, ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_363 (m : ℕ) (hlo : 363 ≤ m) (hhi : m ≤ 387) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨193, by norm_num, by norm_num, ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_388 (m : ℕ) (hlo : 388 ≤ m) (hhi : m ≤ 412) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_413 (m : ℕ) (hlo : 413 ≤ m) (hhi : m ≤ 437) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_438 (m : ℕ) (hlo : 438 ≤ m) (hhi : m ≤ 462) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨226, by norm_num, by norm_num, ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_463 (m : ℕ) (hlo : 463 ≤ m) (hhi : m ≤ 487) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_488 (m : ℕ) (hlo : 488 ≤ m) (hhi : m ≤ 512) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_513 (m : ℕ) (hlo : 513 ≤ m) (hhi : m ≤ 537) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨262, by norm_num, by norm_num, ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_538 (m : ℕ) (hlo : 538 ≤ m) (hhi : m ≤ 562) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨277, by norm_num, by norm_num, ⟨277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_563 (m : ℕ) (hlo : 563 ≤ m) (hhi : m ≤ 587) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_588 (m : ℕ) (hlo : 588 ≤ m) (hhi : m ≤ 612) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_613 (m : ℕ) (hlo : 613 ≤ m) (hhi : m ≤ 637) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨313, by norm_num, by norm_num, ⟨313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_638 (m : ℕ) (hlo : 638 ≤ m) (hhi : m ≤ 662) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_663 (m : ℕ) (hlo : 663 ≤ m) (hhi : m ≤ 687) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_688 (m : ℕ) (hlo : 688 ≤ m) (hhi : m ≤ 712) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨346, by norm_num, by norm_num, ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_713 (m : ℕ) (hlo : 713 ≤ m) (hhi : m ≤ 737) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨358, by norm_num, by norm_num, ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_738 (m : ℕ) (hlo : 738 ≤ m) (hhi : m ≤ 762) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_763 (m : ℕ) (hlo : 763 ≤ m) (hhi : m ≤ 787) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨382, by norm_num, by norm_num, ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_788 (m : ℕ) (hlo : 788 ≤ m) (hhi : m ≤ 812) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨397, by norm_num, by norm_num, ⟨397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_813 (m : ℕ) (hlo : 813 ≤ m) (hhi : m ≤ 837) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_838 (m : ℕ) (hlo : 838 ≤ m) (hhi : m ≤ 862) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨421, by norm_num, by norm_num, ⟨421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_863 (m : ℕ) (hlo : 863 ≤ m) (hhi : m ≤ 887) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_888 (m : ℕ) (hlo : 888 ≤ m) (hhi : m ≤ 912) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_913 (m : ℕ) (hlo : 913 ≤ m) (hhi : m ≤ 937) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨457, by norm_num, by norm_num, ⟨457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨466, by norm_num, by norm_num, ⟨233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_938 (m : ℕ) (hlo : 938 ≤ m) (hhi : m ≤ 962) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨478, by norm_num, by norm_num, ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_963 (m : ℕ) (hlo : 963 ≤ m) (hhi : m ≤ 987) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem block_988 (m : ℕ) (hlo : 988 ≤ m) (hhi : m ≤ 1000) :
    ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1)) := by
  interval_cases m
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · exact ⟨502, by norm_num, by norm_num, ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

def H1 : Prop :=
  ∀ m : ℕ, 38 ≤ m → m ≤ 1000 → ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1))

def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
      (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1))

theorem H1_holds : H1 := by
  intro m hlo hhi
  rcases Nat.lt_or_ge m 63 with g62 | g62
  · exact block_38 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 88 with g87 | g87
  · exact block_63 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 113 with g112 | g112
  · exact block_88 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 138 with g137 | g137
  · exact block_113 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 163 with g162 | g162
  · exact block_138 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 188 with g187 | g187
  · exact block_163 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 213 with g212 | g212
  · exact block_188 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 238 with g237 | g237
  · exact block_213 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 263 with g262 | g262
  · exact block_238 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 288 with g287 | g287
  · exact block_263 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 313 with g312 | g312
  · exact block_288 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 338 with g337 | g337
  · exact block_313 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 363 with g362 | g362
  · exact block_338 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 388 with g387 | g387
  · exact block_363 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 413 with g412 | g412
  · exact block_388 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 438 with g437 | g437
  · exact block_413 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 463 with g462 | g462
  · exact block_438 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 488 with g487 | g487
  · exact block_463 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 513 with g512 | g512
  · exact block_488 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 538 with g537 | g537
  · exact block_513 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 563 with g562 | g562
  · exact block_538 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 588 with g587 | g587
  · exact block_563 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 613 with g612 | g612
  · exact block_588 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 638 with g637 | g637
  · exact block_613 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 663 with g662 | g662
  · exact block_638 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 688 with g687 | g687
  · exact block_663 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 713 with g712 | g712
  · exact block_688 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 738 with g737 | g737
  · exact block_713 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 763 with g762 | g762
  · exact block_738 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 788 with g787 | g787
  · exact block_763 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 813 with g812 | g812
  · exact block_788 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 838 with g837 | g837
  · exact block_813 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 863 with g862 | g862
  · exact block_838 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 888 with g887 | g887
  · exact block_863 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 913 with g912 | g912
  · exact block_888 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 938 with g937 | g937
  · exact block_913 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 963 with g962 | g962
  · exact block_938 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 988 with g987 | g987
  · exact block_963 m (by omega) (by omega)
  exact block_988 m (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R2_H3_R1.H1 := by
  intro hA hB m hlo
  by_cases hle : m ≤ 1000
  · exact hA m hlo hle
  · exact hB m (by omega)

end OMA.R_Erdos287_erdos_287_R2_H3_R1_H1_R1

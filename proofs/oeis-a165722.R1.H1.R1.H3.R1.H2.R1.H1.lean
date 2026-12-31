import OMAReductions.R_oeis_a165722_R1_H1_R1_H3_R1_H2_R1

-- Problem: oeis-a165722.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade for the split at 4400, @thread3d for the block division.
-- Uses: the digit recurrence from the original R1, with the low digit evaluator
-- of @StarrySky123123 as motivation for the three-at-a-time algorithm.
-- Source: https://lefttosolve.com/r/165166
-- Source: https://oeis.org/A165722
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/299535
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fffe4a2fe3ba422cc0ffe1d12f486e643837fffd/reductions/oeis-a165722.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06cdb64cc40b753e4133de9476529341c8f44b2e/proofs/oeis-a165722.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)

namespace MidDigits165722
open OMA.R_oeis_a165722_R1

-- Sum one three-digit group at a time, padding with leading zeros.
private def groups : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => x % 10 + (x / 10 % 10 + (x / 100 % 10 + groups d (x / 1000)))

private theorem groups_eq (d x : ℕ) (h : x < 10 ^ (3 * d)) :
    groups d x = (Nat.digits 10 x).sum := by
  induction d generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at h
    have hz : x = 0 := by omega
    simp [hz, groups]
  | succ d ih =>
    rw [Nat.mul_succ, Nat.pow_add] at h
    have hd : x / 1000 < 10 ^ (3 * d) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr h
    rw [groups, step x, step (x / 10), step (x / 10 / 10),
      show x / 10 / 10 = x / 100 by omega, show x / 100 / 10 = x / 1000 by omega,
      ih _ hd]

private def total (k : ℕ) :=
  groups ((k + 9) / 10) ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))

private theorem total_eq (k : ℕ) :
    total k = (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum := by
  apply groups_eq
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ (3 * k / 10))).mpr
  rw [← Nat.pow_add]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2201 :
    ∀ q : Fin 100, total (q.val + 2201) + 89 ≤ 3 * (q.val + 2201) - 3 * (q.val + 2201) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2301 :
    ∀ q : Fin 100, total (q.val + 2301) + 89 ≤ 3 * (q.val + 2301) - 3 * (q.val + 2301) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2401 :
    ∀ q : Fin 100, total (q.val + 2401) + 89 ≤ 3 * (q.val + 2401) - 3 * (q.val + 2401) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2501 :
    ∀ q : Fin 100, total (q.val + 2501) + 89 ≤ 3 * (q.val + 2501) - 3 * (q.val + 2501) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2601 :
    ∀ q : Fin 100, total (q.val + 2601) + 89 ≤ 3 * (q.val + 2601) - 3 * (q.val + 2601) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2701 :
    ∀ q : Fin 100, total (q.val + 2701) + 89 ≤ 3 * (q.val + 2701) - 3 * (q.val + 2701) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2801 :
    ∀ q : Fin 100, total (q.val + 2801) + 89 ≤ 3 * (q.val + 2801) - 3 * (q.val + 2801) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check2901 :
    ∀ q : Fin 100, total (q.val + 2901) + 89 ≤ 3 * (q.val + 2901) - 3 * (q.val + 2901) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3001 :
    ∀ q : Fin 100, total (q.val + 3001) + 89 ≤ 3 * (q.val + 3001) - 3 * (q.val + 3001) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3101 :
    ∀ q : Fin 100, total (q.val + 3101) + 89 ≤ 3 * (q.val + 3101) - 3 * (q.val + 3101) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3201 :
    ∀ q : Fin 100, total (q.val + 3201) + 89 ≤ 3 * (q.val + 3201) - 3 * (q.val + 3201) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3301 :
    ∀ q : Fin 100, total (q.val + 3301) + 89 ≤ 3 * (q.val + 3301) - 3 * (q.val + 3301) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3401 :
    ∀ q : Fin 100, total (q.val + 3401) + 89 ≤ 3 * (q.val + 3401) - 3 * (q.val + 3401) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3501 :
    ∀ q : Fin 100, total (q.val + 3501) + 89 ≤ 3 * (q.val + 3501) - 3 * (q.val + 3501) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3601 :
    ∀ q : Fin 100, total (q.val + 3601) + 89 ≤ 3 * (q.val + 3601) - 3 * (q.val + 3601) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3701 :
    ∀ q : Fin 100, total (q.val + 3701) + 89 ≤ 3 * (q.val + 3701) - 3 * (q.val + 3701) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3801 :
    ∀ q : Fin 100, total (q.val + 3801) + 89 ≤ 3 * (q.val + 3801) - 3 * (q.val + 3801) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check3901 :
    ∀ q : Fin 100, total (q.val + 3901) + 89 ≤ 3 * (q.val + 3901) - 3 * (q.val + 3901) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check4001 :
    ∀ q : Fin 100, total (q.val + 4001) + 89 ≤ 3 * (q.val + 4001) - 3 * (q.val + 4001) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check4101 :
    ∀ q : Fin 100, total (q.val + 4101) + 89 ≤ 3 * (q.val + 4101) - 3 * (q.val + 4101) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check4201 :
    ∀ q : Fin 100, total (q.val + 4201) + 89 ≤ 3 * (q.val + 4201) - 3 * (q.val + 4201) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem check4301 :
    ∀ q : Fin 100, total (q.val + 4301) + 89 ≤ 3 * (q.val + 4301) - 3 * (q.val + 4301) / 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem attained : total 2314 + 89 = 3 * 2314 - 3 * 2314 / 2 := by decide +kernel

-- The best uniform additive improvement is exactly 89.
set_option maxHeartbeats 4000000 in
theorem sharp :
    (∀ k : ℕ, 2200 < k → k ≤ 4400 →
      (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum + 89 ≤
        3 * k - 3 * k / 2) ∧ total 2314 + 89 = 3 * 2314 - 3 * 2314 / 2 := by
  refine ⟨?_, attained⟩
  intro k hlo hhi
  rw [← total_eq]
  by_cases h3301 : k < 3301
  · by_cases h2701 : k < 2701
    · by_cases h2401 : k < 2401
      · by_cases h2301 : k < 2301
        · simpa only [Nat.sub_add_cancel (show 2201 ≤ k by omega)] using check2201 ⟨k - 2201, by omega⟩
        · simpa only [Nat.sub_add_cancel (show 2301 ≤ k by omega)] using check2301 ⟨k - 2301, by omega⟩
      · by_cases h2501 : k < 2501
        · simpa only [Nat.sub_add_cancel (show 2401 ≤ k by omega)] using check2401 ⟨k - 2401, by omega⟩
        · by_cases h2601 : k < 2601
          · simpa only [Nat.sub_add_cancel (show 2501 ≤ k by omega)] using check2501 ⟨k - 2501, by omega⟩
          · simpa only [Nat.sub_add_cancel (show 2601 ≤ k by omega)] using check2601 ⟨k - 2601, by omega⟩
    · by_cases h3001 : k < 3001
      · by_cases h2801 : k < 2801
        · simpa only [Nat.sub_add_cancel (show 2701 ≤ k by omega)] using check2701 ⟨k - 2701, by omega⟩
        · by_cases h2901 : k < 2901
          · simpa only [Nat.sub_add_cancel (show 2801 ≤ k by omega)] using check2801 ⟨k - 2801, by omega⟩
          · simpa only [Nat.sub_add_cancel (show 2901 ≤ k by omega)] using check2901 ⟨k - 2901, by omega⟩
      · by_cases h3101 : k < 3101
        · simpa only [Nat.sub_add_cancel (show 3001 ≤ k by omega)] using check3001 ⟨k - 3001, by omega⟩
        · by_cases h3201 : k < 3201
          · simpa only [Nat.sub_add_cancel (show 3101 ≤ k by omega)] using check3101 ⟨k - 3101, by omega⟩
          · simpa only [Nat.sub_add_cancel (show 3201 ≤ k by omega)] using check3201 ⟨k - 3201, by omega⟩
  · by_cases h3801 : k < 3801
    · by_cases h3501 : k < 3501
      · by_cases h3401 : k < 3401
        · simpa only [Nat.sub_add_cancel (show 3301 ≤ k by omega)] using check3301 ⟨k - 3301, by omega⟩
        · simpa only [Nat.sub_add_cancel (show 3401 ≤ k by omega)] using check3401 ⟨k - 3401, by omega⟩
      · by_cases h3601 : k < 3601
        · simpa only [Nat.sub_add_cancel (show 3501 ≤ k by omega)] using check3501 ⟨k - 3501, by omega⟩
        · by_cases h3701 : k < 3701
          · simpa only [Nat.sub_add_cancel (show 3601 ≤ k by omega)] using check3601 ⟨k - 3601, by omega⟩
          · simpa only [Nat.sub_add_cancel (show 3701 ≤ k by omega)] using check3701 ⟨k - 3701, by omega⟩
    · by_cases h4101 : k < 4101
      · by_cases h3901 : k < 3901
        · simpa only [Nat.sub_add_cancel (show 3801 ≤ k by omega)] using check3801 ⟨k - 3801, by omega⟩
        · by_cases h4001 : k < 4001
          · simpa only [Nat.sub_add_cancel (show 3901 ≤ k by omega)] using check3901 ⟨k - 3901, by omega⟩
          · simpa only [Nat.sub_add_cancel (show 4001 ≤ k by omega)] using check4001 ⟨k - 4001, by omega⟩
      · by_cases h4201 : k < 4201
        · simpa only [Nat.sub_add_cancel (show 4101 ≤ k by omega)] using check4101 ⟨k - 4101, by omega⟩
        · by_cases h4301 : k < 4301
          · simpa only [Nat.sub_add_cancel (show 4201 ≤ k by omega)] using check4201 ⟨k - 4201, by omega⟩
          · simpa only [Nat.sub_add_cancel (show 4301 ≤ k by omega)] using check4301 ⟨k - 4301, by omega⟩

end MidDigits165722

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro k hlo hhi
  exact (Nat.le_add_right _ 89).trans (MidDigits165722.sharp.1 k hlo hhi)

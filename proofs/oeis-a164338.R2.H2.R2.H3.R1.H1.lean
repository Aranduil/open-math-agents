import OMAReductions.R_oeis_a164338_R2_H2_R2_H3_R1
import Mathlib

open OMA.S_oeis_a164338

-- Step oeis-a164338.R2.H2.R2.H3.R1.H1.
-- The values n in 1..10 with n % 9 = 1 are 1 and 10.
-- This rats sorts the sum's digits increasingly.
-- The trajectory of 1 meets the trajectory of 12334444: iterate 19 of 1 and iterate 3 of 12334444 agree.
-- The trajectory of 10 meets it too: iterate 17 of 10 and iterate 1 of 12334444 agree.
-- mergeSort does not reduce in the kernel, so each step is rewritten to insertionSort.

private lemma rats_eq (n : ℕ) :
    rats n = Nat.ofDigits 10
      ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).insertionSort
        (fun a b => b ≤ a)) := by
  unfold rats
  dsimp
  rw [List.mergeSort_eq_insertionSort]

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R2_H3_R1.H1 := by
  intro n hpos hle hmod _hunb
  interval_cases n
  · -- n = 1
    have s1 : rats 1 = 2 := by rw [rats_eq]; decide +kernel
    have s2 : rats 2 = 4 := by rw [rats_eq]; decide +kernel
    have s3 : rats 4 = 8 := by rw [rats_eq]; decide +kernel
    have s4 : rats 8 = 16 := by rw [rats_eq]; decide +kernel
    have s5 : rats 16 = 77 := by rw [rats_eq]; decide +kernel
    have s6 : rats 77 = 145 := by rw [rats_eq]; decide +kernel
    have s7 : rats 145 = 668 := by rw [rats_eq]; decide +kernel
    have s8 : rats 668 = 1345 := by rw [rats_eq]; decide +kernel
    have s9 : rats 1345 = 6677 := by rw [rats_eq]; decide +kernel
    have s10 : rats 6677 = 13444 := by rw [rats_eq]; decide +kernel
    have s11 : rats 13444 = 55778 := by rw [rats_eq]; decide +kernel
    have s12 : rats 55778 = 133345 := by rw [rats_eq]; decide +kernel
    have s13 : rats 133345 = 666677 := by rw [rats_eq]; decide +kernel
    have s14 : rats 666677 = 1333444 := by rw [rats_eq]; decide +kernel
    have s15 : rats 1333444 = 5567777 := by rw [rats_eq]; decide +kernel
    have s16 : rats 5567777 = 12333445 := by rw [rats_eq]; decide +kernel
    have s17 : rats 12333445 = 66666677 := by rw [rats_eq]; decide +kernel
    have s18 : rats 66666677 = 133333444 := by rw [rats_eq]; decide +kernel
    have s19 : rats 133333444 = 556667777 := by rw [rats_eq]; decide +kernel
    have e1 : (rats^[1]) 1 = 2 := by simpa using s1
    have e2 : (rats^[2]) 1 = 4 := by rw [Function.iterate_succ_apply', e1, s2]
    have e3 : (rats^[3]) 1 = 8 := by rw [Function.iterate_succ_apply', e2, s3]
    have e4 : (rats^[4]) 1 = 16 := by rw [Function.iterate_succ_apply', e3, s4]
    have e5 : (rats^[5]) 1 = 77 := by rw [Function.iterate_succ_apply', e4, s5]
    have e6 : (rats^[6]) 1 = 145 := by rw [Function.iterate_succ_apply', e5, s6]
    have e7 : (rats^[7]) 1 = 668 := by rw [Function.iterate_succ_apply', e6, s7]
    have e8 : (rats^[8]) 1 = 1345 := by rw [Function.iterate_succ_apply', e7, s8]
    have e9 : (rats^[9]) 1 = 6677 := by rw [Function.iterate_succ_apply', e8, s9]
    have e10 : (rats^[10]) 1 = 13444 := by rw [Function.iterate_succ_apply', e9, s10]
    have e11 : (rats^[11]) 1 = 55778 := by rw [Function.iterate_succ_apply', e10, s11]
    have e12 : (rats^[12]) 1 = 133345 := by rw [Function.iterate_succ_apply', e11, s12]
    have e13 : (rats^[13]) 1 = 666677 := by rw [Function.iterate_succ_apply', e12, s13]
    have e14 : (rats^[14]) 1 = 1333444 := by rw [Function.iterate_succ_apply', e13, s14]
    have e15 : (rats^[15]) 1 = 5567777 := by rw [Function.iterate_succ_apply', e14, s15]
    have e16 : (rats^[16]) 1 = 12333445 := by rw [Function.iterate_succ_apply', e15, s16]
    have e17 : (rats^[17]) 1 = 66666677 := by rw [Function.iterate_succ_apply', e16, s17]
    have e18 : (rats^[18]) 1 = 133333444 := by rw [Function.iterate_succ_apply', e17, s18]
    have e19 : (rats^[19]) 1 = 556667777 := by rw [Function.iterate_succ_apply', e18, s19]
    have cs1 : rats 12334444 = 55667777 := by rw [rats_eq]; decide +kernel
    have cs2 : rats 55667777 = 123334444 := by rw [rats_eq]; decide +kernel
    have cs3 : rats 123334444 = 556667777 := by rw [rats_eq]; decide +kernel
    have ce1 : (rats^[1]) 12334444 = 55667777 := by simpa using cs1
    have ce2 : (rats^[2]) 12334444 = 123334444 := by rw [Function.iterate_succ_apply', ce1, cs2]
    have ce3 : (rats^[3]) 12334444 = 556667777 := by rw [Function.iterate_succ_apply', ce2, cs3]
    refine ⟨19, 3, ?_⟩
    rw [e19, ce3]
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · -- n = 10
    have s1 : rats 10 = 11 := by rw [rats_eq]; decide +kernel
    have s2 : rats 11 = 22 := by rw [rats_eq]; decide +kernel
    have s3 : rats 22 = 44 := by rw [rats_eq]; decide +kernel
    have s4 : rats 44 = 88 := by rw [rats_eq]; decide +kernel
    have s5 : rats 88 = 167 := by rw [rats_eq]; decide +kernel
    have s6 : rats 167 = 289 := by rw [rats_eq]; decide +kernel
    have s7 : rats 289 = 1127 := by rw [rats_eq]; decide +kernel
    have s8 : rats 1127 = 3388 := by rw [rats_eq]; decide +kernel
    have s9 : rats 3388 = 11222 := by rw [rats_eq]; decide +kernel
    have s10 : rats 11222 = 33334 := by rw [rats_eq]; decide +kernel
    have s11 : rats 33334 = 66677 := by rw [rats_eq]; decide +kernel
    have s12 : rats 66677 = 133444 := by rw [rats_eq]; decide +kernel
    have s13 : rats 133444 = 557777 := by rw [rats_eq]; decide +kernel
    have s14 : rats 557777 = 1233355 := by rw [rats_eq]; decide +kernel
    have s15 : rats 1233355 = 6666677 := by rw [rats_eq]; decide +kernel
    have s16 : rats 6666677 = 13333444 := by rw [rats_eq]; decide +kernel
    have s17 : rats 13333444 = 55667777 := by rw [rats_eq]; decide +kernel
    have e1 : (rats^[1]) 10 = 11 := by simpa using s1
    have e2 : (rats^[2]) 10 = 22 := by rw [Function.iterate_succ_apply', e1, s2]
    have e3 : (rats^[3]) 10 = 44 := by rw [Function.iterate_succ_apply', e2, s3]
    have e4 : (rats^[4]) 10 = 88 := by rw [Function.iterate_succ_apply', e3, s4]
    have e5 : (rats^[5]) 10 = 167 := by rw [Function.iterate_succ_apply', e4, s5]
    have e6 : (rats^[6]) 10 = 289 := by rw [Function.iterate_succ_apply', e5, s6]
    have e7 : (rats^[7]) 10 = 1127 := by rw [Function.iterate_succ_apply', e6, s7]
    have e8 : (rats^[8]) 10 = 3388 := by rw [Function.iterate_succ_apply', e7, s8]
    have e9 : (rats^[9]) 10 = 11222 := by rw [Function.iterate_succ_apply', e8, s9]
    have e10 : (rats^[10]) 10 = 33334 := by rw [Function.iterate_succ_apply', e9, s10]
    have e11 : (rats^[11]) 10 = 66677 := by rw [Function.iterate_succ_apply', e10, s11]
    have e12 : (rats^[12]) 10 = 133444 := by rw [Function.iterate_succ_apply', e11, s12]
    have e13 : (rats^[13]) 10 = 557777 := by rw [Function.iterate_succ_apply', e12, s13]
    have e14 : (rats^[14]) 10 = 1233355 := by rw [Function.iterate_succ_apply', e13, s14]
    have e15 : (rats^[15]) 10 = 6666677 := by rw [Function.iterate_succ_apply', e14, s15]
    have e16 : (rats^[16]) 10 = 13333444 := by rw [Function.iterate_succ_apply', e15, s16]
    have e17 : (rats^[17]) 10 = 55667777 := by rw [Function.iterate_succ_apply', e16, s17]
    have cs1 : rats 12334444 = 55667777 := by rw [rats_eq]; decide +kernel
    have ce1 : (rats^[1]) 12334444 = 55667777 := by simpa using cs1
    refine ⟨17, 1, ?_⟩
    rw [e17, ce1]

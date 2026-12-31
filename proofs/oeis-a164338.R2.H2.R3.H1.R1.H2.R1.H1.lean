import OMAReductions.R_oeis_a164338_R2_H2_R3_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a164338

-- Step oeis-a164338.R2.H2.R3.H1.R1.H2.R1.H1.
-- The only n in 1..10 whose nonzero digits are nonincreasing and n % 9 = 3 is n = 3.
-- Its RATS trajectory repeats: iterate 6 and iterate 14 are both 444.
-- mergeSort does not reduce in the kernel, so each step is rewritten to insertionSort.

private lemma rats_eq (n : ℕ) :
    rats n = Nat.ofDigits 10
      ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).insertionSort
        (fun a b => b ≤ a)) := by
  unfold rats
  dsimp
  rw [List.mergeSort_eq_insertionSort]

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro n hpos hle hpair hnz hmod
  interval_cases n
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · intro hinj
    have s1 : rats 3 = 6 := by rw [rats_eq]; decide +kernel
    have s2 : rats 6 = 12 := by rw [rats_eq]; decide +kernel
    have s3 : rats 12 = 33 := by rw [rats_eq]; decide +kernel
    have s4 : rats 33 = 66 := by rw [rats_eq]; decide +kernel
    have s5 : rats 66 = 123 := by rw [rats_eq]; decide +kernel
    have s6 : rats 123 = 444 := by rw [rats_eq]; decide +kernel
    have s7 : rats 444 = 888 := by rw [rats_eq]; decide +kernel
    have s8 : rats 888 = 1677 := by rw [rats_eq]; decide +kernel
    have s9 : rats 1677 = 3489 := by rw [rats_eq]; decide +kernel
    have s10 : rats 3489 = 12333 := by rw [rats_eq]; decide +kernel
    have s11 : rats 12333 = 44556 := by rw [rats_eq]; decide +kernel
    have s12 : rats 44556 = 111 := by rw [rats_eq]; decide +kernel
    have s13 : rats 111 = 222 := by rw [rats_eq]; decide +kernel
    have s14 : rats 222 = 444 := by rw [rats_eq]; decide +kernel
    have e1 : (rats^[1]) 3 = 6 := by simpa using s1
    have e2 : (rats^[2]) 3 = 12 := by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', e1, s2]
    have e3 : (rats^[3]) 3 = 33 := by
      rw [show 3 = 2 + 1 from rfl, Function.iterate_succ_apply', e2, s3]
    have e4 : (rats^[4]) 3 = 66 := by
      rw [show 4 = 3 + 1 from rfl, Function.iterate_succ_apply', e3, s4]
    have e5 : (rats^[5]) 3 = 123 := by
      rw [show 5 = 4 + 1 from rfl, Function.iterate_succ_apply', e4, s5]
    have e6 : (rats^[6]) 3 = 444 := by
      rw [show 6 = 5 + 1 from rfl, Function.iterate_succ_apply', e5, s6]
    have e7 : (rats^[7]) 3 = 888 := by
      rw [show 7 = 6 + 1 from rfl, Function.iterate_succ_apply', e6, s7]
    have e8 : (rats^[8]) 3 = 1677 := by
      rw [show 8 = 7 + 1 from rfl, Function.iterate_succ_apply', e7, s8]
    have e9 : (rats^[9]) 3 = 3489 := by
      rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply', e8, s9]
    have e10 : (rats^[10]) 3 = 12333 := by
      rw [show 10 = 9 + 1 from rfl, Function.iterate_succ_apply', e9, s10]
    have e11 : (rats^[11]) 3 = 44556 := by
      rw [show 11 = 10 + 1 from rfl, Function.iterate_succ_apply', e10, s11]
    have e12 : (rats^[12]) 3 = 111 := by
      rw [show 12 = 11 + 1 from rfl, Function.iterate_succ_apply', e11, s12]
    have e13 : (rats^[13]) 3 = 222 := by
      rw [show 13 = 12 + 1 from rfl, Function.iterate_succ_apply', e12, s13]
    have e14 : (rats^[14]) 3 = 444 := by
      rw [show 14 = 13 + 1 from rfl, Function.iterate_succ_apply', e13, s14]
    have hrep : (rats^[6]) 3 = (rats^[14]) 3 := by rw [e6, e14]
    have hidx := hinj hrep
    omega
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hpair (by decide)

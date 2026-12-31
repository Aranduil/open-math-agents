import OMAReductions.R_oeis_a164338_R2_H2_R3_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a164338

-- Step oeis-a164338.R2.H2.R3.H1.R1.H1.R1.H1.
-- The only n in 1..10 whose nonzero digits are nonincreasing and n % 9 = 0 is n = 9.
-- Its RATS trajectory repeats: iterate 4 and iterate 6 are both 117.
-- mergeSort does not reduce in the kernel, so each step is rewritten to insertionSort.

private lemma rats_eq (n : ℕ) :
    rats n = Nat.ofDigits 10
      ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).insertionSort
        (fun a b => b ≤ a)) := by
  unfold rats
  dsimp
  rw [List.mergeSort_eq_insertionSort]

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R3_H1_R1_H1_R1.H1 := by
  intro n hpos hle hpair hnz hmod
  interval_cases n
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · intro hinj
    have s1 : rats 9 = 18 := by rw [rats_eq]; decide +kernel
    have s2 : rats 18 = 99 := by rw [rats_eq]; decide +kernel
    have s3 : rats 99 = 189 := by rw [rats_eq]; decide +kernel
    have s4 : rats 189 = 117 := by rw [rats_eq]; decide +kernel
    have s5 : rats 117 = 288 := by rw [rats_eq]; decide +kernel
    have s6 : rats 288 = 117 := by rw [rats_eq]; decide +kernel
    have e1 : (rats^[1]) 9 = 18 := by simpa using s1
    have e2 : (rats^[2]) 9 = 99 := by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', e1, s2]
    have e3 : (rats^[3]) 9 = 189 := by
      rw [show 3 = 2 + 1 from rfl, Function.iterate_succ_apply', e2, s3]
    have e4 : (rats^[4]) 9 = 117 := by
      rw [show 4 = 3 + 1 from rfl, Function.iterate_succ_apply', e3, s4]
    have e5 : (rats^[5]) 9 = 288 := by
      rw [show 5 = 4 + 1 from rfl, Function.iterate_succ_apply', e4, s5]
    have e6 : (rats^[6]) 9 = 117 := by
      rw [show 6 = 5 + 1 from rfl, Function.iterate_succ_apply', e5, s6]
    have hrep : (rats^[4]) 9 = (rats^[6]) 9 := by rw [e4, e6]
    have hidx := hinj hrep
    omega
  · exact absurd hpair (by decide)

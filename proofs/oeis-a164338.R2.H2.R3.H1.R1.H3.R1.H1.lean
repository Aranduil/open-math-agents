import OMAReductions.R_oeis_a164338_R2_H2_R3_H1_R1_H3_R1

-- Step oeis-a164338.R2.H2.R3.H1.R1.H3.R1.H1
-- Credit: @Pampasgras
-- The only n is 1. Its RATS orbit meets Conway's creeper after 19 steps (checked by the kernel
-- on a sort that reduces). From there the public creeper lemmas of the reduction
-- oeis-a164338.R2.H2.R3 (@Cameron-Lyons) give every term: 12 3^(m+2) 4444 and 55 6^(m+2) 7777
-- both have m + 8 digits, so the length stays and then grows by one at every pair of steps.

namespace F6Creep

open OMA.S_oeis_a164338 OMA.R_oeis_a164338_R2_H2_R3

-- Kernel-reducible copy of `rats` (insertion sort in place of merge sort).
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5ecbf6f9d795e8f90345615af0f44bb2e536733c/proofs/oeis-a164338.R1.H1.lean#L18-L31 (via LTS Wiki)
def rk (n : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).insertionSort
    (fun a b : ℕ => b ≤ a))

lemma iterate_rk (i n : ℕ) : (rats^[i]) n = (rk^[i]) n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [rats, rk]
      rw [List.mergeSort_eq_insertionSort]

/-- After 19 steps the orbit of 1 is the creeper term 556667777. -/
lemma orbit (j : ℕ) : (rats^[j + 19]) 1 = (rats^[j + 3]) 12334444 := by
  have h : (rats^[19]) 1 = (rats^[3]) 12334444 := by
    rw [iterate_rk, iterate_rk]
    decide +kernel
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h]

lemma len_even (m : ℕ) : (Nat.digits 10 ((rats^[2 * m]) 12334444)).length = m + 8 := by
  rw [creeper_term, digits_middle [4, 4, 4, 4] [2, 1] (m + 2) 3 (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

lemma len_odd (m : ℕ) : (Nat.digits 10 ((rats^[2 * m + 1]) 12334444)).length = m + 8 := by
  rw [Function.iterate_succ_apply', creeper_term, creeper_even,
    digits_middle [7, 7, 7, 7] [5, 5] (m + 2) 6 (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

end F6Creep

open OMA.S_oeis_a164338 F6Creep in
theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R3_H1_R1_H3_R1.H1 := by
  intro n h0 h10 _ hpos h9 _
  obtain rfl | rfl : n = 1 ∨ n = 10 := by omega
  · refine ⟨482, 32, ?_⟩
    intro f
    have hf : ∀ i, f (2 * i) = 241 + i ∧ f (2 * i + 1) = 241 + i := by
      intro i
      constructor
      · show (Nat.digits 10 ((rats^[482 + 2 * i]) 1)).length = 241 + i
        rw [show 482 + 2 * i = (463 + 2 * i) + 19 by ring, orbit,
          show 463 + 2 * i + 3 = 2 * (233 + i) by ring, len_even]
        ring
      · show (Nat.digits 10 ((rats^[482 + (2 * i + 1)]) 1)).length = 241 + i
        rw [show 482 + (2 * i + 1) = (464 + 2 * i) + 19 by ring, orbit,
          show 464 + 2 * i + 3 = 2 * (233 + i) + 1 by ring, len_odd]
        ring
    have e0 := (hf 0).1
    rw [Nat.mul_zero] at e0
    refine ⟨by omega, by rw [e0]; norm_num, fun i _ => ?_⟩
    have a := hf i
    have b := (hf (i + 1)).1
    rw [show 2 * (i + 1) = 2 * i + 2 by ring] at b
    omega
  · exact absurd (hpos 0 (by decide +kernel)) (lt_irrefl 0)

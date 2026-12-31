import OMAReductions.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1

-- Problem: oeis-a231635.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade for the interval, @pRizz and @yuka30240 for the reduction.
-- Source: https://oeis.org/A231635 (Zhi-Wei Sun, part (i), minus sign).
-- Mauro Fiorentini reported finite numerical checks of the original conjecture.
-- @ckpxgfnksd-max also proposed taking m = n in plan #3367612.

-- We can take m = n and 2 ≤ k ≤ 29 for every odd number in this interval.
-- Thus the coprime summands k and n-k work even without the two exclusions.
private def choices : List ℕ :=
  [2, 6, 19, 2, 3, 4, 2, 19, 2, 5, 4, 5, 24, 9, 2, 2, 3, 4, 3, 3,
   2, 2, 6, 7, 6, 4, 5, 6, 3, 5, 3, 6, 11, 2, 6, 2, 2, 21, 14, 2,
   3, 5, 9, 3, 7, 2, 25, 14, 3, 3, 2, 3, 4, 2, 2, 3, 2, 14, 13, 2,
   3, 3, 4, 2, 4, 10, 2, 9, 2, 3, 3, 5, 14, 7, 2, 2, 12, 4, 2, 3,
   2, 5, 4, 2, 3, 4, 8, 6, 3, 2, 3, 6, 14, 5, 4, 4, 2, 6, 4, 2,
   7, 2, 6, 3, 2, 2, 7, 26, 2, 3, 2, 5, 16, 2, 3, 15, 8, 11, 3, 4,
   2, 6, 29, 2, 4, 2, 2, 9, 5, 6, 3, 2, 9, 10, 4, 3, 6, 4, 5, 3,
   4, 2, 6, 4, 2, 3, 2, 6, 3, 5, 11, 3, 4, 2, 4, 5, 3, 4, 2, 2,
   3, 7, 11, 7, 2, 6, 7, 11, 5, 3, 10, 2, 4, 2, 2, 3, 5, 6, 4, 4,
   3, 10, 11, 12, 3, 4, 3, 4, 2, 2, 3, 5, 6, 3, 5, 5, 6, 4, 3, 9]

-- One gcd excludes every possible divisor between 2 and the square root.
private theorem certificate {p : ℕ} (h : 2 ≤ p ∧ p < 161 * 161 ∧ p.Coprime (Nat.factorial 160)) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdp
  have bound : Nat.sqrt p < 161 := Nat.sqrt_lt.mpr h.2.1
  have hdF : d ∣ Nat.factorial 160 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes h.2.2 hdp hdF
  omega

private def good (n k : ℕ) : Bool :=
  let p := k * (n - k) - 1
  decide (2 ≤ k ∧ k ≤ 29 ∧ 2 * k ≤ n ∧ k.Coprime n ∧
          2 ≤ p ∧ p < 161 * 161 ∧ p.Coprime (Nat.factorial 160))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem smallChoices :
    ∀ q : Fin 200, good (401 + 2*q.val) (choices.getD q.val 0) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi odd _ _
  let q : Fin 200 := ⟨(n-401)/2, by omega⟩
  have hn : n = 401 + 2*q.val := by simp only [q]; omega
  have h := smallChoices q
  rw [← hn] at h
  simp only [good, decide_eq_true_eq] at h
  refine ⟨n, dvd_refl n, choices.getD q.val 0, h.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [Nat.div_self (by omega : 0 < n), one_mul]
  exact certificate h.2.2.2.2

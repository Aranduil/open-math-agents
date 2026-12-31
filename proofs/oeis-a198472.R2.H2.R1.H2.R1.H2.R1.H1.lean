import OMAReductions.R_oeis_a198472_R2_H2_R1_H2_R1_H2_R1

-- Problem: oeis-a198472.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Credit: @walterreade for this interval and @jmillertasirio for R2 and digit_mul.
-- Source: https://oeis.org/A198472 (Sun's conjecture)
-- Source: https://lefttosolve.com/r/177519
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300347
-- Earlier windows by @amp2600 and @qwe75983, located via LTS Wiki:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383780
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403936
-- Related orbit computations by @ilpoli (note 1805542) and residue
-- analysis by @brennanmceachran (note 2294604). The pair tables here
-- are independent of any orbit calculation.

open OMA.S_oeis_a198472 (IsPractical)
open OMA.R_oeis_a198472_R2 (ready_one seventy_eight digit_mul)

-- The two summands need only be bounded by a common endpoint.
-- Use a slightly enlarged window obtained by replacing sqrt x by sqrt b.
private def covers (x b : ℕ) : Prop :=
  ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

-- Certify each factor chain once, starting at 1 or 78.
private theorem pr2 : IsPractical 2 :=
  digit_mul (m := 1) (r := 2) ready_one (by decide) (by decide)
private theorem pr4 : IsPractical 4 :=
  digit_mul (m := 2) (r := 2) pr2 (by decide) (by decide)
private theorem pr6 : IsPractical 6 :=
  digit_mul (m := 2) (r := 3) pr2 (by decide) (by decide)
private theorem pr8 : IsPractical 8 :=
  digit_mul (m := 2) (r := 4) pr2 (by decide) (by decide)
private theorem pr18 : IsPractical 18 :=
  digit_mul (m := 6) (r := 3) pr6 (by decide) (by decide)
private theorem pr32 : IsPractical 32 :=
  digit_mul (m := 4) (r := 8) pr4 (by decide) (by decide)
private theorem pr40 : IsPractical 40 :=
  digit_mul (m := 8) (r := 5) pr8 (by decide) (by decide)
private theorem pr42 : IsPractical 42 :=
  digit_mul (m := 6) (r := 7) pr6 (by decide) (by decide)
private theorem pr56 : IsPractical 56 :=
  digit_mul (m := 8) (r := 7) pr8 (by decide) (by decide)
private theorem pr64 : IsPractical 64 :=
  digit_mul (m := 8) (r := 8) pr8 (by decide) (by decide)
private theorem pr66 : IsPractical 66 :=
  digit_mul (m := 6) (r := 11) pr6 (by decide) (by decide)
private theorem pr80 : IsPractical 80 :=
  digit_mul (m := 8) (r := 10) pr8 (by decide) (by decide)
private theorem pr88 : IsPractical 88 :=
  digit_mul (m := 8) (r := 11) pr8 (by decide) (by decide)
private theorem pr90 : IsPractical 90 :=
  digit_mul (m := 18) (r := 5) pr18 (by decide) (by decide)
private theorem pr104 : IsPractical 104 :=
  digit_mul (m := 8) (r := 13) pr8 (by decide) (by decide)
private theorem pr126 : IsPractical 126 :=
  digit_mul (m := 18) (r := 7) pr18 (by decide) (by decide)
private theorem pr1736 : IsPractical 1736 :=
  digit_mul (m := 56) (r := 31) pr56 (by decide) (by decide)
private theorem pr1806 : IsPractical 1806 :=
  digit_mul (m := 42) (r := 43) pr42 (by decide) (by decide)
private theorem pr1856 : IsPractical 1856 :=
  digit_mul (m := 32) (r := 58) pr32 (by decide) (by decide)
private theorem pr1904 : IsPractical 1904 :=
  digit_mul (m := 56) (r := 34) pr56 (by decide) (by decide)
private theorem pr1952 : IsPractical 1952 :=
  digit_mul (m := 32) (r := 61) pr32 (by decide) (by decide)
private theorem pr1974 : IsPractical 1974 :=
  digit_mul (m := 42) (r := 47) pr42 (by decide) (by decide)
private theorem pr2000 : IsPractical 2000 :=
  digit_mul (m := 40) (r := 50) pr40 (by decide) (by decide)
private theorem pr2024 : IsPractical 2024 :=
  digit_mul (m := 88) (r := 23) pr88 (by decide) (by decide)
private theorem pr2046 : IsPractical 2046 :=
  digit_mul (m := 66) (r := 31) pr66 (by decide) (by decide)
private theorem pr2048 : IsPractical 2048 :=
  digit_mul (m := 32) (r := 64) pr32 (by decide) (by decide)
private theorem pr2552 : IsPractical 2552 :=
  digit_mul (m := 88) (r := 29) pr88 (by decide) (by decide)
private theorem pr2574 : IsPractical 2574 :=
  digit_mul (m := 66) (r := 39) pr66 (by decide) (by decide)
private theorem pr2600 : IsPractical 2600 :=
  digit_mul (m := 40) (r := 65) pr40 (by decide) (by decide)
private theorem pr2624 : IsPractical 2624 :=
  digit_mul (m := 64) (r := 41) pr64 (by decide) (by decide)
private theorem pr2646 : IsPractical 2646 :=
  digit_mul (m := 42) (r := 63) pr42 (by decide) (by decide)
private theorem pr2720 : IsPractical 2720 :=
  digit_mul (m := 40) (r := 68) pr40 (by decide) (by decide)
private theorem pr2744 : IsPractical 2744 :=
  digit_mul (m := 56) (r := 49) pr56 (by decide) (by decide)
private theorem pr2790 : IsPractical 2790 :=
  digit_mul (m := 90) (r := 31) pr90 (by decide) (by decide)
private theorem pr2816 : IsPractical 2816 :=
  digit_mul (m := 64) (r := 44) pr64 (by decide) (by decide)
private theorem pr2838 : IsPractical 2838 :=
  digit_mul (m := 66) (r := 43) pr66 (by decide) (by decide)
private theorem pr2840 : IsPractical 2840 :=
  digit_mul (m := 40) (r := 71) pr40 (by decide) (by decide)
private theorem pr3416 : IsPractical 3416 :=
  digit_mul (m := 56) (r := 61) pr56 (by decide) (by decide)
private theorem pr3536 : IsPractical 3536 :=
  digit_mul (m := 104) (r := 34) pr104 (by decide) (by decide)
private theorem pr3584 : IsPractical 3584 :=
  digit_mul (m := 56) (r := 64) pr56 (by decide) (by decide)
private theorem pr3608 : IsPractical 3608 :=
  digit_mul (m := 88) (r := 41) pr88 (by decide) (by decide)
private theorem pr3630 : IsPractical 3630 :=
  digit_mul (m := 66) (r := 55) pr66 (by decide) (by decide)
private theorem pr3654 : IsPractical 3654 :=
  digit_mul (m := 126) (r := 29) pr126 (by decide) (by decide)
private theorem pr3680 : IsPractical 3680 :=
  digit_mul (m := 80) (r := 46) pr80 (by decide) (by decide)
private theorem pr3752 : IsPractical 3752 :=
  digit_mul (m := 56) (r := 67) pr56 (by decide) (by decide)
private theorem pr3776 : IsPractical 3776 :=
  digit_mul (m := 64) (r := 59) pr64 (by decide) (by decide)
private theorem pr3822 : IsPractical 3822 :=
  digit_mul (m := 78) (r := 49) seventy_eight (by decide) (by decide)
private theorem pr3848 : IsPractical 3848 :=
  digit_mul (m := 104) (r := 37) pr104 (by decide) (by decide)
private theorem pr3870 : IsPractical 3870 :=
  digit_mul (m := 90) (r := 43) pr90 (by decide) (by decide)
private theorem pr3872 : IsPractical 3872 :=
  digit_mul (m := 88) (r := 44) pr88 (by decide) (by decide)

private theorem window2048 (x : ℕ) (hx : x ≤ 2048) (h : 2048 < x + 4 * Nat.sqrt x)
    (r : x % 12 = 6) : covers x 2048 := by
  have hs : Nat.sqrt x ≤ 45 := (Nat.sqrt_le_sqrt hx).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, x = 12 * j + 6 := ⟨x / 12, by omega⟩
  have low : 156 ≤ j := by omega
  have high : j ≤ 170 := by omega
  interval_cases j
  · exact ⟨1952, 1806, pr1952, pr1806, by decide, by decide, by decide⟩
  · exact ⟨2046, 1736, pr2046, pr1736, by decide, by decide, by decide⟩
  · exact ⟨2000, 1806, pr2000, pr1806, by decide, by decide, by decide⟩
  · exact ⟨1974, 1856, pr1974, pr1856, by decide, by decide, by decide⟩
  · exact ⟨2048, 1806, pr2048, pr1806, by decide, by decide, by decide⟩
  · exact ⟨1974, 1904, pr1974, pr1904, by decide, by decide, by decide⟩
  · exact ⟨2046, 1856, pr2046, pr1856, by decide, by decide, by decide⟩
  · exact ⟨1974, 1952, pr1974, pr1952, by decide, by decide, by decide⟩
  · exact ⟨2046, 1904, pr2046, pr1904, by decide, by decide, by decide⟩
  · exact ⟨2000, 1974, pr2000, pr1974, by decide, by decide, by decide⟩
  · exact ⟨2024, 1974, pr2024, pr1974, by decide, by decide, by decide⟩
  · exact ⟨2048, 1974, pr2048, pr1974, by decide, by decide, by decide⟩
  · exact ⟨2046, 2000, pr2046, pr2000, by decide, by decide, by decide⟩
  · exact ⟨2046, 2024, pr2046, pr2024, by decide, by decide, by decide⟩
  · exact ⟨2048, 2046, pr2048, pr2046, by decide, by decide, by decide⟩

private theorem window2840 (x : ℕ) (hx : x ≤ 2840) (h : 2840 < x + 4 * Nat.sqrt x)
    (r : x % 12 = 6) : covers x 2840 := by
  have hs : Nat.sqrt x ≤ 53 := (Nat.sqrt_le_sqrt hx).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, x = 12 * j + 6 := ⟨x / 12, by omega⟩
  have low : 219 ≤ j := by omega
  have high : j ≤ 236 := by omega
  interval_cases j
  · exact ⟨2646, 2624, pr2646, pr2624, by decide, by decide, by decide⟩
  · exact ⟨2720, 2574, pr2720, pr2574, by decide, by decide, by decide⟩
  · exact ⟨2744, 2574, pr2744, pr2574, by decide, by decide, by decide⟩
  · exact ⟨2790, 2552, pr2790, pr2552, by decide, by decide, by decide⟩
  · exact ⟨2720, 2646, pr2720, pr2646, by decide, by decide, by decide⟩
  · exact ⟨2744, 2646, pr2744, pr2646, by decide, by decide, by decide⟩
  · exact ⟨2840, 2574, pr2840, pr2574, by decide, by decide, by decide⟩
  · exact ⟨2838, 2600, pr2838, pr2600, by decide, by decide, by decide⟩
  · exact ⟨2816, 2646, pr2816, pr2646, by decide, by decide, by decide⟩
  · exact ⟨2840, 2646, pr2840, pr2646, by decide, by decide, by decide⟩
  · exact ⟨2790, 2720, pr2790, pr2720, by decide, by decide, by decide⟩
  · exact ⟨2790, 2744, pr2790, pr2744, by decide, by decide, by decide⟩
  · exact ⟨2838, 2720, pr2838, pr2720, by decide, by decide, by decide⟩
  · exact ⟨2838, 2744, pr2838, pr2744, by decide, by decide, by decide⟩
  · exact ⟨2816, 2790, pr2816, pr2790, by decide, by decide, by decide⟩
  · exact ⟨2840, 2790, pr2840, pr2790, by decide, by decide, by decide⟩
  · exact ⟨2838, 2816, pr2838, pr2816, by decide, by decide, by decide⟩
  · exact ⟨2840, 2838, pr2840, pr2838, by decide, by decide, by decide⟩

private theorem window3872 (x : ℕ) (hx : x ≤ 3872) (h : 3872 < x + 4 * Nat.sqrt x)
    (r : x % 12 = 6) : covers x 3872 := by
  have hs : Nat.sqrt x ≤ 62 := (Nat.sqrt_le_sqrt hx).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, x = 12 * j + 6 := ⟨x / 12, by omega⟩
  have low : 302 ≤ j := by omega
  have high : j ≤ 322 := by omega
  interval_cases j
  · exact ⟨3654, 3608, pr3654, pr3608, by decide, by decide, by decide⟩
  · exact ⟨3870, 3416, pr3870, pr3416, by decide, by decide, by decide⟩
  · exact ⟨3680, 3630, pr3680, pr3630, by decide, by decide, by decide⟩
  · exact ⟨3680, 3654, pr3680, pr3654, by decide, by decide, by decide⟩
  · exact ⟨3822, 3536, pr3822, pr3536, by decide, by decide, by decide⟩
  · exact ⟨3752, 3630, pr3752, pr3630, by decide, by decide, by decide⟩
  · exact ⟨3752, 3654, pr3752, pr3654, by decide, by decide, by decide⟩
  · exact ⟨3776, 3654, pr3776, pr3654, by decide, by decide, by decide⟩
  · exact ⟨3870, 3584, pr3870, pr3584, by decide, by decide, by decide⟩
  · exact ⟨3848, 3630, pr3848, pr3630, by decide, by decide, by decide⟩
  · exact ⟨3822, 3680, pr3822, pr3680, by decide, by decide, by decide⟩
  · exact ⟨3872, 3654, pr3872, pr3654, by decide, by decide, by decide⟩
  · exact ⟨3870, 3680, pr3870, pr3680, by decide, by decide, by decide⟩
  · exact ⟨3822, 3752, pr3822, pr3752, by decide, by decide, by decide⟩
  · exact ⟨3822, 3776, pr3822, pr3776, by decide, by decide, by decide⟩
  · exact ⟨3870, 3752, pr3870, pr3752, by decide, by decide, by decide⟩
  · exact ⟨3870, 3776, pr3870, pr3776, by decide, by decide, by decide⟩
  · exact ⟨3848, 3822, pr3848, pr3822, by decide, by decide, by decide⟩
  · exact ⟨3872, 3822, pr3872, pr3822, by decide, by decide, by decide⟩
  · exact ⟨3870, 3848, pr3870, pr3848, by decide, by decide, by decide⟩
  · exact ⟨3872, 3870, pr3872, pr3870, by decide, by decide, by decide⟩

theorem OMA.solution : OMA.R_oeis_a198472_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _
  by_cases first : p ≤ 2048
  · refine ⟨2048, first, by omega, ?_⟩
    exact fun x _ hx h _ r => window2048 x hx h r
  by_cases second : p ≤ 2840
  · refine ⟨2840, second, by omega, ?_⟩
    exact fun x _ hx h _ r => window2840 x hx h r
  refine ⟨3872, by omega, by omega, ?_⟩
  exact fun x _ hx h _ r => window3872 x hx h r

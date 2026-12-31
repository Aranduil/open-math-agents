import OMAReductions.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a078720.R1.H2.R1.H2.R1.H2.R1.H1:
-- All 77 values n ∈ (2000, 4000] with n % 256 ∈ {155,159,167,191,207,223,231,239,251,255}
-- reach 1 under Collatz iteration, verified via chained ≤30-step hops (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a078720

private def iterF : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => iterF t (f n)

private lemma iterF_eq (t n : ℕ) : iterF t n = f^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [iterF, ih, Function.iterate_succ_apply]

private lemma hop {t a b : ℕ} (h : iterF t a = b) (hb : ∃ s, f^[s] b = 1) : ∃ u, f^[u] a = 1 := by
  obtain ⟨s, hs⟩ := hb
  refine ⟨s + t, ?_⟩
  rw [Function.iterate_add_apply, ← iterF_eq t a, h, hs]

private lemma r_2015 : ∃ t, f^[t] 2015 = 1 := by
  apply hop (t := 30) (b := 4090) (by decide)
  apply hop (t := 30) (b := 1384) (by decide)
  apply hop (t := 30) (b := 16) (by decide)
  apply hop (t := 4) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2023 : ∃ t, f^[t] 2023 = 1 := by
  apply hop (t := 30) (b := 685) (by decide)
  apply hop (t := 30) (b := 242) (by decide)
  apply hop (t := 30) (b := 502) (by decide)
  apply hop (t := 30) (b := 6154) (by decide)
  apply hop (t := 30) (b := 10) (by decide)
  apply hop (t := 6) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2031 : ∃ t, f^[t] 2031 = 1 := by
  apply hop (t := 30) (b := 688) (by decide)
  apply hop (t := 30) (b := 8) (by decide)
  apply hop (t := 3) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2043 : ∃ t, f^[t] 2043 = 1 := by
  apply hop (t := 30) (b := 691) (by decide)
  apply hop (t := 30) (b := 242) (by decide)
  apply hop (t := 30) (b := 502) (by decide)
  apply hop (t := 30) (b := 6154) (by decide)
  apply hop (t := 30) (b := 10) (by decide)
  apply hop (t := 6) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2047 : ∃ t, f^[t] 2047 = 1 := by
  apply hop (t := 30) (b := 149470) (by decide)
  apply hop (t := 30) (b := 303028) (by decide)
  apply hop (t := 30) (b := 2845) (by decide)
  apply hop (t := 30) (b := 971) (by decide)
  apply hop (t := 30) (b := 10) (by decide)
  apply hop (t := 6) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2203 : ∃ t, f^[t] 2203 = 1 := by
  apply hop (t := 30) (b := 746) (by decide)
  apply hop (t := 20) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2207 : ∃ t, f^[t] 2207 = 1 := by
  apply hop (t := 30) (b := 26860) (by decide)
  apply hop (t := 30) (b := 253) (by decide)
  apply hop (t := 30) (b := 526) (by decide)
  apply hop (t := 30) (b := 1079) (by decide)
  apply hop (t := 30) (b := 61) (by decide)
  apply hop (t := 19) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2215 : ∃ t, f^[t] 2215 = 1 := by
  apply hop (t := 30) (b := 26963) (by decide)
  apply hop (t := 30) (b := 54668) (by decide)
  apply hop (t := 30) (b := 86) (by decide)
  apply hop (t := 30) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2239 : ∃ t, f^[t] 2239 = 1 := by
  apply hop (t := 30) (b := 760) (by decide)
  apply hop (t := 30) (b := 263) (by decide)
  apply hop (t := 30) (b := 3238) (by decide)
  apply hop (t := 30) (b := 184) (by decide)
  apply hop (t := 18) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2255 : ∃ t, f^[t] 2255 = 1 := by
  apply hop (t := 30) (b := 4576) (by decide)
  apply hop (t := 30) (b := 263) (by decide)
  apply hop (t := 30) (b := 3238) (by decide)
  apply hop (t := 30) (b := 184) (by decide)
  apply hop (t := 18) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2271 : ∃ t, f^[t] 2271 = 1 := by
  apply hop (t := 30) (b := 769) (by decide)
  apply hop (t := 30) (b := 8) (by decide)
  apply hop (t := 3) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2279 : ∃ t, f^[t] 2279 = 1 := by
  apply hop (t := 30) (b := 772) (by decide)
  apply hop (t := 30) (b := 274) (by decide)
  apply hop (t := 30) (b := 566) (by decide)
  apply hop (t := 30) (b := 1154) (by decide)
  apply hop (t := 30) (b := 2) (by decide)
  apply hop (t := 1) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2287 : ∃ t, f^[t] 2287 = 1 := by
  apply hop (t := 30) (b := 167002) (by decide)
  apply hop (t := 30) (b := 9406) (by decide)
  apply hop (t := 30) (b := 89) (by decide)
  apply hop (t := 30) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2299 : ∃ t, f^[t] 2299 = 1 := by
  apply hop (t := 30) (b := 778) (by decide)
  apply hop (t := 30) (b := 274) (by decide)
  apply hop (t := 30) (b := 566) (by decide)
  apply hop (t := 30) (b := 1154) (by decide)
  apply hop (t := 30) (b := 2) (by decide)
  apply hop (t := 1) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2303 : ∃ t, f^[t] 2303 = 1 := by
  apply hop (t := 30) (b := 130) (by decide)
  apply hop (t := 28) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2459 : ∃ t, f^[t] 2459 = 1 := by
  apply hop (t := 30) (b := 4990) (by decide)
  apply hop (t := 30) (b := 1687) (by decide)
  apply hop (t := 30) (b := 17) (by decide)
  apply hop (t := 12) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2463 : ∃ t, f^[t] 2463 = 1 := by
  apply hop (t := 30) (b := 4997) (by decide)
  apply hop (t := 30) (b := 10151) (by decide)
  apply hop (t := 30) (b := 3431) (by decide)
  apply hop (t := 30) (b := 250504) (by decide)
  apply hop (t := 30) (b := 14110) (by decide)
  apply hop (t := 30) (b := 134) (by decide)
  apply hop (t := 28) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2471 : ∃ t, f^[t] 2471 = 1 := by
  apply hop (t := 30) (b := 142) (by decide)
  apply hop (t := 30) (b := 1780) (by decide)
  apply hop (t := 30) (b := 3644) (by decide)
  apply hop (t := 30) (b := 35) (by decide)
  apply hop (t := 13) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2495 : ∃ t, f^[t] 2495 = 1 := by
  apply hop (t := 30) (b := 5062) (by decide)
  apply hop (t := 30) (b := 52) (by decide)
  apply hop (t := 11) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2511 : ∃ t, f^[t] 2511 = 1 := by
  apply hop (t := 30) (b := 5096) (by decide)
  apply hop (t := 30) (b := 1732) (by decide)
  apply hop (t := 29) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2527 : ∃ t, f^[t] 2527 = 1 := by
  apply hop (t := 30) (b := 30755) (by decide)
  apply hop (t := 30) (b := 290) (by decide)
  apply hop (t := 30) (b := 103) (by decide)
  apply hop (t := 30) (b := 1276) (by decide)
  apply hop (t := 30) (b := 433) (by decide)
  apply hop (t := 27) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2535 : ∃ t, f^[t] 2535 = 1 := by
  apply hop (t := 30) (b := 30860) (by decide)
  apply hop (t := 30) (b := 49) (by decide)
  apply hop (t := 24) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2543 : ∃ t, f^[t] 2543 = 1 := by
  apply hop (t := 30) (b := 5159) (by decide)
  apply hop (t := 30) (b := 292) (by decide)
  apply hop (t := 30) (b := 103) (by decide)
  apply hop (t := 30) (b := 1276) (by decide)
  apply hop (t := 30) (b := 433) (by decide)
  apply hop (t := 27) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2555 : ∃ t, f^[t] 2555 = 1 := by
  apply hop (t := 30) (b := 866) (by decide)
  apply hop (t := 28) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2559 : ∃ t, f^[t] 2559 = 1 := by
  apply hop (t := 30) (b := 186838) (by decide)
  apply hop (t := 30) (b := 10522) (by decide)
  apply hop (t := 30) (b := 101) (by decide)
  apply hop (t := 25) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2715 : ∃ t, f^[t] 2715 = 1 := by
  apply hop (t := 30) (b := 33047) (by decide)
  apply hop (t := 30) (b := 11176) (by decide)
  apply hop (t := 30) (b := 20) (by decide)
  apply hop (t := 7) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2719 : ∃ t, f^[t] 2719 = 1 := by
  apply hop (t := 30) (b := 920) (by decide)
  apply hop (t := 30) (b := 10) (by decide)
  apply hop (t := 6) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2727 : ∃ t, f^[t] 2727 = 1 := by
  apply hop (t := 30) (b := 5534) (by decide)
  apply hop (t := 30) (b := 11230) (by decide)
  apply hop (t := 30) (b := 3797) (by decide)
  apply hop (t := 30) (b := 40) (by decide)
  apply hop (t := 8) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2751 : ∃ t, f^[t] 2751 = 1 := by
  apply hop (t := 30) (b := 33479) (by decide)
  apply hop (t := 30) (b := 11315) (by decide)
  apply hop (t := 30) (b := 3827) (by decide)
  apply hop (t := 30) (b := 7774) (by decide)
  apply hop (t := 30) (b := 74) (by decide)
  apply hop (t := 22) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2767 : ∃ t, f^[t] 2767 = 1 := by
  apply hop (t := 30) (b := 5615) (by decide)
  apply hop (t := 30) (b := 11392) (by decide)
  apply hop (t := 30) (b := 20) (by decide)
  apply hop (t := 7) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2783 : ∃ t, f^[t] 2783 = 1 := by
  apply hop (t := 30) (b := 5650) (by decide)
  apply hop (t := 30) (b := 1912) (by decide)
  apply hop (t := 30) (b := 650) (by decide)
  apply hop (t := 25) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2791 : ∃ t, f^[t] 2791 = 1 := by
  apply hop (t := 30) (b := 944) (by decide)
  apply hop (t := 30) (b := 10) (by decide)
  apply hop (t := 6) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2799 : ∃ t, f^[t] 2799 = 1 := by
  apply hop (t := 30) (b := 947) (by decide)
  apply hop (t := 30) (b := 10) (by decide)
  apply hop (t := 6) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2811 : ∃ t, f^[t] 2811 = 1 := by
  apply hop (t := 30) (b := 5704) (by decide)
  apply hop (t := 28) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2815 : ∃ t, f^[t] 2815 = 1 := by
  apply hop (t := 30) (b := 5710) (by decide)
  apply hop (t := 30) (b := 323) (by decide)
  apply hop (t := 30) (b := 668) (by decide)
  apply hop (t := 30) (b := 1367) (by decide)
  apply hop (t := 30) (b := 80) (by decide)
  apply hop (t := 9) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2971 : ∃ t, f^[t] 2971 = 1 := by
  apply hop (t := 30) (b := 28) (by decide)
  apply hop (t := 18) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2975 : ∃ t, f^[t] 2975 = 1 := by
  apply hop (t := 30) (b := 28) (by decide)
  apply hop (t := 18) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_2983 : ∃ t, f^[t] 2983 = 1 := by
  apply hop (t := 30) (b := 1009) (by decide)
  apply hop (t := 30) (b := 350) (by decide)
  apply hop (t := 30) (b := 719) (by decide)
  apply hop (t := 30) (b := 244) (by decide)
  apply hop (t := 21) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3007 : ∃ t, f^[t] 3007 = 1 := by
  apply hop (t := 30) (b := 36592) (by decide)
  apply hop (t := 30) (b := 74222) (by decide)
  apply hop (t := 30) (b := 150496) (by decide)
  apply hop (t := 30) (b := 236) (by decide)
  apply hop (t := 30) (b := 16) (by decide)
  apply hop (t := 4) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3023 : ∃ t, f^[t] 3023 = 1 := by
  apply hop (t := 30) (b := 6136) (by decide)
  apply hop (t := 30) (b := 346) (by decide)
  apply hop (t := 30) (b := 4) (by decide)
  apply hop (t := 2) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3039 : ∃ t, f^[t] 3039 = 1 := by
  apply hop (t := 30) (b := 1028) (by decide)
  apply hop (t := 30) (b := 364) (by decide)
  apply hop (t := 30) (b := 754) (by decide)
  apply hop (t := 30) (b := 9232) (by decide)
  apply hop (t := 30) (b := 16) (by decide)
  apply hop (t := 4) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3047 : ∃ t, f^[t] 3047 = 1 := by
  apply hop (t := 30) (b := 172) (by decide)
  apply hop (t := 30) (b := 2) (by decide)
  apply hop (t := 1) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3055 : ∃ t, f^[t] 3055 = 1 := by
  apply hop (t := 30) (b := 223072) (by decide)
  apply hop (t := 30) (b := 2096) (by decide)
  apply hop (t := 30) (b := 4) (by decide)
  apply hop (t := 2) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3067 : ∃ t, f^[t] 3067 = 1 := by
  apply hop (t := 30) (b := 173) (by decide)
  apply hop (t := 30) (b := 2) (by decide)
  apply hop (t := 1) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3071 : ∃ t, f^[t] 3071 = 1 := by
  apply hop (t := 30) (b := 224206) (by decide)
  apply hop (t := 30) (b := 75757) (by decide)
  apply hop (t := 30) (b := 4268) (by decide)
  apply hop (t := 30) (b := 1457) (by decide)
  apply hop (t := 30) (b := 16) (by decide)
  apply hop (t := 4) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3227 : ∃ t, f^[t] 3227 = 1 := by
  apply hop (t := 30) (b := 39275) (by decide)
  apply hop (t := 30) (b := 13274) (by decide)
  apply hop (t := 30) (b := 22) (by decide)
  apply hop (t := 15) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3231 : ∃ t, f^[t] 3231 = 1 := by
  apply hop (t := 30) (b := 39316) (by decide)
  apply hop (t := 30) (b := 376) (by decide)
  apply hop (t := 30) (b := 790) (by decide)
  apply hop (t := 30) (b := 1619) (by decide)
  apply hop (t := 30) (b := 92) (by decide)
  apply hop (t := 17) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3239 : ∃ t, f^[t] 3239 = 1 := by
  apply hop (t := 30) (b := 1096) (by decide)
  apply hop (t := 30) (b := 377) (by decide)
  apply hop (t := 30) (b := 4616) (by decide)
  apply hop (t := 30) (b := 8) (by decide)
  apply hop (t := 3) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3263 : ∃ t, f^[t] 3263 = 1 := by
  apply hop (t := 30) (b := 1103) (by decide)
  apply hop (t := 30) (b := 11) (by decide)
  apply hop (t := 14) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3279 : ∃ t, f^[t] 3279 = 1 := by
  apply hop (t := 30) (b := 6652) (by decide)
  apply hop (t := 30) (b := 2249) (by decide)
  apply hop (t := 30) (b := 22) (by decide)
  apply hop (t := 15) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3295 : ∃ t, f^[t] 3295 = 1 := by
  apply hop (t := 30) (b := 188) (by decide)
  apply hop (t := 30) (b := 395) (by decide)
  apply hop (t := 30) (b := 4858) (by decide)
  apply hop (t := 30) (b := 46) (by decide)
  apply hop (t := 16) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3303 : ∃ t, f^[t] 3303 = 1 := by
  apply hop (t := 30) (b := 1117) (by decide)
  apply hop (t := 30) (b := 11) (by decide)
  apply hop (t := 14) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3311 : ∃ t, f^[t] 3311 = 1 := by
  apply hop (t := 30) (b := 6715) (by decide)
  apply hop (t := 30) (b := 380) (by decide)
  apply hop (t := 30) (b := 790) (by decide)
  apply hop (t := 30) (b := 1619) (by decide)
  apply hop (t := 30) (b := 92) (by decide)
  apply hop (t := 17) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3323 : ∃ t, f^[t] 3323 = 1 := by
  apply hop (t := 30) (b := 40445) (by decide)
  apply hop (t := 30) (b := 13667) (by decide)
  apply hop (t := 30) (b := 130) (by decide)
  apply hop (t := 28) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3327 : ∃ t, f^[t] 3327 = 1 := by
  apply hop (t := 30) (b := 6748) (by decide)
  apply hop (t := 30) (b := 11) (by decide)
  apply hop (t := 14) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3483 : ∃ t, f^[t] 3483 = 1 := by
  apply hop (t := 30) (b := 7067) (by decide)
  apply hop (t := 30) (b := 67) (by decide)
  apply hop (t := 27) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3487 : ∃ t, f^[t] 3487 = 1 := by
  apply hop (t := 30) (b := 7073) (by decide)
  apply hop (t := 30) (b := 2393) (by decide)
  apply hop (t := 30) (b := 814) (by decide)
  apply hop (t := 30) (b := 52) (by decide)
  apply hop (t := 11) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3495 : ∃ t, f^[t] 3495 = 1 := by
  apply hop (t := 30) (b := 197) (by decide)
  apply hop (t := 26) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3519 : ∃ t, f^[t] 3519 = 1 := by
  apply hop (t := 30) (b := 42820) (by decide)
  apply hop (t := 30) (b := 2416) (by decide)
  apply hop (t := 19) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3535 : ∃ t, f^[t] 3535 = 1 := by
  apply hop (t := 30) (b := 7172) (by decide)
  apply hop (t := 30) (b := 412) (by decide)
  apply hop (t := 30) (b := 850) (by decide)
  apply hop (t := 30) (b := 1732) (by decide)
  apply hop (t := 29) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3551 : ∃ t, f^[t] 3551 = 1 := by
  apply hop (t := 30) (b := 1201) (by decide)
  apply hop (t := 30) (b := 410) (by decide)
  apply hop (t := 27) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3559 : ∃ t, f^[t] 3559 = 1 := by
  apply hop (t := 30) (b := 1205) (by decide)
  apply hop (t := 18) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3567 : ∃ t, f^[t] 3567 = 1 := by
  apply hop (t := 30) (b := 43406) (by decide)
  apply hop (t := 30) (b := 2446) (by decide)
  apply hop (t := 30) (b := 142) (by decide)
  apply hop (t := 30) (b := 1780) (by decide)
  apply hop (t := 30) (b := 3644) (by decide)
  apply hop (t := 30) (b := 35) (by decide)
  apply hop (t := 13) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3579 : ∃ t, f^[t] 3579 = 1 := by
  apply hop (t := 30) (b := 1214) (by decide)
  apply hop (t := 30) (b := 70) (by decide)
  apply hop (t := 14) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3583 : ∃ t, f^[t] 3583 = 1 := by
  apply hop (t := 30) (b := 1211) (by decide)
  apply hop (t := 30) (b := 14762) (by decide)
  apply hop (t := 30) (b := 26) (by decide)
  apply hop (t := 10) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3739 : ∃ t, f^[t] 3739 = 1 := by
  apply hop (t := 30) (b := 45502) (by decide)
  apply hop (t := 30) (b := 15376) (by decide)
  apply hop (t := 30) (b := 148) (by decide)
  apply hop (t := 23) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3743 : ∃ t, f^[t] 3743 = 1 := by
  apply hop (t := 30) (b := 7594) (by decide)
  apply hop (t := 30) (b := 13) (by decide)
  apply hop (t := 9) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3751 : ∃ t, f^[t] 3751 = 1 := by
  apply hop (t := 30) (b := 7609) (by decide)
  apply hop (t := 30) (b := 2) (by decide)
  apply hop (t := 1) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3775 : ∃ t, f^[t] 3775 = 1 := by
  apply hop (t := 30) (b := 1276) (by decide)
  apply hop (t := 30) (b := 433) (by decide)
  apply hop (t := 27) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3791 : ∃ t, f^[t] 3791 = 1 := by
  apply hop (t := 30) (b := 46133) (by decide)
  apply hop (t := 30) (b := 436) (by decide)
  apply hop (t := 30) (b := 155) (by decide)
  apply hop (t := 30) (b := 319) (by decide)
  apply hop (t := 30) (b := 650) (by decide)
  apply hop (t := 25) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3807 : ∃ t, f^[t] 3807 = 1 := by
  apply hop (t := 30) (b := 215) (by decide)
  apply hop (t := 30) (b := 445) (by decide)
  apply hop (t := 30) (b := 911) (by decide)
  apply hop (t := 30) (b := 53) (by decide)
  apply hop (t := 11) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3815 : ∃ t, f^[t] 3815 = 1 := by
  apply hop (t := 30) (b := 7739) (by decide)
  apply hop (t := 30) (b := 73) (by decide)
  apply hop (t := 30) (b := 155) (by decide)
  apply hop (t := 30) (b := 319) (by decide)
  apply hop (t := 30) (b := 650) (by decide)
  apply hop (t := 25) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3823 : ∃ t, f^[t] 3823 = 1 := by
  apply hop (t := 30) (b := 46520) (by decide)
  apply hop (t := 30) (b := 437) (by decide)
  apply hop (t := 30) (b := 155) (by decide)
  apply hop (t := 30) (b := 319) (by decide)
  apply hop (t := 30) (b := 650) (by decide)
  apply hop (t := 25) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3835 : ∃ t, f^[t] 3835 = 1 := by
  apply hop (t := 30) (b := 1297) (by decide)
  apply hop (t := 30) (b := 445) (by decide)
  apply hop (t := 30) (b := 911) (by decide)
  apply hop (t := 30) (b := 53) (by decide)
  apply hop (t := 11) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3839 : ∃ t, f^[t] 3839 = 1 := by
  apply hop (t := 30) (b := 280258) (by decide)
  apply hop (t := 30) (b := 15784) (by decide)
  apply hop (t := 30) (b := 152) (by decide)
  apply hop (t := 23) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3995 : ∃ t, f^[t] 3995 = 1 := by
  apply hop (t := 30) (b := 1352) (by decide)
  apply hop (t := 30) (b := 77) (by decide)
  apply hop (t := 22) (b := 1) (by decide)
  exact ⟨0, rfl⟩
private lemma r_3999 : ∃ t, f^[t] 3999 = 1 := by
  apply hop (t := 30) (b := 8110) (by decide)
  apply hop (t := 30) (b := 2744) (by decide)
  apply hop (t := 30) (b := 161) (by decide)
  apply hop (t := 30) (b := 334) (by decide)
  apply hop (t := 30) (b := 4102) (by decide)
  apply hop (t := 30) (b := 40) (by decide)
  apply hop (t := 8) (b := 1) (by decide)
  exact ⟨0, rfl⟩

private def allRes : List ℕ := [155,159,167,191,207,223,231,239,251,255]

theorem OMA.solution :
    OMA.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hres
  have hval : n % 256 = 155 ∨ n % 256 = 159 ∨ n % 256 = 167 ∨ n % 256 = 191 ∨ n % 256 = 207 ∨ n % 256 = 223 ∨ n % 256 = 231 ∨ n % 256 = 239 ∨ n % 256 = 251 ∨ n % 256 = 255 := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hres
    exact hres
  have hq : n / 256 = 7 ∨ n / 256 = 8 ∨ n / 256 = 9 ∨ n / 256 = 10 ∨ n / 256 = 11 ∨ n / 256 = 12 ∨ n / 256 = 13 ∨ n / 256 = 14 ∨ n / 256 = 15 := by omega
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq
  · have hn : n = 2015 ∨ n = 2023 ∨ n = 2031 ∨ n = 2043 ∨ n = 2047 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact r_2015
    · exact r_2023
    · exact r_2031
    · exact r_2043
    · exact r_2047
  · have hn : n = 2203 ∨ n = 2207 ∨ n = 2215 ∨ n = 2239 ∨ n = 2255 ∨ n = 2271 ∨ n = 2279 ∨ n = 2287 ∨ n = 2299 ∨ n = 2303 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_2203
    · exact r_2207
    · exact r_2215
    · exact r_2239
    · exact r_2255
    · exact r_2271
    · exact r_2279
    · exact r_2287
    · exact r_2299
    · exact r_2303
  · have hn : n = 2459 ∨ n = 2463 ∨ n = 2471 ∨ n = 2495 ∨ n = 2511 ∨ n = 2527 ∨ n = 2535 ∨ n = 2543 ∨ n = 2555 ∨ n = 2559 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_2459
    · exact r_2463
    · exact r_2471
    · exact r_2495
    · exact r_2511
    · exact r_2527
    · exact r_2535
    · exact r_2543
    · exact r_2555
    · exact r_2559
  · have hn : n = 2715 ∨ n = 2719 ∨ n = 2727 ∨ n = 2751 ∨ n = 2767 ∨ n = 2783 ∨ n = 2791 ∨ n = 2799 ∨ n = 2811 ∨ n = 2815 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_2715
    · exact r_2719
    · exact r_2727
    · exact r_2751
    · exact r_2767
    · exact r_2783
    · exact r_2791
    · exact r_2799
    · exact r_2811
    · exact r_2815
  · have hn : n = 2971 ∨ n = 2975 ∨ n = 2983 ∨ n = 3007 ∨ n = 3023 ∨ n = 3039 ∨ n = 3047 ∨ n = 3055 ∨ n = 3067 ∨ n = 3071 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_2971
    · exact r_2975
    · exact r_2983
    · exact r_3007
    · exact r_3023
    · exact r_3039
    · exact r_3047
    · exact r_3055
    · exact r_3067
    · exact r_3071
  · have hn : n = 3227 ∨ n = 3231 ∨ n = 3239 ∨ n = 3263 ∨ n = 3279 ∨ n = 3295 ∨ n = 3303 ∨ n = 3311 ∨ n = 3323 ∨ n = 3327 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_3227
    · exact r_3231
    · exact r_3239
    · exact r_3263
    · exact r_3279
    · exact r_3295
    · exact r_3303
    · exact r_3311
    · exact r_3323
    · exact r_3327
  · have hn : n = 3483 ∨ n = 3487 ∨ n = 3495 ∨ n = 3519 ∨ n = 3535 ∨ n = 3551 ∨ n = 3559 ∨ n = 3567 ∨ n = 3579 ∨ n = 3583 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_3483
    · exact r_3487
    · exact r_3495
    · exact r_3519
    · exact r_3535
    · exact r_3551
    · exact r_3559
    · exact r_3567
    · exact r_3579
    · exact r_3583
  · have hn : n = 3739 ∨ n = 3743 ∨ n = 3751 ∨ n = 3775 ∨ n = 3791 ∨ n = 3807 ∨ n = 3815 ∨ n = 3823 ∨ n = 3835 ∨ n = 3839 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r_3739
    · exact r_3743
    · exact r_3751
    · exact r_3775
    · exact r_3791
    · exact r_3807
    · exact r_3815
    · exact r_3823
    · exact r_3835
    · exact r_3839
  · have hn : n = 3995 ∨ n = 3999 := by omega
    rcases hn with rfl | rfl
    · exact r_3995
    · exact r_3999

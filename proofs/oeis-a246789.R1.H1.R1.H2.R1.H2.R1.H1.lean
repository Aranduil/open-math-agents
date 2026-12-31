import OMAReductions.R_oeis_a246789_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a246789.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (Lean proof)
-- Credit: @stjordanis (first reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/314661
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406520
-- Credit: @walterreade (interval split)
-- Source: https://lefttosolve.com/r/178659
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/reductions/oeis-a246789.R1.H1.R1.H2.R1.H2.R1.lean
-- Credit: Sudharsan Rajendiran (statement)
-- Source: https://oeis.org/A246789
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/reductions/oeis-a246789.R1.lean
-- Credit: @qwe75983 with OpenAI Codex (331 through 660, prime scanner and tangent argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c330dc3ca37e2e0d20fcf1fecfa7b8801ad945a8/proofs/oeis-a246789.R1.H1.R1.H2.R1.H1.lean
-- Credit: @vidyakin (earlier 30 through 330 result)
-- Source: https://lefttosolve.com/r/137815
-- Source: https://lefttosolve.com/r/136251
-- Source: https://lefttosolve.com/r/159629

/- For k in [661,1320] the first logarithm is bounded above by
tangents at 768 and 1152. Compose these with tangents at 6 and 8
for the second logarithm. For the opposite bound use the reciprocal
tangent at 1024. A single integer scan counts primes below 11000
and checks the best sufficient lower comparison at each index. -/

namespace PrimeBand

open OMA.S_oeis_a246789

open Real in
private lemma logBounds {x : ℝ} (hx : 661 ≤ x) :
    4608 * (log x + log (log x) - 1) ≤ 29382 + 7*x ∧
    9216 * (log x + log (log x) - 1) ≤ 63451 + 9*x ∧
    910*x ≤ 100 * (x * (log x + log (log x) - 1/2) + 1024) := by
  have hpos : 0 < x := by linarith
  have h768 : log 768 = 8 * log 2 + log 3 := by
    rw [show (768 : ℝ) = 2^8 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h1152 : log 1152 = 7 * log 2 + 2 * log 3 := by
    rw [show (1152 : ℝ) = 2^7 * 3^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have h1024 : log 1024 = 10 * log 2 := by
    rw [show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have tangent (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      log u - log v ≤ u / v - 1 := by
    rw [← Real.log_div hu.ne' hv.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hl := tangent 1024 x (by norm_num) hpos
  have hlx : 6 ≤ log x := by
    have hh : 1024 / x ≤ 8 / 5 := (div_le_iff₀ hpos).2 (by linarith)
    linarith only [hl, hh, h1024, Real.log_two_gt_d9]
  have hp : 0 < log x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith only [tangent x 768 hpos (by norm_num), tangent (log x) 6 hp (by norm_num),
      h768, h6, Real.log_two_lt_d9, Real.log_three_lt_d9]
  · linarith only [tangent x 1152 hpos (by norm_num), tangent (log x) 8 hp (by norm_num),
      h1152, h8, Real.log_two_lt_d9, Real.log_three_lt_d9]
  · have hll := Real.log_le_log (by norm_num : (0 : ℝ) < 6) hlx
    have hb : 9.10 - 1024 / x ≤ log x + log (log x) - 1/2 := by
      linarith only [hl, hll, h1024, h6, Real.log_two_gt_d9, Real.log_three_gt_d9]
    have ht := mul_le_mul_of_nonneg_left hb hpos.le
    rw [mul_sub, mul_div_cancel₀ _ hpos.ne'] at ht
    linarith only [ht]

private def test (p : ℕ) : Bool :=
  if p ≤ 107 then decide p.Prime else p.gcd (Nat.factorial 107) == 1

private lemma test_iff {p : ℕ} (hp : p < 11000) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 107 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

private def band (k p : ℕ) : Prop :=
  (k * (29382 + 7*k) ≤ 4608*p ∨ k * (63451 + 9*k) ≤ 9216*p) ∧
  100*(p+1024) ≤ 910*k

private instance (k p : ℕ) : Decidable (band k p) := by
  unfold band
  infer_instance

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | f+1, p, c, d =>
    if test p then
      (decide (c < 660 ∨ 1320 ≤ c) || decide (band (c+1) p)) && scan f (p+1) (c+1) d
    else scan f (p+1) c d

private def checked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧
  ∀ k : ℕ, 660 < k → k ≤ 1320 → k ≤ c → band k (prime k)

private lemma advance (f p c d : ℕ) (lim : p+f ≤ 11000) (ok : checked p c)
    (h : scan f p c d = true) : checked (p+f) d := by
  induction f generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact h ▸ ok
  | succ f ih =>
    rw [scan] at h
    rw [show p + (f+1) = p+1+f by omega]
    split at h
    next ht =>
      have hp := (test_iff (by omega : p < 11000)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro k lo hi hk
      by_cases hkc : k ≤ c
      · exact ok.2 k lo hi hkc
      have he : k = c+1 := by omega
      have hprime : prime (c+1) = p := by
        simpa only [prime, Nat.add_sub_cancel, ok.1] using Nat.nth_count hp
      rw [he, hprime]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      exact hb.resolve_left (by omega)
    next ht =>
      have hp := mt (test_iff (by omega : p < 11000)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem certified (k : ℕ) (lo : 660 < k) (hi : k ≤ 1320) : band k (prime k) := by
  have h0 : checked 0 0 := ⟨rfl, by intros; omega⟩
  have h1 := advance 500 0 0 95 (by decide) h0 (by decide +kernel)
  have h2 := advance 500 500 95 168 (by decide) h1 (by decide +kernel)
  have h3 := advance 500 1000 168 239 (by decide) h2 (by decide +kernel)
  have h4 := advance 500 1500 239 303 (by decide) h3 (by decide +kernel)
  have h5 := advance 500 2000 303 367 (by decide) h4 (by decide +kernel)
  have h6 := advance 500 2500 367 430 (by decide) h5 (by decide +kernel)
  have h7 := advance 500 3000 430 489 (by decide) h6 (by decide +kernel)
  have h8 := advance 500 3500 489 550 (by decide) h7 (by decide +kernel)
  have h9 := advance 500 4000 550 610 (by decide) h8 (by decide +kernel)
  have h10 := advance 500 4500 610 669 (by decide) h9 (by decide +kernel)
  have h11 := advance 500 5000 669 725 (by decide) h10 (by decide +kernel)
  have h12 := advance 500 5500 725 783 (by decide) h11 (by decide +kernel)
  have h13 := advance 500 6000 783 842 (by decide) h12 (by decide +kernel)
  have h14 := advance 500 6500 842 900 (by decide) h13 (by decide +kernel)
  have h15 := advance 500 7000 900 950 (by decide) h14 (by decide +kernel)
  have h16 := advance 500 7500 950 1007 (by decide) h15 (by decide +kernel)
  have h17 := advance 500 8000 1007 1059 (by decide) h16 (by decide +kernel)
  have h18 := advance 500 8500 1059 1117 (by decide) h17 (by decide +kernel)
  have h19 := advance 500 9000 1117 1177 (by decide) h18 (by decide +kernel)
  have h20 := advance 500 9500 1177 1229 (by decide) h19 (by decide +kernel)
  have h21 := advance 500 10000 1229 1284 (by decide) h20 (by decide +kernel)
  have h22 := advance 500 10500 1284 1335 (by decide) h21 (by decide +kernel)
  exact h22.2 k lo hi (by omega)

end PrimeBand
open PrimeBand OMA.S_oeis_a246789

theorem OMA.solution : OMA.R_oeis_a246789_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  obtain ⟨hl, hu⟩ := certified k lo hi
  have h2 : 100 * ((prime k : ℝ) + 1024) ≤ 910*k := by exact_mod_cast hu
  obtain ⟨ha, hb, hc⟩ := logBounds (x := k) (by exact_mod_cast (show 661 ≤ k from lo))
  constructor
  · rcases hl with hl | hl
    · have ht : (k : ℝ) * (29382 + 7*k) ≤ 4608 * prime k := by exact_mod_cast hl
      linarith only [ht, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)]
    · have ht : (k : ℝ) * (63451 + 9*k) ≤ 9216 * prime k := by exact_mod_cast hl
      linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)]
  · linarith only [h2, hc]

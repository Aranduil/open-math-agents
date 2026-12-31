import OMAReductions.R_oeis_a246789_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Bound the two logarithms by tangents at 512 and 6, in both directions.
The resulting rational inequalities can be verified in a single sweep
of the integers below 5000, carrying the prime count between blocks.
-/

namespace PrimeBand

open OMA.S_oeis_a246789

open Real in
private lemma logBounds {x : ℝ} (hx : 331 ≤ x) :
    3072 * (log x + log (log x) - 1) ≤ 18136 + 7 * x ∧
    838 * x ≤ 100 * (x * (log x + log (log x) - 1 / 2) + 512) := by
  have hpos : 0 < x := by linarith
  have h512 : log 512 = 9 * log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have tangent (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      log u - log v ≤ u / v - 1 := by
    rw [← Real.log_div hu.ne' hv.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hl := tangent 512 x (by norm_num) hpos
  have hlx : 11 / 2 ≤ log x := by
    have hh : 512 / x ≤ 8 / 5 := (div_le_iff₀ hpos).2 (by linarith)
    linarith only [hl, hh, h512, Real.log_two_gt_d9]
  have hp : 0 < log x := by linarith
  constructor
  · linarith only [tangent x 512 hpos (by norm_num), tangent (log x) 6 hp (by norm_num),
      h512, h6, Real.log_two_lt_d9, Real.log_three_lt_d9]
  · have hll : 1.65 ≤ log (log x) := by
      have hh : 6 / log x ≤ 11 / 10 := (div_le_iff₀ hp).2 (by linarith)
      linarith only [tangent 6 (log x) (by norm_num) hp, hh, h6,
        Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hb : 8.38 - 512 / x ≤ log x + log (log x) - 1 / 2 := by
      linarith only [hl, hll, h512, Real.log_two_gt_d9]
    have ht := mul_le_mul_of_nonneg_left hb hpos.le
    rw [mul_sub, mul_div_cancel₀ _ hpos.ne'] at ht
    linarith only [ht]

private def test (p : ℕ) : Bool :=
  if p ≤ 71 then decide p.Prime else p.gcd (Nat.factorial 71) == 1

private lemma test_iff {p : ℕ} (hp : p < 5000) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 71 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

private def band (k p : ℕ) : Prop :=
  k * (18136 + 7*k) ≤ 3072*p ∧ 100*(p+512) ≤ 838*k

private instance (k p : ℕ) : Decidable (band k p) := by
  unfold band
  infer_instance

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | f+1, p, c, d =>
    if test p then
      (decide (c < 330 ∨ 660 ≤ c) || decide (band (c+1) p)) && scan f (p+1) (c+1) d
    else scan f (p+1) c d

private def checked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧
  ∀ k : ℕ, 330 < k → k ≤ 660 → k ≤ c → band k (prime k)

private lemma advance (f p c d : ℕ) (lim : p+f ≤ 5000) (ok : checked p c)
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
      have hp := (test_iff (by omega : p < 5000)).mp ht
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
      have hp := mt (test_iff (by omega : p < 5000)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem certified (k : ℕ) (lo : 330 < k) (hi : k ≤ 660) : band k (prime k) := by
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
  exact h10.2 k lo hi (by omega)

theorem result : OMA.R_oeis_a246789_R1_H1_R1_H2_R1.H1 := by
  intro k lo hi
  obtain ⟨hl, hu⟩ := certified k lo hi
  have h1 : (k : ℝ) * (18136 + 7*k) ≤ 3072 * prime k := by exact_mod_cast hl
  have h2 : 100 * ((prime k : ℝ) + 512) ≤ 838*k := by exact_mod_cast hu
  obtain ⟨h3, h4⟩ := logBounds (x := k) (by exact_mod_cast (show 331 ≤ k from lo))
  constructor
  · linarith only [h1, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)]
  · linarith only [h2, h4]

end PrimeBand

theorem OMA.solution : OMA.R_oeis_a246789_R1_H1_R1_H2_R1.H1 := PrimeBand.result

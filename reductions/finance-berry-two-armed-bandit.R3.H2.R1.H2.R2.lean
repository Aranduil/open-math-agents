import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex and Antigravity (Gemini).
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Companion proofs: https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry
-- BerryCrossing and BerryLattice.histories_fixed are adapted from @TommyMaHaoKun (GPT 6.3 Astra),
-- https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing/HighMean.lean
-- SPDX-License-Identifier: Apache-2.0
--
-- Unconditionally discharges five complementary subsets of R3.H2.R1.H2:
--   1. Horizon n ≤ 5 (i.e. k ≤ 4, up to 6 total pulls) for all parameters.
--   2. Small first concentration 2*(k+1)*(a+b) ≤ 1 for all means and second concentrations.
--   3. High-mean regime (k+1)*(1 - c/(c+d)) ≤ 3 for all concentrations.
--   4. Non-resonant quadratic concentration regime (¬ Resonant (k+1) (1 - p) (c+d)),
--      including A*(k-1)^2 ≤ 4*(c+d+k) whenever p = 1 - A/B.
--   5. Sharpened two-arm variance-corrected region using BerryShift.oracle.
-- Splits the remaining uncovered region at the midpoint mean p = 1/2 (c ≤ d vs d < c).

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2

open OMA.S_finance_berry_two_armed_bandit



-- Posterior comparisons for the finite-horizon beta--Bernoulli bandit.
-- Author: GPT 6.3 Astra
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3

namespace BerryCrossing

noncomputable section

private abbrev Arm := ℝ × ℝ

private def valid (A : Arm) : Prop := 0 < A.1 ∧ 0 < A.2
private def mass (A : Arm) : ℝ := A.1 + A.2
private def prior (p s : ℝ) : Arm := (p * s, (1 - p) * s)
private def mean (A : Arm) : ℝ := A.1 / mass A
private def win (A : Arm) : Arm := (A.1 + 1, A.2)
private def fail (A : Arm) : Arm := (A.1, A.2 + 1)
private def gap (n : ℕ) (A B : Arm) : ℝ :=
  pullFirst n A.1 A.2 B.1 B.2 - pullSecond n A.1 A.2 B.1 B.2
private def mix (p a b : ℝ) : ℝ := p * a + (1 - p) * b
private def bonus (n : ℕ) (A B : Arm) : ℝ :=
  mix (mean A) (max (gap n (win A) B) 0) (max (gap n (fail A) B) 0)

private lemma valid.mass_pos {A : Arm} (h : valid A) : 0 < mass A := add_pos h.1 h.2

private lemma valid.mean_pos {A : Arm} (h : valid A) : 0 < mean A :=
  div_pos h.1 h.mass_pos

private lemma valid.mean_lt {A : Arm} (h : valid A) : mean A < 1 :=
  (div_lt_one h.mass_pos).mpr (lt_add_of_pos_right _ h.2)

private lemma valid.win_ok {A : Arm} (h : valid A) : valid (win A) :=
  ⟨add_pos h.1 one_pos, h.2⟩

private lemma valid.fail_ok {A : Arm} (h : valid A) : valid (fail A) :=
  ⟨h.1, add_pos h.2 one_pos⟩

private lemma prior_ok {p s : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) : valid (prior p s) :=
  ⟨mul_pos hp hs, mul_pos (sub_pos.mpr hp') hs⟩

@[simp] lemma prior_mass (p s : ℝ) : mass (prior p s) = s := by
  unfold mass prior
  dsimp
  ring

private lemma prior_mean (p : ℝ) {s : ℝ} (hs : 0 < s) : mean (prior p s) = p := by
  rw [mean, prior_mass]
  exact mul_div_cancel_right₀ p hs.ne'

private lemma prior_self {A : Arm} (ha : valid A) : prior (mean A) (mass A) = A := by
  have hh : mean A * mass A = A.1 := div_mul_cancel₀ _ ha.mass_pos.ne'
  apply Prod.ext
  · exact hh
  · change (1 - mean A) * mass A = A.2
    rw [sub_mul, one_mul, hh]
    unfold mass
    ring

private lemma win_mass (A : Arm) : mass (win A) = mass A + 1 := by
  change A.1 + 1 + A.2 = A.1 + A.2 + 1
  ring

private lemma fail_mass (A : Arm) : mass (fail A) = mass A + 1 := by
  change A.1 + (A.2 + 1) = A.1 + A.2 + 1
  ring


private lemma gap_neg (n : ℕ) (A B : Arm) : gap n B A = -gap n A B := by
  unfold gap pullFirst pullSecond
  rw [swap_value n (B.1 + 1) B.2 A.1 A.2, swap_value n B.1 (B.2 + 1) A.1 A.2,
      swap_value n B.1 B.2 (A.1 + 1) A.2, swap_value n B.1 B.2 A.1 (A.2 + 1)]
  ring

@[simp] lemma gap_zero (A B : Arm) : gap 0 A B = mean A - mean B := by
  simp [gap, pullFirst, pullSecond, value, mean, mass]

@[simp] lemma gap_self (n : ℕ) (A : Arm) : gap n A A = 0 := by
  exact sub_eq_zero.mpr (equal_actions n A.1 A.2)

private lemma step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap (n + 1) A B = bonus n A B - bonus n B A := by
  have rem (C : Arm) (hc : valid C) : 1 - mean C = C.2 / mass C := by
    unfold mean
    have h := hc.mass_pos
    field_simp
    unfold mass
    ring
  unfold bonus mix
  rw [gap_neg n A (win B), gap_neg n A (fail B), rem A ha, rem B hb]
  exact exchange n A.1 A.2 B.1 B.2 ha.mass_pos hb.mass_pos

private lemma mix_mono {p r a b c d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hpr : p ≤ r) (hac : a ≤ c) (hbd : b ≤ d) (hdc : d ≤ c) :
    mix p a b ≤ mix r c d := by
  unfold mix
  nlinarith only [mul_le_mul_of_nonneg_left hac hp.le,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp'.le),
    mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hdc)]

private lemma mix_strict {p r a b c d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hpr : p ≤ r) (hac : a < c) (hbd : b ≤ d) (hdc : d ≤ c) :
    mix p a b < mix r c d := by
  unfold mix
  nlinarith only [mul_lt_mul_of_pos_left hac hp,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp'.le),
    mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hdc)]

private def improves (A C : Arm) : Prop :=
  A.1 ≤ C.1 ∧ C.2 ≤ A.2 ∧ (A.1 < C.1 ∨ C.2 < A.2)

private lemma improves.up {A C : Arm} (h : improves A C) : improves (win A) (win C) := by
  unfold improves win
  dsimp
  exact ⟨add_le_add_left h.1 _, h.2.1,
    h.2.2.imp (fun g => add_lt_add_left g _) id⟩

private lemma improves.down {A C : Arm} (h : improves A C) : improves (fail A) (fail C) := by
  unfold improves fail
  dsimp
  exact ⟨h.1, add_le_add_left h.2.1 _,
    h.2.2.imp id (fun g => add_lt_add_left g _)⟩

private lemma improves.mean_lt {A C : Arm} (h : improves A C) (ha : valid A) (hc : valid C) :
    mean A < mean C := by
  apply (div_lt_div_iff₀ ha.mass_pos hc.mass_pos).mpr
  unfold mass
  have hh : A.1 * C.2 < C.1 * A.2 := by
    rcases h.2.2 with h₁ | h₂
    · exact (mul_lt_mul_of_pos_right h₁ hc.2).trans_le
        (mul_le_mul_of_nonneg_left h.2.1 hc.1.le)
    · exact (mul_lt_mul_of_pos_left h₂ ha.1).trans_le
        (mul_le_mul_of_nonneg_right h.1 ha.2.le)
  linarith

private lemma won (A : Arm) : improves A (win A) :=
  ⟨(lt_add_one _).le, le_rfl, Or.inl (lt_add_one _)⟩

private lemma win_fail (A : Arm) : improves (fail A) (win A) :=
  ⟨(lt_add_one _).le, (lt_add_one _).le, Or.inl (lt_add_one _)⟩

/-- At least one success branch is strictly active. This turns coordinatewise
parameter monotonicity into strict monotonicity without differentiating the maximum. -/
private lemma gap_strict (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : gap n A B < gap n C B := by
  induction n generalizing A B C with
  | zero =>
    simp only [gap_zero]
    exact sub_lt_sub_right (h.mean_lt ha hc) _
  | succ n ih =>
    rw [step n ha hb, step n hc hb]
    have hwin := ih ha.win_ok hb hc.win_ok h.up
    have hfail := ih ha.fail_ok hb hc.fail_ok h.down
    have hcgood := ih hc.fail_ok hb hc.win_ok (win_fail C)
    have hbwin := ih ha hb.win_ok hc h
    rw [gap_neg n (win B) A, gap_neg n (win B) C] at hbwin
    have hbfail := ih ha hb.fail_ok hc h
    rw [gap_neg n (fail B) A, gap_neg n (fail B) C] at hbfail
    have hgood := ih hb.fail_ok ha hb.win_ok (win_fail B)
    have left : bonus n A B ≤ bonus n C B :=
      mix_mono ha.mean_pos ha.mean_lt (h.mean_lt ha hc).le
        (max_le_max_right _ hwin.le) (max_le_max_right _ hfail.le)
        (max_le_max_right _ hcgood.le)
    have right : bonus n B C ≤ bonus n B A :=
      mix_mono hb.mean_pos hb.mean_lt le_rfl
        (max_le_max_right _ (neg_lt_neg_iff.mp hbwin).le)
        (max_le_max_right _ (neg_lt_neg_iff.mp hbfail).le)
        (max_le_max_right _ hgood.le)
    by_cases ht : 0 < gap n (win C) B
    · have sl : max (gap n (win A) B) 0 < max (gap n (win C) B) 0 := by
        rw [max_eq_left ht.le]
        exact max_lt hwin ht
      have hl : bonus n A B < bonus n C B :=
        mix_strict ha.mean_pos ha.mean_lt (h.mean_lt ha hc).le sl
          (max_le_max_right _ hfail.le) (max_le_max_right _ hcgood.le)
      linarith only [hl, right]
    · have h₁ := ih ha hb ha.win_ok (won A)
      have h₂ := ih hb ha hb.win_ok (won B)
      rw [gap_neg n A B] at h₂
      have hpos : 0 < gap n (win B) A := by linarith only [hwin, ht, h₁, h₂]
      have sr : max (gap n (win B) C) 0 < max (gap n (win B) A) 0 := by
        rw [max_eq_left hpos.le]
        exact max_lt (neg_lt_neg_iff.mp hbwin) hpos
      have hr : bonus n B C < bonus n B A :=
        mix_strict hb.mean_pos hb.mean_lt le_rfl sr
          (max_le_max_right _ (neg_lt_neg_iff.mp hbfail).le)
          (max_le_max_right _ hgood.le)
      linarith only [left, hr]

private lemma strict_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hm : mass A = mass C) (ht : mean A < mean C) : gap n A B < gap n C B := by
  apply gap_strict n ha hb hc
  unfold mean at ht
  rw [hm] at ht
  have h := (div_lt_div_iff_of_pos_right hc.mass_pos).mp ht
  unfold mass at hm
  exact ⟨h.le, by linarith, Or.inl h⟩

private lemma weak_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hm : mass A = mass C) (ht : mean A ≤ mean C) : gap n A B ≤ gap n C B := by
  rcases ht.eq_or_lt with h | h
  · have heq : A = C := by
      calc
        A = prior (mean A) (mass A) := (prior_self ha).symm
        _ = prior (mean C) (mass C) := by rw [h, hm]
        _ = C := prior_self hc
    rw [heq]
  · exact (strict_at_mass n ha hb hc hm h).le

private lemma own_bonus_order (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    max (gap n (fail A) B) 0 ≤ max (gap n (win A) B) 0 :=
  max_le_max_right _ (gap_strict n ha.fail_ok hb ha.win_ok (win_fail A)).le


private lemma bonus_le {n : ℕ} {A B C D : Arm} (ha : valid A) (hc : valid C) (hd : valid D)
    (hh : mean A ≤ mean C)
    (hw : max (gap n (win A) B) 0 ≤ max (gap n (win C) D) 0)
    (hf : max (gap n (fail A) B) 0 ≤ max (gap n (fail C) D) 0) :
    bonus n A B ≤ bonus n C D :=
  mix_mono ha.mean_pos ha.mean_lt hh hw hf (own_bonus_order n hc hd)

private lemma mean_complement {A : Arm} (ha : valid A) : mean A = 1 - A.2 / mass A := by
  unfold mean
  have h := ha.mass_pos
  field_simp
  unfold mass
  ring

/-- Matched observations preserve the order of the two means up to the
specified horizon if the all-success word does. -/
private lemma aligned (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hh : mass A ≤ mass B)
    (hr : B.2 * (mass A + n) ≤ A.2 * (mass B + n)) :
    gap n A C ≤ gap n B C := by
  induction n generalizing A B C with
  | zero =>
    rw [gap_zero, gap_zero, mean_complement ha, mean_complement hb]
    have h := (div_le_div_iff₀ hb.mass_pos ha.mass_pos).mpr
      (show B.2 * mass A ≤ A.2 * mass B by simpa using hr)
    linarith
  | succ n ih =>
    have hmean : mean A ≤ mean B := by
      rw [mean_complement ha, mean_complement hb]
      apply sub_le_sub_left
      apply (div_le_div_iff₀ hb.mass_pos ha.mass_pos).mpr
      by_cases hx : A.2 ≤ B.2
      · push_cast at hr
        have hk : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
        nlinarith only [hr, mul_le_mul_of_nonneg_right hx hk]
      · exact (mul_le_mul_of_nonneg_right (lt_of_not_ge hx).le ha.mass_pos.le).trans
          (mul_le_mul_of_nonneg_left hh ha.2.le)
    have hw : gap n (win A) C ≤ gap n (win B) C := by
      apply ih ha.win_ok hb.win_ok hc
      · rw [win_mass, win_mass]; linarith
      · change B.2 * (mass (win A) + n) ≤ A.2 * (mass (win B) + n)
        rw [win_mass, win_mass]
        push_cast at hr
        linarith
    have hf : gap n (fail A) C ≤ gap n (fail B) C := by
      apply ih ha.fail_ok hb.fail_ok hc
      · rw [fail_mass, fail_mass]
        linarith
      · change (B.2 + 1) * (mass (fail A) + n) ≤ (A.2 + 1) * (mass (fail B) + n)
        rw [fail_mass, fail_mass]
        push_cast at hr
        linarith
    rw [step n ha hc, step n hb hc]
    apply sub_le_sub
    · exact bonus_le ha hb hc hmean (max_le_max_right _ hw) (max_le_max_right _ hf)
    · apply bonus_le hc hc ha le_rfl
      · apply max_le_max_right
        rw [gap_neg n B (win C), gap_neg n A (win C)]
        exact neg_le_neg (ih ha hb hc.win_ok hh (by
          push_cast at hr
          by_cases h : A.2 ≤ B.2
          · linarith
          · exact mul_le_mul (lt_of_not_ge h).le (by linarith) (add_nonneg ha.mass_pos.le (Nat.cast_nonneg _)) ha.2.le))
      · apply max_le_max_right
        rw [gap_neg n B (fail C), gap_neg n A (fail C)]
        exact neg_le_neg (ih ha hb hc.fail_ok hh (by
          push_cast at hr
          by_cases h : A.2 ≤ B.2
          · linarith
          · exact mul_le_mul (lt_of_not_ge h).le (by linarith) (add_nonneg ha.mass_pos.le (Nat.cast_nonneg _)) ha.2.le))

private def post (p s : ℝ) (i d : ℕ) : Arm := (p*s + i - d, (1-p)*s + d)

private lemma post_ok {p s : ℝ} {i d : ℕ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hi : d ≤ i) : valid (post p s i d) := by
  have hx : (d : ℝ) ≤ i := by exact_mod_cast hi
  refine ⟨?_, ?_⟩
  · change 0 < p*s + i - d
    linarith only [mul_pos hp hs, hx]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp') hs) (Nat.cast_nonneg _)

@[simp] lemma post_mass (p s : ℝ) (i d : ℕ) : mass (post p s i d) = s + i := by
  unfold mass post
  dsimp
  ring

@[simp] lemma post_win (p s : ℝ) (i d : ℕ) :
    win (post p s i d) = post p s (i+1) d := by
  apply Prod.ext <;> simp [win,post]
  ring

@[simp] lemma post_fail (p s : ℝ) (i d : ℕ) :
    fail (post p s i d) = post p s (i+1) (d+1) := by
  apply Prod.ext <;> simp [fail,post] <;> ring

private lemma post_shift {p s t : ℝ} {i d : ℕ} (hs : 0 < s) (hst : s ≤ t)
    (h : (d : ℝ) ≤ i*(1-p)) : mean (post p t i d) ≤ mean (post p s i d) := by
  have ht := hs.trans_le hst
  unfold mean
  rw [post_mass, post_mass]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  dsimp [post]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

private lemma prior_compare (n : ℕ) {p : ℝ} {A B : Arm} (hp : 0 < p) (hp' : p < 1)
    (ha : valid A) (hb : valid B) (hma : mean A ≤ p) (hmb : p ≤ mean B)
    (hh : mass B ≤ mass A)
    (base : ∀ s t : ℝ, 0 < s → s ≤ t → 0 ≤ gap n (prior p s) (prior p t)) :
    gap n A B ≤ 0 := by
  have hc := prior_ok hp hp' ha.mass_pos
  have hd := prior_ok hp hp' hb.mass_pos
  have h₁ := weak_at_mass n ha hb hc (prior_mass ..).symm
    (by rwa [prior_mean p ha.mass_pos])
  have h₂ := weak_at_mass n hd hc hb (prior_mass ..) (by rwa [prior_mean p hb.mass_pos])
  have h₃ := base _ _ hb.mass_pos hh
  rw [gap_neg n (prior p (mass A)) B] at h₂
  linarith



/-- If the updated arm has fallen below the reference mean while its
competitor has not, the high-concentration assignment loses. -/
private def Safe (n : ℕ) (p : ℝ) : Prop :=
  ∀ h i j d e : ℕ, h+i+j ≤ n → h < n → d ≤ i → e ≤ j →
    (i:ℝ)*(1-p) < d → (e:ℝ) ≤ j*(1-p) →
    ∀ s t : ℝ, 0 < s → s ≤ t → gap h (post p t i d) (post p s j e) ≤ 0

private lemma no_drop {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : (n:ℝ)*(1-p) ≤ 3 ∨ n ≤ 5)
    (ih : ∀ h < n, ∀ s t : ℝ, 0 < s → s ≤ t → 0 ≤ gap h (prior p s) (prior p t)) :
    Safe n p := by
  intro h i j d e ht hs hd he hd' he' s t hpos hst
  have htpos := hpos.trans_le hst
  have ha := post_ok hp hp' htpos hd
  have hb := post_ok hp hp' hpos he
  have hu' := sub_pos.mpr hp'
  by_cases hr : s + (j:ℝ) ≤ t + i
  · apply prior_compare h hp hp' ha hb _ _ _ (ih h hs)
    · unfold mean
      rw [post_mass]
      apply (div_le_iff₀ (by positivity)).mpr
      dsimp [post]
      nlinarith
    · unfold mean
      rw [post_mass]
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [post]
      nlinarith
    · simpa only [post_mass] using hr
  have hlt : t + (i:ℝ) < s + j := lt_of_not_ge hr
  have hij : (i:ℝ) < j := by linarith
  have ht' : (h:ℝ) + i + j ≤ n := by exact_mod_cast ht
  have hk : (d:ℝ) * (j + (h:ℝ)) ≥ e * (i + (h:ℝ)) := by
    by_contra! bad
    rcases hu with hu3 | h5
    · have hde : (d:ℝ) < e := by
        by_contra! hge
        nlinarith only [bad, mul_le_mul hge (show (i:ℝ) + h ≤ j + (h:ℝ) by linarith)
          (by positivity) (Nat.cast_nonneg d)]
      have hd0 : (0:ℝ) < d :=
        lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hu'.le) hd'
      have hd1 : 0 < d := by exact_mod_cast hd0
      have hdn : d < e := by exact_mod_cast hde
      have hsum : (3:ℝ) ≤ d + (e:ℝ) := by exact_mod_cast (show 3 ≤ d + e by omega)
      have hsum' : (3:ℝ) * j < e * (n:ℝ) := by
        nlinarith only [bad, mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg e),
          mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg j),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg h)]
      nlinarith only [hsum', mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_right hu3 (Nat.cast_nonneg j)]
    · have hbad : d * (j + h) < e * (i + h) := by exact_mod_cast bad
      have hjn : i < j := by exact_mod_cast hij
      have he_lt : e * i < d * j := by
        have : (e:ℝ) * i < (d:ℝ) * j := by
          nlinarith only [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) i),
            mul_lt_mul_of_pos_right hd' (show (0:ℝ) < j by linarith)]
        exact_mod_cast this
      have hde : d < e := by
        by_contra! hge
        have := Nat.mul_le_mul hge (show i + h ≤ j + h by omega)
        omega
      have hd0 : (0:ℝ) < d :=
        lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hu'.le) hd'
      have hd1 : 1 ≤ d := by exact_mod_cast hd0
      have hi1 : 1 ≤ i := by omega
      have hj2 : 2 ≤ j := by omega
      have hh1 : 1 ≤ h := by
        by_contra! hh0
        have hhz : h = 0 := by omega
        subst hhz
        simp only [add_zero] at hbad
        omega
      have hj3 : 3 ≤ j := by
        by_contra! hjlt
        have hj_eq : j = 2 := by omega
        have hi_eq : i = 1 := by omega
        have hd_eq : d = 1 := by omega
        have he_eq : e = 2 := by omega
        subst hj_eq hi_eq hd_eq he_eq
        omega
      have hh_eq : h = 1 := by omega
      have hi_eq : i = 1 := by omega
      have hj_eq : j = 3 := by omega
      have hd_eq : d = 1 := by omega
      have he_eq : e = 2 := by subst hi_eq hj_eq hd_eq; omega
      subst hh_eq hi_eq hj_eq hd_eq he_eq
      omega
  have hsame : gap h (post p s j e) (post p s j e) = 0 := gap_self h _
  rw [← hsame]
  apply aligned h ha hb hb
  · simpa only [post_mass] using hlt.le
  · rw [post_mass, post_mass]
    dsimp [post]
    have hx : (0:ℝ) ≤ (h:ℝ)*(1-p) := by
      exact mul_nonneg (Nat.cast_nonneg _) hu'.le
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hst) hx,
      mul_le_mul_of_nonneg_left hd'.le hpos.le,
      mul_le_mul_of_nonneg_left he' htpos.le]

/-- Compare both assignments after every pair of histories still at or
above their reference mean. At each update only a positive contribution
from the high-concentration assignment needs further comparison. -/
private lemma histories {n : ℕ} {p s t : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (safe : Safe n p)
    (h i j d e : ℕ) (ht : h+i+j ≤ n) (hd : d ≤ i) (he : e ≤ j)
    (hd' : (d:ℝ) ≤ i*(1-p)) (he' : (e:ℝ) ≤ j*(1-p)) :
    gap h (post p t i d) (post p s j e) ≤ gap h (post p s i d) (post p t j e) := by
  induction h generalizing i j d e with
  | zero =>
    rw [gap_zero, gap_zero]
    exact sub_le_sub (post_shift hs hst hd') (post_shift hs hst he')
  | succ h ih =>
    have leg : ∀ a b c f : ℕ, h+1+a+b ≤ n → c ≤ a → f ≤ b →
        (c:ℝ) ≤ a*(1-p) → (f:ℝ) ≤ b*(1-p) →
        bonus h (post p t a c) (post p s b f) ≤ bonus h (post p s a c) (post p t b f) := by
      intro a b c f hab hc hf hc' hf'
      apply bonus_le (post_ok hp hp' (hs.trans_le hst) hc)
        (post_ok hp hp' hs hc) (post_ok hp hp' (hs.trans_le hst) hf) (post_shift hs hst hc')
      · rw [post_win, post_win]
        apply max_le_max_right
        apply ih _ _ _ _ (by omega) (by omega) hf _ hf'
        push_cast
        linarith
      · rw [post_fail, post_fail]
        by_cases hz : ((c+1:ℕ):ℝ) ≤ ((a+1:ℕ):ℝ)*(1-p)
        · exact max_le_max_right _ (ih _ _ _ _ (by omega) (by omega) hf hz hf')
        · have hz' := safe h (a+1) b (c+1) f (by omega) (by omega) (by omega) hf
            (lt_of_not_ge hz) hf' s t hs hst
          exact max_le (hz'.trans (le_max_right _ _)) (le_max_right _ _)
    rw [step h (post_ok hp hp' (hs.trans_le hst) hd) (post_ok hp hp' hs he),
      step h (post_ok hp hp' hs hd) (post_ok hp hp' (hs.trans_le hst) he)]
    exact sub_le_sub (leg i j d e ht hd he hd' he') (leg j i e d (by omega) he hd he' hd')

private theorem high_prior (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hu : (n:ℝ)*(1-p) ≤ 3 ∨ n ≤ 5) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ gap n (prior p s) (prior p t) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have hb : Safe n p := by
      apply no_drop hp hp' hu
      intro h hh s' t' hs' hst'
      apply ih h hh _ s' t' hs' hst'
      rcases hu with hu3 | h5
      · exact Or.inl ((mul_le_mul_of_nonneg_right (by exact_mod_cast hh.le)
          (sub_nonneg.mpr hp'.le)).trans hu3)
      · exact Or.inr (by omega)
    have hz := histories hp hp' hs hst hb n 0 0 0 0 (by omega) le_rfl le_rfl
      (by simp) (by simp)
    have post0 (r : ℝ) : post p r 0 0 = prior p r := by simp [post,prior]
    rw [post0, post0, gap_neg n (prior p s) (prior p t)] at hz
    linarith

/-- Berry's conclusion if the interval between the means meets the region
n (1-p) ≤ 3. The parameter n counts pulls after the first one. -/
private theorem high_mean_or_five (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hinfo : a+b ≤ c+d)
    (hmean : c/(c+d) ≤ a/(a+b)) (hu : (n:ℝ)*(1-a/(a+b)) ≤ 3 ∨ n ≤ 5) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hx : valid (a,b) := ⟨ha,hb⟩
  have hy : valid (c,d) := ⟨hc,hd⟩
  have hz := high_prior n _ hx.mean_pos hx.mean_lt hu _ _ hx.mass_pos hinfo
  rw [prior_self hx] at hz
  have h₁ := weak_at_mass n hy hx (prior_ok hx.mean_pos hx.mean_lt hy.mass_pos)
    (prior_mass ..).symm (by rw [prior_mean _ hy.mass_pos]; exact hmean)
  rw [gap_neg n (a,b) (c,d), gap_neg n (a,b) (prior (mean (a,b)) (mass (c,d)))] at h₁
  apply sub_nonneg.mp
  change 0 ≤ gap n (a,b) (c,d)
  exact hz.trans (neg_le_neg_iff.mp h₁)

end

end BerryCrossing

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- histories_fixed adapts the final quantified premise of BerryCrossing.histories.
-- Source: https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing/HighMean.lean
-- Credit for that proof: @TommyMaHaoKun, GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0
namespace BerryLattice
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit

private lemma histories_fixed {n : ℕ} {p s t : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (safe : ∀ h i j d e : ℕ, h+i+j ≤ n → h < n → d ≤ i → e ≤ j →
      (i:ℝ)*(1-p) < d → (e:ℝ) ≤ j*(1-p) → gap h (post p t i d) (post p s j e) ≤ 0)
    (h i j d e : ℕ) (ht : h+i+j ≤ n) (hd : d ≤ i) (he : e ≤ j)
    (hd' : (d:ℝ) ≤ i*(1-p)) (he' : (e:ℝ) ≤ j*(1-p)) :
    gap h (post p t i d) (post p s j e) ≤ gap h (post p s i d) (post p t j e) := by
  induction h generalizing i j d e with
  | zero =>
    rw [gap_zero, gap_zero]
    exact sub_le_sub (post_shift hs hst hd') (post_shift hs hst he')
  | succ h ih =>
    have leg : ∀ a b c f : ℕ, h+1+a+b ≤ n → c ≤ a → f ≤ b →
        (c:ℝ) ≤ a*(1-p) → (f:ℝ) ≤ b*(1-p) →
        bonus h (post p t a c) (post p s b f) ≤ bonus h (post p s a c) (post p t b f) := by
      intro a b c f hab hc hf hc' hf'
      apply bonus_le (post_ok hp hp' (hs.trans_le hst) hc)
        (post_ok hp hp' hs hc) (post_ok hp hp' (hs.trans_le hst) hf) (post_shift hs hst hc')
      · rw [post_win, post_win]
        apply max_le_max_right
        apply ih _ _ _ _ (by omega) (by omega) hf _ hf'
        push_cast
        linarith
      · rw [post_fail, post_fail]
        by_cases hz : ((c+1:ℕ):ℝ) ≤ ((a+1:ℕ):ℝ)*(1-p)
        · exact max_le_max_right _ (ih _ _ _ _ (by omega) (by omega) hf hz hf')
        · have hz' := safe h (a+1) b (c+1) f (by omega) (by omega) (by omega) hf
            (lt_of_not_ge hz) hf'
          exact max_le (hz'.trans (le_max_right _ _)) (le_max_right _ _)
    rw [step h (post_ok hp hp' (hs.trans_le hst) hd) (post_ok hp hp' hs he),
      step h (post_ok hp hp' hs hd) (post_ok hp hp' (hs.trans_le hst) he)]
    exact sub_le_sub (leg i j d e ht hd he hd' he') (leg j i e d (by omega) he hd he' hd')

end BerryLattice

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The matched-history argument and posterior notation are from
-- TommyMaHaoKun's Posterior comparisons for Berry's two-armed bandit conjecture.
namespace BerryLattice
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit

/-- Only the distance to the first strictly higher count matters. -/
private def Separated (N : ℕ) (u δ : ℝ) : Prop :=
  ∀ i d : ℕ, 1 ≤ i → 2*i < N → d ≤ i → (i:ℝ)*u < d → (i:ℝ)*u+δ ≤ d

private lemma square_mono {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 < z) :
    x^2 * (z+y) ≤ y^2 * (z+x) := by
  have he : y^2*(z+x)-x^2*(z+y) = (y-x)*(z*(x+y)+x*y) := by ring
  have hn : 0 ≤ y := hx.trans hy
  rw [← sub_nonneg,he]
  exact mul_nonneg (sub_nonneg.mpr hy) (by positivity)

private lemma budget {N t u δ i j h : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hi : 1 ≤ i)
    (hij : i < j) (hh : 0 ≤ h) (hn : h+i+j ≤ N)
    (cap : u*(N-2)^2 ≤ 4*δ*(t+N-1)) :
    u*(j-i)*h ≤ δ*(t+j+h) := by
  have hmono := square_mono (x := j+h-1) (y := N-2) (z := t+1)
    (by linarith) (by linarith) (by linarith)
  have sq : 4*(j-i)*h ≤ (j+h-1)^2 := by
    linarith only [sq_nonneg (j-h-1),mul_nonneg (sub_nonneg.mpr hi) hh]
  apply le_of_mul_le_mul_right _ (show 0 < 4*(t+N-1) by linarith)
  linarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ t+j+h by linarith),
    mul_le_mul_of_nonneg_left hmono hu.le,
    mul_le_mul_of_nonneg_left sq (show 0 ≤ u*(t+N-1) from mul_nonneg hu.le (by linarith))]

private lemma cross_bound {p s t δ i j h d e : ℝ} (hp : 0 < 1-p)
    (hs : 0 < s) (hst : s ≤ t) (hi : 1 ≤ i) (hij : i < j)
    (hh : 0 ≤ h) (hd : i*(1-p)+δ ≤ d) (he : e ≤ j*(1-p))
    (cap : (1-p)*(j-i)*h ≤ δ*(t+j+h)) :
    ((1-p)*s+e)*(t+i+h) ≤ ((1-p)*t+d)*(s+j+h) := by
  have ht := hs.trans_le hst
  have hd' : 0 ≤ δ := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < t+j+h by linarith)
    exact le_trans (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hij.le)) hh) cap
  have kg : ((1-p)*t+e)*(t+i+h) ≤ ((1-p)*t+d)*(t+j+h) := by
    linarith only [cap,mul_le_mul_of_nonneg_right hd (show 0 ≤ t+j+h by linarith),
      mul_le_mul_of_nonneg_right he (show 0 ≤ t+i+h by linarith)]
  have z : ((1-p)*s+e)*(t+j+h) ≤ ((1-p)*t+e)*(s+j+h) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hst)
      (sub_nonneg.mpr (show e ≤ (j+h)*(1-p) by nlinarith))]
  apply le_of_mul_le_mul_right _ (show 0 < t+j+h by linarith)
  linarith only [mul_le_mul_of_nonneg_right kg (show 0 ≤ s+j+h by linarith),
    mul_le_mul_of_nonneg_right z (show 0 ≤ t+i+h by linarith)]

private lemma fixed_order (n : ℕ) {p : ℝ} {A B : Arm} (hp : 0 < p) (hp' : p < 1)
    (ha : valid A) (hb : valid B) (hma : mean A ≤ p) (hmb : p ≤ mean B)
    (base : 0 ≤ gap n (prior p (mass B)) (prior p (mass A))) :
    gap n A B ≤ 0 := by
  have h₁ := weak_at_mass n ha hb (prior_ok hp hp' ha.mass_pos) (prior_mass ..).symm
    (by rwa [prior_mean p ha.mass_pos])
  have h₂ := weak_at_mass n (prior_ok hp hp' hb.mass_pos) (prior_ok hp hp' ha.mass_pos)
    hb (prior_mass ..) (by rwa [prior_mean p hb.mass_pos])
  rw [gap_neg n (prior p (mass A)) B] at h₂
  linarith

private theorem separated_prior (N : ℕ) (p δ s t : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hδ : 0 < δ)
    (sep : Separated N (1-p) δ)
    (bound : (1-p)*((N:ℝ)-2)^2 ≤ 4*δ*(t+N-1)) :
    0 ≤ gap N (prior p s) (prior p t) := by
  have hu := sub_pos.mpr hp'
  suffices aux : ∀ n ≤ N, ∀ x y : ℝ, 0 < x → x ≤ y → t ≤ y →
      0 ≤ gap n (prior p x) (prior p y) from aux N le_rfl s t hs hst le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x y hx hxy hty
    have hy := hx.trans_le hxy
    have safe : ∀ h i j d e : ℕ, h+i+j ≤ n → h < n → d ≤ i → e ≤ j →
        (i:ℝ)*(1-p) < d → (e:ℝ) ≤ j*(1-p) → gap h (post p y i d) (post p x j e) ≤ 0 := by
      intro h i j d e hc hh hd he hi hj
      have ha := post_ok hp hp' hy hd
      have hb := post_ok hp hp' hx he
      rcases le_or_gt (x+(j:ℝ)) (y+i) with ord | inv
      · apply fixed_order h hp hp' ha hb
        · unfold mean
          rw [post_mass, div_le_iff₀ (by positivity)]
          dsimp only [post]
          linarith
        · unfold mean
          rw [post_mass, le_div_iff₀ (by positivity)]
          dsimp only [post]
          linarith
        · rw [post_mass,post_mass]
          exact ih h hh (by omega) _ _ (by positivity) ord (by linarith)
      have hij : (i:ℝ) < j := by linarith
      have hjn : i < j := by exact_mod_cast hij
      have hdi : 0 < (d:ℝ) := (mul_nonneg (Nat.cast_nonneg _) hu.le).trans_lt hi
      have hdn : 0 < d := by exact_mod_cast hdi
      have hii : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have e' := sep i d (by omega) (by omega) hd hi
      have cap := budget hy hu hii hij (Nat.cast_nonneg (α:=ℝ) h)
        (show (h:ℝ)+i+j ≤ N by exact_mod_cast (hc.trans hn))
        (le_trans bound (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      have key := cross_bound hu hx hxy hii hij (Nat.cast_nonneg (α:=ℝ) h) e' hj cap
      have self := gap_self h (post p x j e)
      refine le_trans (aligned h ha hb hb ?_ ?_) self.le
      · simpa only [post_mass] using inv.le
      rw [post_mass,post_mass]
      exact key
    have cmp := histories_fixed hp hp' hx hxy safe n 0 0 0 0 (by omega) le_rfl le_rfl
      (by simp) (by simp)
    have z (r : ℝ) : post p r 0 0 = prior p r := by simp [post,prior]
    rw [z,z,gap_neg n (prior p x) (prior p y)] at cmp
    linarith

end BerryLattice

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryLattice
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap)

private theorem real_window (N : ℕ) (a b c d p δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hm : a+b ≤ c+d)
    (hl : c/(c+d) ≤ p) (hu : p ≤ a/(a+b)) (hδ : 0 < δ)
    (sep : Separated N (1-p) δ)
    (bound : (1-p)*((N:ℝ)-2)^2 ≤ 4*δ*(c+d+N-1)) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  have hp := lt_of_lt_of_le (show 0 < c/(c+d) by positivity) hl
  have hp1 := lt_of_le_of_lt hu ((div_lt_one (by positivity)).mpr (show a < a+b by linarith))
  have hf := sub_pos.mpr hp1
  have h := separated_prior N p δ (a+b) (c+d) hp hp1 (by positivity) hm hδ sep bound
  have hpa := (le_div_iff₀ (by positivity : 0 < a+b)).mp hu
  have hpc := (div_le_iff₀ (by positivity : 0 < c+d)).mp hl
  have u := monotone_gap N (p*(a+b)) ((1-p)*(a+b)) a b (p*(c+d)) ((1-p)*(c+d))
    (by positivity) hb (by positivity) (by positivity) hpa (by linarith)
  have v := monotone_gap N c d (p*(c+d)) ((1-p)*(c+d)) a b hc
    (by positivity) ha hb hpc (by linarith)
  rw [swap_gap N c d _ _,swap_gap N (p*(c+d)) ((1-p)*(c+d)) _ _] at v
  exact sub_nonneg.mp ((h.trans u).trans (neg_le_neg_iff.mp v))

private def Resonant (n : ℕ) (u t : ℝ) : Prop :=
  ∃ i m : ℕ, 1 ≤ i ∧ 2 * i < n ∧ m ≤ i ∧ (i : ℝ) * u < m ∧
    4 * ((m : ℝ) - (i : ℝ) * u) * (t + n - 1) < u * ((n : ℝ) - 2) ^ 2

private theorem not_resonant_imp (k : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hm : a + b ≤ c + d) (he : c / (c + d) ≤ a / (a + b))
    (hk : 2 ≤ k) (hnr : ¬ Resonant (k + 1) (1 - c / (c + d)) (c + d)) :
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d := by
  let N : ℕ := k + 1
  let u : ℝ := 1 - c / (c + d)
  let t : ℝ := c + d
  have hp : 0 < c / (c + d) := by positivity
  have hp1 : c / (c + d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hu : 0 < u := sub_pos.mpr hp1
  have hden : 0 < 4 * (t + N - 1) := by unfold t N; push_cast; linarith
  have hN : (2 : ℝ) < N := by unfold N; exact_mod_cast (by omega : 2 < k + 1)
  let δ : ℝ := u * ((N : ℝ) - 2) ^ 2 / (4 * (t + N - 1))
  have hδ : 0 < δ := div_pos (mul_pos hu (pow_pos (sub_pos.mpr hN) _)) hden
  have heq_eq : 4 * δ * (t + N - 1) = u * ((N : ℝ) - 2) ^ 2 := by
    rw [mul_comm 4 δ, mul_assoc]
    exact div_mul_cancel₀ _ hden.ne'
  have heq : (1 - c / (c + d)) * ((N : ℝ) - 2) ^ 2 ≤ 4 * δ * (c + d + N - 1) := by
    change u * ((N : ℝ) - 2) ^ 2 ≤ 4 * δ * (t + N - 1)
    linarith
  have sep : Separated N u δ := by
    intro i m hi h2i hm_le hlt
    by_contra! hbad
    apply hnr
    refine ⟨i, m, hi, h2i, hm_le, hlt, ?_⟩
    have hdiff : (m : ℝ) - (i : ℝ) * u < δ := by linarith
    change 4 * ((m : ℝ) - (i : ℝ) * u) * (t + N - 1) < u * ((N : ℝ) - 2) ^ 2
    linarith only [heq_eq, mul_lt_mul_of_pos_right hdiff hden]
  exact real_window N a b c d (c / (c + d)) δ ha hb hc hd hm le_rfl he hδ sep heq

end BerryLattice

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Bellman recursion from the OMA statement. The value of a free
-- observation is used in TommyMaHaoKun's posterior-comparison paper.
namespace BerryInformation
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

private abbrev V (n : ℕ) (A B : Arm) := value n A.1 A.2 B.1 B.2
private abbrev E (A : Arm) (f : Arm → ℝ) := mean A*f (win A)+(1-mean A)*f (fail A)
private abbrev first (n : ℕ) (A B : Arm) := mean A + E A (fun X => V n X B)
private abbrev second (n : ℕ) (A B : Arm) := mean B + E B (fun Y => V n A Y)

private lemma left_eq (n : ℕ) {A : Arm} (ha : valid A) (B : Arm) :
    pullFirst n A.1 A.2 B.1 B.2 = first n A B := by
  have q : A.2/(A.1+A.2) = 1-mean A := by
    unfold mean mass
    have := add_pos ha.1 ha.2
    field_simp
    ring
  unfold pullFirst first E V
  rw [q]
  unfold mean mass win fail
  dsimp
  ring

private lemma right_eq (n : ℕ) (A : Arm) {B : Arm} (hb : valid B) :
    pullSecond n A.1 A.2 B.1 B.2 = second n A B := by
  have q : B.2/(B.1+B.2) = 1-mean B := by
    unfold mean mass
    have := add_pos hb.1 hb.2
    field_simp
    ring
  unfold pullSecond second E V
  rw [q]
  unfold mean mass win fail
  dsimp
  ring

private lemma bellman (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    V (n+1) A B = max (first n A B) (second n A B) := by
  rw [← left_eq n ha B,← right_eq n A hb]
  rfl

private lemma average (A : Arm) (ha : valid A) : E A mean = mean A := by
  unfold E mean mass
  simp only [win,fail]
  have := add_pos ha.1 ha.2
  rw [show A.1+1+A.2=A.1+A.2+1 by ring,show A.1+(A.2+1)=A.1+A.2+1 by ring]
  field_simp
  ring

private lemma commute (A B : Arm) (f : Arm → Arm → ℝ) :
    E A (fun X => E B (fun Y => f X Y)) = E B (fun Y => E A (fun X => f X Y)) := by
  unfold E
  ring

private lemma expect_le {A : Arm} (ha : valid A) {f g : Arm → ℝ}
    (h : ∀ X, valid X → f X ≤ g X) : E A f ≤ E A g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _ ha.win_ok) ha.mean_pos.le)
    (mul_le_mul_of_nonneg_left (h _ ha.fail_ok) (sub_nonneg.mpr ha.mean_lt.le))

private lemma E_add (A : Arm) (f g : Arm → ℝ) :
    E A (fun X => f X + g X) = E A f + E A g := by unfold E; ring

private lemma E_const (A : Arm) (r : ℝ) : E A (fun _ => r) = r := by unfold E; ring

private lemma play_second (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    (n:ℝ) * mean B ≤ V n A B := by
  induction n generalizing B with
  | zero => simp [V,value]
  | succ n ih =>
    rw [bellman _ ha hb]
    refine le_trans ?_ (le_max_right _ _)
    have h := expect_le hb (f:=fun Y => (n:ℝ)*mean Y) (g:=fun Y => V n A Y)
      (fun _ hY => ih hY)
    have a := average _ hb
    unfold second E at *
    rw [Nat.cast_succ]
    linarith only [h, congrArg (fun x => (n:ℝ)*x) a]

private theorem free (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    V n A B ≤ E B (fun Y => V n A Y) := by
  induction n generalizing A B with
  | zero => simp [V,value,E]
  | succ n ih =>
    rw [bellman n ha hb]
    apply max_le
    · refine le_trans ?_ (expect_le hb (f:=fun Y => first n A Y)
        (fun Y hY => by rw [bellman n ha hY]; exact le_max_left _ _))
      unfold first
      rw [E_add, E_const, ← commute A B (V n)]
      exact add_le_add le_rfl (expect_le ha (fun _ hX => ih hX hb))
    · refine le_trans ?_ (expect_le hb (f:=fun Y => second n A Y)
        (fun Y hY => by rw [bellman n ha hY]; exact le_max_right _ _))
      unfold second
      rw [E_add,average _ hb]
      exact add_le_add le_rfl (expect_le hb (fun _ hY => ih ha hY))

private theorem ordered (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : V n A B ≤ V n C B := by
  induction n generalizing A B C with
  | zero => exact le_rfl
  | succ n ih =>
    have hu := (imp.mean_lt ha hc).le
    rw [bellman n ha hb,bellman n hc hb]
    apply max_le_max
    · apply add_le_add hu
      exact OMA.R_finance_berry_two_armed_bandit_R3.avg_le ha.mean_pos.le ha.mean_lt.le hu
        (ih ha.win_ok hb hc.win_ok imp.up) (ih ha.fail_ok hb hc.fail_ok imp.down)
        (ih hc.fail_ok hb hc.win_ok (win_fail C))
    exact add_le_add le_rfl (expect_le hb (fun _ hY => ih ha hY hc imp))

private theorem gain_cap (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap n A B ≤ mean A-mean B + mean A*(V n (win A) B - (n:ℝ)*mean B) := by
  have order : improves (fail A) A := ⟨le_rfl,le_add_of_nonneg_right zero_le_one,
    Or.inr (lt_add_of_pos_right _ one_pos)⟩
  have small := ordered n ha.fail_ok hb ha order
  have full := free n ha hb
  have zero := play_second n ha hb
  unfold gap
  rw [left_eq n ha B,right_eq n A hb]
  change mean A + (mean A*V n (win A) B+(1-mean A)*V n (fail A) B) -
    (mean B+ E B (fun Y => V n A Y)) ≤ _
  linarith only [full,mul_le_mul_of_nonneg_left small (sub_nonneg.mpr ha.mean_lt.le),
    mul_le_mul_of_nonneg_left zero ha.mean_pos.le]

end
end BerryInformation


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The Bellman gap and its exchange and strict monotonicity lemmas are from
-- @TommyMaHaoKun (see the pinned source in prepare.py).
-- Motivated by first-failure decompositions in that work and LTS note 3251680.
namespace BerryRuns
open BerryCrossing
noncomputable section

/-- Total clipped advantage against successive successes of the opponent.
The horizon N counts all pulls, including the initial decision. -/
private def reserve : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 0
  | n+1, A, B => max (gap n A B) 0 + mean B * reserve n A (win B)

/-- Comparison by playing through a run of successes. -/
private def score : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 1
  | n+1, A, B => mean A * score n (win A) B + (1-mean A) * reserve n (fail A) B

/-- The part of the score that is common to both assignments. -/
private def core (n : ℕ) (A B : Arm) : ℝ := score n A B - reserve n A B

private lemma stay (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : 0 < gap n A (win B)) : 0 < gap (n+1) A B := by
  have h' : 0 < gap n A B := by
    have e := gap_strict n hb ha hb.win_ok (won B)
    rw [gap_neg n A B,gap_neg n A (win B)] at e
    linarith
  have hw := h'.trans (gap_strict n ha hb ha.win_ok (won A))
  have hf := gap_strict n hb.fail_ok ha hb.win_ok (win_fail B)
  have hn : gap n (win B) A < 0 := by rw [gap_neg]; exact neg_neg_of_pos h
  rw [step n ha hb]
  unfold bonus mix
  rw [max_eq_right hn.le,max_eq_right (hf.trans hn).le,mul_zero,mul_zero,add_zero,
    sub_zero,max_eq_left hw.le]
  exact add_pos_of_pos_of_nonneg (mul_pos ha.mean_pos hw)
    (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (le_max_right _ _))

private lemma reserve_nn (n : ℕ) (A : Arm) {B : Arm} (hb : valid B) : 0 ≤ reserve n A B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve]
    exact add_nonneg (le_max_right _ _) (mul_nonneg hb.mean_pos.le (ih hb.win_ok))

private lemma score_nn (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) : 0 ≤ score n A B := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    exact add_nonneg (mul_nonneg ha.mean_pos.le (ih ha.win_ok))
      (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (reserve_nn _ _ hb))

private theorem reserve_pos (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    0 < reserve (n+1) A B ↔ 0 < gap n A B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve]
    constructor
    · intro hg
      by_contra! hle
      have hw : reserve (n+1) A (win B) ≤ 0 :=
        le_of_not_gt (fun h => hle.not_gt (stay n ha hb ((ih hb.win_ok).mp h)))
      rw [max_eq_right hle,zero_add] at hg
      exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos hb.mean_pos.le hw)
    intro h
    exact add_pos_of_pos_of_nonneg (h.trans_le (le_max_left _ _))
      (mul_nonneg hb.mean_pos.le (reserve_nn _ _ hb.win_ok))

private lemma core_rec (n : ℕ) (A B : Arm) :
    core (n+2) A B = bonus n A B - max (gap (n+1) A B) 0 +
      mean B * core (n+1) A (win B) + mean A * core (n+1) (win A) B -
      mean A * mean B * core n (win A) (win B) := by
  unfold core bonus mix
  simp only [score,reserve]
  ring

private lemma core_swap (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    core n A B = core n B A := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    match n with
    | 0 => simp [core,score,reserve]
    | 1 =>
      simp only [core,score,reserve,gap_zero,mul_one,mul_zero,add_zero]
      rcases le_total (mean A) (mean B) with e|e
      · rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
      rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e)]; ring
    | n+2 =>
      rw [core_rec n A B,core_rec n B A,
        ih (n+1) (by omega) ha hb.win_ok,ih (n+1) (by omega) ha.win_ok hb,
        ih n (by omega) ha.win_ok hb.win_ok, gap_neg (n+1) A B]
      have ex := step n ha hb
      rcases le_total 0 (gap (n+1) A B) with e|e
      · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e)]
        linarith only [ex]
      rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)]
      linarith only [ex]

private lemma score_diff (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score n A B - score n B A = reserve n A B - reserve n B A := by
  have h := core_swap n ha hb
  unfold core at h
  linarith

private lemma reserve_zero (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : gap n A B ≤ 0) : reserve (n+1) A B = 0 :=
  le_antisymm (le_of_not_gt (fun e => h.not_gt ((reserve_pos n ha hb).mp e))) (reserve_nn _ _ hb)

private theorem score_order (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) B A ≤ score (n+1) A B ↔ 0 ≤ gap n A B := by
  rw [← sub_nonneg, score_diff _ ha hb]
  constructor
  · intro h
    by_contra! neg
    have hrev := (reserve_pos n hb ha).mpr (by rw [gap_neg]; exact neg_pos.mpr neg)
    rw [reserve_zero n ha hb neg.le] at h
    linarith
  intro h
  rw [reserve_zero n hb ha (by rw [gap_neg]; exact neg_nonpos.mpr h), sub_zero]
  exact reserve_nn _ _ hb

private theorem clipped (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B = max (score n A B - score n B A) 0 := by
  rw [score_diff n ha hb]
  cases n with
  | zero => simp [reserve]
  | succ n =>
    rcases le_total (gap n A B) 0 with h | h
    · rw [reserve_zero n ha hb h,max_eq_right (by linarith [reserve_nn (n+1) B ha])]
    rw [reserve_zero n hb ha (by rw [gap_neg]; exact neg_nonpos.mpr h),sub_zero,
      max_eq_left (reserve_nn _ _ hb)]

private lemma score_ge (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B ≤ score n A B := by
  rw [clipped n ha hb]
  exact max_le (sub_le_self _ (score_nn n hb ha)) (score_nn n ha hb)

private lemma reserve_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : reserve n A B ≤ reserve n C B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve,reserve]
    exact add_le_add (max_le_max_right _ (gap_strict n ha hb hc imp).le)
      (mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le)

private lemma score_win (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n (fail A) B ≤ score n (win A) B :=
  (reserve_mono n ha.fail_ok hb ha.win_ok (win_fail A)).trans (score_ge n ha.win_ok hb)

private theorem score_update (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B = mean A * score n (win A) B +
      (1-mean A) * max (score n (fail A) B - score n B (fail A)) 0 := by
  rw [score,clipped n ha.fail_ok hb]

end
end BerryRuns

namespace BerryAllowance
open BerryCrossing
private noncomputable abbrev run (p s : ℝ) (i : ℕ) := post p s i 0
end BerryAllowance

namespace BerryRuns
open BerryCrossing
open BerryAllowance (run)
private lemma run_nil (p s : ℝ) : run p s 0 = prior p s := by simp [run,prior,post]

private lemma run_step (p s : ℝ) (i : ℕ) : win (run p s i) = run p s (i+1) :=
  post_win p s i 0

private lemma step_loss {h : ℕ} {A B C D : Arm}
    (ha : valid A) (hb : valid B) (hc : valid C) (hd : valid D)
    (ho : mean A ≤ mean C)
    (step : score h (win A) B ≤ score h (win C) D)
    (bad : score (h+1) C D < score (h+1) A B) :
    0 < reserve h (fail A) B ∧ reserve h (fail C) D < reserve h (fail A) B ∧
    (mean C-mean A)*(score h (win A) B-reserve h (fail A) B) <
      (1-mean C)*(reserve h (fail A) B-reserve h (fail C) D) := by
  rw [score,score] at bad
  have e : (mean C-mean A)*(score h (win A) B-reserve h (fail A) B) <
      (1-mean C)*(reserve h (fail A) B-reserve h (fail C) D) := by
    linarith only [bad,mul_le_mul_of_nonneg_left step hc.mean_pos.le]
  have u := mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr (score_win h ha hb))
  have cmp := sub_pos.mp (pos_of_mul_pos_right (u.trans_lt e) (sub_nonneg.mpr hc.mean_lt.le))
  have hz : 0 ≤ reserve h (fail C) D := by
    -- The sign follows from positivity of the second assignment.
    exact reserve_nn _ _ hd
  exact ⟨hz.trans_lt cmp,cmp,e⟩

end BerryRuns

namespace BerryRuns
open BerryCrossing
open BerryAllowance (run)
private lemma probability_shift (p s t : ℝ) (i : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (mean (run p s i)-mean (run p t i)) * (s*(t+i)) =
      (1-mean (run p s i)) * (i*(t-s)) := by
  unfold run mean
  rw [post_mass,post_mass]
  simp only [post,Nat.cast_zero,sub_zero]
  field_simp
  ring

end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The value Lipschitz estimate is also in the posterior-comparisons paper
-- of TommyMaHaoKun. Here the two recursions are compared in centered units.
namespace BerryRuns
open BerryCrossing
open BerryInformation
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

private lemma V_swap (n : ℕ) (A B : Arm) : V n A B = V n B A :=
  OMA.R_finance_berry_two_armed_bandit_R3.swap_value n A.1 A.2 B.1 B.2

private lemma score_le_one (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score n A B ≤ 1 := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    have h := ih ha.win_ok
    have g := (score_ge n ha.fail_ok hb).trans (ih ha.fail_ok)
    linarith only [mul_le_mul_of_nonneg_left h ha.mean_pos.le,
      mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ha.mean_lt.le)]

/-- Value if arm A is required until its first failure (or exhaustion).
The remaining horizon is then played optimally. -/
private def commit : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 0
  | n+1, A, B => mean A*(1+commit n (win A) B) +
      (1-mean A)*V n (fail A) B

private theorem regret (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n B A = V n A B - commit n A B := by
  induction n generalizing A with
  | zero => simp [reserve,V,value,commit]
  | succ n ih =>
    rw [reserve,commit,bellman n ha hb, gap_neg n A B,ih ha.win_ok]
    have e : gap n A B = first n A B-second n A B := by
      unfold gap
      rw [left_eq n ha B,right_eq n A hb]
    rw [e]
    have rem : max (first n A B) (second n A B) =
        first n A B + max (-(first n A B-second n A B)) 0 := by
      rcases le_total (first n A B) (second n A B) with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))];ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),add_zero]
    rw [rem]
    unfold first E
    ring

private lemma commit_bounds (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    commit n A B ≤ V n A B ∧ V n A B ≤ 1+commit n A B := by
  have low := reserve_nn n B ha
  have high := (score_ge n hb ha).trans (score_le_one n hb ha)
  rw [regret n ha hb] at low high
  exact ⟨by linarith,by linarith⟩

private lemma passive_order (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (h : improves B D) : commit n A B ≤ commit n A D := by
  induction n generalizing A with
  | zero => exact le_rfl
  | succ n ih =>
    rw [commit,commit,V_swap n (fail A) B,V_swap n (fail A) D]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih ha.win_ok)) ha.mean_pos.le)
      (mul_le_mul_of_nonneg_left (ordered n hb ha.fail_ok hd h) (sub_nonneg.mpr ha.mean_lt.le))

private lemma active_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : commit n A B ≤ commit n C B := by
  induction n generalizing A C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [commit,commit]
    have pair := ordered n hc.fail_ok hb hc.win_ok (win_fail C)
    exact OMA.R_finance_berry_two_armed_bandit_R3.avg_le ha.mean_pos.le ha.mean_lt.le
      (h.mean_lt ha hc).le (add_le_add le_rfl (ih ha.win_ok hc.win_ok h.up))
      (ordered n ha.fail_ok hb hc.fail_ok h.down)
      (pair.trans (commit_bounds n hc.win_ok hb).2)

private def slack (n : ℕ) (A B : Arm) : ℝ := V n A B - n*mean A
private def kept (n : ℕ) (A B : Arm) : ℝ := commit n A B - n*mean A

private lemma slack_step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    slack (n+1) A B = max (E A (fun X => slack n X B))
      (mean B-mean A + E B (fun Y => slack n A Y)) := by
  unfold slack
  rw [bellman n ha hb,← max_sub_sub_right,Nat.cast_succ]
  have e := average A ha
  unfold first second E at *
  congr 1
  · linear_combination (n:ℝ)*e
  ring

private lemma kept_step (n : ℕ) {A : Arm} (ha : valid A) (B : Arm) :
    kept (n+1) A B = mean A * kept n (win A) B + (1-mean A)*slack n (fail A) B := by
  unfold kept slack
  rw [commit,Nat.cast_succ]
  have e := average A ha
  unfold E at e
  linear_combination (n:ℝ)*e

private lemma decreasing_mix {p q u v w z : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hpq : p ≤ q)
    (h₁ : w ≤ u) (h₂ : z ≤ v) (h₃ : w ≤ z) :
    q*w+(1-q)*z ≤ p*u+(1-p)*v := by
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h₃)]

private lemma slack_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : slack n C B ≤ slack n A B := by
  induction n generalizing A B C with
  | zero => simp [slack,V,value]
  | succ n ih =>
    rw [slack_step n ha hb,slack_step n hc hb]
    have hm := (h.mean_lt ha hc).le
    exact max_le_max
      (decreasing_mix ha.mean_pos.le ha.mean_lt.le hm
        (ih ha.win_ok hb hc.win_ok h.up) (ih ha.fail_ok hb hc.fail_ok h.down)
        (ih hc.fail_ok hb hc.win_ok (win_fail C)))
      (add_le_add (sub_le_sub le_rfl hm) (expect_le hb (fun _ hy => ih ha hy hc h)))

private lemma kept_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : kept n C B ≤ kept n A B := by
  induction n generalizing A C with
  | zero => simp [kept,commit]
  | succ n ih =>
    rw [kept_step n ha,kept_step n hc]
    refine decreasing_mix ha.mean_pos.le ha.mean_lt.le (h.mean_lt ha hc).le
      (ih ha.win_ok hc.win_ok h.up) (slack_order n ha.fail_ok hb hc.fail_ok h.down) ?_
    apply le_trans _ (slack_order n hc.fail_ok hb hc.win_ok (win_fail C))
    exact sub_le_sub (commit_bounds n hc.win_ok hb).1 le_rfl

private lemma V_lip (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : V n C B - V n A B ≤ n*(mean C-mean A) := by
  have e := slack_order n ha hb hc h
  unfold slack at e
  linarith only [e]

private lemma commit_lip (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : commit n C B - commit n A B ≤ n*(mean C-mean A) := by
  have e := kept_order n ha hb hc h
  unfold kept at e
  linarith only [e]

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryInformation
noncomputable section

private lemma avg_prior (p r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    p*mean (win (prior p r))+(1-p)*mean (fail (prior p r)) = p := by
  have e := average _ (prior_ok hp hp1 hr)
  unfold E at e
  rwa [prior_mean p hr] at e

/-- An upper arm with the larger success parameter and the smaller failure
parameter bounds the effect of either change after a common first draw. -/
private lemma fresh_bound (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    let U := (p*t,(1-p)*s)
    valid U ∧ improves (prior p s) U ∧ improves (prior p t) U ∧
    p*mean (win U)+(1-p)*mean (fail U) - p ≤ p*(t-s) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  have e := mul_lt_mul_of_pos_left hst hp
  have f := mul_lt_mul_of_pos_left hst hu
  refine ⟨⟨mul_pos hp ht,mul_pos hu hs⟩,⟨e.le,le_rfl,Or.inl e⟩,
    ⟨le_rfl,f.le,Or.inr f⟩,?_⟩
  have h0 : 0 < p*t+(1-p)*s+1 := by positivity
  rw [mean,mean,win_mass,fail_mass]
  simp only [mass,win,fail]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,sub_le_iff_le_add,div_le_iff₀ h0]
  have w := mul_nonneg (show 0 ≤ p*(t-s) by exact mul_nonneg hp.le (sub_nonneg.mpr hst.le))
    (show 0 ≤ p*t+(1-p)*s by positivity)
  linarith only [w,mul_nonneg hp.le (show 0 ≤ p*(t-s) from
    mul_nonneg hp.le (sub_nonneg.mpr hst.le))]

private lemma fresh_V (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    V n (prior p s) B - V n (prior p t) B ≤ (n:ℝ)*(p*(t-s)) := by
  have ht := hs.trans hst
  have hn := sub_pos.mpr hp1
  have hu : 0 ≤ p*(t-s) := mul_nonneg hp.le (sub_nonneg.mpr hst.le)
  obtain ⟨hv,x,y,h⟩ := fresh_bound p s t hp hp1 hs hst
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n generalizing B with
  | zero => simp [V,OMA.S_finance_berry_two_armed_bandit.value]
  | succ n ih =>
    have dif : first n (prior p s) B - first n (prior p t) B ≤ n*(p*(t-s)) := by
      have f := ordered n a.win_ok hb hv.win_ok x.up
      have g := ordered n a.fail_ok hb hv.fail_ok x.down
      have u := V_lip n b.win_ok hb hv.win_ok y.up
      have v := V_lip n b.fail_ok hb hv.fail_ok y.down
      unfold first E
      rw [prior_mean p hs,prior_mean p ht]
      linarith only [mul_le_mul_of_nonneg_left u hp.le,mul_le_mul_of_nonneg_left v hn.le,
        mul_le_mul_of_nonneg_left f hp.le,mul_le_mul_of_nonneg_left g hn.le,
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
        congrArg (fun z => (n:ℝ)*z) (avg_prior p t hp hp1 ht)]
    have other : second n (prior p s) B - second n (prior p t) B ≤ n*(p*(t-s)) := by
      unfold second E
      linarith only [mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le,
        mul_le_mul_of_nonneg_left (ih hb.fail_ok) (sub_nonneg.mpr hb.mean_lt.le)]
    rw [bellman n a hb,bellman n b hb,sub_le_iff_le_add,Nat.cast_succ]
    exact max_le (by linarith only [dif,hu,le_max_left (first n (prior p t) B) (second n (prior p t) B)])
      (by linarith only [other,hu,le_max_right (first n (prior p t) B) (second n (prior p t) B)])

private lemma fresh_commit (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    commit n (prior p t) B - commit n (prior p s) B ≤ (n:ℝ)*(p*(t-s)) := by
  have ht := hs.trans hst
  have hn := sub_pos.mpr hp1
  have hu : 0 ≤ p*(t-s) := mul_nonneg hp.le (sub_nonneg.mpr hst.le)
  obtain ⟨hv,x,y,h⟩ := fresh_bound p s t hp hp1 hs hst
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  cases n with
  | zero => simp [commit]
  | succ n =>
    have f := active_order n b.win_ok hb hv.win_ok y.up
    have g := ordered n b.fail_ok hb hv.fail_ok y.down
    have u := commit_lip n a.win_ok hb hv.win_ok x.up
    have v := V_lip n a.fail_ok hb hv.fail_ok x.down
    rw [commit,commit,prior_mean p hs,prior_mean p ht,Nat.cast_succ]
    linarith only [hu,mul_le_mul_of_nonneg_left u hp.le,mul_le_mul_of_nonneg_left v hn.le,
      mul_le_mul_of_nonneg_left f hp.le,mul_le_mul_of_nonneg_left g hn.le,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
      congrArg (fun z => (n:ℝ)*z) (avg_prior p s hp hp1 hs)]

private lemma reserve_fresh (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    reserve n B (prior p s) - reserve n B (prior p t) ≤ 2*n*(p*(t-s)) := by
  rw [regret n (prior_ok hp hp1 hs) hb,regret n (prior_ok hp hp1 (hs.trans hst)) hb]
  linarith only [fresh_V n p s t hp hp1 hs hst hb,fresh_commit n p s t hp hp1 hs hst hb]

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryInformation
open BerryAllowance (run)
noncomputable section

private theorem right_change (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    {B : Arm} (hb : valid B) :
    reserve n (fail (run p t i)) B - reserve n (fail (run p s i)) B ≤
      n*(p*(t-s)) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  let Z : Arm := (p*t+i,(1-p)*s+1)
  let A := fail (run p t i)
  let C := fail (run p s i)
  have az : valid Z := ⟨by dsimp [Z]; positivity,by dsimp [Z]; positivity⟩
  have aa : valid A := (post_ok hp hp1 ht (Nat.zero_le i)).fail_ok
  have ac : valid C := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have x : improves A Z := by
    simp only [improves,A,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hu
    exact ⟨le_rfl,by linarith,Or.inr (by linarith)⟩
  have y : improves C Z := by
    simp only [improves,C,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hp
    exact ⟨by linarith,le_rfl,Or.inl (by linarith)⟩
  have hz : mean Z-mean C ≤ p*(t-s) := by
    have eq : mass Z = mass C+p*(t-s) := by
      simp only [C,Z,fail,run,post,mass,Nat.cast_zero]
      ring
    have eq' : Z.1 = C.1 + p*(t-s) := by simp only [C,Z,fail,run,post,Nat.cast_zero];ring
    have hc : 1 ≤ mass C := by
      unfold C run
      rw [fail_mass,post_mass]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hdiff := mul_pos hp (sub_pos.mpr hst)
    change Z.1/mass Z-C.1/mass C ≤ _
    rw [sub_le_iff_le_add,div_le_iff₀ az.mass_pos]
    have h₁ := mul_le_mul_of_nonneg_left (show mass C ≤ mass Z by linarith)
      ac.mean_pos.le
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ mass Z by linarith) hdiff.le
    have eq'' : C.1/mass C * mass C=C.1 := div_mul_cancel₀ _ ac.mass_pos.ne'
    unfold mean at h₁
    linarith only [eq',eq'',h₁,h₂]
  have hr := reserve_mono n aa hb az x
  have hv := V_lip n ac hb az y
  have hl := passive_order n hb ac az y
  have eqz := regret n hb az
  have eqc := regret n hb ac
  rw [V_swap n B Z] at eqz
  rw [V_swap n B C] at eqc
  change reserve n A B-reserve n C B ≤ _
  linarith only [hr,hv,hl,eqz,eqc,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) n)]

private lemma margin_shift (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    reserve n (fail (run p t i)) (prior p s) - reserve n (fail (run p s i)) (prior p t) ≤
      3*n*(p*(t-s)) := by
  have u := right_change n p s t i hp hp1 hs hst (prior_ok hp hp1 hs)
  have a : valid (fail (run p s i)) := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have v := reserve_fresh n p s t hp hp1 hs hst a
  linarith only [u,v]

private lemma lower_wins (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    1-(n:ℝ)*(1-mean A) ≤ score n A B := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score,Nat.cast_succ]
    have up := (won A).mean_lt ha ha.win_ok
    have d : mean A*(1-mean (win A)) ≤ 1-mean A :=
      (mul_le_mul_of_nonneg_right ha.mean_lt.le (sub_nonneg.mpr ha.win_ok.mean_lt.le)).trans
        (by rw [one_mul];linarith)
    linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left (ih ha.win_ok) ha.mean_pos.le,
      mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (reserve_nn n (fail A) hb)]

private lemma first_wins (n : ℕ) (p s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    {B : Arm} (hb : valid B) :
    p*(1-(n:ℝ)*s) ≤ score n (prior p s) B := by
  cases n with
  | zero => simpa [score] using hp1.le
  | succ n =>
    have hi := prior_ok hp hp1 hs
    rw [score,prior_mean p hs,Nat.cast_succ]
    have down : 1-mean (win (prior p s)) ≤ s := by
      rw [mean_complement hi.win_ok,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1) ≤ s
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h : 1-((n:ℝ)+1)*s ≤ score n (win (prior p s)) B := by
      linarith only [lower_wins n hi.win_ok hb,mul_le_mul_of_nonneg_left down
        (Nat.cast_nonneg (α:=ℝ) n),hs]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ hb)))

private lemma score_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : score n A B ≤ score n C B := by
  induction n generalizing A C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [score,score]
    exact OMA.R_finance_berry_two_armed_bandit_R3.avg_le ha.mean_pos.le ha.mean_lt.le
      (h.mean_lt ha hc).le (ih ha.win_ok hc.win_ok h.up)
      (reserve_mono n ha.fail_ok hb hc.fail_ok h.down) (score_win n hc hb)

private theorem retained (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : 0 < reserve n (fail A) B) :
    score n B (fail A) ≤ score n (win A) B - reserve n (fail A) B := by
  have hc := clipped n ha.fail_ok hb
  have ord : score n (fail A) B ≤ score n (win A) B := by
    exact score_mono n ha.fail_ok hb ha.win_ok (win_fail A)
  have pos : 0 ≤ score n (fail A) B-score n B (fail A) := by
    by_contra! neg
    rw [max_eq_right neg.le] at hc
    exact h.ne' hc
  rw [max_eq_left pos] at hc
  linarith only [hc,ord]

end
end BerryRuns


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A secant proof for the Bernoulli interpolation in Yaming Yu,
-- Bernoulli 23(4B) (2017), 3685-3710, equation (41).
namespace BerryKernel
noncomputable section

private def blend (a x y : ℝ) := a*x+(1-a)*y
private def unit (x : ℝ) : Prop := 0 < x ∧ x < 1
private def Jensen (f : ℝ → ℝ) : Prop :=
  ∀ x y a : ℝ, unit x → unit y → 0 ≤ a → a ≤ 1 →
    f (blend a x y) ≤ blend a (f x) (f y)
private abbrev rise (p s : ℝ) := (p*s+1)/(s+1)
private abbrev fall (p s : ℝ) := p*s/(s+1)
private def update (s : ℝ) (f : ℝ → ℝ) (p : ℝ) :=
  blend p (f (rise p s)) (f (fall p s))

private lemma between {x y a : ℝ} (hx : unit x) (hy : unit y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    unit (blend a x y) := by
  unfold blend
  rcases le_total x y with e|e
  · have r := mul_nonneg ha (sub_nonneg.mpr e)
    have l := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr e)
    exact ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have r := mul_nonneg ha (sub_nonneg.mpr e)
  have l := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr e)
  exact ⟨by linarith [hy.1],by linarith [hx.2]⟩

private lemma blend_order {x y a u v : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    blend a x y ≤ blend a u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha1))

private lemma up {p s : ℝ} (hp : unit p) (hs : 0 < s) : unit (rise p s) := by
  obtain ⟨u,v⟩ := hp
  unfold rise
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩
private lemma down {p s : ℝ} (hp : unit p) (hs : 0 < s) : unit (fall p s) := by
  obtain ⟨u,v⟩ := hp
  unfold fall
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩

private lemma posterior_mean {p s : ℝ} (hs : 0 < s) : blend p (rise p s) (fall p s) = p := by
  unfold blend rise fall
  field_simp
  ring

private lemma secant {f : ℝ → ℝ} (hf : Jensen f) {x y s : ℝ} (hx : unit x) (hy : unit y)
    (hs : 0 < s) (le : x ≤ y) :
    f (rise x s)-f (fall x s) ≤ f (rise y s)-f (fall y s) := by
  let u := fall x s
  let v := rise y s
  have e : u < v := (div_lt_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr (by nlinarith)
  have ht : u ≤ fall y s := (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr
    (mul_le_mul_of_nonneg_right le hs.le)
  have hu : fall y s ≤ v := (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr
    (le_add_of_nonneg_right zero_le_one)
  let a := (fall y s-u)/(v-u)
  have d := sub_pos.mpr e
  have h0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) d.le
  have h1 : a ≤ 1 := (div_le_one d).mpr (by linarith)
  have heq : a*(v-u) = fall y s-u := div_mul_cancel₀ _ d.ne'
  have tot : rise x s + fall y s = v+u := by
    unfold u v rise fall
    ring
  have b1 : blend a v u = fall y s := by unfold blend; linarith only [heq]
  have b2 : blend a u v = rise x s := by unfold blend; linarith only [tot,heq]
  have inU := down hx hs
  have inV := up hy hs
  have i1 := hf v u a inV inU h0 h1
  have i2 := hf u v a inU inV h0 h1
  rw [b1] at i1
  rw [b2] at i2
  unfold blend at i1 i2
  change f (rise x s)-f u ≤ f v-f (fall y s)
  linarith only [i1,i2]

private def steeper (f g : ℝ → ℝ) : Prop :=
  ∀ x y, unit x → unit y → x ≤ y → g y - g x ≤ f y - f x

private def fork (s : ℝ) (f g : ℝ → ℝ) (p : ℝ) :=
  blend p (f (rise p s)) (g (fall p s))

private lemma fork_secant {f g : ℝ → ℝ} (hg : Jensen g) (inc : steeper f g)
    {x y s : ℝ} (hx : unit x) (hy : unit y) (hs : 0 < s) (h : x ≤ y) :
    f (rise x s)-g (fall x s) ≤ f (rise y s)-g (fall y s) := by
  have hxy : rise x s ≤ rise y s :=
    (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr (by nlinarith)
  linarith only [secant hg hx hy hs h,inc _ _ (up hx hs) (up hy hs) hxy]

private theorem fork_jensen {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) (inc : steeper f g) {s : ℝ} (hs : 0 < s) :
    Jensen (fork s f g) := by
  intro x y a hx hy ha ha1
  have z := between hx hy ha ha1
  have e1 : rise (blend a x y) s = blend a (rise x s) (rise y s) := by
    unfold rise blend; ring
  have e2 : fall (blend a x y) s = blend a (fall x s) (fall y s) := by
    unfold fall blend; ring
  unfold fork
  rw [e1,e2]
  refine (blend_order z.1.le z.2.le
    (hf _ _ _ (up hx hs) (up hy hs) ha ha1)
    (hg _ _ _ (down hx hs) (down hy hs) ha ha1)).trans ?_
  have hz : 0 ≤ (x-y)*((f (rise x s)-g (fall x s))-(f (rise y s)-g (fall y s))) := by
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (fork_secant hg inc hx hy hs h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (fork_secant hg inc hy hx hs h))
  unfold blend
  linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1)) hz]

private theorem fork_wider {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) (inc : steeper f g) {p s t : ℝ}
    (hp : unit p) (hs : 0 < s) (hst : s ≤ t) : fork t f g p ≤ fork s f g p := by
  have ht := hs.trans_le hst
  let a := (s+1)/(t+1)
  have h0 : 0 ≤ a := by unfold a; positivity
  have h1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have e1 : rise p t = blend a (rise p s) p := by
    unfold rise blend a; field_simp; ring
  have e2 : fall p t = blend a (fall p s) p := by
    unfold fall blend a; field_simp; ring
  have u := hg _ _ p (up hp hs) (down hp hs) hp.1.le hp.2.le
  rw [posterior_mean hs] at u
  have r : p ≤ rise p s := (le_div_iff₀ (by positivity : 0 < s+1)).mpr (by linarith [hp.2])
  have m : blend p (f p) (g p) ≤ blend p (f (rise p s)) (g (fall p s)) := by
    unfold blend at u ⊢
    linarith only [u,mul_le_mul_of_nonneg_left (inc _ _ hp (up hp hs) r) hp.1.le]
  unfold fork
  rw [e1,e2]
  refine (blend_order hp.1.le hp.2.le
    (hf _ _ _ (up hp hs) hp h0 h1) (hg _ _ _ (down hp hs) hp h0 h1)).trans ?_
  unfold blend at m ⊢
  linarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr h1)]

private theorem update_jensen {f : ℝ → ℝ} (hf : Jensen f) {s : ℝ} (hs : 0 < s) :
    Jensen (update s f) :=
  fork_jensen hf hf (fun _ _ _ _ _ => le_rfl) hs

private theorem wider {f : ℝ → ℝ} (hf : Jensen f) {p s t : ℝ}
    (hp : unit p) (hs : 0 < s) (hst : s ≤ t) : update t f p ≤ update s f p :=
  fork_wider hf hf (fun _ _ _ _ _ => le_rfl) hp hs hst

end
end BerryKernel


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryInformation
noncomputable section

/-- An improved opponent lowers the run score as well as its clipped advantage. -/
private theorem opponent (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (imp : improves B D) :
    score n A D ≤ score n A B ∧ reserve n A D ≤ reserve n A B := by
  induction n generalizing A with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have s : score (n+1) A D ≤ score (n+1) A B := by
      rw [score,score]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih ha.win_ok).1 ha.mean_pos.le)
        (mul_le_mul_of_nonneg_left (ih ha.fail_ok).2 (sub_nonneg.mpr ha.mean_lt.le))
    refine ⟨s,?_⟩
    rw [clipped _ ha hd,clipped _ ha hb]
    exact max_le_max (sub_le_sub s (score_mono _ hb ha hd imp)) le_rfl

private lemma prior_order {p q s : ℝ} (hs : 0 < s) (h : p < q) :
    improves (prior p s) (prior q s) := by
  have d := mul_lt_mul_of_pos_right h hs
  exact ⟨d.le,by change (1-q)*s ≤ (1-p)*s;linarith only [d],Or.inl d⟩

private lemma slopes (n : ℕ) {p q s : ℝ} (hp : 0 < p) (hq : q < 1)
    (hs : 0 < s) (h : p ≤ q) {B : Arm} (hb : valid B) :
    V n (prior q s) B - V n (prior p s) B ≤
      commit n (prior q s) B - commit n (prior p s) B := by
  rcases h.eq_or_lt with e|lt
  · simp [e]
  have a := prior_ok hp (lt.trans hq) hs
  have b := prior_ok (hp.trans lt) hq hs
  have w := (opponent n hb a b (prior_order hs lt)).2
  rw [regret _ b hb,regret _ a hb] at w
  linarith only [w]

end
end BerryRuns


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- For optimal value see Yaming Yu, doi:10.3150/16-BEJ862.
namespace BerryRuns
open BerryCrossing BerryInformation BerryKernel
noncomputable section

private abbrev curve (n : ℕ) (s : ℝ) (B : Arm) (p : ℝ) := V n (prior p s) B
private abbrev forced (n : ℕ) (s : ℝ) (B : Arm) (p : ℝ) := commit n (prior p s) B

private lemma posterior_win (p : ℝ) {s : ℝ} (hs : 0 < s) :
    win (prior p s) = prior (rise p s) (s+1) := by
  unfold win prior rise
  congr 1
  · rw [div_mul_cancel₀ _ (by positivity)]
  simp only [sub_mul,div_mul_cancel₀ _ (show s+1 ≠ 0 by positivity)]
  ring

private lemma posterior_fail (p : ℝ) {s : ℝ} (hs : 0 < s) :
    fail (prior p s) = prior (fall p s) (s+1) := by
  unfold fail prior fall
  congr 1
  · rw [div_mul_cancel₀ _ (by positivity)]
  simp only [sub_mul,div_mul_cancel₀ _ (show s+1 ≠ 0 by positivity)]
  ring

private lemma one_forced (n : ℕ) (B : Arm) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    forced (n+1) s B p =
      p + fork s (forced n (s+1) B) (curve n (s+1) B) p := by
  unfold forced curve fork blend
  rw [commit,prior_mean p hs,posterior_win p hs,posterior_fail p hs]
  ring

private lemma one_active (n : ℕ) (B : Arm) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    first n (prior p s) B = p + update s (curve n (s+1) B) p := by
  unfold first E curve update blend
  rw [prior_mean p hs,posterior_win p hs,posterior_fail p hs]

private lemma one_passive (n : ℕ) (B : Arm) (p s : ℝ) :
    second n (prior p s) B = mean B + blend (mean B)
      (curve n s (win B) p) (curve n s (fail B) p) := rfl

private lemma forced_steeper (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    steeper (forced n s B) (curve n s B) :=
  fun _ _ hx hy h => slopes n hx.1 hy.2 hs h hb

private lemma heaviest {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) :
    Jensen (fun x => max (f x) (g x)) := by
  intro x y a hx hy ha ha'
  exact max_le ((hf _ _ _ hx hy ha ha').trans (blend_order ha ha' (le_max_left _ _) (le_max_left _ _)))
    ((hg _ _ _ hx hy ha ha').trans (blend_order ha ha' (le_max_right _ _) (le_max_right _ _)))

private lemma add_mean {f : ℝ → ℝ} (hf : Jensen f) : Jensen (fun p => p+f p) := by
  intro x y a hx hy ha ha'
  have h := hf x y a hx hy ha ha'
  unfold blend at *
  linarith only [h]

private lemma add_passive {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g)
    {u : ℝ} (hu : unit u) : Jensen (fun p => u+blend u (f p) (g p)) := by
  intro x y a hx hy ha ha'
  have h := blend_order hu.1.le hu.2.le (hf _ _ _ hx hy ha ha') (hg _ _ _ hx hy ha ha')
  unfold blend at *
  linarith only [h]

private theorem curve_jensen (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    Jensen (curve n s B) := by
  induction n generalizing s B with
  | zero => intro x y a _ _ _ _; simp [curve,V,OMA.S_finance_berry_two_armed_bandit.value,blend]
  | succ n ih =>
    have x1 := add_mean (update_jensen (ih (show 0 < s+1 by positivity) hb) hs)
    have x2 := add_passive (ih hs hb.win_ok) (ih hs hb.fail_ok)
        (show unit (mean B) from ⟨hb.mean_pos,hb.mean_lt⟩)
    intro x y a hx hy ha ha'
    have h (p : ℝ) (hp : unit p) :
        curve (n+1) s B p = max (p + update s (curve n (s+1) B) p)
          (mean B + blend (mean B) (curve n s (win B) p) (curve n s (fail B) p)) := by
      rw [curve,bellman _ (prior_ok hp.1 hp.2 hs) hb,one_active _ _ _ hs,one_passive]
    rw [h _ hx,h _ hy,h _ (between hx hy ha ha')]
    exact heaviest x1 x2 _ _ _ hx hy ha ha'

private theorem forced_jensen (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    Jensen (forced n s B) := by
  induction n generalizing s with
  | zero => intro x y a _ _ _ _; simp [forced,commit,blend]
  | succ n ih =>
    have h : 0 < s+1 := by positivity
    intro x y a hx hy ha ha'
    rw [one_forced _ _ x hs,one_forced _ _ y hs,one_forced _ _ _ hs]
    exact add_mean (fork_jensen (ih h) (curve_jensen n h hb)
      (forced_steeper n h hb) hs) _ _ _ hx hy ha ha'

private theorem curve_mass (n : ℕ) {s t p : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : unit p) {B : Arm} (hb : valid B) : curve n t B p ≤ curve n s B p := by
  induction n generalizing s t p B with
  | zero => exact le_rfl
  | succ n ih =>
    have ht := hs.trans_le hst
    have h : 0 < s+1 := by positivity
    have e : s+1 ≤ t+1 := by linarith
    have hm := wider (curve_jensen n h hb) hp hs hst
    unfold curve
    rw [bellman n (prior_ok hp.1 hp.2 ht) hb,bellman n (prior_ok hp.1 hp.2 hs) hb,
      one_active _ _ _ ht,one_active _ _ _ hs,one_passive,one_passive]
    exact max_le_max (add_le_add le_rfl ((blend_order hp.1.le hp.2.le
      (ih h e (up hp ht) hb) (ih h e (down hp ht) hb)).trans hm))
      (add_le_add le_rfl (blend_order hb.mean_pos.le hb.mean_lt.le
        (ih hs hst hp hb.win_ok) (ih hs hst hp hb.fail_ok)))

private theorem forced_mass (n : ℕ) {s t p : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : unit p) {B : Arm} (hb : valid B) : forced n t B p ≤ forced n s B p := by
  induction n generalizing s t p with
  | zero => exact le_rfl
  | succ n ih =>
    have ht := hs.trans_le hst
    have h : 0 < s+1 := by positivity
    have e : s+1 ≤ t+1 := by linarith
    have hm := fork_wider (forced_jensen n h hb) (curve_jensen n h hb)
      (forced_steeper n h hb) hp hs hst
    rw [one_forced _ _ _ ht,one_forced _ _ _ hs]
    exact add_le_add le_rfl ((blend_order hp.1.le hp.2.le
      (ih h e (up hp ht)) (curve_mass n h e (down hp ht) hb)).trans hm)

end
end BerryRuns


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing BerryInformation BerryKernel
open BerryAllowance (run)
noncomputable section

private lemma reserve_fresh_sharp (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    reserve n B (prior p s) - reserve n B (prior p t) ≤ n*(p*(t-s)) := by
  rw [regret n (prior_ok hp hp1 hs) hb,regret n (prior_ok hp hp1 (hs.trans hst)) hb]
  have e : commit n (prior p t) B ≤ commit n (prior p s) B :=
    forced_mass n hs hst.le ⟨hp,hp1⟩ hb
  linarith only [fresh_V n p s t hp hp1 hs hst hb,e]

private lemma quarter {A Z : Arm} {d : ℝ} (ha : valid A) (hz : valid Z)
    (h : 1 ≤ A.1) (hZ : Z.1=A.1+d) (hz2 : Z.2=A.2) (hd : 0 ≤ d) :
    mean Z-mean A ≤ d/4 := by
  have h1 := ha.mass_pos
  have h2 := hz.mass_pos
  have eq : (mean Z-mean A)*(mass Z*mass A) = d*A.2 := by
    rw [sub_mul,mean,mean,← mul_assoc,div_mul_cancel₀ _ h2.ne',
      mul_comm (mass Z),← mul_assoc,div_mul_cancel₀ _ h1.ne']
    unfold mass
    rw [hZ,hz2]
    ring
  have e : mass A ≤ mass Z := by unfold mass;rw [hZ,hz2];linarith
  have u : 4*A.2 ≤ mass A*mass A := by
    unfold mass
    linarith only [sq_nonneg (A.1-A.2),mul_le_mul_of_nonneg_right h ha.2.le]
  apply le_of_mul_le_mul_right _ (mul_pos h2 h1)
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right e h1.le)) hd]

private theorem right_quarter (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) (hi : 0 < i)
    {B : Arm} (hb : valid B) :
    reserve n (fail (run p t i)) B - reserve n (fail (run p s i)) B ≤
      n*(p*(t-s)/4) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  let Z : Arm := (p*t+i,(1-p)*s+1)
  let A := fail (run p t i)
  let C := fail (run p s i)
  have az : valid Z := ⟨by dsimp [Z]; positivity,by dsimp [Z]; positivity⟩
  have aa : valid A := (post_ok hp hp1 ht (Nat.zero_le i)).fail_ok
  have ac : valid C := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have x : improves A Z := by
    simp only [improves,A,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hu
    exact ⟨le_rfl,by linarith,Or.inr (by linarith)⟩
  have y : improves C Z := by
    simp only [improves,C,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hp
    exact ⟨by linarith,le_rfl,Or.inl (by linarith)⟩
  have hz : mean Z-mean C ≤ p*(t-s)/4 := by
    refine quarter ac az ?_ ?_ ?_ (mul_nonneg hp.le (sub_nonneg.mpr hst.le))
    · simp only [C,fail,run,post,Nat.cast_zero,sub_zero]
      have e : (1:ℝ) ≤ i := by exact_mod_cast hi
      linarith [mul_pos hp hs]
    · simp only [Z,C,fail,run,post,Nat.cast_zero]
      ring
    simp [C,Z,post]
  have hr := reserve_mono n aa hb az x
  have hv := V_lip n ac hb az y
  have hl := passive_order n hb ac az y
  have eqz := regret n hb az
  have eqc := regret n hb ac
  rw [V_swap n B Z] at eqz
  rw [V_swap n B C] at eqc
  change reserve n A B-reserve n C B ≤ _
  linarith only [hr,hv,hl,eqz,eqc,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) n)]

private lemma price (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) (hi : 0 < i) :
    reserve n (fail (run p t i)) (prior p s) - reserve n (fail (run p s i)) (prior p t) ≤
      5/4*n*(p*(t-s)) := by
  have u := right_quarter n p s t i hp hp1 hs hst hi (prior_ok hp hp1 hs)
  have a : valid (fail (run p s i)) := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have v := reserve_fresh_sharp n p s t hp hp1 hs hst a
  linarith only [u,v]

/-- After two successes the remaining per-draw failure probability is at most s/2. -/
private lemma strong_first (n : ℕ) (p s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    {B : Arm} (hb : valid B) :
    p*(1-(n:ℝ)*s/2) ≤ score n (prior p s) B := by
  match n with
  | 0 => simpa [score] using hp1.le
  | 1 =>
    rw [score,prior_mean p hs]
    simp [score,reserve]
    nlinarith
  | m+2 =>
    have a := prior_ok hp hp1 hs
    have f : 1-mean (win (prior p s)) ≤ s := by
      rw [mean_complement a.win_ok,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1) ≤ s
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have g : 1-mean (win (win (prior p s))) ≤ s/2 := by
      rw [mean_complement a.win_ok.win_ok,win_mass,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1+1) ≤ s/2
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e : 1-((m:ℝ)+2)*s/2 ≤ score (m+1) (win (prior p s)) B := by
      rw [score]
      have m0 := Nat.cast_nonneg (α:=ℝ) m
      have u := lower_wins m a.win_ok.win_ok hb
      have v := mul_le_mul_of_nonneg_left g m0
      have w := mul_le_mul_of_nonneg_right a.win_ok.mean_lt.le
        (show 0 ≤ (m:ℝ)*(s/2) by positivity)
      linarith only [f,w,mul_le_mul_of_nonneg_left
        (show 1-(m:ℝ)*(s/2) ≤ score m (win (win (prior p s))) B by linarith only [u,v])
        a.win_ok.mean_pos.le, mul_nonneg (sub_nonneg.mpr a.win_ok.mean_lt.le)
          (reserve_nn m (fail (win (prior p s))) hb)]
    rw [score,prior_mean p hs]
    push_cast
    exact (mul_le_mul_of_nonneg_left e hp.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ hb)))

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing BerryInformation BerryKernel
open BerryAllowance (run)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

private def budget (k p s t : ℝ) : Prop :=
  (5*t+7)*k*s ≤ 4 ∨ s*(p*t+1) ≤ (t-s)*(p*(1-k*s/2))

private lemma afford {h k i p s t D F : ℝ}
    (hs : 0 < s) (hst : s < t) (hp : 0 < p) (hi : 1 ≤ i) (hh : 0 ≤ h) (hk : h ≤ k)
    (cost : budget k p s t)
    (low : p*(1-h*s/2) ≤ D) (fee : F ≤ 5/4*h*(p*(t-s))) (cap : (t+i)*F ≤ i*(p*t+1)) :
    s*(t+i)*F ≤ i*(t-s)*D := by
  have ht := hs.trans hst
  have dt := sub_pos.mpr hst
  have it : s*(t+i) ≤ i*(s*(t+1)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (mul_pos hs ht).le]
  have hI : 0 < i := by linarith
  have lower : p*(1-k*s/2) ≤ D := by
    linarith only [low,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hs.le) hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (show 0 ≤ i*(t-s) by positivity))
  rcases cost with c | c
  · have hk0 := hh.trans hk
    have u := mul_le_mul_of_nonneg_left hk (show 0 ≤ 5/4*(p*(t-s)) by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left
      (show F ≤ 5/4*k*(p*(t-s)) by linarith only [fee,u]) (show 0 ≤ s*(t+i) by positivity))
    linarith only [mul_le_mul_of_nonneg_right it (show 0 ≤ 5/4*k*(p*(t-s)) by positivity),
      mul_le_mul_of_nonneg_right c (show 0 ≤ i*p*(t-s) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left cap hs.le,mul_le_mul_of_nonneg_left c hI.le]

private lemma score_mean (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B ≤ mean A := by
  induction n generalizing A with
  | zero => simp [score,reserve]
  | succ n ih =>
    rw [score]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih ha.win_ok) ha.mean_pos.le)
      (mul_le_mul_of_nonneg_left ((score_ge _ ha.fail_ok hb).trans (ih ha.fail_ok))
        (sub_nonneg.mpr ha.mean_lt.le))).trans_eq (average A ha)

private lemma reserve_mean (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B ≤ mean A := by
  cases n with
  | zero => exact ha.mean_pos.le
  | succ n => exact (score_ge _ ha hb).trans (score_mean n ha hb)

private lemma fee_cap (m i : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (ht : 0 < t) (hi : 0 < i) :
    (t+i) * (reserve m (fail (run p t i)) (prior p s) -
      reserve m (fail (run p s i)) (prior p t)) ≤ i*(p*t+1) := by
  have a : valid (run p t i) := post_ok hp hp1 ht (Nat.zero_le i)
  have u := (sub_le_self (reserve m (fail (run p t i)) (prior p s))
    (reserve_nn m (fail (run p s i)) (prior_ok hp hp1 ht))).trans
    (reserve_mean _ a.fail_ok (prior_ok hp hp1 hs))
  apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (show t+(i:ℝ) ≤ mass (fail (run p t i)) by
    unfold run
    rw [fail_mass,post_mass]
    linarith) a.fail_ok.mean_pos.le)
  rw [mean,mul_div_cancel₀ _ a.fail_ok.mass_pos.ne']
  simp only [fail,run,post,Nat.cast_zero,sub_zero]
  have iu : (1:ℝ) ≤ i := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right iu (mul_pos hp ht).le]

private theorem run_budget (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (limit : budget k p s t)
    (m i : ℕ) (hi : 0 < i) (hm : m ≤ k+1) :
    score m (run p t i) (prior p s) ≤ score m (run p s i) (prior p t) := by
  have ht := hs.trans hst
  induction m generalizing i with
  | zero => exact le_rfl
  | succ m ih =>
    have h := ih (i+1) (by omega) (by omega)
    rw [← run_step,← run_step] at h
    have ha : valid (run p t i) := post_ok hp hp1 ht (Nat.zero_le _)
    have hb := prior_ok hp hp1 hs
    have hc : valid (run p s i) := post_ok hp hp1 hs (Nat.zero_le _)
    have hd := prior_ok hp hp1 ht
    have ho : mean (run p t i) ≤ mean (run p s i) := post_shift hs hst.le (by simp; positivity)
    by_contra! bad
    obtain ⟨active,_,drop⟩ := step_loss ha hb hc hd ho h bad
    have m' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    have i' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have lo := (strong_first m p s hp hp1 hs ha.fail_ok).trans (retained m ha hb active)
    have upper := price m p s t i hp hp1 hs hst hi
    have aux := afford hs hst hp i' (Nat.cast_nonneg (α:=ℝ) m) m' limit lo upper
      (fee_cap m i p s t hp hp1 hs ht hi)
    have eq := probability_shift p s t i hs ht
    have z := mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hc.mean_lt.le)
    have E := congrArg (fun r => r * (score m (win (run p t i)) (prior p s) -
          reserve m (fail (run p t i)) (prior p s))) eq
    linarith only [z,E,mul_lt_mul_of_pos_left drop (show 0 < s*(t+i) by positivity)]

private lemma run_to_gap (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (ht : 0 < t)
    (good : ∀ m, m ≤ n → score m (run p t 1) (prior p s) ≤ score m (run p s 1) (prior p t)) :
    0 ≤ gap n (prior p s) (prior p t) := by
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n with
  | zero => rw [gap_zero,prior_mean p hs,prior_mean p ht,sub_self]
  | succ k ih =>
    have prev := ih (fun m e => good m (by omega))
    have lose : gap k (fail (prior p t)) (prior p s) ≤ 0 := by
      have x := gap_strict k b.fail_ok a b
        ⟨le_rfl,le_add_of_nonneg_right zero_le_one,Or.inr (lt_add_of_pos_right _ one_pos)⟩
      rw [gap_neg k (prior p s) (prior p t)] at x
      linarith
    have step := good (k+1) le_rfl
    rw [show run p t 1=win (prior p t) by rw [← run_nil p t,run_step],
      show run p s 1=win (prior p s) by rw [← run_nil p s,run_step]] at step
    apply (score_order (k+1) a b).mp
    conv_lhs => rw [score]
    conv_rhs => rw [score]
    rw [reserve_zero _ b.fail_ok a lose,prior_mean p hs,prior_mean p ht,
      mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left step hp.le).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ b)))

private theorem budget_gap (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (lim : budget k p s t) :
    0 ≤ gap (k+1) (prior p s) (prior p t) :=
  run_to_gap (k+1) p s t hp hp1 hs (hs.trans hst)
    (fun m h => run_budget k p s t hp hp1 hs hst lim m 1 (by decide) h)

end
end BerryRuns


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (region)
noncomputable section

private lemma radial {s r : ℝ} (hs : 0 < s) (hr : 1/6 + 4*s/3 ≤ r) :
    2*s*(1+r) ≤ (3+2*s)*r^2 := by
  let L := 1/6 + 4*s/3
  have h : 0 ≤ r-L := sub_nonneg.mpr hr
  have l : 0 < L := by unfold L; positivity
  have u := mul_nonneg h (show 0 ≤ 3*(r+L)-2*s by unfold L; linarith)
  have v := mul_nonneg h (show 0 ≤ r+L by linarith)
  unfold L at u v
  have w : 1/36+4*s/9 ≤ r^2 := by linarith only [v,sq_nonneg s]
  linarith only [u,mul_le_mul_of_nonneg_left w hs.le,sq_nonneg (128*s-17)]

private lemma radial_floor {s t k r : ℝ} (hs : 0 < s) (hst : s < t)
    (eq : r*(t+1)=t-s) (lim : 2*(k+1)*s ≤ 1)
    (outside : 4 < (5*t+7)*k*s) :
    1/6 + 4*s/3 ≤ r := by
  have ht := hs.trans hst
  have hu : 0 < 1-r := by
    apply pos_of_mul_pos_left _ (show 0 ≤ t+1 by positivity)
    linarith only [eq,hs]
  have u := mul_lt_mul_of_pos_left outside hu
  have a : (1-r)*(5*t+7) = 7+5*s-2*r := by linarith only [eq]
  have b : 4*(1-r) < (7+5*s-2*r)*(1/2-s) := by
    rw [← a]
    linarith only [u,mul_le_mul_of_nonneg_left
      (show k*s ≤ 1/2-s by linarith) (show 0 ≤ (1-r)*(5*t+7) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 3+2*s by positivity)
  linarith only [b,hs,sq_nonneg s]

private lemma divide_cases {s t k p : ℝ} (hs : 0 < s) (hst : s < t)
    (hp : 0 < p) (lim : 2*(k+1)*s ≤ 1) :
    (k+1)*s*p ≤ (1-p)*((t-s)/(t+1)) ∨ budget k p s t := by
  have ht := hs.trans hst
  let r := (t-s)/(t+1)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have eq : r*(t+1) = t-s := div_mul_cancel₀ _ (by positivity)
  rcases le_total ((k+1)*s*p) ((1-p)*r) with le|rev
  · exact Or.inl le
  right
  rcases le_or_gt ((5*t+7)*k*s) 4 with c|outside
  · exact Or.inl c
  right
  have e := radial hs (radial_floor hs hst eq lim outside)
  have inner : s*(1+r)/2 ≤ r^2*(1-k*s/2) := by
    linarith only [e,mul_le_mul_of_nonneg_left lim (sq_nonneg r)]
  have l : (1-p)*r ≤ p/2 := by
    linarith only [rev,mul_le_mul_of_nonneg_right lim hp.le]
  have m : r*(s*(p*t+1)) ≤ (t+1)*p*(s*(1+r)/2) := by
    linarith only [mul_le_mul_of_nonneg_left l hs.le,congrArg (fun a => p*s*a) eq,
      mul_nonneg hp.le (sq_nonneg s)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [m,mul_le_mul_of_nonneg_left inner (show 0 ≤ (t+1)*p by positivity),
    congrArg (fun a => r*a*(p*(1-k*s/2))) eq]

private lemma small_separation (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (ht : 0 < t)
    (sep : ((k:ℝ)+1)*s*p ≤ (1-p)*((t-s)/(t+1))) :
    0 ≤ gap (k+1) (prior p s) (prior p t) := by
  have hu := sub_pos.mpr hp1
  have pair (r : ℝ) : p*r+(1-p)*r=r := by ring
  have hm : p*s/(p*s+(1-p)*s) = p*t/(p*t+(1-p)*t) := by
    rw [pair,pair,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne']
  have hd : p*t/(p*t+(1-p)*t) = p := by
    rw [pair,mul_div_cancel_right₀ _ ht.ne']
  apply sub_nonneg.mpr
  apply region k (p*s) ((1-p)*s) (p*t) ((1-p)*t) (1-p) (by positivity) (by positivity)
    (by positivity) (by positivity) hm hu.le (by linarith)
  · rw [pair,pair,mul_div_cancel_right₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_left (by nlinarith) hu.le
  rw [hd,pair,pair]
  field_simp at sep ⊢
  linarith only [sep]

private theorem half_gap (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (lim : 2*((k:ℝ)+1)*s ≤ 1) : 0 ≤ gap (k+1) (prior p s) (prior p t) := by
  rcases divide_cases hs hst hp lim with h|h
  · exact small_separation k p s t hp hp1 hs (hs.trans hst) h
  exact budget_gap k p s t hp hp1 hs hst h

private theorem half_mass (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (size : 2*(n:ℝ)*(a+b) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let X : Arm := (a,b)
  let Y : Arm := (c,d)
  have x : valid X := ⟨ha,hb⟩
  have y : valid Y := ⟨hc,hd⟩
  have prior_le : 0 ≤ gap n (prior (mean Y) (mass X)) Y := by
    rcases hm.eq_or_lt with e|e
    · change 0 ≤ gap n (prior (mean Y) (a+b)) Y
      rw [e,show c+d=mass Y from rfl,prior_self y,gap_self]
    cases n with
    | zero => rw [gap_zero,prior_mean _ x.mass_pos,sub_self]
    | succ k =>
      rw [Nat.cast_succ] at size
      have u := half_gap k (mean Y) (mass X) (mass Y) y.mean_pos y.mean_lt x.mass_pos e size
      rwa [prior_self y] at u
  have g := weak_at_mass n (prior_ok y.mean_pos y.mean_lt x.mass_pos) y x
    (prior_mass ..) (by rw [prior_mean _ x.mass_pos]; exact he)
  exact sub_nonneg.mp (prior_le.trans g)

end
end BerryRuns


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange swap_gap)
noncomputable section

private abbrev gap (n : ℕ) (a b c d : ℝ) : ℝ := pullFirst n a b c d - pullSecond n a b c d

private abbrev mu (a b : ℝ) := a/(a+b)
private abbrev mix (a b : ℝ) := a*b/((a+b)*(a+b+1))

private def oracle (a b c d : ℝ) : ℝ :=
  mu a b * mu d c - mix a b * mix c d

private lemma mix_cap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ mix a b ∧ mix a b ≤ mu a b ∧ mix a b ≤ mu b a := by
  unfold mix mu
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp; linarith
  · rw [add_comm b a]; field_simp; linarith

private lemma oracle_pos (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ oracle a b c d := by
  exact sub_nonneg.mpr (mul_le_mul (mix_cap _ _ ha hb).2.1 (mix_cap _ _ hc hd).2.2
    (mix_cap _ _ hc hd).1 (by unfold mu; positivity))

private lemma oracle_swap (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    oracle a b c d - oracle c d a b = mu a b - mu c d := by
  unfold oracle
  rw [mul_comm (mix c d) (mix a b)]
  have huh : mu b a = 1-mu a b := by unfold mu; rw [add_comm b a]; field_simp; ring
  have hv : mu d c = 1-mu c d := by unfold mu; rw [add_comm d c]; field_simp; ring
  rw [huh,hv]; ring

private lemma avg_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*mu (a+1) b + b/(a+b)*mu a (b+1) = mu a b := by
  unfold mu
  rw [show a+1+b = a+(b+1) by ring]
  field_simp
  ring

private lemma avg_mix (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*mix (a+1) b + b/(a+b)*mix a (b+1) = mix a b := by
  unfold mix
  rw [show a+1+b = a+b+1 by ring,show a+(b+1) = a+b+1 by ring]
  field_simp
  ring

private lemma avg_oracle (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*oracle (a+1) b c d + b/(a+b)*oracle a (b+1) c d = oracle a b c d := by
  unfold oracle
  linear_combination (mu d c) * (avg_mean a b ha hb) - (mix c d) * (avg_mix a b ha hb)

private theorem ceiling (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (gap n a b c d) 0 ≤ oracle a b c d := by
  induction n generalizing a b with
  | zero =>
    refine max_le ?_ (oracle_pos a b c d ha hb hc hd)
    simp only [gap,pullFirst,pullSecond,value,add_zero,mul_one,mul_zero]
    change mu a b - mu c d ≤ _
    rw [← oracle_swap _ _ _ _ ha hb hc hd]
    exact sub_le_self _ (oracle_pos _ _ _ _ hc hd ha hb)
  | succ n ih =>
    refine max_le ?_ (oracle_pos a b c d ha hb hc hd)
    unfold gap
    rw [exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    refine le_trans (sub_le_self _ (by positivity)) ?_
    rw [← avg_oracle _ _ _ _ ha hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ (by positivity) hb) (by positivity))
      (mul_le_mul_of_nonneg_left (ih _ _ ha (by positivity)) (by positivity))

private theorem loss (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    mu a b - mu c d - n*oracle c d a b ≤ gap n a b c d := by
  induction n generalizing a b with
  | zero => simp [gap,mu,pullFirst,pullSecond,value]
  | succ n ih =>
    unfold gap
    rw [exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    rw [swap_gap n a b (c+1) d,swap_gap n a b c (d+1),neg_neg,neg_neg]
    have hl := add_le_add
      (mul_le_mul_of_nonneg_left
        ((ih (a+1) b (by positivity) hb).trans (le_max_left _ 0)) (show 0 ≤ a/(a+b) by positivity))
      (mul_le_mul_of_nonneg_left
        ((ih a (b+1) ha (by positivity)).trans (le_max_left _ 0)) (show 0 ≤ b/(a+b) by positivity))
    have hr := add_le_add
      (mul_le_mul_of_nonneg_left (ceiling n (c+1) d a b (by positivity) hd ha hb)
        (show 0 ≤ c/(c+d) by positivity))
      (mul_le_mul_of_nonneg_left (ceiling n c (d+1) a b hc (by positivity) ha hb)
        (show 0 ≤ d/(c+d) by positivity))
    rw [avg_oracle _ _ _ _ hc hd] at hr
    refine le_trans (le_of_eq ?_) (sub_le_sub hl hr)
    rw [Nat.cast_succ]
    have ua : a/(a+b) + b/(a+b) = 1 := by field_simp
    have ho : a/(a+b)*oracle c d (a+1) b + b/(a+b)*oracle c d a (b+1) = oracle c d a b := by
      linear_combination avg_oracle a b c d ha hb - avg_mean a b ha hb +
        (mu c d)*ua - (a/(a+b))*(oracle_swap (a+1) b c d (by positivity) hb hc hd) -
        (b/(a+b))*(oracle_swap a (b+1) c d ha (by positivity) hc hd) + oracle_swap a b c d ha hb hc hd
    linear_combination -avg_mean a b ha hb + (mu c d)*ua + (n:ℝ)*ho

private theorem improved_cost (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 0 < gap n a b c d) :
    b*(c/d)+n*a*b*c/((a+b+1)*(c+d+1)) < ((n:ℝ)+1)*a := by
  unfold gap at h
  rw [swap_gap] at h
  have hl := (loss n c d a b hc hd ha hb).trans_lt (neg_pos.mp h)
  unfold oracle mix mu at hl
  rw [add_comm d c] at hl
  field_simp at hl ⊢
  linarith only [hl]

end
end BerryShift


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange swap_gap monotone_gap)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (compl_prob chord chord_step extend_back)

private theorem gain (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (prev : pullSecond k a b c d ≤ pullFirst k a b c d) :
    c/(c+d) * (r*(d/(c+1+d)) - (b/(a+1+b) + k*oracle c d (a+1) b)) ≤
      pullFirst (k+1) a b c d - pullSecond (k+1) a b c d := by
  have hprev := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (by linarith)
  rw [swap_gap k c d a b] at hprev
  have hstop : pullFirst k c (d+1) a b - pullSecond k c (d+1) a b ≤ 0 := by linarith
  have hlo := loss k (a+1) b c d (by positivity) hb hc hd
  have hup := chord k (c+1) d a b r (by positivity) hd ha hb hr hr1
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have hue := chord_step (a := c+1) (b := d) (x := b/(a+b)) (k := (k : ℝ))
    (by positivity) hd (by positivity) hr
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have eb : b/(a+b) = d/(c+d) := by
    rw [← compl_prob _ _ ha hb, ← compl_prob _ _ hc hd, he]
  rw [symmetric_exchange k a b c d (by positivity) (by positivity)]
  dsimp only
  rw [max_eq_right hstop, mul_zero, add_zero, he]
  have hp : 0 ≤ c/(c+d) := by positivity
  have hf : 0 ≤ 1-c/(c+d) := by rw [compl_prob _ _ hc hd]; positivity
  refine le_trans (le_of_eq ?_) (sub_le_sub
    ((mul_le_mul_of_nonneg_left (hlo.trans (le_max_left _ 0)) hp).trans
      (le_add_of_nonneg_right (by positivity)))
    (mul_le_mul_of_nonneg_left (max_le hup hue) hp))
  unfold mu
  rw [eb,← compl_prob (a+1) b (by positivity) hb,← compl_prob c d hc hd]
  ring

private theorem improved (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (hs : b/(a+1+b) + k*oracle c d (a+1) b ≤ r*(d/(c+1+d))) :
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  induction k with
  | zero =>
    have prev : pullSecond 0 a b c d ≤ pullFirst 0 a b c d := by
      simpa only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one] using he.ge
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (gain 0 a b c d r ha hb hc hd he hr hr1 h prev))
  | succ k ih =>
    have h' := h
    rw [Nat.cast_succ] at h'
    have z := extend_back (a := c+1) (b := d) (k := (k : ℝ)) (x := b/(a+b))
      (by positivity) hd (by positivity) (by positivity)
      (by rwa [show c+1+d = c+d+1 by ring])
    rw [show c+1+d = c+d+1 by ring] at z
    have hprev := ih z (by
      rw [Nat.cast_succ] at hs
      refine le_trans ?_ hs
      linarith only [oracle_pos c d (a+1) b hc hd (by positivity) hb])
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (gain _ a b c d r ha hb hc hd he hr hr1 h hprev))
end BerryShift


/-- Residual regime of R3.H2.R1.H2 with 1/(k+1) < p ≤ 1/2 (c ≤ d),
horizon k+1 ≥ 6, 2*(k+1)*(a+b) > 1, (k+1)*(1-p) > 3, resonant posterior spacing,
and outside the variance-corrected chord region. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a + b < c + d → c + d + 4 < a + b + ((k : ℝ) + 1) →
    (c + d) / (c + d + ((k : ℝ) + 1)) < ((k : ℝ) + 1) * (a + b) / (a + b + 1) →
    1 < ((k : ℝ) + 1) * (c / (c + d)) →
    (b / (a + b) * (c + d + 1 + k) / (d + k)) * ((c + d) / (c + d + 1)) <
      (1 + k * (c / (c + d))) * ((a + b) / (a + b + 1)) →
    5 ≤ k →
    1 < 2 * ((k : ℝ) + 1) * (a + b) →
    3 < ((k : ℝ) + 1) * (1 - c / (c + d)) →
    (∃ i m : ℕ, 1 ≤ i ∧ 2 * i < k + 1 ∧ m ≤ i ∧ (i : ℝ) * (1 - c / (c + d)) < m ∧
      4 * ((m : ℝ) - (i : ℝ) * (1 - c / (c + d))) * (c + d + (k + 1 : ℕ) - 1) <
        (1 - c / (c + d)) * (((k + 1 : ℕ) : ℝ) - 2) ^ 2) →
    (b / (a + b) * (c + d + 1 + k) / (d + k)) * (d / (c + 1 + d)) <
      b / (a + 1 + b) + k * ((c / (c + d)) * (b / (a + 1 + b)) -
        (c * d / ((c + d) * (c + d + 1))) * ((a + 1) * b / ((a + 1 + b) * (a + 1 + b + 1)))) →
    c ≤ d →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

/-- Residual regime of R3.H2.R1.H2 with 1/2 < p < 1 - 3/(k+1) (d < c),
horizon k+1 ≥ 6, 2*(k+1)*(a+b) > 1, (k+1)*(1-p) > 3, resonant posterior spacing,
and outside the variance-corrected chord region. -/
def H2 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a + b < c + d → c + d + 4 < a + b + ((k : ℝ) + 1) →
    (c + d) / (c + d + ((k : ℝ) + 1)) < ((k : ℝ) + 1) * (a + b) / (a + b + 1) →
    1 < ((k : ℝ) + 1) * (c / (c + d)) →
    (b / (a + b) * (c + d + 1 + k) / (d + k)) * ((c + d) / (c + d + 1)) <
      (1 + k * (c / (c + d))) * ((a + b) / (a + b + 1)) →
    5 ≤ k →
    1 < 2 * ((k : ℝ) + 1) * (a + b) →
    3 < ((k : ℝ) + 1) * (1 - c / (c + d)) →
    (∃ i m : ℕ, 1 ≤ i ∧ 2 * i < k + 1 ∧ m ≤ i ∧ (i : ℝ) * (1 - c / (c + d)) < m ∧
      4 * ((m : ℝ) - (i : ℝ) * (1 - c / (c + d))) * (c + d + (k + 1 : ℕ) - 1) <
        (1 - c / (c + d)) * (((k + 1 : ℕ) : ℝ) - 2) ^ 2) →
    (b / (a + b) * (c + d + 1 + k) / (d + k)) * (d / (c + 1 + d)) <
      b / (a + 1 + b) + k * ((c / (c + d)) * (b / (a + 1 + b)) -
        (c * d / ((c + d) * (c + d + 1))) * ((a + 1) * b / ((a + 1 + b) * (a + 1 + b + 1)))) →
    d < c →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H2 := by
  intro low high k a b c d ha hb hc hd he hs ht hui hp hw
  by_cases h5 : k ≤ 4
  · exact BerryCrossing.high_mean_or_five (k + 1) a b c d ha hb hc hd hs.le he.ge
      (Or.inr (by omega))
  have hk5 : 5 ≤ k := by omega
  by_cases hhalf : 2 * ((k : ℝ) + 1) * (a + b) ≤ 1
  · exact BerryRuns.half_mass (k + 1) a b c d ha hb hc hd hs.le he.ge
      (by push_cast; exact hhalf)
  have hhalf' : 1 < 2 * ((k : ℝ) + 1) * (a + b) := lt_of_not_ge hhalf
  by_cases hhigh : ((k : ℝ) + 1) * (1 - c / (c + d)) ≤ 3
  · exact BerryCrossing.high_mean_or_five (k + 1) a b c d ha hb hc hd hs.le he.ge
      (Or.inl (by push_cast; rwa [he]))
  have hhigh' : 3 < ((k : ℝ) + 1) * (1 - c / (c + d)) := lt_of_not_ge hhigh
  by_cases hres : BerryLattice.Resonant (k + 1) (1 - c / (c + d)) (c + d)
  · let r := b / (a + b) * (c + d + 1 + k) / (d + k)
    have hr0 : 0 ≤ r := by unfold r; positivity
    have hr1 : r ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      rw [← OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.compl_prob a b ha hb, he]
      have hm := div_mul_cancel₀ c (show c + d ≠ 0 by positivity)
      linarith
    by_cases hgain : b / (a + 1 + b) + k * BerryShift.oracle c d (a + 1) b ≤
        r * (d / (c + 1 + d))
    · exact BerryShift.improved k a b c d r ha hb hc hd he hr0 hr1
        (div_mul_cancel₀ _ (show d + (k : ℝ) ≠ 0 by positivity)).le hgain
    have hgain' : r * (d / (c + 1 + d)) <
        b / (a + 1 + b) + k * ((c / (c + d)) * (b / (a + 1 + b)) -
          (c * d / ((c + d) * (c + d + 1))) * ((a + 1) * b / ((a + 1 + b) * (a + 1 + b + 1)))) := by
      have heq_o : BerryShift.oracle c d (a + 1) b =
          (c / (c + d)) * (b / (a + 1 + b)) -
            (c * d / ((c + d) * (c + d + 1))) * ((a + 1) * b / ((a + 1 + b) * (a + 1 + b + 1))) := by
        unfold BerryShift.oracle BerryShift.mu BerryShift.mix
        rw [add_comm b (a + 1)]
      exact heq_o ▸ lt_of_not_ge hgain
    rcases le_or_gt c d with hcd | hdc
    · exact low k a b c d ha hb hc hd he hs ht hui hp hw hk5 hhalf' hhigh' hres hgain' hcd
    · exact high k a b c d ha hb hc hd he hs ht hui hp hw hk5 hhalf' hhigh' hres hgain' hdc
  · exact BerryLattice.not_resonant_imp k a b c d ha hb hc hd hs.le he.ge (by omega) hres

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2

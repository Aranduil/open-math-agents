import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1

-- Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Builds on:
--   - R3.H2.R2 run recursion (@Magicalliuning, #400524),
--   - R3.H2.R2.H2.R1 rational transfer (@iKzN, #403783),
--   - R3.H2.R2.H1 run-value symmetry idea (@csjune, #405390),
--   - BerryCrossing high-mean & horizon-<=5 crossing bounds (@TommyMaHaoKun, GPT 6.3 Astra,
--     adapted in merged R3.H2.R1.H2.R2 #403519).
-- Companion proofs: https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry
-- SPDX-License-Identifier: Apache-2.0
--
-- Unconditionally proves M ≤ L (ruling out L < M) for R3.H2.R2.H2.R1.H2 across
-- five complementary regimes:
--   1. h = 3 (all i ≥ 1, p ∈ (0, 1), 0 < s < t),
--   2. h = 4 (all i ≥ 1, p ∈ (0, 1), 0 < s < t),
--   3. h = 5 (all i ≥ 1, p ∈ (0, 1), 0 < s < t),
--   4. (h - 1) * (1 - p) ≤ 1 (all horizons h ≥ 3 and all i ≥ 1, 0 < s < t),
--   5. (h + i + 1) * (1 - p) ≤ 3 (all horizons h ≥ 3 and all 0 < s < t).
-- Splits the remaining uncovered region (6 ≤ h, 1 < (h - 1) * (1 - p),
-- 3 < (h + i + 1) * (1 - p)) at the midpoint p = 1/2 (p ≤ 1/2 vs 1/2 < p).

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1_H2_R1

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

namespace BerryRunBridge

noncomputable section

private def R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 1
  | N + 1, a, b, c, d =>
      a / (a + b) * R N (a + 1) b c d +
        (1 - a / (a + b)) * max (R N a (b + 1) c d - R N c d a (b + 1)) 0

private def W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | N + 1, a, b, c, d =>
      a / (a + b) * (1 + W N (a + 1) b c d) +
        b / (a + b) * value N a (b + 1) c d

private def S (N : ℕ) (a b c d : ℝ) : ℝ :=
  W N a b c d - R N a b c d

private lemma one_sub_div_add {a b : ℝ} (hab : a + b ≠ 0) :
    1 - a / (a + b) = b / (a + b) := by
  field_simp [hab]
  ring

private lemma cast_F_eq_R (F : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ)
    (hz : ∀ a b c d : ℚ, F 0 a b c d = 1)
    (hstep : ∀ (N : ℕ) (a b c d : ℚ),
      F (N + 1) a b c d =
        a / (a + b) * F N (a + 1) b c d +
          (1 - a / (a + b)) * max (F N a (b + 1) c d - F N c d a (b + 1)) 0) :
    ∀ (N : ℕ) (a b c d : ℚ), (F N a b c d : ℝ) = R N (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro a b c d
    rw [hz]
    simp [R]
  | succ N ih =>
    intro a b c d
    rw [hstep]
    simp only [R, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
      Rat.cast_max, Rat.cast_zero, Rat.cast_one, ih]

private lemma R_one {a b c d : ℝ} : R 1 a b c d = a / (a + b) := by
  simp [R]

private lemma R_two {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    R 2 a b c d =
      max (a / (a + b) * ((a + 1) / (a + 1 + b)))
          (a / (a + b) - (1 - a / (a + b)) * (c / (c + d))) := by
  have h1 : R 1 (a + 1) b c d = (a + 1) / (a + 1 + b) := R_one
  have h2 : R 1 a (b + 1) c d = a / (a + (b + 1)) := R_one
  have h3 : R 1 c d a (b + 1) = c / (c + d) := R_one
  have hq : 0 ≤ 1 - a / (a + b) := by
    rw [one_sub_div_add (by linarith)]
    positivity
  change a / (a + b) * R 1 (a + 1) b c d +
    (1 - a / (a + b)) * max (R 1 a (b + 1) c d - R 1 c d a (b + 1)) 0 = _
  rw [h1, h2, h3, mul_max_of_nonneg _ _ hq, mul_zero, add_max, add_zero, max_comm]
  congr 1
  have hpost : a / (a + b) * ((a + 1) / (a + 1 + b)) +
      (1 - a / (a + b)) * (a / (a + (b + 1))) = a / (a + b) := by
    rw [show a + (b + 1) = a + 1 + b by ring]
    field_simp [show a + b ≠ 0 by linarith, show a + 1 + b ≠ 0 by linarith]
    ring
  linarith only [hpost]

private lemma R_nonneg_and_mono (N : ℕ) :
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ R N a b c d) ∧
    (∀ a b c d a' b' c' d' : ℝ,
      0 < a → 0 < b' → 0 < c' → 0 < d →
      a ≤ a' → b' ≤ b → c' ≤ c → d ≤ d' →
      R N a b c d ≤ R N a' b' c' d') := by
  induction N with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ _ => by simp [R],
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [R]⟩
  | succ N ih =>
    have hmax_le : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
        max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤ R N (a + 1) b c d := by
      intro a b c d ha hb hc hd
      refine max_le ?_ (ih.1 (a + 1) b c d (by linarith) hb hc hd)
      have hnn := ih.1 c d a (b + 1) hc hd ha (by linarith)
      have hle := ih.2 a (b + 1) c d (a + 1) b c d ha hb hc hd
        (by linarith) (by linarith) le_rfl le_rfl
      linarith
    refine ⟨?_, ?_⟩
    · intro a b c d ha hb hc hd
      unfold R
      rw [one_sub_div_add (by linarith)]
      exact add_nonneg
        (mul_nonneg (div_nonneg ha.le (by linarith)) (ih.1 (a + 1) b c d (by linarith) hb hc hd))
        (mul_nonneg (div_nonneg hb.le (by linarith)) (le_max_right _ _))
    · intro a b c d a' b' c' d' ha hb' hc' hd haa hbb hcc hdd
      have ha' : 0 < a' := lt_of_lt_of_le ha haa
      have hb : 0 < b := lt_of_lt_of_le hb' hbb
      have hc : 0 < c := lt_of_lt_of_le hc' hcc
      have hd' : 0 < d' := lt_of_lt_of_le hd hdd
      have hp0 : 0 ≤ a / (a + b) := div_nonneg ha.le (by linarith)
      have hp1 : a / (a + b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpq : a / (a + b) ≤ a' / (a' + b') := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith only [mul_le_mul_of_nonneg_left hbb ha.le,
          mul_le_mul_of_nonneg_right haa hb.le]
      have hx : R N (a + 1) b c d ≤ R N (a' + 1) b' c' d' :=
        ih.2 (a + 1) b c d (a' + 1) b' c' d' (by linarith) hb' hc' hd
          (by linarith) hbb hcc hdd
      have hy : max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤
          max (R N a' (b' + 1) c' d' - R N c' d' a' (b' + 1)) 0 := by
        refine max_le_max (sub_le_sub ?_ ?_) le_rfl
        · exact ih.2 a (b + 1) c d a' (b' + 1) c' d' ha (by linarith) hc' hd
            haa (by linarith) hcc hdd
        · exact ih.2 c' d' a' (b' + 1) c d a (b + 1) hc' hd ha (by linarith)
            hcc hdd haa (by linarith)
      exact avg_le hp0 hp1 hpq hx hy (hmax_le a' b' c' d' ha' hb' hc' hd')

private lemma R_max_le (N : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤ R N (a + 1) b c d := by
  have h := R_nonneg_and_mono N
  refine max_le ?_ (h.1 (a + 1) b c d (by linarith) hb hc hd)
  have hnn := h.1 c d a (b + 1) hc hd ha (by linarith)
  have hle := h.2 a (b + 1) c d (a + 1) b c d ha hb hc hd
    (by linarith) (by linarith) le_rfl le_rfl
  linarith

private lemma R_mix {N : ℕ} {a b c d x y u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hp : a / (a + b) ≤ x / (x + y))
    (hw : R N (a + 1) b c d ≤ R N (x + 1) y u v)
    (hf : max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤
      max (R N x (y + 1) u v - R N u v x (y + 1)) 0) :
    R (N + 1) a b c d ≤ R (N + 1) x y u v := by
  unfold R
  exact avg_le (div_nonneg ha.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
    hp hw hf (R_max_le N hx hy hu hv)

private lemma monotone_gap_full (n : ℕ) {a b c d a' b' c' d' : ℝ}
    (ha : 0 < a) (hb' : 0 < b') (hc' : 0 < c') (hd : 0 < d)
    (haa : a ≤ a') (hbb : b' ≤ b) (hcc : c' ≤ c) (hdd : d ≤ d') :
    pullFirst n a b c d - pullSecond n a b c d ≤
      pullFirst n a' b' c' d' - pullSecond n a' b' c' d' := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hc : 0 < c := lt_of_lt_of_le hc' hcc
  have h1 := monotone_gap n a b a' b' c d ha hb' hc hd haa hbb
  have h2 := monotone_gap n c' d' c d a' b' hc' hd ha' hb' hcc hdd
  have hs1 := swap_gap n a' b' c d
  have hs2 := swap_gap n a' b' c' d'
  linarith

private lemma stay_on_winner (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond (n + 1) a b c d ≤ pullFirst (n + 1) a b c d) :
    pullSecond n (a + 1) b c d ≤ pullFirst n (a + 1) b c d := by
  by_contra hnot
  have hlt : pullFirst n (a + 1) b c d < pullSecond n (a + 1) b c d := lt_of_not_ge hnot
  have hg1 : pullFirst n (a + 1) b c d - pullSecond n (a + 1) b c d < 0 := sub_neg.mpr hlt
  have hg2 : pullFirst n a (b + 1) c d - pullSecond n a (b + 1) c d < 0 :=
    lt_of_le_of_lt
      (monotone_gap_full n ha hb hc hd (by linarith) (by linarith) le_rfl le_rfl) hg1
  have hg3 : pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d < 0 :=
    lt_of_le_of_lt
      (monotone_gap_full n ha hb hc hd (by linarith) le_rfl (by linarith) le_rfl) hg1
  have hex := exchange n a b c d (by linarith) (by linarith)
  dsimp only at hex
  rw [max_eq_right hg1.le, max_eq_right hg2.le] at hex
  have hpos1 : 0 < c / (c + d) * max (-(pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d)) 0 :=
    mul_pos (div_pos hc (by linarith)) (lt_max_of_lt_left (neg_pos.mpr hg3))
  have hnn2 : 0 ≤ d / (c + d) * max (-(pullFirst n a b c (d + 1) - pullSecond n a b c (d + 1))) 0 :=
    mul_nonneg (div_nonneg hd.le (by linarith)) (le_max_right _ _)
  linarith

private lemma W_le_value (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    W n a b c d ≤ value n a b c d := by
  induction n generalizing a b c d with
  | zero => simp [W, value]
  | succ n ih =>
    change a / (a + b) * (1 + W n (a + 1) b c d) + b / (a + b) * value n a (b + 1) c d ≤
      max (pullFirst n a b c d) (pullSecond n a b c d)
    refine le_trans ?_ (le_max_left (pullFirst n a b c d) (pullSecond n a b c d))
    unfold pullFirst
    have h1 := ih (a := a + 1) (b := b) (c := c) (d := d) (by linarith) hb hc hd
    have hp : 0 ≤ a / (a + b) := div_nonneg ha.le (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h1 hp]

private lemma W_eq_value_of_opt (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond n a b c d ≤ pullFirst n a b c d) :
    W (n + 1) a b c d = value (n + 1) a b c d := by
  induction n generalizing a b c d with
  | zero =>
    change a / (a + b) * (1 + W 0 (a + 1) b c d) + b / (a + b) * value 0 a (b + 1) c d =
      max (pullFirst 0 a b c d) (pullSecond 0 a b c d)
    rw [max_eq_left h]
    simp [W, value, pullFirst]
  | succ n ih =>
    have hwin := stay_on_winner n ha hb hc hd h
    have heq := ih (a := a + 1) (b := b) (c := c) (d := d) (by linarith) hb hc hd hwin
    change a / (a + b) * (1 + W (n + 1) (a + 1) b c d) + b / (a + b) * value (n + 1) a (b + 1) c d =
      max (pullFirst (n + 1) a b c d) (pullSecond (n + 1) a b c d)
    rw [max_eq_left h]
    unfold pullFirst
    rw [heq]

private lemma value_eq_max_W (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    value n a b c d = max (W n a b c d) (W n c d a b) := by
  cases n with
  | zero => simp [W, value]
  | succ n =>
    have h1 : W (n + 1) a b c d ≤ value (n + 1) a b c d := W_le_value (n + 1) ha hb hc hd
    have h2 : W (n + 1) c d a b ≤ value (n + 1) a b c d := by
      rw [swap_value (n + 1) a b c d]
      exact W_le_value (n + 1) hc hd ha hb
    rcases le_total (pullSecond n a b c d) (pullFirst n a b c d) with h | h
    · have heq := W_eq_value_of_opt n ha hb hc hd h
      exact le_antisymm (heq ▸ le_max_left _ _) (max_le h1 h2)
    · have h' : pullSecond n c d a b ≤ pullFirst n c d a b := by
        have := swap_gap n a b c d
        linarith
      have heq := W_eq_value_of_opt n hc hd ha hb h'
      rw [swap_value (n + 1) c d a b] at heq
      exact le_antisymm (heq ▸ le_max_right _ _) (max_le h1 h2)

private lemma S_step_eq (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsym : S n a (b + 1) c d = S n c d a (b + 1)) :
    S (n + 1) a b c d =
      a / (a + b) * (1 + S n (a + 1) b c d) +
        b / (a + b) * W n c d a (b + 1) := by
  have hab : a + b ≠ 0 := by linarith
  have hval := value_eq_max_W n ha (by linarith : 0 < b + 1) hc hd
  have hmax_id : value n a (b + 1) c d - max (R n a (b + 1) c d - R n c d a (b + 1)) 0 =
      W n c d a (b + 1) := by
    rw [hval]
    have hW1 : W n a (b + 1) c d = S n a (b + 1) c d + R n a (b + 1) c d := by unfold S; ring
    have hW2 : W n c d a (b + 1) = S n c d a (b + 1) + R n c d a (b + 1) := by unfold S; ring
    rw [hW1, hW2, hsym]
    rcases le_total (R n a (b + 1) c d) (R n c d a (b + 1)) with h | h
    · rw [max_eq_right (by linarith), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (sub_nonneg.mpr h)]; ring
  have hS1 : S (n + 1) a b c d = W (n + 1) a b c d - R (n + 1) a b c d := rfl
  have hS2 : S n (a + 1) b c d = W n (a + 1) b c d - R n (a + 1) b c d := rfl
  have hW : W (n + 1) a b c d =
      a / (a + b) * (1 + W n (a + 1) b c d) + b / (a + b) * value n a (b + 1) c d := rfl
  have hR : R (n + 1) a b c d =
      a / (a + b) * R n (a + 1) b c d +
        (1 - a / (a + b)) * max (R n a (b + 1) c d - R n c d a (b + 1)) 0 := rfl
  rw [hS1, hS2, hW, hR, one_sub_div_add hab]
  have hm := congrArg (fun z => b / (a + b) * z) hmax_id
  linarith only [hm]

private lemma S_symm (N : ℕ) :
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S N a b c d = S N c d a b := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c d ha hb hc hd
    match N with
    | 0 => simp [S, W, R]
    | 1 =>
      have h1 : S 1 a b c d = 0 := by simp [S, W, R, value]
      have h2 : S 1 c d a b = 0 := by simp [S, W, R, value]
      rw [h1, h2]
    | n + 2 =>
      have hAB := S_step_eq (n + 1) ha hb hc hd (ih (n + 1) (by omega) a (b + 1) c d ha (by linarith) hc hd)
      have hBA := S_step_eq (n + 1) hc hd ha hb (ih (n + 1) (by omega) c (d + 1) a b hc (by linarith) ha hb)
      have hSW1 : S (n + 1) (a + 1) b c d = S (n + 1) c d (a + 1) b :=
        ih (n + 1) (by omega) (a + 1) b c d (by linarith) hb hc hd
      have hSW2 : S (n + 1) (c + 1) d a b = S (n + 1) a b (c + 1) d :=
        ih (n + 1) (by omega) (c + 1) d a b (by linarith) hd ha hb
      have hSW1' := S_step_eq n (a := c) (b := d) (c := a + 1) (d := b) hc hd (by linarith) hb
        (ih n (by omega) c (d + 1) (a + 1) b hc (by linarith) (by linarith) hb)
      have hSW2' := S_step_eq n (a := a) (b := b) (c := c + 1) (d := d) ha hb (by linarith) hd
        (ih n (by omega) a (b + 1) (c + 1) d ha (by linarith) (by linarith) hd)
      have hSnn : S n (c + 1) d (a + 1) b = S n (a + 1) b (c + 1) d :=
        ih n (by omega) (c + 1) d (a + 1) b (by linarith) hd (by linarith) hb
      have hVnn : value n c (d + 1) a (b + 1) = value n a (b + 1) c (d + 1) :=
        swap_value n c (d + 1) a (b + 1)
      have hW_CD : W (n + 1) c d a (b + 1) =
          c / (c + d) * (1 + W n (c + 1) d a (b + 1)) +
            d / (c + d) * value n c (d + 1) a (b + 1) := rfl
      have hW_AB : W (n + 1) a b c (d + 1) =
          a / (a + b) * (1 + W n (a + 1) b c (d + 1)) +
            b / (a + b) * value n a (b + 1) c (d + 1) := rfl
      rw [hAB, hBA, hSW1, hSW2, hSW1', hSW2', hW_CD, hW_AB, hSnn, hVnn]
      have hab : b / (a + b) = 1 - a / (a + b) := by field_simp [show a + b ≠ 0 by linarith]; ring
      have hcd : d / (c + d) = 1 - c / (c + d) := by field_simp [show c + d ≠ 0 by linarith]; ring
      rw [hab, hcd]
      ring

private lemma R_le_of_pull (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond n c d a b ≤ pullFirst n c d a b) :
    R (n + 1) a b c d ≤ R (n + 1) c d a b := by
  have hWeq : W (n + 1) c d a b = value (n + 1) c d a b :=
    W_eq_value_of_opt n hc hd ha hb h
  have hWle : W (n + 1) a b c d ≤ W (n + 1) c d a b := by
    rw [hWeq, swap_value (n + 1) c d a b]
    exact W_le_value (n + 1) ha hb hc hd
  have hS := S_symm (n + 1) a b c d ha hb hc hd
  unfold S at hS
  linarith only [hWle, hS]

private lemma R_le_of_gap_nonpos (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : BerryCrossing.gap n (a, b) (c, d) ≤ 0) :
    R (n + 1) a b c d ≤ R (n + 1) c d a b := by
  apply R_le_of_pull n ha hb hc hd
  have hsg := swap_gap n a b c d
  change pullFirst n a b c d - pullSecond n a b c d ≤ 0 at h
  linarith only [h, hsg]

end

end BerryRunBridge

namespace RunShift

open BerryRunBridge

noncomputable section

private lemma post_tilt {p s t : ℝ} {i f : ℕ} (hs : 0 < s) (hst : s ≤ t)
    (h : p * ((i : ℝ) + (f : ℝ)) ≤ (i : ℝ)) :
    (p * t + (i : ℝ)) / (p * t + (i : ℝ) + ((1 - p) * t + (f : ℝ))) ≤
      (p * s + (i : ℝ)) / (p * s + (i : ℝ) + ((1 - p) * s + (f : ℝ))) := by
  have ht := hs.trans_le hst
  rw [show p * t + (i : ℝ) + ((1 - p) * t + (f : ℝ)) = t + (i : ℝ) + (f : ℝ) by ring,
      show p * s + (i : ℝ) + ((1 - p) * s + (f : ℝ)) = s + (i : ℝ) + (f : ℝ) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

private lemma post_mean_ge {p r : ℝ} {i f : ℕ} (hr : 0 < r)
    (h : p * ((i : ℝ) + (f : ℝ)) ≤ (i : ℝ)) :
    p ≤ (p * r + (i : ℝ)) / (p * r + (i : ℝ) + ((1 - p) * r + (f : ℝ))) := by
  rw [show p * r + (i : ℝ) + ((1 - p) * r + (f : ℝ)) = r + (i : ℝ) + (f : ℝ) by ring,
      le_div_iff₀ (by positivity)]
  linarith only [h]

private lemma post_mean_lt {p r : ℝ} {i f : ℕ} (hr : 0 < r)
    (h : (i : ℝ) < p * ((i : ℝ) + (f : ℝ))) :
    (p * r + (i : ℝ)) / (p * r + (i : ℝ) + ((1 - p) * r + (f : ℝ))) < p := by
  rw [show p * r + (i : ℝ) + ((1 - p) * r + (f : ℝ)) = r + (i : ℝ) + (f : ℝ) by ring,
      div_lt_iff₀ (by positivity)]
  linarith only [h]

private lemma post_eq_pair (p r : ℝ) (i f : ℕ) :
    BerryCrossing.post p r (i + f) f = (p * r + (i : ℝ), (1 - p) * r + (f : ℝ)) := by
  apply Prod.ext
  · change p * r + ((i + f : ℕ) : ℝ) - (f : ℝ) = p * r + (i : ℝ)
    push_cast; ring
  · rfl

/-- Core symmetric induction on the run recursion. Whenever a state predicate `P`
is preserved by all non-crossing updates and guarantees non-positive crossing
contributions whenever an arm's posterior drops below `p`, both run scores shift
monotonically under swapping the concentrations `s < t`. -/
private lemma run_shift_of_safe {p s t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t)
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hwin1 : ∀ k ip fp jp gp, 1 ≤ k → P (k + 1) ip fp jp gp → P k (ip + 1) fp jp gp)
    (hfail1 : ∀ k ip fp jp gp, 1 ≤ k → P (k + 1) ip fp jp gp →
      p * ((ip : ℝ) + (fp : ℝ) + 1) ≤ (ip : ℝ) → P k ip (fp + 1) jp gp)
    (hwin2 : ∀ k ip fp jp gp, 1 ≤ k → P (k + 1) ip fp jp gp → P k ip fp (jp + 1) gp)
    (hfail2 : ∀ k ip fp jp gp, 1 ≤ k → P (k + 1) ip fp jp gp →
      p * ((jp : ℝ) + (gp : ℝ) + 1) ≤ (jp : ℝ) → P k ip fp jp (gp + 1))
    (hcross1 : ∀ k ip fp jp gp, 1 ≤ k → P (k + 1) ip fp jp gp →
      p * ((ip : ℝ) + (fp : ℝ)) ≤ (ip : ℝ) → p * ((jp : ℝ) + (gp : ℝ)) ≤ (jp : ℝ) →
      (ip : ℝ) < p * ((ip : ℝ) + (fp : ℝ) + 1) →
      R k (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ) + 1) (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ)) ≤
      R k (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ)) (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ) + 1))
    (hcross2 : ∀ k ip fp jp gp, 1 ≤ k → P (k + 1) ip fp jp gp →
      p * ((ip : ℝ) + (fp : ℝ)) ≤ (ip : ℝ) → p * ((jp : ℝ) + (gp : ℝ)) ≤ (jp : ℝ) →
      (jp : ℝ) < p * ((jp : ℝ) + (gp : ℝ) + 1) →
      R k (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ) + 1) (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ)) ≤
      R k (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ)) (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ) + 1)) :
    ∀ k ip fp jp gp, P k ip fp jp gp →
      p * ((ip : ℝ) + (fp : ℝ)) ≤ (ip : ℝ) →
      p * ((jp : ℝ) + (gp : ℝ)) ≤ (jp : ℝ) →
      R k (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ)) (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ)) ≤
        R k (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ)) (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ)) ∧
      R k (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ)) (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ)) ≤
        R k (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ)) (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ)) := by
  have ht : 0 < t := hs.trans_le hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  intro k
  induction k with
  | zero =>
    intro ip fp jp gp _ _ _
    simp [R]
  | succ k ih =>
    intro ip fp jp gp hP hip hjp
    cases k with
    | zero =>
      rw [R_one, R_one, R_one, R_one]
      exact ⟨post_tilt hs hst hip, post_tilt hs hst hjp⟩
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hipW : p * (((ip + 1 : ℕ) : ℝ) + (fp : ℝ)) ≤ ((ip + 1 : ℕ) : ℝ) := by
        push_cast; linarith only [hip, hp1]
      have hjpW : p * (((jp + 1 : ℕ) : ℝ) + (gp : ℝ)) ≤ ((jp + 1 : ℕ) : ℝ) := by
        push_cast; linarith only [hjp, hp1]
      constructor
      · apply R_mix (by positivity) (by positivity) (by positivity) (by positivity)
          (by positivity) (by positivity) (post_tilt hs hst hip)
        · have hw := (ih (ip + 1) fp jp gp (hwin1 (m + 1) ip fp jp gp hm1 hP) hipW hjp).1
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hw
        · by_cases hc : p * ((ip : ℝ) + (fp : ℝ) + 1) ≤ (ip : ℝ)
          · have hf := ih ip (fp + 1) jp gp (hfail1 (m + 1) ip fp jp gp hm1 hP hc)
              (by push_cast; linarith only [hc]) hjp
            have h1 : R (m + 1) (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ) + 1)
                (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ)) ≤
                R (m + 1) (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ) + 1)
                (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ)) := by
              simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf.1
            have h2 : R (m + 1) (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ))
                (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ) + 1) ≤
                R (m + 1) (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ))
                (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ) + 1) := by
              simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf.2
            exact max_le_max (sub_le_sub h1 h2) le_rfl
          · have hcr := hcross1 (m + 1) ip fp jp gp hm1 hP hip hjp (lt_of_not_ge hc)
            exact max_le ((sub_nonpos.mpr hcr).trans (le_max_right _ _)) (le_max_right _ _)
      · apply R_mix (by positivity) (by positivity) (by positivity) (by positivity)
          (by positivity) (by positivity) (post_tilt hs hst hjp)
        · have hw := (ih ip fp (jp + 1) gp (hwin2 (m + 1) ip fp jp gp hm1 hP) hip hjpW).2
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hw
        · by_cases hc : p * ((jp : ℝ) + (gp : ℝ) + 1) ≤ (jp : ℝ)
          · have hf := ih ip fp jp (gp + 1) (hfail2 (m + 1) ip fp jp gp hm1 hP hc)
              hip (by push_cast; linarith only [hc])
            have h1 : R (m + 1) (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ) + 1)
                (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ)) ≤
                R (m + 1) (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ) + 1)
                (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ)) := by
              simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf.2
            have h2 : R (m + 1) (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ))
                (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ) + 1) ≤
                R (m + 1) (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ))
                (p * t + (jp : ℝ)) ((1 - p) * t + (gp : ℝ) + 1) := by
              simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf.1
            exact max_le_max (sub_le_sub h1 h2) le_rfl
          · have hcr := hcross2 (m + 1) ip fp jp gp hm1 hP hip hjp (lt_of_not_ge hc)
            exact max_le ((sub_nonpos.mpr hcr).trans (le_max_right _ _)) (le_max_right _ _)

/-- Exact dichotomy for a crossing arm with at least as many failures (`f ≤ g`):
either the stronger arm coordinate-dominates directly, or it has strictly smaller
mass and higher mean, reducing to Berry's inequality at horizon `k - 1`. -/
private lemma cross_dichotomy {k : ℕ} {p s t : ℝ} {i f j g : ℕ}
    (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s ≤ t)
    (hfg : f ≤ g)
    (hi : p * ((i : ℝ) + (f : ℝ)) ≤ (i : ℝ))
    (hj : (j : ℝ) < p * ((j : ℝ) + (g : ℝ)))
    (hu : ((k - 1 : ℕ) : ℝ) * (1 - p) ≤ 3 ∨ k - 1 ≤ 5) :
    R k (p * t + (j : ℝ)) ((1 - p) * t + (g : ℝ)) (p * s + (i : ℝ)) ((1 - p) * s + (f : ℝ)) ≤
    R k (p * s + (i : ℝ)) ((1 - p) * s + (f : ℝ)) (p * t + (j : ℝ)) ((1 - p) * t + (g : ℝ)) := by
  have ht : 0 < t := hs.trans_le hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hfgR : (f : ℝ) ≤ (g : ℝ) := by exact_mod_cast hfg
  by_cases hdom : p * t + (j : ℝ) ≤ p * s + (i : ℝ)
  · exact (R_nonneg_and_mono k).2
      (p * t + (j : ℝ)) ((1 - p) * t + (g : ℝ)) (p * s + (i : ℝ)) ((1 - p) * s + (f : ℝ))
      (p * s + (i : ℝ)) ((1 - p) * s + (f : ℝ)) (p * t + (j : ℝ)) ((1 - p) * t + (g : ℝ))
      (by positivity) (by positivity) (by positivity) (by positivity)
      hdom (by nlinarith only [hst, hq, hfgR]) hdom (by nlinarith only [hst, hq, hfgR])
  · have hlt : p * s + (i : ℝ) < p * t + (j : ℝ) := lt_of_not_ge hdom
    have hmass : (p * s + (i : ℝ)) + ((1 - p) * s + (f : ℝ)) ≤
        (p * t + (j : ℝ)) + ((1 - p) * t + (g : ℝ)) := by
      have hts : (i : ℝ) - (j : ℝ) < p * (t - s) := by linarith only [hlt]
      have hts' : (i : ℝ) - (j : ℝ) ≤ t - s := by nlinarith only [hts, hst, hp1]
      linarith only [hts', hfgR]
    have hmean_Y : p ≤ (p * s + (i : ℝ)) / ((p * s + (i : ℝ)) + ((1 - p) * s + (f : ℝ))) :=
      post_mean_ge hs hi
    have hmean_X : (p * t + (j : ℝ)) / ((p * t + (j : ℝ)) + ((1 - p) * t + (g : ℝ))) < p :=
      post_mean_lt ht hj
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    apply R_le_of_pull (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
    apply BerryCrossing.high_mean_or_five (k - 1)
      (p * s + (i : ℝ)) ((1 - p) * s + (f : ℝ)) (p * t + (j : ℝ)) ((1 - p) * t + (g : ℝ))
      (by positivity) (by positivity) (by positivity) (by positivity)
      hmass (hmean_X.le.trans hmean_Y)
    rcases hu with hu3 | hu5
    · left
      have h1m : 1 - (p * s + (i : ℝ)) / ((p * s + (i : ℝ)) + ((1 - p) * s + (f : ℝ))) ≤ 1 - p := by
        linarith only [hmean_Y]
      exact (mul_le_mul_of_nonneg_left h1m (Nat.cast_nonneg _)).trans hu3
    · exact Or.inr hu5

/-- Regime A: `(h - 1) * (1 - p) ≤ 1` for all `h ≥ 3`, `i ≥ 1`, `0 < s < t`. -/
private lemma regime_high_p {h i : ℕ} {p s t : ℝ}
    (_hh : 3 ≤ h) (_hi : 0 < i) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (hpi : 1 < ((i : ℝ) + 1) * (1 - p))
    (hbound : ((h : ℝ) - 1) * (1 - p) ≤ 1) :
    R h (p * t + (i : ℝ)) ((1 - p) * t + 1) (p * s) ((1 - p) * s) -
      R h (p * s) ((1 - p) * s) (p * t + (i : ℝ)) ((1 - p) * t + 1) ≤
    R h (p * s + (i : ℝ)) ((1 - p) * s + 1) (p * t) ((1 - p) * t) -
      R h (p * t) ((1 - p) * t) (p * s + (i : ℝ)) ((1 - p) * s + 1) := by
  have ht : 0 < t := hs.trans hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hhi : h ≤ i + 1 := by
    have hlt : (h : ℝ) - 1 < (i : ℝ) + 1 := by nlinarith only [hbound, hpi, hq]
    have hlt' : h < i + 2 := by exact_mod_cast (show (h : ℝ) < ((i + 2 : ℕ) : ℝ) by push_cast; linarith)
    omega
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k ip fp jp gp =>
    k + (ip - i) + (fp - 1) + jp + gp ≤ h ∧ i ≤ ip ∧ 1 ≤ fp ∧ (gp = 0 ∨ k ≤ 1)
  have hres := run_shift_of_safe hp hp1 hs hst.le P
    (fun k ip fp jp gp hk hP => by
      refine ⟨by omega, by omega, hP.2.2.1, ?_⟩
      rcases hP.2.2.2 with h0 | h1
      · exact Or.inl h0
      · omega)
    (fun k ip fp jp gp hk hP _ => by
      refine ⟨by omega, hP.2.1, by omega, ?_⟩
      rcases hP.2.2.2 with h0 | h1
      · exact Or.inl h0
      · omega)
    (fun k ip fp jp gp hk hP => by
      refine ⟨by omega, hP.2.1, hP.2.2.1, ?_⟩
      rcases hP.2.2.2 with h0 | h1
      · exact Or.inl h0
      · omega)
    (fun k ip fp jp gp hk hP hge => by
      have hgp0 : gp = 0 := by rcases hP.2.2.2 with h0 | h1; exact h0; omega
      subst hgp0
      refine ⟨by omega, hP.2.1, hP.2.2.1, ?_⟩
      by_cases hk1 : k ≤ 1
      · exact Or.inr hk1
      · exfalso
        have hjp_lt : (jp : ℝ) + 1 < (h : ℝ) - 1 := by
          have : jp + 2 < h := by omega
          have hcast : ((jp + 2 : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have hlt1 : ((jp : ℝ) + 1) * (1 - p) < 1 := by
          nlinarith only [hjp_lt, hbound, hq]
        simp only [Nat.cast_zero, add_zero] at hge
        linarith only [hge, hlt1])
    (fun k ip fp jp gp hk hP hip hjp hlt => by
      have hgp0 : gp = 0 := by rcases hP.2.2.2 with h0 | h1; exact h0; omega
      subst hgp0
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      apply R_le_of_pull (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
      have hmass : (p * s + (jp : ℝ)) + ((1 - p) * s + (0 : ℕ)) ≤
          (p * t + (ip : ℝ)) + ((1 - p) * t + (fp : ℝ) + 1) := by
        have hle : jp ≤ ip + fp + 1 := by omega
        have hleR : (jp : ℝ) ≤ (ip : ℝ) + (fp : ℝ) + 1 := by exact_mod_cast hle
        push_cast; linarith only [hst, hleR]
      have hmean_Y : p ≤ (p * s + (jp : ℝ)) / ((p * s + (jp : ℝ)) + ((1 - p) * s + (0 : ℕ))) :=
        post_mean_ge hs hjp
      have hmean_X : (p * t + (ip : ℝ)) / ((p * t + (ip : ℝ)) + ((1 - p) * t + (fp : ℝ) + 1)) < p := by
        have := post_mean_lt (p := p) (i := ip) (f := fp + 1) ht (by push_cast; linarith only [hlt])
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this
      apply BerryCrossing.high_mean_or_five (k - 1)
        (p * s + (jp : ℝ)) ((1 - p) * s + (0 : ℕ))
        (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ) + 1)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hmass (hmean_X.le.trans hmean_Y)
      left
      have hkm : ((k - 1 : ℕ) : ℝ) ≤ (h : ℝ) - 1 := by
        have : k - 1 + 1 ≤ h := by omega
        have hc : ((k - 1 + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
        push_cast at hc; linarith
      have h1m : 1 - (p * s + (jp : ℝ)) / ((p * s + (jp : ℝ)) + ((1 - p) * s + (0 : ℕ))) ≤ 1 - p := by
        linarith only [hmean_Y]
      calc ((k - 1 : ℕ) : ℝ) * (1 - (p * s + (jp : ℝ)) / ((p * s + (jp : ℝ)) + ((1 - p) * s + (0 : ℕ))))
          ≤ ((k - 1 : ℕ) : ℝ) * (1 - p) := mul_le_mul_of_nonneg_left h1m (Nat.cast_nonneg _)
        _ ≤ ((h : ℝ) - 1) * (1 - p) := mul_le_mul_of_nonneg_right hkm hq.le
        _ ≤ 3 := by linarith only [hbound])
    (fun k ip fp jp gp hk hP hip hjp hlt => by
      have hgp0 : gp = 0 := by rcases hP.2.2.2 with h0 | h1; exact h0; omega
      subst hgp0
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      by_cases hmass : (p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ)) ≤
          (p * t + (jp : ℝ)) + ((1 - p) * t + (0 : ℕ) + 1)
      · apply R_le_of_pull (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
        have hmean_Y : p ≤ (p * s + (ip : ℝ)) / ((p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ))) :=
          post_mean_ge hs hip
        have hmean_X : (p * t + (jp : ℝ)) / ((p * t + (jp : ℝ)) + ((1 - p) * t + (0 : ℕ) + 1)) < p := by
          have := post_mean_lt (p := p) (i := jp) (f := 0 + 1) ht (by push_cast at hlt ⊢; linarith only [hlt])
          simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc] using this
        apply BerryCrossing.high_mean_or_five (k - 1)
          (p * s + (ip : ℝ)) ((1 - p) * s + (fp : ℝ))
          (p * t + (jp : ℝ)) ((1 - p) * t + (0 : ℕ) + 1)
          (by positivity) (by positivity) (by positivity) (by positivity)
          hmass (hmean_X.le.trans hmean_Y)
        left
        have hkm : ((k - 1 : ℕ) : ℝ) ≤ (h : ℝ) - 1 := by
          have : k - 1 + 1 ≤ h := by omega
          have hc : ((k - 1 + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
          push_cast at hc; linarith
        have h1m : 1 - (p * s + (ip : ℝ)) / ((p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ))) ≤ 1 - p := by
          linarith only [hmean_Y]
        calc ((k - 1 : ℕ) : ℝ) * (1 - (p * s + (ip : ℝ)) / ((p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ))))
            ≤ ((k - 1 : ℕ) : ℝ) * (1 - p) := mul_le_mul_of_nonneg_left h1m (Nat.cast_nonneg _)
          _ ≤ ((h : ℝ) - 1) * (1 - p) := mul_le_mul_of_nonneg_right hkm hq.le
          _ ≤ 3 := by linarith only [hbound]
      · apply R_le_of_gap_nonpos (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
        have hlt_m : (p * t + (jp : ℝ)) + ((1 - p) * t + (0 : ℕ) + 1) ≤
            (p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ)) := (lt_of_not_ge hmass).le
        have hA : BerryCrossing.valid (p * t + (jp : ℝ), (1 - p) * t + (0 : ℕ) + 1) :=
          ⟨by positivity, by positivity⟩
        have hB : BerryCrossing.valid (p * s + (ip : ℝ), (1 - p) * s + (fp : ℝ)) :=
          ⟨by positivity, by positivity⟩
        have hself := BerryCrossing.gap_self (k - 1) (p * s + (ip : ℝ), (1 - p) * s + (fp : ℝ))
        rw [← hself]
        apply BerryCrossing.aligned (k - 1) hA hB hB hlt_m
        dsimp only [BerryCrossing.mass]
        have hmA : (p * t + (jp : ℝ)) + ((1 - p) * t + (0 : ℕ) + 1) + ((k - 1 : ℕ) : ℝ) =
            t + ((jp : ℝ) + (k : ℝ)) := by
          have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            have : k - 1 + 1 = k := by omega
            exact_mod_cast this
          push_cast; linarith only [hkcast]
        have hmB : (p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ)) + ((k - 1 : ℕ) : ℝ) =
            s + (ip : ℝ) + (fp : ℝ) + ((k - 1 : ℕ) : ℝ) := by ring
        rw [hmA, hmB]
        have hjk : (jp : ℝ) + (k : ℝ) ≤ (h : ℝ) - 1 := by
          have : jp + k + 1 ≤ h := by omega
          have hc : ((jp + k + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
          push_cast at hc; linarith
        have hA2 : (1 - p) * (t + ((jp : ℝ) + (k : ℝ))) ≤ (1 - p) * t + (0 : ℕ) + 1 := by
          push_cast
          have h1 : ((jp : ℝ) + (k : ℝ)) * (1 - p) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hjk hq.le).trans hbound
          nlinarith only [h1]
        have hB2 : (1 - p) * s + (fp : ℝ) ≤ (1 - p) * (s + (ip : ℝ) + (fp : ℝ) + ((k - 1 : ℕ) : ℝ)) := by
          have h1 : (fp : ℝ) ≤ (1 - p) * ((ip : ℝ) + (fp : ℝ)) := by linarith only [hip]
          have h2 : 0 ≤ (1 - p) * ((k - 1 : ℕ) : ℝ) := mul_nonneg hq.le (Nat.cast_nonneg _)
          nlinarith only [h1, h2]
        nlinarith only [hA2, hB2, hq, hs, ht,
          show (0 : ℝ) ≤ t + ((jp : ℝ) + (k : ℝ)) by positivity,
          show (0 : ℝ) ≤ s + (ip : ℝ) + (fp : ℝ) + ((k - 1 : ℕ) : ℝ) by positivity])
    h i 1 0 0 ⟨by omega, le_rfl, le_rfl, Or.inl rfl⟩
    (by push_cast; linarith only [hpi]) (by simp)
  simpa only [Nat.cast_one, Nat.cast_zero, add_zero] using sub_le_sub hres.1 hres.2

/-- Regime B: `(h + i + 1) * (1 - p) ≤ 3` for all `h ≥ 3`, `i ≥ 1`, `0 < s < t`. -/
private lemma regime_no_drop {h i : ℕ} {p s t : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (hpi : 1 < ((i : ℝ) + 1) * (1 - p))
    (hbound : ((h : ℝ) + (i : ℝ) + 1) * (1 - p) ≤ 3) :
    R h (p * t + (i : ℝ)) ((1 - p) * t + 1) (p * s) ((1 - p) * s) -
      R h (p * s) ((1 - p) * s) (p * t + (i : ℝ)) ((1 - p) * t + 1) ≤
    R h (p * s + (i : ℝ)) ((1 - p) * s + 1) (p * t) ((1 - p) * t) -
      R h (p * t) ((1 - p) * t) (p * s + (i : ℝ)) ((1 - p) * s + 1) := by
  have ht : 0 < t := hs.trans hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  let N := h + i + 1
  have huN : (N : ℝ) * (1 - p) ≤ 3 ∨ N ≤ 5 := by
    left; unfold N; push_cast; exact hbound
  have hsafe : BerryCrossing.Safe N p := by
    apply BerryCrossing.no_drop hp hp1 huN
    intro m hm s' t' hs' hst'
    apply BerryCrossing.high_prior m p hp hp1 _ s' t' hs' hst'
    left
    have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.le
    calc (m : ℝ) * (1 - p) ≤ (N : ℝ) * (1 - p) := mul_le_mul_of_nonneg_right hle hq.le
      _ ≤ 3 := by unfold N; push_cast; exact hbound
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k ip fp jp gp =>
    k + ip + fp + jp + gp ≤ N ∧ 1 ≤ ip + fp
  have hres := run_shift_of_safe hp hp1 hs hst.le P
    (fun k ip fp jp gp _ hP => ⟨by omega, by omega⟩)
    (fun k ip fp jp gp _ hP _ => ⟨by omega, by omega⟩)
    (fun k ip fp jp gp _ hP => ⟨by omega, hP.2⟩)
    (fun k ip fp jp gp _ hP _ => ⟨by omega, hP.2⟩)
    (fun k ip fp jp gp hk hP hip hjp hlt => by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      apply R_le_of_gap_nonpos (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
      have h1 := hsafe (k - 1) (ip + (fp + 1)) (jp + gp) (fp + 1) gp
        (by omega) (by omega) (by omega) (by omega)
        (by push_cast; linarith only [hlt]) (by push_cast; linarith only [hjp]) s t hs hst.le
      rw [post_eq_pair, post_eq_pair] at h1
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1)
    (fun k ip fp jp gp hk hP hip hjp hlt => by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      apply R_le_of_gap_nonpos (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
      have h1 := hsafe (k - 1) (jp + (gp + 1)) (ip + fp) (gp + 1) fp
        (by omega) (by omega) (by omega) (by omega)
        (by push_cast; linarith only [hlt]) (by push_cast; linarith only [hip]) s t hs hst.le
      rw [post_eq_pair, post_eq_pair] at h1
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1)
    h i 1 0 0 ⟨by unfold N; omega, by omega⟩
    (by push_cast; linarith only [hpi]) (by simp)
  simpa only [Nat.cast_one, Nat.cast_zero, add_zero] using sub_le_sub hres.1 hres.2

/-- Monotonicity of `(p*s + k) / (s + k + f)` in `k` (all `p ∈ (0, 1)`, `s > 0`). -/
private lemma post_mono_k {p s : ℝ} {k₁ k₂ f : ℕ} (hp1 : p < 1) (hs : 0 < s) (hk : k₁ ≤ k₂) :
    (p * s + (k₁ : ℝ)) / (s + (k₁ : ℝ) + (f : ℝ)) ≤
      (p * s + (k₂ : ℝ)) / (s + (k₂ : ℝ) + (f : ℝ)) := by
  have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (1 - p) * s + (f : ℝ) := by nlinarith only [hp1, hs, Nat.cast_nonneg (α := ℝ) f]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hkR) h1]

/-- Elementary product bound for `h = 4, 5`: `(p*t+1)/(t+2) ≤ (p*s+k+1)/(s+k+3)`
whenever `k ≥ 1` and `p * (k + 2) ≤ k`. -/
private lemma pW_cross_f2 {p s t : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hk1 : 1 ≤ k) (hkp : p * ((k : ℝ) + 2) ≤ (k : ℝ)) :
    (p * t + 1) / (t + 2) ≤ (p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 3) := by
  have ht := hs.trans_le hst
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases hp2 : 2 * p ≤ 1
  · have h1 : (p * t + 1) * (s + 2) ≤ (p * s + 1) * (t + 2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 1 - 2 * p by linarith)]
    have h2 : (p * s + 1) * (s + (k : ℝ) + 3) ≤ (p * s + (k : ℝ) + 1) * (s + 2) := by
      have hm : p * ((k : ℝ) + 1) ≤ (k : ℝ) := by linarith only [hkp, hp]
      nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hm), hkR]
    have h3 : (p * t + 1) / (t + 2) ≤ (p * s + 1) / (s + 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr h1
    have h4 : (p * s + 1) / (s + 2) ≤ (p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 3) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr h2
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (h3.trans h4)
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 1 < k := by
        by_contra! hle
        have : k = 1 := by omega
        subst this; simp at hkp; linarith
      exact_mod_cast this
    have hkp' : p * ((k : ℝ) + 3) ≤ (k : ℝ) + 1 := by linarith only [hkp, hp1]
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hkp'),
      mul_nonneg hs.le (show 0 ≤ 2 * p - 1 by linarith), hk2]

/-- Elementary `R 2` bound for `f = 3, g = 0, j = 0` (used at `h = 5`). -/
private lemma prod2_cross_f3 {p s t : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hk1 : 1 ≤ k) (hkp : p * ((k : ℝ) + 3) ≤ (k : ℝ)) :
    (p * t / (t + 1)) * ((p * t + 1) / (t + 2)) ≤
      ((p * s + (k : ℝ)) / (s + (k : ℝ) + 3)) * ((p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 4)) := by
  have ht := hs.trans_le hst
  by_cases hp3 : 1 / 3 ≤ p
  · have hX : (p * t / (t + 1)) * ((p * t + 1) / (t + 2)) ≤ p * p := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      have hterm : 0 ≤ p * t * (3 * p - 1) :=
        mul_nonneg (mul_nonneg hp.le ht.le) (by linarith only [hp3])
      nlinarith only [hterm, sq_nonneg p]
    have hY1 : p ≤ (p * s + (k : ℝ)) / (s + (k : ℝ) + 3) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hkp]
    have hY2 : p ≤ (p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hkp, hp1]
    exact hX.trans (mul_le_mul hY1 hY2 hp.le (by positivity))
  · have hp3' : p < 1 / 3 := lt_of_not_ge hp3
    have h13p : 0 < 1 - 3 * p := by linarith
    have hX_s : (p * t / (t + 1)) * ((p * t + 1) / (t + 2)) ≤ p ^ 2 + p * (1 - 3 * p) / (s + 2) := by
      have hdiff : (p * t / (t + 1)) * ((p * t + 1) / (t + 2)) - p ^ 2 =
          p * (t * (1 - 3 * p) - 2 * p) / ((t + 1) * (t + 2)) := by
        field_simp [show t + 1 ≠ 0 by positivity, show t + 2 ≠ 0 by positivity]; ring
      have h1 : p * (t * (1 - 3 * p) - 2 * p) / ((t + 1) * (t + 2)) ≤
          p * (1 - 3 * p) / (s + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hA : 0 ≤ p * (1 - 3 * p) := mul_nonneg hp.le h13p.le
        have hB : t * (s + 2) ≤ (t + 1) * (t + 2) := by nlinarith only [hst, ht]
        have hC : 0 ≤ 2 * p ^ 2 * (s + 2) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hB hA, hC]
      linarith only [hdiff, h1]
    have hX_5 : (p * t / (t + 1)) * ((p * t + 1) / (t + 2)) ≤ p ^ 2 + p * (1 - 3 * p) / 5 := by
      have hdiff : (p * t / (t + 1)) * ((p * t + 1) / (t + 2)) - p ^ 2 =
          p * (t * (1 - 3 * p) - 2 * p) / ((t + 1) * (t + 2)) := by
        field_simp [show t + 1 ≠ 0 by positivity, show t + 2 ≠ 0 by positivity]; ring
      have h1 : p * (t * (1 - 3 * p) - 2 * p) / ((t + 1) * (t + 2)) ≤
          p * (1 - 3 * p) / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq : 5 * t ≤ (t + 1) * (t + 2) := by nlinarith only [sq_nonneg (t - 1)]
        have hA : 0 ≤ p * (1 - 3 * p) := mul_nonneg hp.le h13p.le
        nlinarith only [mul_le_mul_of_nonneg_left hsq hA, sq_nonneg p]
      linarith only [hdiff, h1]
    by_cases hp4 : p ≤ 1 / 4
    · have hmono : ((p * s + 1) / (s + 4)) * ((p * s + 2) / (s + 5)) ≤
          ((p * s + (k : ℝ)) / (s + (k : ℝ) + 3)) * ((p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 4)) := by
        have hm1 := post_mono_k (k₁ := 1) (k₂ := k) (f := 3) hp1 hs hk1
        have hm2 := post_mono_k (k₁ := 2) (k₂ := k + 1) (f := 3) hp1 hs (by omega)
        push_cast at hm1 hm2
        have heq1 : s + 1 + 3 = s + 4 := by ring
        have heq2 : s + 2 + 3 = s + 5 := by ring
        have heq3 : s + ((k : ℝ) + 1) + 3 = s + (k : ℝ) + 4 := by ring
        rw [heq1] at hm1; rw [heq2, heq3] at hm2
        rw [show p * s + ((k : ℝ) + 1) = p * s + (k : ℝ) + 1 by ring] at hm2
        exact mul_le_mul hm1 hm2 (by positivity) (by positivity)
      refine le_trans ?_ hmono
      by_cases hs3 : s ≤ 3
      · refine hX_5.trans ?_
        rw [show p ^ 2 + p * (1 - 3 * p) / 5 = (p ^ 2 * 5 + p * (1 - 3 * p)) / 5 by ring,
            div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpoly : 5 * ((p * s + 1) * (p * s + 2)) -
            (p ^ 2 * 5 + p * (1 - 3 * p)) * ((s + 4) * (s + 5)) =
            (10 - 20 * p - 40 * p ^ 2) + s * p * (1 - 3 * p) * (6 - s) := by ring
        have h1 : 0 ≤ 10 - 20 * p - 40 * p ^ 2 := by nlinarith only [hp, hp4]
        have h6s : 0 ≤ 6 - s := by linarith only [hs3]
        have h2 : 0 ≤ s * p * (1 - 3 * p) * (6 - s) := by positivity
        linarith only [hpoly, h1, h2]
      · have hs3' : 3 < s := lt_of_not_ge hs3
        refine hX_s.trans ?_
        have hadd : p ^ 2 + p * (1 - 3 * p) / (s + 2) =
            (p ^ 2 * (s + 2) + p * (1 - 3 * p)) / (s + 2) := by
          field_simp [show s + 2 ≠ 0 by positivity]
        rw [hadd, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : (s + 2) * ((p * s + 1) * (p * s + 2)) -
            (p ^ 2 * (s + 2) + p * (1 - 3 * p)) * ((s + 4) * (s + 5)) =
            (4 - 20 * p + 20 * p ^ 2) + s * (2 - 3 * p - 11 * p ^ 2) + 2 * s ^ 2 * p * (1 - 3 * p) := by ring
        have h1 : 0 ≤ 4 - 20 * p + 20 * p ^ 2 := by nlinarith only [hp, hp4]
        have h2 : 0 ≤ 2 - 3 * p - 11 * p ^ 2 := by nlinarith only [hp, hp4]
        have h3 : 0 ≤ 2 * s ^ 2 * p * (1 - 3 * p) := by positivity
        nlinarith only [hpoly, h1, h2, h3, hs3']
    · have hp4' : 1 / 4 < p := lt_of_not_ge hp4
      have hk2 : 2 ≤ k := by
        by_contra! hlt2
        have : k = 1 := by omega
        subst this; simp at hkp; linarith
      have hmono : ((p * s + 2) / (s + 5)) * ((p * s + 3) / (s + 6)) ≤
          ((p * s + (k : ℝ)) / (s + (k : ℝ) + 3)) * ((p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 4)) := by
        have hm1 := post_mono_k (k₁ := 2) (k₂ := k) (f := 3) hp1 hs hk2
        have hm2 := post_mono_k (k₁ := 3) (k₂ := k + 1) (f := 3) hp1 hs (by omega)
        push_cast at hm1 hm2
        have heq1 : s + 2 + 3 = s + 5 := by ring
        have heq2 : s + 3 + 3 = s + 6 := by ring
        have heq3 : s + ((k : ℝ) + 1) + 3 = s + (k : ℝ) + 4 := by ring
        rw [heq1] at hm1; rw [heq2, heq3] at hm2
        rw [show p * s + ((k : ℝ) + 1) = p * s + (k : ℝ) + 1 by ring] at hm2
        exact mul_le_mul hm1 hm2 (by positivity) (by positivity)
      refine le_trans ?_ hmono
      by_cases hs3 : s ≤ 3
      · refine hX_5.trans ?_
        rw [show p ^ 2 + p * (1 - 3 * p) / 5 = (p ^ 2 * 5 + p * (1 - 3 * p)) / 5 by ring,
            div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpoly : 5 * ((p * s + 2) * (p * s + 3)) -
            (p ^ 2 * 5 + p * (1 - 3 * p)) * ((s + 5) * (s + 6)) =
            (30 - 30 * p - 60 * p ^ 2) + s * p * (14 - 22 * p - s * (1 - 3 * p)) := by ring
        have h1 : 0 ≤ 30 - 30 * p - 60 * p ^ 2 := by nlinarith only [hp, hp3']
        have h2 : 0 ≤ 14 - 22 * p - s * (1 - 3 * p) := by nlinarith only [hp4', hp3', hs, hs3]
        have h3 : 0 ≤ s * p * (14 - 22 * p - s * (1 - 3 * p)) := by positivity
        linarith only [hpoly, h1, h3]
      · have hs3' : 3 < s := lt_of_not_ge hs3
        refine hX_s.trans ?_
        have hadd : p ^ 2 + p * (1 - 3 * p) / (s + 2) =
            (p ^ 2 * (s + 2) + p * (1 - 3 * p)) / (s + 2) := by
          field_simp [show s + 2 ≠ 0 by positivity]
        rw [hadd, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : (s + 2) * ((p * s + 2) * (p * s + 3)) -
            (p ^ 2 * (s + 2) + p * (1 - 3 * p)) * ((s + 5) * (s + 6)) =
            (12 - 30 * p + 30 * p ^ 2) + s * (6 - p - 19 * p ^ 2) + 4 * s ^ 2 * p * (1 - 2 * p) := by ring
        have h1 : 0 ≤ 12 - 30 * p + 30 * p ^ 2 := by nlinarith only [sq_nonneg (p - 1 / 2)]
        have h2 : 0 ≤ 6 - p - 19 * p ^ 2 := by nlinarith only [hp, hp3']
        have h12p : 0 ≤ 1 - 2 * p := by linarith only [hp3']
        have h3 : 0 ≤ 4 * s ^ 2 * p * (1 - 2 * p) := by positivity
        nlinarith only [hpoly, h1, h2, h3, hs3']

/-- Elementary product bound for `f = 2, g = 0, j = 0, k = 3` (used at `h = 5`):
`p(X) * p(W^2 X) ≤ p(Y) * p(W^2 Y)`. -/
private lemma prod2_W2_cross_f2 {p s t : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hk1 : 1 ≤ k) (hkp : p * ((k : ℝ) + 2) ≤ (k : ℝ)) :
    (p * t / (t + 1)) * ((p * t + 2) / (t + 3)) ≤
      ((p * s + (k : ℝ)) / (s + (k : ℝ) + 2)) * ((p * s + (k : ℝ) + 2) / (s + (k : ℝ) + 4)) := by
  have ht := hs.trans_le hst
  by_cases hp2 : 1 / 2 ≤ p
  · have hX : (p * t / (t + 1)) * ((p * t + 2) / (t + 3)) ≤ p * p := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      have hterm : 0 ≤ 2 * p * t * (2 * p - 1) :=
        mul_nonneg (by positivity) (by linarith only [hp2])
      nlinarith only [hterm, sq_nonneg p]
    have hY1 : p ≤ (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hkp]
    have hY2 : p ≤ (p * s + (k : ℝ) + 2) / (s + (k : ℝ) + 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hkp, hp1]
    exact hX.trans (mul_le_mul hY1 hY2 hp.le (by positivity))
  · have hp2' : p < 1 / 2 := lt_of_not_ge hp2
    have h12p : 0 < 1 - 2 * p := by linarith
    have hX_s : (p * t / (t + 1)) * ((p * t + 2) / (t + 3)) ≤ p ^ 2 + p * (2 - 4 * p) / (s + 3) := by
      have hdiff : (p * t / (t + 1)) * ((p * t + 2) / (t + 3)) - p ^ 2 =
          p * (t * (2 - 4 * p) - 3 * p) / ((t + 1) * (t + 3)) := by
        field_simp [show t + 1 ≠ 0 by positivity, show t + 3 ≠ 0 by positivity]; ring
      have h1 : p * (t * (2 - 4 * p) - 3 * p) / ((t + 1) * (t + 3)) ≤
          p * (2 - 4 * p) / (s + 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hA : 0 ≤ p * (2 - 4 * p) := mul_nonneg hp.le (by linarith only [h12p])
        have hB : t * (s + 3) ≤ (t + 1) * (t + 3) := by nlinarith only [hst, ht]
        have hC : 0 ≤ 3 * p ^ 2 * (s + 3) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hB hA, hC]
      linarith only [hdiff, h1]
    have hX_7 : (p * t / (t + 1)) * ((p * t + 2) / (t + 3)) ≤ p ^ 2 + p * (2 - 4 * p) / 7 := by
      have hdiff : (p * t / (t + 1)) * ((p * t + 2) / (t + 3)) - p ^ 2 =
          p * (t * (2 - 4 * p) - 3 * p) / ((t + 1) * (t + 3)) := by
        field_simp [show t + 1 ≠ 0 by positivity, show t + 3 ≠ 0 by positivity]; ring
      have h1 : p * (t * (2 - 4 * p) - 3 * p) / ((t + 1) * (t + 3)) ≤
          p * (2 - 4 * p) / 7 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq : 7 * t ≤ (t + 1) * (t + 3) := by nlinarith only [sq_nonneg (t - 3 / 2)]
        have hA : 0 ≤ p * (2 - 4 * p) := mul_nonneg hp.le (by linarith only [h12p])
        nlinarith only [mul_le_mul_of_nonneg_left hsq hA, sq_nonneg p]
      linarith only [hdiff, h1]
    by_cases hp3 : p ≤ 1 / 3
    · have hmono : ((p * s + 1) / (s + 3)) * ((p * s + 3) / (s + 5)) ≤
          ((p * s + (k : ℝ)) / (s + (k : ℝ) + 2)) * ((p * s + (k : ℝ) + 2) / (s + (k : ℝ) + 4)) := by
        have hm1 := post_mono_k (k₁ := 1) (k₂ := k) (f := 2) hp1 hs hk1
        have hm2 := post_mono_k (k₁ := 3) (k₂ := k + 2) (f := 2) hp1 hs (by omega)
        push_cast at hm1 hm2
        have heq1 : s + 1 + 2 = s + 3 := by ring
        have heq2 : s + 3 + 2 = s + 5 := by ring
        have heq3 : s + ((k : ℝ) + 2) + 2 = s + (k : ℝ) + 4 := by ring
        rw [heq1] at hm1; rw [heq2, heq3] at hm2
        rw [show p * s + ((k : ℝ) + 2) = p * s + (k : ℝ) + 2 by ring] at hm2
        exact mul_le_mul hm1 hm2 (by positivity) (by positivity)
      refine le_trans ?_ hmono
      by_cases hs4 : s ≤ 4
      · refine hX_7.trans ?_
        rw [show p ^ 2 + p * (2 - 4 * p) / 7 = (p ^ 2 * 7 + p * (2 - 4 * p)) / 7 by ring,
            div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpoly : 7 * ((p * s + 1) * (p * s + 3)) -
            (p ^ 2 * 7 + p * (2 - 4 * p)) * ((s + 3) * (s + 5)) =
            (21 - 30 * p - 45 * p ^ 2) + 2 * s * p * (1 - 2 * p) * (6 - s) := by ring
        have h1 : 0 ≤ 21 - 30 * p - 45 * p ^ 2 := by nlinarith only [hp, hp3]
        have h6s : 0 ≤ 6 - s := by linarith only [hs4]
        have h2 : 0 ≤ 2 * s * p * (1 - 2 * p) * (6 - s) := by positivity
        linarith only [hpoly, h1, h2]
      · have hs4' : 4 < s := lt_of_not_ge hs4
        refine hX_s.trans ?_
        have hadd : p ^ 2 + p * (2 - 4 * p) / (s + 3) =
            (p ^ 2 * (s + 3) + p * (2 - 4 * p)) / (s + 3) := by
          field_simp [show s + 3 ≠ 0 by positivity]
        rw [hadd, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : (s + 3) * ((p * s + 1) * (p * s + 3)) -
            (p ^ 2 * (s + 3) + p * (2 - 4 * p)) * ((s + 3) * (s + 5)) =
            (9 - 30 * p + 15 * p ^ 2) + s * (3 - 4 * p - 7 * p ^ 2) + 2 * s ^ 2 * p * (1 - 2 * p) := by ring
        have h1 : 0 ≤ 9 - 30 * p + 15 * p ^ 2 := by nlinarith only [hp, hp3]
        have h2 : 0 ≤ 3 - 4 * p - 7 * p ^ 2 := by nlinarith only [hp, hp3]
        have h3 : 0 ≤ 2 * s ^ 2 * p * (1 - 2 * p) := by positivity
        nlinarith only [hpoly, h1, h2, h3, hs4']
    · have hp3' : 1 / 3 < p := lt_of_not_ge hp3
      have hk2 : 2 ≤ k := by
        by_contra! hlt2
        have : k = 1 := by omega
        subst this; simp at hkp; linarith
      have hmono : ((p * s + 2) / (s + 4)) * ((p * s + 4) / (s + 6)) ≤
          ((p * s + (k : ℝ)) / (s + (k : ℝ) + 2)) * ((p * s + (k : ℝ) + 2) / (s + (k : ℝ) + 4)) := by
        have hm1 := post_mono_k (k₁ := 2) (k₂ := k) (f := 2) hp1 hs hk2
        have hm2 := post_mono_k (k₁ := 4) (k₂ := k + 2) (f := 2) hp1 hs (by omega)
        push_cast at hm1 hm2
        have heq1 : s + 2 + 2 = s + 4 := by ring
        have heq2 : s + 4 + 2 = s + 6 := by ring
        have heq3 : s + ((k : ℝ) + 2) + 2 = s + (k : ℝ) + 4 := by ring
        rw [heq1] at hm1; rw [heq2, heq3] at hm2
        rw [show p * s + ((k : ℝ) + 2) = p * s + (k : ℝ) + 2 by ring] at hm2
        exact mul_le_mul hm1 hm2 (by positivity) (by positivity)
      refine le_trans ?_ hmono
      by_cases hs4 : s ≤ 4
      · refine hX_7.trans ?_
        rw [show p ^ 2 + p * (2 - 4 * p) / 7 = (p ^ 2 * 7 + p * (2 - 4 * p)) / 7 by ring,
            div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpoly : 7 * ((p * s + 2) * (p * s + 4)) -
            (p ^ 2 * 7 + p * (2 - 4 * p)) * ((s + 4) * (s + 6)) =
            (56 - 48 * p - 72 * p ^ 2) + s * p * (22 - 30 * p - s * (2 - 4 * p)) := by ring
        have h1 : 0 ≤ 56 - 48 * p - 72 * p ^ 2 := by nlinarith only [hp, hp2']
        have h2 : 0 ≤ 22 - 30 * p - s * (2 - 4 * p) := by nlinarith only [hp3', hp2', hs, hs4]
        have h3 : 0 ≤ s * p * (22 - 30 * p - s * (2 - 4 * p)) := by positivity
        linarith only [hpoly, h1, h3]
      · have hs4' : 4 < s := lt_of_not_ge hs4
        refine hX_s.trans ?_
        have hadd : p ^ 2 + p * (2 - 4 * p) / (s + 3) =
            (p ^ 2 * (s + 3) + p * (2 - 4 * p)) / (s + 3) := by
          field_simp [show s + 3 ≠ 0 by positivity]
        rw [hadd, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : (s + 3) * ((p * s + 2) * (p * s + 4)) -
            (p ^ 2 * (s + 3) + p * (2 - 4 * p)) * ((s + 4) * (s + 6)) =
            24 * (1 - p) ^ 2 + s * (8 - 2 * p - 14 * p ^ 2) + 2 * s ^ 2 * p * (2 - 3 * p) := by ring
        have h1 : 0 ≤ 24 * (1 - p) ^ 2 := by positivity
        have h2 : 0 ≤ 8 - 2 * p - 14 * p ^ 2 := by nlinarith only [hp, hp2']
        have h23p : 0 ≤ 2 - 3 * p := by linarith only [hp2']
        have h3 : 0 ≤ 2 * s ^ 2 * p * (2 - 3 * p) := by positivity
        nlinarith only [hpoly, h1, h2, h3, hs4']

/-- `R 2` comparison for `X = (p*t, (1-p)*t + 1)` vs `Y = (p*s + k, (1-p)*s + f)` when `f ∈ {2, 3}`. -/
private lemma R2_cross_le {p s t : ℝ} {k f : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hk1 : 1 ≤ k) (hkp : p * ((k : ℝ) + (f : ℝ)) ≤ (k : ℝ))
    (hf : f = 2 ∨ f = 3) :
    R 2 (p * t) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + (f : ℝ)) ≤
    R 2 (p * s + (k : ℝ)) ((1 - p) * s + (f : ℝ)) (p * t) ((1 - p) * t + 1) := by
  have ht := hs.trans_le hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [R_two (by positivity) (by positivity), R_two (by positivity) (by positivity)]
  have hpx_py : p * t / (p * t + ((1 - p) * t + 1)) ≤
      (p * s + (k : ℝ)) / (p * s + (k : ℝ) + ((1 - p) * s + (f : ℝ))) := by
    have h1 : p * t / (p * t + ((1 - p) * t + 1)) < p := by
      simpa only [Nat.cast_zero, add_zero, Nat.cast_one] using
        post_mean_lt (p := p) (i := 0) (f := 1) ht (by simpa using hp)
    have h2 : p ≤ (p * s + (k : ℝ)) / (p * s + (k : ℝ) + ((1 - p) * s + (f : ℝ))) :=
      post_mean_ge hs hkp
    exact h1.le.trans h2
  apply max_le_max
  · have heqX1 : p * t + ((1 - p) * t + 1) = t + 1 := by ring
    have heqX2 : p * t + 1 + ((1 - p) * t + 1) = t + 2 := by ring
    have heqY1 : p * s + (k : ℝ) + ((1 - p) * s + (f : ℝ)) = s + (k : ℝ) + (f : ℝ) := by ring
    have heqY2 : p * s + (k : ℝ) + 1 + ((1 - p) * s + (f : ℝ)) = s + (k : ℝ) + (f : ℝ) + 1 := by ring
    rw [heqX1, heqX2, heqY1, heqY2]
    rcases hf with rfl | rfl
    · have hp1' : p * t / (t + 1) ≤ (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) := by
        rw [heqX1, heqY1] at hpx_py
        push_cast at hpx_py
        exact hpx_py
      push_cast at hkp ⊢
      have hpW := pW_cross_f2 hp hp1 hs hst hk1 hkp
      rw [show s + (k : ℝ) + 2 + 1 = s + (k : ℝ) + 3 by ring]
      exact mul_le_mul hp1' hpW (by positivity) (by positivity)
    · push_cast at hkp ⊢
      rw [show s + (k : ℝ) + 3 + 1 = s + (k : ℝ) + 4 by ring]
      exact prod2_cross_f3 hp hp1 hs hst hk1 hkp
  · linarith only [hpx_py]

/-- `R 2` comparison for `X = (p*t + 1, (1-p)*t + 1)` vs `Y = (p*s + k, (1-p)*s + 2)` when `1 < 2*p`
and `p * (k + 2) ≤ k` (used at `h = 5`). -/
private lemma R2_cross_j1_f2 {p s t : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hp2 : 1 < 2 * p) (hkp : p * ((k : ℝ) + 2) ≤ (k : ℝ)) :
    R 2 (p * t + 1) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) ≤
    R 2 (p * s + (k : ℝ)) ((1 - p) * s + 2) (p * t + 1) ((1 - p) * t + 1) := by
  have ht := hs.trans_le hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (simp at hkp; linarith)
  have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  rw [R_two (by positivity) (by positivity), R_two (by positivity) (by positivity)]
  have hpx_py : (p * t + 1) / (p * t + 1 + ((1 - p) * t + 1)) ≤
      (p * s + (k : ℝ)) / (p * s + (k : ℝ) + ((1 - p) * s + 2)) := by
    have h1 : (p * t + 1) / (p * t + 1 + ((1 - p) * t + 1)) < p := by
      simpa only [Nat.cast_one] using
        post_mean_lt (p := p) (i := 1) (f := 1) ht (by push_cast; linarith only [hp2])
    have h2 : p ≤ (p * s + (k : ℝ)) / (p * s + (k : ℝ) + ((1 - p) * s + 2)) :=
      post_mean_ge hs (i := k) (f := 2) (by push_cast; exact hkp)
    exact h1.le.trans h2
  apply max_le_max
  · have hpW : (p * t + 1 + 1) / (p * t + 1 + 1 + ((1 - p) * t + 1)) ≤
        (p * s + (k : ℝ) + 1) / (p * s + (k : ℝ) + 1 + ((1 - p) * s + 2)) := by
      rw [show p * t + 1 + 1 + ((1 - p) * t + 1) = t + 3 by ring,
          show p * s + (k : ℝ) + 1 + ((1 - p) * s + 2) = s + (k : ℝ) + 3 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (p * s + (k : ℝ) + 1) * (t + 3) - (p * t + 1 + 1) * (s + (k : ℝ) + 3) =
          t * ((k : ℝ) + 1 - p * ((k : ℝ) + 3)) + s * (3 * p - 2) + ((k : ℝ) - 3) := by ring
      have hc1 : 0 ≤ (k : ℝ) + 1 - p * ((k : ℝ) + 3) := by linarith only [hkp, hp1]
      have hcomb : 0 ≤ ((k : ℝ) + 1 - p * ((k : ℝ) + 3)) + (3 * p - 2) := by
        nlinarith only [hk3R, hp1, hkp]
      have hge : 0 ≤ t * ((k : ℝ) + 1 - p * ((k : ℝ) + 3)) + s * (3 * p - 2) + ((k : ℝ) - 3) := by
        nlinarith only [hst, hs, hc1, hcomb, hk3R]
      linarith only [hdiff, hge]
    exact mul_le_mul hpx_py hpW (by positivity) (by positivity)
  · linarith only [hpx_py]

/-- `R 3` comparison for `X = (p*t, (1-p)*t + 1)` vs `Y = (p*s + k, (1-p)*s + 2)` (the unique
`k = 3` boundary leaf at `h = 5`). -/
private lemma R3_cross_f2 {p s t : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hk1 : 1 ≤ k) (hkp : p * ((k : ℝ) + 2) ≤ (k : ℝ)) :
    R 3 (p * t) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) ≤
    R 3 (p * s + (k : ℝ)) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1) := by
  have ht := hs.trans_le hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hfail0 : R 2 (p * t) ((1 - p) * t + 1 + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) ≤
      R 2 (p * s + (k : ℝ)) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1 + 1) := by
    have hcr := cross_dichotomy (k := 2) (i := k) (f := 2) (j := 0) (g := 2)
      (by omega) hp hp1 hs hst le_rfl (by push_cast; exact hkp)
      (by push_cast; linarith only [hp]) (Or.inr (by omega))
    simpa only [Nat.cast_zero, add_zero, Nat.cast_ofNat,
      show (1 - p) * t + 1 + 1 = (1 - p) * t + 2 by ring] using hcr
  have hLHS : R 3 (p * t) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) =
      (p * t / (t + 1)) * R 2 (p * t + 1) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) := by
    have hstep : R 3 (p * t) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) =
        p * t / (p * t + ((1 - p) * t + 1)) *
          R 2 (p * t + 1) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) +
        (1 - p * t / (p * t + ((1 - p) * t + 1))) *
          max (R 2 (p * t) ((1 - p) * t + 1 + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2) -
               R 2 (p * s + (k : ℝ)) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1 + 1)) 0 := rfl
    rw [hstep, max_eq_right (sub_nonpos.mpr hfail0), mul_zero, add_zero,
      show p * t + ((1 - p) * t + 1) = t + 1 by ring]
  have hRHS : ((p * s + (k : ℝ)) / (s + (k : ℝ) + 2)) *
      R 2 (p * s + (k : ℝ) + 1) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1) ≤
      R 3 (p * s + (k : ℝ)) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1) := by
    have hstep : R 3 (p * s + (k : ℝ)) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1) =
        (p * s + (k : ℝ)) / (p * s + (k : ℝ) + ((1 - p) * s + 2)) *
          R 2 (p * s + (k : ℝ) + 1) ((1 - p) * s + 2) (p * t) ((1 - p) * t + 1) +
        (1 - (p * s + (k : ℝ)) / (p * s + (k : ℝ) + ((1 - p) * s + 2))) *
          max (R 2 (p * s + (k : ℝ)) ((1 - p) * s + 2 + 1) (p * t) ((1 - p) * t + 1) -
               R 2 (p * t) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2 + 1)) 0 := rfl
    rw [hstep, show p * s + (k : ℝ) + ((1 - p) * s + 2) = s + (k : ℝ) + 2 by ring]
    have h1m : 0 ≤ 1 - (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [hq, hs]
    linarith only [mul_nonneg h1m (le_max_right
      (R 2 (p * s + (k : ℝ)) ((1 - p) * s + 2 + 1) (p * t) ((1 - p) * t + 1) -
       R 2 (p * t) ((1 - p) * t + 1) (p * s + (k : ℝ)) ((1 - p) * s + 2 + 1)) 0)]
  rw [hLHS]
  refine le_trans ?_ hRHS
  rw [R_two (by positivity) (by positivity), R_two (by positivity) (by positivity),
      mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
  have heqX1 : p * t + 1 + ((1 - p) * t + 1) = t + 2 := by ring
  have heqX2 : p * t + 1 + 1 + ((1 - p) * t + 1) = t + 3 := by ring
  have heqY1 : p * s + (k : ℝ) + 1 + ((1 - p) * s + 2) = s + (k : ℝ) + 3 := by ring
  have heqY2 : p * s + (k : ℝ) + 1 + 1 + ((1 - p) * s + 2) = s + (k : ℝ) + 4 := by ring
  have heqX0 : p * t + ((1 - p) * t + 1) = t + 1 := by ring
  have heqY0 : p * s + (k : ℝ) + ((1 - p) * s + 2) = s + (k : ℝ) + 2 := by ring
  rw [heqX1, heqX2, heqY1, heqY2, heqX0, heqY0]
  have hpW := pW_cross_f2 hp hp1 hs hst hk1 hkp
  have hpX_lt_pY : p * t / (t + 1) ≤ (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) := by
    have h1 : p * t / (t + 1) < p := by rw [div_lt_iff₀ (by positivity)]; linarith only [hp]
    have h2 : p ≤ (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hkp]
    exact h1.le.trans h2
  apply max_le_max
  · have hprod := prod2_W2_cross_f2 hp hp1 hs hst hk1 hkp
    have hrew1 : p * t / (t + 1) * ((p * t + 1) / (t + 2) * ((p * t + 1 + 1) / (t + 3))) =
        (p * t / (t + 1) * ((p * t + 2) / (t + 3))) * ((p * t + 1) / (t + 2)) := by ring
    have hrew2 : (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) *
        ((p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 3) * ((p * s + (k : ℝ) + 1 + 1) / (s + (k : ℝ) + 4))) =
        ((p * s + (k : ℝ)) / (s + (k : ℝ) + 2) * ((p * s + (k : ℝ) + 2) / (s + (k : ℝ) + 4))) *
          ((p * s + (k : ℝ) + 1) / (s + (k : ℝ) + 3)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul hprod hpW (by positivity) (by positivity)
  · have hlin : p * t / (t + 1) * (1 + (p * s + (k : ℝ)) / (s + (k : ℝ) + 2)) ≤
        (p * s + (k : ℝ)) / (s + (k : ℝ) + 2) * (1 + p * t / (t + 1)) := by
      linarith only [hpX_lt_pY]
    have hm := mul_le_mul hlin hpW (by positivity) (by positivity)
    linarith only [hm]

/-- Regime C: `h ≤ 5` (covers `h = 3, 4, 5` for all `i ≥ 1`, `p ∈ (0, 1)`, `0 < s < t`). -/
private lemma regime_h_le_5 {h i : ℕ} {p s t : ℝ}
    (hh : h ≤ 5) (hi : 0 < i) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (hpi : 1 < ((i : ℝ) + 1) * (1 - p)) :
    R h (p * t + (i : ℝ)) ((1 - p) * t + 1) (p * s) ((1 - p) * s) -
      R h (p * s) ((1 - p) * s) (p * t + (i : ℝ)) ((1 - p) * t + 1) ≤
    R h (p * s + (i : ℝ)) ((1 - p) * s + 1) (p * t) ((1 - p) * t) -
      R h (p * t) ((1 - p) * t) (p * s + (i : ℝ)) ((1 - p) * s + 1) := by
  have ht : 0 < t := hs.trans hst
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k ip fp jp gp =>
    k + (ip - i) + (fp - 1) + jp + gp ≤ h ∧ i ≤ ip ∧ 1 ≤ fp
  have hres := run_shift_of_safe hp hp1 hs hst.le P
    (fun k ip fp jp gp _ hP => ⟨by omega, by omega, hP.2.2⟩)
    (fun k ip fp jp gp _ hP _ => ⟨by omega, hP.2.1, by omega⟩)
    (fun k ip fp jp gp _ hP => ⟨by omega, hP.2.1, hP.2.2⟩)
    (fun k ip fp jp gp _ hP _ => ⟨by omega, hP.2.1, hP.2.2⟩)
    (fun k ip fp jp gp hk hP hip hjp hlt => by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      apply R_le_of_pull (k - 1) (by positivity) (by positivity) (by positivity) (by positivity)
      have hle : jp + gp ≤ ip + fp + 1 := by omega
      have hleR : (jp : ℝ) + (gp : ℝ) ≤ (ip : ℝ) + (fp : ℝ) + 1 := by exact_mod_cast hle
      have hmass : (p * s + (jp : ℝ)) + ((1 - p) * s + (gp : ℝ)) ≤
          (p * t + (ip : ℝ)) + ((1 - p) * t + (fp : ℝ) + 1) := by linarith only [hst, hleR]
      have hmean_Y : p ≤ (p * s + (jp : ℝ)) / ((p * s + (jp : ℝ)) + ((1 - p) * s + (gp : ℝ))) :=
        post_mean_ge hs hjp
      have hmean_X : (p * t + (ip : ℝ)) / ((p * t + (ip : ℝ)) + ((1 - p) * t + (fp : ℝ) + 1)) < p := by
        have := post_mean_lt (p := p) (i := ip) (f := fp + 1) ht (by push_cast; linarith only [hlt])
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this
      exact BerryCrossing.high_mean_or_five (k - 1)
        (p * s + (jp : ℝ)) ((1 - p) * s + (gp : ℝ))
        (p * t + (ip : ℝ)) ((1 - p) * t + (fp : ℝ) + 1)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hmass (hmean_X.le.trans hmean_Y) (Or.inr (by omega)))
    (fun k ip fp jp gp hk hP hip hjp hlt => by
      by_cases hk1 : k = 1
      · subst hk1
        rw [R_one, R_one]
        have h1 : (p * t + (jp : ℝ)) / ((p * t + (jp : ℝ)) + ((1 - p) * t + (gp : ℝ) + 1)) < p := by
          have := post_mean_lt (p := p) (i := jp) (f := gp + 1) ht (by push_cast; linarith only [hlt])
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this
        have h2 : p ≤ (p * s + (ip : ℝ)) / ((p * s + (ip : ℝ)) + ((1 - p) * s + (fp : ℝ))) :=
          post_mean_ge hs hip
        exact h1.le.trans h2
      · by_cases hfg : fp ≤ gp + 1
        · have hcr := cross_dichotomy (k := k) (i := ip) (f := fp) (j := jp) (g := gp + 1)
            hk hp hp1 hs hst.le hfg hip
            (by push_cast; linarith only [hlt]) (Or.inr (by omega))
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hcr
        · have hcases : (k = 2 ∧ fp = 2 ∧ jp = 0 ∧ gp = 0) ∨
              (k = 2 ∧ fp = 3 ∧ jp = 0 ∧ gp = 0) ∨
              (k = 3 ∧ fp = 2 ∧ jp = 0 ∧ gp = 0) ∨
              (k = 2 ∧ fp = 2 ∧ jp = 1 ∧ gp = 0) := by omega
          rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · simpa only [Nat.cast_zero, add_zero] using
              R2_cross_le hp hp1 hs hst.le (by omega) hip (Or.inl rfl)
          · simpa only [Nat.cast_zero, add_zero] using
              R2_cross_le hp hp1 hs hst.le (by omega) hip (Or.inr rfl)
          · simpa only [Nat.cast_zero, add_zero, Nat.cast_ofNat] using
              R3_cross_f2 hp hp1 hs hst.le (by omega) (by push_cast at hip; exact hip)
          · have hp2 : 1 < 2 * p := by simp at hlt; linarith only [hlt]
            simpa only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] using
              R2_cross_j1_f2 hp hp1 hs hst.le hp2 (by push_cast at hip; exact hip))
    h i 1 0 0 ⟨by omega, le_rfl, le_rfl⟩
    (by push_cast; linarith only [hpi]) (by simp)
  simpa only [Nat.cast_one, Nat.cast_zero, add_zero] using sub_le_sub hres.1 hres.2

end

end RunShift

/-- Remaining rational run-recursion regime with `6 ≤ h`, `1 < (h - 1) * (1 - p)`,
`3 < (h + i + 1) * (1 - p)`, and low-to-moderate mean `p ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ F : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ,
    (∀ a b c d : ℚ, F 0 a b c d = 1) →
    (∀ (N : ℕ) (a b c d : ℚ),
      F (N + 1) a b c d =
        a / (a + b) * F N (a + 1) b c d +
          (1 - a / (a + b)) * max (F N a (b + 1) c d - F N c d a (b + 1)) 0) →
    ∀ (h i : ℕ) (p s t : ℚ), 6 ≤ h → 0 < i → 0 < p → p ≤ 1 / 2 → 0 < s → s < t →
      1 < ((i : ℚ) + 1) * (1 - p) →
      1 < ((h : ℚ) - 1) * (1 - p) →
      3 < ((h : ℚ) + (i : ℚ) + 1) * (1 - p) →
      let a := p * t + i
      let b := (1 - p) * t
      let c := p * s + i
      let d := (1 - p) * s
      let M := max (F h a (b + 1) (p * s) d - F h (p * s) d a (b + 1)) 0
      let L := max (F h c (d + 1) (p * t) b - F h (p * t) b c (d + 1)) 0
      let W := F h (a + 1) b (p * s) d
      L < M → s * (t + i) * (M - L) ≤ i * (t - s) * (W - M)

/-- Remaining rational run-recursion regime with `6 ≤ h`, `1 < (h - 1) * (1 - p)`,
`3 < (h + i + 1) * (1 - p)`, and high mean `1 / 2 < p < 1`. -/
def H2 : Prop :=
  ∀ F : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ,
    (∀ a b c d : ℚ, F 0 a b c d = 1) →
    (∀ (N : ℕ) (a b c d : ℚ),
      F (N + 1) a b c d =
        a / (a + b) * F N (a + 1) b c d +
          (1 - a / (a + b)) * max (F N a (b + 1) c d - F N c d a (b + 1)) 0) →
    ∀ (h i : ℕ) (p s t : ℚ), 6 ≤ h → 0 < i → 1 / 2 < p → p < 1 → 0 < s → s < t →
      1 < ((i : ℚ) + 1) * (1 - p) →
      1 < ((h : ℚ) - 1) * (1 - p) →
      3 < ((h : ℚ) + (i : ℚ) + 1) * (1 - p) →
      let a := p * t + i
      let b := (1 - p) * t
      let c := p * s + i
      let d := (1 - p) * s
      let M := max (F h a (b + 1) (p * s) d - F h (p * s) d a (b + 1)) 0
      let L := max (F h c (d + 1) (p * t) b - F h (p * t) b c (d + 1)) 0
      let W := F h (a + 1) b (p * s) d
      L < M → s * (t + i) * (M - L) ≤ i * (t - s) * (W - M)

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1.H2 := by
  intro hlow hhigh F hz hstep h i p s t hh hi hp hp1 hs hst hpi a b c d M L W hLM
  have hcast := BerryRunBridge.cast_F_eq_R F hz hstep
  have hcontra :
      BerryRunBridge.R h ((p : ℝ) * (t : ℝ) + (i : ℝ)) ((1 - (p : ℝ)) * (t : ℝ) + 1)
        ((p : ℝ) * (s : ℝ)) ((1 - (p : ℝ)) * (s : ℝ)) -
      BerryRunBridge.R h ((p : ℝ) * (s : ℝ)) ((1 - (p : ℝ)) * (s : ℝ))
        ((p : ℝ) * (t : ℝ) + (i : ℝ)) ((1 - (p : ℝ)) * (t : ℝ) + 1) ≤
      BerryRunBridge.R h ((p : ℝ) * (s : ℝ) + (i : ℝ)) ((1 - (p : ℝ)) * (s : ℝ) + 1)
        ((p : ℝ) * (t : ℝ)) ((1 - (p : ℝ)) * (t : ℝ)) -
      BerryRunBridge.R h ((p : ℝ) * (t : ℝ)) ((1 - (p : ℝ)) * (t : ℝ))
        ((p : ℝ) * (s : ℝ) + (i : ℝ)) ((1 - (p : ℝ)) * (s : ℝ) + 1) → False := by
    intro hle
    have hML_R : (M : ℝ) ≤ (L : ℝ) := by
      dsimp only [M, L]
      simp only [Rat.cast_max, Rat.cast_sub, Rat.cast_zero, hcast]
      apply max_le_max _ le_rfl
      have haR : (a : ℝ) = (p : ℝ) * (t : ℝ) + (i : ℝ) := by unfold a; push_cast; rfl
      have hbR : (b : ℝ) = (1 - (p : ℝ)) * (t : ℝ) := by unfold b; push_cast; rfl
      have hcR : (c : ℝ) = (p : ℝ) * (s : ℝ) + (i : ℝ) := by unfold c; push_cast; rfl
      have hdR : (d : ℝ) = (1 - (p : ℝ)) * (s : ℝ) := by unfold d; push_cast; rfl
      simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_mul, haR, hbR, hcR, hdR] using hle
    have hLM_R : (L : ℝ) < (M : ℝ) := by exact_mod_cast hLM
    linarith only [hML_R, hLM_R]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hstR : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
  have hpiR : 1 < ((i : ℝ) + 1) * (1 - (p : ℝ)) := by exact_mod_cast hpi
  by_cases h5 : h ≤ 5
  · exact (hcontra (RunShift.regime_h_le_5 h5 hi hpR hp1R hsR hstR hpiR)).elim
  have hh6 : 6 ≤ h := by omega
  by_cases hhi1 : ((h : ℚ) - 1) * (1 - p) ≤ 1
  · have hhi1R : ((h : ℝ) - 1) * (1 - (p : ℝ)) ≤ 1 := by exact_mod_cast hhi1
    exact (hcontra (RunShift.regime_high_p hh hi hpR hp1R hsR hstR hpiR hhi1R)).elim
  have hhi1' : 1 < ((h : ℚ) - 1) * (1 - p) := lt_of_not_ge hhi1
  by_cases hnd : ((h : ℚ) + (i : ℚ) + 1) * (1 - p) ≤ 3
  · have hndR : ((h : ℝ) + (i : ℝ) + 1) * (1 - (p : ℝ)) ≤ 3 := by exact_mod_cast hnd
    exact (hcontra (RunShift.regime_no_drop hpR hp1R hsR hstR hpiR hndR)).elim
  have hnd' : 3 < ((h : ℚ) + (i : ℚ) + 1) * (1 - p) := lt_of_not_ge hnd
  rcases le_or_gt p (1 / 2) with hp_le | hp_gt
  · exact hlow F hz hstep h i p s t hh6 hi hp hp_le hs hst hpi hhi1' hnd' hLM
  · exact hhigh F hz hstep h i p s t hh6 hi hp_gt hp1 hs hst hpi hhi1' hnd' hLM

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1_H2_R1

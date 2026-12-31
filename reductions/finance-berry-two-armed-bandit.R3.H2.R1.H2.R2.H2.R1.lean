import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Builds on:
--   - R3 exchange identity, coordinate monotonicity, and finite range (@JasonZhu314),
--   - R3.H2.R1 (@Magicalliuning, #399828),
--   - R3.H2.R1.H2.R2 (@Magicalliuning, #403519),
--   - R3.H2.R2.H1 run-value symmetry idea (@csjune, #405390).
-- Companion proofs: https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry
-- SPDX-License-Identifier: Apache-2.0
--
-- Unconditionally discharges the shifted power-law run-score budget regime
--   (a + b) * (c + 1) ≤ c * (a + 1) * ((a + 1) / (a + k - 1)) ^ b
-- across all horizons k ≥ 5 and all positive real parameters in R3.H2.R1.H2.R2.H2
-- (1/2 < p < 1 - 3/(k+1), covering roughly half of the remaining high-mean parameter space,
-- including arbitrarily large horizons k, arbitrarily large k*(a+b), and first-arm masses a+b > 1).
-- Splits the remaining uncovered region at p = 3/4 (c ≤ 3 * d vs 3 * d < c).

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2_H2_R1

open OMA.S_finance_berry_two_armed_bandit

namespace BerryPowerBudget

open OMA.R_finance_berry_two_armed_bandit_R3 (swap_value swap_gap monotone_gap exchange finite_range)

noncomputable section

/-- Real-valued run-recursion value `R`. -/
private def R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 1
  | N + 1, a, b, c, d =>
      a / (a + b) * R N (a + 1) b c d +
        (1 - a / (a + b)) * max (R N a (b + 1) c d - R N c d a (b + 1)) 0

/-- Value of staying on arm 1 until its first failure, then playing optimally. -/
private def W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | N + 1, a, b, c, d =>
      a / (a + b) * (1 + W N (a + 1) b c d) + b / (a + b) * value N a (b + 1) c d

/-- Symmetric difference `W - R`. -/
private def S (N : ℕ) (a b c d : ℝ) : ℝ := W N a b c d - R N a b c d

private lemma one_sub_div_add {a b : ℝ} (hab : a + b ≠ 0) :
    1 - a / (a + b) = b / (a + b) := by
  field_simp [hab]; ring

private lemma R_nonneg_and_mono (N : ℕ) :
    (∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ R N a b c d) ∧
    (∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ},
      0 < a₁ → 0 < b₁ → 0 < c₁ → 0 < d₁ →
      0 < a₂ → 0 < b₂ → 0 < c₂ → 0 < d₂ →
      a₁ ≤ a₂ → b₂ ≤ b₁ → c₂ ≤ c₁ → d₁ ≤ d₂ →
      R N a₁ b₁ c₁ d₁ ≤ R N a₂ b₂ c₂ d₂) := by
  induction N with
  | zero =>
    exact ⟨fun _ _ _ _ => by simp [R], fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp [R]⟩
  | succ N ih =>
    obtain ⟨ih_nn, ih_mo⟩ := ih
    have hnn : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ R (N + 1) a b c d := by
      intro a b c d ha hb hc hd
      unfold R
      rw [one_sub_div_add (by linarith)]
      have h1 : 0 ≤ a / (a + b) * R N (a + 1) b c d :=
        mul_nonneg (div_nonneg ha.le (by linarith)) (ih_nn (by linarith) hb hc hd)
      have h2 : 0 ≤ b / (a + b) * max (R N a (b + 1) c d - R N c d a (b + 1)) 0 :=
        mul_nonneg (div_nonneg hb.le (by linarith)) (le_max_right _ _)
      linarith
    refine ⟨hnn, ?_⟩
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ ha hb hc hd
    unfold R
    have hp₁ : 0 ≤ a₁ / (a₁ + b₁) := div_nonneg ha₁.le (by linarith)
    have hq₁ : 0 ≤ 1 - a₁ / (a₁ + b₁) := by rw [one_sub_div_add (by linarith)]; positivity
    have hq₂ : 0 ≤ 1 - a₂ / (a₂ + b₂) := by rw [one_sub_div_add (by linarith)]; positivity
    have hp_le : a₁ / (a₁ + b₁) ≤ a₂ / (a₂ + b₂) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hW_le : R N (a₁ + 1) b₁ c₁ d₁ ≤ R N (a₂ + 1) b₂ c₂ d₂ :=
      ih_mo (by linarith) hb₁ hc₁ hd₁ (by linarith) hb₂ hc₂ hd₂ (by linarith) hb hc hd
    have hF₁ : R N a₁ (b₁ + 1) c₁ d₁ ≤ R N a₂ (b₂ + 1) c₂ d₂ :=
      ih_mo ha₁ (by linarith) hc₁ hd₁ ha₂ (by linarith) hc₂ hd₂ ha (by linarith) hc hd
    have hF₂ : R N c₂ d₂ a₂ (b₂ + 1) ≤ R N c₁ d₁ a₁ (b₁ + 1) :=
      ih_mo hc₂ hd₂ ha₂ (by linarith) hc₁ hd₁ ha₁ (by linarith) hc hd ha (by linarith)
    have hM_le : max (R N a₁ (b₁ + 1) c₁ d₁ - R N c₁ d₁ a₁ (b₁ + 1)) 0 ≤
        max (R N a₂ (b₂ + 1) c₂ d₂ - R N c₂ d₂ a₂ (b₂ + 1)) 0 :=
      max_le_max (by linarith) le_rfl
    have hM_le_W : max (R N a₂ (b₂ + 1) c₂ d₂ - R N c₂ d₂ a₂ (b₂ + 1)) 0 ≤
        R N (a₂ + 1) b₂ c₂ d₂ := by
      refine max_le ?_ (ih_nn (by linarith) hb₂ hc₂ hd₂)
      have hsub : R N a₂ (b₂ + 1) c₂ d₂ ≤ R N (a₂ + 1) b₂ c₂ d₂ :=
        ih_mo ha₂ (by linarith) hc₂ hd₂ (by linarith) hb₂ hc₂ hd₂
          (by linarith) (by linarith) le_rfl le_rfl
      have hopp : 0 ≤ R N c₂ d₂ a₂ (b₂ + 1) := ih_nn hc₂ hd₂ ha₂ (by linarith)
      linarith
    have hstep1 : a₁ / (a₁ + b₁) * R N (a₁ + 1) b₁ c₁ d₁ +
        (1 - a₁ / (a₁ + b₁)) * max (R N a₁ (b₁ + 1) c₁ d₁ - R N c₁ d₁ a₁ (b₁ + 1)) 0 ≤
        a₁ / (a₁ + b₁) * R N (a₂ + 1) b₂ c₂ d₂ +
        (1 - a₁ / (a₁ + b₁)) * max (R N a₂ (b₂ + 1) c₂ d₂ - R N c₂ d₂ a₂ (b₂ + 1)) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left hW_le hp₁) (mul_le_mul_of_nonneg_left hM_le hq₁)
    have hstep2 : a₁ / (a₁ + b₁) * R N (a₂ + 1) b₂ c₂ d₂ +
        (1 - a₁ / (a₁ + b₁)) * max (R N a₂ (b₂ + 1) c₂ d₂ - R N c₂ d₂ a₂ (b₂ + 1)) 0 ≤
        a₂ / (a₂ + b₂) * R N (a₂ + 1) b₂ c₂ d₂ +
        (1 - a₂ / (a₂ + b₂)) * max (R N a₂ (b₂ + 1) c₂ d₂ - R N c₂ d₂ a₂ (b₂ + 1)) 0 := by
      have hdiff : (a₂ / (a₂ + b₂) - a₁ / (a₁ + b₁)) *
          (R N (a₂ + 1) b₂ c₂ d₂ - max (R N a₂ (b₂ + 1) c₂ d₂ - R N c₂ d₂ a₂ (b₂ + 1)) 0) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr hp_le) (sub_nonneg.mpr hM_le_W)
      linarith
    exact hstep1.trans hstep2

private lemma R_nonneg (N : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 ≤ R N a b c d :=
  (R_nonneg_and_mono N).1 ha hb hc hd

private lemma R_mono (N : ℕ) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hc₁ : 0 < c₁) (hd₁ : 0 < d₁)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂) (hd₂ : 0 < d₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    R N a₁ b₁ c₁ d₁ ≤ R N a₂ b₂ c₂ d₂ :=
  (R_nonneg_and_mono N).2 ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ ha hb hc hd

private lemma stay_on_winner (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond (n + 1) a b c d ≤ pullFirst (n + 1) a b c d) :
    pullSecond n (a + 1) b c d ≤ pullFirst n (a + 1) b c d := by
  by_contra! hlt
  have hg1 : pullFirst n (a + 1) b c d - pullSecond n (a + 1) b c d < 0 := sub_neg.mpr hlt
  have hg2 : pullFirst n a (b + 1) c d - pullSecond n a (b + 1) c d < 0 := by
    have hm := monotone_gap n a (b + 1) (a + 1) b c d ha hb hc hd (by linarith) (by linarith)
    linarith
  have hg3 : pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d < 0 := by
    have hm := monotone_gap n c d (c + 1) d (a + 1) b hc hd (by linarith) hb (by linarith) le_rfl
    have hm2 := monotone_gap n a b (a + 1) b (c + 1) d ha hb (by linarith) hd (by linarith) le_rfl
    rw [swap_gap n c d (a + 1) b, swap_gap n (c + 1) d (a + 1) b] at hm
    linarith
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
  have h1 : W (n + 1) a b c d ≤ value (n + 1) a b c d := W_le_value (n + 1) ha hb hc hd
  have h2 : W (n + 1) c d a b = value (n + 1) c d a b := W_eq_value_of_opt n hc hd ha hb h
  rw [swap_value (n + 1) c d a b] at h2
  have hS : S (n + 1) a b c d = S (n + 1) c d a b := S_symm (n + 1) a b c d ha hb hc hd
  unfold S at hS
  linarith

private lemma pull_le_of_R (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : R (n + 1) c d a b ≤ R (n + 1) a b c d) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  by_contra! hlt
  have hopt : pullSecond n c d a b ≤ pullFirst n c d a b := by
    have := swap_gap n a b c d
    linarith
  have hW_cd : W (n + 1) c d a b = value (n + 1) c d a b := W_eq_value_of_opt n hc hd ha hb hopt
  have hval_eq : value (n + 1) c d a b = pullSecond n a b c d := by
    rw [swap_value (n + 1) c d a b]
    change max (pullFirst n a b c d) (pullSecond n a b c d) = pullSecond n a b c d
    exact max_eq_right hlt.le
  have hW_ab : W (n + 1) a b c d ≤ pullFirst n a b c d := by
    change a / (a + b) * (1 + W n (a + 1) b c d) + b / (a + b) * value n a (b + 1) c d ≤
      a / (a + b) * (1 + value n (a + 1) b c d) + b / (a + b) * value n a (b + 1) c d
    have h1 := W_le_value n (a := a + 1) (b := b) (c := c) (d := d) (by linarith) hb hc hd
    have hp : 0 ≤ a / (a + b) := div_nonneg ha.le (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h1 hp]
  have hS : S (n + 1) a b c d = S (n + 1) c d a b := S_symm (n + 1) a b c d ha hb hc hd
  unfold S at hS
  linarith

/-- Upper bound: for `n ≥ 1`, `R n a b c d ≤ a / (a + b)`. -/
private lemma R_le_mean (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    R (n + 1) a b c d ≤ a / (a + b) := by
  induction n generalizing a b c d with
  | zero =>
    simp [R]
  | succ n ih =>
    have hstep : R (n + 2) a b c d =
        a / (a + b) * R (n + 1) (a + 1) b c d +
          (1 - a / (a + b)) * max (R (n + 1) a (b + 1) c d - R (n + 1) c d a (b + 1)) 0 := rfl
    rw [hstep, one_sub_div_add (by linarith)]
    have hW : R (n + 1) (a + 1) b c d ≤ (a + 1) / (a + 1 + b) :=
      ih (by linarith) hb hc hd
    have hM : max (R (n + 1) a (b + 1) c d - R (n + 1) c d a (b + 1)) 0 ≤ a / (a + (b + 1)) := by
      refine max_le ?_ (by positivity)
      have h1 := ih (a := a) (b := b + 1) (c := c) (d := d) ha (by linarith) hc hd
      have h2 := R_nonneg (n + 1) hc hd ha (by linarith : 0 < b + 1)
      linarith
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hW (div_nonneg ha.le (add_pos ha hb).le))
      (mul_le_mul_of_nonneg_left hM (div_nonneg hb.le (add_pos ha hb).le))
    have hid : a / (a + b) * ((a + 1) / (a + 1 + b)) + b / (a + b) * (a / (a + (b + 1))) =
        a / (a + b) := by
      field_simp [show a + b ≠ 0 by linarith, show a + 1 + b ≠ 0 by linarith,
        show a + (b + 1) ≠ 0 by linarith]
      ring
    linarith only [hcomb, hid]

/-- Lower bound by the all-wins product. -/
private lemma R_ge_prod (m : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (_hd : 0 < d) :
    ∏ j ∈ Finset.range m, (a + (j : ℝ)) / (a + b + (j : ℝ)) ≤ R m a b c d := by
  induction m generalizing a with
  | zero => simp [R]
  | succ m ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have hstep : R (m + 1) a b c d =
        a / (a + b) * R m (a + 1) b c d +
          (1 - a / (a + b)) * max (R m a (b + 1) c d - R m c d a (b + 1)) 0 := rfl
    rw [hstep, one_sub_div_add (by linarith)]
    have hih := ih (a := a + 1) (by linarith)
    have hprod_eq :
        ∏ j ∈ Finset.range m, (a + ((j : ℝ) + 1)) / (a + b + ((j : ℝ) + 1)) =
          ∏ j ∈ Finset.range m, (a + 1 + (j : ℝ)) / (a + 1 + b + (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1 <;> ring
    rw [hprod_eq, mul_comm]
    have hmul := mul_le_mul_of_nonneg_left hih (div_nonneg ha.le (add_pos ha hb).le)
    have hnn : 0 ≤ b / (a + b) * max (R m a (b + 1) c d - R m c d a (b + 1)) 0 :=
      mul_nonneg (div_nonneg hb.le (add_pos ha hb).le) (le_max_right _ _)
    linarith

/-- One-step shifted power-law inequality: `(x / (x + 1)) ^ b ≤ (x + 1) / (x + 1 + b)`. -/
private lemma rpow_step_le {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    (x / (x + 1)) ^ b ≤ (x + 1) / (x + 1 + b) := by
  have h1 : 1 + b / (x + 1) ≤ Real.exp (b / (x + 1)) := by
    have := Real.add_one_le_exp (b / (x + 1))
    linarith
  have h2 : Real.log (x / (x + 1)) ≤ -(1 / (x + 1)) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx (by linarith : 0 < x + 1))
    have heq : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp [show x + 1 ≠ 0 by linarith]; ring
    linarith only [hlog, heq]
  have h3 : Real.log (x / (x + 1)) * b ≤ -(b / (x + 1)) := by
    have hm := mul_le_mul_of_nonneg_right h2 hb.le
    have heq : -(1 / (x + 1)) * b = -(b / (x + 1)) := by ring
    linarith only [hm, heq]
  rw [Real.rpow_def_of_pos (div_pos hx (by linarith))]
  have h4 : Real.exp (Real.log (x / (x + 1)) * b) ≤ Real.exp (-(b / (x + 1))) :=
    Real.exp_le_exp.mpr h3
  have h5 : Real.exp (-(b / (x + 1))) ≤ (x + 1) / (x + 1 + b) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have hprod := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos (b / (x + 1))).le)
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hprod
    have heq : 1 + b / (x + 1) = (x + 1 + b) / (x + 1) := by field_simp [show x + 1 ≠ 0 by linarith]
    rw [heq, mul_div_assoc', div_le_iff₀ (by linarith : 0 < x + 1)] at hprod
    linarith only [hprod]
  exact h4.trans h5

/-- Telescoping shifted power-law lower bound on the tail product. -/
private lemma tail_prod_ge_rpow (r : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a + 1) / (a + 1 + (r : ℝ))) ^ b ≤
      ∏ j ∈ Finset.range r, (a + 2 + (j : ℝ)) / (a + b + 2 + (j : ℝ)) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, add_zero, div_self (by positivity : a + 1 ≠ 0), Real.one_rpow,
      Finset.prod_range_zero, le_refl]
  | succ r ih =>
    rw [Finset.prod_range_succ]
    have hx : 0 < a + 1 + (r : ℝ) := by positivity
    have hsplit : (a + 1) / (a + 1 + ((r + 1 : ℕ) : ℝ)) =
        ((a + 1) / (a + 1 + (r : ℝ))) * ((a + 1 + (r : ℝ)) / (a + 1 + (r : ℝ) + 1)) := by
      push_cast
      have hne1 : a + 1 + (r : ℝ) ≠ 0 := by positivity
      have hne2 : a + 1 + (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2]
      ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
    have hstep := rpow_step_le hx hb
    have hrew1 : a + 1 + (r : ℝ) + 1 = a + 2 + (r : ℝ) := by ring
    have hrew2 : a + 2 + (r : ℝ) + b = a + b + 2 + (r : ℝ) := by ring
    rw [hrew1, hrew2] at hstep
    rw [hrew1]
    exact mul_le_mul ih hstep (by positivity) (Finset.prod_nonneg fun j _ => by positivity)

/-- Uniform shifted power-law lower bound on `R m a b c d` for all `0 ≤ m ≤ k` (`k ≥ 2`). -/
private lemma R_power_lower {k m : ℕ} {a b c d : ℝ}
    (hk : 2 ≤ k) (hmk : m ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a / (a + b)) * ((a + 1) / (a + b + 1)) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b ≤
      R m a b c d := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hak : 0 < a + (k : ℝ) - 1 := by linarith
  have hbase_nn : 0 ≤ (a + 1) / (a + (k : ℝ) - 1) := div_nonneg (by linarith) hak.le
  have hrpow_nn : 0 ≤ ((a + 1) / (a + (k : ℝ) - 1)) ^ b := Real.rpow_nonneg hbase_nn b
  have hbase_le : (a + 1) / (a + (k : ℝ) - 1) ≤ 1 :=
    (div_le_one hak).mpr (by linarith)
  have hrpow_le : ((a + 1) / (a + (k : ℝ) - 1)) ^ b ≤ 1 :=
    Real.rpow_le_one hbase_nn hbase_le hb.le
  have hfac_le : (a + 1) / (a + b + 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hp_le : a / (a + b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  match m with
  | 0 =>
    simp only [R]
    have h1 : (a / (a + b)) * ((a + 1) / (a + b + 1)) ≤ 1 := by
      have := mul_le_mul hp_le hfac_le (by positivity) zero_le_one
      linarith
    have := mul_le_mul h1 hrpow_le hrpow_nn zero_le_one
    linarith
  | 1 =>
    have hR1 : R 1 a b c d = a / (a + b) := by simp [R]
    rw [hR1, mul_assoc]
    have h1 : ((a + 1) / (a + b + 1)) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b ≤ 1 := by
      have := mul_le_mul hfac_le hrpow_le hrpow_nn zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg ha.le (add_pos ha hb).le)
    linarith
  | r + 2 =>
    have hrk : (r : ℝ) + 1 ≤ (k : ℝ) - 1 := by
      have : r + 2 ≤ k := hmk
      have hc' : ((r + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      push_cast at hc'; linarith
    have hmono_base : (a + 1) / (a + (k : ℝ) - 1) ≤ (a + 1) / (a + 1 + (r : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hmono_rpow : ((a + 1) / (a + (k : ℝ) - 1)) ^ b ≤ ((a + 1) / (a + 1 + (r : ℝ))) ^ b :=
      Real.rpow_le_rpow hbase_nn hmono_base hb.le
    have htail := tail_prod_ge_rpow r ha hb
    have hprod := R_ge_prod (r + 2) ha hb hc hd
    rw [Finset.prod_range_succ', Finset.prod_range_succ'] at hprod
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at hprod
    have hcongr :
        ∏ j ∈ Finset.range r, (a + ((j : ℝ) + 1 + 1)) / (a + b + ((j : ℝ) + 1 + 1)) =
          ∏ j ∈ Finset.range r, (a + 2 + (j : ℝ)) / (a + b + 2 + (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1 <;> ring
    rw [hcongr] at hprod
    have hcomb := mul_le_mul_of_nonneg_left (hmono_rpow.trans htail)
      (show 0 ≤ (a / (a + b)) * ((a + 1) / (a + b + 1)) by positivity)
    have heq : (a / (a + b)) * ((a + 1) / (a + b + 1)) *
        (∏ j ∈ Finset.range r, (a + 2 + (j : ℝ)) / (a + b + 2 + (j : ℝ))) =
        (∏ j ∈ Finset.range r, (a + 2 + (j : ℝ)) / (a + b + 2 + (j : ℝ))) *
          ((a + 1) / (a + b + 1)) * (a / (a + b)) := by ring
    linarith only [hcomb, heq, hprod]

/-- Run-score monotonicity under the shifted power-law budget condition. -/
private lemma run_mono_of_power {k : ℕ} {a b c d : ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d)) (hs : a + b < c + d)
    (hpow : (a + b) * (c + 1) ≤ c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b) :
    ∀ m ≤ k + 1, ∀ i : ℕ, 1 ≤ i →
      R m (c + (i : ℝ)) d a b ≤ R m (a + (i : ℝ)) b c d := by
  let s := a + b
  let t := c + d
  let p := a / s
  let D := p * ((a + 1) / (s + 1)) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b
  have hs0 : 0 < s := by unfold s; linarith
  have ht0 : 0 < t := by unfold t; linarith
  have hst : s < t := hs
  have hp0 : 0 < p := div_pos ha hs0
  have hp1 : p < 1 := (div_lt_one hs0).mpr (by unfold s; linarith)
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have ha_eq : a = p * s := by unfold p s; field_simp [hs0.ne']
  have hc_eq : c = p * t := by
    have : p = c / t := he
    rw [this]; unfold t; field_simp [ht0.ne']
  have hb_eq : b = (1 - p) * s := by unfold s at ha_eq ⊢; linarith
  have hd_eq : d = (1 - p) * t := by unfold t at hc_eq ⊢; linarith
  have hD_le_p : D ≤ p := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hak : 0 < a + (k : ℝ) - 1 := by linarith
    have hbase_nn : 0 ≤ (a + 1) / (a + (k : ℝ) - 1) := div_nonneg (by linarith) hak.le
    have hrpow_nn : 0 ≤ ((a + 1) / (a + (k : ℝ) - 1)) ^ b := Real.rpow_nonneg hbase_nn b
    have h1 : (a + 1) / (s + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by unfold s; linarith)
    have h2 : ((a + 1) / (a + (k : ℝ) - 1)) ^ b ≤ 1 :=
      Real.rpow_le_one hbase_nn ((div_le_one hak).mpr (by linarith)) hb.le
    have h12 : ((a + 1) / (s + 1)) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b ≤ 1 := by
      have := mul_le_mul h1 h2 hrpow_nn zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_left h12 hp0.le
    unfold D; linarith
  have hbudget : s * (c + 1) ≤ t * (s + 1) * D := by
    have hrew : t * (s + 1) * D = c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b := by
      unfold D
      have hs1 : s + 1 ≠ 0 := by positivity
      calc t * (s + 1) * (p * ((a + 1) / (s + 1)) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b)
          = (p * t) * (a + 1) * ((s + 1) / (s + 1)) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b := by ring
        _ = c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b := by rw [← hc_eq, div_self hs1, mul_one]
    rw [hrew]; exact hpow
  intro m
  induction m with
  | zero => intro _ _ _; simp [R]
  | succ m ih =>
    intro hmk1 i hi
    have hmk : m ≤ k := by omega
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hih := ih (by omega) (i + 1) (by omega)
    push_cast at hih
    have hstep1 : R (m + 1) (c + (i : ℝ)) d a b =
        (c + (i : ℝ)) / (t + (i : ℝ)) * R m (c + (i : ℝ) + 1) d a b +
          (1 - (c + (i : ℝ)) / (t + (i : ℝ))) *
            max (R m (c + (i : ℝ)) (d + 1) a b - R m a b (c + (i : ℝ)) (d + 1)) 0 := by
      have heq : c + (i : ℝ) + d = t + (i : ℝ) := by unfold t; ring
      change (c + (i : ℝ)) / (c + (i : ℝ) + d) * R m (c + (i : ℝ) + 1) d a b +
          (1 - (c + (i : ℝ)) / (c + (i : ℝ) + d)) *
            max (R m (c + (i : ℝ)) (d + 1) a b - R m a b (c + (i : ℝ)) (d + 1)) 0 = _
      rw [heq]
    have hstep2 : R (m + 1) (a + (i : ℝ)) b c d =
        (a + (i : ℝ)) / (s + (i : ℝ)) * R m (a + (i : ℝ) + 1) b c d +
          (1 - (a + (i : ℝ)) / (s + (i : ℝ))) *
            max (R m (a + (i : ℝ)) (b + 1) c d - R m c d (a + (i : ℝ)) (b + 1)) 0 := by
      have heq : a + (i : ℝ) + b = s + (i : ℝ) := by unfold s; ring
      change (a + (i : ℝ)) / (a + (i : ℝ) + b) * R m (a + (i : ℝ) + 1) b c d +
          (1 - (a + (i : ℝ)) / (a + (i : ℝ) + b)) *
            max (R m (a + (i : ℝ)) (b + 1) c d - R m c d (a + (i : ℝ)) (b + 1)) 0 = _
      rw [heq]
    rw [hstep1, hstep2]
    set pA := (c + (i : ℝ)) / (t + (i : ℝ))
    set pC := (a + (i : ℝ)) / (s + (i : ℝ))
    set Wt := R m (c + (i : ℝ) + 1) d a b
    set Ws := R m (a + (i : ℝ) + 1) b c d
    set M := max (R m (c + (i : ℝ)) (d + 1) a b - R m a b (c + (i : ℝ)) (d + 1)) 0
    set L := max (R m (a + (i : ℝ)) (b + 1) c d - R m c d (a + (i : ℝ)) (b + 1)) 0
    have hW_le : Wt ≤ Ws := by
      simpa only [Wt, Ws, add_assoc] using hih
    have hshift : pC - pA = (1 - p) * (i : ℝ) * (t - s) / ((s + (i : ℝ)) * (t + (i : ℝ))) := by
      change (a + (i : ℝ)) / (s + (i : ℝ)) - (c + (i : ℝ)) / (t + (i : ℝ)) = _
      rw [ha_eq, hc_eq]
      field_simp [show s + (i : ℝ) ≠ 0 by positivity, show t + (i : ℝ) ≠ 0 by positivity]
      ring
    have hqC : 1 - pC = (1 - p) * s / (s + (i : ℝ)) := by
      change 1 - (a + (i : ℝ)) / (s + (i : ℝ)) = _
      rw [ha_eq]
      field_simp [show s + (i : ℝ) ≠ 0 by positivity]
      ring
    have hpC_gt : pA < pC := by
      have : 0 < pC - pA := by rw [hshift]; positivity
      linarith
    have hpC0 : 0 ≤ pC := by change 0 ≤ (a + (i : ℝ)) / (s + (i : ℝ)); positivity
    have hqC0 : 0 < 1 - pC := by rw [hqC]; positivity
    have hRf_le_W : R m (c + (i : ℝ)) (d + 1) a b ≤ Wt :=
      R_mono m (by positivity) (by positivity) ha hb (by positivity) hd ha hb
        (by linarith) (by linarith) le_rfl le_rfl
    have hM_le_W : M ≤ Wt := max_le
      (by linarith [R_nonneg m ha hb (by positivity : 0 < c + (i : ℝ)) (by positivity : 0 < d + 1)])
      (R_nonneg m (by positivity) hd ha hb)
    by_contra! hbad
    have hcomb1 : pC * Wt + (1 - pC) * L < pA * Wt + (1 - pA) * M := by
      have := mul_le_mul_of_nonneg_left hW_le hpC0
      linarith
    have hkey : (pC - pA) * (Wt - M) < (1 - pC) * (M - L) := by linarith
    have hML_pos : 0 < M - L := by
      by_contra! hle
      have h1 : (1 - pC) * (M - L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hqC0.le hle
      have h2 : 0 ≤ (pC - pA) * (Wt - M) := mul_nonneg (sub_nonneg.mpr hpC_gt.le) (sub_nonneg.mpr hM_le_W)
      linarith
    have hL_nn : 0 ≤ L := le_max_right _ _
    have hM_pos : 0 < M := by linarith
    have hM_eq : M = R m (c + (i : ℝ)) (d + 1) a b - R m a b (c + (i : ℝ)) (d + 1) := by
      have hgt : 0 < R m (c + (i : ℝ)) (d + 1) a b - R m a b (c + (i : ℝ)) (d + 1) := by
        by_contra! hle
        have : M = 0 := max_eq_right hle
        linarith
      exact max_eq_left hgt.le
    have hm1 : 1 ≤ m := by
      by_contra! hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp only [M, R, sub_self, max_self] at hM_pos
      exact lt_irrefl 0 hM_pos
    have hR_opp : D ≤ R m a b (c + (i : ℝ)) (d + 1) :=
      R_power_lower hk hmk ha hb (by positivity) (by positivity)
    have hWM_ge : D ≤ Wt - M := by linarith only [hM_eq, hRf_le_W, hR_opp]
    have hR_mean : R m (c + (i : ℝ)) (d + 1) a b ≤ (c + (i : ℝ)) / (t + (i : ℝ) + 1) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have h1 := R_le_mean m' (by positivity : 0 < c + (i : ℝ)) (by positivity : 0 < d + 1) ha hb
      have heq : c + (i : ℝ) + (d + 1) = t + (i : ℝ) + 1 := by unfold t; ring
      rwa [heq] at h1
    have hML_le : M - L ≤ (c + (i : ℝ)) / (t + (i : ℝ) + 1) - D := by
      linarith only [hM_eq, hL_nn, hR_mean, hR_opp]
    have hscale_pos : 0 < (s + (i : ℝ)) * (t + (i : ℝ)) / (1 - p) := by positivity
    have hscaled : (i : ℝ) * (t - s) * (Wt - M) < s * (t + (i : ℝ)) * (M - L) := by
      have hm := mul_lt_mul_of_pos_left hkey hscale_pos
      have hlhs : (s + (i : ℝ)) * (t + (i : ℝ)) / (1 - p) * ((pC - pA) * (Wt - M)) =
          (i : ℝ) * (t - s) * (Wt - M) := by
        rw [hshift]
        field_simp [hq0.ne', show s + (i : ℝ) ≠ 0 by positivity, show t + (i : ℝ) ≠ 0 by positivity]
      have hrhs : (s + (i : ℝ)) * (t + (i : ℝ)) / (1 - p) * ((1 - pC) * (M - L)) =
          s * (t + (i : ℝ)) * (M - L) := by
        rw [hqC]
        field_simp [hq0.ne', show s + (i : ℝ) ≠ 0 by positivity]
      linarith only [hm, hlhs, hrhs]
    have hLHS_ge : (i : ℝ) * (t - s) * D ≤ (i : ℝ) * (t - s) * (Wt - M) :=
      mul_le_mul_of_nonneg_left hWM_ge (by positivity)
    have hRHS_le1 : s * (t + (i : ℝ)) * (M - L) ≤
        s * ((t + (i : ℝ)) * ((c + (i : ℝ)) / (t + (i : ℝ) + 1) - D)) := by
      have := mul_le_mul_of_nonneg_left hML_le (show 0 ≤ s * (t + (i : ℝ)) by positivity)
      linarith only [this]
    have hRHS_le2 : (t + (i : ℝ)) * ((c + (i : ℝ)) / (t + (i : ℝ) + 1) - D) ≤
        (i : ℝ) * (c + 1 - (t + 1) * D) := by
      have hfrac : (t + (i : ℝ)) * ((c + (i : ℝ)) / (t + (i : ℝ) + 1)) ≤ c + (i : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith only [hc, hiR]
      have hpD : 0 ≤ p - D := sub_nonneg.mpr hD_le_p
      have hti : t * (p - D) ≤ (i : ℝ) * (t * (p - D)) := by
        nlinarith only [hiR, mul_nonneg ht0.le hpD]
      have heq1 : (c + (i : ℝ)) - (t + (i : ℝ)) * D = t * (p - D) + (i : ℝ) * (1 - D) := by
        rw [hc_eq]; ring
      have heq2 : (i : ℝ) * (t * (p - D)) + (i : ℝ) * (1 - D) = (i : ℝ) * (c + 1 - (t + 1) * D) := by
        rw [hc_eq]; ring
      linarith only [hfrac, hti, heq1, heq2]
    have hstrict : (i : ℝ) * (t - s) * D < (i : ℝ) * (s * (c + 1 - (t + 1) * D)) := by
      have h2 := mul_le_mul_of_nonneg_left hRHS_le2 hs0.le
      linarith only [hLHS_ge, hscaled, hRHS_le1, h2]
    have hcancel : (t - s) * D < s * (c + 1 - (t + 1) * D) := by
      nlinarith only [hstrict, hiR]
    linarith only [hcancel, hbudget]

/-- Main shifted power-law theorem: for every `k ≥ 2` and equal-mean priors `a/(a+b) = c/(c+d)`
with `a + b < c + d`, if `(a + b) * (c + 1) ≤ c * (a + 1) * ((a + 1) / (a + k - 1)) ^ b`
then arm 1 is optimal at horizon `k + 1` (i.e., `k + 2` total pulls). -/
theorem power_budget (k : ℕ) {a b c d : ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d)) (hs : a + b < c + d)
    (hpow : (a + b) * (c + 1) ≤ c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b) :
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d := by
  have hrun := run_mono_of_power hk ha hb hc hd he hs hpow
  suffices hall : ∀ n ≤ k + 1, pullSecond n a b c d ≤ pullFirst n a b c d from hall (k + 1) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simp [pullFirst, pullSecond, value, he]
  | succ n ih =>
    intro hnk
    have hprev : pullSecond n a b c d ≤ pullFirst n a b c d := ih (by omega)
    have hfail : pullSecond n a b c (d + 1) ≤ pullFirst n a b c (d + 1) := by
      have hm := monotone_gap n c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
      rw [swap_gap n c (d + 1) a b, swap_gap n c d a b] at hm
      linarith
    have hR_fail : R (n + 1) c (d + 1) a b ≤ R (n + 1) a b c (d + 1) :=
      R_le_of_pull n hc (by linarith) ha hb hfail
    have hR_win : R (n + 1) (c + 1) d a b ≤ R (n + 1) (a + 1) b c d := by
      simpa only [Nat.cast_one] using hrun (n + 1) hnk 1 le_rfl
    apply pull_le_of_R (n + 1) ha hb hc hd
    have hL : R (n + 2) c d a b =
        c / (c + d) * R (n + 1) (c + 1) d a b +
          (1 - c / (c + d)) * max (R (n + 1) c (d + 1) a b - R (n + 1) a b c (d + 1)) 0 := rfl
    have hR : R (n + 2) a b c d =
        a / (a + b) * R (n + 1) (a + 1) b c d +
          (1 - a / (a + b)) * max (R (n + 1) a (b + 1) c d - R (n + 1) c d a (b + 1)) 0 := rfl
    rw [hL, hR, max_eq_right (sub_nonpos.mpr hR_fail), mul_zero, add_zero, ← he]
    have h1 := mul_le_mul_of_nonneg_left hR_win (div_nonneg ha.le (add_pos ha hb).le)
    have h2 : 0 ≤ (1 - a / (a + b)) * max (R (n + 1) a (b + 1) c d - R (n + 1) c d a (b + 1)) 0 := by
      rw [one_sub_div_add (by linarith)]
      exact mul_nonneg (div_nonneg hb.le (add_pos ha hb).le) (le_max_right _ _)
    linarith

end

end BerryPowerBudget

/-- Residual high-mean regime of `R3.H2.R1.H2.R2.H2` outside the shifted power-law run-score
budget with moderate-high mean `1/2 < p ≤ 3/4` (`d < c ≤ 3 * d`). -/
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
    d < c →
    c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b < (a + b) * (c + 1) →
    c ≤ 3 * d →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

/-- Residual high-mean regime of `R3.H2.R1.H2.R2.H2` outside the shifted power-law run-score
budget with very-high mean `3/4 < p < 1 - 3/(k+1)` (`3 * d < c`). -/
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
    c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b < (a + b) * (c + 1) →
    3 * d < c →
    pullSecond (k + 1) a b c d ≤ pullFirst (k + 1) a b c d

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2.H2 := by
  intro hmod hvhigh k a b c d ha hb hc hd he hs ht hui hp hw hk5 hhalf hhigh hres hgain hdc
  by_cases hpow : (a + b) * (c + 1) ≤ c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b
  · exact BerryPowerBudget.power_budget k (by omega) ha hb hc hd he hs hpow
  have hpow' : c * (a + 1) * ((a + 1) / (a + (k : ℝ) - 1)) ^ b < (a + b) * (c + 1) :=
    lt_of_not_ge hpow
  rcases le_or_gt c (3 * d) with hle | hgt
  · exact hmod k a b c d ha hb hc hd he hs ht hui hp hw hk5 hhalf hhigh hres hgain hdc hpow' hle
  · exact hvhigh k a b c d ha hb hc hd he hs ht hui hp hw hk5 hhalf hhigh hres hgain hdc hpow' hgt

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2_H2_R1

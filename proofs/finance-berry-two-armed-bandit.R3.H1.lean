import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib

namespace OMA.P_finance_berry_two_armed_bandit_R3_H1

open OMA.S_finance_berry_two_armed_bandit OMA.R_finance_berry_two_armed_bandit_R3

private lemma facts {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : a / (a + b) = p) :
    0 ≤ p ∧ 0 ≤ 1 - p ∧ b / (a + b) = 1 - p ∧
      (a + 1) / (a + 1 + b) = 1 - (1 - p) * ((a + b) / (a + b + 1)) ∧
      p * ((a + 1) / (a + 1 + b)) + (1 - p) * (a / (a + (b + 1))) = p := by
  subst hp
  have e : b / (a + b) = 1 - a / (a + b) := by field_simp; ring
  refine ⟨by positivity, e ▸ by positivity, e, ?_, ?_⟩ <;> rw [← e] <;> field_simp <;> ring

private lemma lower (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    n * (a / (a + b)) ≤ value n a b c d := by
  induction n generalizing a b with
  | zero => simp [value]
  | succ n ih =>
    refine le_max_of_le_left ?_
    obtain ⟨p0, p1, e, -, h⟩ := facts ha hb rfl
    rw [e, Nat.cast_succ]
    linear_combination mul_le_mul_of_nonneg_left (ih (a + 1) b (by positivity) hb) p0 +
      mul_le_mul_of_nonneg_left (ih a (b + 1) ha (by positivity)) p1 - n * h

private lemma upper (m : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    value (m + 1) a b c d ≤ max (a / (a + b)) (c / (c + d)) +
      m * (a / (a + b) + (1 - a / (a + b)) * (c / (c + d))) := by
  induction m generalizing a b c d with
  | zero => simp [value]
  | succ m ih =>
    have key (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
        pullFirst (m + 1) a b c d ≤ max (a / (a + b)) (c / (c + d)) +
          (m + 1) * (a / (a + b) + (1 - a / (a + b)) * (c / (c + d))) := by
      obtain ⟨p0, p1, e, -, h⟩ := facts ha hb rfl
      obtain ⟨q0, q1, -⟩ := facts hc hd rfl
      have V (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : value (m + 1) x y c d ≤
          (m + 1) * (x / (x + y) + (1 - x / (x + y)) * (c / (c + d))) := by
        obtain ⟨x0, x1, -⟩ := facts hx hy rfl
        have : max (x / (x + y)) (c / (c + d)) ≤ x / (x + y) + (1 - x / (x + y)) * (c / (c + d)) :=
          max_le (le_add_of_nonneg_right (mul_nonneg x1 q0)) (by linarith only [mul_nonneg x0 q1])
        linarith only [ih x y c d hx hy hc hd, this]
      rw [pullFirst, e]
      linear_combination mul_le_mul_of_nonneg_left (V (a + 1) b (by positivity) hb) p0 +
        mul_le_mul_of_nonneg_left (V a (b + 1) ha (by positivity)) p1 +
        (m + 1) * (1 - c / (c + d)) * h + le_max_left (a / (a + b)) (c / (c + d))
    rw [Nat.cast_succ]
    refine max_le (key a b c d ha hb hc hd) ?_
    have := key c d a b hc hd ha hb
    rw [pullFirst, swap_value _ (c + 1), swap_value _ c, max_comm] at this
    linarith only [this]

theorem h1 : OMA.R_finance_berry_two_armed_bandit_R3.H1 := by
  intro n a b c d ha hb hc hd e hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨p0, p1, eb, es, -⟩ := facts ha hb rfl
  obtain ⟨-, -, ed, et, h⟩ := facts hc hd e.symm
  have l1 := lower (m + 1) (a + 1) b c d (by positivity) hb
  have l0 := lower (m + 1) c d a (b + 1) hc hd
  rw [swap_value, ← e] at l0
  have u1 := upper m a b (c + 1) d ha hb (by positivity) hd
  have u0 := upper m a b c (d + 1) ha hb hc (by positivity)
  rw [max_eq_right (show a / (a + b) ≤ (c + 1) / (c + 1 + d) by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)] at u1
  rw [max_eq_left (show c / (c + (d + 1)) ≤ a / (a + b) by rw [e]; gcongr; linarith)] at u0
  rw [es] at l1
  rw [et] at u1 h
  simp only [pullFirst, pullSecond, eb, ← e, ed]
  push_cast at *
  linear_combination mul_le_mul_of_nonneg_left l1 p0 + mul_le_mul_of_nonneg_left l0 p1 +
    mul_le_mul_of_nonneg_left u1 p0 + mul_le_mul_of_nonneg_left u0 p1 +
    mul_le_mul_of_nonneg_left (by gcongr; simp : (c + d) / (c + d + (m + 1)) ≤ (c + d) / (c + d + 1))
      (mul_nonneg p0 p1) + m * (1 - a / (a + b)) * h

end OMA.P_finance_berry_two_armed_bandit_R3_H1

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3.H1 :=
  OMA.P_finance_berry_two_armed_bandit_R3_H1.h1

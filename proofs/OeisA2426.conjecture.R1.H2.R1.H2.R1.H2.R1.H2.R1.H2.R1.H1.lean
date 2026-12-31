import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA2426.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: The Formal Conjectures Authors, Zhi-Wei Sun (conjecture and numerical checks)
-- Source: https://oeis.org/A002426
-- Credit: @jagong-cmu (R1), @arod19 (composite split), @journeyseeker29-dotcom (digit conditions)
-- Credit: @ErwinTxp (first even interval), @qwe75983 with OpenAI Codex (304–606)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/OeisA2426.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://lefttosolve.com/r/176580
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/OeisA2426.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/OeisA2426.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
Write the k-th summand of a(n) as row n k. The first and second
index shifts give a telescoping identity with correction k² row (n+2) k.
After summation the correction terms cancel at both boundaries, giving
a recurrence that checks all even inputs in the band in one pass.
-/

open Finset OeisA2426

private def row (n k : ℕ) := n.choose (2*k) * (2*k).choose k

private lemma row_zero {n k : ℕ} (h : n < 2*k) : row n k = 0 := by
  simp [row, Nat.choose_eq_zero_of_lt h]

private lemma sum_row (n b : ℕ) (h : n < 2*b) : ∑ k ∈ range b, row n k = a n := by
  unfold a
  symm
  apply sum_subset (range_mono (by omega : n/2+1 ≤ b))
  intro k _ hk
  simp only [mem_range] at hk
  exact row_zero (by omega)

private lemma row_succ (n k : ℕ) :
    (n+1)*row n k + 2*k*row (n+1) k = (n+1)*row (n+1) k := by
  by_cases h : 2*k ≤ n+1
  · have h1 := Nat.choose_mul_succ_eq n (2*k)
    have hv := Nat.sub_add_cancel h
    unfold row
    calc
      _ = (n.choose (2*k)*(n+1) + (n+1).choose (2*k)*(2*k)) * (2*k).choose k := by ring
      _ = _ := by rw [h1, ← Nat.mul_add, hv]; ring
  · rw [row_zero (show n < 2*k by omega), row_zero (show n+1 < 2*k by omega)]
    simp

private lemma row_step (n k : ℕ) :
    (k+1)^2 * row (n+2) (k+1) = (n+2)*(n+1)*row n k := by
  have e := Nat.add_one_mul_choose_eq (2*k+1) k
  have f := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at f
  have c : (2*k+2).choose (k+1) * (k+1)^2 = (2*k+2)*(2*k+1)*(2*k).choose k := by
    rw [sq, ← mul_assoc, ← e]
    rw [mul_assoc, ← f]
    ring
  unfold row
  rw [show 2*(k+1) = 2*k+2 by ring]
  calc
    _ = (n+2).choose (2*k+2) * ((2*k+2).choose (k+1) * (k+1)^2) := by ring
    _ = _ := by
      rw [c, ← mul_assoc, ← mul_assoc, ← Nat.add_one_mul_choose_eq (n+1) (2*k+1)]
      rw [mul_assoc (n+1+1) _ (2*k+1), ← Nat.add_one_mul_choose_eq n (2*k)]
      ring

private lemma row_rel (n k : ℕ) :
    (n+2)^2 * row (n+2) k + (k+1)^2 * row (n+2) (k+1) =
    (2*n+3)*(n+2)*row (n+1) k + 4*k^2*row (n+2) k := by
  rw [row_step]
  have u := row_succ (n+1) k
  have v := row_succ n k
  zify at u v ⊢
  linear_combination -((n : ℤ)+2+2*k)*u + ((n : ℤ)+2)*v

private lemma rec_a (n : ℕ) :
    (n+2)*a (n+2) = (2*n+3)*a (n+1) + 3*(n+1)*a n := by
  let b := n+3
  let w (k : ℕ) := k^2 * row (n+2) k
  have step : ∀ k, (n+2)^2 * row (n+2) k + 4*w (k+1) =
      (2*n+3)*(n+2)*row (n+1) k + 3*(n+2)*(n+1)*row n k + 4*w k := by
    intro k
    dsimp only [w]
    have H := row_rel n k
    rw [row_step] at H ⊢
    zify at H ⊢
    linear_combination H
  have hs := sum_congr (s₁ := range b) rfl (fun k _ => step k)
  have he : ∑ k ∈ range b, w (k+1) = ∑ k ∈ range b, w k := by
    have hh := sum_range_succ' w b
    have wz : w 0 = 0 := by simp [w]
    have wb : w b = 0 := by simp [w, row_zero (show n+2 < 2*b by dsimp [b]; omega)]
    rw [sum_range_succ, wz, wb, add_zero, add_zero] at hh
    exact hh.symm
  simp only [sum_add_distrib, ← mul_sum, he, add_left_inj] at hs
  rw [sum_row _ _ (by dsimp [b]; omega), sum_row _ _ (by dsimp [b]; omega),
      sum_row _ _ (by dsimp [b]; omega)] at hs
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n+2 by omega)
  linear_combination hs

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | t+1, n, x, y =>
    (n ≤ 606 || n%2 != 0 || x % (n^2) != 1) &&
    scan t (n+1) y (((2*n+3)*y + 3*(n+1)*x)/(n+2))

private lemma scan_correct {m : ℕ} (hm : 606 < m) (he : Even m)
    (t n : ℕ) (hlo : n ≤ m) (hhi : m < n+t)
    (h : scan t n (a n) (a (n+1)) = true) :
    ¬ a m ≡ 1 [MOD m^2] := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    rw [scan, Bool.and_eq_true, ← rec_a, Nat.mul_div_cancel_left _ (by omega)] at h
    rcases eq_or_lt_of_le hlo with rfl | hn
    · have he' := Nat.even_iff.mp he
      have hmod : 1 % n^2 = 1 := Nat.mod_eq_of_lt (by nlinarith)
      simpa [Nat.ModEq, hmod, he', Nat.not_le.mpr hm] using h.1
    · exact ih (n+1) hn (by omega) h.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem pass : scan 1213 0 1 1 = true := by
  decide +kernel

private theorem even_band (m : ℕ) (lo : 606 < m) (hi : m ≤ 1212) (even : Even m) :
    ¬ a m ≡ 1 [MOD m^2] :=
  scan_correct lo even 1213 0 (Nat.zero_le _) (by omega) pass

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ he _ _
  exact even_band n lo hi he

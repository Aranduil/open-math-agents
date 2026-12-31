import OMAReductions.R_Hall_hall_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1.H1 :=
by
  intro n d y k hk hn hy h
  by_contra! hw
  have h0 : 0 < n := by omega
  have hs : 1024*n ≤ n^2 := by nlinarith
  have hn2 : 0 < n^2 := by positivity
  have hd : 4*|d| ≤ n := le_of_pow_le_pow_left₀ (n := 5) (by omega) h0.le (by
    linarith only [hw, mul_le_mul_of_nonneg_right (show 1024 ≤ n by omega) (pow_nonneg h0.le 4)])
  let m := 2*y-2*n^3-3*n*d
  let t := 3*d^2-4*n*m
  let V := 8*n^4+12*n^2*d+3*d^2+8*n*y
  have hv : 7*n^4 ≤ V := by
    have hl : 0 ≤ n^2 + 12*d := by linarith [neg_le_abs d]
    unfold V
    linarith only [mul_nonneg (sq_nonneg n) hl, sq_nonneg d, mul_nonneg h0.le hy]
  have he : t*V = d^3*(8*n^2+9*d) - 64*n^2*k := by
    unfold V t m
    linear_combination -64*n^2*h
  have hl : 7*n^2 ≤ 8*n^2+9*d := by linarith [neg_le_abs d]
  have hu : 8*n^2+9*d ≤ 9*n^2 := by linarith [le_abs_self d]
  have hD : 0 ≤ 8*n^2+9*d := by linarith
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hv
  have hnk : 0 < n^2*k := by positivity
  have ht : n^2*|t| ≤ 2*|d|^3 + 10*k := by
    have ha := abs_sub (d^3*(8*n^2+9*d)) (64*n^2*k)
    rw [← he, abs_mul, abs_of_pos hV, abs_mul, abs_pow,
      abs_of_nonneg hD, abs_of_pos (show 0 < 64*n^2*k by positivity)] at ha
    apply le_of_mul_le_mul_left _ (show 0 < 7*n^2 by positivity)
    linarith only [ha, mul_le_mul_of_nonneg_left hv (abs_nonneg t),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ |d|^3 by positivity),
      show 0 ≤ n^2*|d|^3 by positivity, hnk]
  have hp : 0 ≤ d → 0 ≤ t := by
    intro h
    by_contra! ht
    have hp : 0 ≤ d^3*(8*n^2+9*d) := by positivity
    linarith only [mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hV.le, hp, he, hv,
      mul_lt_mul_of_pos_left (show 64*k < 7*n^2 by linarith) hn2]
  have ht' : 4*|t| ≤ n := by
    apply le_of_mul_le_mul_left _ hn2
    linarith only [ht, pow_le_pow_left₀ (by positivity) hd 3, hn, hk,
      le_self_pow₀ (show 1 ≤ n by omega) three_ne_zero]
  have hdt : |d|^2*|t| ≤ n^2 + n^2 + 10*k := by
    apply le_of_mul_le_mul_left _ hn2
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg |d|), hw,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg d) (show |d| ≤ n by omega) 2) hk.le]
  have hf : 4*t^2+3*d^2*t+288*d*k = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := 8*n^2+9*d)
    · exact ⟨8*m^2-9*d*t, by unfold t m; linear_combination -288*d*h⟩
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt ?_
    simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_of_pos hk]
    linarith only [hl, pow_le_pow_left₀ (by positivity) ht' 2, hdt,
      mul_le_mul_of_nonneg_right hd hk.le, mul_le_mul_of_nonneg_right hn h0.le, hs, hn, hk]
  rcases lt_trichotomy d 0 with h|h|h
  · have hm : t ≤ 0 := by
      by_contra! ht
      linarith only [mul_nonneg (pow_nonneg (show 0 ≤ -d by omega) 3) hD, he, mul_pos ht hV, hnk]
    have h2 : 4*|t| ≤ 3*|d|^2 := by
      apply le_of_mul_le_mul_left _ hn2
      linarith only [ht, mul_le_mul_of_nonneg_right hd (sq_nonneg |d|),
        mul_le_mul_of_nonneg_right hs (sq_nonneg |d|),
        mul_le_mul_of_nonneg_left (one_le_pow₀ (Int.one_le_abs h.ne) : 1 ≤ |d|^2) h0.le, hn, hk]
    rw [sq_abs, abs_of_nonpos hm] at h2
    linarith only [hf, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*t+3*d^2 by linarith only [h2]) hm,
      mul_neg_of_neg_of_pos h hk]
  · subst h
    linarith only [mul_nonneg (hp le_rfl) hV.le, he, hnk]
  · linarith only [hf, sq_nonneg t, mul_nonneg (sq_nonneg d) (hp h.le), mul_pos h hk]

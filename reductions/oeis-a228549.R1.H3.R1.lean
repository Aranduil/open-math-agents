import OMAReductions.R_oeis_a228549_R1
import Mathlib

/-!
# Log losses via a last-column fractional moment
Credit: @Zihanbubu. Source: https://oeis.org/A228549.
Based on the log-loss step by @perturbedmuffin. The cofactor transfer is proved
without inverting a matrix. Eventual solvability and the square-root moment are open.
-/

namespace OMA.R_oeis_a228549_R1_H3_R1
open OMA.S_oeis_a228549
open Filter Finset Matrix

private lemma detCast (n : ℕ) :
    (a n : ℝ) = (Matrix.of fun i j : Fin n =>
      if Squarefree (i.val + j.val + 2) then (1 : ℝ) else 0).det := by
  unfold a
  rw [Int.cast_det]
  congr 1
  ext i j
  simp

private lemma loss (u v : ℤ) (x : ℝ) (hx : (v : ℝ) * x = u) :
    -(2 * Real.sqrt |x|) ≤ min 0 (Real.log |(v : ℝ)| - Real.log |(u : ℝ)|) := by
  have hn : 0 ≤ Real.sqrt |x| := Real.sqrt_nonneg _
  refine le_min (by linarith) ?_
  by_cases hu : u = 0
  · rw [hu, Int.cast_zero, abs_zero, Real.log_zero, sub_zero]
    by_cases hv : v = 0
    · simp [hv]
    have hv' : 1 ≤ |(v : ℝ)| := by
      exact_mod_cast (show 1 ≤ |v| from by have := abs_pos.mpr hv; omega)
    linarith [Real.log_nonneg hv']
  have hp : (v : ℝ) * x ≠ 0 := hx.symm ▸ (show (u : ℝ) ≠ 0 by exact_mod_cast hu)
  have hv := left_ne_zero_of_mul hp
  have hx' := right_ne_zero_of_mul hp
  rw [← hx, abs_mul, Real.log_mul (abs_ne_zero.mpr hv) (abs_ne_zero.mpr hx')]
  have b := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (abs_pos.mpr hx'))
  rw [Real.log_sqrt (abs_nonneg _)] at b
  linarith

/-- Last-coordinate cofactor transfer, including solvable singular systems. -/
def H1 : Prop :=
  ∀ (k : ℕ) (x : Fin (k + 1) → ℝ),
    (Matrix.of fun i j : Fin (k + 1) =>
      if Squarefree (i.val + j.val + 2) then (1 : ℝ) else 0) *ᵥ x =
        Pi.single (Fin.last k) 1 →
    (a (k + 1) : ℝ) * x (Fin.last k) = (a k : ℝ)

/-- A bounded empirical half moment for the last-coordinate response. -/
def H2 : Prop :=
  ∃ (x : ∀ k : ℕ, Fin (k + 1) → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ᶠ k : ℕ in atTop, (Matrix.of fun i j : Fin (k + 1) =>
      if Squarefree (i.val + j.val + 2) then (1 : ℝ) else 0) *ᵥ x k =
        Pi.single (Fin.last k) 1) ∧
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ range n, Real.sqrt |x k (Fin.last k)| ≤ C * n

theorem cofactor : H1 := by
  intro k x hx
  let A := Matrix.of fun i j : Fin (k + 1) =>
    if Squarefree (i.val + j.val + 2) then (1 : ℝ) else 0
  change A *ᵥ x = _ at hx
  have h := congrArg (fun v => A.adjugate *ᵥ v) hx
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_single_one] at h
  have e := congrFun h (Fin.last k)
  change A.det * x (Fin.last k) = A.adjugate (Fin.last k) (Fin.last k) at e
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, pow_add, ← mul_pow] at e
  rw [detCast, detCast]
  simp only [neg_one_mul, neg_neg, one_pow, one_mul] at e
  refine e.trans ?_
  congr 1

theorem main : H1 → H2 → OMA.R_oeis_a228549_R1.H3 := by
  intro hc h
  obtain ⟨x, C, hC, hsys, hm⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsys
  let d (k : ℕ) := min 0 (Real.log |(a (k + 1) : ℝ)| - Real.log |(a k : ℝ)|)
  let f (k : ℕ) := Real.sqrt |x k (Fin.last k)|
  let D := ∑ k ∈ range N, d k
  refine ⟨|D| + 2 * C, by positivity, ?_⟩
  filter_upwards [hm, eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hnN hn1
  change ∑ k ∈ range n, f k ≤ C * n at hn
  have htail : ∑ k ∈ Ico N n, f k ≤ C * n :=
    le_trans (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
      (fun k _ _ => Real.sqrt_nonneg _)) hn
  have hdrop : -(2 * ∑ k ∈ Ico N n, f k) ≤ ∑ k ∈ Ico N n, d k := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun k hk => loss _ _ _ (hc k (x k) (hN k (mem_Ico.mp hk).1))
  change _ ≤ ∑ k ∈ range n, d k
  rw [← sum_range_add_sum_Ico d hnN]
  have hD := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n by exact_mod_cast hn1) (abs_nonneg D)
  change _ ≤ D + _
  linarith [neg_le_abs D]

end OMA.R_oeis_a228549_R1_H3_R1

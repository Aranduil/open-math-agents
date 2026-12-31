import OMAStatements.S_mo_223639
import Mathlib
open Real
open Finset

open OMA.S_mo_223639

theorem OMA.solution : type_of% @OMA.S_mo_223639.main := by
  intro n m c a b d v hd
  let L := ∑ i, |a i|
  let B := ∑ j, |b j|
  have hL : 0 ≤ L := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs (x : Fin n → ℝ) : 0 ≤ squareNorm x := sum_nonneg fun _ _ ↦ sq_nonneg _
  have coord (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ sqrt (squareNorm x) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (single_le_sum (f := fun i ↦ x i^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))
  have inside (x : Fin n → ℝ) (hx : squareNorm x ≤ 1) : input c a b d v x ≤ quadratic c a b x := by
    let r := sqrt (squareNorm x)
    have hr2 : r^2 = squareNorm x := sq_sqrt (hs x)
    have hprod (j : Fin m) : |∏ i, x (v j i)| ≤ squareNorm x := by
      calc
        _ = ∏ i, |x (v j i)| := abs_prod _ _
        _ ≤ ∏ _ : Fin (d j), r := prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ coord x _)
        _ = r^(d j) := by simp
        _ ≤ r^2 := pow_le_pow_of_le_one (sqrt_nonneg _) (by nlinarith) (hd j)
        _ = _ := hr2
    have tail : ∑ j, b j * ∏ i, x (v j i) ≤ B * squareNorm x := by
      rw [show B * squareNorm x = ∑ j, |b j| * squareNorm x by simp [B,sum_mul]]
      exact sum_le_sum fun j _ ↦ (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hprod j) (abs_nonneg _))
    unfold input quadratic
    calc
      _ ≤ c + linear a x + B * squareNorm x := by linarith
      _ ≤ _ := by apply add_le_add_right; apply mul_le_mul_of_nonneg_right _ (hs x); dsimp [B]; linarith [abs_nonneg c,hL]
  have outside (x : Fin n → ℝ) (hx : 1 ≤ squareNorm x) : 0 < quadratic c a b x := by
    have hr := sq_sqrt (hs x)
    have hl : |linear a x| ≤ L * squareNorm x := calc
      _ ≤ ∑ i, |a i*x i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a i| * squareNorm x := sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((coord x i).trans (by nlinarith [sqrt_nonneg (squareNorm x)])) (abs_nonneg _)
      _ = _ := by simp [L, sum_mul]
    change 0 < c + linear a x + (1 + |c| + L + B) * squareNorm x
    nlinarith [neg_le_abs (linear a x), neg_le_abs c, mul_nonneg hB (hs x),
      mul_nonneg (abs_nonneg c) (sub_nonneg.mpr hx)]
  refine ⟨?_, inside, outside, ?_⟩
  · have hz (j : Fin m) : ∏ i : Fin (d j), (0 : ℝ) = 0 := by
      have h := hd j; simp; omega
    simp [quadratic,input,squareNorm,linear,hz]
  · intro x hx
    exact (inside x (le_of_not_ge fun h ↦ (outside x h).not_ge hx)).trans hx

import OMAReductions.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Apply log u ≤ u-1 at sqrt(x)/e, sum the first three terms of a cubic
majorant exactly and telescope the remaining tail. The resulting bound
is enough at conductor 98 and decreases by a factor four at each step.
-/
namespace CubicMajorant

lemma log_bound (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ (3/4:ℝ) * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos
    (by positivity : 0 < Real.sqrt x / Real.exp 1)
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt hx.le] at h
  have he : Real.sqrt x / Real.exp 1 ≤ 3/8 * Real.sqrt x := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_one_gt_d9, Real.sqrt_pos.mpr hx]
  linarith

lemma term (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : 2 ≤ x) :
    Real.log x / (x^(2*m+1) * Real.sqrt x) ≤ (3/4 / x^3) / 4^(m-1) := by
  have pos : 0 < x := by linarith
  have hp : x^3 * 4^(m-1) ≤ x^(2*m+1) := by
    have h : (4:ℝ) ≤ x^2 := by nlinarith
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h (m-1)
    have e : 2*m+1 = 3 + 2*(m-1) := by omega
    rw [e,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ((3/4) * Real.sqrt x) / (x^(2*m+1) * Real.sqrt x) :=
      div_le_div_of_nonneg_right (log_bound _ pos) (by positivity)
    _ = 3/4 / x^(2*m+1) := by field_simp
    _ ≤ (3/4) / (x^3 * 4^(m-1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
    _ = _ := by field_simp

lemma telescope (x : ℝ) (hx : 0 < x) :
    3/4 / (x+1)^3 + 3/8 / (x+1)^2 ≤ 3/8 / x^2 := by
  field_simp
  nlinarith

lemma partial_bound (n : ℕ) :
    (∑ k ∈ Finset.range n, 3/4 / ((k:ℝ)+2)^3) ≤ 157/1000 := by
  by_cases hn : n < 3
  · interval_cases n <;> norm_num [Finset.sum_range_succ]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  have bound (j : ℕ) :
      (∑ k ∈ Finset.range (3+j), 3/4 / ((k:ℝ)+2)^3) +
        3/8 / ((↑(3+j:ℕ):ℝ)+1)^2 ≤ 157/1000 := by
    induction j with
    | zero => norm_num [Finset.sum_range_succ]
    | succ j ih =>
      rw [← Nat.add_assoc,Finset.sum_range_succ, Nat.cast_add (3+j) 1, Nat.cast_one]
      have h := telescope ((↑(3+j:ℕ):ℝ)+1) (by positivity)
      rw [add_assoc (↑(3+j:ℕ):ℝ) 1 1,one_add_one_eq_two] at h
      rw [add_assoc (↑(3+j:ℕ):ℝ) 1 1,one_add_one_eq_two,add_assoc]
      exact le_trans (add_le_add le_rfl h) ih
  exact le_trans (le_add_of_nonneg_right (by positivity)) (bound r)

end CubicMajorant

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro m hm
  apply Real.tsum_le_of_sum_range_le
  · intro k
    exact div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) k; linarith))
      (by positivity)
  intro n
  refine le_trans (Finset.sum_le_sum fun k _ =>
    CubicMajorant.term m hm ((k:ℝ)+2) (by simp)) ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (CubicMajorant.partial_bound n) (by positivity)

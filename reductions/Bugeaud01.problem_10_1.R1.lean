import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution

/-!
# Telescoping Recurrence & Countability Reduction for Bugeaud Problem 10.1

Reduces the existence of a transcendental `α` (`|α| > 1`) and `ξ > 0` with `‖ξ α^n‖ → 0` into:
- `H1`: uncountability of the set of real bases `α > 1` admitting an almost-geometric integer
  recurrence `a : ℕ → ℤ` (`a 0 ≥ 1`, `|a(k+1) - α a(k)| ≤ (α - 1)/2`, `a(k+1) - α a(k) → 0`),
- `H2`: countability of real algebraic numbers over `ℚ`.

In `main`, we prove that every base `α` with such a recurrence yields a positive `ξ` via the
telescoping series `ξ = a 0 + ∑' k, (a(k+1) - α a(k)) / α^(k+1)` satisfying
`distToNearestInt (ξ * α^n) → 0`.
-/

open Filter Bugeaud01

namespace OMA.R_Bugeaud01_problem_10_1_R1

private lemma distToNearestInt_le_abs_sub (x : ℝ) (k : ℤ) :
    distToNearestInt x ≤ |x - (k : ℝ)| := by
  dsimp only [distToNearestInt]
  by_cases h : round x = k
  · rw [h]
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hdiff_int : (1 : ℤ) ≤ |round x - k| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr h
      exact Int.one_le_abs hne
    have hdiff : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr hdiff_int
      simpa using this
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |(round x : ℝ) - x| + |x - (k : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((round x : ℝ) - x) (x - (k : ℝ))
    have hsym : |(round x : ℝ) - x| = |x - (round x : ℝ)| := abs_sub_comm _ _
    linarith

private lemma distToNearestInt_nonneg (x : ℝ) : 0 ≤ distToNearestInt x := by
  dsimp only [distToNearestInt]
  exact abs_nonneg _

private lemma telescope_partial_sum (α : ℝ) (hα : 1 < α) (a : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((a (k + 1) : ℝ) - α * (a k : ℝ)) / α ^ (k + 1) =
      (a n : ℝ) / α ^ n - (a 0 : ℝ) := by
  have hα0 : α ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : α ^ (n + 1) ≠ 0 := pow_ne_zero _ hα0
    have hpow' : α ^ n ≠ 0 := pow_ne_zero _ hα0
    field_simp [hpow, hpow', hα0]
    ring

private lemma geom_tsum_inv (α : ℝ) (hα : 1 < α) :
    ∑' k : ℕ, (α⁻¹) ^ (k + 1) = 1 / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hinv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have h1 : (fun k : ℕ => (α⁻¹) ^ (k + 1)) = fun k : ℕ => α⁻¹ * (α⁻¹) ^ k := by
    ext k; rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt]
  have hsub : 1 - α⁻¹ ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  field_simp [hα0.ne', hsub, hα1]

private lemma exists_xi_of_recurrence (α : ℝ) (hα : 1 < α) (a : ℕ → ℤ)
    (ha0 : 1 ≤ a 0)
    (hbdd : ∀ k : ℕ, |(a (k + 1) : ℝ) - α * (a k : ℝ)| ≤ (α - 1) / 2)
    (htend : Tendsto (fun k : ℕ => (a (k + 1) : ℝ) - α * (a k : ℝ)) atTop (nhds 0)) :
    ∃ ξ : ℝ, 0 < ξ ∧ Tendsto (fun n : ℕ => distToNearestInt (ξ * α ^ n)) atTop (nhds 0) := by
  have hα0 : 0 < α := by linarith
  have hinv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  let δ : ℕ → ℝ := fun k => (a (k + 1) : ℝ) - α * (a k : ℝ)
  have hgeom_sum : Summable (fun k : ℕ => (α⁻¹) ^ (k + 1)) := by
    have h1 : (fun k : ℕ => (α⁻¹) ^ (k + 1)) = fun k : ℕ => α⁻¹ * (α⁻¹) ^ k := by
      ext k; rw [pow_succ']
    rw [h1]
    exact (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left α⁻¹
  have hsum : Summable (fun k : ℕ => δ k / α ^ (k + 1)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ((α - 1) / 2) * (α⁻¹) ^ (k + 1))
      (hgeom_sum.mul_left _) ?_
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hα0 _), div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (hbdd k) (pow_nonneg hinv_nn _)
  let ξ : ℝ := (a 0 : ℝ) + ∑' k : ℕ, δ k / α ^ (k + 1)
  have htsum_bound : |∑' k : ℕ, δ k / α ^ (k + 1)| ≤ 1 / 2 := by
    have h1 : ‖∑' k : ℕ, δ k / α ^ (k + 1)‖ ≤ ∑' k : ℕ, ‖δ k / α ^ (k + 1)‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    have h2 : ∑' k : ℕ, ‖δ k / α ^ (k + 1)‖ ≤
        ∑' k : ℕ, ((α - 1) / 2) * (α⁻¹) ^ (k + 1) := by
      refine Summable.tsum_le_tsum ?_ hsum.norm (hgeom_sum.mul_left _)
      intro k
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hα0 _), div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_right (hbdd k) (pow_nonneg hinv_nn _)
    rw [tsum_mul_left, geom_tsum_inv α hα] at h2
    have hα1 : α - 1 ≠ 0 := by linarith
    have hval : (α - 1) / 2 * (1 / (α - 1)) = 1 / 2 := by field_simp [hα1]
    rw [Real.norm_eq_abs] at h1
    linarith
  have ha0_real : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast ha0
  have hξ_pos : 0 < ξ := by
    have hlow : -(1 / 2 : ℝ) ≤ ∑' k : ℕ, δ k / α ^ (k + 1) := (abs_le.mp htsum_bound).1
    dsimp only [ξ]; linarith
  refine ⟨ξ, hξ_pos, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < (ε / 2) * (α - 1) := by nlinarith
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ((ε / 2) * (α - 1)) hε'
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distToNearestInt_nonneg _)]
  have htail_sum : Summable (fun m : ℕ => δ (n + m) / α ^ (n + m + 1)) :=
    hsum.comp_injective (add_right_injective n)
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hpart := telescope_partial_sum α hα a n
  have hdiff : ξ - (a n : ℝ) / α ^ n = ∑' m : ℕ, δ (n + m) / α ^ (n + m + 1) := by
    have hsplit' : (∑ k ∈ Finset.range n, δ k / α ^ (k + 1)) +
        ∑' m : ℕ, δ (n + m) / α ^ (n + m + 1) = ∑' k : ℕ, δ k / α ^ (k + 1) := by
      simpa only [add_comm _ n] using hsplit
    dsimp only [ξ, δ] at hsplit' ⊢
    linarith
  have hscale : ξ * α ^ n - (a n : ℝ) = ∑' m : ℕ, δ (n + m) / α ^ (m + 1) := by
    have h1 : ξ * α ^ n - (a n : ℝ) = α ^ n * (ξ - (a n : ℝ) / α ^ n) := by
      have hpow : α ^ n ≠ 0 := pow_ne_zero _ hα0.ne'
      field_simp [hpow]
    rw [h1, hdiff, ← tsum_mul_left]
    congr 1
    ext m
    have hpow : α ^ n ≠ 0 := pow_ne_zero _ hα0.ne'
    have hpow1 : α ^ (m + 1) ≠ 0 := pow_ne_zero _ hα0.ne'
    have hpow2 : α ^ (n + m + 1) = α ^ n * α ^ (m + 1) := by
      rw [add_assoc, pow_add]
    rw [hpow2]
    field_simp [hpow, hpow1]
  have htail_norm : Summable (fun m : ℕ => δ (n + m) / α ^ (m + 1)) := by
    have hsm : Summable (fun m : ℕ => α ^ n * (δ (n + m) / α ^ (n + m + 1))) :=
      htail_sum.mul_left (α ^ n)
    convert hsm using 1
    ext m
    have hpow : α ^ n ≠ 0 := pow_ne_zero _ hα0.ne'
    have hpow1 : α ^ (m + 1) ≠ 0 := pow_ne_zero _ hα0.ne'
    have hpow2 : α ^ (n + m + 1) = α ^ n * α ^ (m + 1) := by
      rw [add_assoc, pow_add]
    rw [hpow2]
    field_simp [hpow, hpow1]
  have herr : |ξ * α ^ n - (a n : ℝ)| ≤ ε / 2 := by
    rw [hscale]
    have h1 : ‖∑' m : ℕ, δ (n + m) / α ^ (m + 1)‖ ≤ ∑' m : ℕ, ‖δ (n + m) / α ^ (m + 1)‖ :=
      norm_tsum_le_tsum_norm htail_norm.norm
    have h2 : ∑' m : ℕ, ‖δ (n + m) / α ^ (m + 1)‖ ≤
        ∑' m : ℕ, ((ε / 2) * (α - 1)) * (α⁻¹) ^ (m + 1) := by
      refine Summable.tsum_le_tsum ?_ htail_norm.norm (hgeom_sum.mul_left _)
      intro m
      have hdm : |δ (n + m)| < (ε / 2) * (α - 1) := by
        have := hN (n + m) (by omega)
        simpa [Real.dist_eq, δ] using this
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hα0 _), div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_right hdm.le (pow_nonneg hinv_nn _)
    rw [tsum_mul_left, geom_tsum_inv α hα] at h2
    have hα1 : α - 1 ≠ 0 := by linarith
    have hval : (ε / 2) * (α - 1) * (1 / (α - 1)) = ε / 2 := by field_simp [hα1]
    rw [Real.norm_eq_abs] at h1
    linarith
  have hdist := distToNearestInt_le_abs_sub (ξ * α ^ n) (a n)
  linarith

/-- Uncountability of real bases `α > 1` admitting an almost-geometric integer recurrence
`a(k+1) = α a(k) + o(1)` with `a 0 ≥ 1` and uniform step error `≤ (α - 1) / 2`. -/
def H1 : Prop :=
  ¬ ({α : ℝ | 1 < α ∧ ∃ a : ℕ → ℤ, 1 ≤ a 0 ∧
      (∀ k : ℕ, |(a (k + 1) : ℝ) - α * (a k : ℝ)| ≤ (α - 1) / 2) ∧
      Tendsto (fun k : ℕ => (a (k + 1) : ℝ) - α * (a k : ℝ)) atTop (nhds 0)}).Countable

/-- Countability of the set of real algebraic numbers over `ℚ`. -/
def H2 : Prop :=
  ({α : ℝ | IsAlgebraic ℚ α}).Countable

theorem main : H1 → H2 → type_of% @Bugeaud01.problem_10_1 := by
  intro h1 h2
  have hdiff_ne : ({α : ℝ | 1 < α ∧ ∃ a : ℕ → ℤ, 1 ≤ a 0 ∧
      (∀ k : ℕ, |(a (k + 1) : ℝ) - α * (a k : ℝ)| ≤ (α - 1) / 2) ∧
      Tendsto (fun k : ℕ => (a (k + 1) : ℝ) - α * (a k : ℝ)) atTop (nhds 0)} \
      {α : ℝ | IsAlgebraic ℚ α}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact h1 (h2.mono hempty)
  obtain ⟨α, ⟨hα, a, ha0, hbdd, htend⟩, hnotalg⟩ := hdiff_ne
  obtain ⟨ξ, hξ, hdist⟩ := exists_xi_of_recurrence α hα a ha0 hbdd htend
  refine ⟨α, ξ, ?_, hnotalg, hξ, hdist⟩
  rw [abs_of_pos (by linarith)]
  exact hα

end OMA.R_Bugeaud01_problem_10_1_R1

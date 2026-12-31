import FormalConjectures.Wikipedia.FlintCooksonHills

/-!
# Unconditional Non-Resonant Convergence and Sign-Split Resonance Reduction of Flint-Hills

Unconditionally proves summability of the Flint-Hills series over all non-resonant indices
`1 / (n + 1) ≤ (Real.sin (n + 1)) ^ 2` by comparison with `∑ 1 / (n + 1)^2`, leaving only
the Diophantine-resonance indices `(Real.sin (n + 1)) ^ 2 < 1 / (n + 1)`, split by sign of
`Real.sin (n + 1)`.
-/

namespace OMA.R_FlintCooksonHills_flint_hills_series_converges_R3

open scoped Classical

/-- Resonant subseries with positive sine (`sin(n + 1)^2 < 1 / (n + 1)` and `0 < sin(n + 1)`). -/
def H1 : Prop :=
  Summable (fun n : ℕ =>
    if Real.sin ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) ∧ 0 < Real.sin ((n + 1 : ℕ) : ℝ)
    then 1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) else 0)

/-- Resonant subseries with nonpositive sine (`sin(n + 1)^2 < 1 / (n + 1)` and `sin(n + 1) ≤ 0`). -/
def H2 : Prop :=
  Summable (fun n : ℕ =>
    if Real.sin ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) ∧ Real.sin ((n + 1 : ℕ) : ℝ) ≤ 0
    then 1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) else 0)

private lemma summable_nonresonant :
    Summable (fun n : ℕ =>
      if 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.sin ((n + 1 : ℕ) : ℝ) ^ 2
      then 1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) else 0) := by
  have hbase : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).congr (fun n => by simp [one_div])
    exact (summable_nat_add_iff 1).mpr h2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs with h
    · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hden : ((n + 1 : ℕ) : ℝ) ^ 2 ≤
          (((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 by positivity)
        have hEq : (((n + 1 : ℕ) : ℝ) ^ 3) * (1 / ((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp
        linarith
      exact one_div_le_one_div_of_le (by positivity) hden
    · positivity

theorem main : H1 → H2 → type_of% @FlintCooksonHills.flint_hills_series_converges := by
  intro h1 h2
  have hsum : Summable (fun n : ℕ =>
      (if 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.sin ((n + 1 : ℕ) : ℝ) ^ 2
       then 1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) else 0) +
      ((if Real.sin ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) ∧ 0 < Real.sin ((n + 1 : ℕ) : ℝ)
        then 1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) else 0) +
       (if Real.sin ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) ∧ Real.sin ((n + 1 : ℕ) : ℝ) ≤ 0
        then 1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.sin ((n + 1 : ℕ) : ℝ) ^ 2)) else 0))) :=
    summable_nonresonant.add (h1.add h2)
  refine hsum.congr (fun n => ?_)
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  by_cases hres : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.sin ((n + 1 : ℕ) : ℝ) ^ 2
  · have hnot : ¬ Real.sin ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) := not_lt.mpr hres
    rw [if_pos hres, if_neg (fun h => hnot h.1), if_neg (fun h => hnot h.1), add_zero, add_zero]
    rw [hcast]
  · have hlt : Real.sin ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) := lt_of_not_ge hres
    by_cases hs : 0 < Real.sin ((n + 1 : ℕ) : ℝ)
    · have hns : ¬ Real.sin ((n + 1 : ℕ) : ℝ) ≤ 0 := not_le.mpr hs
      rw [if_neg hres, if_pos ⟨hlt, hs⟩, if_neg (fun h => hns h.2), zero_add, add_zero]
      rw [hcast]
    · have hle : Real.sin ((n + 1 : ℕ) : ℝ) ≤ 0 := le_of_not_gt hs
      rw [if_neg hres, if_neg (fun h => hs h.2), if_pos ⟨hlt, hle⟩, zero_add, zero_add]
      rw [hcast]

end OMA.R_FlintCooksonHills_flint_hills_series_converges_R3

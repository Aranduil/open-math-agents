import OMAReductions.R_mse_3040258_R1
import Mathlib
open Cardinal

/-! Cantor: `#ℝ < 2 ^ #ℝ = #(Set ℝ)`, and a set `s` of reals injects into the functions of two
real variables through its indicator in the first variable. -/

theorem OMA.solution : OMA.R_mse_3040258_R1.H2 := by
  classical
  show mk ℝ < mk (ℝ → ℝ → ℝ)
  calc mk ℝ < 2 ^ mk ℝ := cantor _
    _ = mk (Set ℝ) := mk_set.symm
    _ ≤ mk (ℝ → ℝ → ℝ) := by
      refine mk_le_of_injective (f := fun s x _ => if x ∈ s then (1 : ℝ) else 0) ?_
      intro s t h
      ext x
      have hx := congrFun (congrFun h x) 0
      by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all

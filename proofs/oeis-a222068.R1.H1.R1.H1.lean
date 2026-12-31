import OMAReductions.R_oeis_a222068_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a222068_R1_H1_R1.H1 := by
  intro T hT F hle hsep
  by_cases hempty : F = ∅
  · subst hempty
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let k : Fin 4 → ℤ := fun i => if i = 0 then 1 else 0
    have hk_ne : k ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [k] at this
    have h2 : 2 ≤ dist x (x + WithLp.toLp 2 (fun i => T * (k i : ℝ))) :=
      hsep x hx x hx k (Or.inr hk_ne)
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => T * (k i : ℝ))
    have hdist : dist x (x + v) = ‖v‖ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    have hnorm : ‖v‖ = T := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_four, k]
      exact Real.sqrt_sq hT.le
    have h2T : 2 ≤ T := by linarith
    have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
    have h16 : (16 : ℝ) ≤ T ^ 4 := by nlinarith
    have hcard : (F.card : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith

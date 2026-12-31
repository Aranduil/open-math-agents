import OMAStatements.S_mo_450695
import Mathlib
-- Credit: @pankajarm

theorem OMA.grow {f g f' g' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t) (h0 : f 0 ≤ g 0)
    (h : ∀ t, 0 ≤ t → f' t ≤ g' t) (t : ℝ) (ht : 0 ≤ t) : f t ≤ g t :=
  image_le_of_deriv_right_le_deriv_boundary (HasDerivAt.continuousOn fun s _ => hf s)
    (fun s _ => (hf s).hasDerivWithinAt) h0 (HasDerivAt.continuousOn fun s hs => hg s hs.1)
    (fun s hs => (hg s hs.1).hasDerivWithinAt) (fun s hs => h s hs.1) ⟨ht, le_rfl⟩

open OMA.S_mo_450695 in
open scoped Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_450695.main := by
  refine ⟨fun z => ⟨fun t => (z.1 + t • z.2, z.2), by simp, fun t => ?_⟩,
    by simp [initialFrame, Matrix.det_fin_two], fun ⟨γ, h0, hγ, hdet⟩ => ?_⟩
  · refine ((((hasDerivAt_id t).smul_const z.2).const_add z.1).prodMk
      (hasDerivAt_const t z.2)).congr_deriv ?_
    simp [geodesic, christoffel, mul_comm]
  let x s := (γ s).1 0
  let a s := (γ s).2 0 0
  let b s := (γ s).2 1 0
  let c s := (γ s).2 0 1
  let d s := (γ s).2 1 1
  have D (i j t) : HasDerivAt (fun s => (γ s).2 i j)
      (!![c t, -(3 * x t * (a t * d t - b t * c t)); d t, 0] i j) t := by
    refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hγ t).snd i) j).congr_deriv ?_
    fin_cases i <;> fin_cases j <;> simp [cartan, exampleV, exampleA, christoffel,
      Matrix.mul_apply, x, a, b, c, d, mul_comm]
  have dx t : HasDerivAt x (a t) t := by
    refine (hasDerivAt_pi.1 (hγ t).fst 0).congr_deriv ?_
    simp [cartan, exampleV, a]
  have da t : HasDerivAt a (c t) t := D 0 0 t
  obtain ⟨x0, a0, b0, c0, d0⟩ : x 0 = 1 ∧ a 0 = 1 ∧ b 0 = 1 ∧ c 0 = 2 ∧ d 0 = 0 := by
    simp [x, a, b, c, d, h0, initialFrame]
  have dconst t : d t = 0 :=
    (is_const_of_deriv_eq_zero (fun s => (D 1 1 s).differentiableAt)
      (fun s => (D 1 1 s).deriv) t 0).trans d0
  have bconst t : b t = 1 :=
    (is_const_of_deriv_eq_zero (fun s => (D 1 0 s).differentiableAt)
      (fun s => (D 1 0 s).deriv.trans (dconst s)) t 0).trans b0
  have dc t : HasDerivAt c (3 * x t * c t) t :=
    (D 0 1 t).congr_deriv (by simp [dconst, bconst])
  have cpos t : 0 < c t := by
    by_contra! h
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0
      (Differentiable.continuous fun s => (dc s).differentiableAt) ⟨h, c0 ▸ zero_le_two⟩
    exact hdet s ((Matrix.det_fin_two _).trans
      (show a s * d s - c s * b s = 0 by simp [hs, dconst]))
  have age t (ht : 0 ≤ t) : 1 ≤ a t :=
    grow (fun _ => hasDerivAt_const _ 1) (fun s _ => da s) a0.ge (fun s _ => (cpos s).le) t ht
  have xge t (ht : 0 ≤ t) : 1 ≤ x t :=
    grow (fun _ => hasDerivAt_const _ 1) (fun s _ => dx s) x0.ge
      (fun s hs => zero_le_one.trans (age s hs)) t ht
  have cga t (ht : 0 ≤ t) : a t ≤ c t :=
    grow da (fun s _ => dc s) (by simp [a0, c0])
      (fun s hs => by nlinarith [xge s hs, cpos s]) t ht
  have cgx t (ht : 0 ≤ t) : 3 / 2 * x t ^ 2 ≤ c t :=
    grow (fun s => ((dx s).fun_pow 2).const_mul (3 / 2)) (fun s _ => dc s) (by norm_num [x0, c0])
      (fun s hs => by norm_num; nlinarith [xge s hs, cga s hs]) t ht
  have agx t (ht : 0 ≤ t) : x t ^ 3 ≤ a t ^ 2 :=
    grow (fun s => (dx s).fun_pow 3) (fun s _ => (da s).fun_pow 2) (by simp [x0, a0])
      (fun s hs => by norm_num; nlinarith [age s hs, cgx s hs]) t ht
  have xpos s (hs : 0 ≤ s) : 0 < x s := zero_lt_one.trans_le (xge s hs)
  have rpos s (hs : 0 ≤ s) : 0 < √(x s) := Real.sqrt_pos.2 (xpos s hs)
  have := grow (fun _ => hasDerivAt_mul_const (1 / 2))
    (fun s hs => (((dx s).sqrt (xpos s hs).ne').fun_inv (rpos s hs).ne').const_sub 1)
    (by simp [x0]) (fun s hs => by
      have := rpos s hs
      rw [neg_div, neg_neg, div_div, le_div_iff₀ (by positivity)]
      have := le_of_pow_le_pow_left₀ (a := √(x s) ^ 3) two_ne_zero (zero_le_one.trans (age s hs))
        (by rw [pow_right_comm, Real.sq_sqrt (xpos s hs).le]; exact agx s hs)
      linarith) 2 zero_le_two
  linarith [inv_pos.2 (rpos 2 zero_le_two)]

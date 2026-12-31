import OMAStatements.S_mo_180168
import Mathlib

/-! As in the previous proof, the term is tested on `X^d` minus an exponential (here `exp z`), where its value is entire in `z`, and Liouville's theorem
is applied to the quotient of the chosen root by an exponential. New: `L` states Liouville's theorem with a norm bound and serves both this quotient
and the series case. There the series is differentiated as a `tsum`, with `summable_powerSeries_of_norm_lt`, so no radius of convergence is needed. -/

open Polynomial Complex OMA.S_mo_180168

theorem OMA.solution : type_of% @OMA.S_mo_180168.main := by
  rintro d k ⟨f, h, r⟩
  have n : d ≠ 0 := by omega
  have L {u : ℂ → ℂ} (a : Differentiable ℂ u) (b : ∃ r, ∀ z, ‖u z‖ ≤ r) z : u z = u 0 := a.apply_eq_apply_of_bounded (by simpa [isBounded_iff_forall_norm_le]) ..
  let p z := X ^ d - C (exp z)
  have o z : Input d (p z) := ⟨monic_X_pow_sub_C _ n, natDegree_X_pow_sub_C, separable_X_pow_sub_C _ (by simpa) (by simp)⟩
  have D : Differentiable ℂ fun z ↦ f (p z) := by
    refine h.rec (fun i ↦ by cases i <;> simp [p]) (by simp) (fun _ _ ↦ .add) (fun _ _ ↦ .mul) (fun _ h u ↦ u.inv (h _ <| o ·)) (fun {_ g} c _ h u ↦ ?_) fun _ _ _ u v z ↦ (u _ (o z)).comp z (differentiable_pi.2 v z)
    replace h z := h _ (o z)
    by_cases! b : ∃ r, ∀ z, ‖g (p z)‖ ≤ r
    · simp [fun z ↦ tendsto_nhds_unique (h z) (by simpa [L u b z] using h 0)]
    have t v : Summable fun i ↦ c i * v ^ i := (b _).elim fun w ↦ summable_powerSeries_of_norm_lt (h w).cauchySeq
    rw [funext fun z ↦ tendsto_nhds_unique (h z) (t _).hasSum.tendsto_sum_nat]
    intro z
    have ⟨w, l⟩ := b ‖g (p z)‖
    have o := isOpen_lt u.continuous.norm (continuous_const (y := ‖g (p w)‖))
    exact (differentiableOn_tsum_of_summable_norm (t (g (p w))).norm (fun i ↦ (u.differentiableOn.pow i).const_mul _) o fun i x m ↦ by simp; gcongr; exact m.le).differentiableAt (o.mem_nhds l)
  have b z : f (p z) ^ d = exp z := by simpa [p, sub_eq_zero] using r _ (o z)
  have := L (D.fun_div (d := fun z ↦ exp (z / d)) (by fun_prop) (by simp)) ⟨1, fun z ↦
    (norm_eq_one_of_pow_eq_one (by simp [div_pow, b, ← exp_nat_mul, mul_div_cancel₀, n]) n).le⟩ (2 * Real.pi * I)
  have := b 0
  have := (isPrimitiveRoot_exp d n).ne_one k
  simp_all [p]
  grind [zero_pow]

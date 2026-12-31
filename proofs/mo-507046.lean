import OMAStatements.S_mo_507046

open OMA.S_mo_507046
open scoped ContDiff

private theorem radiusSq_update {n : ℕ} (x : Point n) (i : Fin n) (t : ℝ) :
    radiusSq (Function.update x i (x i + t)) =
      (∑ j ∈ Finset.univ.erase i, x j ^ 2) + (x i + t) ^ 2 := by
  unfold radiusSq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem iteratedDeriv_quadratic (c d s k : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => c * (k + (s + t) ^ 2) + d) 0 = 2 * c := by
  have first :
      deriv (fun t : ℝ => c * (k + (s + t) ^ 2) + d) =
        fun t => (2 * c) * (s + t) := by
    funext t
    have h := (hasDerivAt_id t).const_add s
    calc
      _ = c * ((2 : ℝ) * (s + t) ^ (2 - 1 : ℕ) * 1) :=
        ((((h.pow 2).const_add k).const_mul c).add_const d).deriv
      _ = _ := by ring
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, first,
    deriv_const_mul_field, deriv_const_add_id, mul_one]

private theorem ellipticOp_quadratic {n : ℕ} (a c d : ℝ) (x : Point n) :
    ellipticOp a (fun y => c * radiusSq y + d) x = -a * ((n : ℝ) * (2 * c)) := by
  unfold ellipticOp
  simp_rw [radiusSq_update, iteratedDeriv_quadratic]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n _ a b ha hab
  have hb : 0 < b := ha.trans hab
  have hsmooth : ContDiff ℝ ∞ (@radiusSq n) := by
    unfold radiusSq
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
  refine ⟨fun x => b * radiusSq x, fun x => a * radiusSq x + (b - a),
    contDiff_const.mul hsmooth, (contDiff_const.mul hsmooth).add contDiff_const,
    ?_, ?_, ?_, ?_⟩
  · intro x _
    have hr : 0 ≤ radiusSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    exact ⟨mul_nonneg hb.le hr, add_nonneg (mul_nonneg ha.le hr) (sub_nonneg.mpr hab.le)⟩
  · intro x hx
    change a * radiusSq x + (b - a) ≤ b * radiusSq x
    rw [hx]
    linarith
  · intro x _
    have hu := ellipticOp_quadratic a b 0 x
    simp only [add_zero] at hu
    rw [hu, ellipticOp_quadratic]
    exact le_of_eq (by ring)
  · have hzero : radiusSq (0 : Point n) = 0 := by simp [radiusSq]
    refine ⟨0, hzero.symm ▸ zero_lt_one, ?_⟩
    simpa only [hzero, mul_zero, zero_add] using sub_pos.mpr hab

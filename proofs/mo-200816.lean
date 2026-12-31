import OMAStatements.S_mo_200816
import Mathlib.NumberTheory.Padics.PadicNumbers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200816.main) := by
  intro H
  let u : (Fin 2 → ℚ_[2]) →L[ℚ_[2]] ℚ_[2] := ContinuousLinearMap.proj 0
  let F : (Fin 2 → ℚ_[2]) → ℚ_[2] := (fun y : ℚ_[2] => Ring.inverse (1 - y)) ∘ u
  have hF (x) : F x = (1 - x 0)⁻¹ := by simp [F, u, Ring.inverse_eq_inv']
  have hne (x : Fin 2 → ℚ_[2]) (hx : x ∈ Metric.ball (0 : Fin 2 → ℚ_[2]) 1) : 1 - x 0 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => ?_
    rw [mem_ball_zero_iff] at hx
    have := norm_le_pi_norm x 0; rw [← h, norm_one] at this; linarith
  have hu : ‖u‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr <|
      ContinuousLinearMap.opNorm_le_bound u zero_le_one fun x => by simpa [u] using norm_le_pi_norm x 0
  have h0 : HasFPowerSeriesOnBall (fun y : ℚ_[2] => Ring.inverse (1 - y))
      (formalMultilinearSeries_geometric ℚ_[2] ℚ_[2]) (u 0) 1 := by
    rw [map_zero]; exact hasFPowerSeriesOnBall_inverse_one_sub ℚ_[2] ℚ_[2]
  have hp : HasFPowerSeriesOnBall F _ 0 (ENNReal.ofReal 1) :=
    h0.compContinuousLinearMap.mono (by simp) (by rw [ENNReal.ofReal_one, one_div]; exact ENNReal.one_le_inv.mpr hu)
  have hinf : (OMA.S_mo_200816.boundaryPoles F (0 : Fin 2 → ℚ_[2]) 1).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![(1 : ℚ_[2]), (k : ℚ_[2])])
      (fun a b hab => by simpa using congrFun hab 1) fun k => ?_
    have hc := hasFPowerSeriesOnBall_const (𝕜 := ℚ_[2]) (c := (1 : ℚ_[2])) (e := (0 : Fin 2 → ℚ_[2]))
    refine ⟨?_, ⊤, fun _ => 1, (fun _ => (1 : ℚ_[2])) - ⇑u, ENNReal.ofReal_lt_top,
      ⟨_, hc⟩, ⟨_, hc.sub (u.hasFPowerSeriesOnBall 0)⟩, ⟨0, Metric.mem_ball_self one_pos, by simp [u]⟩,
      fun x hx => by simpa [hF, u] using mul_inv_cancel₀ (hne x hx), by simp [u], by simp⟩
    rw [dist_zero_right]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
      (by simpa using norm_le_pi_norm (![(1 : ℚ_[2]), (k : ℚ_[2])]) 0)
    fin_cases i
    · simp
    · simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[2] k
  refine hinf (H ℚ_[2] 2 0 1 one_pos F _ hp ⟨MvPolynomial.X none * (1 - MvPolynomial.X (some 0)) - 1, ?_, ?_⟩)
  · intro hP; simpa using congrArg (MvPolynomial.eval (0 : Option (Fin 2) → ℚ_[2])) hP
  · intro x hx; simp only [map_sub, map_mul, map_one, MvPolynomial.eval_X, Option.elim, hF]
    rw [inv_mul_cancel₀ (hne x hx), sub_self]

import OMAStatements.S_mo_189113
import Mathlib
-- Credit: @pankajarm

lemma OMA.mo189113_deriv_zero (g : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hg : ∀ r ∈ U, g r = 0) (s : ℝ) (hs : s ∈ U) : deriv (deriv g) s = 0 := by
  have h1 : deriv g =ᶠ[nhds s] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hs] with t ht
    have h2 : g =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds ht] with r hr
      exact hg r hr
    rw [h2.deriv_eq]
    simp
  rw [h1.deriv_eq]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189113.main) := by
  rintro ⟨F, hFpos, hF⟩
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => if x ∈ Ω then 0 else 1
  have hfr : frontier Ω = Metric.sphere 0 2 := frontier_ball 0 (by norm_num)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have key := hF Ω u Metric.isOpen_ball
    (by
      intro x hx
      rw [hfr] at hx
      have : x ∉ Ω := by
        intro h
        have h1 := Metric.mem_ball.1 h
        have h2 := Metric.mem_sphere.1 hx
        linarith
      simp [u, this])
    (by intro x hx; simp [u, hx])
    (by
      intro x hx
      apply Finset.sum_eq_zero
      intro i _
      apply OMA.mo189113_deriv_zero _
        ((fun r : ℝ => WithLp.toLp 2 (Function.update x.ofLp i r)) ⁻¹' Ω)
      · apply Metric.isOpen_ball.preimage
        exact (PiLp.continuous_toLp 2 _).comp (continuous_const.update i continuous_id)
      · intro r hr
        simp only [Set.mem_preimage] at hr
        simp [u, hr]
      · simp only [Set.mem_preimage, Function.update_eq_self]
        exact hx)
    1 one_pos 0 h0
  have hpos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) (frontier Ω) := by
    rw [hfr]
    rw [← Metric.isClosed_sphere.notMem_iff_infDist_pos]
    · simp
    · exact NormedSpace.sphere_nonempty.2 (by norm_num)
  have := hFpos 1 _ one_pos hpos
  have hu0 : u 0 = 0 := by simp [u, h0]
  linarith

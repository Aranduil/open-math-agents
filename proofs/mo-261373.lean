import OMAStatements.S_mo_261373

open MeasureTheory Measure Metric ProbabilityTheory ENNReal OMA.S_mo_261373

open Metric renaming nhds_basis_closedBall → J
open Convex renaming interior_nonempty_iff_affineSpan_eq_top → I

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := λ d n _ ↦ by
  have C : Convex ℝ (meanSpace n) := by
    rintro _ ⟨P, _, a, b, rfl⟩ _ ⟨Q, _, c, e, rfl⟩ s t u v w
    let B := b.smul_measure (@ofReal_ne_top s)
    let E := e.smul_measure (@ofReal_ne_top t)
    exact ⟨_, ⟨by simp [← ofReal_add, *]⟩, (a.smul_left _).add_left (c.smul_left _), B.add_measure E, (integral_add_measure B E).trans (by simp [*])⟩
  have h := closure_minimal (convexHull_min (s := n.support)
    (λ _ h ↦ (mem_closure_iff_nhds_basis J).2 λ _ p ↦ by
      have ⟨t,m,s,a,b⟩ := exists_subset_measure_lt_top measurableSet_closedBall (J.mem_measureSupport.1 h _ p)
      let i := continuousOn_id.integrableOn_of_subset_isCompact (isCompact_closedBall _ _) m s b.ne
      refine ⟨_, ⟨_, cond_isProbabilityMeasure_of_finite a.ne' b.ne, cond_absolutelyContinuous, i.smul_measure (by simp [a.ne']), rfl⟩, ?_⟩
      simpa [average, ProbabilityTheory.cond] using (convex_closedBall _ _).set_average_mem isClosed_closedBall a.ne' b.ne (ae_restrict_of_forall_mem m s) i) C.closure) isClosed_closure
  refine ⟨?_, h, λ x m ↦ interior_subset ?_⟩
  · rintro _ ⟨P, _, a, b, rfl⟩
    exact (convex_convexHull _ _).closure.integral_mem isClosed_closure (a.ae_le (Filter.mem_of_superset support_mem_ae ((subset_convexHull _ _).trans subset_closure))) b
  · let h := interior_mono h m
    have y := (I C.closure).1 ⟨_, h⟩
    rw [← intrinsicClosure_eq_closure ℝ, affineSpan_intrinsicClosure, ← I C] at y
    exact C.interior_closure_eq_interior_of_nonempty_interior y ▸ h

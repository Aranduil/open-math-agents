import OMAStatements.S_mo_373219

open OMA.S_mo_373219 Complex

theorem OMA.solution : type_of% @OMA.S_mo_373219.main := by
  have hc : Continuous fun p : S => ‖p.val.1‖ := by fun_prop
  have hd : Continuous fun p : S => ‖p.val.2‖ := by fun_prop
  refine ⟨fun p => I • p.val, fun t p => ⟨exp (t * I) • p.val, by simpa using p.2⟩, 2 * Real.pi, by fun_prop,
    fun p h => by simpa [(smul_eq_zero.1 h).resolve_left I_ne_zero] using p.2, fun p => by simp [mul_re, mul_im]; ring,
    by fun_prop, fun p => Subtype.ext (by simp), fun s t p => Subtype.ext (by simp [add_mul, exp_add, mul_smul]),
    fun t p => (((hasDerivAt_id (t : ℂ)).mul_const I).cexp.comp_ofReal.smul_const p.val).congr_deriv (by simp [mul_comm, mul_smul]),
    by positivity, fun t p => Subtype.ext (by simp [add_mul, exp_add]), {p | ‖p.val.1‖ < ‖p.val.2‖},
    (isOpen_lt hc hd).measurableSet, fun t => Set.ext fun p => show ‖_‖ < _ ↔ _ by simp,
    fun μ _ => ⟨(isOpen_lt hc hd).measure_ne_zero μ ⟨⟨(0, 1), by simp⟩, show ‖_‖ < _ by simp⟩,
      fun h => (isOpen_lt hd hc).measure_ne_zero μ ⟨⟨(1, 0), by simp⟩, show ‖_‖ < _ by simp⟩ (MeasureTheory.measure_mono_null (fun _ => lt_asymm (α := ℝ)) h)⟩⟩

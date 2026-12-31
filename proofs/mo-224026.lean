import OMAStatements.S_mo_224026

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_224026.main := by
  classical
  intro Ω _ μ n A ev v i hv heigen hmass
  have hvi : Measurable (fun ω => v ω i) := hv.eval
  have hzero : MeasurableSet {ω : Ω | v ω i = 0} :=
    hvi (measurableSet_singleton (0 : ℂ))
  let s (a : ℂ) (ω : Ω) : ℂ := if v ω i = 0 then 1 else a * (v ω i)⁻¹
  let f (a : ℂ) (ω : Ω) : Fin n → ℂ := s a ω • v ω
  have hf (a : ℂ) : Measurable (f a) :=
    (Measurable.ite hzero measurable_const (measurable_const.mul hvi.inv)).smul hv
  have hfeigen (a : ℂ) (ha : a ≠ 0) (ω : Ω) :
      f a ω ≠ 0 ∧ (A ω).mulVec (f a ω) = ev ω • f a ω := by
    have hs : s a ω ≠ 0 := by
      by_cases h : v ω i = 0
      · simpa only [s, if_pos h] using (one_ne_zero : (1 : ℂ) ≠ 0)
      · simpa only [s, if_neg h] using mul_ne_zero ha (inv_ne_zero h)
    refine ⟨smul_ne_zero hs (heigen ω).1, ?_⟩
    change (A ω).mulVec (s a ω • v ω) = ev ω • (s a ω • v ω)
    rw [Matrix.mulVec_smul, (heigen ω).2, smul_comm (s a ω) (ev ω)]
  have hcoord (a : ℂ) (ω : Ω) : f a ω i = if v ω i = 0 then 0 else a := by
    by_cases h : v ω i = 0
    · simp [f, s, h, Pi.smul_apply]
    · simp [f, s, h, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ h]
  refine ⟨f 1, f 2, hf 1, hf 2, hfeigen 1 one_ne_zero, hfeigen 2 two_ne_zero, ?_⟩
  intro hlaw
  have hmass_eq := congrArg (fun m : Measure ℂ => m {(1 : ℂ)}) hlaw
  rw [Measure.map_apply (hf 1).eval (measurableSet_singleton _),
    Measure.map_apply (hf 2).eval (measurableSet_singleton _)] at hmass_eq
  have hpre₁ : (fun ω => f 1 ω i) ⁻¹' {(1 : ℂ)} = {ω | v ω i ≠ 0} := by
    ext ω
    by_cases h : v ω i = 0 <;> simp [hcoord, h]
  have hpre₂ : (fun ω => f 2 ω i) ⁻¹' {(1 : ℂ)} = ∅ := by
    ext ω
    by_cases h : v ω i = 0 <;> simp [hcoord, h]
  rw [hpre₁, hpre₂, measure_empty] at hmass_eq
  exact hmass hmass_eq

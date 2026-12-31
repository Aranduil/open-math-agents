import OMAStatements.S_mo_450169

open OMA.S_mo_450169
open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450169.main) := by
  intro h
  let μ : Measure ℝ := Measure.dirac 0
  let F : Filtration ℝ (inferInstance : MeasurableSpace ℝ) :=
    ⟨fun _ ↦ inferInstance, monotone_const, fun _ ↦ le_rfl⟩
  let P : ℝ → ℝ → Kernel ℝ ℝ := fun _ _ ↦ Kernel.id
  let Q : ℝ → Kernel ℝ ℝ := fun _ ↦ Kernel.id
  let A : ℝ → (BoundedContinuousFunction ℝ ℝ) → ℝ → ℝ := fun _ _ _ ↦ 0
  let B : (BoundedContinuousFunction ℝ ℝ) → ℝ → ℝ := fun _ _ ↦ 0
  have hP : IsTransitionFamily P := by
    refine ⟨fun _ _ _ ↦ inferInstance, fun _ ↦ rfl, fun _ _ _ _ _ ↦ ?_⟩
    simp [P]
  have hQ : IsTransitionFamily (fun s t ↦ Q (t - s)) := hP
  have hgenP : HasGenerator P A := by
    intro t _ f _ x
    have hEq : (fun h : ℝ ↦ ((∫ y, f y ∂(P t (t + h) x)) - f x) / h) = fun _ ↦ (0 : ℝ) := by
      funext h
      simp [P, Kernel.id_apply, integral_dirac]
    rw [hEq]
    exact tendsto_const_nhds
  have hgenQ : HasGenerator (fun s t ↦ Q (t - s)) (fun _ ↦ B) := hgenP
  have hcond : ∀ s t, 0 ≤ s → s ≤ t → ∀ f : BoundedContinuousFunction ℝ ℝ,
      μ[fun _ : ℝ ↦ f 0 | F s] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂(P s t 0) := by
    intro s t _ _ f
    simp only [F, P, Kernel.id_apply, integral_dirac, condExp_const le_rfl]
    exact ae_of_all _ fun _ ↦ rfl
  have hinv : ∀ t, 0 ≤ t → (Q t).Invariant (Measure.dirac (1 : ℝ)) := by
    intro _ _
    simp [Q, Kernel.Invariant]
  have hres := h μ F (fun _ _ ↦ 0) P Q A B 1 hP hQ
    (fun _ ↦ measurable_const)
    (ae_of_all _ fun _ ↦ continuous_const)
    hcond hgenP hgenQ
    (fun _ _ _ ↦ tendsto_const_nhds)
    hinv
  have hlim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa [μ] using hres
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  exact zero_ne_one h01

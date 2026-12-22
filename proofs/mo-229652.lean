import OMAStatements.S_mo_229652

open OMA.S_mo_229652

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229652.main) := by
  intro h
  have hcomm : ∀ a b : ℂ →L[ℂ] ℂ, a * b = b * a := by
    intro a b
    ext
    change a (b 1) = b (a 1)
    have ha : a (b 1) = b 1 * a 1 := by
      simpa [smul_eq_mul] using a.map_smul (b 1) (1 : ℂ)
    have hb : b (a 1) = a 1 * b 1 := by
      simpa [smul_eq_mul] using b.map_smul (a 1) (1 : ℂ)
    rw [ha, hb, mul_comm]
  let M : VonNeumannAlgebra ℂ :=
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := by
        ext x
        simp only [StarSubalgebra.coe_top, Set.mem_centralizer_iff, Set.mem_univ, true_implies]
        exact ⟨fun _ => trivial, fun _ y _ => hcomm y x⟩ }
  have h0 := h ℂ M 1 (-1) 1 1 0
  have hp : IsSupport M 1 1 := by
    refine ⟨one_mem M, IsStarProjection.one _, rfl, ?_⟩
    intro q _ _ hq1
    ext
    simpa using hq1
  have hq : IsSupport M (-1) 1 := by
    refine ⟨one_mem M, IsStarProjection.one _, rfl, ?_⟩
    intro q _ _ hq1
    ext
    have hq1' : q 1 = 1 := by
      have := congrArg Neg.neg hq1
      simpa using this
    simpa using hq1'
  have hr : IsSupport M ((1 : ℂ) + (-1)) 0 := by
    refine ⟨zero_mem M, IsStarProjection.zero _, by simp, ?_⟩
    intro q _ _ _
    simp
  have hres := h0 hp hq hr
  have h10 : (0 : ℂ →L[ℂ] ℂ) = 1 := by simpa using hres.1
  have h10' : (0 : ℂ) = 1 := by
    have := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h10
    simpa using this
  exact zero_ne_one h10'

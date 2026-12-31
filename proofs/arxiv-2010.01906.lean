import OMAStatements.S_arxiv_2010_01906

namespace OMA.Aux

theorem cent_iff {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (B : L) (D : Module.End K M) (T : Module.End K W)
    (h : ∀ x : L, e ⁅B, x⁆ = (D (e x).1, T (e x).2)) :
    OMA.S_arxiv_2010_01906.centralizerInLevi e B ↔ IsUnit T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hc w hw
    have := hc (e.symm (0, w)) (by
      apply e.injective
      rw [h]; simp [hw])
    simpa using this
  · intro hk x hx
    apply hk
    have := h x
    rw [hx, map_zero] at this
    exact (congrArg Prod.snd this).symm

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N h1 h2 hc hn
  refine ⟨OMA.Aux.cent_iff e A D _ h1, ?_, (OMA.Aux.cent_iff e Ass Dss S h2).symm⟩
  constructor
  · intro hu
    have h' : IsUnit ((S + N) + (-N)) :=
      hn.neg.isUnit_add_left_of_commute hu ((hc.add_right (Commute.refl N)).neg_left)
    simpa using h'
  · intro hu
    exact hn.isUnit_add_left_of_commute hu hc

import OMAReductions.R_mo_78026_R3
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
namespace SR
namespace zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
end zex
end SR
end
section
namespace SR
namespace SphericalStart
open Set Manifold
open scoped ContDiff Topology InnerProductSpace
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
public abbrev Hyperplane (v:Space):=(ℝ ∙ v)ᗮ
public def lift (v:Space) (w:Hyperplane v):Space:=stereoInvFunAux v w
lemma zZu (v:Space):ContDiff ℝ ∞ (lift v):=
  contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff
lemma zZt {v:Space} (hv:‖v‖ =1) (w:Hyperplane v):
    ‖lift v w‖ =1:=by
  exact mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.property)
lemma ZC6 {v:Space} (hv:‖v‖ =1) (w:Hyperplane v):
    inner ℝ v (lift v w) < 1:=by
  apply (inner_lt_one_iff_real_of_norm_eq_one hv (zZt hv w)).mpr
  exact (Subtype.coe_ne_coe.mpr (stereoInvFun_ne_north_pole hv w)).symm
lemma ZC5 {v:Space} (hv:‖v‖ =1) (w:Hyperplane v):
    Function.Injective (fderiv ℝ (lift v) w):=by
  let U:Set Space:={x | inner ℝ v x≠ 1}
  have hU:IsOpen U:=isOpen_ne_fun (innerSL ℝ v).continuous continuous_const
  have hw:lift v w∈ U:=ne_of_lt (ZC6 hv w)
  have hd:DifferentiableAt ℝ (stereoToFun v) (lift v w):=by
    exact ((contDiffOn_stereoToFun (v:=v) (n:=(1:ℕ∞ω))).contDiffAt
      (hU.mem_nhds hw)).differentiableAt (by simp)
  have hl:=(zZu v).differentiable (by simp) w
  have he:stereoToFun v ∘ lift v=id:=by
    funext z
    exact stereo_right_inv hv z
  have hchain:(fderiv ℝ (stereoToFun v) (lift v w)).comp
      (fderiv ℝ (lift v) w)=ContinuousLinearMap.id ℝ (Hyperplane v):=by
    rw [← fderiv_comp w hd hl,he,fderiv_id]
  intro a b hab
  have hab':=congrArg (fderiv ℝ (stereoToFun v) (lift v w)) hab
  change ((fderiv ℝ (stereoToFun v) (lift v w)).comp
    (fderiv ℝ (lift v) w)) a=((fderiv ℝ (stereoToFun v) (lift v w)).comp
    (fderiv ℝ (lift v) w)) b at hab'
  simpa only [hchain,ContinuousLinearMap.id_apply] using hab'
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M]
omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M] in
lemma ZSt {v:Space} (hv:‖v‖ =1)
    {F:M→ Hyperplane v}
    (hF:ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Hyperplane v) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Hyperplane v) F p)):
    ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) ∞ (lift v ∘ F)∧
      (∀ p,‖lift v (F p)‖ =1)∧
      ∀ p,Function.Injective
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) (lift v ∘ F) p):=by
  have hl:=(zZu v).contMDiff
  refine ⟨hl.comp hF,fun p=>zZt hv (F p),?_⟩
  intro p
  rw [mfderiv_comp p (hl.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv]
  exact (ZC5 hv (F p)).comp (hI p)
public def ZUS {v:Space} (hv:v≠ 0):
    zgD ≃ₗᵢ[ℝ] Hyperplane v:=by
  letI:Fact (Module.finrank ℝ Space=3 + 1):=⟨by simp [Space]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton 3 hv).repr.symm
omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M] in
lemma spherical_immersion_of_three_space_immersion {v:Space} (hv:‖v‖ =1)
    {F:M→ zgD}
    (hF:ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,zgD) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,zgD) F p)):
    ∃ G:M→ Space,
      ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) ∞ G∧
      (∀ p,‖G p‖ =1)∧
      ∀ p,Function.Injective
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Space) G p):=by
  have hv0:v≠ 0:=by
    intro he
    rw [he,norm_zero] at hv
    norm_num at hv
  let e:=ZUS hv0
  have he:ContDiff ℝ ∞ e:=e.toContinuousLinearEquiv.contDiff
  have hi: ∀ p,Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,Hyperplane v) (e ∘ F) p):=by
    intro p
    rw [mfderiv_comp p (he.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv]
    let D:EuclideanSpace ℝ (Fin 2)→L[ℝ] zgD:=
      mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ,zgD) F p
    change Function.Injective ((fderiv ℝ e (F p)).comp D)
    have hde:fderiv ℝ e (F p)=e.toContinuousLinearEquiv.toContinuousLinearMap:=
      e.toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [hde]
    exact e.injective.comp (hI p)
  exact ⟨lift v ∘ (e ∘ F),
    ZSt hv (he.contMDiff.comp hF) hi⟩
end SphericalStart
end SR
end
end OAI

end

section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)

theorem OMA.solution : OMA.R_mo_78026_R3.H2 := by
  intro M _ _ _ _ _ _
  rintro ⟨f, hf, hi⟩
  let v : Space := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  exact OAI.SR.SphericalStart.spherical_immersion_of_three_space_immersion hv hf hi

end

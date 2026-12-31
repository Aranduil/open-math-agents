import OMAReductions.R_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H4_R1

-- Credit: @GusEllerm
-- Adapted from OpenAI math (https://github.com/openai/math),
-- commit 0364b3e06d1c3b91010358658966a9ae79491f15,
-- file lean/OAI/NumberTheory/Transcendence/Curves/Connectivity.lean,
-- Copyright OpenAI, licensed under the Apache License, Version 2.0
-- (http://www.apache.org/licenses/LICENSE-2.0).

noncomputable section

namespace OMA.P_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H4_R1_H1

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

private lemma twice (A B : Type) {C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι : k →+* ℂ} (y : Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm

private lemma exists_projection_through [SmoothCurve k A] (ι : k →+* ℂ)
    (S : Finset (Sol ι A)) :
    ∃ P : Projection k A, ∀ x ∈ S, ∃ y : Sol ι P.B, y.restrict A = x := by
  obtain ⟨T, hT⟩ := Projection.Pair.exists_through ι S
  refine ⟨T.P, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hT x hx
  exact ⟨y.restrict T.P.B, twice ..⟩

private theorem curveCoord_proof : CurveCoord where
  coordinate {k A} _ _ _ _ {ι} x := by
    obtain ⟨P, hP⟩ := exists_projection_through ι {x}
    obtain ⟨y, rfl⟩ := hP x (Finset.mem_singleton_self x)
    have : Algebra.Etale A P.B := .of_isLocalizationAway P.s
    have h : HolIsoAt P.z (y.restrict A) := by
      rw [← (Sol.holIsoAt_restrict A y).comp_iff,
        show _ ∘ Sol.restrict A = P.B.z from funext (P.z_restrict)]
      exact P.B.holIsoAt_z ..
    obtain ⟨e, hx, he⟩ := h.exists_chart
    exact ⟨e, hx, P.t, fun z _ => congrFun he z⟩

theorem curveTopo_proof : CurveTopo := by
  have : CurveCoord := curveCoord_proof
  exact
    { chart := fun x => (CurveCoord.curve).charts x
      loc := fun A _ _ _ _ ι => by
        have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
        exact CManifold.lpc _
      finite := fun {_ A} _ _ _ _ {ι _} _ f hf hfin => by
        have h : PureDim (Sol ι A) 1 := isAnalyticCurve_iff.mp CurveCoord.curve
        have := h.cManifold
        exact paths_removal (fun x => by rw [(h x).cdim_eq]; decide) f hf.isInducing hfin.countable }

end OMA.P_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_RiemannZetaValues_irrational_eleven_R2_H2_R1_H1_R1_H4_R1_H1.curveTopo_proof

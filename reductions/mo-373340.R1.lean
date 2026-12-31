import OMAStatements.S_mo_373340
import Mathlib

/-!
A smooth surface-bundle projection has a smooth local section through every
point of its total space, so its derivative is everywhere surjective.
A compact submersion over the first base therefore suffices if every smooth
surjection from its total space to the second base has a critical point.
-/

namespace OMA.R_mo_373340_R1

open OMA.S_mo_373340 Set
open scoped ContDiff Manifold Topology

private theorem bundle_projection {b : Bool} {B : SmoothManifold 4 false}
    {E : SmoothManifold 6 b} {p : E → B} (hp : IsSmoothSurfaceBundle B E p) :
    ContMDiff (smoothModel 6 b) (smoothModel 4 false) ∞ p ∧
    ∀ z, Function.Surjective (mfderiv (smoothModel 6 b) (smoothModel 4 false) p z) := by
  obtain ⟨_, F, hF⟩ := hp
  have hlocal (z : E) : ContMDiffAt (smoothModel 6 b) (smoothModel 4 false) ∞ p z ∧
      Function.Surjective (mfderiv (smoothModel 6 b) (smoothModel 4 false) p z) := by
    obtain ⟨e, hbase, hforward, hback⟩ := hF (p z)
    have hz : z ∈ e.source := e.mem_source.mpr hbase
    have hq := hforward.contMDiffAt (e.open_source.mem_nhds hz)
    have hps : ContMDiffAt (smoothModel 6 b) (smoothModel 4 false) ∞ p z := by
      exact hq.fst.congr_of_eventuallyEq (e.coe_fst_eventuallyEq_proj hz).symm
    let c : F := (e z).2
    let j : B → B × F := fun y => (y, c)
    let s : B → E := e.toOpenPartialHomeomorph.symm ∘ j
    have hs0 : s (p z) = z := e.symm_apply_mk_proj hz
    have htarget : j (p z) ∈ e.target := e.mem_target.mpr hbase
    have hj : ContMDiffAt (smoothModel 4 false)
        ((smoothModel 4 false).prod (smoothModel 2 b)) ∞ j (p z) :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hs : ContMDiffAt (smoothModel 4 false) (smoothModel 6 b) ∞ s (p z) :=
      (hback.contMDiffAt (e.toOpenPartialHomeomorph.open_target.mem_nhds htarget)).comp _ hj
    have heq : p ∘ s =ᶠ[𝓝 (p z)] id := by
      filter_upwards [e.open_baseSet.mem_nhds hbase] with y hy
      exact e.proj_symm_apply' hy
    refine ⟨hps, fun v => ⟨mfderiv (smoothModel 4 false) (smoothModel 6 b) s (p z) v, ?_⟩⟩
    have hcomp := mfderiv_comp_apply_of_eq (I := smoothModel 4 false) (I' := smoothModel 6 b)
      (I'' := smoothModel 4 false) (hg := hps.mdifferentiableAt (by simp))
      (hf := hs.mdifferentiableAt (by simp)) (hy := hs0) (v := v)
    have hid := heq.mfderiv_eq (I := smoothModel 4 false) (I' := smoothModel 4 false)
    rw [hid, mfderiv_id] at hcomp
    exact hcomp.symm
  exact ⟨fun z => (hlocal z).1, fun z => (hlocal z).2⟩

/-- Find homeomorphic closed simply connected bases and a compact smooth
six-manifold admitting a submersion onto the first base. Require that every
smooth surjection from that six-manifold to the second base have a point
where its derivative is nonsurjective. -/
def H1 : Prop :=
  ∃ (B₁ B₂ : SmoothManifold 4 false),
    CompactSpace B₁ ∧ CompactSpace B₂ ∧ SimplyConnectedSpace B₁ ∧ SimplyConnectedSpace B₂ ∧
    Nonempty (B₁ ≃ₜ B₂) ∧
    ∃ (E : SmoothManifold 6 false) (p : E → B₁),
      CompactSpace E ∧ Function.Surjective p ∧
      ContMDiff (smoothModel 6 false) (smoothModel 4 false) ∞ p ∧
      (∀ z, Function.Surjective (mfderiv (smoothModel 6 false) (smoothModel 4 false) p z)) ∧
      ∀ q : E → B₂, Function.Surjective q →
        ContMDiff (smoothModel 6 false) (smoothModel 4 false) ∞ q →
        ∃ z, ¬ Function.Surjective (mfderiv (smoothModel 6 false) (smoothModel 4 false) q z)

/-- The compact, boundaryless case of Ehresmann's fibration theorem in the
bundled smooth models used for the total space and the base. -/
def H2 : Prop :=
  ∀ (B : SmoothManifold 4 false) (E : SmoothManifold 6 false), CompactSpace E →
    ∀ p : E → B, Function.Surjective p →
      ContMDiff (smoothModel 6 false) (smoothModel 4 false) ∞ p →
      (∀ z, Function.Surjective (mfderiv (smoothModel 6 false) (smoothModel 4 false) p z)) →
      IsSmoothSurfaceBundle B E p

theorem main : H1 → H2 → type_of% @OMA.S_mo_373340.main := by
  intro hcrit hbundle
  obtain ⟨B₁, B₂, hC₁, hC₂, hS₁, hS₂, hhome, E, p, hE, hp, hps, hpd, h⟩ := hcrit
  refine ⟨B₁, B₂, hC₁, hC₂, hS₁, hS₂, hhome, false, E, p,
    hbundle B₁ E hE p hp hps hpd, ?_⟩
  intro b' E' q hq ⟨e⟩
  obtain ⟨hqs, hqd⟩ := bundle_projection hq
  obtain ⟨z, hz⟩ := h (q ∘ e) (hq.1.comp e.surjective) (hqs.comp e.contMDiff)
  apply hz
  rw [mfderiv_comp _ (hqs.contMDiffAt.mdifferentiableAt (by simp))
    (e.contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hqd _).comp (e.mfderivToContinuousLinearEquiv (by simp) z).surjective

end OMA.R_mo_373340_R1

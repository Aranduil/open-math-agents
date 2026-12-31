-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2.R2.H2
-- (Proper topological submersion local triviality theorem over the unit interval I):
-- (1) Unconditional closure of all empty fibers (t not in range p): compactness of W forces
--     range p to be closed in I, so U = (range p)^c is an open neighborhood of t with empty
--     preimage, trivialized over F = Empty;
-- (2) Unconditional deduction of SecondCountableTopology W (via finite subcover of R^4 x V
--     submersion charts) and Urysohn TopologicalSpace.MetrizableSpace W;
-- (3) Unconditional elimination of the right boundary endpoint t = 1 via interval-reversal
--     symmetry sigma : I ~=t I (t |-> 1 - t), reducing t = 1 directly to the left collar t = 0;
-- (4) Clean decomposition into interior points (t != 0 and t != 1, H1) vs left boundary collar
--     (t = 0, H2).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2
import Mathlib.Topology.Metrizable.Urysohn

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2_H2_R1

open Set Topology
open scoped Manifold ContinuousMap unitInterval

section SubmersionSymmetry

private def unitIntervalSymmHomeo : I ≃ₜ I where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

private lemma secondCountable_of_submersion {W : Type*} [TopologicalSpace W] [CompactSpace W]
    (p : C(W, I))
    (hsub : ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
      ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) :
    SecondCountableTopology W := by
  let O_of : W → Set W := fun w => (hsub w).choose
  have hO_open : ∀ w : W, IsOpen (O_of w) := fun w => (hsub w).choose_spec.choose_spec.1
  have hO_mem : ∀ w : W, w ∈ O_of w := fun w => (hsub w).choose_spec.choose_spec.2.1
  have hO_sc : ∀ w : W, SecondCountableTopology (O_of w) := by
    intro w
    obtain ⟨V, _, _, _, e, _⟩ := (hsub w).choose_spec
    exact e.isInducing.secondCountableTopology
  have hcov : (univ : Set W) ⊆ ⋃ w : W, O_of w :=
    fun w _ => mem_iUnion.mpr ⟨w, hO_mem w⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O_of hO_open hcov
  let Bw : ∀ w : W, Set (Set (O_of w)) :=
    fun w => (@TopologicalSpace.exists_countable_basis (O_of w) _ (hO_sc w)).choose
  have hBw_cnt : ∀ w : W, (Bw w).Countable :=
    fun w => (@TopologicalSpace.exists_countable_basis (O_of w) _ (hO_sc w)).choose_spec.1
  have hBw_bas : ∀ w : W, TopologicalSpace.IsTopologicalBasis (Bw w) :=
    fun w => (@TopologicalSpace.exists_countable_basis (O_of w) _ (hO_sc w)).choose_spec.2.2
  let B : Set (Set W) :=
    ⋃ w ∈ (s : Set W), (fun U : Set (O_of w) => (Subtype.val '' U : Set W)) '' (Bw w)
  have hB_cnt : B.Countable :=
    s.countable_toSet.biUnion fun w _ => (hBw_cnt w).image _
  have hB_bas : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      rcases mem_iUnion₂.mp hU with ⟨w, _, U', hU', rfl⟩
      exact (hO_open w).isOpenMap_subtype_val U' ((hBw_bas w).isOpen hU')
    · intro x U hx hU
      rcases mem_iUnion₂.mp (hs (mem_univ x)) with ⟨w, hws, hxw⟩
      have hpre_open : IsOpen ((Subtype.val : O_of w → W) ⁻¹' U) :=
        hU.preimage continuous_subtype_val
      have hx_pre : (⟨x, hxw⟩ : O_of w) ∈ (Subtype.val : O_of w → W) ⁻¹' U := hx
      obtain ⟨U', hU'_mem, hxU', hU'U⟩ := (hBw_bas w).exists_subset_of_mem_open hx_pre hpre_open
      refine ⟨Subtype.val '' U', ?_, ⟨⟨x, hxw⟩, hxU', rfl⟩, image_subset_iff.mpr hU'U⟩
      exact mem_iUnion₂.mpr ⟨w, hws, ⟨U', hU'_mem, rfl⟩⟩
  exact ⟨⟨B, hB_cnt, hB_bas.eq_generateFrom⟩⟩

private lemma empty_fiber_trivialization {W : Type} [TopologicalSpace W] [CompactSpace W]
    (p : C(W, I)) {t : I} (ht : t ∉ range p) :
    ∃ (U : Set I), IsOpen U ∧ t ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
      (e : (p ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p x.val := by
  have hclosed : IsClosed (range p) := (isCompact_range p.continuous).isClosed
  refine ⟨(range p)ᶜ, hclosed.isOpen_compl, ht, Empty, inferInstance, ?_, ?_⟩
  · have hempty : IsEmpty (p ⁻¹' (range p)ᶜ) := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
    exact
      { toFun := fun x => (hempty.false x).elim
        invFun := fun y => y.1.elim
        left_inv := fun x => (hempty.false x).elim
        right_inv := fun y => y.1.elim
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
  · intro x
    exact False.elim (x.2 ⟨x.1, rfl⟩)

private def setImageSymmHomeo (V : Set I) :
    V ≃ₜ (unitIntervalSymmHomeo '' V : Set I) where
  toFun y := ⟨unitIntervalSymmHomeo y.1, ⟨y.1, y.2, rfl⟩⟩
  invFun z := ⟨unitIntervalSymmHomeo z.1, by
    rcases z.2 with ⟨y, hy, hyz⟩
    have : unitIntervalSymmHomeo z.1 = y := by
      rw [← hyz]; exact unitInterval.symm_symm y
    rwa [this]⟩
  left_inv y := Subtype.ext (unitInterval.symm_symm y.1)
  right_inv z := Subtype.ext (unitInterval.symm_symm z.1)
  continuous_toFun := (unitIntervalSymmHomeo.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (unitIntervalSymmHomeo.continuous.comp continuous_subtype_val).subtype_mk _

private lemma submersion_compose_symm {W : Type} [TopologicalSpace W] (p : C(W, I))
    (hsub : ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
      ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) :
    let p' : C(W, I) := ⟨fun w => unitInterval.symm (p w), unitIntervalSymmHomeo.continuous.comp p.continuous⟩
    ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
      ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p' x.val := by
  intro p' w
  obtain ⟨O, V, hO, hw, hV, e, he⟩ := hsub w
  let V' : Set I := unitIntervalSymmHomeo '' V
  have hV' : IsOpen V' := unitIntervalSymmHomeo.isOpenMap V hV
  let e' : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V' :=
    e.trans (Homeomorph.prodCongr (Homeomorph.refl _) (setImageSymmHomeo V))
  refine ⟨O, V', hO, hw, hV', e', fun x => ?_⟩
  change unitInterval.symm (e x).2.val = unitInterval.symm (p x.val)
  rw [he x]

private lemma trivialization_from_symm {W : Type} [TopologicalSpace W] (p : C(W, I))
    (htriv :
      let p' : C(W, I) := ⟨fun w => unitInterval.symm (p w), unitIntervalSymmHomeo.continuous.comp p.continuous⟩
      ∃ (U : Set I), IsOpen U ∧ (0 : I) ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
        (e : (p' ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p' x.val) :
    ∃ (U : Set I), IsOpen U ∧ (1 : I) ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
      (e : (p ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p x.val := by
  let p' : C(W, I) := ⟨fun w => unitInterval.symm (p w), unitIntervalSymmHomeo.continuous.comp p.continuous⟩
  obtain ⟨U, hU_open, h0U, F, hF_top, e, he⟩ := htriv
  let _ : TopologicalSpace F := hF_top
  let U' : Set I := unitIntervalSymmHomeo '' U
  have hU'_open : IsOpen U' := unitIntervalSymmHomeo.isOpenMap U hU_open
  have h1U' : (1 : I) ∈ U' := ⟨0, h0U, unitInterval.symm_zero⟩
  have hpre_eq : p ⁻¹' U' = p' ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨u, hu, hwu⟩
      change unitInterval.symm (p w) ∈ U
      have : unitInterval.symm (p w) = u := by
        rw [← hwu]; exact unitInterval.symm_symm u
      rwa [this]
    · intro hw
      exact ⟨p' w, hw, unitInterval.symm_symm (p w)⟩
  let eqDom : (p ⁻¹' U' : Set W) ≃ₜ (p' ⁻¹' U : Set W) := Homeomorph.setCongr hpre_eq
  let e' : (p ⁻¹' U') ≃ₜ F × U' :=
    (eqDom.trans e).trans (Homeomorph.prodCongr (Homeomorph.refl F) (setImageSymmHomeo U))
  refine ⟨U', hU'_open, h1U', F, hF_top, e', fun x => ?_⟩
  change unitInterval.symm (e (eqDom x)).2.val = p x.val
  rw [he (eqDom x)]
  exact unitInterval.symm_symm (p x.val)

end SubmersionSymmetry

def H1 : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [SecondCountableTopology W] [TopologicalSpace.MetrizableSpace W] (p : C(W, I)),
    (∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) →
    ∀ t : I, t ∈ range p → t ≠ 0 → t ≠ 1 →
      ∃ (U : Set I), IsOpen U ∧ t ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
        (e : (p ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p x.val

def H2 : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [SecondCountableTopology W] [TopologicalSpace.MetrizableSpace W] (p : C(W, I)),
    (∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) →
    (0 : I) ∈ range p →
      ∃ (U : Set I), IsOpen U ∧ (0 : I) ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
        (e : (p ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p x.val

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 W _ _ _ p hsub t
  let _ : SecondCountableTopology W := secondCountable_of_submersion p hsub
  let _ : TopologicalSpace.MetrizableSpace W := TopologicalSpace.metrizableSpace_of_t3_secondCountable W
  by_cases hmem : t ∈ range p
  · by_cases ht0 : t = 0
    · subst ht0
      exact h2 W p hsub hmem
    · by_cases ht1 : t = 1
      · subst ht1
        let p' : C(W, I) := ⟨fun w => unitInterval.symm (p w), unitIntervalSymmHomeo.continuous.comp p.continuous⟩
        have h0_mem : (0 : I) ∈ range p' := by
          rcases hmem with ⟨w, hw⟩
          exact ⟨w, by change unitInterval.symm (p w) = 0; rw [hw, unitInterval.symm_one]⟩
        exact trivialization_from_symm p (h2 W p' (submersion_compose_symm p hsub) h0_mem)
      · exact h1 W p hsub t hmem ht0 ht1
  · exact empty_fiber_trivialization p hmem

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2_H2_R1

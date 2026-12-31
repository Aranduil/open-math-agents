import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Standalone proof of `OMA...H2_R1_H3_R1.H2` (Subordinate relative-derived subdivision of a
locally finite simplicial complex in `ℝ^7` with simplices of cardinality ≤ 4).

Bundled and adapted from `liao9yuan/differential-geometry-mathdb`
(commit `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, branch `mathdb-poincare-v0.1.3`),
licensed under the Apache License, Version 2.0.
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Modifications: bundled the `RelativeDerived`, `Mesh`, `GeneratedSubcomplex`, and
`SubdivisionSubordinateToCover` (`Depth` section) modules into a single self-contained
Mathlib-only file and proved `OMA.solution`.
-/


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Polytope ====
section Mod_Polytope
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsHPolytope (C : Set E) : Prop :=
  IsCompact C ∧ ∃ (ι : Type) (_ : Finite ι) (l : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ),
    C = {x | ∀ i, l i x ≤ c i}

namespace IsHPolytope

variable {C D : Set E}

theorem isCompact (hC : IsHPolytope C) : IsCompact C := hC.1

theorem isClosed (hC : IsHPolytope C) : IsClosed C := hC.1.isClosed

theorem convex (hC : IsHPolytope C) : Convex ℝ C := by
  obtain ⟨_, ι, _, l, c, rfl⟩ := hC
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul]
  change a * l i x + b * l i y ≤ c i
  calc
    a * l i x + b * l i y ≤ a * c i + b * c i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = c i := by rw [← add_mul, hab, one_mul]

theorem univ_of_subsingleton [Subsingleton E] : IsHPolytope (univ : Set E) :=
  ⟨isCompact_univ, Empty, inferInstance, fun i => i.elim, fun i => i.elim, by
    ext x
    simp⟩

theorem inter (hC : IsHPolytope C) (hD : IsHPolytope D) : IsHPolytope (C ∩ D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  refine ⟨hCc.inter_right hDc.isClosed, ι ⊕ κ, inferInstance, Sum.elim l m, Sum.elim c d, ?_⟩
  ext x
  simp [Sum.forall]

theorem inter_preimage [FiniteDimensional ℝ E] (hC : IsHPolytope C) {D : Set F}
    (hD : IsHPolytope D) (A : E →ᵃ[ℝ] F) : IsHPolytope (C ∩ A ⁻¹' D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  have hA : ∀ y, A y = A.linear y + A 0 := fun y => by simpa using A.map_vadd 0 y
  refine ⟨hCc.inter_right (hDc.isClosed.preimage A.continuous_of_finiteDimensional),
    ι ⊕ κ, inferInstance, Sum.elim l fun j => (m j).comp A.linear,
    Sum.elim c fun j => d j - m j (A 0), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [hA x, map_add]
  constructor <;> intro h <;> linarith

theorem image_affineEquiv [FiniteDimensional ℝ E] (hC : IsHPolytope C) (T : E ≃ᵃ[ℝ] F) :
    IsHPolytope (T '' C) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  have := hι
  have hT : Continuous T := by simpa using T.toAffineMap.continuous_of_finiteDimensional
  have hS : ∀ y, T.symm y = T.symm.linear y + T.symm 0 := fun y => by
    simpa using T.symm.map_vadd 0 y
  refine ⟨hCc.image hT, ι, inferInstance, fun i => (l i).comp (T.symm.linear : F →ₗ[ℝ] E),
    fun i => c i - l i (T.symm 0), ?_⟩
  ext y
  simp only [mem_image, mem_ofPred_eq, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hx' := hx i
    have h1 : T.symm.linear (T x) = x - T.symm 0 := by
      have h := hS (T x)
      rw [T.symm_apply_apply] at h
      exact eq_sub_of_add_eq h.symm
    rw [h1, map_sub]
    linarith
  · intro hy
    refine ⟨T.symm y, fun i => ?_, T.apply_symm_apply y⟩
    have h := hy i
    rw [hS y, map_add]
    linarith

end IsHPolytope

theorem exists_isHPolytope_subset_mem_nhds [FiniteDimensional ℝ E] {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) : ∃ C : Set E, IsHPolytope C ∧ C ⊆ U ∧ C ∈ 𝓝 x := by
  let L := (Module.finBasis ℝ E).equivFunL
  have hpre : L.symm ⁻¹' U ∈ 𝓝 (L x) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨L ⁻¹' Metric.closedBall (L x) (r / 2), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← L.image_symm_eq_preimage]
    exact (isCompact_closedBall _ _).image L.symm.continuous
  · let Lℓ : E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := L.toLinearEquiv
    refine ⟨Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E), inferInstance,
      Sum.elim (fun i => (LinearMap.proj i).comp Lℓ) (fun i => -((LinearMap.proj i).comp Lℓ)),
      Sum.elim (fun i => L x i + r / 2) (fun i => r / 2 - L x i), ?_⟩
    ext y
    simp only [mem_preimage, Metric.mem_closedBall, mem_ofPred_eq, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.neg_apply, Lℓ,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [dist_pi_le_iff (by positivity)]
    simp only [Real.dist_eq, abs_le]
    constructor
    · intro h
      exact ⟨fun i => by linarith [(h i).2], fun i => by linarith [(h i).1]⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨by linarith [h2 i], by linarith [h1 i]⟩
  · intro y hy
    have hy' : L y ∈ Metric.ball (L x) r := Metric.closedBall_subset_ball (by linarith) hy
    simpa using hball hy'
  · exact L.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (by positivity))

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Polytope


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Polyhedra ====
section Mod_Polyhedra
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPolyhedron (P : Set E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set E), (∀ i, IsHPolytope (C i)) ∧ P = ⋃ i, C i

theorem IsHPolytope.isPolyhedron {C : Set E} (hC : IsHPolytope C) : IsPolyhedron C :=
  ⟨Unit, inferInstance, fun _ => C, fun _ => hC, (iUnion_const C).symm⟩

namespace IsPolyhedron

variable {P Q : Set E}

theorem isCompact (hP : IsPolyhedron P) : IsCompact P := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  exact isCompact_iUnion fun i => (hC i).isCompact

theorem isClosed (hP : IsPolyhedron P) : IsClosed P := hP.isCompact.isClosed

theorem empty : IsPolyhedron (∅ : Set E) :=
  ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, by simp⟩

theorem union (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∪ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim C D, fun i => ?_, ?_⟩
  · cases i <;> simp [hC, hD]
  · rw [iUnion_sum]
    simp

theorem iUnion {ι : Type*} [Finite ι] {P : ι → Set E} (hP : ∀ i, IsPolyhedron (P i)) :
    IsPolyhedron (⋃ i, P i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose κ hκ C hC hP using hP
  have : ∀ i, Finite (κ i) := hκ
  refine ⟨Σ k : Fin n, κ (e.symm k), inferInstance, fun p => C (e.symm p.1) p.2,
    fun p => hC _ _, ?_⟩
  rw [iUnion_sigma]
  simp_rw [← hP]
  exact (e.symm.surjective.iUnion_comp P).symm

theorem finsetBiUnion {ι : Type*} (t : Finset ι) {P : ι → Set E} (hP : ∀ i, IsPolyhedron (P i)) :
    IsPolyhedron (⋃ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsPolyhedron.empty
  | insert j t hj ih =>
    rw [Finset.set_biUnion_insert]
    exact (hP j).union ih

theorem inter (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∩ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ D p.2, fun p => (hC p.1).inter (hD p.2), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

theorem image_affineEquiv [FiniteDimensional ℝ E] (hP : IsPolyhedron P) (T : E ≃ᵃ[ℝ] F) :
    IsPolyhedron (T '' P) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  exact ⟨ι, inferInstance, fun i => T '' C i, fun i => (hC i).image_affineEquiv T, image_iUnion⟩

theorem inter_preimage [FiniteDimensional ℝ E] (hP : IsPolyhedron P) {Q : Set F}
    (hQ : IsPolyhedron Q) (A : E →ᵃ[ℝ] F) : IsPolyhedron (P ∩ A ⁻¹' Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ A ⁻¹' D p.2,
    fun p => (hC p.1).inter_preimage (hD p.2) A, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_preimage, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

end IsPolyhedron

theorem mem_convexHull_image_affineBasis_iff {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E)
    (S : Finset ι) {x : E} :
    x ∈ convexHull ℝ (b '' (S : Set ι)) ↔
      (∀ i, 0 ≤ b.coord i x) ∧ ∀ i, i ∉ S → b.coord i x = 0 := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hx
    rw [← Finset.coe_image, Finset.mem_convexHull] at hx
    obtain ⟨w, hw₀, hw₁, rfl⟩ := hx
    have hinj : Function.Injective b := b.ind.injective
    have hsum : ∑ i ∈ S, (w ∘ b) i = 1 := by
      rw [← hw₁, Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    have hcm : (S.image b).centerMass w id = S.affineCombination ℝ b (w ∘ b) := by
      rw [Finset.centerMass_eq_of_sum_1 (S.image b) id hw₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum,
        Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    rw [hcm]
    refine ⟨fun i => ?_, fun i hi => b.coord_apply_combination_of_notMem hi hsum⟩
    by_cases hi : i ∈ S
    · rw [b.coord_apply_combination_of_mem hi hsum]
      exact hw₀ _ (Finset.mem_image_of_mem b hi)
    · rw [b.coord_apply_combination_of_notMem hi hsum]
  · rintro ⟨h0, hS⟩
    have hsum : ∑ i ∈ S, b.coord i x = 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hS i hi
    have hind : (S : Set ι).indicator (fun i => b.coord i x) = fun i => b.coord i x := by
      funext i
      by_cases hi : i ∈ S
      · rw [indicator_of_mem (Finset.mem_coe.mpr hi)]
      · rw [indicator_of_notMem (fun h => hi (Finset.mem_coe.mp h)), hS i hi]
    have hx : S.affineCombination ℝ b (fun i => b.coord i x) = x := by
      rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ S), hind,
        b.affineCombination_coord_eq_self]
    have hmem : S.centerMass (fun i => b.coord i x) b ∈ convexHull ℝ (b '' (S : Set ι)) :=
      Finset.centerMass_mem_convexHull S (fun i _ => h0 i) (by rw [hsum]; exact one_pos)
        fun i hi => mem_image_of_mem b (Finset.mem_coe.mpr hi)
    rw [Finset.centerMass_eq_of_sum_1 S b hsum] at hmem
    rw [← hx, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact hmem

theorem isHPolytope_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsHPolytope (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ hti
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  let S : Finset t := Finset.univ.filter fun i : t => (i : E) ∈ s
  have hmemS : ∀ i : t, i ∈ S ↔ (i : E) ∈ s := fun i => by simp [S]
  have himage : b '' (S : Set t) = (s : Set E) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hmemS i).mp (Finset.mem_coe.mp hi)
    · intro hy
      exact ⟨⟨y, hst hy⟩, Finset.mem_coe.mpr ((hmemS _).mpr hy), rfl⟩
  have hcoord : ∀ (i : t) (y : E), b.coord i y = (b.coord i).linear y + b.coord i 0 :=
    fun i y => by simpa using (b.coord i).map_vadd 0 y
  refine ⟨s.finite_toSet.isCompact_convexHull ℝ, Fin m ⊕ Fin m, inferInstance,
    Sum.elim (fun j => -(b.coord (e.symm j)).linear)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else (b.coord (e.symm j)).linear),
    Sum.elim (fun j => b.coord (e.symm j) 0)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else -(b.coord (e.symm j) 0)), ?_⟩
  ext x
  rw [← himage, mem_convexHull_image_affineBasis_iff]
  simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply]
  constructor
  · rintro ⟨h0, hS⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := h0 (e.symm j)
      rw [hcoord] at this
      linarith
    · by_cases hj : ((e.symm j : t) : E) ∈ s
      · rw [if_pos hj, if_pos hj]
        simp
      · have := hS (e.symm j) (fun h => hj ((hmemS _).mp h))
        rw [hcoord] at this
        rw [if_neg hj, if_neg hj]
        linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have := h1 (e i)
      rw [Equiv.symm_apply_apply] at this
      rw [hcoord]
      linarith
    · have hi' : (i : E) ∉ s := fun h => hi ((hmemS i).mpr h)
      have h2i := h2 (e i)
      rw [Equiv.symm_apply_apply, if_neg hi', if_neg hi'] at h2i
      have h1i := h1 (e i)
      rw [Equiv.symm_apply_apply] at h1i
      rw [hcoord]
      linarith

theorem isPolyhedron_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsPolyhedron (convexHull ℝ (s : Set E)) :=
  (isHPolytope_convexHull_of_affineIndependent s hs).isPolyhedron

theorem isPolyhedron_space [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] : IsPolyhedron K.space := by
  have h : K.space = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) := by
    rw [Geometry.SimplicialComplex.space, biUnion_eq_iUnion]
  rw [h]
  exact IsPolyhedron.iUnion fun s =>
    isPolyhedron_convexHull_of_affineIndependent _ (K.indep s.2)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Polyhedra


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Barycentric ====
section Mod_Barycentric
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mem_convexHull_iff_exists_weights {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  rw [Finset.mem_convexHull]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hw => ?_
  rw [Finset.centerMass_eq_of_sum_1 s id hw]
  exact Iff.rfl

theorem eq_on_of_sum_smul_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {w w' : E → ℝ} (hw : ∑ v ∈ s, w v = 1) (hw' : ∑ v ∈ s, w' v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : ∀ v ∈ s, w v = w' v := by
  have hw₁ : ∑ i : s, w i = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw
  have hw₂ : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w']
    exact hw'
  have key := (hs.affineCombination_eq_iff_eq (s := Finset.univ) hw₁ hw₂).mp ?_
  · intro v hv
    exact key ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    change ∑ i : s, w i • (i : E) = ∑ i : s, w' i • (i : E)
    rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => w' v • v)]
    exact h

theorem mem_of_mem_convexHull_of_affineIndependent {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) {v : E} (hv : v ∈ s)
    (h : v ∈ convexHull ℝ (t : Set E)) : v ∈ t := by
  classical
  obtain ⟨w, -, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp h
  let w' : E → ℝ := fun u => if u ∈ t then w u else 0
  have hw'₁ : ∑ u ∈ s, w' u = 1 := by
    simp only [w']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
    exact hw₁
  have hw'x : ∑ u ∈ s, w' u • u = v := by
    simp only [w', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
    exact hwx
  let δ : E → ℝ := fun u => if u = v then 1 else 0
  have hδ₁ : ∑ u ∈ s, δ u = 1 := by simp [δ, hv]
  have hδx : ∑ u ∈ s, δ u • u = v := by simp [δ, ite_smul, hv]
  have hvv := eq_on_of_sum_smul_eq hs hw'₁ hδ₁ (hw'x.trans hδx.symm) v hv
  by_contra hvt
  simp [w', δ, hvt] at hvv

def openSimplex (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}

theorem openSimplex_subset_convexHull (s : Finset E) :
    openSimplex s ⊆ convexHull ℝ (s : Set E) := by
  rintro x ⟨w, hw₀, hw₁, hwx⟩
  exact mem_convexHull_iff_exists_weights.mpr ⟨w, fun v hv => (hw₀ v hv).le, hw₁, hwx⟩

theorem exists_openSimplex_of_mem_convexHull {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp hx
  refine ⟨s.filter fun v => 0 < w v, Finset.filter_subset _ _, ?_, w,
    fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h0 : ∑ v ∈ s, w v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.mp (hne hv)) (hw₀ v hv)
    linarith
  · rw [← hw₁]
    exact Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) (Ne.symm hne)
  · rw [← hwx]
    refine Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) fun h => hne ?_
    rw [← h, zero_smul]

theorem subset_convexHull_of_mem_openSimplex {s t u : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (hu : u ⊆ t)
    (hs : (s : Set E) ⊆ convexHull ℝ (t : Set E)) {x : E} (hx : x ∈ openSimplex s)
    (hxu : x ∈ convexHull ℝ (u : Set E)) : (s : Set E) ⊆ convexHull ℝ (u : Set E) := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := hx
  have hμ : ∀ v ∈ s, ∃ μ : E → ℝ, (∀ q ∈ t, 0 ≤ μ q) ∧ ∑ q ∈ t, μ q = 1 ∧ ∑ q ∈ t, μ q • q = v :=
    fun v hv => mem_convexHull_iff_exists_weights.mp (hs hv)
  choose! μ hμ₀ hμ₁ hμv using hμ
  let ν : E → ℝ := fun q => ∑ v ∈ s, w v * μ v q
  have hν₀ : ∀ q ∈ t, 0 ≤ ν q := fun q hq =>
    Finset.sum_nonneg fun v hv => mul_nonneg (hw₀ v hv).le (hμ₀ v hv q hq)
  have hν₁ : ∑ q ∈ t, ν q = 1 := by
    simp only [ν]
    rw [Finset.sum_comm, ← hw₁]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.mul_sum, hμ₁ v hv, mul_one]
  have key : ∀ v ∈ s, ∀ (a : ℝ) (y : E), ∑ q ∈ t, μ v q • q = y →
      a • y = ∑ q ∈ t, (a * μ v q) • q := by
    rintro v _ a y rfl
    rw [Finset.smul_sum]
    simp_rw [mul_smul]
  have hνx : ∑ q ∈ t, ν q • q = x := by
    simp only [ν, Finset.sum_smul]
    rw [Finset.sum_comm, ← hwx]
    exact Finset.sum_congr rfl fun v hv => (key v hv (w v) v (hμv v hv)).symm
  obtain ⟨ω, -, hω₁, hωx⟩ := mem_convexHull_iff_exists_weights.mp hxu
  let ω' : E → ℝ := fun q => if q ∈ u then ω q else 0
  have hω'₁ : ∑ q ∈ t, ω' q = 1 := by
    simp only [ω']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu]
    exact hω₁
  have hω'x : ∑ q ∈ t, ω' q • q = x := by
    simp only [ω', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu]
    exact hωx
  have heq := eq_on_of_sum_smul_eq ht hν₁ hω'₁ (hνx.trans hω'x.symm)
  have hμzero : ∀ v ∈ s, ∀ q ∈ t, q ∉ u → μ v q = 0 := by
    intro v hv q hq hqu
    have h0 : ∑ v' ∈ s, w v' * μ v' q = 0 := by
      have := heq q hq
      simp only [ν, ω', hqu, if_false] at this
      exact this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v' hv' =>
      mul_nonneg (hw₀ v' hv').le (hμ₀ v' hv' q hq)).mp h0 v hv
    rcases mul_eq_zero.mp hall with h | h
    · exact absurd h (hw₀ v hv).ne'
    · exact h
  intro v hv
  refine mem_convexHull_iff_exists_weights.mpr
    ⟨μ v, fun q hq => hμ₀ v hv q (hu hq), ?_, ?_⟩
  · exact (Finset.sum_subset hu fun q hq hqu => hμzero v hv q hq hqu).trans (hμ₁ v hv)
  · exact (Finset.sum_subset hu fun q hq hqu => by
      rw [hμzero v hv q hq hqu, zero_smul]).trans (hμv v hv)

theorem subset_of_mem_openSimplex_of_mem_convexHull {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ convexHull ℝ (t₂ : Set E)) : t₁ ⊆ t₂ := by
  have h := subset_convexHull_of_mem_openSimplex hs ht₂
    ((subset_convexHull ℝ _).trans (convexHull_mono (Finset.coe_subset.mpr ht₁))) hx₁ hx₂
  intro v hv
  exact mem_of_mem_convexHull_of_affineIndependent hs ht₂ (ht₁ hv) (h (Finset.mem_coe.mpr hv))

theorem eq_of_mem_openSimplex_of_mem_openSimplex {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ :=
  Finset.Subset.antisymm
    (subset_of_mem_openSimplex_of_mem_convexHull hs ht₁ ht₂ hx₁
      (openSimplex_subset_convexHull _ hx₂))
    (subset_of_mem_openSimplex_of_mem_convexHull hs ht₂ ht₁ hx₂
      (openSimplex_subset_convexHull _ hx₁))

theorem exists_face_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {x : E}
    (hx : x ∈ K.space) : ∃ t ∈ K.faces, x ∈ openSimplex t := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hxs
  exact ⟨t, K.down_closed hs hts htne, hxt⟩

theorem face_subset_of_mem_openSimplex_of_mem_convexHull (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (ht : t ∈ K.faces) (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex t)
    (hxs : x ∈ convexHull ℝ (s : Set E)) : t ⊆ s := by
  classical
  have hx' : x ∈ convexHull ℝ ((t ∩ s : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht hs ⟨openSimplex_subset_convexHull t hx, hxs⟩
  exact (subset_of_mem_openSimplex_of_mem_convexHull (K.indep ht) (Finset.Subset.refl t)
    Finset.inter_subset_left hx hx').trans Finset.inter_subset_right

theorem face_eq_of_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {t₁ t₂ : Finset E}
    (h₁ : t₁ ∈ K.faces) (h₂ : t₂ ∈ K.faces) {x : E} (hx₁ : x ∈ openSimplex t₁)
    (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ :=
  Finset.Subset.antisymm
    (face_subset_of_mem_openSimplex_of_mem_convexHull K h₁ h₂ hx₁
      (openSimplex_subset_convexHull _ hx₂))
    (face_subset_of_mem_openSimplex_of_mem_convexHull K h₂ h₁ hx₂
      (openSimplex_subset_convexHull _ hx₁))

open Classical in
noncomputable def weights (s : Finset E) (x : E) : E → ℝ :=
  if h : x ∈ convexHull ℝ (s : Set E) then
    Classical.choose (mem_convexHull_iff_exists_weights.mp h)
  else 0

theorem weights_spec {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    (∀ v ∈ s, 0 ≤ weights s x v) ∧ ∑ v ∈ s, weights s x v = 1 ∧
      ∑ v ∈ s, weights s x v • v = x := by
  rw [weights, dif_pos hx]
  exact Classical.choose_spec (mem_convexHull_iff_exists_weights.mp hx)

theorem weights_nonneg {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {v : E}
    (hv : v ∈ s) : 0 ≤ weights s x v :=
  (weights_spec hx).1 v hv

theorem sum_weights {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v = 1 :=
  (weights_spec hx).2.1

theorem sum_weights_smul {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v • v = x :=
  (weights_spec hx).2.2

theorem weights_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {w : E → ℝ} (hw : ∑ v ∈ s, w v = 1)
    (hwx : ∑ v ∈ s, w v • v = x) : ∀ v ∈ s, weights s x v = w v :=
  eq_on_of_sum_smul_eq hs (sum_weights hx) hw ((sum_weights_smul hx).trans hwx.symm)

theorem weights_combo {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {a b : E}
    (ha : a ∈ convexHull ℝ (s : Set E)) (hb : b ∈ convexHull ℝ (s : Set E)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    ∀ v ∈ s, weights s (α • a + β • b) v = α * weights s a v + β * weights s b v := by
  have hmem : α • a + β • b ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) ha hb hα hβ hab
  refine weights_eq hs hmem ?_ ?_
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights ha,
      sum_weights hb, mul_one, mul_one, hab]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_weights_smul ha,
      sum_weights_smul hb]

theorem mem_openSimplex_iff_weights_pos {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ openSimplex t ↔ ∀ v ∈ s, 0 < weights s x v ↔ v ∈ t := by
  classical
  constructor
  · rintro ⟨w, hw₀, hw₁, hwx⟩ v hv
    let w' : E → ℝ := fun u => if u ∈ t then w u else 0
    have hw'₁ : ∑ u ∈ s, w' u = 1 := by
      simp only [w']
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      exact hw₁
    have hw'x : ∑ u ∈ s, w' u • u = x := by
      simp only [w', ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      exact hwx
    rw [weights_eq hs hx hw'₁ hw'x v hv]
    by_cases hvt : v ∈ t
    · simp [w', hvt, hw₀ v hvt]
    · simp [w', hvt]
  · intro h
    refine ⟨weights s x, fun v hv => (h v (ht hv)).mpr hv, ?_, ?_⟩
    · rw [← sum_weights hx]
      exact Finset.sum_subset ht fun v hv hvt =>
        le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv)
    · refine (Finset.sum_subset ht fun v hv hvt => ?_).trans (sum_weights_smul hx)
      rw [le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv), zero_smul]

theorem mem_openSimplex_self_iff {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ openSimplex s ↔ ∀ v ∈ s, 0 < weights s x v := by
  rw [mem_openSimplex_iff_weights_pos hs (Finset.Subset.refl s) hx]
  exact forall₂_congr fun v hv => ⟨fun h => h.mpr hv, fun h => ⟨fun _ => hv, fun _ => h⟩⟩

theorem weights_sum_smul {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {ι : Type*}
    (S : Finset ι) {p : ι → E} (hp : ∀ i ∈ S, p i ∈ convexHull ℝ (s : Set E)) {l : ι → ℝ}
    (hl : ∀ i ∈ S, 0 ≤ l i) (hl₁ : ∑ i ∈ S, l i = 1) :
    ∀ v ∈ s, weights s (∑ i ∈ S, l i • p i) v = ∑ i ∈ S, l i * weights s (p i) v := by
  have hmem : ∑ i ∈ S, l i • p i ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem hl hl₁ hp
  refine weights_eq hs hmem ?_ ?_
  · rw [Finset.sum_comm, ← hl₁]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, sum_weights (hp i hi), mul_one]
  · simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.smul_sum, sum_weights_smul (hp i hi)]

theorem mem_openSimplex_image_iff [DecidableEq E] {ι : Type*} {S : Finset ι} {f : ι → E}
    (hf : Set.InjOn f S) {x : E} :
    x ∈ openSimplex (S.image f) ↔
      ∃ l : ι → ℝ, (∀ i ∈ S, 0 < l i) ∧ ∑ i ∈ S, l i = 1 ∧ ∑ i ∈ S, l i • f i = x := by
  classical
  constructor
  · rintro ⟨w, hw₀, hw₁, hwx⟩
    refine ⟨w ∘ f, fun i hi => hw₀ _ (Finset.mem_image_of_mem f hi), ?_, ?_⟩
    · rw [← hw₁, Finset.sum_image fun i hi j hj h => hf hi hj h]
      rfl
    · rw [← hwx, Finset.sum_image fun i hi j hj h => hf hi hj h]
      rfl
  · rintro ⟨l, hl₀, hl₁, hlx⟩
    let w : E → ℝ := fun p => ∑ i ∈ S.filter fun i => f i = p, l i
    have hw : ∀ i ∈ S, w (f i) = l i := by
      intro i hi
      have hfilter : (S.filter fun j => f j = f i) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => hf h.1 hi h.2, fun h => by subst h; exact ⟨hi, rfl⟩⟩
      simp only [w, hfilter, Finset.sum_singleton]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      rw [hw i hi]
      exact hl₀ i hi
    · rw [Finset.sum_image fun i hi j hj h => hf hi hj h, ← hl₁]
      exact Finset.sum_congr rfl fun i hi => hw i hi
    · rw [Finset.sum_image fun i hi j hj h => hf hi hj h, ← hlx]
      exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Barycentric


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Subdivision ====
section Mod_Subdivision
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsSubdivision (K' K : Geometry.SimplicialComplex ℝ E) : Prop :=
  K'.space = K.space ∧
    ∀ s ∈ K'.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)

namespace IsSubdivision

variable {K K' K'' : Geometry.SimplicialComplex ℝ E}

theorem refl (K : Geometry.SimplicialComplex ℝ E) : IsSubdivision K K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩

theorem space_eq (h : IsSubdivision K' K) : K'.space = K.space := h.1

theorem exists_face_subset (h : IsSubdivision K' K) {s : Finset E} (hs : s ∈ K'.faces) :
    ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := h.2 s hs

theorem trans (h₁ : IsSubdivision K'' K') (h₂ : IsSubdivision K' K) : IsSubdivision K'' K := by
  refine ⟨h₁.1.trans h₂.1, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := h₁.exists_face_subset hs
  obtain ⟨u, hu, htu⟩ := h₂.exists_face_subset ht
  exact ⟨u, hu, hst.trans htu⟩

theorem convexHull_subset_of_mem_openSimplex (h : IsSubdivision K' K) {t : Finset E}
    (ht : t ∈ K.faces) {s : Finset E} (hs : s ∈ K'.faces) {x : E} (hx : x ∈ openSimplex s)
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨t', ht', hst'⟩ := h.exists_face_subset hs
  have hx' : x ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht ht' ⟨hxt, hst' (openSimplex_subset_convexHull s hx)⟩
  have hsub := subset_convexHull_of_mem_openSimplex (K.indep ht') Finset.inter_subset_right
    ((subset_convexHull ℝ _).trans hst') hx hx'
  exact (convexHull_min hsub (convex_convexHull ℝ _)).trans
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))

theorem convexHull_eq_biUnion (h : IsSubdivision K' K) {t : Finset E} (ht : t ∈ K.faces) :
    convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ K'.space := h.1 ▸ K.convexHull_subset_space ht hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K' hx'
    exact mem_biUnion (x := s) ⟨hs, h.convexHull_subset_of_mem_openSimplex ht hs hxs hx⟩
      (openSimplex_subset_convexHull s hxs)
  · exact iUnion₂_subset fun s hs => hs.2

theorem exists_face_subset_of_mem (h : IsSubdivision K' K) {t : Finset E} (ht : t ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ∈ K'.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  have hx' : x ∈ K'.space := h.1 ▸ K.convexHull_subset_space ht hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K' hx'
  exact ⟨s, hs, openSimplex_subset_convexHull s hxs,
    h.convexHull_subset_of_mem_openSimplex ht hs hxs hx⟩

end IsSubdivision

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Subdivision


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Derived ====
section Mod_Derived
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_filter_mem_eq {α β : Type*} [DecidableEq β] {f : α → β} {d : Finset α}
    {g : Finset β} (hg : g ⊆ d.image f) : (d.filter fun a => f a ∈ g).image f = g := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp ha).2
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hg hp)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩, rfl⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsFlag (K : Geometry.SimplicialComplex ℝ E) (d : Finset (Finset E)) : Prop :=
  (∀ s ∈ d, s ∈ K.faces) ∧ ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s

namespace IsFlag

variable {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}

theorem mem_faces (h : IsFlag K d) {s : Finset E} (hs : s ∈ d) : s ∈ K.faces := h.1 s hs

theorem subset_or_subset (h : IsFlag K d) {s t : Finset E} (hs : s ∈ d) (ht : t ∈ d) :
    s ⊆ t ∨ t ⊆ s :=
  h.2 s hs t ht

theorem mono (h : IsFlag K d) {d' : Finset (Finset E)} (hd' : d' ⊆ d) : IsFlag K d' :=
  ⟨fun s hs => h.1 s (hd' hs), fun s hs t ht => h.2 s (hd' hs) t (hd' ht)⟩

theorem coe_subset_faces (h : IsFlag K d) : (d : Set (Finset E)) ⊆ K.faces :=
  fun s hs => h.1 s (Finset.mem_coe.mp hs)

theorem exists_top (h : IsFlag K d) (hd : d.Nonempty) : ∃ u ∈ d, ∀ s ∈ d, s ⊆ u := by
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image Finset.card hd
  refine ⟨u, hu, fun s hs => ?_⟩
  rcases h.subset_or_subset hs hu with hsu | hus
  · exact hsu
  · exact (Finset.eq_of_subset_of_card_le hus (hmax s hs)).ge

theorem exists_mem_top_notMem (h : IsFlag K d) {s₀ : Finset E} (hs₀ : s₀ ∈ d)
    (htop : ∀ s ∈ d, s ⊆ s₀) : ∃ v ∈ s₀, ∀ s ∈ d, s ≠ s₀ → v ∉ s := by
  classical
  by_cases hrest : (d.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (h.mono (Finset.erase_subset s₀ d)).exists_top hrest
    have hss : s₁ ⊂ s₀ := Finset.ssubset_iff_subset_ne.mpr
      ⟨htop s₁ (Finset.mem_of_mem_erase hs₁), Finset.ne_of_mem_erase hs₁⟩
    obtain ⟨v, hv, hvs₁⟩ := Finset.exists_of_ssubset hss
    exact ⟨v, hv, fun s hs hne hvs => hvs₁ (htop₁ s (Finset.mem_erase.mpr ⟨hne, hs⟩) hvs)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (h.mem_faces hs₀)
    refine ⟨v, hv, fun s hs hne => ?_⟩
    have hmem : s ∈ d.erase s₀ := Finset.mem_erase.mpr ⟨hne, hs⟩
    rw [hrest] at hmem
    exact absurd hmem (Finset.notMem_empty s)

end IsFlag

section Derived

variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)

include hc

theorem injOn_faces_of_mem_openSimplex : Set.InjOn c K.faces := by
  intro s hs t ht h
  refine face_eq_of_mem_openSimplex K hs ht (hc s hs) ?_
  rw [h]
  exact hc t ht

theorem mem_convexHull_of_subset_of_mem_openSimplex {u s : Finset E} (hsu : s ⊆ u)
    (hs : s ∈ K.faces) : c s ∈ convexHull ℝ (u : Set E) :=
  convexHull_mono (Finset.coe_subset.mpr hsu) (openSimplex_subset_convexHull s (hc s hs))

theorem weights_pos_iff_of_mem_openSimplex {u s : Finset E} (hu : u ∈ K.faces) (hsu : s ⊆ u)
    (hs : s ∈ K.faces) {v : E} (hv : v ∈ u) : 0 < weights u (c s) v ↔ v ∈ s :=
  (mem_openSimplex_iff_weights_pos (K.indep hu) hsu
    (mem_convexHull_of_subset_of_mem_openSimplex K hc hsu hs)).mp (hc s hs) v hv

theorem IsFlag.injOn {d : Finset (Finset E)} (hd : IsFlag K d) :
    Set.InjOn c (d : Set (Finset E)) :=
  (injOn_faces_of_mem_openSimplex K hc).mono hd.coe_subset_faces

theorem mem_openSimplex_top [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {x : E}
    (hx : x ∈ openSimplex (d.image c)) : x ∈ openSimplex u := by
  obtain ⟨l, hl₀, hl₁, hlx⟩ := (mem_openSimplex_image_iff (hd.injOn K hc)).mp hx
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    rw [← hlx]
    exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hl₀ s hs).le) hl₁ hcs
  rw [mem_openSimplex_self_iff (K.indep huK) hxu]
  intro v hv
  rw [← hlx, weights_sum_smul (K.indep huK) d hcs (fun s hs => (hl₀ s hs).le) hl₁ v hv]
  refine Finset.sum_pos' (fun s hs => mul_nonneg (hl₀ s hs).le (weights_nonneg (hcs s hs) hv))
    ⟨u, hu, mul_pos (hl₀ u hu) ?_⟩
  exact (weights_pos_iff_of_mem_openSimplex K hc huK (Finset.Subset.refl u) huK hv).mpr hv

theorem top_coeff_le {d d' : Finset (Finset E)} (hd : IsFlag K d)
    (hd' : IsFlag K d') {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) (hu' : u ∈ d')
    (htop' : ∀ s ∈ d', s ⊆ u) {l l' : Finset E → ℝ} (hl₀ : ∀ s ∈ d, 0 < l s)
    (hl₁ : ∑ s ∈ d, l s = 1) (hl'₀ : ∀ s ∈ d', 0 < l' s) (hl'₁ : ∑ s ∈ d', l' s = 1)
    (heq : ∑ s ∈ d, l s • c s = ∑ s ∈ d', l' s • c s) : l' u ≤ l u := by
  classical
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  have hcs' : ∀ s ∈ d', c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop' s hs) (hd'.mem_faces hs)
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
    have hs₁u : s₁ ⊂ u :=
      Finset.ssubset_iff_subset_ne.mpr ⟨htop s₁ (Finset.mem_of_mem_erase hs₁),
        Finset.ne_of_mem_erase hs₁⟩
    obtain ⟨v, hvu, hvs₁⟩ := Finset.exists_of_ssubset hs₁u
    have hw : weights u (∑ s ∈ d, l s • c s) v = weights u (∑ s ∈ d', l' s • c s) v := by
      rw [heq]
    rw [weights_sum_smul (K.indep huK) d hcs (fun s hs => (hl₀ s hs).le) hl₁ v hvu,
      weights_sum_smul (K.indep huK) d' hcs' (fun s hs => (hl'₀ s hs).le) hl'₁ v hvu] at hw
    have hleft : ∑ s ∈ d, l s * weights u (c s) v = l u * weights u (c u) v := by
      rw [← Finset.add_sum_erase d _ hu]
      have hzero : ∑ s ∈ d.erase u, l s * weights u (c s) v = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hvs : v ∉ s := fun hvs => hvs₁ (htop₁ s hs hvs)
        have h0 : weights u (c s) v = 0 :=
          le_antisymm (not_lt.mp (mt (weights_pos_iff_of_mem_openSimplex K hc huK
            (htop s (Finset.mem_of_mem_erase hs)) (hd.mem_faces (Finset.mem_of_mem_erase hs))
            hvu).mp hvs)) (weights_nonneg (hcs s (Finset.mem_of_mem_erase hs)) hvu)
        rw [h0, mul_zero]
      rw [hzero, add_zero]
    have hright : l' u * weights u (c u) v ≤ ∑ s ∈ d', l' s * weights u (c s) v :=
      Finset.single_le_sum (fun s hs => mul_nonneg (hl'₀ s hs).le (weights_nonneg (hcs' s hs) hvu))
        hu'
    have hpos : 0 < weights u (c u) v :=
      (weights_pos_iff_of_mem_openSimplex K hc huK (Finset.Subset.refl u) huK hvu).mpr hvu
    rw [hleft] at hw
    exact le_of_mul_le_mul_right (hw ▸ hright) hpos
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    have hd1 : d = {u} := by
      ext s
      constructor
      · intro hs
        by_contra hne
        have : s ∈ d.erase u := Finset.mem_erase.mpr ⟨fun h => hne (h ▸ Finset.mem_singleton_self
            u), hs⟩
        rw [hrest] at this
        exact absurd this (Finset.notMem_empty s)
      · intro hs
        rw [Finset.mem_singleton] at hs
        exact hs ▸ hu
    have hlu : l u = 1 := by
      rw [hd1, Finset.sum_singleton] at hl₁
      exact hl₁
    rw [hlu]
    calc l' u ≤ ∑ s ∈ d', l' s := Finset.single_le_sum (fun s hs => (hl'₀ s hs).le) hu'
      _ = 1 := hl'₁

theorem eq_of_mem_openSimplex_image_aux [DecidableEq E] :
    ∀ (n : ℕ) {d d' : Finset (Finset E)}, d.card ≤ n → IsFlag K d → IsFlag K d' →
      d.Nonempty → d'.Nonempty → ∀ {x : E}, x ∈ openSimplex (d.image c) →
        x ∈ openSimplex (d'.image c) → d = d' := by
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := face_eq_of_mem_openSimplex K (hd.mem_faces hu) (hd'.mem_faces hu')
      (mem_openSimplex_top K hc hd hu htop hx) (mem_openSimplex_top K hc hd' hu' htop' hx')
    subst huu'
    obtain ⟨l, hl₀, hl₁, hlx⟩ := (mem_openSimplex_image_iff (hd.injOn K hc)).mp hx
    obtain ⟨l', hl'₀, hl'₁, hl'x⟩ := (mem_openSimplex_image_iff (hd'.injOn K hc)).mp hx'
    have heq : ∑ s ∈ d, l s • c s = ∑ s ∈ d', l' s • c s := hlx.trans hl'x.symm
    have hlu : l u = l' u :=
      le_antisymm (top_coeff_le K hc hd' hd hu' htop' hu htop hl'₀ hl'₁ hl₀ hl₁ heq.symm)
        (top_coeff_le K hc hd hd' hu htop hu' htop' hl₀ hl₁ hl'₀ hl'₁ heq)
    have hrest : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, u ∈ e → (∀ s ∈ e, 0 < m s) →
        ∑ s ∈ e, m s = 1 → m u < 1 → (e.erase u).Nonempty := by
      intro e m hue hm₀ hm₁ hmu
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : ∑ s ∈ e, m s = m u := by
        rw [← Finset.add_sum_erase e _ hue, hemp, Finset.sum_empty, add_zero]
      rw [hm₁] at h1
      exact absurd h1.symm hmu.ne
    by_cases hlu1 : l u = 1
    · have hsingle : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, IsFlag K e → u ∈ e →
          (∀ s ∈ e, 0 < m s) → ∑ s ∈ e, m s = 1 → m u = 1 → e = {u} := by
        intro e m _ hue hm₀ hm₁ hmu
        have hzero : ∑ s ∈ e.erase u, m s = 0 := by
          have := Finset.add_sum_erase e m hue
          rw [hm₁, hmu] at this
          linarith
        have hemp : e.erase u = ∅ := by
          by_contra hne
          have hpos : 0 < ∑ s ∈ e.erase u, m s :=
            Finset.sum_pos (fun s hs => hm₀ s (Finset.mem_of_mem_erase hs))
              (Finset.nonempty_iff_ne_empty.mpr hne)
          exact absurd hzero hpos.ne'
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          by_contra hne
          have : s ∈ e.erase u := Finset.mem_erase.mpr ⟨hne, hs⟩
          rw [hemp] at this
          exact absurd this (Finset.notMem_empty s)
        · intro hs
          exact hs ▸ hue
      rw [hsingle hd hu hl₀ hl₁ hlu1, hsingle hd' hu' hl'₀ hl'₁ (hlu ▸ hlu1)]
    · have hlt : l u < 1 :=
        lt_of_le_of_ne (hl₁ ▸ Finset.single_le_sum (fun s hs => (hl₀ s hs).le) hu) hlu1
      have hne₁ := hrest hu hl₀ hl₁ hlt
      have hne₁' := hrest hu' hl'₀ hl'₁ (hlu ▸ hlt)
      have hremainder : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, IsFlag K e → u ∈ e →
          (∀ s ∈ e, 0 < m s) → ∑ s ∈ e, m s = 1 → ∑ s ∈ e, m s • c s = x → m u < 1 →
          (1 - m u)⁻¹ • (x - m u • c u) ∈ openSimplex ((e.erase u).image c) := by
        intro e m he hue hm₀ hm₁ hmx hmu
        rw [mem_openSimplex_image_iff ((he.mono (Finset.erase_subset u e)).injOn K hc)]
        have hne0 : 1 - m u ≠ 0 := (sub_pos.mpr hmu).ne'
        refine ⟨fun s => m s / (1 - m u),
          fun s hs => div_pos (hm₀ s (Finset.mem_of_mem_erase hs)) (sub_pos.mpr hmu), ?_, ?_⟩
        · simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_erase_eq_sub hue, hm₁, mul_inv_cancel₀ hne0]
        · simp_rw [div_eq_inv_mul, mul_smul]
          rw [← Finset.smul_sum, Finset.sum_erase_eq_sub hue, hmx]
      have hyd := hremainder hd hu hl₀ hl₁ hlx hlt
      have hyd' := hremainder hd' hu' hl'₀ hl'₁ hl'x (hlu ▸ hlt)
      rw [hlu] at hyd
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hne₁ hne₁' hyd hyd'
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]

theorem eq_of_mem_openSimplex_image [DecidableEq E] {d d' : Finset (Finset E)} (hd : IsFlag K d)
    (hd' : IsFlag K d') (hne : d.Nonempty) (hne' : d'.Nonempty) {x : E}
    (hx : x ∈ openSimplex (d.image c)) (hx' : x ∈ openSimplex (d'.image c)) : d = d' :=
  eq_of_mem_openSimplex_image_aux K hc d.card le_rfl hd hd' hne hne' hx hx'

theorem weights_eq_zero_of_notMem {u s : Finset E} (hu : u ∈ K.faces) (hsu : s ⊆ u)
    (hs : s ∈ K.faces) {v : E} (hv : v ∈ u) (hvs : v ∉ s) : weights u (c s) v = 0 :=
  le_antisymm (not_lt.mp (mt (weights_pos_iff_of_mem_openSimplex K hc hu hsu hs hv).mp hvs))
    (weights_nonneg (mem_convexHull_of_subset_of_mem_openSimplex K hc hsu hs) hv)

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (Finset E)} (hd : IsFlag K d) (hne : d.Nonempty)
    {m : Finset E → ℝ} (hm₀ : ∑ s ∈ d, m s = 0) (hmx : ∑ s ∈ d, m s • c s = 0) :
    ∀ s ∈ d, m s = 0 := by
  classical
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  let a : Finset E → ℝ := fun s => max (m s) 0
  let b : Finset E → ℝ := fun s => max (-m s) 0
  have hab : ∀ s, a s - b s = m s := fun s => max_zero_sub_max_neg_zero_eq_self (m s)
  have ha₀ : ∀ s, 0 ≤ a s := fun s => le_max_right _ _
  have hb₀ : ∀ s, 0 ≤ b s := fun s => le_max_right _ _
  have hsum : ∑ s ∈ d, a s = ∑ s ∈ d, b s := by
    have h := hm₀
    simp_rw [← hab, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hsmul : ∑ s ∈ d, a s • c s = ∑ s ∈ d, b s • c s := by
    have h := hmx
    simp_rw [← hab, sub_smul, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  by_cases hW : ∑ s ∈ d, a s = 0
  · have ha : ∀ s ∈ d, a s = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => ha₀ s).mp hW
    have hb : ∀ s ∈ d, b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hb₀ s).mp (hsum ▸ hW)
    intro s hs
    rw [← hab s, ha s hs, hb s hs, sub_zero]
  · have hWpos : 0 < ∑ s ∈ d, a s :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ => ha₀ s) (Ne.symm hW)
    set W := ∑ s ∈ d, a s with hWdef
    have hla : ∀ s ∈ d, 0 ≤ a s / W := fun s _ => div_nonneg (ha₀ s) hWpos.le
    have hlb : ∀ s ∈ d, 0 ≤ b s / W := fun s _ => div_nonneg (hb₀ s) hWpos.le
    have hla₁ : ∑ s ∈ d, a s / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hWpos.ne']
    have hlb₁ : ∑ s ∈ d, b s / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hsum, mul_inv_cancel₀ hWpos.ne']
    have hpts : ∑ s ∈ d, (a s / W) • c s = ∑ s ∈ d, (b s / W) • c s := by
      simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      rw [hsmul]
    have hweights : ∀ v ∈ u, ∑ s ∈ d, a s / W * weights u (c s) v =
        ∑ s ∈ d, b s / W * weights u (c s) v := by
      intro v hv
      rw [← weights_sum_smul (K.indep huK) d hcs hla hla₁ v hv,
        ← weights_sum_smul (K.indep huK) d hcs hlb hlb₁ v hv, hpts]
    set S := d.filter fun s => m s ≠ 0 with hSdef
    have hSflag : IsFlag K S := hd.mono (Finset.filter_subset _ _)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      apply hW
      exact Finset.sum_eq_zero fun s hs => by
        have : m s = 0 := not_not.mp (hemp hs)
        simp [a, this]
    obtain ⟨s₀, hs₀, htop₀⟩ := hSflag.exists_top hSne
    obtain ⟨v, hv, hvs⟩ := hSflag.exists_mem_top_notMem hs₀ htop₀
    have hs₀d : s₀ ∈ d := Finset.mem_of_mem_filter s₀ hs₀
    have hvu : v ∈ u := htop s₀ hs₀d hv
    have hsingle : ∀ f : Finset E → ℝ, (∀ s ∈ d, m s = 0 → f s = 0) →
        ∑ s ∈ d, f s * weights u (c s) v = f s₀ * weights u (c s₀) v := by
      intro f hf
      refine Finset.sum_eq_single s₀ (fun s hs hne => ?_) fun h => absurd hs₀d h
      by_cases hms : m s = 0
      · rw [hf s hs hms, zero_mul]
      · have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hs, hms⟩
        rw [weights_eq_zero_of_notMem K hc huK (htop s hs) (hd.mem_faces hs) hvu
          (hvs s hsS hne), mul_zero]
    have hkey := hweights v hvu
    rw [hsingle (fun s => a s / W) fun s _ hms => by simp [a, hms],
      hsingle (fun s => b s / W) fun s _ hms => by simp [b, hms]] at hkey
    have hpos : 0 < weights u (c s₀) v :=
      (weights_pos_iff_of_mem_openSimplex K hc huK (htop s₀ hs₀d) (hd.mem_faces hs₀d) hvu).mpr hv
    have hab₀ : a s₀ / W = b s₀ / W := mul_right_cancel₀ hpos.ne' hkey
    have hms₀ : m s₀ = 0 := by
      rw [← hab s₀, sub_eq_zero]
      exact (div_left_inj' hWpos.ne').mp hab₀
    exact absurd hms₀ (Finset.mem_filter.mp hs₀).2

theorem affineIndependent_image [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    (hne : d.Nonempty) : AffineIndependent ℝ ((↑) : ((d.image c : Finset E) : Set E) → E) := by
  have hind : AffineIndependent ℝ fun s : d => c s := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : Finset E → ℝ := fun s => if h : s ∈ d then w ⟨s, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ s ∈ d, m s = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ s ∈ d, m s • c s = 0 := by
      rw [← Finset.sum_coe_sort d (fun s => m s • c s)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero K hc hd hne hm₀ hmx i i.2
  have hrange : Set.range (fun s : d => c s) = ((d.image c : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

noncomputable def derived [DecidableEq E] : Geometry.SimplicialComplex ℝ E where
  faces := {f | ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ f = d.image c}
  isRelLowerSet_faces := by
    rintro f ⟨d, hd, hne, rfl⟩
    refine ⟨hne.image c, fun g hgf hg => ?_⟩
    refine ⟨d.filter fun s => c s ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
      (image_filter_mem_eq hgf).symm⟩
    obtain ⟨p, hp⟩ := hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hgf hp)
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
  indep := by
    rintro f ⟨d, hd, hne, rfl⟩
    exact affineIndependent_image K hc hd hne
  inter_subset_convexHull := by
    rintro f g ⟨d, hd, hne, rfl⟩ ⟨d', hd', hne', rfl⟩ x ⟨hxf, hxg⟩
    obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
    obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
    rw [← image_filter_mem_eq hTf] at hxT
    rw [← image_filter_mem_eq hTg] at hxT'
    have heT : (d.filter fun s => c s ∈ T).Nonempty := by
      obtain ⟨p, hp⟩ := hTne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hTf hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    have heT' : (d'.filter fun s => c s ∈ T').Nonempty := by
      obtain ⟨p, hp⟩ := hTne'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hTg hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    have heq := eq_of_mem_openSimplex_image K hc (hd.mono (Finset.filter_subset _ _))
      (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
    refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxT)
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_of_mem_filter s hs)), ?_⟩
    rw [heq] at hs
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_of_mem_filter s hs))

theorem mem_derived_faces_iff [DecidableEq E] {f : Finset E} :
    f ∈ (derived K hc).faces ↔ ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ f = d.image c :=
  Iff.rfl

theorem exists_flag_of_mem_openSimplex_aux [DecidableEq E] :
    ∀ (n : ℕ) {u : Finset E}, u.card ≤ n → u ∈ K.faces → ∀ {x : E}, x ∈ openSimplex u →
      ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, s ⊆ u) ∧
        x ∈ convexHull ℝ ((d.image c : Finset E) : Set E) := by
  intro n
  induction n with
  | zero =>
    intro u hcard hu x _
    exact absurd (Finset.card_pos.mpr (K.nonempty_of_mem_faces hu)) (by omega)
  | succ n ih =>
    intro u hcard hu x hx
    have hindep := K.indep hu
    have hxu : x ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u hx
    have hcu : c u ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u (hc u hu)
    have hw : ∀ v ∈ u, 0 < weights u x v := (mem_openSimplex_self_iff hindep hxu).mp hx
    have hμ : ∀ v ∈ u, 0 < weights u (c u) v := (mem_openSimplex_self_iff hindep hcu).mp (hc u hu)
    obtain ⟨v₀, hv₀, hmin⟩ :=
      u.exists_min_image (fun v => weights u x v / weights u (c u) v) (K.nonempty_of_mem_faces hu)
    set r := weights u x v₀ / weights u (c u) v₀ with hrdef
    have hrpos : 0 < r := div_pos (hw v₀ hv₀) (hμ v₀ hv₀)
    have hrle : ∀ v ∈ u, r * weights u (c u) v ≤ weights u x v := fun v hv =>
      (le_div_iff₀ (hμ v hv)).mp (hmin v hv)
    have hr1 : r ≤ 1 := by
      have h1 : ∑ v ∈ u, r * weights u (c u) v ≤ ∑ v ∈ u, weights u x v :=
        Finset.sum_le_sum hrle
      rw [← Finset.mul_sum, sum_weights hcu, sum_weights hxu, mul_one] at h1
      exact h1
    by_cases hr : r = 1
    · have hle : ∀ v ∈ u, weights u (c u) v ≤ weights u x v := fun v hv => by
        simpa [hr] using hrle v hv
      have hwμ : ∀ v ∈ u, weights u (c u) v = weights u x v :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [sum_weights hcu, sum_weights hxu])
      have hxc : x = c u := by
        rw [← sum_weights_smul hxu, ← sum_weights_smul hcu]
        exact Finset.sum_congr rfl fun v hv => by rw [hwμ v hv]
      refine ⟨{u}, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩, Finset.singleton_nonempty u,
        fun s hs => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hs
        exact hs ▸ hu
      · rw [Finset.mem_singleton] at hs ht
        exact Or.inl (hs ▸ ht ▸ Finset.Subset.refl u)
      · rw [Finset.mem_singleton] at hs
        exact hs ▸ Finset.Subset.refl u
      · rw [Finset.image_singleton, Finset.coe_singleton, hxc]
        exact subset_convexHull ℝ _ (mem_singleton _)
    · have hrlt : r < 1 := lt_of_le_of_ne hr1 hr
      have h1r : 0 < 1 - r := sub_pos.mpr hrlt
      let w' : E → ℝ := fun v => (weights u x v - r * weights u (c u) v) / (1 - r)
      have hw'₀ : ∀ v ∈ u, 0 ≤ w' v := fun v hv =>
        div_nonneg (sub_nonneg.mpr (hrle v hv)) h1r.le
      have hw'₁ : ∑ v ∈ u, w' v = 1 := by
        simp only [w']
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hxu,
          sum_weights hcu, mul_one, mul_inv_cancel₀ h1r.ne']
      set y := ∑ v ∈ u, w' v • v with hydef
      have hy : y ∈ convexHull ℝ (u : Set E) :=
        mem_convexHull_iff_exists_weights.mpr ⟨w', hw'₀, hw'₁, rfl⟩
      have hwy : ∀ v ∈ u, weights u y v = w' v := weights_eq hindep hy hw'₁ rfl
      have hw'v₀ : w' v₀ = 0 := by
        simp only [w', hrdef]
        rw [div_mul_cancel₀ _ (hμ v₀ hv₀).ne', sub_self, zero_div]
      obtain ⟨t, htu, htne, hyt⟩ := exists_openSimplex_of_mem_convexHull hy
      have htne' : t ≠ u := by
        intro htu'
        subst htu'
        have := (mem_openSimplex_self_iff hindep hy).mp hyt v₀ hv₀
        rw [hwy v₀ hv₀, hw'v₀] at this
        exact lt_irrefl _ this
      have htss : t ⊂ u := Finset.ssubset_iff_subset_ne.mpr ⟨htu, htne'⟩
      have htK : t ∈ K.faces := K.down_closed hu htu htne
      have hcard' : t.card ≤ n := by
        have := Finset.card_lt_card htss
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hcard' htK hyt
      refine ⟨insert u d₁, ⟨fun s hs => ?_, fun s hs t' ht' => ?_⟩,
        Finset.insert_nonempty u d₁, fun s hs => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
          exact hu
        · exact hd₁.mem_faces hs
      · rcases Finset.mem_insert.mp hs with hsu | hs <;>
          rcases Finset.mem_insert.mp ht' with htu' | ht'
        · rw [hsu, htu']
          exact Or.inl (Finset.Subset.refl _)
        · rw [hsu]
          exact Or.inr ((htop₁ t' ht').trans htu)
        · rw [htu']
          exact Or.inl ((htop₁ s hs).trans htu)
        · exact hd₁.subset_or_subset hs ht'
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
        · exact (htop₁ s hs).trans htu
      · have hx' : x = r • c u + (1 - r) • y := by
          rw [hydef, ← sum_weights_smul hxu, ← sum_weights_smul hcu]
          simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          simp only [w']
          field_simp
          ring
        rw [hx']
        refine (convex_convexHull ℝ _) ?_ ?_ hrpos.le h1r.le (by ring)
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem c (Finset.mem_insert_self u d₁)))
        · exact convexHull_mono (Finset.coe_subset.mpr
            (Finset.image_subset_image (Finset.subset_insert u d₁))) hyd₁

theorem exists_flag_of_mem_openSimplex [DecidableEq E] {u : Finset E} (hu : u ∈ K.faces) {x : E}
    (hx : x ∈ openSimplex u) :
    ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, s ⊆ u) ∧
      x ∈ convexHull ℝ ((d.image c : Finset E) : Set E) :=
  exists_flag_of_mem_openSimplex_aux K hc u.card le_rfl hu hx

theorem convexHull_image_subset [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    {u : Finset E} (htop : ∀ s ∈ d, s ⊆ u) :
    convexHull ℝ ((d.image c : Finset E) : Set E) ⊆ convexHull ℝ (u : Set E) := by
  refine convexHull_min (fun p hp => ?_) (convex_convexHull ℝ _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)

theorem derived_isSubdivision [DecidableEq E] : IsSubdivision (derived K hc) K := by
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived K hc).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact K.convexHull_subset_space (hd.mem_faces hu) (convexHull_image_subset K hc hd htop hxf)
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex K hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_flag_of_mem_openSimplex K hc hu hxu
    exact (derived K hc).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd
  · rintro f ⟨d, hd, hne, rfl⟩
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact ⟨u, hd.mem_faces hu, convexHull_image_subset K hc hd htop⟩

end Derived

theorem centroid_mem_openSimplex {s : Finset E} (hs : s.Nonempty) :
    s.centroid ℝ id ∈ openSimplex s := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun v _ => inv_pos.mpr hcard, ?_, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  · rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.centroidWeights_apply]; rfl

theorem centroid_mem_openSimplex_of_mem_faces (K : Geometry.SimplicialComplex ℝ E) :
    ∀ s ∈ K.faces, s.centroid ℝ id ∈ openSimplex s :=
  fun _ hs => centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)

noncomputable def barycentricSubdivision [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E :=
  derived K (centroid_mem_openSimplex_of_mem_faces K)

theorem barycentricSubdivision_isSubdivision [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    IsSubdivision (barycentricSubdivision K) K :=
  derived_isSubdivision K (centroid_mem_openSimplex_of_mem_faces K)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Derived


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffine ====
section Mod_PiecewiseAffine
open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def IsPiecewiseAffineWithinAt (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set E) (A : ι → E →ᵃ[ℝ] F),
    (∀ i, IsHPolytope (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

def IsPiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, IsPiecewiseAffineWithinAt f s x

theorem interior_iUnion_eq_empty_of_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) (h : ∀ i, interior (C i) = ∅) :
    interior (⋃ i, C i) = ∅ := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, interior (⋃ i ∈ s, C i) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (hC a) ih, h a]
  simpa using key Finset.univ

theorem iUnion_interior_nonempty_mem_nhds {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) {x : X} (hx : (⋃ i, C i) ∈ 𝓝 x) :
    (⋃ i : {i // (interior (C i)).Nonempty}, C i) ∈ 𝓝 x := by
  have hK : IsClosed (⋃ i : {i // (interior (C i)).Nonempty}, C i) :=
    isClosed_iUnion_of_finite fun i => hC i
  have hD : interior (⋃ i : {i // ¬ (interior (C i)).Nonempty}, C i) = ∅ :=
    interior_iUnion_eq_empty_of_finite (fun i => hC i)
      fun i => Set.not_nonempty_iff_eq_empty.mp i.2
  obtain ⟨N, hNsub, hNopen, hxN⟩ := mem_nhds_iff.mp hx
  refine mem_nhds_iff.mpr ⟨N, ?_, hNopen, hxN⟩
  intro y hy
  by_contra hyK
  have hW : IsOpen (N \ ⋃ i : {i // (interior (C i)).Nonempty}, C i) := hNopen.sdiff hK
  have hWsub : N \ (⋃ i : {i // (interior (C i)).Nonempty}, C i) ⊆
      ⋃ i : {i // ¬ (interior (C i)).Nonempty}, C i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hNsub hz.1)
    by_cases hint : (interior (C i)).Nonempty
    · exact absurd (mem_iUnion.mpr ⟨⟨i, hint⟩, hi⟩) hz.2
    · exact mem_iUnion.mpr ⟨⟨i, hint⟩, hi⟩
  have hmem : y ∈ interior (⋃ i : {i // ¬ (interior (C i)).Nonempty}, C i) :=
    interior_maximal hWsub hW ⟨hy, hyK⟩
  rw [hD] at hmem
  exact hmem

theorem linear_injective_of_injOn_of_interior_nonempty {A : E →ᵃ[ℝ] F} {C : Set E}
    (hA : InjOn A C) (hC : (interior C).Nonempty) : Function.Injective A.linear := by
  obtain ⟨x₀, hx₀⟩ := hC
  intro v w hvw
  have hker : A.linear (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  by_contra hne
  have hne' : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hcont : ContinuousAt (fun t : ℝ => x₀ + t • (v - w)) 0 := by fun_prop
  have hmem : {t : ℝ | x₀ + t • (v - w) ∈ interior C} ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set t : ℝ := ε / 2 with ht_def
  have htne : t ≠ 0 := by positivity
  have ht : x₀ + t • (v - w) ∈ interior C := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hval : A (x₀ + t • (v - w)) = A x₀ := by
    have h := A.map_vadd x₀ (t • (v - w))
    rw [vadd_eq_add, vadd_eq_add, map_smul, hker, smul_zero, zero_add, add_comm] at h
    exact h
  have heq : x₀ + t • (v - w) = x₀ := hA (interior_subset ht) (interior_subset hx₀) hval
  have hzero : t • (v - w) = 0 := by simpa using heq
  rcases smul_eq_zero.mp hzero with h | h
  · exact htne h
  · exact hne' h

namespace IsPiecewiseAffineWithinAt

variable {f : E → F} {s t : Set E} {x : E}

theorem congr (hf : IsPiecewiseAffineWithinAt f s x) {g : E → F} (hfg : EqOn g f s) :
    IsPiecewiseAffineWithinAt g s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  exact ⟨ι, hι, C, A, fun i => ⟨(hC i).1, (hC i).2.1,
    fun y hy => (hfg ((hC i).2.1 hy)).trans ((hC i).2.2 hy)⟩, hCx⟩

theorem inter_of_mem_nhds [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x)
    (ht : t ∈ 𝓝 x) : IsPiecewiseAffineWithinAt f (s ∩ t) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  have := hι
  obtain ⟨Q, hQ, hQt, hQx⟩ := exists_isHPolytope_subset_mem_nhds ht
  refine ⟨ι, inferInstance, fun i => C i ∩ Q, A, fun i => ⟨(hC i).1.inter hQ,
    inter_subset_inter (hC i).2.1 hQt, (hC i).2.2.mono inter_subset_left⟩, ?_⟩
  rw [← iUnion_inter]
  exact inter_mem (nhdsWithin_mono x inter_subset_left hCx) (mem_nhdsWithin_of_mem_nhds hQx)

theorem of_inter_of_mem_nhds (hf : IsPiecewiseAffineWithinAt f (s ∩ t) x) (ht : t ∈ 𝓝 x) :
    IsPiecewiseAffineWithinAt f s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  refine ⟨ι, hι, C, A, fun i => ⟨(hC i).1, (hC i).2.1.trans inter_subset_left, (hC i).2.2⟩, ?_⟩
  rwa [nhdsWithin_restrict' s ht]

theorem continuousWithinAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x) :
    ContinuousWithinAt f s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  have := hι
  have hsub : (⋃ i, C i) ⊆ s := iUnion_subset fun i => (hC i).2.1
  have heq : 𝓝[s] x = 𝓝[⋃ i, C i] x := by
    rw [← nhdsWithin_inter_of_mem' hCx, inter_eq_right.mpr hsub]
  have hi : ∀ i, ContinuousWithinAt f (C i) x := by
    intro i
    by_cases hxi : x ∈ C i
    · exact ((A i).continuous_of_finiteDimensional.continuousWithinAt).congr
        (fun y hy => (hC i).2.2 hy) ((hC i).2.2 hxi)
    · exact continuousWithinAt_of_notMem_closure (by rwa [(hC i).1.isClosed.closure_eq])
  change Tendsto f (𝓝[s] x) (𝓝 (f x))
  rw [heq, nhdsWithin_iUnion, tendsto_iSup]
  exact hi

theorem continuousAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x)
    (hs : s ∈ 𝓝 x) : ContinuousAt f x :=
  (continuousWithinAt_iff_continuousAt hs).mp hf.continuousWithinAt

theorem comp [FiniteDimensional ℝ E] {g : F → G} {t : Set F}
    (hg : IsPiecewiseAffineWithinAt g t (f x)) (hf : IsPiecewiseAffineWithinAt f s x) :
    IsPiecewiseAffineWithinAt (g ∘ f) (s ∩ f ⁻¹' t) x := by
  have hcont : ContinuousWithinAt f (s ∩ f ⁻¹' t) x :=
    hf.continuousWithinAt.mono inter_subset_left
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, B, hD, hDx⟩ := hg
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ A p.1 ⁻¹' D p.2,
    fun p => (B p.2).comp (A p.1), fun p => ⟨(hC p.1).1.inter_preimage (hD p.2).1 (A p.1), ?_, ?_⟩,
    ?_⟩
  · intro y hy
    refine ⟨(hC p.1).2.1 hy.1, ?_⟩
    change f y ∈ t
    rw [(hC p.1).2.2 hy.1]
    exact (hD p.2).2.1 hy.2
  · intro y hy
    have hfy : f y = A p.1 y := (hC p.1).2.2 hy.1
    simp only [Function.comp_apply, AffineMap.comp_apply]
    rw [hfy]
    exact (hD p.2).2.2 hy.2
  · have himg : f '' (s ∩ f ⁻¹' t) ⊆ t :=
      (image_mono inter_subset_right).trans (image_preimage_subset f t)
    have hpre : f ⁻¹' (⋃ j, D j) ∈ 𝓝[s ∩ f ⁻¹' t] x :=
      hcont.preimage_mem_nhdsWithin' (nhdsWithin_mono _ himg hDx)
    have hC' : (⋃ i, C i) ∈ 𝓝[s ∩ f ⁻¹' t] x := nhdsWithin_mono _ inter_subset_left hCx
    filter_upwards [hC', hpre] with y hy hy'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
    refine mem_iUnion.mpr ⟨(i, j), hi, ?_⟩
    rw [mem_preimage, ← (hC i).2.2 hi]
    exact hj

end IsPiecewiseAffineWithinAt

theorem isPiecewiseAffineOn_of_affine_of_isHPolytope (A : E →ᵃ[ℝ] F) {P : Set E}
    (hP : IsHPolytope P) : IsPiecewiseAffineOn A P := by
  intro x _
  exact ⟨Unit, inferInstance, fun _ => P, fun _ => A, fun _ => ⟨hP, subset_rfl, fun _ _ => rfl⟩, by
    rw [iUnion_const]
    exact self_mem_nhdsWithin⟩

theorem isPiecewiseAffineOn_of_affine [FiniteDimensional ℝ E] (A : E →ᵃ[ℝ] F) {u : Set E}
    (hu : IsOpen u) : IsPiecewiseAffineOn A u := by
  intro x hx
  obtain ⟨C, hC, hCu, hCx⟩ := exists_isHPolytope_subset_mem_nhds (hu.mem_nhds hx)
  exact ⟨Unit, inferInstance, fun _ => C, fun _ => A, fun _ => ⟨hC, hCu, fun _ _ => rfl⟩, by
    rw [iUnion_const]
    exact mem_nhdsWithin_of_mem_nhds hCx⟩

theorem isPiecewiseAffineOn_id [FiniteDimensional ℝ E] {u : Set E} (hu : IsOpen u) :
    IsPiecewiseAffineOn (id : E → E) u :=
  isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) hu

theorem isPiecewiseAffineOn_of_subsingleton [Subsingleton E] (f : E → F) (u : Set E) :
    IsPiecewiseAffineOn f u := by
  intro x _
  refine ⟨Unit, inferInstance, fun _ => univ, fun _ => AffineMap.const ℝ E (f x),
    fun _ => ⟨IsHPolytope.univ_of_subsingleton, fun y _ => ?_, fun y _ => ?_⟩, by
      rw [iUnion_const]
      exact univ_mem⟩
  · rw [Subsingleton.elim y x]
    assumption
  · rw [Subsingleton.elim y x]
    simp

theorem isPiecewiseAffineOn_of_locally {f : E → F} {u : Set E}
    (h : ∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ IsPiecewiseAffineOn f (u ∩ v)) :
    IsPiecewiseAffineOn f u := by
  intro x hx
  obtain ⟨v, hv, hxv, hfv⟩ := h x hx
  exact (hfv x ⟨hx, hxv⟩).of_inter_of_mem_nhds (hv.mem_nhds hxv)

namespace IsPiecewiseAffineOn

variable {f : E → F} {u : Set E}

theorem mono [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) {v : Set E} (hv : IsOpen v)
    (hvu : v ⊆ u) : IsPiecewiseAffineOn f v := by
  intro x hx
  have h := (hf x (hvu hx)).inter_of_mem_nhds (hv.mem_nhds hx)
  rwa [inter_eq_right.mpr hvu] at h

theorem congr {g : E → F} (hf : IsPiecewiseAffineOn f u) (hfg : EqOn g f u) :
    IsPiecewiseAffineOn g u :=
  fun x hx => (hf x hx).congr hfg

theorem continuousOn [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) :
    ContinuousOn f u :=
  fun x hx => (hf x hx).continuousWithinAt

theorem continuousAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) (hu : IsOpen u)
    {x : E} (hx : x ∈ u) : ContinuousAt f x :=
  (hf x hx).continuousAt (hu.mem_nhds hx)

theorem comp [FiniteDimensional ℝ E] {g : F → G} {v : Set F} (hg : IsPiecewiseAffineOn g v)
    (hf : IsPiecewiseAffineOn f u) : IsPiecewiseAffineOn (g ∘ f) (u ∩ f ⁻¹' v) :=
  fun x hx => (hg (f x) hx.2).comp (hf x hx.1)

theorem symm [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph E E}
    (he : IsPiecewiseAffineOn e e.source) : IsPiecewiseAffineOn e.symm e.target := by
  intro y hy
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := he (e.symm y) (e.map_target hy)
  have := hι
  rw [nhdsWithin_eq_nhds.mpr (e.open_source.mem_nhds (e.map_target hy))] at hCx
  have hlin : ∀ i, (interior (C i)).Nonempty → Function.Injective (A i).linear := by
    intro i hi
    refine linear_injective_of_injOn_of_interior_nonempty ?_ hi
    intro a ha b hb hab
    apply e.injOn ((hC i).2.1 ha) ((hC i).2.1 hb)
    rw [(hC i).2.2 ha, (hC i).2.2 hb]
    exact hab
  have hdec : ∀ i, ∀ p, A i p = (A i).linear p + A i 0 := fun i p => by
    simpa using (A i).map_vadd 0 p
  let T : {i // (interior (C i)).Nonempty} → E ≃ᵃ[ℝ] E := fun i =>
    AffineEquiv.mk' (A i) (LinearEquiv.ofInjectiveEndo (A i).linear (hlin i i.2)) 0 fun p => by
      change A i p = (A i).linear (p - 0) + A i 0
      rw [sub_zero]
      exact hdec i p
  have hT : ∀ i p, T i p = A i p := fun i p => rfl
  refine ⟨{i // (interior (C i)).Nonempty}, inferInstance, fun i => e '' C i,
    fun i => (T i).symm.toAffineMap, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · have himg : e '' C i = T i '' C i := image_congr fun a ha => by rw [hT, ← (hC i).2.2 ha]
    change IsHPolytope (e '' C i)
    rw [himg]
    exact (hC i).1.image_affineEquiv (T i)
  · change e '' C i ⊆ e.target
    rw [← e.image_source_eq_target]
    exact image_mono (hC i).2.1
  · change EqOn e.symm (T i).symm.toAffineMap (e '' C i)
    rintro _ ⟨a, ha, rfl⟩
    rw [e.left_inv ((hC i).2.1 ha), AffineEquiv.coe_toAffineMap]
    have hea : e a = T i a := by rw [hT, ← (hC i).2.2 ha]
    rw [hea, AffineEquiv.symm_apply_apply]
  · change (⋃ i : {i // (interior (C i)).Nonempty}, e '' C i) ∈ 𝓝[e.target] y
    refine mem_nhdsWithin_of_mem_nhds ?_
    rw [← image_iUnion, ← e.right_inv hy, ← e.map_nhds_eq (e.map_target hy)]
    exact image_mem_map (iUnion_interior_nonempty_mem_nhds (fun i => (hC i).1.isClosed) hCx)

end IsPiecewiseAffineOn

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PiecewiseAffine


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Star ====
section Mod_Star
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def closedStar (K : Geometry.SimplicialComplex ℝ E) (x : E) : Set E :=
  ⋃ s ∈ {s ∈ K.faces | x ∈ convexHull ℝ (s : Set E)}, convexHull ℝ (s : Set E)

theorem closedStar_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (x : E) :
    closedStar K x ∈ 𝓝[K.space] x := by
  set B : Set E := ⋃ s ∈ {s ∈ K.faces | x ∉ convexHull ℝ (s : Set E)}, convexHull ℝ (s : Set E)
    with hBdef
  have hB : IsClosed B :=
    ((Set.toFinite K.faces).subset (Set.sep_subset _ _)).isClosed_biUnion fun s _ =>
      (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hxB : x ∉ B := by
    intro h
    rw [hBdef, mem_iUnion₂] at h
    obtain ⟨s, ⟨_, hxs⟩, hx'⟩ := h
    exact hxs hx'
  have hBc : Bᶜ ∈ 𝓝 x := hB.isOpen_compl.mem_nhds hxB
  refine Filter.mem_of_superset (inter_mem_nhdsWithin K.space hBc) ?_
  rintro y ⟨hyK, hyB⟩
  obtain ⟨s, hs, hys⟩ := K.mem_space_iff.mp hyK
  by_cases hxs : x ∈ convexHull ℝ (s : Set E)
  · exact mem_biUnion (s := {s ∈ K.faces | x ∈ convexHull ℝ (s : Set E)})
      (t := fun s => convexHull ℝ (s : Set E)) ⟨hs, hxs⟩ hys
  · exact absurd (mem_biUnion (s := {s ∈ K.faces | x ∉ convexHull ℝ (s : Set E)})
      (t := fun s => convexHull ℝ (s : Set E)) ⟨hs, hxs⟩ hys) hyB

theorem isPiecewiseAffineOn_space_of_forall_face [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) :
    IsPiecewiseAffineOn f K.space := by
  intro x _
  unfold IsPiecewiseAffineWithinAt
  let S : Set (Finset E) := {s ∈ K.faces | x ∈ convexHull ℝ (s : Set E)}
  have hS : S.Finite := (Set.toFinite K.faces).subset (Set.sep_subset _ _)
  have := hS.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  choose A hA using hf
  refine ⟨Fin n, inferInstance, fun i => convexHull ℝ ((e.symm i : Finset E) : Set E),
    fun i => A _ (e.symm i).2.1, fun i => ?_, ?_⟩
  · exact ⟨isHPolytope_convexHull_of_affineIndependent _ (K.indep (e.symm i).2.1),
      K.convexHull_subset_space (e.symm i).2.1, hA _ _⟩
  have hunion : (⋃ i : Fin n, convexHull ℝ ((e.symm i : Finset E) : Set E)) = closedStar K x := by
    rw [closedStar, biUnion_eq_iUnion]
    exact e.symm.surjective.iUnion_comp fun s : S => convexHull ℝ ((s : Finset E) : Set E)
  rw [hunion]
  exact closedStar_mem_nhdsWithin K x

theorem exists_affineMap_eqOn [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (q : E → F) :
    ∃ A : E →ᵃ[ℝ] F, ∀ v ∈ s, A v = q v := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ hti
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  refine ⟨(Finset.univ.affineCombination ℝ fun i : t => q i).comp b.coords, fun v hv => ?_⟩
  have hvb : v = b ⟨v, hst hv⟩ := rfl
  rw [AffineMap.comp_apply]
  conv_lhs => rw [hvb]
  refine Finset.affineCombination_of_eq_one_of_eq_zero _ _ _
    (Finset.mem_univ (⟨v, hst hv⟩ : t)) ?_ ?_
  · rw [b.coords_apply, b.coord_apply_eq]
  · intro j _ hj
    rw [b.coords_apply, b.coord_apply_ne hj]

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Star


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Groupoid ====
section Mod_Groupoid
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable (n : ℕ)

def plPregroupoid : Pregroupoid (EuclideanSpace ℝ (Fin n)) where
  property f u := IsPiecewiseAffineOn f u
  comp hf hg _ _ _ := hg.comp hf
  id_mem := isPiecewiseAffineOn_id isOpen_univ
  locality _ h := isPiecewiseAffineOn_of_locally h
  congr _ hfg hf := hf.congr fun x hx => hfg x hx

def plGroupoid : StructureGroupoid (EuclideanSpace ℝ (Fin n)) := (plPregroupoid n).groupoid

variable {n}

theorem mem_plGroupoid_iff
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} :
    e ∈ plGroupoid n ↔ IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target :=
  mem_groupoid_of_pregroupoid

theorem mem_plGroupoid_of_isPiecewiseAffineOn
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (he : IsPiecewiseAffineOn e e.source) : e ∈ plGroupoid n :=
  mem_plGroupoid_iff.mpr ⟨he, he.symm⟩

theorem ofSet_mem_plGroupoid {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) :
    OpenPartialHomeomorph.ofSet s hs ∈ plGroupoid n :=
  mem_plGroupoid_of_isPiecewiseAffineOn (isPiecewiseAffineOn_id hs)

instance : ClosedUnderRestriction (plGroupoid n) :=
  (closedUnderRestriction_iff_id_le _).mpr <| by
    rw [StructureGroupoid.le_iff]
    rintro e ⟨s, hs, hes⟩
    exact (plGroupoid n).mem_of_eqOnSource (ofSet_mem_plGroupoid hs) hes

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Groupoid


-- ==== DifferentialGeometry.Topology.SimplicialComplex.Incidence ====
section Mod_Incidence
open Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*}


def link [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ K}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro u hut hu
    refine ⟨hu, ht.2.1.mono_right hut, ?_⟩
    exact (K.isRelLowerSet_faces ht.2.2).2 (union_subset_union_right hut)
      (hu.mono subset_union_right)

@[simp]
theorem mem_link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {s t : Finset ι} :
    t ∈ link K s ↔ t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ K := Iff.rfl

theorem link_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    link K s ≤ K := by
  intro t ht
  exact (K.isRelLowerSet_faces ht.2.2).2 subset_union_right ht.1

instance [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
    (s : Finset ι) : Finite (link K s).faces :=
  Set.Finite.to_subtype ((Set.toFinite K.faces).subset (link_le K s))

instance : Finite (⊥ : PreAbstractSimplicialComplex ι).faces :=
  Set.finite_empty.to_subtype

instance (K L : PreAbstractSimplicialComplex ι) [Finite K.faces] [Finite L.faces] :
    Finite (K ⊔ L).faces :=
  ((Set.toFinite K.faces).union (Set.toFinite L.faces)).to_subtype

instance (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
    (L : PreAbstractSimplicialComplex ι) : Finite (K ⊓ L).faces :=
  ((Set.toFinite K.faces).subset Set.inter_subset_left).to_subtype

instance {κ : Type*} [DecidableEq κ] (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
    (f : ι → κ) : Finite (K.map f).faces :=
  ((Set.toFinite K.faces).image (fun s => s.image f)).to_subtype

noncomputable section

variable (K : PreAbstractSimplicialComplex ι) [Finite K.faces]


def facesOfCard (n : ℕ) : Finset (Finset ι) :=
  (Set.toFinite K.faces).toFinset.filter (fun s => s.card = n)

@[simp]
theorem mem_facesOfCard {n : ℕ} {s : Finset ι} :
    s ∈ facesOfCard K n ↔ s ∈ K ∧ s.card = n := by
  classical
  change s ∈ (Set.toFinite K.faces).toFinset.filter (fun s => s.card = n) ↔
    s ∈ K.faces ∧ s.card = n
  simp

@[simp]
theorem facesOfCard_zero : facesOfCard K 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, hcard⟩ := (mem_facesOfCard K).mp hs
  exact (K.isRelLowerSet_faces hs).1.ne_empty (card_eq_zero.mp hcard)


def cofaces [DecidableEq ι] (s : Finset ι) (n : ℕ) : Finset (Finset ι) :=
  (facesOfCard K n).filter (s ⊆ ·)

@[simp]
theorem mem_cofaces [DecidableEq ι] {s t : Finset ι} {n : ℕ} :
    t ∈ cofaces K s n ↔ t ∈ K ∧ t.card = n ∧ s ⊆ t := by
  simp [cofaces, and_assoc]

def linkFaceEquiv [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n) :
    {t // t ∈ facesOfCard (link K s) n} ≃
      {u // u ∈ cofaces K s (s.card + n)} where
  toFun t := ⟨s ∪ t.1, by
    obtain ⟨⟨_, hd, hface⟩, hc⟩ := (mem_facesOfCard (link K s)).mp t.2
    exact (mem_cofaces K).mpr ⟨hface, by rw [card_union_of_disjoint hd, hc],
      subset_union_left⟩⟩
  invFun u := ⟨u.1 \ s, by
    obtain ⟨hface, hc, hsu⟩ := (mem_cofaces K).mp u.2
    have hcard : (u.1 \ s).card = n := by
      rw [card_sdiff_of_subset hsu, hc, Nat.add_sub_cancel_left]
    apply (mem_facesOfCard (link K s)).mpr
    exact ⟨⟨card_pos.mp (by omega), disjoint_sdiff_self_right,
      by simpa only [union_sdiff_of_subset hsu] using hface⟩, hcard⟩⟩
  left_inv t := by
    apply Subtype.ext
    exact union_sdiff_cancel_left ((mem_facesOfCard (link K s)).mp t.2).1.2.1
  right_inv u := by
    apply Subtype.ext
    exact union_sdiff_of_subset ((mem_cofaces K).mp u.2).2.2

@[simp]
theorem linkFaceEquiv_apply [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n)
    (t : {t // t ∈ facesOfCard (link K s) n}) :
    (linkFaceEquiv K s n hn t).1 = s ∪ t.1 := rfl

@[simp]
theorem linkFaceEquiv_symm_apply [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n)
    (u : {u // u ∈ cofaces K s (s.card + n)}) :
    ((linkFaceEquiv K s n hn).symm u).1 = u.1 \ s := rfl


theorem card_facesOfCard_link [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n) :
    (facesOfCard (link K s) n).card = (cofaces K s (s.card + n)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (linkFaceEquiv K s n hn)

theorem sum_card_cofaces [DecidableEq ι] (k n : ℕ) (hk : 0 < k) :
    ∑ s ∈ facesOfCard K k, (cofaces K s n).card =
      n.choose k * (facesOfCard K n).card := by
  classical
  have hcount (t : Finset ι) (ht : t ∈ facesOfCard K n) :
      ((facesOfCard K k).filter (· ⊆ t)) = t.powersetCard k := by
    ext s
    simp only [mem_filter, mem_facesOfCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hs⟩, hst⟩
      exact ⟨hst, hs⟩
    · rintro ⟨hst, hs⟩
      exact ⟨⟨(K.isRelLowerSet_faces ((mem_facesOfCard K).mp ht).1).2 hst
        (card_pos.mp (hs ▸ hk)), hs⟩, hst⟩
  calc
    _ = ∑ t ∈ facesOfCard K n, ((facesOfCard K k).filter (· ⊆ t)).card := by
      exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun s t : Finset ι => s ⊆ t)
    _ = ∑ t ∈ facesOfCard K n, n.choose k := by
      apply sum_congr rfl
      intro t ht
      rw [hcount t ht, card_powersetCard, ((mem_facesOfCard K).mp ht).2]
    _ = _ := by simp [Nat.mul_comm]


theorem sum_card_facesOfCard_link [DecidableEq ι] (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    ∑ s ∈ facesOfCard K k, (facesOfCard (link K s) n).card =
      (k + n).choose k * (facesOfCard K (k + n)).card := by
  calc
    _ = ∑ s ∈ facesOfCard K k, (cofaces K s (k + n)).card := by
      apply sum_congr rfl
      intro s hs
      rw [card_facesOfCard_link K s n hn, ((mem_facesOfCard K).mp hs).2]
    _ = _ := sum_card_cofaces K k (k + n) hk

end

end DifferentialGeometry.Topology.SimplicialComplex
end Mod_Incidence


-- ==== DifferentialGeometry.Topology.SimplicialComplex.MaximalFace ====
section Mod_MaximalFace
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) (s : Finset ι)


def faceCostar : PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K ∧ ¬s ⊆ t}
  isRelLowerSet_faces := by
    intro t ht
    exact ⟨(K.isRelLowerSet_faces ht.1).1, fun u hut hu ↦
      ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, fun hsu ↦ ht.2 (hsu.trans hut)⟩⟩


@[simp]
theorem mem_faceCostar (t : Finset ι) : t ∈ faceCostar K s ↔ t ∈ K ∧ ¬s ⊆ t := Iff.rfl


theorem faceCostar_le : faceCostar K s ≤ K := fun _ h ↦ h.1


theorem notMem_faceCostar_self : s ∉ faceCostar K s := fun h ↦ h.2 (Finset.Subset.refl _)

theorem faceCostar_faces_eq_diff_singleton (hs : s ∈ K) (hmax : IsMax (⟨s, hs⟩ : K.faces)) :
    (faceCostar K s).faces = K.faces \ {s} := by
  ext t
  constructor
  · rintro ⟨ht, hst⟩
    exact ⟨ht, fun he ↦ hst (by rw [Set.mem_singleton_iff.mp he])⟩
  · rintro ⟨ht, hts⟩
    refine ⟨ht, fun hst ↦ hts ?_⟩
    have hts' : t ⊆ s := hmax (show (⟨s, hs⟩ : K.faces) ≤ ⟨t, ht⟩ from hst)
    exact Finset.Subset.antisymm hts' hst


instance finite_faceCostar_faces [Finite K.faces] : Finite (faceCostar K s).faces :=
  Finite.of_injective (fun t : (faceCostar K s).faces ↦ (⟨t.val, t.prop.1⟩ : K.faces))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : K.faces ↦ t.val) h))


theorem card_faceCostar_lt [Finite K.faces] (hs : s ∈ K) :
    Nat.card (faceCostar K s).faces < Nat.card K.faces := by
  let := Fintype.ofFinite K.faces
  let := Fintype.ofFinite (faceCostar K s).faces
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective
    (fun t : (faceCostar K s).faces ↦ (⟨t.val, t.prop.1⟩ : K.faces))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : K.faces ↦ t.val) h))
  intro h
  obtain ⟨t, ht⟩ := h ⟨s, hs⟩
  have he : t.val = s := congrArg Subtype.val ht
  apply t.prop.2
  rw [he]

section Geometry

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)

def geometricFaceCostar : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := faceCostar K.toPreAbstractSimplicialComplex s
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1


@[simp]
theorem geometricFaceCostar_toPreAbstractSimplicialComplex :
    (geometricFaceCostar K s).toPreAbstractSimplicialComplex =
      faceCostar K.toPreAbstractSimplicialComplex s := rfl


theorem geometricFaceCostar_le : geometricFaceCostar K s ≤ K := fun _ h ↦ h.1


instance finite_geometricFaceCostar_faces [Finite K.faces] : Finite (geometricFaceCostar K s).faces :=
  finite_faceCostar_faces K.toPreAbstractSimplicialComplex s

theorem space_geometricFaceCostar_union (hs : s ∈ K.facets) :
    K.space = (geometricFaceCostar K s).space ∪ convexHull 𝕜 (s : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    by_cases hst : s ⊆ t
    · exact Or.inr ((hs.2 ht hst) ▸ hxt)
    · exact Or.inl (Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ⟨ht, hst⟩, hxt⟩)
  · rintro (hx | hx)
    · obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ht.1, hxt⟩
    · exact Geometry.SimplicialComplex.convexHull_subset_space hs.1 hx

end Geometry

end DifferentialGeometry.Topology.SimplicialComplex
end
end Mod_MaximalFace


-- ==== DifferentialGeometry.Topology.SimplicialComplex.GeometricLink ====
section Mod_GeometricLink
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E] (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)


def geometricLink : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := link K.toPreAbstractSimplicialComplex s
  indep ht := K.indep (link_le K.toPreAbstractSimplicialComplex s ht)
  inter_subset_convexHull ht hu := K.inter_subset_convexHull
    (link_le K.toPreAbstractSimplicialComplex s ht)
    (link_le K.toPreAbstractSimplicialComplex s hu)


@[simp]
theorem geometricLink_toPreAbstractSimplicialComplex :
    (geometricLink K s).toPreAbstractSimplicialComplex = link K.toPreAbstractSimplicialComplex s := rfl


theorem geometricLink_le : geometricLink K s ≤ K := link_le K.toPreAbstractSimplicialComplex s


instance finite_geometricLink_faces [Finite K.faces] : Finite (geometricLink K s).faces :=
  inferInstanceAs (Finite (link K.toPreAbstractSimplicialComplex s).faces)


theorem mem_geometricLink_singleton (p : E) (t : Finset E) :
    t ∈ (geometricLink K {p}).faces ↔ t.Nonempty ∧ p ∉ t ∧ insert p t ∈ K.faces := by
  change (t.Nonempty ∧ Disjoint {p} t ∧ {p} ∪ t ∈ K.faces) ↔ _
  simp only [Finset.disjoint_singleton_left, Finset.singleton_union]


theorem geometricLink_singleton_le_costar (p : E) :
    geometricLink K {p} ≤ geometricFaceCostar K {p} := by
  intro t ht
  refine ⟨geometricLink_le K {p} ht, ?_⟩
  have hp := (mem_geometricLink_singleton K p t).mp ht |>.2.1
  simpa only [Finset.singleton_subset_iff] using hp


theorem geometricLink_singleton_space_subset_costar (p : E) :
    (geometricLink K {p}).space ⊆ (geometricFaceCostar K {p}).space := by
  intro x hx
  obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr
    ⟨t, geometricLink_singleton_le_costar K p ht, hx⟩

end DifferentialGeometry.Topology.SimplicialComplex
end
end Mod_GeometricLink


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron ====
section Mod_Polyhedron
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPLHomeomorphOn (f : E → F) (P : Set E) (Q : Set F) : Prop :=
  BijOn f P Q ∧ IsPiecewiseAffineOn f P ∧ IsPiecewiseAffineOn (Function.invFunOn f P) Q

theorem isHPolytope_stdSimplex (ι : Type) [Fintype ι] : IsHPolytope (stdSimplex ℝ ι) := by
  refine ⟨isCompact_stdSimplex ℝ ι, ι ⊕ Bool, inferInstance,
    Sum.elim (fun i => -(LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ))
      (fun b => if b then ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
        else -∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)),
    Sum.elim (fun _ => 0) (fun b => if b then 1 else -1), ?_⟩
  ext x
  simp only [stdSimplex, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.neg_apply, LinearMap.proj_apply, Bool.forall_bool, Bool.false_eq_true, if_false,
    if_true, LinearMap.sum_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun i => by linarith [h0 i], h1.ge, h1.le⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun i => by linarith [h0 i], le_antisymm h2 h1⟩

theorem isPLHomeomorphOn_id_of_isHPolytope {P : Set E} (hP : IsHPolytope P) :
    IsPLHomeomorphOn (id : E → E) P P :=
  ⟨bijOn_id P, isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ E) hP,
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ E) hP).congr
      fun _ hy => (bijOn_id P).invOn_invFunOn.1 hy⟩

def stdSimplexBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ i, x i = 0}

def IsPLBall (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 1) → ℝ) → E, IsPLHomeomorphOn f (stdSimplex ℝ (Fin (n + 1))) P

def IsPLSphere (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 2) → ℝ) → E, IsPLHomeomorphOn f (stdSimplexBoundary (n + 1)) P

theorem IsPLBall.nonempty {n : ℕ} {P : Set E} (hP : IsPLBall n P) : P.Nonempty := by
  obtain ⟨f, hf⟩ := hP
  exact ⟨f (Pi.single (0 : Fin (n + 1)) 1), hf.1.mapsTo (single_mem_stdSimplex ℝ _)⟩

theorem IsPLSphere.nonempty {n : ℕ} {P : Set E} (hP : IsPLSphere n P) : P.Nonempty := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨f (Pi.single (0 : Fin (n + 2)) 1), hf.1.mapsTo ⟨single_mem_stdSimplex ℝ _, 1, ?_⟩⟩
  simp

theorem isPLBall_stdSimplex (n : ℕ) : IsPLBall n (stdSimplex ℝ (Fin (n + 1))) :=
  ⟨id, isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_stdSimplex _)⟩

open Classical in
def IsCombinatorialManifold : ℕ → Geometry.SimplicialComplex ℝ E → Prop
  | 0, K => ∀ v, {v} ∈ K.faces → (SimplicialComplex.geometricLink K {v}).faces = ∅
  | n + 1, K => ∀ v, {v} ∈ K.faces → IsPLSphere n (SimplicialComplex.geometricLink K {v}).space

universe u

open Classical in
def CombinatorialManifoldPLStructure (n : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))), Finite K.faces →
    IsCombinatorialManifold n K →
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) K.space,
      letI := C
      HasGroupoid K.space (plGroupoid n) ∧
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) K.space,
        IsPiecewiseAffineOn (fun p => if h : p ∈ K.space then e ⟨p, h⟩ else 0)
          (Subtype.val '' e.source) ∧
        IsPiecewiseAffineOn (fun y => ((e.symm y : K.space) : EuclideanSpace ℝ (Fin N))) e.target

structure PLTriangulation (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] where
  ambientDim : ℕ
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin ambientDim))
  finite_faces : Finite complex.faces
  map : EuclideanSpace ℝ (Fin ambientDim) → X
  bijOn : BijOn map complex.space univ
  continuousOn : ContinuousOn map complex.space
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm) e.target

def PLManifoldTriangulation (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [Nonempty X] (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    letI := C
    ∃ T : PLTriangulation n X, IsCombinatorialManifold n T.complex

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Polyhedron


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap ====
section Mod_SimplicialMap
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
noncomputable def carrierFace (K : Geometry.SimplicialComplex ℝ E) (x : E) : Finset E :=
  if h : x ∈ K.space then Classical.choose (exists_face_mem_openSimplex K h) else ∅

theorem carrierFace_spec {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces ∧ x ∈ openSimplex (carrierFace K x) := by
  rw [carrierFace, dif_pos hx]
  exact Classical.choose_spec (exists_face_mem_openSimplex K hx)

theorem carrierFace_mem {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces :=
  (carrierFace_spec hx).1

theorem mem_openSimplex_carrierFace {K : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ K.space) : x ∈ openSimplex (carrierFace K x) :=
  (carrierFace_spec hx).2

theorem mem_convexHull_carrierFace {K : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ K.space) : x ∈ convexHull ℝ ((carrierFace K x : Finset E) : Set E) :=
  openSimplex_subset_convexHull _ (mem_openSimplex_carrierFace hx)

theorem carrierFace_subset {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hxs : x ∈ convexHull ℝ (s : Set E)) :
    carrierFace K x ⊆ s :=
  face_subset_of_mem_openSimplex_of_mem_convexHull K (carrierFace_mem hx) hs
    (mem_openSimplex_carrierFace hx) hxs

theorem weights_eq_of_subset [DecidableEq E] {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∀ v ∈ s, weights s x v = if v ∈ t then weights t x v else 0 := by
  have hxs : x ∈ convexHull ℝ (s : Set E) := convexHull_mono (Finset.coe_subset.mpr hts) hxt
  refine weights_eq hs hxs ?_ ?_
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights hxt
  · simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights_smul hxt

theorem weights_eq_of_subset_of_mem {s t : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hts : t ⊆ s) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hv : v ∈ t) :
    weights s x v = weights t x v := by
  classical
  rw [weights_eq_of_subset hs hts hxt v (hts hv), if_pos hv]

theorem weights_eq_zero_of_subset_of_notMem {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hvs : v ∈ s) (hvt : v ∉ t) :
    weights s x v = 0 := by
  classical
  rw [weights_eq_of_subset hs hts hxt v hvs, if_neg hvt]

noncomputable def simplicialMap (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) (x : E) : F :=
  ∑ v ∈ carrierFace K x, weights (carrierFace K x) x v • φ v

theorem simplicialMap_eq_of_mem (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) :
    simplicialMap K φ x = ∑ v ∈ s, weights s x v • φ v := by
  classical
  have hx : x ∈ K.space := K.convexHull_subset_space hs hxs
  have hts := carrierFace_subset hx hs hxs
  have hxt := mem_convexHull_carrierFace hx
  unfold simplicialMap
  symm
  refine (Finset.sum_subset hts fun v hv hvt => ?_).symm.trans ?_
  · rw [weights_eq_zero_of_subset_of_notMem (K.indep hs) hts hxt hv hvt, zero_smul]
  · exact Finset.sum_congr rfl fun v hv => by
      rw [weights_eq_of_subset_of_mem (K.indep hs) hts hxt hv]

theorem simplicialMap_vertex (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {v : E}
    (hv : {v} ∈ K.faces) : simplicialMap K φ v = φ v := by
  have hmem : v ∈ convexHull ℝ (({v} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))
  rw [simplicialMap_eq_of_mem K φ hv hmem]
  have h1 : weights {v} v v = 1 := by
    have := sum_weights hmem
    rwa [Finset.sum_singleton] at this
  rw [Finset.sum_singleton, h1, one_smul]

theorem exists_affineMap_eqOn_simplicialMap [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ A : E →ᵃ[ℝ] F, EqOn (simplicialMap K φ) A (convexHull ℝ (s : Set E)) := by
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn (K.indep hs) φ
  refine ⟨A, fun x hx => ?_⟩
  rw [simplicialMap_eq_of_mem K φ hs hx]
  have hw := sum_weights hx
  have h1 : ∑ v ∈ s, weights s x v • v = s.affineCombination ℝ id (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s id (weights s x) hw).symm
  have h2 : ∑ v ∈ s, weights s x v • A v = s.affineCombination ℝ (A ∘ id) (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s (A ∘ id) (weights s x) hw).symm
  calc ∑ v ∈ s, weights s x v • φ v
      = ∑ v ∈ s, weights s x v • A v := Finset.sum_congr rfl fun v hv => by rw [hA v hv]
    _ = A (∑ v ∈ s, weights s x v • v) := by
        rw [h1, h2, Finset.map_affineCombination s id (weights s x) hw A]
    _ = A x := by rw [sum_weights_smul hx]

theorem isPiecewiseAffineOn_simplicialMap [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (φ : E → F) :
    IsPiecewiseAffineOn (simplicialMap K φ) K.space :=
  isPiecewiseAffineOn_space_of_forall_face K fun _ hs =>
    exists_affineMap_eqOn_simplicialMap K φ hs

theorem simplicialMap_mem_convexHull_image [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (φ : E → F) {s : Finset E} (hs : s ∈ K.faces) {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) :
    simplicialMap K φ x ∈ convexHull ℝ ((s.image φ : Finset F) : Set F) := by
  rw [simplicialMap_eq_of_mem K φ hs hxs]
  exact (convex_convexHull ℝ _).sum_mem (fun v hv => weights_nonneg hxs hv) (sum_weights hxs)
    fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hv))

theorem simplicialMap_mapsTo [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F) (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    MapsTo (simplicialMap K φ) K.space L.space := fun _ hx =>
  L.convexHull_subset_space (hφ _ (carrierFace_mem hx))
    (simplicialMap_mem_convexHull_image K φ (carrierFace_mem hx) (mem_convexHull_carrierFace hx))

theorem simplicialMap_simplicialMap [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F) (ψ : F → E)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) (hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v)
    {x : E} (hx : x ∈ K.space) : simplicialMap L ψ (simplicialMap K φ x) = x := by
  classical
  have hs : carrierFace K x ∈ K.faces := carrierFace_mem hx
  have hxs : x ∈ convexHull ℝ ((carrierFace K x : Finset E) : Set E) :=
    mem_convexHull_carrierFace hx
  set s := carrierFace K x with hsdef
  have hinj : ∀ v ∈ s, ∀ w ∈ s, φ v = φ w → v = w := fun v hv w hw h => by
    rw [← hψφ s hs v hv, ← hψφ s hs w hw, h]
  have ht : s.image φ ∈ L.faces := hφ s hs
  have hfx : simplicialMap K φ x = ∑ v ∈ s, weights s x v • φ v :=
    simplicialMap_eq_of_mem K φ hs hxs
  have hfxt : simplicialMap K φ x ∈ convexHull ℝ ((s.image φ : Finset F) : Set F) :=
    simplicialMap_mem_convexHull_image K φ hs hxs
  have hwt : ∀ u ∈ s.image φ, weights (s.image φ) (simplicialMap K φ x) u = weights s x (ψ u) := by
    refine weights_eq (L.indep ht) hfxt ?_ ?_
    · rw [Finset.sum_image hinj, ← sum_weights hxs]
      exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]
    · rw [Finset.sum_image hinj, hfx]
      exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]
  rw [simplicialMap_eq_of_mem L ψ ht hfxt, Finset.sum_congr rfl fun u hu => by rw [hwt u hu],
    Finset.sum_image hinj]
  conv_rhs => rw [← sum_weights_smul hxs]
  exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]

theorem isPLHomeomorphOn_simplicialMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces] (φ : E → F) (ψ : F → E)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) (hψ : ∀ t ∈ L.faces, t.image ψ ∈ K.faces)
    (hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v) (hφψ : ∀ t ∈ L.faces, ∀ u ∈ t, φ (ψ u) = u) :
    IsPLHomeomorphOn (simplicialMap K φ) K.space L.space := by
  have hinv : InvOn (simplicialMap L ψ) (simplicialMap K φ) K.space L.space :=
    ⟨fun _ hx => simplicialMap_simplicialMap K L φ ψ hφ hψφ hx,
      fun _ hy => simplicialMap_simplicialMap L K ψ φ hψ hφψ hy⟩
  have hbij : BijOn (simplicialMap K φ) K.space L.space :=
    hinv.bijOn (simplicialMap_mapsTo K L φ hφ) (simplicialMap_mapsTo L K ψ hψ)
  refine ⟨hbij, isPiecewiseAffineOn_simplicialMap K φ,
    (isPiecewiseAffineOn_simplicialMap L ψ).congr fun y hy => ?_⟩
  have h1 := hbij.invOn_invFunOn
  exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (simplicialMap_mapsTo L K ψ hψ hy)
    ((h1.2 hy).trans (hinv.2 hy).symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplicialMap


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Cone ====
section Mod_Cone
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsRadiallyInjective (p : E) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → y = p + t • (x - p) → y = x

theorem add_smul_sub_eq_combo (p x : E) (s : ℝ) : p + s • (x - p) = (1 - s) • p + s • x := by
  simp only [sub_smul, one_smul, smul_sub]
  abel

theorem IsRadiallyInjective.eq_of_add_smul_eq {p : E} {S : Set E}
    (hS : IsRadiallyInjective p S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hxy : p + s • (x - p) = p + t • (y - p)) : x = y := by
  have heq : s • (x - p) = t • (y - p) := add_left_cancel hxy
  have h := congrArg (fun v : E => t⁻¹ • v) heq
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
  apply (hS x hx y hy (s / t) (div_pos hs ht) ?_).symm
  rw [div_eq_inv_mul, h, add_sub_cancel]

theorem exists_ray_mem_convexHull_of_mem_convexHull_insert [DecidableEq E] {p : E}
    {τ : Finset E} {w : E} (hw : w ∈ convexHull ℝ ((insert p τ : Finset E) : Set E))
    (hwp : w ≠ p) : ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E) := by
  by_cases hpτ : p ∈ τ
  · rw [Finset.insert_eq_of_mem hpτ] at hw
    exact ⟨1, one_pos, by rwa [one_smul, add_sub_cancel]⟩
  obtain ⟨μ, hμ₀, hμ₁, hμw⟩ := mem_convexHull_iff_exists_weights.mp hw
  rw [Finset.sum_insert hpτ] at hμ₁ hμw
  have hτ₀ : 0 ≤ ∑ v ∈ τ, μ v :=
    Finset.sum_nonneg fun v hv => hμ₀ v (Finset.mem_insert_of_mem hv)
  have hlt : μ p < 1 := by
    refine lt_of_le_of_ne (by linarith) fun h1 => hwp ?_
    have hzero : ∀ v ∈ τ, μ v = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
      linarith
    rw [← hμw, h1, one_smul, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
      add_zero]
  set s : ℝ := (1 - μ p)⁻¹ with hs
  have hs_pos : 0 < s := inv_pos.mpr (by linarith)
  have hs1 : s * (1 - μ p) = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨s, hs_pos, mem_convexHull_iff_exists_weights.mpr ⟨fun v => s * μ v,
    fun v hv => mul_nonneg hs_pos.le (hμ₀ v (Finset.mem_insert_of_mem hv)), ?_, ?_⟩⟩
  · rw [← Finset.mul_sum]
    have : ∑ v ∈ τ, μ v = 1 - μ p := by linarith
    rw [this, hs1]
  · have h1 : s • (1 - μ p) • p = p := by rw [smul_smul, hs1, one_smul]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← hμw]
    calc s • ∑ v ∈ τ, μ v • v
        = p - s • (1 - μ p) • p + s • ∑ v ∈ τ, μ v • v := by rw [h1, sub_self, zero_add]
      _ = p + s • (μ p • p + ∑ v ∈ τ, μ v • v - p) := by
          simp only [smul_sub, smul_add, sub_smul, one_smul]
          abel

theorem ne_of_mem_of_notMem_of_radial {p x y : E} {S : Set E} (hx : x ∈ S) (hp : p ∉ S)
    {t : ℝ} (ht : 0 < t) (hy : y = p + t • (x - p)) : y ≠ p := by
  intro hyp
  have h0 : t • (x - p) = 0 := by
    have h := congrArg (fun z => z - p) hy
    simp only [hyp, sub_self, add_sub_cancel_left] at h
    exact h.symm
  rcases smul_eq_zero.mp h0 with h | h
  · exact ht.ne' h
  · exact hp (sub_eq_zero.mp h ▸ hx)

open Classical in
noncomputable def radialRatio (p : E) (S : Set E) (w : E) : ℝ :=
  if h : ∃ t : ℝ, 0 < t ∧ p + t • (w - p) ∈ S then Classical.choose h else 1

noncomputable def radialProj (p : E) (S : Set E) (w : E) : E :=
  p + radialRatio p S w • (w - p)

theorem radialRatio_pos (p : E) (S : Set E) (w : E) : 0 < radialRatio p S w := by
  unfold radialRatio
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

theorem radialProj_mem {p : E} {S : Set E} {w : E}
    (h : ∃ t : ℝ, 0 < t ∧ p + t • (w - p) ∈ S) : radialProj p S w ∈ S := by
  unfold radialProj radialRatio
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

theorem radialProj_sub (p : E) (S : Set E) (w : E) :
    radialProj p S w - p = radialRatio p S w • (w - p) := by
  rw [radialProj, add_sub_cancel_left]

theorem IsRadiallyInjective.eq_radialProj {p : E} {S : Set E} (hS : IsRadiallyInjective p S)
    {w : E} {t : ℝ} (ht : 0 < t) (hmem : p + t • (w - p) ∈ S) :
    p + t • (w - p) = radialProj p S w := by
  have hr := radialProj_mem ⟨t, ht, hmem⟩
  have hpos := radialRatio_pos p S w
  refine hS _ hr _ hmem (t / radialRatio p S w) (div_pos ht hpos) ?_
  rw [radialProj_sub, smul_smul, div_mul_cancel₀ _ hpos.ne']

theorem IsRadiallyInjective.radialRatio_eq {p : E} {S : Set E} (hS : IsRadiallyInjective p S)
    {w : E} (hw : w ≠ p) {t : ℝ} (ht : 0 < t) (hmem : p + t • (w - p) ∈ S) :
    radialRatio p S w = t := by
  have h := hS.eq_radialProj ht hmem
  rw [radialProj, add_right_inj] at h
  have h' : (t - radialRatio p S w) • (w - p) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h' with h0 | h0
  · exact (sub_eq_zero.mp h0).symm
  · exact absurd (sub_eq_zero.mp h0) hw

theorem IsRadiallyInjective.radialProj_eq_self {p : E} {S : Set E}
    (hS : IsRadiallyInjective p S) {w : E} (hw : w ∈ S) : radialProj p S w = w := by
  have h := hS.eq_radialProj one_pos (by rwa [one_smul, add_sub_cancel])
  rw [one_smul, add_sub_cancel] at h
  exact h.symm

structure IsConeBase (p : E) (L : Geometry.SimplicialComplex ℝ E) : Prop where
  notMem_space : p ∉ L.space
  indep : ∀ σ ∈ L.faces, AffineIndependent ℝ ((↑) : (insert p (σ : Set E) : Set E) → E)
  radial : IsRadiallyInjective p L.space

theorem mem_openSimplex_singleton (p : E) : p ∈ openSimplex ({p} : Finset E) :=
  ⟨fun _ => 1, fun _ _ => one_pos, by simp, by simp⟩

theorem mem_of_mem_convexHull_of_singleton_mem (K : Geometry.SimplicialComplex ℝ E) {p : E}
    (hp : {p} ∈ K.faces) {t : Finset E} (ht : t ∈ K.faces)
    (h : p ∈ convexHull ℝ (t : Set E)) : p ∈ t :=
  Finset.singleton_subset_iff.mp
    (face_subset_of_mem_openSimplex_of_mem_convexHull K hp ht (mem_openSimplex_singleton p) h)

theorem notMem_convexHull_of_affineIndependent_insert [DecidableEq E] {p : E} {σ : Finset E}
    (hpσ : p ∉ σ) (h : AffineIndependent ℝ ((↑) : {x // x ∈ (insert p σ : Finset E)} → E)) :
    p ∉ convexHull ℝ (σ : Set E) := fun hmem =>
  hpσ (mem_of_mem_convexHull_of_affineIndependent h (Finset.subset_insert p σ)
    (Finset.mem_insert_self p σ) hmem)

section Link

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}

theorem notMem_geometricLink_space :
    p ∉ (SimplicialComplex.geometricLink K {p}).space := by
  intro h
  obtain ⟨σ, hσ, hpσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp h
  obtain ⟨-, hpσ', hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
  exact notMem_convexHull_of_affineIndependent_insert hpσ' (K.indep hins) hpσ

theorem mem_convexHull_insert_of_mem_geometricLink_space {x : E}
    (hx : x ∈ (SimplicialComplex.geometricLink K {p}).space) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : p + t • (x - p) ∈ K.space := by
  obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨-, -, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
  refine K.convexHull_subset_space hins ?_
  rw [add_smul_sub_eq_combo]
  refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_)
    (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hxσ)
    (by linarith) ht0 (by ring)
  exact Finset.mem_coe.mpr (Finset.mem_insert_self p σ)

theorem not_radial_lt_one_geometricLink {x y : E}
    (hx : x ∈ (SimplicialComplex.geometricLink K {p}).space)
    (hy : y ∈ (SimplicialComplex.geometricLink K {p}).space) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hyx : y = p + t • (x - p)) : False := by
  obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨σ', hσ', hyσ'⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
  obtain ⟨-, hpσ, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
  obtain ⟨-, hpσ', hins'⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ').mp hσ'
  have hpins : p ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))
  have hxins : x ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hxσ
  have hyins : y ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) := by
    rw [hyx, add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpins hxins (by linarith) ht0.le (by ring)
  have hyK : y ∈ K.space := K.convexHull_subset_space hins hyins
  obtain ⟨u, hu, hyu⟩ := exists_face_mem_openSimplex K hyK
  have hu₁ : u ⊆ insert p σ :=
    face_subset_of_mem_openSimplex_of_mem_convexHull K hu hins hyu hyins
  have hu₂ : u ⊆ σ' := face_subset_of_mem_openSimplex_of_mem_convexHull K hu
    (SimplicialComplex.geometricLink_le K {p} hσ') hyu hyσ'
  have hpu : p ∉ u := fun h => hpσ' (hu₂ h)
  have huσ : u ⊆ σ := fun v hv => by
    rcases Finset.mem_insert.mp (hu₁ hv) with h | h
    · exact absurd (h ▸ hv) hpu
    · exact h
  have hyσ : y ∈ convexHull ℝ (σ : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr huσ) (openSimplex_subset_convexHull u hyu)
  have hzero : weights (insert p σ) y p = 0 :=
    weights_eq_zero_of_subset_of_notMem (K.indep hins) (Finset.subset_insert p σ) hyσ
      (Finset.mem_insert_self p σ) hpσ
  let w : E → ℝ := fun v => if v = p then 1 - t else t * weights σ x v
  have hw : ∀ v ∈ σ, w v = t * weights σ x v := fun v hv => by
    simp only [w, if_neg (ne_of_mem_of_not_mem hv hpσ)]
  have hw₁ : ∑ v ∈ insert p σ, w v = 1 := by
    rw [Finset.sum_insert hpσ, Finset.sum_congr rfl hw, ← Finset.mul_sum, sum_weights hxσ]
    simp [w]
  have hwy : ∑ v ∈ insert p σ, w v • v = y := by
    rw [Finset.sum_insert hpσ, Finset.sum_congr rfl fun v hv => by rw [hw v hv]]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, sum_weights_smul hxσ, hyx, add_smul_sub_eq_combo]
    simp [w]
  have := weights_eq (K.indep hins) hyins hw₁ hwy p (Finset.mem_insert_self p σ)
  rw [hzero] at this
  simp only [w, if_true] at this
  linarith

theorem isRadiallyInjective_geometricLink :
    IsRadiallyInjective p (SimplicialComplex.geometricLink K {p}).space := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with h | h | h
  · exact (not_radial_lt_one_geometricLink K hx hy ht h hyx).elim
  · rw [hyx, h, one_smul, add_sub_cancel]
  · have hxy : x = p + t⁻¹ • (y - p) := by
      rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (not_radial_lt_one_geometricLink K hy hx (inv_pos.mpr ht)
      (inv_lt_one_of_one_lt₀ h) hxy).elim

theorem isConeBase_geometricLink :
    IsConeBase p (SimplicialComplex.geometricLink K {p}) where
  notMem_space := notMem_geometricLink_space K
  indep σ hσ := by
    obtain ⟨-, -, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
    have h : AffineIndependent ℝ ((↑) : ((insert p σ : Finset E) : Set E) → E) := K.indep hins
    rwa [Finset.coe_insert] at h
  radial := isRadiallyInjective_geometricLink K

theorem exists_ray_mem_geometricLink_space_of_mem_closedStar (hp : {p} ∈ K.faces) {y : E}
    (hy : y ∈ closedStar K p) (hyp : y ≠ p) :
    ∃ s : ℝ, 0 < s ∧ p + s • (y - p) ∈ (SimplicialComplex.geometricLink K {p}).space := by
  obtain ⟨t, ⟨ht, hpt⟩, hyt⟩ := mem_iUnion₂.mp hy
  have hpt' : p ∈ t := mem_of_mem_convexHull_of_singleton_mem K hp ht hpt
  rw [← Finset.insert_erase hpt'] at hyt
  obtain ⟨s, hs, hmem⟩ := exists_ray_mem_convexHull_of_mem_convexHull_insert hyt hyp
  refine ⟨s, hs, Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p, ?_, hmem⟩⟩
  refine (SimplicialComplex.mem_geometricLink_singleton K p _).mpr
    ⟨?_, Finset.notMem_erase p t, by rwa [Finset.insert_erase hpt']⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.coe_empty, convexHull_empty] at hmem
  exact hmem

theorem exists_ray_mem_geometricLink_space [Finite K.faces] (hp : {p} ∈ K.faces) {x : E}
    (hxK : ∀ t : ℝ, 0 < t → t ≤ 1 → p + t • (x - p) ∈ K.space) (hxp : x ≠ p) :
    ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ (SimplicialComplex.geometricLink K {p}).space := by
  have hstar := closedStar_mem_nhdsWithin K p
  have htend : Filter.Tendsto (fun t : ℝ => p + t • (x - p)) (𝓝[>] 0) (𝓝[K.space] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ => p + t • (x - p) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact hxK t ht.1 ht.2.le
  obtain ⟨t, ht, hmem⟩ := (htend.eventually_mem hstar).and eventually_mem_nhdsWithin |>.exists
  have hyp : p + t • (x - p) ≠ p := by
    intro h
    have h0 : t • (x - p) = 0 := by
      have h' := congrArg (fun z => z - p) h
      simp only [sub_self, add_sub_cancel_left] at h'
      exact h'
    rcases smul_eq_zero.mp h0 with h | h
    · exact (ne_of_gt hmem) h
    · exact hxp (sub_eq_zero.mp h)
  obtain ⟨s, hs, hmem'⟩ := exists_ray_mem_geometricLink_space_of_mem_closedStar K hp ht hyp
  refine ⟨s * t, mul_pos hs hmem, ?_⟩
  rw [add_sub_cancel_left, smul_smul] at hmem'
  exact hmem'

end Link

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Cone


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.ConeComplex ====
section Mod_ConeComplex
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Combo

variable [DecidableEq E]

theorem exists_combo_of_mem_convexHull_insert {p : E} {σ : Finset E} (hpσ : p ∉ σ) {x : E}
    (hx : x ∈ convexHull ℝ ((insert p σ : Finset E) : Set E)) :
    x = p ∨ ∃ z ∈ convexHull ℝ (σ : Set E), ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ x = p + s • (z - p) := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := mem_convexHull_iff_exists_weights.mp hx
  rw [Finset.sum_insert hpσ] at hμ₁ hμx
  have hτ₀ : 0 ≤ ∑ v ∈ σ, μ v :=
    Finset.sum_nonneg fun v hv => hμ₀ v (Finset.mem_insert_of_mem hv)
  by_cases h1 : μ p = 1
  · left
    have hzero : ∀ v ∈ σ, μ v = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
      linarith
    rw [← hμx, h1, one_smul, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
      add_zero]
  right
  have hlt : μ p < 1 := lt_of_le_of_ne (by linarith) h1
  have hs : 0 < 1 - μ p := by linarith
  refine ⟨∑ v ∈ σ, ((1 - μ p)⁻¹ * μ v) • v, ?_, 1 - μ p, hs, ?_, ?_⟩
  · refine (convex_convexHull ℝ _).sum_mem
      (fun v hv => mul_nonneg (inv_pos.mpr hs).le (hμ₀ v (Finset.mem_insert_of_mem hv))) ?_
      fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    rw [← Finset.mul_sum]
    have : ∑ v ∈ σ, μ v = 1 - μ p := by linarith
    rw [this, inv_mul_cancel₀ hs.ne']
  · linarith [hμ₀ p (Finset.mem_insert_self p σ)]
  · rw [smul_sub, Finset.smul_sum]
    simp_rw [smul_smul, mul_inv_cancel_left₀ hs.ne']
    rw [← hμx]
    simp only [sub_smul, one_smul]
    abel

theorem mem_convexHull_insert_of_combo {p : E} {σ : Finset E} {z : E}
    (hz : z ∈ convexHull ℝ (σ : Set E)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    p + s • (z - p) ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) := by
  rw [add_smul_sub_eq_combo]
  refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_)
    (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hz) (by linarith) hs0
    (by ring)
  exact Finset.mem_coe.mpr (Finset.mem_insert_self p σ)

end Combo

section ConeComplex

variable [DecidableEq E] (p : E) (L : Geometry.SimplicialComplex ℝ E)

def coneFaces : Set (Finset E) :=
  {t | t ∈ L.faces ∨ t = {p} ∨ ∃ σ ∈ L.faces, t = insert p σ}

theorem mem_coneFaces_iff {t : Finset E} :
    t ∈ coneFaces p L ↔ t ∈ L.faces ∨ t = {p} ∨ ∃ σ ∈ L.faces, t = insert p σ := Iff.rfl

theorem coneFaces_isRelLowerSet : IsRelLowerSet (coneFaces p L) Finset.Nonempty := by
  rintro t ht
  rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
  · exact ⟨L.nonempty_of_mem_faces ht, fun u hut hu => Or.inl (L.down_closed ht hut hu)⟩
  · refine ⟨Finset.singleton_nonempty p, fun u hut hu => Or.inr (Or.inl ?_)⟩
    rcases Finset.subset_singleton_iff.mp hut with h | h
    · exact absurd h hu.ne_empty
    · exact h
  · refine ⟨Finset.insert_nonempty p σ, fun u hut hu => ?_⟩
    by_cases hpu : p ∈ u
    · have hsub : u.erase p ⊆ σ := fun v hv => by
        rcases Finset.mem_insert.mp (hut (Finset.mem_of_mem_erase hv)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hv)
        · exact h
      by_cases hne : (u.erase p).Nonempty
      · exact Or.inr (Or.inr ⟨u.erase p, L.down_closed hσ hsub hne, (Finset.insert_erase hpu).symm⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine Or.inr (Or.inl ?_)
        rw [← Finset.insert_erase hpu, hne, Finset.insert_empty]
    · have hsub : u ⊆ σ := fun v hv => by
        rcases Finset.mem_insert.mp (hut hv) with h | h
        · exact absurd (h ▸ hv) hpu
        · exact h
      exact Or.inl (L.down_closed hσ hsub hu)

variable {p L}

theorem coneFaces_indep (h : IsConeBase p L) {t : Finset E} (ht : t ∈ coneFaces p L) :
    AffineIndependent ℝ ((↑) : t → E) := by
  rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
  · exact L.indep ht
  · have : Subsingleton {x // x ∈ ({p} : Finset E)} :=
      ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · have h' := h.indep σ hσ
    rwa [← Finset.coe_insert] at h'

omit [DecidableEq E] in
theorem IsConeBase.notMem_face (h : IsConeBase p L) {σ : Finset E} (hσ : σ ∈ L.faces) : p ∉ σ :=
  fun hp => h.notMem_space (L.convexHull_subset_space hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr
      hp)))

theorem coneFaces_inter_base_cone (h : IsConeBase p L) {σ₁ σ₂ : Finset E} (h₁ : σ₁ ∈ L.faces)
    (h₂ : σ₂ ∈ L.faces) :
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ ((insert p σ₂ : Finset E) : Set E) ⊆
      convexHull ℝ ((σ₁ : Set E) ∩ ((insert p σ₂ : Finset E) : Set E)) := by
  rintro x ⟨hx₁, hx₂⟩
  have hxL : x ∈ L.space := L.convexHull_subset_space h₁ hx₁
  rcases exists_combo_of_mem_convexHull_insert (h.notMem_face h₂) hx₂ with rfl | ⟨z, hz, s, hs, -,
      hxz⟩
  · exact absurd hxL h.notMem_space
  · have hzL : z ∈ L.space := L.convexHull_subset_space h₂ hz
    have hxz' : x = z := h.radial z hzL x hxL s hs hxz
    rw [hxz'] at hx₁ ⊢
    exact convexHull_mono (inter_subset_inter_right _ (Finset.coe_subset.mpr (Finset.subset_insert p
        σ₂)))
      (L.inter_subset_convexHull h₁ h₂ ⟨hx₁, hz⟩)

theorem coneFaces_inter_cone_cone (h : IsConeBase p L) {σ₁ σ₂ : Finset E} (h₁ : σ₁ ∈ L.faces)
    (h₂ : σ₂ ∈ L.faces) :
    convexHull ℝ ((insert p σ₁ : Finset E) : Set E) ∩
        convexHull ℝ ((insert p σ₂ : Finset E) : Set E) ⊆
      convexHull ℝ (((insert p σ₁ : Finset E) : Set E) ∩ ((insert p σ₂ : Finset E) : Set E)) := by
  rintro x ⟨hx₁, hx₂⟩
  have hp₁ : p ∈ ((insert p σ₁ : Finset E) : Set E) ∩ ((insert p σ₂ : Finset E) : Set E) :=
    ⟨Finset.mem_coe.mpr (Finset.mem_insert_self p σ₁), Finset.mem_coe.mpr (Finset.mem_insert_self p
        σ₂)⟩
  rcases exists_combo_of_mem_convexHull_insert (h.notMem_face h₁) hx₁ with rfl | ⟨z₁, hz₁, s₁, hs₁,
      hs₁', hxz₁⟩
  · exact subset_convexHull ℝ _ hp₁
  rcases exists_combo_of_mem_convexHull_insert (h.notMem_face h₂) hx₂ with hxp | ⟨z₂, hz₂, s₂, hs₂,
      -, hxz₂⟩
  · rw [hxp]
    exact subset_convexHull ℝ _ hp₁
  have hz₁L : z₁ ∈ L.space := L.convexHull_subset_space h₁ hz₁
  have hz₂L : z₂ ∈ L.space := L.convexHull_subset_space h₂ hz₂
  have hzz : z₂ = z₁ := by
    refine h.radial z₁ hz₁L z₂ hz₂L (s₁ / s₂) (div_pos hs₁ hs₂) ?_
    have hx : s₁ • (z₁ - p) = s₂ • (z₂ - p) := by
      have := hxz₁.symm.trans hxz₂
      rwa [add_right_inj] at this
    rw [div_eq_inv_mul, mul_smul, hx, smul_smul, inv_mul_cancel₀ hs₂.ne', one_smul, add_sub_cancel]
  rw [hzz] at hz₂
  have hzν : z₁ ∈ convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E)) :=
    L.inter_subset_convexHull h₁ h₂ ⟨hz₁, hz₂⟩
  have hsub : (σ₁ : Set E) ∩ (σ₂ : Set E) ⊆
      ((insert p σ₁ : Finset E) : Set E) ∩ ((insert p σ₂ : Finset E) : Set E) :=
    inter_subset_inter (Finset.coe_subset.mpr (Finset.subset_insert p σ₁))
      (Finset.coe_subset.mpr (Finset.subset_insert p σ₂))
  rw [hxz₁, add_smul_sub_eq_combo]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp₁) (convexHull_mono hsub hzν)
    (by linarith) hs₁.le (by ring)

theorem coneFaces_inter (h : IsConeBase p L) {t₁ t₂ : Finset E} (h₁ : t₁ ∈ coneFaces p L)
    (h₂ : t₂ ∈ coneFaces p L) :
    convexHull ℝ (t₁ : Set E) ∩ convexHull ℝ (t₂ : Set E) ⊆
      convexHull ℝ ((t₁ : Set E) ∩ (t₂ : Set E)) := by
  have hsing : ∀ t ∈ coneFaces p L, convexHull ℝ (({p} : Finset E) : Set E) ∩ convexHull ℝ (t : Set
      E) ⊆
      convexHull ℝ ((({p} : Finset E) : Set E) ∩ (t : Set E)) := by
    intro t ht
    rintro x ⟨hx₁, hx₂⟩
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx₁
    rw [hx₁] at hx₂ ⊢
    rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
    · exact absurd (L.convexHull_subset_space ht hx₂) h.notMem_space
    · exact subset_convexHull ℝ _ ⟨by simp, by simp⟩
    · exact subset_convexHull ℝ _ ⟨by simp, Finset.mem_coe.mpr (Finset.mem_insert_self p σ)⟩
  rcases h₁ with h₁ | rfl | ⟨σ₁, hσ₁, rfl⟩
  · rcases h₂ with h₂ | rfl | ⟨σ₂, hσ₂, rfl⟩
    · exact L.inter_subset_convexHull h₁ h₂
    · rw [Set.inter_comm, Set.inter_comm (t₁ : Set E)]
      exact hsing t₁ (Or.inl h₁)
    · exact coneFaces_inter_base_cone h h₁ hσ₂
  · exact hsing t₂ h₂
  · rcases h₂ with h₂ | rfl | ⟨σ₂, hσ₂, rfl⟩
    · rw [Set.inter_comm, Set.inter_comm ((insert p σ₁ : Finset E) : Set E)]
      exact coneFaces_inter_base_cone h h₂ hσ₁
    · rw [Set.inter_comm, Set.inter_comm ((insert p σ₁ : Finset E) : Set E)]
      exact hsing _ (Or.inr (Or.inr ⟨σ₁, hσ₁, rfl⟩))
    · exact coneFaces_inter_cone_cone h hσ₁ hσ₂

def coneComplex (h : IsConeBase p L) : Geometry.SimplicialComplex ℝ E where
  faces := coneFaces p L
  isRelLowerSet_faces := coneFaces_isRelLowerSet p L
  indep ht := coneFaces_indep h ht
  inter_subset_convexHull h₁ h₂ := coneFaces_inter h h₁ h₂

theorem mem_coneComplex_faces_iff (h : IsConeBase p L) {t : Finset E} :
    t ∈ (coneComplex h).faces ↔ t ∈ L.faces ∨ t = {p} ∨ ∃ σ ∈ L.faces, t = insert p σ := Iff.rfl

theorem coneComplex_faces_finite (h : IsConeBase p L) (hL : L.faces.Finite) :
    (coneComplex h).faces.Finite := by
  refine ((hL.union (Set.finite_singleton ({p} : Finset E))).union
    (hL.image fun σ => insert p σ)).subset ?_
  rintro t (ht | rfl | ⟨σ, hσ, rfl⟩)
  · exact Or.inl (Or.inl ht)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨σ, hσ, rfl⟩

theorem mem_coneComplex_space_iff (h : IsConeBase p L) {x : E} :
    x ∈ (coneComplex h).space ↔
      x = p ∨ ∃ z ∈ L.space, ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ x = p + s • (z - p) := by
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
    · exact Or.inr ⟨x, L.convexHull_subset_space ht hxt, 1, one_pos, le_rfl, by
        rw [one_smul, add_sub_cancel]⟩
    · rw [Finset.coe_singleton, convexHull_singleton] at hxt
      exact Or.inl hxt
    · rcases exists_combo_of_mem_convexHull_insert (h.notMem_face hσ) hxt with hxp | ⟨z, hz, s, hs,
        hs', hxz⟩
      · exact Or.inl hxp
      · exact Or.inr ⟨z, L.convexHull_subset_space hσ hz, s, hs, hs', hxz⟩
  · rintro (hxp | ⟨z, hz, s, hs, hs', rfl⟩)
    · rw [hxp]
      exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨{p}, Or.inr (Or.inl rfl), by simp⟩
    · obtain ⟨σ, hσ, hzσ⟩ := L.mem_space_iff.mp hz
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨insert p σ, Or.inr (Or.inr ⟨σ, hσ, rfl⟩), mem_convexHull_insert_of_combo hzσ hs.le hs'⟩

theorem space_subset_coneComplex_space (h : IsConeBase p L) : L.space ⊆ (coneComplex h).space :=
  fun x hx => (mem_coneComplex_space_iff h).mpr
    (Or.inr ⟨x, hx, 1, one_pos, le_rfl, by rw [one_smul, add_sub_cancel]⟩)

theorem apex_mem_coneComplex_space (h : IsConeBase p L) : p ∈ (coneComplex h).space :=
  (mem_coneComplex_space_iff h).mpr (Or.inl rfl)

theorem geometricLink_coneComplex_faces (h : IsConeBase p L) :
    (SimplicialComplex.geometricLink (coneComplex h) {p}).faces = L.faces := by
  ext t
  rw [SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨hne, hpt, hins⟩
    rcases hins with hins | hins | ⟨σ, hσ, hins⟩
    · exact absurd (L.convexHull_subset_space hins
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p t)))) h.notMem_space
    · exfalso
      obtain ⟨v, hv⟩ := hne
      have : v ∈ ({p} : Finset E) := hins ▸ Finset.mem_insert_of_mem hv
      exact hpt ((Finset.mem_singleton.mp this) ▸ hv)
    · have : t = σ := by
        rw [← Finset.erase_insert hpt, hins, Finset.erase_insert (h.notMem_face hσ)]
      rw [this]
      exact hσ
  · intro ht
    exact ⟨L.nonempty_of_mem_faces ht, h.notMem_face ht, Or.inr (Or.inr ⟨t, ht, rfl⟩)⟩

end ConeComplex

section Star

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}

theorem coneFaces_geometricLink_subset (hp : {p} ∈ K.faces) :
    coneFaces p (SimplicialComplex.geometricLink K {p}) ⊆ K.faces := by
  rintro t (ht | rfl | ⟨σ, hσ, rfl⟩)
  · exact SimplicialComplex.geometricLink_le K {p} ht
  · exact hp
  · exact ((SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ).2.2

theorem closedStar_eq_coneComplex_space (hp : {p} ∈ K.faces) :
    closedStar K p = (coneComplex (isConeBase_geometricLink K (p := p))).space := by
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · intro hx
    obtain ⟨t, ⟨ht, hpt⟩, hxt⟩ := mem_iUnion₂.mp hx
    have hpt' : p ∈ t := mem_of_mem_convexHull_of_singleton_mem K hp ht hpt
    rw [← Finset.insert_erase hpt'] at hxt
    rcases exists_combo_of_mem_convexHull_insert (Finset.notMem_erase p t) hxt with hxp | ⟨z, hz, s,
        hs, hs', hxz⟩
    · exact Or.inl hxp
    · refine Or.inr ⟨z, ?_, s, hs, hs', hxz⟩
      refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p, ?_, hz⟩
      refine (SimplicialComplex.mem_geometricLink_singleton K p _).mpr
        ⟨?_, Finset.notMem_erase p t, by rwa [Finset.insert_erase hpt']⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.coe_empty, convexHull_empty] at hz
      exact hz
  · rintro (hxp | ⟨z, hz, s, hs, hs', rfl⟩)
    · rw [hxp]
      exact mem_biUnion (s := {s ∈ K.faces | p ∈ convexHull ℝ (s : Set E)})
        (t := fun s => convexHull ℝ (s : Set E)) ⟨hp, by simp⟩ (by simp)
    · obtain ⟨σ, hσ, hzσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
      obtain ⟨-, -, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
      exact mem_biUnion (s := {s ∈ K.faces | p ∈ convexHull ℝ (s : Set E)})
        (t := fun s => convexHull ℝ (s : Set E))
        ⟨hins, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))⟩
        (mem_convexHull_insert_of_combo hzσ hs.le hs')

end Star

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ConeComplex


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SimplexBall ====
section Mod_SimplexBall
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem sum_reindex_of_equiv {α M : Type*} [AddCommMonoid M] {s : Finset α} {n : ℕ}
    (e : Fin n ≃ s) (F : α → M) : ∑ v ∈ s, F v = ∑ i, F (e i) := by
  rw [← Finset.sum_coe_sort s F]
  exact (Fintype.sum_equiv e (fun i => F (e i)) (fun v => F v) fun _ => rfl).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPLBall_convexHull_of_affineIndependent [FiniteDimensional ℝ E] {n : ℕ} (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = n + 1) :
    IsPLBall n (convexHull ℝ (s : Set E)) := by
  classical
  let e : Fin (n + 1) ≃ s := (Finset.equivFinOfCardEq hcard).symm
  let p : Fin (n + 1) → E := fun i => (e i : E)
  have hp : ∀ i, p i ∈ s := fun i => (e i).2
  have hpe : ∀ i, e.symm ⟨p i, hp i⟩ = i := fun i => by simp [p]
  let A : (Fin (n + 1) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ p
  have hA : ∀ x, A x = ∑ i, x i • p i := fun x => by simp [A, Fintype.linearCombination_apply]
  let wx : (Fin (n + 1) → ℝ) → E → ℝ := fun x v => if h : v ∈ s then x (e.symm ⟨v, h⟩) else 0
  have hwx : ∀ x i, wx x (p i) = x i := fun x i => by simp only [wx, dif_pos (hp i), hpe]
  have hwx_sum : ∀ x, ∑ v ∈ s, wx x v = ∑ i, x i := fun x => by
    rw [sum_reindex_of_equiv e]
    exact Finset.sum_congr rfl fun i _ => hwx x i
  have hwx_smul : ∀ x, ∑ v ∈ s, wx x v • v = A x := fun x => by
    rw [sum_reindex_of_equiv e, hA]
    exact Finset.sum_congr rfl fun i _ => by rw [hwx x i]
  let g : E → Fin (n + 1) → ℝ := fun y i => weights s y (p i)
  have hg_mem : ∀ y ∈ convexHull ℝ (s : Set E), g y ∈ stdSimplex ℝ (Fin (n + 1)) := fun y hy =>
    ⟨fun i => weights_nonneg hy (hp i),
      (sum_reindex_of_equiv e (weights s y)).symm.trans (sum_weights hy)⟩
  have hAg : ∀ y ∈ convexHull ℝ (s : Set E), A (g y) = y := fun y hy => by
    rw [hA]
    exact (sum_reindex_of_equiv e fun v => weights s y v • v).symm.trans (sum_weights_smul hy)
  have hmaps : MapsTo A (stdSimplex ℝ (Fin (n + 1))) (convexHull ℝ (s : Set E)) := fun x hx => by
    rw [hA]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1 i) hx.2 fun i _ =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (hp i))
  have hinj : InjOn A (stdSimplex ℝ (Fin (n + 1))) := fun x hx x' hx' hxx' => by
    have h := eq_on_of_sum_smul_eq hs ((hwx_sum x).trans hx.2) ((hwx_sum x').trans hx'.2)
      (by rw [hwx_smul x, hwx_smul x', hxx'])
    funext i
    rw [← hwx x i, ← hwx x' i]
    exact h (p i) (hp i)
  have hbij : BijOn A (stdSimplex ℝ (Fin (n + 1))) (convexHull ℝ (s : Set E)) :=
    ⟨hmaps, hinj, fun y hy => ⟨g y, hg_mem y hy, hAg y hy⟩⟩
  refine ⟨A, hbij, ?_, ?_⟩
  · exact (isPiecewiseAffineOn_of_affine_of_isHPolytope A.toAffineMap
      (isHPolytope_stdSimplex (Fin (n + 1)))).congr fun _ _ => rfl
  · let q : E → Fin (n + 1) → ℝ := fun v =>
      if h : v ∈ s then Pi.single (e.symm ⟨v, h⟩) (1 : ℝ) else 0
    have hq : ∀ i, q (e i) = Pi.single i 1 := fun i => by
      simp only [q, dif_pos (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    obtain ⟨B, hB⟩ := exists_affineMap_eqOn hs q
    have hgB : EqOn g B (convexHull ℝ (s : Set E)) := by
      intro y hy
      have hw := sum_weights hy
      have h1 : ∑ v ∈ s, weights s y v • v = s.affineCombination ℝ id (weights s y) :=
        (Finset.affineCombination_eq_linear_combination s id (weights s y) hw).symm
      have h2 : ∑ v ∈ s, weights s y v • B v = s.affineCombination ℝ (B ∘ id) (weights s y) :=
        (Finset.affineCombination_eq_linear_combination s (B ∘ id) (weights s y) hw).symm
      have hBy : B y = ∑ v ∈ s, weights s y v • B v := by
        conv_lhs => rw [← sum_weights_smul hy]
        rw [h1, h2, Finset.map_affineCombination s id (weights s y) hw B]
      rw [hBy, Finset.sum_congr rfl fun v hv => by rw [hB v hv],
        sum_reindex_of_equiv e fun v => weights s y v • q v]
      funext j
      simp only [g, p, Finset.sum_apply, Pi.smul_apply, hq, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hinvOn := hbij.invOn_invFunOn
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope B
      (isHPolytope_convexHull_of_affineIndependent s hs)).congr ?_
    intro y hy
    rw [← hgB hy]
    exact hinj (hbij.surjOn.mapsTo_invFunOn hy) (hg_mem y hy)
      ((hinvOn.2 hy).trans (hAg y hy).symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplexBall


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph ====
section Mod_PLHomeomorph
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem isPiecewiseAffineOn_of_forall_isHPolytope {ι : Type*} [Finite ι] (C : ι → Set E)
    (hC : ∀ i, IsHPolytope (C i)) {f : E → F}
    (hf : ∀ i, ∃ A : E →ᵃ[ℝ] F, EqOn f A (C i)) : IsPiecewiseAffineOn f (⋃ i, C i) := by
  intro x _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose A hA using hf
  refine ⟨Fin n, inferInstance, fun j => C (e.symm j), fun j => A (e.symm j),
    fun j => ⟨hC _, subset_iUnion C _, hA _⟩, ?_⟩
  rw [e.symm.surjective.iUnion_comp C]
  exact self_mem_nhdsWithin

theorem IsPiecewiseAffineWithinAt.mono_of_isPolyhedron {f : E → F} {u v : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f u x) (hv : IsPolyhedron v) (hvu : v ⊆ u) :
    IsPiecewiseAffineWithinAt f v x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hv
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter (hD q.2), inter_subset_right.trans (subset_iUnion D q.2),
      (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  have hU : (⋃ q : ι × κ, C q.1 ∩ D q.2) = (⋃ i, C i) ∩ ⋃ j, D j := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, Prod.exists]
    exact ⟨fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩, fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩⟩
  rw [hU]
  exact Filter.inter_mem (nhdsWithin_mono x hvu hCx) self_mem_nhdsWithin

theorem IsPiecewiseAffineOn.mono_of_isPolyhedron {f : E → F} {u v : Set E}
    (hf : IsPiecewiseAffineOn f u) (hv : IsPolyhedron v) (hvu : v ⊆ u) :
    IsPiecewiseAffineOn f v := fun x hx => (hf x (hvu hx)).mono_of_isPolyhedron hv hvu

theorem IsPolyhedron.isPLHomeomorphOn_id {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn (id : E → E) P P := by
  have hpl : IsPiecewiseAffineOn (id : E → E) P := by
    obtain ⟨ι, hι, C, hC, rfl⟩ := hP
    let _ : Finite ι := hι
    exact isPiecewiseAffineOn_of_forall_isHPolytope C hC
      (fun _ => ⟨AffineMap.id ℝ E, fun _ _ => rfl⟩)
  exact ⟨bijOn_id P, hpl, hpl.congr fun _ hx => (bijOn_id P).invOn_invFunOn.1 hx⟩

namespace IsPLHomeomorphOn

variable {f : E → F} {g : F → G} {P : Set E} {Q : Set F} {R : Set G}

theorem bijOn (h : IsPLHomeomorphOn f P Q) : BijOn f P Q := h.1

theorem isPiecewiseAffineOn (h : IsPLHomeomorphOn f P Q) : IsPiecewiseAffineOn f P := h.2.1

theorem isPiecewiseAffineOn_invFunOn (h : IsPLHomeomorphOn f P Q) :
    IsPiecewiseAffineOn (Function.invFunOn f P) Q := h.2.2

theorem image_eq (h : IsPLHomeomorphOn f P Q) : f '' P = Q := h.1.image_eq

theorem symm (h : IsPLHomeomorphOn f P Q) : IsPLHomeomorphOn (Function.invFunOn f P) Q P := by
  have hinv : InvOn (Function.invFunOn f P) f P Q := h.1.invOn_invFunOn
  have hbij : BijOn (Function.invFunOn f P) Q P :=
    hinv.symm.bijOn h.1.surjOn.mapsTo_invFunOn h.1.mapsTo
  refine ⟨hbij, h.2.2, h.2.1.congr fun x hx => ?_⟩
  have hy : Function.invFunOn (Function.invFunOn f P) Q x ∈ Q := hbij.surjOn.mapsTo_invFunOn hx
  have hxy : Function.invFunOn f P (Function.invFunOn (Function.invFunOn f P) Q x) = x :=
    hbij.invOn_invFunOn.2 hx
  calc Function.invFunOn (Function.invFunOn f P) Q x
      = f (Function.invFunOn f P (Function.invFunOn (Function.invFunOn f P) Q x)) :=
        (hinv.2 hy).symm
    _ = f x := by rw [hxy]

theorem trans [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hf : IsPLHomeomorphOn f P Q) (hg : IsPLHomeomorphOn g Q R) :
    IsPLHomeomorphOn (g ∘ f) P R := by
  have hgf : BijOn (g ∘ f) P R := hg.1.comp hf.1
  refine ⟨hgf, ?_, ?_⟩
  · have h := hg.2.1.comp hf.2.1
    have hsub : P ⊆ f ⁻¹' Q := fun x hx => hf.1.mapsTo hx
    rwa [inter_eq_left.mpr hsub] at h
  · have h := hf.2.2.comp hg.2.2
    have hsub : R ⊆ Function.invFunOn g Q ⁻¹' Q := fun y hy => hg.1.surjOn.mapsTo_invFunOn hy
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun z hz => ?_
    have h1 : Function.invFunOn (g ∘ f) P z ∈ P := hgf.surjOn.mapsTo_invFunOn hz
    have h2 : (g ∘ f) (Function.invFunOn (g ∘ f) P z) = z := hgf.invOn_invFunOn.2 hz
    have h3 : Function.invFunOn g Q z ∈ Q := hg.1.surjOn.mapsTo_invFunOn hz
    have h4 : g (Function.invFunOn g Q z) = z := hg.1.invOn_invFunOn.2 hz
    have h5 : Function.invFunOn f P (Function.invFunOn g Q z) ∈ P :=
      hf.1.surjOn.mapsTo_invFunOn h3
    have h6 : f (Function.invFunOn f P (Function.invFunOn g Q z)) = Function.invFunOn g Q z :=
      hf.1.invOn_invFunOn.2 h3
    refine hgf.injOn h1 h5 ?_
    simp only [Function.comp_apply] at h2 ⊢
    rw [h2, h6, h4]

end IsPLHomeomorphOn

theorem IsPLBall.of_isPLHomeomorphOn [FiniteDimensional ℝ F] {n : ℕ}
    {P : Set E} (hP : IsPLBall n P) {f : E → F} {Q : Set F} (hf : IsPLHomeomorphOn f P Q) :
    IsPLBall n Q := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨f ∘ g, hg.trans hf⟩

theorem IsPLSphere.of_isPLHomeomorphOn [FiniteDimensional ℝ F] {n : ℕ}
    {P : Set E} (hP : IsPLSphere n P) {f : E → F} {Q : Set F} (hf : IsPLHomeomorphOn f P Q) :
    IsPLSphere n Q := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨f ∘ g, hg.trans hf⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PLHomeomorph


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary ====
section Mod_SimplexBoundary
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convexHull_inter_subset_of_affineIndependent {T τ₁ τ₂ : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (h₁ : τ₁ ⊆ T) (h₂ : τ₂ ⊆ T) :
    convexHull ℝ (τ₁ : Set E) ∩ convexHull ℝ (τ₂ : Set E) ⊆
      convexHull ℝ ((τ₁ : Set E) ∩ (τ₂ : Set E)) := by
  classical
  rintro x ⟨hx₁, hx₂⟩
  have hxT : x ∈ convexHull ℝ (T : Set E) := convexHull_mono (Finset.coe_subset.mpr h₁) hx₁
  have hzero : ∀ v ∈ T, v ∉ τ₁ ∩ τ₂ → weights T x v = 0 := by
    intro v hv hvν
    rw [Finset.mem_inter, not_and_or] at hvν
    rcases hvν with h | h
    · exact weights_eq_zero_of_subset_of_notMem hT h₁ hx₁ hv h
    · exact weights_eq_zero_of_subset_of_notMem hT h₂ hx₂ hv h
  rw [← Finset.coe_inter]
  refine mem_convexHull_iff_exists_weights.mpr ⟨weights T x,
    fun v hv => weights_nonneg hxT (h₁ (Finset.mem_of_mem_inter_left hv)), ?_, ?_⟩
  · exact (Finset.sum_subset (Finset.inter_subset_left.trans h₁) hzero).trans (sum_weights hxT)
  · refine (Finset.sum_subset (Finset.inter_subset_left.trans h₁) fun v hv hvν => ?_).trans
      (sum_weights_smul hxT)
    rw [hzero v hv hvν, zero_smul]

theorem affineIndependent_of_subset {T τ : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    (hτ : τ ⊆ T) : AffineIndependent ℝ ((↑) : τ → E) :=
  AffineIndependent.mono (t := (T : Set E)) hT (Finset.coe_subset.mpr hτ)

def simplexBoundaryFaces (T : Finset E) : Set (Finset E) := {τ | τ ⊆ T ∧ τ.Nonempty ∧ τ ≠ T}

def simplexBoundary (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := simplexBoundaryFaces T
  isRelLowerSet_faces := by
    rintro τ ⟨hτT, hne, hτ⟩
    exact ⟨hne, fun u huτ hu =>
      ⟨huτ.trans hτT, hu, fun h => hτ (Finset.Subset.antisymm hτT (h ▸ huτ))⟩⟩
  indep := by
    rintro τ ⟨hτT, -, -⟩
    exact affineIndependent_of_subset hT hτT
  inter_subset_convexHull := by
    rintro τ₁ τ₂ ⟨h₁, -, -⟩ ⟨h₂, -, -⟩
    exact convexHull_inter_subset_of_affineIndependent hT h₁ h₂

theorem mem_simplexBoundary_faces_iff {T : Finset E} {hT : AffineIndependent ℝ ((↑) : T → E)}
    {τ : Finset E} : τ ∈ (simplexBoundary T hT).faces ↔ τ ⊆ T ∧ τ.Nonempty ∧ τ ≠ T := Iff.rfl

theorem simplexBoundary_faces_finite (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) :
    (simplexBoundary T hT).faces.Finite :=
  (Set.toFinite (T.powerset : Set (Finset E))).subset fun _ hτ =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ.1)

theorem openSimplex_eq_sdiff_simplexBoundary (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) :
    openSimplex T = convexHull ℝ (T : Set E) \ (simplexBoundary T hT).space := by
  ext x
  constructor
  · intro hx
    refine ⟨openSimplex_subset_convexHull T hx, ?_⟩
    intro hxB
    obtain ⟨s, hs, hxs⟩ := (simplexBoundary T hT).mem_space_iff.mp hxB
    exact hs.2.2 (Finset.Subset.antisymm hs.1
      (subset_of_mem_openSimplex_of_mem_convexHull hT subset_rfl hs.1 hx hxs))
  · rintro ⟨hx, hxB⟩
    obtain ⟨s, hsT, hsne, hxs⟩ := exists_openSimplex_of_mem_convexHull hx
    by_cases hs : s = T
    · rwa [hs] at hxs
    · exact (hxB ((simplexBoundary T hT).convexHull_subset_space ⟨hsT, hsne, hs⟩
        (openSimplex_subset_convexHull s hxs))).elim

open Classical in
theorem openSegment_subset_openSimplex_of_mem_openSimplex_erase {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {a p : E} (ha : a ∈ T)
    (hp : p ∈ openSimplex (T.erase a)) : openSegment ℝ p a ⊆ openSimplex T := by
  have hpT : p ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset a T))
      (openSimplex_subset_convexHull _ hp)
  have haT : a ∈ convexHull ℝ (T : Set E) := subset_convexHull ℝ _ ha
  have hpw := (mem_openSimplex_iff_weights_pos hT (Finset.erase_subset a T) hpT).mp hp
  have haw := (mem_openSimplex_iff_weights_pos hT (Finset.singleton_subset_iff.mpr ha) haT).mp
    (mem_openSimplex_singleton a)
  rintro x ⟨α, β, hα, hβ, hab, rfl⟩
  apply (mem_openSimplex_self_iff hT ((convex_convexHull ℝ _) hpT haT hα.le hβ.le hab)).mpr
  intro v hv
  rw [weights_combo hT hpT haT hα.le hβ.le hab v hv]
  by_cases hva : v = a
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα.le (weights_nonneg hpT hv))
      (mul_pos hβ ((haw v hv).mpr (Finset.mem_singleton.mpr hva)))
  · exact add_pos_of_pos_of_nonneg (mul_pos hα ((hpw v hv).mpr (Finset.mem_erase.mpr ⟨hva, hv⟩)))
      (mul_nonneg hβ.le (weights_nonneg haT hv))

section Boundary

theorem interior_convexHull_eq_openSimplex [FiniteDimensional ℝ E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = Module.finrank ℝ E + 1) :
    interior (convexHull ℝ (T : Set E)) = openSimplex T := by
  classical
  have htop : affineSpan ℝ (Set.range ((↑) : T → E)) = ⊤ :=
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hcard)
  let b : AffineBasis T ℝ E := ⟨((↑) : T → E), hT, htop⟩
  have hrange : Set.range b = (T : Set E) := by
    change Set.range ((↑) : T → E) = (T : Set E)
    ext x
    simp
  have hcoord (x : E) (hx : x ∈ convexHull ℝ (T : Set E)) (v : T) :
      b.coord v x = weights T x v := by
    have hw : (∑ u : T, weights T x u) = 1 := by
      rw [Finset.sum_coe_sort]
      exact sum_weights hx
    have hsum : Finset.univ.affineCombination ℝ b (fun u : T => weights T x u) = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      change (∑ u : T, weights T x u • (u : E)) = x
      rw [Finset.sum_coe_sort T (fun u => weights T x u • u)]
      exact sum_weights_smul hx
    exact (congrArg (b.coord v) hsum).symm.trans
      (b.coord_apply_combination_of_mem (Finset.mem_univ v) hw)
  ext x
  constructor
  · intro hx
    have hxconv := interior_subset hx
    apply (mem_openSimplex_self_iff hT hxconv).mpr
    rw [← hrange, b.interior_convexHull] at hx
    intro v hv
    rw [← hcoord x hxconv ⟨v, hv⟩]
    exact hx ⟨v, hv⟩
  · intro hx
    have hxconv := openSimplex_subset_convexHull T hx
    rw [← hrange, b.interior_convexHull]
    intro v
    rw [hcoord x hxconv v]
    exact (mem_openSimplex_self_iff hT hxconv).mp hx v v.2

theorem frontier_convexHull_eq_simplexBoundary [FiniteDimensional ℝ E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = Module.finrank ℝ E + 1) :
    frontier (convexHull ℝ (T : Set E)) = (simplexBoundary T hT).space := by
  rw [frontier, (T.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq,
    interior_convexHull_eq_openSimplex hT hcard]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hxnot⟩
    obtain ⟨s, hsT, hsne, hxs⟩ := exists_openSimplex_of_mem_convexHull hx
    exact (simplexBoundary T hT).convexHull_subset_space
      ⟨hsT, hsne, fun hs => hxnot (hs ▸ hxs)⟩ (openSimplex_subset_convexHull s hxs)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := (simplexBoundary T hT).mem_space_iff.mp hx
    refine ⟨convexHull_mono (Finset.coe_subset.mpr hs.1) hxs, fun hxopen => ?_⟩
    exact hs.2.2 (Finset.Subset.antisymm hs.1
      (subset_of_mem_openSimplex_of_mem_convexHull hT (Finset.Subset.refl T) hs.1 hxopen hxs))

variable [DecidableEq E]

theorem simplexBoundary_space (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 2 ≤ T.card) :
    (simplexBoundary T hT).space = ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion₂]
  constructor
  · rintro ⟨τ, ⟨hτT, -, hτ⟩, hx⟩
    obtain ⟨v, hvT, hvτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hτT, hτ⟩)
    refine ⟨v, hvT, convexHull_mono (Finset.coe_subset.mpr fun u hu => ?_) hx⟩
    exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hu hvτ, hτT hu⟩
  · rintro ⟨v, hv, hx⟩
    refine ⟨T.erase v, ⟨Finset.erase_subset v T, ?_, ?_⟩, hx⟩
    · rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    · intro h
      have := Finset.notMem_erase v T
      rw [h] at this
      exact this hv

theorem notMem_boundary_of_mem_openSimplex {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {p : E} (hp : p ∈ openSimplex T) :
    p ∉ ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  intro h
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp h
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hpos := (mem_openSimplex_self_iff hT hpT).mp hp v hv
  have hzero := weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hpv hv
    (Finset.notMem_erase v T)
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

theorem not_radial_lt_one_boundary {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {p : E} (hp : p ∈ openSimplex T) {x y : E}
    (hx : x ∈ ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E))
    (hy : y ∈ ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hyx : y = p + t • (x - p)) : False := by
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
  have hxT : x ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset u T)) hxu
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hyv0 : weights T y v = 0 :=
    weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hyv hv
      (Finset.notMem_erase v T)
  have hpv : 0 < weights T p v := (mem_openSimplex_self_iff hT hpT).mp hp v hv
  have hxv : 0 ≤ weights T x v := weights_nonneg hxT hv
  have hcombo := weights_combo hT hpT hxT (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring) v hv
  rw [← add_smul_sub_eq_combo, ← hyx, hyv0] at hcombo
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - t) hpv, mul_nonneg ht0.le hxv]

theorem isRadiallyInjective_boundary {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {p : E} (hp : p ∈ openSimplex T) :
    IsRadiallyInjective p (⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E)) := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with h | h | h
  · exact (not_radial_lt_one_boundary hT hp hx hy ht h hyx).elim
  · rw [hyx, h, one_smul, add_sub_cancel]
  · have hxy : x = p + t⁻¹ • (y - p) := by
      rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (not_radial_lt_one_boundary hT hp hy hx (inv_pos.mpr ht)
      (inv_lt_one_of_one_lt₀ h) hxy).elim

theorem notMem_erase_of_mem_openSimplex {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {p : E} (hp : p ∈ openSimplex T) {v : E} (hv : v ∈ T) : p ∉ T.erase v := by
  intro hpv
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hpos := (mem_openSimplex_self_iff hT hpT).mp hp
  have hpT' : p ∈ T := Finset.mem_of_mem_erase hpv
  have hne : v ≠ p := (Finset.ne_of_mem_erase hpv).symm
  have hone : weights T p p = 1 := by
    have h := weights_eq hT hpT (w := fun u => if u = p then 1 else 0) (by simp [hpT'])
      (by simp [ite_smul, hpT']) p hpT'
    simpa using h
  have hsum := sum_weights hpT
  rw [← Finset.add_sum_erase T _ hpT'] at hsum
  have hrest : 0 < ∑ u ∈ T.erase p, weights T p u :=
    Finset.sum_pos' (fun u hu => (hpos u (Finset.mem_of_mem_erase hu)).le)
      ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hpos v hv⟩
  linarith

theorem exists_mem_convexHull_insert_erase {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {p : E} (hp : p ∈ openSimplex T) {x : E}
    (hx : x ∈ convexHull ℝ (T : Set E)) :
    ∃ v ∈ T, x ∈ convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) := by
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hpos : ∀ v ∈ T, 0 < weights T p v := (mem_openSimplex_self_iff hT hpT).mp hp
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_weights hpT
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨v₀, hv₀, hmin⟩ :=
    Finset.exists_min_image T (fun v => weights T x v / weights T p v) hne
  set s : ℝ := weights T x v₀ / weights T p v₀ with hs
  have hs0 : 0 ≤ s := div_nonneg (weights_nonneg hx hv₀) (hpos v₀ hv₀).le
  have ha : ∀ v ∈ T, 0 ≤ weights T x v - s * weights T p v := fun v hv => by
    have h := hmin v hv
    rw [le_div_iff₀ (hpos v hv)] at h
    linarith
  have ha₀ : weights T x v₀ - s * weights T p v₀ = 0 := by
    rw [hs, div_mul_cancel₀ _ (hpos v₀ hv₀).ne', sub_self]
  have hpv₀ : p ∉ T.erase v₀ := notMem_erase_of_mem_openSimplex hT hp hv₀
  have hsumT : ∑ v ∈ T, (weights T x v - s * weights T p v) = 1 - s := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hx, sum_weights hpT, mul_one]
  have hsum_erase : ∑ v ∈ T.erase v₀, (weights T x v - s * weights T p v) = 1 - s := by
    rw [← hsumT, ← Finset.add_sum_erase T _ hv₀, ha₀, zero_add]
  have hsmulT : ∑ v ∈ T, (weights T x v - s * weights T p v) • v = x - s • p := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_weights_smul hx, sum_weights_smul hpT]
  have hsmul_erase : ∑ v ∈ T.erase v₀, (weights T x v - s * weights T p v) • v = x - s • p := by
    rw [← hsmulT, ← Finset.add_sum_erase T _ hv₀, ha₀, zero_smul, zero_add]
  set c : E → ℝ := fun u => if u = p then s else weights T x u - s * weights T p u with hc
  have hcp : c p = s := by simp only [hc, if_true]
  have hcu : ∀ u ∈ T.erase v₀, c u = weights T x u - s * weights T p u := fun u hu => by
    simp only [hc, if_neg (ne_of_mem_of_not_mem hu hpv₀)]
  refine ⟨v₀, hv₀, mem_convexHull_iff_exists_weights.mpr ⟨c, ?_, ?_, ?_⟩⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with h | h
    · rw [h, hcp]
      exact hs0
    · rw [hcu u h]
      exact ha u (Finset.mem_of_mem_erase h)
  · rw [Finset.sum_insert hpv₀, hcp, Finset.sum_congr rfl hcu, hsum_erase]
    ring
  · rw [Finset.sum_insert hpv₀, hcp, Finset.sum_congr rfl fun u hu => by rw [hcu u hu],
      hsmul_erase]
    abel

theorem isPLSphere_biUnion_erase [FiniteDimensional ℝ E] {n : ℕ} (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = n + 2) :
    IsPLSphere n (⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E)) := by
  classical
  let e : Fin (n + 2) ≃ T := (Finset.equivFinOfCardEq hcard).symm
  let q : Fin (n + 2) → E := fun i => (e i : E)
  have hq : ∀ i, q i ∈ T := fun i => (e i).2
  have hqe : ∀ i, e.symm ⟨q i, hq i⟩ = i := fun i => by simp [q]
  have hqinj : Function.Injective q := fun i j h => e.injective (Subtype.ext h)
  let A : (Fin (n + 2) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ q
  have hA : ∀ x, A x = ∑ i, x i • q i := fun x => by simp [A, Fintype.linearCombination_apply]
  let wx : (Fin (n + 2) → ℝ) → E → ℝ := fun x v => if h : v ∈ T then x (e.symm ⟨v, h⟩) else 0
  have hwx : ∀ x i, wx x (q i) = x i := fun x i => by simp only [wx, dif_pos (hq i), hqe]
  have hwx_sum : ∀ x, ∑ v ∈ T, wx x v = ∑ i, x i := fun x => by
    rw [sum_reindex_of_equiv e]
    exact Finset.sum_congr rfl fun i _ => hwx x i
  have hwx_smul : ∀ x, ∑ v ∈ T, wx x v • v = A x := fun x => by
    rw [sum_reindex_of_equiv e, hA]
    exact Finset.sum_congr rfl fun i _ => by rw [hwx x i]
  let g : E → Fin (n + 2) → ℝ := fun y i => weights T y (q i)
  have hg_mem : ∀ y ∈ convexHull ℝ (T : Set E), g y ∈ stdSimplex ℝ (Fin (n + 2)) := fun y hy =>
    ⟨fun i => weights_nonneg hy (hq i),
      (sum_reindex_of_equiv e (weights T y)).symm.trans (sum_weights hy)⟩
  have hAg : ∀ y ∈ convexHull ℝ (T : Set E), A (g y) = y := fun y hy => by
    rw [hA]
    exact (sum_reindex_of_equiv e fun v => weights T y v • v).symm.trans (sum_weights_smul hy)
  have hinj : InjOn A (stdSimplex ℝ (Fin (n + 2))) := fun x hx x' hx' hxx' => by
    have h := eq_on_of_sum_smul_eq hT ((hwx_sum x).trans hx.2) ((hwx_sum x').trans hx'.2)
      (by rw [hwx_smul x, hwx_smul x', hxx'])
    funext i
    rw [← hwx x i, ← hwx x' i]
    exact h (q i) (hq i)
  set Q := ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E) with hQ
  have hmaps : MapsTo A (stdSimplexBoundary (n + 1)) Q := by
    rintro x ⟨hx, i, hxi⟩
    refine mem_iUnion₂.mpr ⟨q i, hq i, ?_⟩
    rw [hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hxi, zero_smul, zero_add]
    have hsum : ∑ j ∈ Finset.univ.erase i, x j = 1 := by
      rw [← hx.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hxi, zero_add]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => hx.1 j) hsum fun j hj =>
      subset_convexHull ℝ _ ?_
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (hqinj h), hq j⟩)
  have hsurj : SurjOn A (stdSimplexBoundary (n + 1)) Q := by
    intro y hy
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
    have hyT : y ∈ convexHull ℝ (T : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hyv
    refine ⟨g y, ⟨hg_mem y hyT, e.symm ⟨v, hv⟩, ?_⟩, hAg y hyT⟩
    have hqv : q (e.symm ⟨v, hv⟩) = v := by simp [q]
    simp only [g, hqv]
    exact weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hyv hv
      (Finset.notMem_erase v T)
  have hbij : BijOn A (stdSimplexBoundary (n + 1)) Q := ⟨hmaps, hinj.mono fun x hx => hx.1, hsurj⟩
  refine ⟨A, hbij, ?_, ?_⟩
  · have hSU : stdSimplexBoundary (n + 1) = ⋃ i : Fin (n + 2), (stdSimplex ℝ (Fin (n + 2)) ∩
        (LinearMap.proj i : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ).toAffineMap ⁻¹'
          convexHull ℝ (({0} : Finset ℝ) : Set ℝ)) := by
      ext x
      simp only [stdSimplexBoundary, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        Finset.coe_singleton, convexHull_singleton, mem_singleton_iff, LinearMap.coe_toAffineMap,
        LinearMap.proj_apply]
      exact ⟨fun ⟨hx, i, hi⟩ => ⟨i, hx, hi⟩, fun ⟨i, hx, hi⟩ => ⟨hx, i, hi⟩⟩
    have hsub : Subsingleton {x // x ∈ ({0} : Finset ℝ)} :=
      ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
    rw [hSU]
    refine isPiecewiseAffineOn_of_forall_isHPolytope _ (fun i => ?_)
      fun i => ⟨A.toAffineMap, fun _ _ => rfl⟩
    exact (isHPolytope_stdSimplex _).inter_preimage
      (isHPolytope_convexHull_of_affineIndependent _ (affineIndependent_of_subsingleton ℝ _)) _
  · let qv : E → Fin (n + 2) → ℝ := fun v =>
      if h : v ∈ T then Pi.single (e.symm ⟨v, h⟩) (1 : ℝ) else 0
    have hqv : ∀ i, qv (e i) = Pi.single i 1 := fun i => by
      simp only [qv, dif_pos (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    obtain ⟨B, hB⟩ := exists_affineMap_eqOn hT qv
    have hgB : EqOn g B (convexHull ℝ (T : Set E)) := by
      intro y hy
      have hw := sum_weights hy
      have h1 : ∑ v ∈ T, weights T y v • v = T.affineCombination ℝ id (weights T y) :=
        (Finset.affineCombination_eq_linear_combination T id (weights T y) hw).symm
      have h2 : ∑ v ∈ T, weights T y v • B v = T.affineCombination ℝ (B ∘ id) (weights T y) :=
        (Finset.affineCombination_eq_linear_combination T (B ∘ id) (weights T y) hw).symm
      have hBy : B y = ∑ v ∈ T, weights T y v • B v := by
        conv_lhs => rw [← sum_weights_smul hy]
        rw [h1, h2, Finset.map_affineCombination T id (weights T y) hw B]
      rw [hBy, Finset.sum_congr rfl fun v hv => by rw [hB v hv],
        sum_reindex_of_equiv e fun v => weights T y v • qv v]
      funext j
      simp only [g, q, Finset.sum_apply, Pi.smul_apply, hqv, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hQU : Q = ⋃ v : T, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
      ext y
      rw [hQ, mem_iUnion₂, mem_iUnion]
      exact ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩, fun ⟨v, h⟩ => ⟨v, v.2, h⟩⟩
    have hpl : IsPiecewiseAffineOn B (⋃ v : T, convexHull ℝ ((T.erase v : Finset E) : Set E)) :=
      isPiecewiseAffineOn_of_forall_isHPolytope _
        (fun v => isHPolytope_convexHull_of_affineIndependent _
          (affineIndependent_of_subset hT (Finset.erase_subset _ T)))
        fun v => ⟨B, fun _ _ => rfl⟩
    rw [← hQU] at hpl
    refine hpl.congr fun y hy => ?_
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
    have hyT : y ∈ convexHull ℝ (T : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hyv
    rw [← hgB hyT]
    exact hinj (hbij.surjOn.mapsTo_invFunOn hy).1 (hg_mem y hyT)
      ((hbij.invOn_invFunOn.2 hy).trans (hAg y hyT).symm)

end Boundary

theorem exists_affineIndependent_openSimplex_subset [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (p : E) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ T : Finset E, AffineIndependent ℝ ((↑) : T → E) ∧ T.card = n + 2 ∧
      p ∈ openSimplex T ∧ convexHull ℝ (T : Set E) ⊆ U ∧ convexHull ℝ (T : Set E) ∈ 𝓝 p := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (n + 2)) (k := ℝ) (V
      := E)
    (P := E) (by rw [Fintype.card_fin, hn])
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  set c : E := ((n : ℝ) + 2)⁻¹ • ∑ i, b i with hc
  have hsum_c : ∑ i, (b i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_ofNat, hc, smul_smul,
      mul_inv_cancel₀ hn2, one_smul, sub_self]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  set R : ℝ := ∑ i, ‖b i - c‖ with hR
  have hRi : ∀ i, ‖b i - c‖ ≤ R := fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (b j - c)) (Finset.mem_univ i)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => norm_nonneg _
  set ε : ℝ := δ / (2 * (R + 1)) with hε
  have hε0 : 0 < ε := div_pos hδ (by positivity)
  have hεR : ε * R < δ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let q : Fin (n + 2) → E := fun i => p + ε • (b i - c)
  have hqinj : Function.Injective q := by
    intro i j hij
    have h1 : ε • (b i - c) = ε • (b j - c) := add_left_cancel hij
    have h2 := smul_right_injective E hε0.ne' h1
    exact b.ind.injective (sub_left_injective h2)
  have hqind : AffineIndependent ℝ q := by
    rw [affineIndependent_iff]
    intro s w hw hs
    refine affineIndependent_iff.mp b.ind s w hw ?_
    have h : ∑ i ∈ s, w i • q i = (∑ i ∈ s, w i) • (p - ε • c) + ε • ∑ i ∈ s, w i • b i := by
      rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [q, smul_add, smul_sub, smul_smul, mul_comm (w i) ε]
      abel
    rw [h, hw, zero_smul, zero_add] at hs
    rcases smul_eq_zero.mp hs with h0 | h0
    · exact absurd h0 hε0.ne'
    · exact h0
  have hpsum : ∑ i, ((n : ℝ) + 2)⁻¹ • q i = p := by
    simp only [q, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_c, smul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_ofNat, smul_smul, inv_mul_cancel₀ hn2,
      one_smul]
  have hrange : Set.range q = ((Finset.univ.image q : Finset E) : Set E) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨Finset.univ.image q, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hqind.range
    rw [hrange] at h
    exact h
  · rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]
  · refine ⟨fun _ => ((n : ℝ) + 2)⁻¹, fun _ _ => inv_pos.mpr (by positivity), ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_image_of_injective _ hqinj, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_inv_cancel₀ hn2]
    · rw [Finset.sum_image fun i _ j _ h => hqinj h]
      exact hpsum
  · refine (convexHull_min ?_ (convex_ball p δ)).trans hball
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [q, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
    calc ε * ‖b i - c‖ ≤ ε * R := by gcongr; exact hRi i
      _ < δ := hεR
  · have htop : affineSpan ℝ (Set.range q) = ⊤ := by
      rw [hqind.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin, hn]
    let b' : AffineBasis (Fin (n + 2)) ℝ E := ⟨q, hqind, htop⟩
    have hb' : ⇑b' = q := rfl
    have hcent : Finset.univ.centroid ℝ q = p := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
      simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
        Nat.cast_ofNat]
      exact hpsum
    have hcoord : ∀ i, 0 < b'.coord i p := by
      intro i
      have h := b'.coord_apply_centroid (s := Finset.univ) (Finset.mem_univ i)
      rw [hb', hcent] at h
      rw [h, Finset.card_univ, Fintype.card_fin]
      positivity
    have hint : p ∈ interior (convexHull ℝ (Set.range q)) := by
      rw [← hb', b'.interior_convexHull]
      exact hcoord
    rw [hrange] at hint
    exact mem_interior_iff_mem_nhds.mp hint

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplexBoundary


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SimplicialImage ====
section Mod_SimplicialImage
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem injOn_of_injOn_simplicialMap (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
    (hinj : InjOn (simplicialMap K φ) K.space) {σ : Finset E} (hσ : σ ∈ K.faces) :
    InjOn φ (σ : Set E) := by
  intro v hv w hw hvw
  have hv' : {v} ∈ K.faces :=
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hw' : {w} ∈ K.faces :=
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  refine hinj (K.convexHull_subset_space hσ (subset_convexHull ℝ _ hv))
    (K.convexHull_subset_space hσ (subset_convexHull ℝ _ hw)) ?_
  rw [simplicialMap_vertex K φ hv', simplicialMap_vertex K φ hw', hvw]

theorem image_convexHull_simplicialMap [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (φ : E → F) {σ : Finset E} (hσ : σ ∈ K.faces) (hφ : InjOn φ (σ : Set E)) :
    simplicialMap K φ '' convexHull ℝ (σ : Set E) =
      convexHull ℝ ((σ.image φ : Finset F) : Set F) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact simplicialMap_mem_convexHull_image K φ hσ hx
  · intro y hy
    obtain ⟨μ, hμ₀, hμ₁, hμy⟩ := mem_convexHull_iff_exists_weights.mp hy
    have hinj : ∀ v ∈ σ, ∀ w ∈ σ, φ v = φ w → v = w := fun v hv w hw h => hφ hv hw h
    rw [Finset.sum_image hinj] at hμ₁ hμy
    have hx : ∑ v ∈ σ, μ (φ v) • v ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun v hv => hμ₀ _ (Finset.mem_image_of_mem φ hv)) hμ₁
        fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    refine ⟨_, hx, ?_⟩
    rw [simplicialMap_eq_of_mem K φ hσ hx, ← hμy]
    exact Finset.sum_congr rfl fun v hv => by rw [weights_eq (K.indep hσ) hx hμ₁ rfl v hv]

section Image

variable [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)

def simplicialImageFaces : Set (Finset F) := {t | ∃ σ ∈ K.faces, t = σ.image φ}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem simplicialImageFaces_isRelLowerSet :
    IsRelLowerSet (simplicialImageFaces K φ) Finset.Nonempty := by
  rintro t ⟨σ, hσ, rfl⟩
  refine ⟨(K.nonempty_of_mem_faces hσ).image φ, fun g hgt hg => ?_⟩
  refine ⟨σ.filter fun v => φ v ∈ g, ?_, (image_filter_mem_eq hgt).symm⟩
  refine K.down_closed hσ (Finset.filter_subset _ _) ?_
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hgt hu)
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, hu⟩⟩

theorem simplicialImageFaces_inter (hinj : InjOn (simplicialMap K φ) K.space) {t₁ t₂ : Finset F}
    (h₁ : t₁ ∈ simplicialImageFaces K φ) (h₂ : t₂ ∈ simplicialImageFaces K φ) :
    convexHull ℝ (t₁ : Set F) ∩ convexHull ℝ (t₂ : Set F) ⊆
      convexHull ℝ ((t₁ : Set F) ∩ (t₂ : Set F)) := by
  classical
  obtain ⟨σ₁, hσ₁, rfl⟩ := h₁
  obtain ⟨σ₂, hσ₂, rfl⟩ := h₂
  rintro y ⟨hy₁, hy₂⟩
  rw [← image_convexHull_simplicialMap K φ hσ₁ (injOn_of_injOn_simplicialMap K φ hinj hσ₁)] at hy₁
  rw [← image_convexHull_simplicialMap K φ hσ₂ (injOn_of_injOn_simplicialMap K φ hinj hσ₂)] at hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, hx⟩ := hy₂
  have heq : x₂ = x₁ :=
    hinj (K.convexHull_subset_space hσ₂ hx₂) (K.convexHull_subset_space hσ₁ hx₁) hx
  rw [heq] at hx₂
  have hxν : x₁ ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hσ₁ hσ₂ ⟨hx₁, hx₂⟩
  have hν : σ₁ ∩ σ₂ ∈ K.faces := by
    refine K.down_closed hσ₁ Finset.inter_subset_left ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty, convexHull_empty] at hxν
    exact hxν
  rw [← Finset.coe_inter]
  exact convexHull_mono (Finset.coe_subset.mpr (Finset.image_inter_subset φ σ₁ σ₂))
    (simplicialMap_mem_convexHull_image K φ hν hxν)

variable (hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image φ} → F))
  (hinj : InjOn (simplicialMap K φ) K.space)

def simplicialImage : Geometry.SimplicialComplex ℝ F where
  faces := simplicialImageFaces K φ
  isRelLowerSet_faces := simplicialImageFaces_isRelLowerSet K φ
  indep := by
    rintro t ⟨σ, hσ, rfl⟩
    exact hind σ hσ
  inter_subset_convexHull h₁ h₂ := simplicialImageFaces_inter K φ hinj h₁ h₂

theorem mem_simplicialImage_faces_iff {t : Finset F} :
    t ∈ (simplicialImage K φ hind hinj).faces ↔ ∃ σ ∈ K.faces, t = σ.image φ := Iff.rfl

theorem simplicialImage_faces_finite [Finite K.faces] :
    (simplicialImage K φ hind hinj).faces.Finite := by
  refine ((Set.toFinite K.faces).image fun σ => σ.image φ).subset ?_
  rintro t ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ, rfl⟩

theorem simplicialImage_space :
    (simplicialImage K φ hind hinj).space = simplicialMap K φ '' K.space := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ⟨σ, hσ, rfl⟩, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    rw [← image_convexHull_simplicialMap K φ hσ (injOn_of_injOn_simplicialMap K φ hinj hσ)] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hσ hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_, ⟨_, carrierFace_mem hx, rfl⟩,
      simplicialMap_mem_convexHull_image K φ (carrierFace_mem hx) (mem_convexHull_carrierFace hx)⟩

theorem isPLHomeomorphOn_simplicialImage [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Finite K.faces] :
    IsPLHomeomorphOn (simplicialMap K φ) K.space (simplicialImage K φ hind hinj).space := by
  classical
  have : Finite (simplicialImage K φ hind hinj).faces :=
    (simplicialImage_faces_finite K φ hind hinj).to_subtype
  let V : Set E := {v | {v} ∈ K.faces}
  have hV : ∀ v ∈ V, v ∈ K.space := fun v hv =>
    K.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hφV : InjOn φ V := by
    intro v hv w hw hvw
    refine hinj (hV v hv) (hV w hw) ?_
    rw [simplicialMap_vertex K φ hv, simplicialMap_vertex K φ hw, hvw]
  have hmemV : ∀ σ ∈ K.faces, ∀ v ∈ σ, v ∈ V := fun σ hσ v hv =>
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hψφ : ∀ σ ∈ K.faces, ∀ v ∈ σ, Function.invFunOn φ V (φ v) = v := fun σ hσ v hv =>
    hφV.leftInvOn_invFunOn (hmemV σ hσ v hv)
  refine isPLHomeomorphOn_simplicialMap K (simplicialImage K φ hind hinj) φ
    (Function.invFunOn φ V) (fun σ hσ => ⟨σ, hσ, rfl⟩) ?_ hψφ ?_
  · rintro t ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    have : σ.image (Function.invFunOn φ V ∘ φ) = σ.image id :=
      Finset.image_congr fun v hv => hψφ σ hσ v hv
    rw [this, Finset.image_id]
    exact hσ
  · rintro t ⟨σ, hσ, rfl⟩ u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [hψφ σ hσ v hv]

end Image

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplicialImage


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.RadialProjection ====
section Mod_RadialProjection
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_zero_of_sum_eq_zero_of_affineIndependent {t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) {a : E → ℝ} (h₀ : ∑ v ∈ t, a v = 0)
    (h₁ : ∑ v ∈ t, a v • v = 0) : ∀ v ∈ t, a v = 0 := by
  have h := affineIndependent_iff.mp ht Finset.univ (fun i : t => a i) ?_ ?_
  · intro v hv
    exact h ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.sum_coe_sort t a]
    exact h₀
  · rw [Finset.sum_coe_sort t fun v => a v • v]
    exact h₁

theorem affineIndependent_of_forall_eq_zero {t : Finset E}
    (h : ∀ a : E → ℝ, ∑ v ∈ t, a v = 0 → ∑ v ∈ t, a v • v = 0 → ∀ v ∈ t, a v = 0) :
    AffineIndependent ℝ ((↑) : t → E) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hvs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
  let m : E → ℝ := fun v => if hv : v ∈ t then w ⟨v, hv⟩ else 0
  have hm : ∀ i : t, m i = w i := fun i => by simp [m, i.2]
  have hm₀ : ∑ v ∈ t, m v = 0 := by
    rw [← Finset.sum_coe_sort t m]
    simp_rw [hm]
    exact hw
  have hm₁ : ∑ v ∈ t, m v • v = 0 := by
    rw [← Finset.sum_coe_sort t fun v => m v • v]
    simp_rw [hm]
    exact hvs
  intro i
  rw [← hm i]
  exact h m hm₀ hm₁ i i.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_pos_of_weights {σ : Finset E} {μ c : E → ℝ} (hμ₀ : ∀ v ∈ σ, 0 ≤ μ v)
    (hμ₁ : ∑ v ∈ σ, μ v = 1) (hc : ∀ v ∈ σ, 0 < c v) : 0 < ∑ v ∈ σ, μ v * c v := by
  by_contra h
  have hnn : 0 ≤ ∑ v ∈ σ, μ v * c v :=
    Finset.sum_nonneg fun v hv => mul_nonneg (hμ₀ v hv) (hc v hv).le
  have h0 : ∑ v ∈ σ, μ v * c v = 0 := le_antisymm (not_lt.mp h) hnn
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
    mul_nonneg (hμ₀ v hv) (hc v hv).le).mp h0
  have : ∑ v ∈ σ, μ v = 0 := Finset.sum_eq_zero fun v hv => by
    rcases mul_eq_zero.mp (hall v hv) with h | h
    · exact h
    · exact absurd h (hc v hv).ne'
  linarith

theorem sum_smul_radial_eq {σ : Finset E} {lam c : E → ℝ} (hlam : ∑ v ∈ σ, lam v = 1) (p : E)
    (hS : ∑ v ∈ σ, lam v * c v ≠ 0) :
    ∑ v ∈ σ, lam v • (p + c v • (v - p)) =
      p + (∑ v ∈ σ, lam v * c v) •
        ((∑ v ∈ σ, ((∑ u ∈ σ, lam u * c u)⁻¹ * (lam v * c v)) • v) - p) := by
  have h2 : (∑ v ∈ σ, lam v * c v) • ∑ v ∈ σ, ((∑ u ∈ σ, lam u * c u)⁻¹ * (lam v * c v)) • v =
      ∑ v ∈ σ, (lam v * c v) • v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, mul_inv_cancel_left₀ hS]
  rw [smul_sub, h2]
  simp_rw [smul_add, smul_sub, smul_smul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.sum_smul]
  rw [hlam, one_smul]

theorem simplicialMap_radialProj_eq (L' : Geometry.SimplicialComplex ℝ E) (p : E) (S : Set E)
    {σ : Finset E} (hσ : σ ∈ L'.faces) {x : E} (hx : x ∈ convexHull ℝ (σ : Set E)) :
    ∃ (T : ℝ) (z : E), 0 < T ∧ z ∈ convexHull ℝ (σ : Set E) ∧
      simplicialMap L' (radialProj p S) x = p + T • (z - p) ∧
      ∀ v ∈ σ, weights σ x v * radialRatio p S v = T * weights σ z v := by
  have hlam₀ : ∀ v ∈ σ, 0 ≤ weights σ x v := fun v hv => weights_nonneg hx hv
  have hlam₁ : ∑ v ∈ σ, weights σ x v = 1 := sum_weights hx
  have hc_pos : ∀ v, 0 < radialRatio p S v := radialRatio_pos p S
  have hT : 0 < ∑ v ∈ σ, weights σ x v * radialRatio p S v :=
    sum_pos_of_weights hlam₀ hlam₁ fun v _ => hc_pos v
  have hz₀ : ∀ v ∈ σ, 0 ≤ (∑ u ∈ σ, weights σ x u * radialRatio p S u)⁻¹ *
      (weights σ x v * radialRatio p S v) := fun v hv =>
    mul_nonneg (inv_pos.mpr hT).le (mul_nonneg (hlam₀ v hv) (hc_pos v).le)
  have hz₁ : ∑ v ∈ σ, (∑ u ∈ σ, weights σ x u * radialRatio p S u)⁻¹ *
      (weights σ x v * radialRatio p S v) = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hT.ne']
  have hz : ∑ v ∈ σ, ((∑ u ∈ σ, weights σ x u * radialRatio p S u)⁻¹ *
      (weights σ x v * radialRatio p S v)) • v ∈ convexHull ℝ (σ : Set E) :=
    (convex_convexHull ℝ _).sum_mem hz₀ hz₁ fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  refine ⟨_, _, hT, hz, ?_, fun v hv => ?_⟩
  · rw [simplicialMap_eq_of_mem L' _ hσ hx]
    exact sum_smul_radial_eq hlam₁ p hT.ne'
  · rw [weights_eq (L'.indep hσ) hz hz₁ rfl v hv, mul_inv_cancel_left₀ hT.ne']

theorem injOn_simplicialMap_radialProj (p : E) (L' : Geometry.SimplicialComplex ℝ E)
    (hL' : IsConeBase p L') (S : Set E) :
    InjOn (simplicialMap L' (radialProj p S)) L'.space := by
  classical
  intro x₁ hx₁ x₂ hx₂ hx
  obtain ⟨σ₁, hσ₁, hx₁σ⟩ := L'.mem_space_iff.mp hx₁
  obtain ⟨σ₂, hσ₂, hx₂σ⟩ := L'.mem_space_iff.mp hx₂
  obtain ⟨T₁, z₁, hT₁, hz₁, he₁, hw₁⟩ := simplicialMap_radialProj_eq L' p S hσ₁ hx₁σ
  obtain ⟨T₂, z₂, hT₂, hz₂, he₂, hw₂⟩ := simplicialMap_radialProj_eq L' p S hσ₂ hx₂σ
  have hz₁L : z₁ ∈ L'.space := L'.convexHull_subset_space hσ₁ hz₁
  have hz₂L : z₂ ∈ L'.space := L'.convexHull_subset_space hσ₂ hz₂
  rw [he₁, he₂, add_right_inj] at hx
  have hzz : z₂ = z₁ := by
    refine hL'.radial z₁ hz₁L z₂ hz₂L (T₁ / T₂) (div_pos hT₁ hT₂) ?_
    rw [div_eq_inv_mul, mul_smul, hx, smul_smul, inv_mul_cancel₀ hT₂.ne', one_smul,
      add_sub_cancel]
  rw [hzz] at hz₂ hw₂ hx
  have hTT : T₂ = T₁ := by
    have hne : z₁ - p ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz₁L hL'.notMem_space)
    have h0 : (T₁ - T₂) • (z₁ - p) = 0 := by rw [sub_smul, hx, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hne
  have hzν : z₁ ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact L'.inter_subset_convexHull hσ₁ hσ₂ ⟨hz₁, hz₂⟩
  have hc_pos : ∀ v, 0 < radialRatio p S v := radialRatio_pos p S
  have hx₁' : ∑ v ∈ σ₁ ∩ σ₂, weights σ₁ x₁ v • v = x₁ := by
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hvν => ?_).trans
      (sum_weights_smul hx₁σ)
    have h0 : weights σ₁ z₁ v = 0 :=
      weights_eq_zero_of_subset_of_notMem (L'.indep hσ₁) Finset.inter_subset_left hzν hv hvν
    have h := hw₁ v hv
    rw [h0, mul_zero, mul_eq_zero] at h
    rcases h with h | h
    · rw [h, zero_smul]
    · exact absurd h (hc_pos v).ne'
  have hx₂' : ∑ v ∈ σ₁ ∩ σ₂, weights σ₂ x₂ v • v = x₂ := by
    refine (Finset.sum_subset Finset.inter_subset_right fun v hv hvν => ?_).trans
      (sum_weights_smul hx₂σ)
    have h0 : weights σ₂ z₁ v = 0 :=
      weights_eq_zero_of_subset_of_notMem (L'.indep hσ₂) Finset.inter_subset_right hzν hv hvν
    have h := hw₂ v hv
    rw [h0, mul_zero, mul_eq_zero] at h
    rcases h with h | h
    · rw [h, zero_smul]
    · exact absurd h (hc_pos v).ne'
  calc x₁ = ∑ v ∈ σ₁ ∩ σ₂, weights σ₁ x₁ v • v := hx₁'.symm
    _ = ∑ v ∈ σ₁ ∩ σ₂, weights σ₂ x₂ v • v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv₁ : v ∈ σ₁ := Finset.mem_of_mem_inter_left hv
        have hv₂ : v ∈ σ₂ := Finset.mem_of_mem_inter_right hv
        have e₁ : weights σ₁ z₁ v = weights (σ₁ ∩ σ₂) z₁ v :=
          weights_eq_of_subset_of_mem (L'.indep hσ₁) Finset.inter_subset_left hzν hv
        have e₂ : weights σ₂ z₁ v = weights (σ₁ ∩ σ₂) z₁ v :=
          weights_eq_of_subset_of_mem (L'.indep hσ₂) Finset.inter_subset_right hzν hv
        have h₁ := hw₁ v hv₁
        have h₂ := hw₂ v hv₂
        rw [e₁] at h₁
        rw [e₂, hTT] at h₂
        rw [mul_right_cancel₀ (hc_pos v).ne' (h₁.trans h₂.symm)]
    _ = x₂ := hx₂'

theorem affineIndependent_image_radialProj [DecidableEq E] (p : E)
    (L' : Geometry.SimplicialComplex ℝ E) (hL' : IsConeBase p L') (S : Set E) {σ : Finset E}
    (hσ : σ ∈ L'.faces) :
    AffineIndependent ℝ ((↑) : {u // u ∈ σ.image (radialProj p S)} → E) := by
  have hc_pos : ∀ v, 0 < radialRatio p S v := radialRatio_pos p S
  have hvert : ∀ v ∈ σ, v ∈ L'.space := fun v hv =>
    L'.convexHull_subset_space hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
  have hrinj : ∀ v ∈ σ, ∀ w ∈ σ, radialProj p S v = radialProj p S w → v = w := by
    intro v hv w hw hvw
    refine (hL'.radial v (hvert v hv) w (hvert w hw) (radialRatio p S v / radialRatio p S w)
      (div_pos (hc_pos v) (hc_pos w)) ?_).symm
    have h : radialRatio p S v • (v - p) = radialRatio p S w • (w - p) := by
      rw [← radialProj_sub, ← radialProj_sub, hvw]
    rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ (hc_pos w).ne', one_smul,
      add_sub_cancel]
  refine affineIndependent_of_forall_eq_zero fun a ha₀ ha₁ => ?_
  rw [Finset.sum_image hrinj] at ha₀ ha₁
  have hpσ : p ∉ σ := fun h => hL'.notMem_space (hvert p h)
  have hind : AffineIndependent ℝ ((↑) : {x // x ∈ (insert p σ : Finset E)} → E) := by
    have h := hL'.indep σ hσ
    rwa [← Finset.coe_insert] at h
  let b : E → ℝ := fun v =>
    if v = p then -(∑ u ∈ σ, a (radialProj p S u) * radialRatio p S u)
    else a (radialProj p S v) * radialRatio p S v
  have hb : ∀ v ∈ σ, b v = a (radialProj p S v) * radialRatio p S v := fun v hv => by
    simp only [b, if_neg (ne_of_mem_of_not_mem hv hpσ)]
  have hb₀ : ∑ v ∈ insert p σ, b v = 0 := by
    rw [Finset.sum_insert hpσ, Finset.sum_congr rfl hb]
    simp [b]
  have hb₁ : ∑ v ∈ insert p σ, b v • v = 0 := by
    rw [Finset.sum_insert hpσ, Finset.sum_congr rfl fun v hv => by rw [hb v hv]]
    simp only [b, if_true]
    have hsplit : ∑ v ∈ σ, a (radialProj p S v) • radialProj p S v =
        ∑ v ∈ σ, a (radialProj p S v) • p +
          ∑ v ∈ σ, (a (radialProj p S v) * radialRatio p S v) • (v - p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← smul_smul, ← smul_add, ← radialProj_sub, add_sub_cancel]
    rw [hsplit, ← Finset.sum_smul, ha₀, zero_smul, zero_add] at ha₁
    simp_rw [smul_sub] at ha₁
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_zero] at ha₁
    rw [ha₁, neg_smul, neg_add_cancel]
  have hzero := eq_zero_of_sum_eq_zero_of_affineIndependent hind hb₀ hb₁
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  have h := hzero v (Finset.mem_insert_of_mem hv)
  rw [hb v hv, mul_eq_zero] at h
  rcases h with h | h
  · exact h
  · exact absurd h (hc_pos v).ne'

theorem radialProj_mem_convexHull_image [DecidableEq E] (p : E)
    (L : Geometry.SimplicialComplex ℝ E) (hrayL : IsRadiallyInjective p L.space) {σ : Finset E}
    (hσ : ∃ τ ∈ L.faces, ∀ v ∈ σ, radialProj p L.space v ∈ convexHull ℝ (τ : Set E)) {w : E}
    (hw : w ∈ convexHull ℝ (σ : Set E)) (hwL : ∃ t : ℝ, 0 < t ∧ p + t • (w - p) ∈ L.space) :
    radialProj p L.space w ∈
      convexHull ℝ ((σ.image (radialProj p L.space) : Finset E) : Set E) := by
  obtain ⟨τ, hτ, hrτ⟩ := hσ
  have hrw : radialProj p L.space w ∈ L.space := radialProj_mem hwL
  have hμ₀ : ∀ v ∈ σ, 0 ≤ weights σ w v := fun v hv => weights_nonneg hw hv
  have hμ₁ : ∑ v ∈ σ, weights σ w v = 1 := sum_weights hw
  have hμw : ∑ v ∈ σ, weights σ w v • v = w := sum_weights_smul hw
  have hc_pos : ∀ v, 0 < radialRatio p L.space v := radialRatio_pos p L.space
  let β : E → ℝ := fun v => radialRatio p L.space w * weights σ w v * (radialRatio p L.space v)⁻¹
  have hβ₀ : ∀ v ∈ σ, 0 ≤ β v := fun v hv =>
    mul_nonneg (mul_nonneg (hc_pos w).le (hμ₀ v hv)) (inv_pos.mpr (hc_pos v)).le
  have hB : 0 < ∑ v ∈ σ, β v := by
    have : ∑ v ∈ σ, β v =
        ∑ v ∈ σ, weights σ w v * (radialRatio p L.space w * (radialRatio p L.space v)⁻¹) :=
      Finset.sum_congr rfl fun v _ => by simp only [β]; ring
    rw [this]
    exact sum_pos_of_weights hμ₀ hμ₁ fun v _ => mul_pos (hc_pos w) (inv_pos.mpr (hc_pos v))
  have hkey : radialProj p L.space w - p = ∑ v ∈ σ, β v • (radialProj p L.space v - p) := by
    rw [radialProj_sub]
    simp_rw [radialProj_sub p L.space, smul_smul]
    have hβc : ∀ v ∈ σ, β v * radialRatio p L.space v = radialRatio p L.space w * weights σ w v :=
      fun v hv => by
        simp only [β]
        rw [mul_assoc, inv_mul_cancel₀ (hc_pos v).ne', mul_one]
    rw [Finset.sum_congr rfl fun v hv => by rw [hβc v hv]]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hμ₁, one_smul, hμw]
  have hq₀ : ∀ v ∈ σ, 0 ≤ (∑ u ∈ σ, β u)⁻¹ * β v := fun v hv =>
    mul_nonneg (inv_pos.mpr hB).le (hβ₀ v hv)
  have hq₁ : ∑ v ∈ σ, (∑ u ∈ σ, β u)⁻¹ * β v = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hB.ne']
  have hqmem : ∑ v ∈ σ, ((∑ u ∈ σ, β u)⁻¹ * β v) • radialProj p L.space v ∈
      convexHull ℝ ((σ.image (radialProj p L.space) : Finset E) : Set E) :=
    (convex_convexHull ℝ _).sum_mem hq₀ hq₁ fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
  have himg : convexHull ℝ ((σ.image (radialProj p L.space) : Finset E) : Set E) ⊆ L.space := by
    refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans (L.convexHull_subset_space hτ)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact hrτ v hv
  have hq : ∑ v ∈ σ, ((∑ u ∈ σ, β u)⁻¹ * β v) • radialProj p L.space v =
      p + (∑ u ∈ σ, β u)⁻¹ • (radialProj p L.space w - p) := by
    rw [hkey, Finset.smul_sum]
    simp_rw [smul_smul, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hq₁, one_smul]
    abel
  have := hrayL _ (himg hqmem) _ hrw _ hB (by
    rw [hq, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hB.ne', one_smul, add_sub_cancel])
  rw [this]
  exact hqmem

theorem image_simplicialMap_radialProj_eq (p : E) (L L' : Geometry.SimplicialComplex ℝ E)
    (hrayL : IsRadiallyInjective p L.space) (hL' : IsConeBase p L')
    (hadapt : ∀ σ ∈ L'.faces, ∃ τ ∈ L.faces, ∀ w ∈ σ,
      ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E))
    (hsurj : ∀ x ∈ L.space, ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ L'.space) :
    simplicialMap L' (radialProj p L.space) '' L'.space = L.space := by
  classical
  have hτ : ∀ σ ∈ L'.faces, ∃ τ ∈ L.faces, ∀ v ∈ σ,
      radialProj p L.space v ∈ convexHull ℝ (τ : Set E) := by
    intro σ hσ
    obtain ⟨τ, hτ, h⟩ := hadapt σ hσ
    refine ⟨τ, hτ, fun v hv => ?_⟩
    obtain ⟨s, hs, hmem⟩ := h v hv
    rw [← hrayL.eq_radialProj hs (L.convexHull_subset_space hτ hmem)]
    exact hmem
  have hinj := injOn_simplicialMap_radialProj p L' hL' L.space
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hσ := carrierFace_mem hx
    have hxσ := mem_convexHull_carrierFace hx
    obtain ⟨τ, hτ', hrτ⟩ := hτ _ hσ
    refine L.convexHull_subset_space hτ' ?_
    refine (convexHull_min ?_ (convex_convexHull ℝ _))
      (simplicialMap_mem_convexHull_image L' _ hσ hxσ)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact hrτ v hv
  · intro x hx
    obtain ⟨s, hs, hw⟩ := hsurj x hx
    have hσ := carrierFace_mem hw
    have hwσ := mem_convexHull_carrierFace hw
    have h1 : p + s⁻¹ • (p + s • (x - p) - p) = x := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel]
    have hmem : p + s⁻¹ • (p + s • (x - p) - p) ∈ L.space := by
      rw [h1]
      exact hx
    have hrw : radialProj p L.space (p + s • (x - p)) = x :=
      (hrayL.eq_radialProj (inv_pos.mpr hs) hmem).symm.trans h1
    have hmemimg := radialProj_mem_convexHull_image p L hrayL (hτ _ hσ) hwσ
      ⟨s⁻¹, inv_pos.mpr hs, hmem⟩
    rw [hrw, ← image_convexHull_simplicialMap L' _ hσ
      (injOn_of_injOn_simplicialMap L' _ hinj hσ)] at hmemimg
    exact image_mono (L'.convexHull_subset_space hσ) hmemimg

theorem exists_isPLHomeomorphOn_of_radial [FiniteDimensional ℝ E] (p : E)
    (L L' : Geometry.SimplicialComplex ℝ E) [Finite L'.faces]
    (hrayL : IsRadiallyInjective p L.space) (hL' : IsConeBase p L')
    (hadapt : ∀ σ ∈ L'.faces, ∃ τ ∈ L.faces, ∀ w ∈ σ,
      ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E))
    (hsurj : ∀ x ∈ L.space, ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ L'.space) :
    ∃ f : E → E, IsPLHomeomorphOn f L'.space L.space := by
  classical
  refine ⟨simplicialMap L' (radialProj p L.space), ?_⟩
  have h := isPLHomeomorphOn_simplicialImage L' (radialProj p L.space)
    (fun σ hσ => affineIndependent_image_radialProj p L' hL' L.space hσ)
    (injOn_simplicialMap_radialProj p L' hL' L.space)
  rwa [simplicialImage_space, image_simplicialMap_radialProj_eq p L L' hrayL hL' hadapt hsurj]
    at h

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RadialProjection


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.ConeBase ====
section Mod_ConeBase
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Insert

variable [DecidableEq E]

theorem affineIndependent_insert_iff {p : E} {τ : Finset E} (hpτ : p ∉ τ)
    (hτ : AffineIndependent ℝ ((↑) : τ → E)) :
    AffineIndependent ℝ ((↑) : {x // x ∈ (insert p τ : Finset E)} → E) ↔
      ¬ ∃ c : E → ℝ, ∑ v ∈ τ, c v = 1 ∧ ∑ v ∈ τ, c v • v = p := by
  constructor
  · rintro h ⟨c, hc₁, hcp⟩
    let e : E → ℝ := fun u => if u = p then 1 else -c u
    have he : ∀ u ∈ τ, e u = -c u := fun u hu => by
      simp only [e, if_neg (ne_of_mem_of_not_mem hu hpτ)]
    have h₀ : ∑ u ∈ insert p τ, e u = 0 := by
      rw [Finset.sum_insert hpτ, Finset.sum_congr rfl he, Finset.sum_neg_distrib, hc₁]
      simp [e]
    have h₁ : ∑ u ∈ insert p τ, e u • u = 0 := by
      rw [Finset.sum_insert hpτ, Finset.sum_congr rfl fun u hu => by rw [he u hu]]
      simp only [e, if_true, one_smul, neg_smul, Finset.sum_neg_distrib, hcp, add_neg_cancel]
    have := eq_zero_of_sum_eq_zero_of_affineIndependent h h₀ h₁ p (Finset.mem_insert_self p τ)
    simp [e] at this
  · intro hnot
    refine affineIndependent_of_forall_eq_zero fun a ha₀ ha₁ => ?_
    rw [Finset.sum_insert hpτ] at ha₀ ha₁
    by_cases hap : a p = 0
    · rw [hap, zero_add] at ha₀
      rw [hap, zero_smul, zero_add] at ha₁
      have := eq_zero_of_sum_eq_zero_of_affineIndependent hτ ha₀ ha₁
      intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · rw [h]
        exact hap
      · exact this u h
    · exfalso
      refine hnot ⟨fun v => -(a p)⁻¹ * a v, ?_, ?_⟩
      · rw [← Finset.mul_sum]
        have : ∑ v ∈ τ, a v = -a p := by linarith
        rw [this, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hap]
      · simp_rw [mul_smul]
        rw [← Finset.smul_sum, eq_neg_of_add_eq_zero_right ha₁, neg_smul, smul_neg, neg_neg,
          smul_smul, inv_mul_cancel₀ hap, one_smul]

end Insert

theorem IsConeBase.of_isSubdivision {p : E} {L L₁ : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) (h₁ : IsSubdivision L₁ L) : IsConeBase p L₁ where
  notMem_space := by
    rw [h₁.space_eq]
    exact h.notMem_space
  radial := by
    rw [h₁.space_eq]
    exact h.radial
  indep := by
    classical
    intro σ₁ hσ₁
    obtain ⟨σ, hσ, hsub⟩ := h₁.exists_face_subset hσ₁
    have hpσ₁ : p ∉ σ₁ := fun hp => h.notMem_space
      (h₁.space_eq ▸ L₁.convexHull_subset_space hσ₁ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)))
    have hpσ : p ∉ σ := h.notMem_face hσ
    have hindσ : AffineIndependent ℝ ((↑) : {x // x ∈ (insert p σ : Finset E)} → E) := by
      have := h.indep σ hσ
      rwa [← Finset.coe_insert] at this
    have hmem : ∀ v ∈ σ₁, v ∈ convexHull ℝ (σ : Set E) := fun v hv =>
      hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    rw [← Finset.coe_insert]
    refine (affineIndependent_insert_iff hpσ₁ (L₁.indep hσ₁)).mpr ?_
    rintro ⟨c, hc₁, hcp⟩
    refine (affineIndependent_insert_iff hpσ (L.indep hσ)).mp hindσ
      ⟨fun u => ∑ v ∈ σ₁, c v * weights σ v u, ?_, ?_⟩
    · rw [Finset.sum_comm, ← hc₁]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.mul_sum, sum_weights (hmem v hv), mul_one]
    · simp_rw [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm, ← hcp]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.smul_sum, sum_weights_smul (hmem v hv)]

theorem isConeBase_simplexBoundary {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 2 ≤ T.card) {p : E} (hp : p ∈ openSimplex T) :
    IsConeBase p (simplexBoundary T hT) where
  notMem_space := by
    classical
    rw [simplexBoundary_space T hT hcard]
    exact notMem_boundary_of_mem_openSimplex hT hp
  radial := by
    classical
    rw [simplexBoundary_space T hT hcard]
    exact isRadiallyInjective_boundary hT hp
  indep := by
    classical
    rintro τ ⟨hτT, -, hτ⟩
    have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
    have hpos := (mem_openSimplex_self_iff hT hpT).mp hp
    obtain ⟨v, hvT, hvτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hτT, hτ⟩)
    have hpτ : p ∉ τ := fun h => notMem_erase_of_mem_openSimplex hT hp hvT
      (Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem h hvτ, hτT h⟩)
    rw [← Finset.coe_insert]
    refine (affineIndependent_insert_iff hpτ (affineIndependent_of_subset hT hτT)).mpr ?_
    rintro ⟨c, hc₁, hcp⟩
    let c' : E → ℝ := fun u => if u ∈ τ then c u else 0
    have h := weights_eq hT hpT (w := c') ?_ ?_ v hvT
    · simp only [c', if_neg hvτ] at h
      exact (hpos v hvT).ne' h
    · simp only [c']
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτT]
      exact hc₁
    · simp only [c', ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτT]
      exact hcp

section ConeSubdivision

variable [DecidableEq E]

theorem coneComplex_isSubdivision {p : E} {L L₁ : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) (h₁ : IsSubdivision L₁ L) :
    IsSubdivision (coneComplex (h.of_isSubdivision h₁)) (coneComplex h) := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [mem_coneComplex_space_iff, mem_coneComplex_space_iff, h₁.space_eq]
  · rintro t (ht | rfl | ⟨σ₁, hσ₁, rfl⟩)
    · obtain ⟨σ, hσ, hsub⟩ := h₁.exists_face_subset ht
      exact ⟨σ, Or.inl hσ, hsub⟩
    · exact ⟨{p}, Or.inr (Or.inl rfl), subset_rfl⟩
    · obtain ⟨σ, hσ, hsub⟩ := h₁.exists_face_subset hσ₁
      refine ⟨insert p σ, Or.inr (Or.inr ⟨σ, hσ, rfl⟩), ?_⟩
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro u hu
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with h' | h'
      · rw [h']
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))
      · exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ))
          (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr h')))

end ConeSubdivision

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ConeBase


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.RelativeDerived ====
section Mod_RelativeDerived
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section RelFace

variable (K L L' : Geometry.SimplicialComplex ℝ E) (c : Finset E → E)

structure IsRelFace (τ : Finset E) (d : Finset (Finset E)) : Prop where
  base : τ = ∅ ∨ τ ∈ L'.faces
  flag : IsFlag K d
  notMem : ∀ s ∈ d, s ∉ L.faces
  subset : ∀ s ∈ d, (τ : Set E) ⊆ convexHull ℝ (s : Set E)
  nonempty : τ.Nonempty ∨ d.Nonempty

variable {K L L' c}

theorem IsRelFace.mono {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {τ' : Finset E} {d' : Finset (Finset E)} (hτ' : τ' ⊆ τ) (hd' : d' ⊆ d)
    (hne : τ'.Nonempty ∨ d'.Nonempty) : IsRelFace K L L' τ' d' where
  base := by
    rcases τ'.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · rcases h.base with hτ | hτ
      · exact absurd (hτ' h0.choose_spec) (by simp [hτ])
      · exact Or.inr (L'.down_closed hτ hτ' h0)
  flag := h.flag.mono hd'
  notMem := fun s hs => h.notMem s (hd' hs)
  subset := fun s hs => (Finset.coe_subset.mpr hτ').trans (h.subset s (hd' hs))
  nonempty := hne

theorem IsRelFace.subset_faces {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) : ∀ s ∈ d, s ∈ K.faces := fun _ hs => h.flag.mem_faces hs

theorem IsRelFace.convexHull_subset_of_mem {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {s : Finset E} (hs : s ∈ d) :
    convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s : Set E) :=
  convexHull_min (h.subset s hs) (convex_convexHull ℝ _)

variable (hL : L.faces ⊆ K.faces) (hL' : IsSubdivision L' L)
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)

include hL

theorem notMem_space_of_notMem_faces {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces) {x : E}
    (hx : x ∈ openSimplex s) : x ∉ L.space := by
  intro hxL
  obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
  exact hsL (L.down_closed ht (face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hL ht) hx hxt)
    (K.nonempty_of_mem_faces hs))

include hc

theorem c_notMem_space {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces) : c s ∉ L.space :=
  notMem_space_of_notMem_faces hL hs hsL (hc s hs)

include hL'

variable [DecidableEq E]

theorem IsRelFace.disjoint {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d) :
    Disjoint τ (d.image c) := by
  rw [Finset.disjoint_left]
  intro v hvτ hvd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hvd
  have hτ : τ ∈ L'.faces := by
    rcases h.base with h0 | h0
    · exact absurd (h0 ▸ hvτ) (Finset.notMem_empty _)
    · exact h0
  have hvL : c s ∈ L.space := hL'.space_eq ▸
    L'.convexHull_subset_space hτ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvτ))
  exact c_notMem_space hL hc (h.subset_faces s hs) (h.notMem s hs) hvL

theorem IsRelFace.exists_vertex_avoiding {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    ∃ v ∈ u, (∀ w ∈ τ, weights u w v = 0) ∧ ∀ s ∈ d.erase u, weights u (c s) v = 0 := by
  classical
  have huK : u ∈ K.faces := h.subset_faces u hu
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨u', hu', htop'⟩ := (h.flag.mono (Finset.erase_subset u d)).exists_top hrest
    have hu'u : u' ⊂ u := Finset.ssubset_iff_subset_ne.mpr
      ⟨htop u' (Finset.mem_of_mem_erase hu'), Finset.ne_of_mem_erase hu'⟩
    obtain ⟨v, hvu, hvu'⟩ := Finset.exists_of_ssubset hu'u
    refine ⟨v, hvu, fun w hw => ?_, fun s hs => ?_⟩
    · exact weights_eq_zero_of_subset_of_notMem (K.indep huK) hu'u.subset
        (h.subset u' (Finset.mem_of_mem_erase hu') (Finset.mem_coe.mpr hw)) hvu hvu'
    · exact weights_eq_zero_of_subset_of_notMem (K.indep huK) hu'u.subset
        (convexHull_mono (Finset.coe_subset.mpr (htop' s hs))
          (openSimplex_subset_convexHull _ (hc s (h.subset_faces s (Finset.mem_of_mem_erase hs)))))
        hvu hvu'
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rcases τ.eq_empty_or_nonempty with hτ | hτ
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces huK
      refine ⟨v, hv, fun w hw => absurd (hτ ▸ hw) (Finset.notMem_empty w), fun s hs => ?_⟩
      rw [hrest] at hs
      exact absurd hs (Finset.notMem_empty s)
    · have hτ' : τ ∈ L'.faces := by
        rcases h.base with h0 | h0
        · exact absurd hτ (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact h0
      obtain ⟨t, ht, hτt⟩ := hL'.exists_face_subset hτ'
      have hτu : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact fun x hx => K.inter_subset_convexHull (hL ht) huK ⟨hτt hx, h.convexHull_subset_of_mem
            hu hx⟩
      have htu : t ∩ u ⊂ u := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => ?_⟩
        have hut : u ⊆ t := by
          intro v hv
          have : v ∈ t ∩ u := by
            rw [heq]
            exact hv
          exact (Finset.mem_inter.mp this).1
        exact h.notMem u hu (L.down_closed ht hut (K.nonempty_of_mem_faces huK))
      obtain ⟨v, hvu, hvtu⟩ := Finset.exists_of_ssubset htu
      refine ⟨v, hvu, fun w hw => ?_, fun s hs => ?_⟩
      · exact weights_eq_zero_of_subset_of_notMem (K.indep huK) htu.subset
          (hτu (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))) hvu hvtu
      · rw [hrest] at hs
        exact absurd hs (Finset.notMem_empty s)

omit hL hL' in
theorem IsRelFace.points_subset {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    ((τ ∪ d.image c : Finset E) : Set E) ⊆ convexHull ℝ (u : Set E) := by
  intro x hx
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
  · exact h.subset u hu (Finset.mem_coe.mpr hx)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr (htop s hs))
      (openSimplex_subset_convexHull _ (hc s (h.subset_faces s hs)))

omit hL hL' in
theorem IsRelFace.mem_openSimplex_top {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {x : E}
    (hx : x ∈ openSimplex (τ ∪ d.image c)) : x ∈ openSimplex u := by
  obtain ⟨l, hl₀, hl₁, hlx⟩ := hx
  have huK := h.subset_faces u hu
  have hpts := h.points_subset hc hu htop
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    rw [← hlx]
    exact (convex_convexHull ℝ _).sum_mem (fun w hw => (hl₀ w hw).le) hl₁
      fun w hw => hpts (Finset.mem_coe.mpr hw)
  rw [mem_openSimplex_self_iff (K.indep huK) hxu]
  intro v hv
  have hw := weights_sum_smul (K.indep huK) (τ ∪ d.image c) (p := fun w => w)
    (fun w hw => hpts (Finset.mem_coe.mpr hw)) (fun w hw => (hl₀ w hw).le) hl₁ v hv
  rw [hlx] at hw
  rw [hw]
  have hcu : c u ∈ τ ∪ d.image c := Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)
  refine Finset.sum_pos' (fun w hw => mul_nonneg (hl₀ w hw).le
    (weights_nonneg (hpts (Finset.mem_coe.mpr hw)) hv)) ⟨c u, hcu, mul_pos (hl₀ _ hcu) ?_⟩
  exact (mem_openSimplex_self_iff (K.indep huK) (openSimplex_subset_convexHull _ (hc u huK))).mp
    (hc u huK) v hv

omit hL hL' in
theorem IsRelFace.weights_top_eq {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {l : E → ℝ}
    (hl₀ : ∀ w ∈ τ ∪ d.image c, 0 ≤ l w) (hl₁ : ∑ w ∈ τ ∪ d.image c, l w = 1) {v : E} (hv : v ∈ u)
    (hτ : ∀ w ∈ τ, weights u w v = 0) (hd : ∀ s ∈ d.erase u, weights u (c s) v = 0) :
    weights u (∑ w ∈ τ ∪ d.image c, l w • w) v = l (c u) * weights u (c u) v := by
  have huK := h.subset_faces u hu
  have hpts := h.points_subset hc hu htop
  rw [weights_sum_smul (K.indep huK) (τ ∪ d.image c) (p := fun w => w)
    (fun w hw => hpts (Finset.mem_coe.mpr hw)) hl₀ hl₁ v hv]
  refine Finset.sum_eq_single (c u) (fun w hw hne => ?_)
    fun hcu => absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)) hcu
  rcases Finset.mem_union.mp hw with hw | hw
  · rw [hτ w hw, mul_zero]
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    have hsu : s ≠ u := fun hsu => hne (by rw [hsu])
    rw [hd s (Finset.mem_erase.mpr ⟨hsu, hs⟩), mul_zero]

theorem IsRelFace.top_coeff_le {τ τ' : Finset E} {d d' : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) (h' : IsRelFace K L L' τ' d') {u : Finset E} (hu : u ∈ d)
    (htop : ∀ s ∈ d, s ⊆ u) (hu' : u ∈ d') (htop' : ∀ s ∈ d', s ⊆ u) {l l' : E → ℝ}
    (hl₀ : ∀ w ∈ τ ∪ d.image c, 0 < l w) (hl₁ : ∑ w ∈ τ ∪ d.image c, l w = 1)
    (hl'₀ : ∀ w ∈ τ' ∪ d'.image c, 0 < l' w) (hl'₁ : ∑ w ∈ τ' ∪ d'.image c, l' w = 1)
    (heq : ∑ w ∈ τ ∪ d.image c, l w • w = ∑ w ∈ τ' ∪ d'.image c, l' w • w) :
    l' (c u) ≤ l (c u) := by
  have huK := h.subset_faces u hu
  obtain ⟨v, hv, hτv, hdv⟩ := h.exists_vertex_avoiding hL hL' hc hu htop
  have hleft := h.weights_top_eq hc hu htop (fun w hw => (hl₀ w hw).le) hl₁ hv hτv hdv
  have hpts' := h'.points_subset hc hu' htop'
  have hright : l' (c u) * weights u (c u) v ≤
      weights u (∑ w ∈ τ' ∪ d'.image c, l' w • w) v := by
    rw [weights_sum_smul (K.indep huK) (τ' ∪ d'.image c) (p := fun w => w)
      (fun w hw => hpts' (Finset.mem_coe.mpr hw)) (fun w hw => (hl'₀ w hw).le) hl'₁ v hv]
    exact Finset.single_le_sum (fun w hw => mul_nonneg (hl'₀ w hw).le
      (weights_nonneg (hpts' (Finset.mem_coe.mpr hw)) hv))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem c hu'))
  have hpos : 0 < weights u (c u) v :=
    (mem_openSimplex_self_iff (K.indep huK) (openSimplex_subset_convexHull _ (hc u huK))).mp
      (hc u huK) v hv
  rw [← heq, hleft] at hright
  exact le_of_mul_le_mul_right hright hpos

omit hL hL' in
theorem IsRelFace.erase_top_eq {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {u : Finset E} (hu : u ∈ d) (hcu : c u ∉ τ) :
    (τ ∪ d.image c).erase (c u) = τ ∪ (d.erase u).image c := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hne, hy | ⟨s, hs, rfl⟩⟩
    · exact Or.inl hy
    · exact Or.inr ⟨s, ⟨fun hsu => hne (by rw [hsu]), hs⟩, rfl⟩
  · rintro (hy | ⟨s, hs, rfl⟩)
    · exact ⟨fun hyc => hcu (hyc ▸ hy), Or.inl hy⟩
    · refine ⟨fun hcs => ?_, Or.inr ⟨s, hs.2, rfl⟩⟩
      exact hs.1 (injOn_faces_of_mem_openSimplex K hc (h.subset_faces s hs.2)
        (h.subset_faces u hu) hcs)

omit hL hL' hc in
theorem mem_openSimplex_erase_of_coeff_lt {S : Finset E} {l : E → ℝ} (hl₀ : ∀ w ∈ S, 0 < l w)
    (hl₁ : ∑ w ∈ S, l w = 1) {x : E} (hlx : ∑ w ∈ S, l w • w = x) {p : E} (hp : p ∈ S)
    (hlt : l p < 1) : (1 - l p)⁻¹ • (x - l p • p) ∈ openSimplex (S.erase p) := by
  have hne0 : 1 - l p ≠ 0 := (sub_pos.mpr hlt).ne'
  refine ⟨fun w => l w / (1 - l p),
    fun w hw => div_pos (hl₀ w (Finset.mem_of_mem_erase hw)) (sub_pos.mpr hlt), ?_, ?_⟩
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_erase_eq_sub hp, hl₁, mul_inv_cancel₀ hne0]
  · simp_rw [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum, Finset.sum_erase_eq_sub hp, hlx]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hL hL' hc in
theorem erase_nonempty_of_coeff_lt {S : Finset E} {l : E → ℝ}
    (hl₁ : ∑ w ∈ S, l w = 1) {p : E} (hp : p ∈ S) (hlt : l p < 1) : (S.erase p).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h1 : ∑ w ∈ S, l w = l p := by
    rw [← Finset.add_sum_erase S _ hp, hemp, Finset.sum_empty, add_zero]
  rw [hl₁] at h1
  exact absurd h1.symm hlt.ne

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] hL hL' hc in
theorem eq_singleton_of_coeff_eq_one {S : Finset E} {l : E → ℝ} (hl₀ : ∀ w ∈ S, 0 < l w)
    (hl₁ : ∑ w ∈ S, l w = 1) {p : E} (hp : p ∈ S) (hone : l p = 1) : S = {p} := by
  classical
  have hzero : ∑ w ∈ S.erase p, l w = 0 := by
    have := Finset.add_sum_erase S l hp
    rw [hl₁, hone] at this
    linarith
  have hemp : S.erase p = ∅ := by
    by_contra hne
    have hpos : 0 < ∑ w ∈ S.erase p, l w :=
      Finset.sum_pos (fun w hw => hl₀ w (Finset.mem_of_mem_erase hw))
        (Finset.nonempty_iff_ne_empty.mpr hne)
    exact absurd hzero hpos.ne'
  ext w
  rw [Finset.mem_singleton]
  constructor
  · intro hw
    by_contra hne
    have : w ∈ S.erase p := Finset.mem_erase.mpr ⟨hne, hw⟩
    rw [hemp] at this
    exact absurd this (Finset.notMem_empty w)
  · intro hw
    exact hw ▸ hp

theorem IsRelFace.eq_of_mem_openSimplex_aux :
    ∀ (n : ℕ) {τ τ' : Finset E} {d d' : Finset (Finset E)}, d.card ≤ n →
      IsRelFace K L L' τ d → IsRelFace K L L' τ' d' → ∀ {x : E},
        x ∈ openSimplex (τ ∪ d.image c) → x ∈ openSimplex (τ' ∪ d'.image c) →
          τ = τ' ∧ d = d' := by
  intro n
  induction n with
  | zero =>
    intro τ τ' d d' hcard h h' x hx hx'
    have hd : d = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hd
    have hτ : τ ∈ L'.faces := by
      rcases h.base with h0 | h0
      · rcases h.nonempty with hne | hne
        · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact absurd hne Finset.not_nonempty_empty
      · exact h0
    rw [Finset.image_empty, Finset.union_empty] at hx
    have hxL : x ∈ L.space :=
      hL'.space_eq ▸ L'.convexHull_subset_space hτ (openSimplex_subset_convexHull τ hx)
    rcases d'.eq_empty_or_nonempty with hd' | hd'
    · subst hd'
      rw [Finset.image_empty, Finset.union_empty] at hx'
      have hτ' : τ' ∈ L'.faces := by
        rcases h'.base with h0 | h0
        · rcases h'.nonempty with hne | hne
          · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
          · exact absurd hne Finset.not_nonempty_empty
        · exact h0
      exact ⟨face_eq_of_mem_openSimplex L' hτ hτ' hx hx', rfl⟩
    · obtain ⟨u', hu', htop'⟩ := h'.flag.exists_top hd'
      exact absurd hxL (notMem_space_of_notMem_faces hL (h'.subset_faces u' hu')
        (h'.notMem u' hu') (h'.mem_openSimplex_top hc hu' htop' hx'))
  | succ n ih =>
    intro τ τ' d d' hcard h h' x hx hx'
    rcases d.eq_empty_or_nonempty with hd | hd
    · exact ih (by rw [hd]; simp) h h' hx hx'
    obtain ⟨u, hu, htop⟩ := h.flag.exists_top hd
    have hxu : x ∈ openSimplex u := h.mem_openSimplex_top hc hu htop hx
    rcases d'.eq_empty_or_nonempty with hd' | hd'
    · subst hd'
      rw [Finset.image_empty, Finset.union_empty] at hx'
      have hτ' : τ' ∈ L'.faces := by
        rcases h'.base with h0 | h0
        · rcases h'.nonempty with hne | hne
          · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
          · exact absurd hne Finset.not_nonempty_empty
        · exact h0
      have hxL : x ∈ L.space :=
        hL'.space_eq ▸ L'.convexHull_subset_space hτ' (openSimplex_subset_convexHull τ' hx')
      exact absurd hxL (notMem_space_of_notMem_faces hL (h.subset_faces u hu) (h.notMem u hu) hxu)
    obtain ⟨u', hu', htop'⟩ := h'.flag.exists_top hd'
    have huu' : u = u' := face_eq_of_mem_openSimplex K (h.subset_faces u hu)
      (h'.subset_faces u' hu') hxu (h'.mem_openSimplex_top hc hu' htop' hx')
    subst huu'
    obtain ⟨l, hl₀, hl₁, hlx⟩ := hx
    obtain ⟨l', hl'₀, hl'₁, hl'x⟩ := hx'
    have heq : ∑ w ∈ τ ∪ d.image c, l w • w = ∑ w ∈ τ' ∪ d'.image c, l' w • w :=
      hlx.trans hl'x.symm
    have hlu : l (c u) = l' (c u) :=
      le_antisymm (h'.top_coeff_le hL hL' hc h hu' htop' hu htop hl'₀ hl'₁ hl₀ hl₁ heq.symm)
        (h.top_coeff_le hL hL' hc h' hu htop hu' htop' hl₀ hl₁ hl'₀ hl'₁ heq)
    have hcu : c u ∈ τ ∪ d.image c := Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)
    have hcu' : c u ∈ τ' ∪ d'.image c := Finset.mem_union_right _ (Finset.mem_image_of_mem c hu')
    have hcuτ : c u ∉ τ := fun hmem =>
      (Finset.disjoint_left.mp (h.disjoint hL hL' hc)) hmem (Finset.mem_image_of_mem c hu)
    have hcuτ' : c u ∉ τ' := fun hmem =>
      (Finset.disjoint_left.mp (h'.disjoint hL hL' hc)) hmem (Finset.mem_image_of_mem c hu')
    by_cases hone : l (c u) = 1
    · have h1 := eq_singleton_of_coeff_eq_one hl₀ hl₁ hcu hone
      have h1' := eq_singleton_of_coeff_eq_one hl'₀ hl'₁ hcu' (hlu ▸ hone)
      have hτe : τ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have : w ∈ ({c u} : Finset E) := h1 ▸ Finset.mem_union_left _ hw
        exact hcuτ ((Finset.mem_singleton.mp this) ▸ hw)
      have hτe' : τ' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have : w ∈ ({c u} : Finset E) := h1' ▸ Finset.mem_union_left _ hw
        exact hcuτ' ((Finset.mem_singleton.mp this) ▸ hw)
      have hde : d = {u} := by
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          have : c s ∈ ({c u} : Finset E) :=
            h1 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)
          exact injOn_faces_of_mem_openSimplex K hc (h.subset_faces s hs) (h.subset_faces u hu)
            (Finset.mem_singleton.mp this)
        · intro hs
          exact hs ▸ hu
      have hde' : d' = {u} := by
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          have : c s ∈ ({c u} : Finset E) :=
            h1' ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)
          exact injOn_faces_of_mem_openSimplex K hc (h'.subset_faces s hs) (h'.subset_faces u hu')
            (Finset.mem_singleton.mp this)
        · intro hs
          exact hs ▸ hu'
      rw [hτe, hτe', hde, hde']
      exact ⟨rfl, rfl⟩
    · have hlt : l (c u) < 1 :=
        lt_of_le_of_ne (hl₁ ▸ Finset.single_le_sum (fun w hw => (hl₀ w hw).le) hcu) hone
      have hy := mem_openSimplex_erase_of_coeff_lt hl₀ hl₁ hlx hcu hlt
      have hy' := mem_openSimplex_erase_of_coeff_lt hl'₀ hl'₁ hl'x hcu' (hlu ▸ hlt)
      rw [h.erase_top_eq hc hu hcuτ] at hy
      rw [h'.erase_top_eq hc hu' hcuτ', ← hlu] at hy'
      have hne := erase_nonempty_of_coeff_lt hl₁ hcu hlt
      have hne' := erase_nonempty_of_coeff_lt hl'₁ hcu' (hlu ▸ hlt)
      rw [h.erase_top_eq hc hu hcuτ] at hne
      rw [h'.erase_top_eq hc hu' hcuτ'] at hne'
      have hrest : IsRelFace K L L' τ (d.erase u) :=
        h.mono (Finset.Subset.refl τ) (Finset.erase_subset u d) (by
          rcases hne with ⟨w, hw⟩
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Or.inl ⟨w, hw⟩
          · obtain ⟨s, hs, -⟩ := Finset.mem_image.mp hw
            exact Or.inr ⟨s, hs⟩)
      have hrest' : IsRelFace K L L' τ' (d'.erase u) :=
        h'.mono (Finset.Subset.refl τ') (Finset.erase_subset u d') (by
          rcases hne' with ⟨w, hw⟩
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Or.inl ⟨w, hw⟩
          · obtain ⟨s, hs, -⟩ := Finset.mem_image.mp hw
            exact Or.inr ⟨s, hs⟩)
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      obtain ⟨hτ, hd⟩ := ih hcard' hrest hrest' hy hy'
      refine ⟨hτ, ?_⟩
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', hd]

theorem IsRelFace.eq_of_mem_openSimplex {τ τ' : Finset E} {d d' : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) (h' : IsRelFace K L L' τ' d') {x : E}
    (hx : x ∈ openSimplex (τ ∪ d.image c)) (hx' : x ∈ openSimplex (τ' ∪ d'.image c)) :
    τ = τ' ∧ d = d' :=
  IsRelFace.eq_of_mem_openSimplex_aux hL hL' hc d.card le_rfl h h' hx hx'

omit [DecidableEq E] hL hL' hc in
theorem not_affineCombination_of_mem_openSimplex {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {p : E} (hp : p ∈ openSimplex T) {τ : Finset E}
    (hτ : τ ⊂ T) {S : Finset E} (hS : (S : Set E) ⊆ convexHull ℝ (τ : Set E)) :
    ¬ ∃ a : E → ℝ, ∑ w ∈ S, a w = 1 ∧ ∑ w ∈ S, a w • w = p := by
  classical
  rintro ⟨a, ha₁, hap⟩
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hpos := (mem_openSimplex_self_iff hT hpT).mp hp
  obtain ⟨v, hvT, hvτ⟩ := Finset.exists_of_ssubset hτ
  have hmem : ∀ w ∈ S, w ∈ convexHull ℝ (τ : Set E) := fun w hw => hS (Finset.mem_coe.mpr hw)
  let b : E → ℝ := fun u => ∑ w ∈ S, a w * weights τ w u
  have hb₁ : ∑ u ∈ τ, b u = 1 := by
    simp only [b]
    rw [Finset.sum_comm, ← ha₁]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.mul_sum, sum_weights (hmem w hw), mul_one]
  have hbp : ∑ u ∈ τ, b u • u = p := by
    simp only [b]
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm, ← hap]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.smul_sum, sum_weights_smul (hmem w hw)]
  let b' : E → ℝ := fun u => if u ∈ τ then b u else 0
  have h := weights_eq hT hpT (w := b') ?_ ?_ v hvT
  · simp only [b', if_neg hvτ] at h
    exact (hpos v hvT).ne' h
  · simp only [b']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ.subset]
    exact hb₁
  · simp only [b', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ.subset]
    exact hbp

theorem IsRelFace.exists_ssubset_rest_subset {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    ∃ u' ⊂ u, ((τ ∪ (d.erase u).image c : Finset E) : Set E) ⊆ convexHull ℝ (u' : Set E) := by
  have huK : u ∈ K.faces := h.subset_faces u hu
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨u', hu', htop'⟩ := (h.flag.mono (Finset.erase_subset u d)).exists_top hrest
    refine ⟨u', Finset.ssubset_iff_subset_ne.mpr
      ⟨htop u' (Finset.mem_of_mem_erase hu'), Finset.ne_of_mem_erase hu'⟩, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact h.subset u' (Finset.mem_of_mem_erase hu') (Finset.mem_coe.mpr hx)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr (htop' s hs))
        (openSimplex_subset_convexHull _ (hc s (h.subset_faces s (Finset.mem_of_mem_erase hs))))
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [hrest, Finset.image_empty, Finset.union_empty]
    rcases τ.eq_empty_or_nonempty with hτ | hτ
    · refine ⟨∅, Finset.empty_ssubset.mpr (K.nonempty_of_mem_faces huK), ?_⟩
      rw [hτ, Finset.coe_empty]
      exact empty_subset _
    · have hτ' : τ ∈ L'.faces := by
        rcases h.base with h0 | h0
        · exact absurd hτ (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact h0
      obtain ⟨t, ht, hτt⟩ := hL'.exists_face_subset hτ'
      refine ⟨t ∩ u, ?_, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => ?_⟩
        have hut : u ⊆ t := by
          intro v hv
          have : v ∈ t ∩ u := by
            rw [heq]
            exact hv
          exact (Finset.mem_inter.mp this).1
        exact h.notMem u hu (L.down_closed ht hut (K.nonempty_of_mem_faces huK))
      · intro x hx
        rw [Finset.coe_inter]
        exact K.inter_subset_convexHull (hL ht) huK
          ⟨hτt (subset_convexHull ℝ _ hx), h.subset u hu hx⟩

omit hL hL' in
theorem IsRelFace.union_eq_insert {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (hcu : c u ∉ τ) :
    τ ∪ d.image c = insert (c u) (τ ∪ (d.erase u).image c) := by
  rw [← h.erase_top_eq hc hu hcu, Finset.insert_erase]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)

theorem IsRelFace.affineIndependent_aux :
    ∀ (n : ℕ) {τ : Finset E} {d : Finset (Finset E)}, d.card ≤ n → IsRelFace K L L' τ d →
      AffineIndependent ℝ ((↑) : {x // x ∈ τ ∪ d.image c} → E) := by
  intro n
  induction n with
  | zero =>
    intro τ d hcard h
    have hd : d = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hd
    rw [Finset.image_empty, Finset.union_empty]
    rcases h.base with h0 | h0
    · rcases h.nonempty with hne | hne
      · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
      · exact absurd hne Finset.not_nonempty_empty
    · exact L'.indep h0
  | succ n ih =>
    intro τ d hcard h
    rcases d.eq_empty_or_nonempty with hd | hd
    · exact ih (by rw [hd]; simp) h
    obtain ⟨u, hu, htop⟩ := h.flag.exists_top hd
    have huK := h.subset_faces u hu
    have hcuτ : c u ∉ τ := fun hmem =>
      (Finset.disjoint_left.mp (h.disjoint hL hL' hc)) hmem (Finset.mem_image_of_mem c hu)
    have hcurest : c u ∉ τ ∪ (d.erase u).image c := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · exact hcuτ hmem
      · obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp hmem
        exact Finset.ne_of_mem_erase hs (injOn_faces_of_mem_openSimplex K hc
          (h.subset_faces s (Finset.mem_of_mem_erase hs)) huK hcs)
    rw [h.union_eq_insert hc hu hcuτ]
    have hrest_ind : AffineIndependent ℝ ((↑) : {x // x ∈ τ ∪ (d.erase u).image c} → E) := by
      rcases (τ ∪ (d.erase u).image c).eq_empty_or_nonempty with hemp | hne
      · rw [hemp]
        have : Subsingleton {x // x ∈ (∅ : Finset E)} :=
          ⟨fun a _ => absurd a.2 (Finset.notMem_empty _)⟩
        exact affineIndependent_of_subsingleton ℝ _
      · have hrest : IsRelFace K L L' τ (d.erase u) :=
          h.mono (Finset.Subset.refl τ) (Finset.erase_subset u d) (by
            rcases hne with ⟨w, hw⟩
            rcases Finset.mem_union.mp hw with hw | hw
            · exact Or.inl ⟨w, hw⟩
            · obtain ⟨s, hs, -⟩ := Finset.mem_image.mp hw
              exact Or.inr ⟨s, hs⟩)
        have hcard' : (d.erase u).card ≤ n := by
          rw [Finset.card_erase_of_mem hu]
          omega
        exact ih hcard' hrest
    refine (affineIndependent_insert_iff hcurest hrest_ind).mpr ?_
    obtain ⟨u', hu'u, hsub⟩ := h.exists_ssubset_rest_subset hL hL' hc hu htop
    exact not_affineCombination_of_mem_openSimplex (K.indep huK) (hc u huK) hu'u hsub

theorem IsRelFace.affineIndependent {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) : AffineIndependent ℝ ((↑) : {x // x ∈ τ ∪ d.image c} → E) :=
  IsRelFace.affineIndependent_aux hL hL' hc d.card le_rfl h

omit hL hL' hc in
theorem IsRelFace.exists_sub {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {g : Finset E} (hg : g ⊆ τ ∪ d.image c) (hne : g.Nonempty) :
    ∃ (τ' : Finset E) (d' : Finset (Finset E)), IsRelFace K L L' τ' d' ∧ τ' ⊆ τ ∧ d' ⊆ d ∧
      g = τ' ∪ d'.image c := by
  refine ⟨g ∩ τ, d.filter fun s => c s ∈ g,
    h.mono Finset.inter_subset_right (Finset.filter_subset _ _) ?_, Finset.inter_subset_right,
    Finset.filter_subset _ _, ?_⟩
  · obtain ⟨w, hw⟩ := hne
    rcases Finset.mem_union.mp (hg hw) with hwτ | hwd
    · exact Or.inl ⟨w, Finset.mem_inter.mpr ⟨hw, hwτ⟩⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwd
      exact Or.inr ⟨s, Finset.mem_filter.mpr ⟨hs, hw⟩⟩
  · ext w
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hw
      rcases Finset.mem_union.mp (hg hw) with hwτ | hwd
      · exact Or.inl ⟨hw, hwτ⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwd
        exact Or.inr ⟨s, ⟨hs, hw⟩, rfl⟩
    · rintro (⟨hw, -⟩ | ⟨s, ⟨-, hw⟩, rfl⟩)
      · exact hw
      · exact hw

omit hL in
theorem exists_relFace_of_mem_openSimplex_aux :
    ∀ (n : ℕ) {u : Finset E}, u.card ≤ n → u ∈ K.faces → ∀ {x : E}, x ∈ openSimplex u →
      ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ (∀ s ∈ d, s ⊆ u) ∧
        (τ : Set E) ⊆ convexHull ℝ (u : Set E) ∧
        x ∈ convexHull ℝ ((τ ∪ d.image c : Finset E) : Set E) := by
  intro n
  induction n with
  | zero =>
    intro u hcard hu x _
    exact absurd (Finset.card_pos.mpr (K.nonempty_of_mem_faces hu)) (by omega)
  | succ n ih =>
    intro u hcard hu x hx
    have hindep := K.indep hu
    have hxu : x ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u hx
    by_cases huL : u ∈ L.faces
    · have hxL : x ∈ L'.space := hL'.space_eq ▸ L.convexHull_subset_space huL hxu
      obtain ⟨τ, hτ, hxτ⟩ := exists_face_mem_openSimplex L' hxL
      refine ⟨τ, ∅, ⟨Or.inr hτ, ⟨fun s hs => absurd hs (Finset.notMem_empty s),
        fun s hs => absurd hs (Finset.notMem_empty s)⟩, fun s hs => absurd hs (Finset.notMem_empty
            s),
        fun s hs => absurd hs (Finset.notMem_empty s), Or.inl (L'.nonempty_of_mem_faces hτ)⟩,
        fun s hs => absurd hs (Finset.notMem_empty s), ?_, ?_⟩
      · exact (subset_convexHull ℝ _).trans
          (hL'.convexHull_subset_of_mem_openSimplex huL hτ hxτ hxu)
      · rw [Finset.image_empty, Finset.union_empty]
        exact openSimplex_subset_convexHull τ hxτ
    have hcu : c u ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u (hc u hu)
    have hw : ∀ v ∈ u, 0 < weights u x v := (mem_openSimplex_self_iff hindep hxu).mp hx
    have hμ : ∀ v ∈ u, 0 < weights u (c u) v := (mem_openSimplex_self_iff hindep hcu).mp (hc u hu)
    obtain ⟨v₀, hv₀, hmin⟩ :=
      u.exists_min_image (fun v => weights u x v / weights u (c u) v) (K.nonempty_of_mem_faces hu)
    set r := weights u x v₀ / weights u (c u) v₀ with hrdef
    have hrpos : 0 < r := div_pos (hw v₀ hv₀) (hμ v₀ hv₀)
    have hrle : ∀ v ∈ u, r * weights u (c u) v ≤ weights u x v := fun v hv =>
      (le_div_iff₀ (hμ v hv)).mp (hmin v hv)
    have hr1 : r ≤ 1 := by
      have h1 : ∑ v ∈ u, r * weights u (c u) v ≤ ∑ v ∈ u, weights u x v :=
        Finset.sum_le_sum hrle
      rw [← Finset.mul_sum, sum_weights hcu, sum_weights hxu, mul_one] at h1
      exact h1
    have hsingle : IsRelFace K L L' ∅ {u} := ⟨Or.inl rfl,
      ⟨fun s hs => (Finset.mem_singleton.mp hs) ▸ hu,
        fun s hs t ht => Or.inl ((Finset.mem_singleton.mp hs) ▸ (Finset.mem_singleton.mp ht) ▸
          Finset.Subset.refl u)⟩,
      fun s hs => (Finset.mem_singleton.mp hs) ▸ huL,
      fun s _ => by simp,
      Or.inr (Finset.singleton_nonempty u)⟩
    by_cases hr : r = 1
    · have hle : ∀ v ∈ u, weights u (c u) v ≤ weights u x v := fun v hv => by
        simpa [hr] using hrle v hv
      have hwμ : ∀ v ∈ u, weights u (c u) v = weights u x v :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [sum_weights hcu, sum_weights hxu])
      have hxc : x = c u := by
        rw [← sum_weights_smul hxu, ← sum_weights_smul hcu]
        exact Finset.sum_congr rfl fun v hv => by rw [hwμ v hv]
      refine ⟨∅, {u}, hsingle, fun s hs => (Finset.mem_singleton.mp hs) ▸ Finset.Subset.refl u,
        by simp, ?_⟩
      rw [Finset.image_singleton, Finset.empty_union, Finset.coe_singleton, hxc]
      exact subset_convexHull ℝ _ (mem_singleton _)
    · have hrlt : r < 1 := lt_of_le_of_ne hr1 hr
      have h1r : 0 < 1 - r := sub_pos.mpr hrlt
      let w' : E → ℝ := fun v => (weights u x v - r * weights u (c u) v) / (1 - r)
      have hw'₀ : ∀ v ∈ u, 0 ≤ w' v := fun v hv =>
        div_nonneg (sub_nonneg.mpr (hrle v hv)) h1r.le
      have hw'₁ : ∑ v ∈ u, w' v = 1 := by
        simp only [w']
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hxu,
          sum_weights hcu, mul_one, mul_inv_cancel₀ h1r.ne']
      set y := ∑ v ∈ u, w' v • v with hydef
      have hy : y ∈ convexHull ℝ (u : Set E) :=
        mem_convexHull_iff_exists_weights.mpr ⟨w', hw'₀, hw'₁, rfl⟩
      have hwy : ∀ v ∈ u, weights u y v = w' v := weights_eq hindep hy hw'₁ rfl
      have hw'v₀ : w' v₀ = 0 := by
        simp only [w', hrdef]
        rw [div_mul_cancel₀ _ (hμ v₀ hv₀).ne', sub_self, zero_div]
      obtain ⟨t, htu, htne, hyt⟩ := exists_openSimplex_of_mem_convexHull hy
      have htne' : t ≠ u := by
        intro htu'
        subst htu'
        have := (mem_openSimplex_self_iff hindep hy).mp hyt v₀ hv₀
        rw [hwy v₀ hv₀, hw'v₀] at this
        exact lt_irrefl _ this
      have htss : t ⊂ u := Finset.ssubset_iff_subset_ne.mpr ⟨htu, htne'⟩
      have htK : t ∈ K.faces := K.down_closed hu htu htne
      have hcard' : t.card ≤ n := by
        have := Finset.card_lt_card htss
        omega
      obtain ⟨τ₁, d₁, h₁, htop₁, hτ₁, hyd₁⟩ := ih hcard' htK hyt
      have hτ₁u : (τ₁ : Set E) ⊆ convexHull ℝ (u : Set E) :=
        hτ₁.trans (convexHull_mono (Finset.coe_subset.mpr htu))
      have hface : IsRelFace K L L' τ₁ (insert u d₁) := ⟨h₁.base,
        ⟨fun s hs => by
          rcases Finset.mem_insert.mp hs with hsu | hs
          · rw [hsu]
            exact hu
          · exact h₁.subset_faces s hs,
        fun s hs t' ht' => by
          rcases Finset.mem_insert.mp hs with hsu | hs <;>
            rcases Finset.mem_insert.mp ht' with htu' | ht'
          · rw [hsu, htu']
            exact Or.inl (Finset.Subset.refl _)
          · rw [hsu]
            exact Or.inr ((htop₁ t' ht').trans htu)
          · rw [htu']
            exact Or.inl ((htop₁ s hs).trans htu)
          · exact h₁.flag.subset_or_subset hs ht'⟩,
        fun s hs => by
          rcases Finset.mem_insert.mp hs with hsu | hs
          · rw [hsu]
            exact huL
          · exact h₁.notMem s hs,
        fun s hs => by
          rcases Finset.mem_insert.mp hs with hsu | hs
          · rw [hsu]
            exact hτ₁u
          · exact h₁.subset s hs,
        Or.inr (Finset.insert_nonempty u d₁)⟩
      refine ⟨τ₁, insert u d₁, hface, fun s hs => ?_, hτ₁u, ?_⟩
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
        · exact (htop₁ s hs).trans htu
      · have hx' : x = r • c u + (1 - r) • y := by
          rw [hydef, ← sum_weights_smul hxu, ← sum_weights_smul hcu]
          simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          simp only [w']
          field_simp
          ring
        rw [hx']
        refine (convex_convexHull ℝ _) ?_ ?_ hrpos.le h1r.le (by ring)
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem c (Finset.mem_insert_self u d₁))))
        · refine convexHull_mono (Finset.coe_subset.mpr (Finset.union_subset_union_right
            (Finset.image_subset_image (Finset.subset_insert u d₁)))) hyd₁

omit hL in
theorem exists_relFace_of_mem_openSimplex {u : Finset E} (hu : u ∈ K.faces) {x : E}
    (hx : x ∈ openSimplex u) :
    ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ (∀ s ∈ d, s ⊆ u) ∧
      (τ : Set E) ⊆ convexHull ℝ (u : Set E) ∧
      x ∈ convexHull ℝ ((τ ∪ d.image c : Finset E) : Set E) :=
  exists_relFace_of_mem_openSimplex_aux hL' hc u.card le_rfl hu hx

theorem IsRelFace.convexHull_subset_face {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) :
    ∃ t ∈ K.faces, convexHull ℝ ((τ ∪ d.image c : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) :=
        by
  rcases d.eq_empty_or_nonempty with hd | hd
  · subst hd
    rw [Finset.image_empty, Finset.union_empty]
    have hτ : τ ∈ L'.faces := by
      rcases h.base with h0 | h0
      · rcases h.nonempty with hne | hne
        · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact absurd hne Finset.not_nonempty_empty
      · exact h0
    obtain ⟨t, ht, hτt⟩ := hL'.exists_face_subset hτ
    exact ⟨t, hL ht, hτt⟩
  · obtain ⟨u, hu, htop⟩ := h.flag.exists_top hd
    exact ⟨u, h.subset_faces u hu,
      convexHull_min (h.points_subset hc hu htop) (convex_convexHull ℝ _)⟩

noncomputable def relDerived : Geometry.SimplicialComplex ℝ E where
  faces := {f | ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ f = τ ∪ d.image c}
  isRelLowerSet_faces := by
    rintro f ⟨τ, d, h, rfl⟩
    refine ⟨?_, fun g hgf hg => ?_⟩
    · rcases h.nonempty with hne | hne
      · exact hne.mono Finset.subset_union_left
      · obtain ⟨s, hs⟩ := hne
        exact ⟨c s, Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)⟩
    · obtain ⟨τ', d', h', -, -, rfl⟩ := h.exists_sub hgf hg
      exact ⟨τ', d', h', rfl⟩
  indep := by
    rintro f ⟨τ, d, h, rfl⟩
    exact h.affineIndependent hL hL' hc
  inter_subset_convexHull := by
    rintro f g ⟨τ, d, h, rfl⟩ ⟨τ', d', h', rfl⟩ x ⟨hxf, hxg⟩
    obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
    obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
    obtain ⟨τ₁, d₁, h₁, -, -, rfl⟩ := h.exists_sub hTf hTne
    obtain ⟨τ₂, d₂, h₂, -, -, rfl⟩ := h'.exists_sub hTg hTne'
    obtain ⟨hτ, hd⟩ := h₁.eq_of_mem_openSimplex hL hL' hc h₂ hxT hxT'
    subst hτ
    subst hd
    exact convexHull_mono (subset_inter (Finset.coe_subset.mpr hTf) (Finset.coe_subset.mpr hTg))
      (openSimplex_subset_convexHull _ hxT)

theorem mem_relDerived_faces_iff {f : Finset E} :
    f ∈ (relDerived hL hL' hc).faces ↔
      ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ f = τ ∪ d.image c :=
  Iff.rfl

theorem relDerived_isSubdivision : IsSubdivision (relDerived hL hL' hc) K := by
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨f, ⟨τ, d, h, rfl⟩, hxf⟩ := (relDerived hL hL' hc).mem_space_iff.mp hx
    obtain ⟨t, ht, hsub⟩ := h.convexHull_subset_face hL hL' hc
    exact K.convexHull_subset_space ht (hsub hxf)
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex K hx
    obtain ⟨τ, d, h, -, -, hxd⟩ := exists_relFace_of_mem_openSimplex hL' hc hu hxu
    exact (relDerived hL hL' hc).convexHull_subset_space ⟨τ, d, h, rfl⟩ hxd
  · rintro f ⟨τ, d, h, rfl⟩
    exact h.convexHull_subset_face hL hL' hc

theorem faces_subset_relDerived : L'.faces ⊆ (relDerived hL hL' hc).faces := by
  intro τ hτ
  refine ⟨τ, ∅, ⟨Or.inr hτ, ⟨fun s hs => absurd hs (Finset.notMem_empty s),
    fun s hs => absurd hs (Finset.notMem_empty s)⟩, fun s hs => absurd hs (Finset.notMem_empty s),
    fun s hs => absurd hs (Finset.notMem_empty s), Or.inl (L'.nonempty_of_mem_faces hτ)⟩, ?_⟩
  rw [Finset.image_empty, Finset.union_empty]

theorem relDerived_faces_finite [Finite K.faces] [Finite L'.faces] :
    (relDerived hL hL' hc).faces.Finite := by
  classical
  have hK : K.faces.Finite := Set.toFinite _
  have hL'f : L'.faces.Finite := Set.toFinite _
  refine (((insert ∅ hL'f.toFinset) ×ˢ hK.toFinset.powerset : Finset (Finset E × Finset (Finset E)))
    |>.finite_toSet.image fun p => p.1 ∪ p.2.image c).subset ?_
  rintro f ⟨τ, d, h, rfl⟩
  refine ⟨(τ, d), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_powerset]
  refine ⟨?_, fun s hs => hK.mem_toFinset.mpr (h.subset_faces s hs)⟩
  rcases h.base with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (hL'f.mem_toFinset.mpr h0)

end RelFace

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeDerived


-- ==== DifferentialGeometry.Topology.SimplicialComplex.GeometricCompactness ====
section Mod_GeometricCompactness
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem isCompact_geometricSpace (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    IsCompact K.space :=
  (Set.toFinite K.faces).isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)


instance compactSpace_geometricSpace (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    CompactSpace K.space := isCompact_iff_compactSpace.mp (isCompact_geometricSpace K)

end DifferentialGeometry.Topology.SimplicialComplex
end
end Mod_GeometricCompactness


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Mesh ====
section Mod_Mesh
open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dist_centroid_le_of_mem (s : Finset E) (hs : s.Nonempty) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) :
    dist p (s.centroid ℝ id) ≤ ((s.card - 1 : ℝ) / s.card) * diam (s : Set E) := by
  classical
  obtain ⟨v, hv, hle⟩ := (convexOn_dist (s.centroid ℝ id)
    (convex_convexHull ℝ (s : Set E))).exists_ge_of_mem_convexHull (subset_convexHull ℝ _) hp
  refine hle.trans ?_
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hbd : Bornology.IsBounded (s : Set E) := s.finite_toSet.isBounded
  have hb : s.centroid ℝ id = (s.card : ℝ)⁻¹ • ∑ u ∈ s, u := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs), Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.centroidWeights_apply]; rfl
  have hv' : v = (s.card : ℝ)⁻¹ • ∑ _u ∈ s, v := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne',
      one_smul]
  have hvs : v ∈ s := Finset.mem_coe.mp hv
  rw [dist_eq_norm, hb]
  conv_lhs => rw [hv']
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
  calc (s.card : ℝ)⁻¹ * ‖∑ u ∈ s, (v - u)‖
      ≤ (s.card : ℝ)⁻¹ * ∑ u ∈ s, ‖v - u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ = (s.card : ℝ)⁻¹ * ∑ u ∈ s.erase v, ‖v - u‖ := by
        rw [← Finset.add_sum_erase s _ hvs, sub_self, norm_zero, zero_add]
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _u ∈ s.erase v, diam (s : Set E) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u hu => by
            rw [← dist_eq_norm]
            exact dist_le_diam_of_mem hbd hv (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hu)))
          (inv_nonneg.mpr hcard.le)
    _ = ((s.card - 1 : ℝ) / s.card) * diam (s : Set E) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hvs, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr hs), Nat.cast_one, div_eq_inv_mul]
        ring

theorem dist_centroid_centroid_le {s t : Finset E} (hst : s ⊆ t) (hs : s.Nonempty) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤ ((t.card - 1 : ℝ) / t.card) * diam (t : Set E) :=
  dist_centroid_le_of_mem t (hs.mono hst)
    (convexHull_mono (Finset.coe_subset.mpr hst) (s.centroid_mem_convexHull hs))

theorem card_ratio_le {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N + 1) :
    ((k - 1 : ℝ) / k) ≤ (N : ℝ) / (N + 1) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkN' : (k : ℝ) ≤ N + 1 := by exact_mod_cast hkN
  rw [div_le_div_iff₀ hk' (by positivity)]
  nlinarith

theorem IsFlag.card_le {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag K d) {u : Finset E} (htop : ∀ s ∈ d, s ⊆ u) : d.card ≤ u.card := by
  classical
  have hmaps : Set.MapsTo Finset.card (d : Set (Finset E)) ((Finset.Icc 1 u.card : Finset ℕ) : Set
      ℕ) := by
    intro s hs
    rw [Finset.coe_Icc, mem_Icc]
    exact ⟨Finset.card_pos.mpr (K.nonempty_of_mem_faces (hd.mem_faces hs)),
      Finset.card_le_card (htop s hs)⟩
  have hinj : (d : Set (Finset E)).InjOn Finset.card := by
    intro s hs t ht h
    rcases hd.subset_or_subset hs ht with hst | hts
    · exact Finset.eq_of_subset_of_card_le hst h.ge
    · exact (Finset.eq_of_subset_of_card_le hts h.le).symm
  have := Finset.card_le_card_of_injOn Finset.card hmaps hinj
  simpa using this

section Derived

variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)

include hc

theorem card_le_of_mem_derived_faces [DecidableEq E] {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (derived K hc).faces) : f.card ≤ N + 1 := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  exact Finset.card_image_le.trans ((hd.card_le htop).trans (hK u (hd.mem_faces hu)))

theorem finite_derived_faces [DecidableEq E] [Finite K.faces] : (derived K hc).faces.Finite := by
  have hfin : K.faces.Finite := Set.toFinite _
  have hsub : (derived K hc).faces ⊆
      (fun d : Finset (Finset E) => d.image c) '' {d | (d : Set (Finset E)) ⊆ K.faces} := by
    rintro f ⟨d, hd, -, rfl⟩
    exact ⟨d, hd.coe_subset_faces, rfl⟩
  refine Set.Finite.subset (Set.Finite.image _ ?_) hsub
  exact hfin.finite_subsets.preimage Finset.coe_injective.injOn

end Derived

instance [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (barycentricSubdivision K).faces :=
  (finite_derived_faces K (centroid_mem_openSimplex_of_mem_faces K)).to_subtype

theorem card_le_of_mem_barycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (barycentricSubdivision K).faces) : f.card ≤ N + 1 :=
  card_le_of_mem_derived_faces K (centroid_mem_openSimplex_of_mem_faces K) hK hf

theorem exists_diam_le_of_mem_barycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (barycentricSubdivision K).faces) :
    ∃ u ∈ K.faces, diam (convexHull ℝ (f : Set E)) ≤
      ((N : ℝ) / (N + 1)) * diam (convexHull ℝ (u : Set E)) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  refine ⟨u, hd.mem_faces hu, ?_⟩
  rw [convexHull_diam, convexHull_diam]
  have hbd : Bornology.IsBounded (u : Set E) := u.finite_toSet.isBounded
  have hN : (0 : ℝ) ≤ N / (N + 1) := by positivity
  refine diam_le_of_forall_dist_le (mul_nonneg hN diam_nonneg) ?_
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have key : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t →
      dist (s.centroid ℝ id) (t.centroid ℝ id) ≤ (N / (N + 1)) * diam (u : Set E) := by
    intro s hs t ht hst
    have htK := hd.mem_faces ht
    calc dist (s.centroid ℝ id) (t.centroid ℝ id)
        ≤ ((t.card - 1 : ℝ) / t.card) * diam (t : Set E) :=
          dist_centroid_centroid_le hst (K.nonempty_of_mem_faces (hd.mem_faces hs))
      _ ≤ (N / (N + 1)) * diam (u : Set E) :=
          mul_le_mul (card_ratio_le (Finset.card_pos.mpr (K.nonempty_of_mem_faces htK)) (hK t htK))
            (diam_mono (Finset.coe_subset.mpr (htop t ht)) hbd) diam_nonneg hN
  rcases hd.subset_or_subset hs ht with hst | hts
  · exact key s hs t ht hst
  · rw [dist_comm]
    exact key t ht s hs hts

noncomputable def iteratedBarycentricSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) : ℕ → Geometry.SimplicialComplex ℝ E
  | 0 => K
  | m + 1 => barycentricSubdivision (iteratedBarycentricSubdivision K m)

theorem iteratedBarycentricSubdivision_isSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (m : ℕ) :
    IsSubdivision (iteratedBarycentricSubdivision K m) K := by
  induction m with
  | zero => exact IsSubdivision.refl K
  | succ m ih => exact (barycentricSubdivision_isSubdivision _).trans ih

instance [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (m : ℕ) :
    Finite (iteratedBarycentricSubdivision K m).faces := by
  induction m with
  | zero => exact inferInstanceAs (Finite K.faces)
  | succ m _ =>
    exact inferInstanceAs (Finite (barycentricSubdivision (iteratedBarycentricSubdivision K
        m)).faces)

theorem card_le_of_mem_iteratedBarycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) (m : ℕ) :
    ∀ f ∈ (iteratedBarycentricSubdivision K m).faces, f.card ≤ N + 1 := by
  induction m with
  | zero => exact hK
  | succ m ih => exact fun f hf => card_le_of_mem_barycentricSubdivision_faces _ ih hf

theorem diam_le_of_mem_iteratedBarycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) {M : ℝ}
    (hM : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ M) (m : ℕ) :
    ∀ f ∈ (iteratedBarycentricSubdivision K m).faces,
      diam (convexHull ℝ (f : Set E)) ≤ ((N : ℝ) / (N + 1)) ^ m * M := by
  induction m with
  | zero =>
    intro f hf
    rw [pow_zero, one_mul]
    exact hM f hf
  | succ m ih =>
    intro f hf
    obtain ⟨u, hu, hle⟩ := exists_diam_le_of_mem_barycentricSubdivision_faces _
      (card_le_of_mem_iteratedBarycentricSubdivision_faces K hK m) hf
    have hN : (0 : ℝ) ≤ N / (N + 1) := by positivity
    calc diam (convexHull ℝ (f : Set E))
        ≤ ((N : ℝ) / (N + 1)) * diam (convexHull ℝ (u : Set E)) := hle
      _ ≤ ((N : ℝ) / (N + 1)) * (((N : ℝ) / (N + 1)) ^ m * M) := by gcongr; exact ih u hu
      _ = ((N : ℝ) / (N + 1)) ^ (m + 1) * M := by ring

theorem exists_isSubdivision_diam_lt (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      (∀ s ∈ K'.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ K'.faces, diam (convexHull ℝ (s : Set E)) < ε := by
  classical
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ M := by
    obtain ⟨M, hM⟩ := ((Set.toFinite K.faces).image
      fun s : Finset E => diam (convexHull ℝ (s : Set E))).bddAbove
    exact ⟨max M 0, le_max_right _ _,
      fun s hs => (hM (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  have hM₁ : (0 : ℝ) < M + 1 := by linarith
  have hr : (N : ℝ) / (N + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hM₁) hr
  refine ⟨iteratedBarycentricSubdivision K m, iteratedBarycentricSubdivision_isSubdivision K m,
    Set.toFinite _, card_le_of_mem_iteratedBarycentricSubdivision_faces K hK m, fun s hs => ?_⟩
  have hrm : (0 : ℝ) ≤ ((N : ℝ) / (N + 1)) ^ m := by positivity
  calc diam (convexHull ℝ (s : Set E))
      ≤ ((N : ℝ) / (N + 1)) ^ m * M :=
        diam_le_of_mem_iteratedBarycentricSubdivision_faces K hK hM m s hs
    _ ≤ ((N : ℝ) / (N + 1)) ^ m * (M + 1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hM₁).mp hm

theorem exists_isSubdivision_closedStars_subset_cover (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (((↑) : K.space → E) ⁻¹' U i)) (hcover : K.space ⊆ ⋃ i, U i) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      ∀ s ∈ R.faces, ∃ i, (⋃ v ∈ s, closedStar R v) ⊆ U i := by
  classical
  have hcover' : (univ : Set K.space) ⊆ ⋃ i, ((↑) : K.space → E) ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover x.property)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover'
  obtain ⟨N, hN⟩ := ((Set.toFinite K.faces).image (fun s : Finset E => s.card)).bddAbove
  have hcard : ∀ s ∈ K.faces, s.card ≤ N + 1 :=
    fun s hs => (hN (mem_image_of_mem _ hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hfinite, -, hdiam⟩ := exists_isSubdivision_diam_lt K hcard (half_pos hδ)
  refine ⟨R, hR, hfinite, fun s hs => ?_⟩
  obtain ⟨v₀, hv₀⟩ := R.nonempty_of_mem_faces hs
  have hv₀s : v₀ ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv₀
  have hv₀K : v₀ ∈ K.space := hR.space_eq ▸ R.convexHull_subset_space hs hv₀s
  obtain ⟨i, hi⟩ := hleb ⟨v₀, hv₀K⟩ (mem_univ _)
  refine ⟨i, fun y hy => ?_⟩
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
  obtain ⟨t, ⟨ht, hvt⟩, hyt⟩ := mem_iUnion₂.mp hyv
  have hyK : y ∈ K.space := hR.space_eq ▸ R.convexHull_subset_space ht hyt
  have hys : dist y v < δ / 2 :=
    (dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hyt hvt).trans_lt
      (hdiam t ht)
  have hvs : dist v v₀ < δ / 2 :=
    (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ hv) hv₀s).trans_lt (hdiam s hs)
  have hyball : (⟨y, hyK⟩ : K.space) ∈ ball ⟨v₀, hv₀K⟩ δ := by
    change dist y v₀ < δ
    exact (dist_triangle y v v₀).trans_lt (by linarith)
  exact hi hyball

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Mesh


-- ==== GeneratedSubcomplex (minimal) ====
section Mod_GeneratedSubcomplex
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear

def subcomplexGeneratedBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | ∃ t ∈ K.faces ∩ A, s ⊆ t ∧ s.Nonempty}
  isRelLowerSet_faces := by
    rintro s ⟨t, ht, hst, hs⟩
    exact ⟨hs, fun u hus hu => ⟨t, ht, hus.trans hst, hu⟩⟩
  indep hs := K.indep (K.down_closed hs.choose_spec.1.1 hs.choose_spec.2.1 hs.choose_spec.2.2)
  inter_subset_convexHull hs ht := K.inter_subset_convexHull
    (K.down_closed hs.choose_spec.1.1 hs.choose_spec.2.1 hs.choose_spec.2.2)
    (K.down_closed ht.choose_spec.1.1 ht.choose_spec.2.1 ht.choose_spec.2.2)

theorem subcomplexGeneratedBy_faces_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E)) :
    (subcomplexGeneratedBy K A).faces ⊆ K.faces := by
  rintro s ⟨t, ht, hst, hs⟩
  exact K.down_closed ht.1 hst hs

theorem IsSubdivision.card_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K K' : Geometry.SimplicialComplex ℝ E} (h : IsSubdivision K' K) {N : ℕ}
    (hcard : ∀ s ∈ K.faces, s.card ≤ N) {s : Finset E} (hs : s ∈ K'.faces) : s.card ≤ N := by
  obtain ⟨t, ht, hst⟩ := h.exists_face_subset hs
  exact ((K'.indep hs).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans (hcard t ht)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_GeneratedSubcomplex


-- ==== SubdivisionSubordinateToCover (Depth section) ====
section Mod_DepthSubdivision
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
section Depth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def depthKeep (K : Geometry.SimplicialComplex ℝ E) (m : Finset E → ℕ) (k : ℕ) :
    Set (Finset E) :=
  {s | ∀ σ ∈ K.faces, k < m σ →
    Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (σ : Set E))}

theorem finite_setOf_faces_inter_nonempty {K : Geometry.SimplicialComplex ℝ E}
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E))
    {σ : Finset E} (hσ : σ ∈ K.faces) :
    {τ | τ ∈ K.faces ∧
      (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (σ : Set E)).Nonempty}.Finite := by
  have hC : IsCompact ((Subtype.val : K.space → E) ⁻¹' convexHull ℝ (σ : Set E)) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_iff.mpr]
    · exact σ.finite_toSet.isCompact_convexHull ℝ
    · intro x hx
      exact ⟨⟨x, K.convexHull_subset_space hσ hx⟩, rfl⟩
  refine ((hK.finite_nonempty_inter_compact hC).image Subtype.val).subset ?_
  rintro τ ⟨hτ, p, hpτ, hpσ⟩
  exact ⟨⟨τ, hτ⟩, ⟨⟨p, K.convexHull_subset_space hτ hpτ⟩, hpτ, hpσ⟩, rfl⟩

theorem exists_mem_nhds_finite_setOf_faces_inter_nonempty {K : Geometry.SimplicialComplex ℝ E}
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E))
    {x : E} (hx : x ∈ K.space) :
    ∃ W ∈ 𝓝 x, {τ | τ ∈ K.faces ∧ (convexHull ℝ (τ : Set E) ∩ W).Nonempty}.Finite := by
  obtain ⟨W', hW', hfin⟩ := hK ⟨x, hx⟩
  obtain ⟨W, hW, hWW'⟩ := (mem_nhds_subtype K.space ⟨x, hx⟩ W').mp hW'
  refine ⟨W, hW, (hfin.image Subtype.val).subset ?_⟩
  rintro τ ⟨hτ, p, hpτ, hpW⟩
  exact ⟨⟨τ, hτ⟩, ⟨⟨p, K.convexHull_subset_space hτ hpτ⟩, hpτ, hWW' hpW⟩, rfl⟩

variable [DecidableEq E]

theorem diam_convexHull_image_centroid_le (K : Geometry.SimplicialComplex ℝ E) {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) {d : Finset (Finset E)} (hd : IsFlag K d)
    (hne : d.Nonempty) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    Metric.diam (convexHull ℝ ((d.image fun s => s.centroid ℝ id : Finset E) : Set E)) ≤
      ((N : ℝ) / (N + 1)) * Metric.diam (convexHull ℝ (u : Set E)) := by
  have hdu : IsFlag (subcomplexGeneratedBy K {u}) d :=
    ⟨fun s hs => ⟨u, ⟨hd.mem_faces hu, Set.mem_singleton u⟩, htop s hs,
      K.nonempty_of_mem_faces (hd.mem_faces hs)⟩, hd.2⟩
  obtain ⟨u', hu', hle⟩ := exists_diam_le_of_mem_barycentricSubdivision_faces
    (subcomplexGeneratedBy K {u})
    (fun s hs => hN s (subcomplexGeneratedBy_faces_subset K {u} hs)) ⟨d, hdu, hne, rfl⟩
  obtain ⟨t, ⟨-, htu⟩, hu't, -⟩ := hu'
  rw [Set.mem_singleton_iff] at htu
  subst htu
  refine hle.trans (mul_le_mul_of_nonneg_left (Metric.diam_mono
    (convexHull_mono (Finset.coe_subset.mpr hu't))
    (t.finite_toSet.isCompact_convexHull ℝ).isBounded) (by positivity))

noncomputable def depthSubdivision (K : Geometry.SimplicialComplex ℝ E) (m : Finset E → ℕ)
    (k : ℕ) : Geometry.SimplicialComplex ℝ E :=
  Nat.rec (motive := fun _ => Geometry.SimplicialComplex ℝ E) K
    (fun j D => relDerived (subcomplexGeneratedBy_faces_subset D (depthKeep K m j))
      (IsSubdivision.refl _) (centroid_mem_openSimplex_of_mem_faces D)) k

variable (K : Geometry.SimplicialComplex ℝ E) (m : Finset E → ℕ)

theorem depthSubdivision_zero : depthSubdivision K m 0 = K :=
  rfl

theorem mem_depthSubdivision_succ_faces_iff (k : ℕ) {f : Finset E} :
    f ∈ (depthSubdivision K m (k + 1)).faces ↔ ∃ (τ : Finset E) (d : Finset (Finset E)),
      IsRelFace (depthSubdivision K m k)
        (subcomplexGeneratedBy (depthSubdivision K m k) (depthKeep K m k))
        (subcomplexGeneratedBy (depthSubdivision K m k) (depthKeep K m k)) τ d ∧
      f = τ ∪ d.image fun s => s.centroid ℝ id :=
  Iff.rfl

theorem depthSubdivision_succ_isSubdivision (k : ℕ) :
    IsSubdivision (depthSubdivision K m (k + 1)) (depthSubdivision K m k) :=
  relDerived_isSubdivision
    (subcomplexGeneratedBy_faces_subset (depthSubdivision K m k) (depthKeep K m k))
    (IsSubdivision.refl _) (centroid_mem_openSimplex_of_mem_faces (depthSubdivision K m k))

theorem depthSubdivision_isSubdivision (k : ℕ) : IsSubdivision (depthSubdivision K m k) K := by
  induction k with
  | zero => exact IsSubdivision.refl K
  | succ k ih => exact (depthSubdivision_succ_isSubdivision K m k).trans ih

theorem mem_depthSubdivision_succ_of_mem_depthKeep (k : ℕ) {s : Finset E}
    (hs : s ∈ (depthSubdivision K m k).faces) (hkeep : s ∈ depthKeep K m k) :
    s ∈ (depthSubdivision K m (k + 1)).faces :=
  faces_subset_relDerived
    (subcomplexGeneratedBy_faces_subset (depthSubdivision K m k) (depthKeep K m k))
    (IsSubdivision.refl _) (centroid_mem_openSimplex_of_mem_faces (depthSubdivision K m k))
    ⟨s, ⟨hs, hkeep⟩, Finset.Subset.rfl, (depthSubdivision K m k).nonempty_of_mem_faces hs⟩

omit [DecidableEq E] in
theorem mem_depthKeep_of_mem_subcomplexGeneratedBy {D : Geometry.SimplicialComplex ℝ E}
    (k : ℕ) {s : Finset E} (hs : s ∈ (subcomplexGeneratedBy D (depthKeep K m k)).faces) :
    s ∈ depthKeep K m k := by
  obtain ⟨t, ⟨-, ht⟩, hst, -⟩ := hs
  exact fun σ hσ hkσ => (ht σ hσ hkσ).mono_left (convexHull_mono (Finset.coe_subset.mpr hst))

theorem convexHull_subset_of_mem_depthSubdivision_succ_faces (k : ℕ) {σ : Finset E}
    (hσ : σ ∈ K.faces) {τ : Finset E} {d : Finset (Finset E)}
    (hfσ : convexHull ℝ ((τ ∪ d.image fun s => s.centroid ℝ id : Finset E) : Set E) ⊆
      convexHull ℝ (σ : Set E))
    (hd : IsFlag (depthSubdivision K m k) d) {s : Finset E} (hs : s ∈ d) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  have hsK := hd.mem_faces hs
  exact (depthSubdivision_isSubdivision K m k).convexHull_subset_of_mem_openSimplex hσ hsK
    (centroid_mem_openSimplex ((depthSubdivision K m k).nonempty_of_mem_faces hsK))
    (hfσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)))))

theorem finite_setOf_depthSubdivision_faces_subset {σ : Finset E} (hσ : σ ∈ K.faces) (k : ℕ) :
    {f | f ∈ (depthSubdivision K m k).faces ∧
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)}.Finite := by
  induction k with
  | zero =>
    refine σ.powerset.finite_toSet.subset ?_
    rintro f ⟨hf, hfσ⟩
    rw [Finset.coe_powerset, mem_preimage, mem_powerset_iff, Finset.coe_subset]
    intro v hv
    exact mem_of_mem_convexHull_of_singleton_mem K
      (K.down_closed hf (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)) hσ
      (hfσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))
  | succ k ih =>
    refine ((((insert ∅ ih.toFinset) ×ˢ ih.toFinset.powerset :
      Finset (Finset E × Finset (Finset E))).image
        fun p => p.1 ∪ p.2.image fun s => s.centroid ℝ id).finite_toSet).subset ?_
    rintro f ⟨hf, hfσ⟩
    obtain ⟨τ, d, h, rfl⟩ := (mem_depthSubdivision_succ_faces_iff K m k).mp hf
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(τ, d), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩)
    · rcases h.base with h0 | hτ
      · rw [h0]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (ih.mem_toFinset.mpr ⟨subcomplexGeneratedBy_faces_subset _ _
          hτ, (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)).trans hfσ⟩)
    · refine Finset.mem_powerset.mpr fun s hs => ih.mem_toFinset.mpr ⟨h.flag.mem_faces hs, ?_⟩
      exact convexHull_subset_of_mem_depthSubdivision_succ_faces K m k hσ hfσ h.flag hs

omit [DecidableEq E] in
theorem mem_depthKeep_of_convexHull_subset {σ : Finset E} {k : ℕ}
    (hk : ∀ τ ∈ K.faces, (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (σ : Set E)).Nonempty →
      m τ ≤ k) {f : Finset E} (hfσ : convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    f ∈ depthKeep K m k :=
  fun τ hτ hkτ => Set.disjoint_left.mpr fun _ hpf hpτ =>
    absurd (hk τ hτ ⟨_, hpτ, hfσ hpf⟩) (not_le.mpr hkτ)

theorem setOf_depthSubdivision_succ_faces_subset_eq {σ : Finset E} {k : ℕ}
    (hk : ∀ τ ∈ K.faces, (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (σ : Set E)).Nonempty →
      m τ ≤ k) (hσ : σ ∈ K.faces) :
    {f | f ∈ (depthSubdivision K m (k + 1)).faces ∧
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)} =
    {f | f ∈ (depthSubdivision K m k).faces ∧
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)} := by
  ext f
  constructor
  · rintro ⟨hf, hfσ⟩
    obtain ⟨τ, d, h, rfl⟩ := (mem_depthSubdivision_succ_faces_iff K m k).mp hf
    have hd : d = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun s hs => h.notMem s hs ?_
      exact ⟨s, ⟨h.flag.mem_faces hs, mem_depthKeep_of_convexHull_subset K m hk
        (convexHull_subset_of_mem_depthSubdivision_succ_faces K m k hσ hfσ h.flag hs)⟩,
        Finset.Subset.rfl, (depthSubdivision K m k).nonempty_of_mem_faces (h.flag.mem_faces hs)⟩
    subst hd
    have hτne : τ.Nonempty := h.nonempty.resolve_right Finset.not_nonempty_empty
    have hτ := h.base.resolve_left hτne.ne_empty
    rw [Finset.image_empty, Finset.union_empty] at hfσ ⊢
    exact ⟨subcomplexGeneratedBy_faces_subset _ _ hτ, hfσ⟩
  · rintro ⟨hf, hfσ⟩
    exact ⟨mem_depthSubdivision_succ_of_mem_depthKeep K m k hf
      (mem_depthKeep_of_convexHull_subset K m hk hfσ), hfσ⟩

theorem setOf_depthSubdivision_faces_subset_eq {σ : Finset E} {k : ℕ}
    (hk : ∀ τ ∈ K.faces, (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (σ : Set E)).Nonempty →
      m τ ≤ k) (hσ : σ ∈ K.faces) {j : ℕ} (hkj : k ≤ j) :
    {f | f ∈ (depthSubdivision K m j).faces ∧
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)} =
    {f | f ∈ (depthSubdivision K m k).faces ∧
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)} := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    rw [← ih]
    exact setOf_depthSubdivision_succ_faces_subset_eq K m
      (fun τ hτ hne => (hk τ hτ hne).trans hkj) hσ

theorem diam_le_of_mem_depthSubdivision_faces {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    (k : ℕ) {f : Finset E} (hf : f ∈ (depthSubdivision K m k).faces) {σ : Finset E}
    (hσ : σ ∈ K.faces) (hfσ : convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    Metric.diam (convexHull ℝ (f : Set E)) ≤
      ((N : ℝ) / (N + 1)) ^ min k (m σ) * Metric.diam (convexHull ℝ (σ : Set E)) := by
  have hbdd : ∀ s : Finset E, Bornology.IsBounded (convexHull ℝ (s : Set E)) :=
    fun s => (s.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hr0 : (0 : ℝ) ≤ (N : ℝ) / (N + 1) := by positivity
  induction k generalizing f with
  | zero =>
    rw [min_eq_left (Nat.zero_le _), pow_zero, one_mul]
    exact Metric.diam_mono hfσ (hbdd σ)
  | succ k ih =>
    have hsub := depthSubdivision_isSubdivision K m k
    by_cases hkm : k < m σ
    · obtain ⟨τ, d, h, rfl⟩ := (mem_depthSubdivision_succ_faces_iff K m k).mp hf
      have hτ : τ = ∅ := by
        by_contra hτne
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hτne
        have hkeep := mem_depthKeep_of_mem_subcomplexGeneratedBy K m k
          (h.base.resolve_left hτne)
        exact Set.disjoint_left.mp (hkeep σ hσ hkm) (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))
          (hfσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hp))))
      subst hτ
      have hdne : d.Nonempty := h.nonempty.resolve_left Finset.not_nonempty_empty
      obtain ⟨u, hu, htop⟩ := h.flag.exists_top hdne
      have huσ := convexHull_subset_of_mem_depthSubdivision_succ_faces K m k hσ hfσ h.flag hu
      have hcardk : ∀ s ∈ (depthSubdivision K m k).faces, s.card ≤ N + 1 :=
        fun s hs => hsub.card_le hN hs
      rw [Finset.empty_union] at hfσ ⊢
      calc Metric.diam (convexHull ℝ ((d.image fun s => s.centroid ℝ id : Finset E) : Set E))
          ≤ ((N : ℝ) / (N + 1)) * Metric.diam (convexHull ℝ (u : Set E)) :=
            diam_convexHull_image_centroid_le _ hcardk h.flag hdne hu htop
        _ ≤ ((N : ℝ) / (N + 1)) * (((N : ℝ) / (N + 1)) ^ min k (m σ) *
              Metric.diam (convexHull ℝ (σ : Set E))) :=
            mul_le_mul_of_nonneg_left (ih (h.flag.mem_faces hu) huσ) hr0
        _ = ((N : ℝ) / (N + 1)) ^ min (k + 1) (m σ) *
              Metric.diam (convexHull ℝ (σ : Set E)) := by
            rw [min_eq_left hkm.le, min_eq_left (Nat.succ_le_of_lt hkm), pow_succ]
            ring
    · have hmin : min (k + 1) (m σ) = min k (m σ) := by omega
      have hfne := (depthSubdivision K m (k + 1)).nonempty_of_mem_faces hf
      have hx := centroid_mem_openSimplex hfne
      have hxσ : f.centroid ℝ id ∈ convexHull ℝ (σ : Set E) :=
        hfσ (openSimplex_subset_convexHull f hx)
      have hxK : f.centroid ℝ id ∈ (depthSubdivision K m k).space := by
        rw [hsub.space_eq]
        exact K.convexHull_subset_space hσ hxσ
      obtain ⟨g, hg, hxg⟩ := exists_face_mem_openSimplex _ hxK
      have hgσ := hsub.convexHull_subset_of_mem_openSimplex hσ hg hxg hxσ
      have hfg := (depthSubdivision_succ_isSubdivision K m k).convexHull_subset_of_mem_openSimplex
        hg hf hx (openSimplex_subset_convexHull g hxg)
      rw [hmin]
      exact (Metric.diam_mono hfg (hbdd g)).trans (ih hg hgσ)

noncomputable def depthLimit : Geometry.SimplicialComplex ℝ E where
  faces := {f | ∃ k₀, ∀ k, k₀ ≤ k → f ∈ (depthSubdivision K m k).faces}
  isRelLowerSet_faces := by
    rintro f ⟨k₀, hf⟩
    exact ⟨(depthSubdivision K m k₀).nonempty_of_mem_faces (hf k₀ le_rfl),
      fun g hgf hg => ⟨k₀, fun k hk => (depthSubdivision K m k).down_closed (hf k hk) hgf hg⟩⟩
  indep := fun ⟨k₀, hf⟩ => (depthSubdivision K m k₀).indep (hf k₀ le_rfl)
  inter_subset_convexHull := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ =>
    (depthSubdivision K m (max k₁ k₂)).inter_subset_convexHull (h₁ _ (le_max_left _ _))
      (h₂ _ (le_max_right _ _))

omit [DecidableEq E] in
theorem exists_depth_bound
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E))
    {σ : Finset E} (hσ : σ ∈ K.faces) :
    ∃ k₀, ∀ τ ∈ K.faces, (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (σ : Set E)).Nonempty →
      m τ ≤ k₀ := by
  obtain ⟨k₀, hk₀⟩ := ((finite_setOf_faces_inter_nonempty hK hσ).image m).bddAbove
  exact ⟨k₀, fun τ hτ hne => hk₀ (mem_image_of_mem m ⟨hτ, hne⟩)⟩

theorem mem_depthLimit_faces_iff_of_bound {σ : Finset E} (hσ : σ ∈ K.faces) {k₀ : ℕ}
    (hk₀ : ∀ τ ∈ K.faces, (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (σ : Set E)).Nonempty →
      m τ ≤ k₀) {f : Finset E} (hfσ : convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    f ∈ (depthLimit K m).faces ↔ f ∈ (depthSubdivision K m k₀).faces := by
  constructor
  · rintro ⟨k₁, hf⟩
    have h := setOf_depthSubdivision_faces_subset_eq K m hk₀ hσ (le_max_left k₀ k₁)
    have hmem : f ∈ {f | f ∈ (depthSubdivision K m (max k₀ k₁)).faces ∧
        convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)} :=
      ⟨hf _ (le_max_right k₀ k₁), hfσ⟩
    rw [h] at hmem
    exact hmem.1
  · intro hf
    refine ⟨k₀, fun k hk => ?_⟩
    have hmem : f ∈ {f | f ∈ (depthSubdivision K m k₀).faces ∧
        convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)} := ⟨hf, hfσ⟩
    rw [← setOf_depthSubdivision_faces_subset_eq K m hk₀ hσ hk] at hmem
    exact hmem.1

theorem depthLimit_isSubdivision
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) :
    IsSubdivision (depthLimit K m) K := by
  refine ⟨Subset.antisymm ?_ ?_, fun f ⟨k₀, hf⟩ =>
    (depthSubdivision_isSubdivision K m k₀).exists_face_subset (hf k₀ le_rfl)⟩
  · intro x hx
    obtain ⟨f, ⟨k₀, hf⟩, hxf⟩ := (depthLimit K m).mem_space_iff.mp hx
    rw [← (depthSubdivision_isSubdivision K m k₀).space_eq]
    exact (depthSubdivision K m k₀).convexHull_subset_space (hf k₀ le_rfl) hxf
  · intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := K.mem_space_iff.mp hx
    obtain ⟨k₀, hk₀⟩ := exists_depth_bound K m hK hσ
    have hxk : x ∈ (depthSubdivision K m k₀).space := by
      rw [(depthSubdivision_isSubdivision K m k₀).space_eq]
      exact hx
    obtain ⟨g, hg, hxg⟩ := exists_face_mem_openSimplex _ hxk
    have hgσ := (depthSubdivision_isSubdivision K m k₀).convexHull_subset_of_mem_openSimplex hσ hg
      hxg hxσ
    exact (depthLimit K m).convexHull_subset_space
      ((mem_depthLimit_faces_iff_of_bound K m hσ hk₀ hgσ).mpr hg)
      (openSimplex_subset_convexHull g hxg)

theorem locallyFinite_depthLimit
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) :
    LocallyFinite fun s : (depthLimit K m).faces =>
      (Subtype.val : (depthLimit K m).space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E) := by
  have hsub := depthLimit_isSubdivision K m hK
  intro z
  have hzK : (z : E) ∈ K.space := hsub.space_eq ▸ z.2
  obtain ⟨W, hW, hWfin⟩ := exists_mem_nhds_finite_setOf_faces_inter_nonempty hK hzK
  have hfin : {f | f ∈ (depthLimit K m).faces ∧
      (convexHull ℝ (f : Set E) ∩ W).Nonempty}.Finite := by
    refine (hWfin.biUnion (t := fun σ => {f | f ∈ (depthLimit K m).faces ∧
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)}) fun σ hσ => ?_).subset ?_
    · obtain ⟨k₀, hk₀⟩ := exists_depth_bound K m hK hσ.1
      refine (finite_setOf_depthSubdivision_faces_subset K m hσ.1 k₀).subset ?_
      rintro f ⟨hf, hfσ⟩
      exact ⟨(mem_depthLimit_faces_iff_of_bound K m hσ.1 hk₀ hfσ).mp hf, hfσ⟩
    · rintro f ⟨hf, p, hpf, hpW⟩
      obtain ⟨σ, hσ, hfσ⟩ := hsub.exists_face_subset hf
      exact mem_iUnion₂.mpr ⟨σ, ⟨hσ, p, hfσ hpf, hpW⟩, hf, hfσ⟩
  refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
    (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro ⟨f, hf⟩ ⟨p, hpf, hpW⟩
  exact ⟨hf, p, hpf, hpW⟩

theorem diam_le_of_mem_depthLimit_faces {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (depthLimit K m).faces) {σ : Finset E} (hσ : σ ∈ K.faces)
    (hfσ : convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    Metric.diam (convexHull ℝ (f : Set E)) ≤
      ((N : ℝ) / (N + 1)) ^ m σ * Metric.diam (convexHull ℝ (σ : Set E)) := by
  obtain ⟨k₀, hk₀⟩ := hf
  have h := diam_le_of_mem_depthSubdivision_faces K m hN (max k₀ (m σ))
    (hk₀ _ (le_max_left _ _)) hσ hfσ
  rwa [min_eq_right (le_max_right _ _)] at h

end Depth
end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_DepthSubdivision


-- ==== OMA.solution ====
section Solution
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro K ι O hKLF hKcard hOopen hKcov
  let E7 := EuclideanSpace ℝ (Fin 7)
  have hN : ∀ s ∈ K.faces, s.card ≤ 3 + 1 := hKcard
  have hleb : ∀ σ : Finset E7, ∃ δ : ℝ, 0 < δ ∧ (σ ∈ K.faces →
      ∀ x ∈ convexHull ℝ (σ : Set E7), ∃ i, Metric.ball x δ ⊆ O i) := by
    intro σ
    by_cases hσ : σ ∈ K.faces
    · obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric
        (σ.finite_toSet.isCompact_convexHull ℝ) hOopen
        ((K.convexHull_subset_space hσ).trans hKcov)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hσ⟩
  choose δ hδpos hδ using hleb
  have hself : ∀ τ ∈ K.faces,
      (convexHull ℝ (τ : Set E7) ∩ convexHull ℝ (τ : Set E7)).Nonempty := by
    intro τ hτ
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hτ
    exact ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv),
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)⟩
  have hε : ∀ τ : Finset E7, ∃ ε : ℝ, 0 < ε ∧ (τ ∈ K.faces → ∀ σ ∈ K.faces,
      (convexHull ℝ (σ : Set E7) ∩ convexHull ℝ (τ : Set E7)).Nonempty → ε ≤ δ σ) := by
    intro τ
    by_cases hτ : τ ∈ K.faces
    · have hfin := finite_setOf_faces_inter_nonempty hKLF hτ
      obtain ⟨σ₀, -, hmin⟩ := hfin.toFinset.exists_min_image δ
        ⟨τ, hfin.mem_toFinset.mpr ⟨hτ, hself τ hτ⟩⟩
      exact ⟨δ σ₀, hδpos σ₀, fun _ σ hσ hne => hmin σ (hfin.mem_toFinset.mpr ⟨hσ, hne⟩)⟩
    · exact ⟨1, one_pos, fun h => absurd h hτ⟩
  choose ε hεpos hε using hε
  have hr0 : (0 : ℝ) ≤ (3 : ℝ) / (3 + 1) := by positivity
  have hr1 : (3 : ℝ) / (3 + 1) < 1 := by norm_num
  have hdepth : ∀ τ : Finset E7, ∃ k : ℕ,
      ((3 : ℝ) / (3 + 1)) ^ k * Metric.diam (convexHull ℝ (τ : Set E7)) < ε τ / 2 := by
    intro τ
    have hD : 0 ≤ Metric.diam (convexHull ℝ (τ : Set E7)) := Metric.diam_nonneg
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (div_pos (half_pos (hεpos τ)) (by linarith : (0 : ℝ) < Metric.diam
        (convexHull ℝ (τ : Set E7)) + 1)) hr1
    refine ⟨k, ?_⟩
    have hk' := (lt_div_iff₀ (by linarith : (0 : ℝ) < Metric.diam
      (convexHull ℝ (τ : Set E7)) + 1)).mp hk
    calc ((3 : ℝ) / (3 + 1)) ^ k * Metric.diam (convexHull ℝ (τ : Set E7))
        ≤ ((3 : ℝ) / (3 + 1)) ^ k * (Metric.diam (convexHull ℝ (τ : Set E7)) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 k)
      _ < ε τ / 2 := hk'
  choose m hm using hdepth
  have hsub := depthLimit_isSubdivision K m hKLF
  have hsmall : ∀ s ∈ (depthLimit K m).faces, ∀ σ ∈ K.faces,
      convexHull ℝ (s : Set E7) ⊆ convexHull ℝ (σ : Set E7) →
        Metric.diam (convexHull ℝ (s : Set E7)) < ε σ / 2 :=
    fun s hs σ hσ hsσ =>
      (diam_le_of_mem_depthLimit_faces K m hN hs hσ hsσ).trans_lt (hm σ)
  refine ⟨depthLimit K m, hsub.space_eq, fun f hf => hsub.exists_face_subset hf,
    fun f hf => hsub.card_le hN hf, locallyFinite_depthLimit K m hKLF, fun t ht => ?_⟩
  obtain ⟨w₀, hw₀⟩ := (depthLimit K m).nonempty_of_mem_faces ht
  obtain ⟨σt, hσt, htσ⟩ := hsub.exists_face_subset ht
  have hw₀σ : w₀ ∈ convexHull ℝ (σt : Set E7) := htσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₀))
  obtain ⟨i, hi⟩ := hδ σt hσt w₀ hw₀σ
  refine ⟨i, fun w hw s hs hws y hy => ?_⟩
  obtain ⟨σs, hσs, hsσ⟩ := hsub.exists_face_subset hs
  have hmeet : (convexHull ℝ (σt : Set E7) ∩ convexHull ℝ (σs : Set E7)).Nonempty :=
    ⟨w, htσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)),
      hsσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hws))⟩
  have hds := (hsmall s hs σs hσs hsσ).trans_le
    (div_le_div_of_nonneg_right (hε σs hσs σt hσt hmeet) zero_le_two)
  have hdt := (hsmall t ht σt hσt htσ).trans_le
    (div_le_div_of_nonneg_right (hε σt hσt σt hσt (hself σt hσt)) zero_le_two)
  have hy₁ : dist y w ≤ Metric.diam (convexHull ℝ (s : Set E7)) :=
    Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hy
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hws))
  have hy₂ : dist w w₀ ≤ Metric.diam (convexHull ℝ (t : Set E7)) :=
    Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₀))
  exact hi (Metric.mem_ball.mpr (by linarith [dist_triangle y w w₀]))

end Solution

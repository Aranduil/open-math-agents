import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Standalone proof of `OMA...H2_R1_H3_R1.H1` (Locally finite PL triangulation of any nonempty
second-countable T2 PL 3-manifold in `ℝ^7` with simplices of cardinality ≤ 4).

Bundled and adapted from `liao9yuan/differential-geometry-mathdb`
(commit `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, branch `mathdb-poincare-v0.1.3`),
licensed under the Apache License, Version 2.0.
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Modifications: bundled the 51 homology-free PL triangulation/gluing/mesh modules
(`PieceTransport`, `RelativeMesh`, `SubdivisionTransport`, `ChartGlue`, `PieceParametrization`), combined with the
`LocallyFinitePieceTower` and `ExistsLocallyFinitePLPieceInOfIsOpen` (`momentComplex`)
constructions, replaced the `IsCombinatorialManifoldWithBoundary`-based simplex cardinality bound
with an elementary finite-closed-cover + linear-algebra proof (`PLPieceIn.card_le_four`), and
proved `OMA.solution`.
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


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Arrangement ====
section Mod_Arrangement
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem signType_cases_of_sign {a : ℝ} {s : SignType} :
    (SignType.sign a = s ∨ SignType.sign a = 0) ↔
      (s = 0 → a = 0) ∧ (s = 1 → 0 ≤ a) ∧ (s = -1 → a ≤ 0) := by
  rcases s with _ | _ | _
  · simp [sign_eq_zero_iff]
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_neg_one_iff.mp
          h).le⟩
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_zero_iff.mp
          h).le⟩
    · rintro ⟨-, -, h⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_neg_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h')
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_one_iff.mp h).le, fun h1 => by simp at h1⟩
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_zero_iff.mp h).ge,
          fun h1 => by simp at h1⟩
    · rintro ⟨-, h, -⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h'.symm)

theorem isClosed_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsClosed {y | q y}) : IsClosed {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isClosed_univ

theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsOpen {y | q y}) : IsOpen {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isOpen_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Cells

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ)

def SignLE (σ σ' : ι → SignType) : Prop := ∀ k, σ k = σ' k ∨ σ k = 0

theorem SignLE.refl (σ : ι → SignType) : SignLE σ σ := fun _ => Or.inl rfl

theorem SignLE.trans {σ σ' σ'' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ'') :
    SignLE σ σ'' := fun k => by
  rcases h k with h1 | h1
  · rw [h1]
    exact h' k
  · exact Or.inr h1

theorem SignLE.antisymm {σ σ' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ) : σ = σ' := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · rcases h' k with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

noncomputable def signVec (x : E) : ι → SignType := fun k => SignType.sign (l k x)

def openCell (σ : ι → SignType) : Set E := {y | signVec l y = σ}

def closedCell (σ : ι → SignType) : Set E := {y | SignLE (signVec l y) σ}

theorem mem_openCell_iff {σ : ι → SignType} {y : E} : y ∈ openCell l σ ↔ signVec l y = σ := Iff.rfl

theorem mem_closedCell_iff {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔ SignLE (signVec l y) σ := Iff.rfl

theorem mem_openCell_signVec (x : E) : x ∈ openCell l (signVec l x) := rfl

theorem openCell_subset_closedCell (σ : ι → SignType) : openCell l σ ⊆ closedCell l σ :=
  fun _ hy => hy ▸ SignLE.refl _

theorem closedCell_mono {σ σ' : ι → SignType} (h : SignLE σ σ') :
    closedCell l σ ⊆ closedCell l σ' :=
  fun _ hy => SignLE.trans hy h

theorem closedCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    closedCell l (signVec l y) ⊆ closedCell l σ :=
  closedCell_mono l hy

theorem openCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    openCell l (signVec l y) ⊆ closedCell l σ :=
  (openCell_subset_closedCell l _).trans (closedCell_signVec_subset l hy)

theorem openCell_disjoint {σ σ' : ι → SignType} (h : σ ≠ σ') :
    Disjoint (openCell l σ) (openCell l σ') :=
  Set.disjoint_left.mpr fun _ hy hy' => h (hy.symm.trans hy')

theorem signLE_of_openCell_subset_closedCell {σ σ' : ι → SignType} {x : E} (hx : x ∈ openCell l σ)
    (h : openCell l σ ⊆ closedCell l σ') : SignLE σ σ' :=
  hx ▸ h hx

theorem mem_closedCell_iff_forall {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔
      ∀ k, (σ k = 0 → l k y = 0) ∧ (σ k = 1 → 0 ≤ l k y) ∧ (σ k = -1 → l k y ≤ 0) := by
  simp only [mem_closedCell_iff, SignLE, signVec, signType_cases_of_sign]

theorem eq_zero_of_mem_closedCell {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) {k : ι}
    (hk : σ k = 0) : l k y = 0 :=
  ((mem_closedCell_iff_forall l).mp hy k).1 hk

theorem combo_mem_openCell {σ : ι → SignType} {p y : E} (hp : p ∈ openCell l σ)
    (hy : y ∈ closedCell l σ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ openCell l σ := by
  funext k
  have hpk : SignType.sign (l k p) = σ k := congrFun hp k
  have hyk := (mem_closedCell_iff_forall l).mp hy k
  change SignType.sign (l k (a • p + b • y)) = σ k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  rcases hσ : σ k with _ | _ | _
  · rw [hσ] at hpk hyk
    rw [sign_eq_zero_iff.mp hpk, hyk.1 rfl]
    simp
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_neg_one_iff.mp hpk
    have h2 := hyk.2.2 rfl
    exact sign_eq_neg_one_iff.mpr (by nlinarith)
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_one_iff.mp hpk
    have h2 := hyk.2.1 rfl
    exact sign_eq_one_iff.mpr (by nlinarith)

theorem convex_closedCell (σ : ι → SignType) : Convex ℝ (closedCell l σ) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_closedCell_iff_forall] at hy hy' ⊢
  intro k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  obtain ⟨h0, h1, h2⟩ := hy k
  obtain ⟨h0', h1', h2'⟩ := hy' k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h0 h, h0' h]
    ring
  · nlinarith [h1 h, h1' h]
  · nlinarith [h2 h, h2' h]

theorem exists_ne_zero_eq_zero_of_notMem_openCell {σ : ι → SignType} {y : E}
    (hy : y ∈ closedCell l σ) (hyo : y ∉ openCell l σ) : ∃ k, σ k ≠ 0 ∧ l k y = 0 := by
  by_contra h
  push Not at h
  apply hyo
  funext k
  rcases hy k with h1 | h1
  · exact h1
  · by_cases hσ : σ k = 0
    · rw [hσ]
      exact h1
    · exact absurd (sign_eq_zero_iff.mp h1) (h k hσ)

theorem closedCell_subset_hyperplane {σ : ι → SignType} {k : ι} (hk : σ k = 0) :
    closedCell l σ ⊆ {y | l k y = 0} :=
  fun _ hy => eq_zero_of_mem_closedCell l hy hk

theorem mem_openCell_of_lt {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ}
    (hT : 0 < T) (hlt : T < T') (hy' : p + T' • (x - p) ∈ closedCell l σ) :
    p + T • (x - p) ∈ openCell l σ := by
  have hT' : 0 < T' := hT.trans hlt
  have hcombo : p + T • (x - p) = (1 - T / T') • p + (T / T') • (p + T' • (x - p)) := by
    have hTT : T / T' * T' = T := div_mul_cancel₀ T hT'.ne'
    rw [smul_add, smul_smul, hTT, sub_smul, one_smul]
    abel
  rw [hcombo]
  exact combo_mem_openCell l hp hy' (by rw [sub_pos, div_lt_one hT']; exact hlt)
    (div_nonneg hT.le hT'.le) (by ring)

theorem exit_unique {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') (hy : p + T • (x - p) ∈ closedCell l σ)
    (hy' : p + T' • (x - p) ∈ closedCell l σ) (hyo : p + T • (x - p) ∉ openCell l σ)
    (hyo' : p + T' • (x - p) ∉ openCell l σ) : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd (mem_openCell_of_lt l hp hT hlt hy') hyo
  · exact heq
  · exact absurd (mem_openCell_of_lt l hp hT' hgt hy) hyo'

variable [FiniteDimensional ℝ E]

theorem isClosed_closedCell (σ : ι → SignType) : IsClosed (closedCell l σ) := by
  have h : closedCell l σ = ⋂ k, ({y | σ k = 0 → l k y = 0} ∩ {y | σ k = 1 → 0 ≤ l k y} ∩
      {y | σ k = -1 → l k y ≤ 0}) := by
    ext y
    rw [mem_closedCell_iff_forall, mem_iInter]
    refine forall_congr' fun k => ?_
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [h]
  refine isClosed_iInter fun k => ?_
  have hc : Continuous (l k) := (l k).continuous_of_finiteDimensional
  exact ((isClosed_setOf_imp _ (isClosed_eq hc continuous_const)).inter
    (isClosed_setOf_imp _ (isClosed_le continuous_const hc))).inter
    (isClosed_setOf_imp _ (isClosed_le hc continuous_const))

theorem exists_extension_of_mem_openCell [Finite ι] {σ : ι → SignType} {p y : E}
    (hp : p ∈ closedCell l σ) (hy : y ∈ openCell l σ) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ, y + t • (y - p) ∈ openCell l σ := by
  let g : ι → ℝ → ℝ := fun k t => l k (y + t • (y - p))
  have hg : ∀ k, Continuous (g k) := fun k =>
    (l k).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : ∀ k, g k 0 = l k y := fun k => by simp [g]
  let U : Set ℝ := ⋂ k, ({t | σ k = 1 → 0 < g k t} ∩ {t | σ k = -1 → g k t < 0})
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun k =>
      (isOpen_setOf_imp _ (isOpen_lt continuous_const (hg k))).inter
        (isOpen_setOf_imp _ (isOpen_lt (hg k) continuous_const))
  have h0U : (0 : ℝ) ∈ U := by
    refine mem_iInter.mpr fun k => ?_
    have hyk : SignType.sign (l k y) = σ k := congrFun hy k
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [hg0]
      exact sign_eq_one_iff.mp (hyk.trans h1)
    · rw [hg0]
      exact sign_eq_neg_one_iff.mp (hyk.trans h1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have htk := mem_iInter.mp htU
  funext k
  change SignType.sign (g k t) = σ k
  rcases hσ : σ k with _ | _ | _
  · have hyk : l k y = 0 := eq_zero_of_mem_closedCell l (openCell_subset_closedCell l σ hy) hσ
    have hpk : l k p = 0 := eq_zero_of_mem_closedCell l hp hσ
    have hlin : (l k).linear (y - p) = 0 := by
      rw [← vsub_eq_sub, (l k).linearMap_vsub, hyk, hpk, vsub_eq_sub, sub_zero]
    have hg : g k t = 0 := by
      simp only [g]
      rw [add_comm, ← vadd_eq_add, (l k).map_vadd, vadd_eq_add, map_smul, hlin, smul_zero,
        zero_add, hyk]
    rw [hg]
    exact sign_zero
  · have h1 : σ k = -1 → g k t < 0 := (htk k).2
    exact sign_neg (h1 hσ)
  · have h1 : σ k = 1 → 0 < g k t := (htk k).1
    exact sign_pos (h1 hσ)

theorem exists_exit_of_mem_openCell [Finite ι] {σ : ι → SignType} (hc : IsCompact (closedCell l σ))
    {p x : E} (hp : p ∈ openCell l σ) (hx : x ∈ closedCell l σ) (hne : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧ p + T • (x - p) ∈ closedCell l σ ∧ p + T • (x - p) ∉ openCell l σ := by
  let S : Set ℝ := {t | p + t • (x - p) ∈ closedCell l σ}
  have hS_closed : IsClosed S :=
    (isClosed_closedCell l σ).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall p
    refine ⟨R / ‖x - p‖, fun t ht => ?_⟩
    have h := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [le_div_iff₀ hxp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hxp.le).trans h
  have h0 : (0 : ℝ) ∈ S := by
    change p + (0 : ℝ) • (x - p) ∈ closedCell l σ
    rw [zero_smul, add_zero]
    exact openCell_subset_closedCell l σ hp
  have h1 : (1 : ℝ) ∈ S := by
    change p + (1 : ℝ) • (x - p) ∈ closedCell l σ
    rw [one_smul, add_sub_cancel]
    exact hx
  have hT : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
  have hT1 : 1 ≤ sSup S := le_csSup hS_bdd h1
  refine ⟨sSup S, hT1, hT, fun hTo => ?_⟩
  obtain ⟨δ, hδ, hext⟩ :=
    exists_extension_of_mem_openCell l (openCell_subset_closedCell l σ hp) hTo
  have hmem : sSup S * (1 + δ) ∈ S := by
    have h := hext δ ⟨hδ.le, le_rfl⟩
    have heq : p + sSup S • (x - p) + δ • (p + sSup S • (x - p) - p) =
        p + (sSup S * (1 + δ)) • (x - p) := by
      rw [add_sub_cancel_left, smul_smul, mul_comm δ, mul_add, mul_one, add_smul, add_assoc]
    rw [heq] at h
    exact openCell_subset_closedCell l σ h
  have := le_csSup hS_bdd hmem
  nlinarith

end Cells

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Arrangement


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


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.CellComplex ====
section Mod_CellComplex
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_ne_zero_of_signLE_ne {ι : Type*} {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) : ∃ k, τ k ≠ 0 ∧ σ k = 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (hcon k hτ)

section SignSupport

variable {ι : Type*} [Fintype ι]

def signSupport (σ : ι → SignType) : Finset ι := Finset.univ.filter fun k => σ k ≠ 0

theorem mem_signSupport {σ : ι → SignType} {k : ι} : k ∈ signSupport σ ↔ σ k ≠ 0 := by
  simp [signSupport]

theorem signSupport_mono {σ τ : ι → SignType} (h : SignLE σ τ) :
    signSupport σ ⊆ signSupport τ := by
  intro k hk
  rw [mem_signSupport] at hk ⊢
  rcases h k with h1 | h1
  · rw [← h1]
    exact hk
  · exact absurd h1 hk

theorem SignLE.eq_of_signSupport_subset {σ τ : ι → SignType} (h : SignLE σ τ)
    (hs : signSupport τ ⊆ signSupport σ) : σ = τ := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (mem_signSupport.mp (hs (mem_signSupport.mpr hτ)))

theorem signSupport_ssubset_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ) (hne : σ ≠ τ) :
    signSupport σ ⊂ signSupport τ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨signSupport_mono h, fun heq =>
    hne (h.eq_of_signSupport_subset heq.ge)⟩

end SignSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_of_combo_eq {p y : E} {a : ℝ} (ha : a < 1)
    (h : p = a • p + (1 - a) • y) : y = p := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  have h2 : (1 - a) • y = (1 - a) • p := by
    have h3 : p - a • p = (1 - a) • y := (sub_eq_iff_eq_add').mpr h
    rw [← h3, sub_smul, one_smul]
  exact smul_right_injective E h1.ne' h2

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ) (P : Set E)

def IsCellClosed : Prop := ∀ x ∈ P, closedCell l (signVec l x) ⊆ P

def cellsOf : Set (ι → SignType) := {σ | ∃ x ∈ P, signVec l x = σ}

theorem signVec_mem_cellsOf {x : E} (hx : x ∈ P) : signVec l x ∈ cellsOf l P := ⟨x, hx, rfl⟩

open Classical in
noncomputable def cellPt (σ : ι → SignType) : E :=
  if h : ∃ x ∈ P, signVec l x = σ then Classical.choose h else 0

theorem cellPt_spec {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ P ∧ cellPt l P σ ∈ openCell l σ := by
  have h : ∃ x ∈ P, signVec l x = σ := hσ
  rw [cellPt, dif_pos h]
  exact Classical.choose_spec h

theorem cellPt_mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : cellPt l P σ ∈ P :=
  (cellPt_spec l P hσ).1

theorem cellPt_mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ openCell l σ :=
  (cellPt_spec l P hσ).2

theorem cellPt_mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    cellPt l P σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (cellPt_mem_openCell l P hσ))

theorem cellPt_injOn : Set.InjOn (cellPt l P) (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (cellPt_mem_openCell l P hσ)
    (h ▸ cellPt_mem_openCell l P hτ)

theorem closedCell_subset_of_isCellClosed (hP : IsCellClosed l P) {σ : ι → SignType}
    (hσ : σ ∈ cellsOf l P) : closedCell l σ ⊆ P := by
  obtain ⟨x, hx, rfl⟩ := hσ
  exact hP x hx

def IsCellFlag (d : Finset (ι → SignType)) : Prop :=
  (∀ σ ∈ d, σ ∈ cellsOf l P) ∧ ∀ σ ∈ d, ∀ τ ∈ d, SignLE σ τ ∨ SignLE τ σ

namespace IsCellFlag

variable {l P} {d : Finset (ι → SignType)}

theorem mem_cells (h : IsCellFlag l P d) {σ : ι → SignType} (hσ : σ ∈ d) : σ ∈ cellsOf l P :=
  h.1 σ hσ

theorem le_or_le (h : IsCellFlag l P d) {σ τ : ι → SignType} (hσ : σ ∈ d) (hτ : τ ∈ d) :
    SignLE σ τ ∨ SignLE τ σ :=
  h.2 σ hσ τ hτ

theorem mono (h : IsCellFlag l P d) {d' : Finset (ι → SignType)} (hd' : d' ⊆ d) :
    IsCellFlag l P d' :=
  ⟨fun σ hσ => h.1 σ (hd' hσ), fun σ hσ τ hτ => h.2 σ (hd' hσ) τ (hd' hτ)⟩

theorem injOn (h : IsCellFlag l P d) : Set.InjOn (cellPt l P) (d : Set (ι → SignType)) :=
  (cellPt_injOn l P).mono fun σ hσ => h.1 σ (Finset.mem_coe.mp hσ)

theorem singleton {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCellFlag l P {σ} :=
  ⟨fun τ hτ => by
      rw [Finset.mem_singleton] at hτ
      exact hτ ▸ hσ,
    fun τ hτ τ' hτ' => by
      rw [Finset.mem_singleton] at hτ hτ'
      exact Or.inl (hτ ▸ hτ' ▸ SignLE.refl _)⟩

theorem exists_top [Finite ι] (h : IsCellFlag l P d) (hd : d.Nonempty) :
    ∃ u ∈ d, ∀ σ ∈ d, SignLE σ u := by
  cases nonempty_fintype ι
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image (fun σ => (signSupport σ).card) hd
  refine ⟨u, hu, fun σ hσ => ?_⟩
  rcases h.le_or_le hσ hu with h1 | h1
  · exact h1
  · have heq : signSupport σ ⊆ signSupport u :=
      (Finset.eq_of_subset_of_card_le (signSupport_mono h1) (hmax σ hσ)).ge
    rw [h1.eq_of_signSupport_subset heq]
    exact SignLE.refl _

end IsCellFlag

theorem notMem_openCell_of_mem_closedCell_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) {y : E} (hy : y ∈ closedCell l σ) : y ∉ openCell l τ := by
  obtain ⟨k, hτk, hσk⟩ := exists_ne_zero_of_signLE_ne h hne
  intro hyτ
  have h1 : l k y = 0 := eq_zero_of_mem_closedCell l hy hσk
  have h2 : SignType.sign (l k y) = τ k := congrFun hyτ k
  rw [h1, sign_zero] at h2
  exact hτk h2.symm

theorem eq_singleton_of_erase_eq_empty [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    {u : ι → SignType} (hu : u ∈ d)
    (h : d.erase u = ∅) : d = {u} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun σ hσ => by
    by_contra hne
    exact Finset.notMem_empty σ (h ▸ Finset.mem_erase.mpr ⟨hne, hσ⟩)⟩

theorem ray_of_decomp {p x z : E} {a : ℝ} (ha : a < 1) (hz : x = a • p + (1 - a) • z) :
    z = p + (1 - a)⁻¹ • (x - p) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  rw [hz]
  have h2 : a • p + (1 - a) • z - p = (1 - a) • (z - p) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul, add_sub_cancel]

section

variable [FiniteDimensional ℝ E]

theorem isCompact_closedCell_of_mem_cellsOf (hP : IsCellClosed l P) (hPc : IsCompact P)
    {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCompact (closedCell l σ) :=
  hPc.of_isClosed_subset (isClosed_closedCell l σ) (closedCell_subset_of_isCellClosed l P hP hσ)

end

structure CellCenters where
  point : (ι → SignType) → E
  point_mem : ∀ σ ∈ cellsOf l P, point σ ∈ P ∧ point σ ∈ openCell l σ

noncomputable def canonicalCellCenters : CellCenters l P where
  point := cellPt l P
  point_mem := fun _ hσ => cellPt_spec l P hσ

namespace CellCenters

variable {l P} (c : CellCenters l P)

theorem mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : c.point σ ∈ P :=
  (c.point_mem σ hσ).1

theorem mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    c.point σ ∈ openCell l σ :=
  (c.point_mem σ hσ).2

theorem mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    c.point σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (c.mem_openCell hσ))

theorem injOn : Set.InjOn c.point (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (c.mem_openCell hσ)
    (h ▸ c.mem_openCell hτ)

theorem injOn_flag {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    Set.InjOn c.point (d : Set (ι → SignType)) :=
  c.injOn.mono fun _ hσ => hd.mem_cells (Finset.mem_coe.mp hσ)

variable (l P)

theorem convexHull_image_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image c.point : Finset E) : Set E) ⊆ closedCell l u := by
  refine convexHull_min (fun p hp => ?_) (convex_closedCell l u)
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact c.mem_closedCell (hd.mem_cells hσ) (htop σ hσ)

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • c.point σ = 0) : ∀ σ ∈ d, m σ = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨σ₀, hσ₀, hmσ₀⟩ := hcon
  set S := d.filter fun σ => m σ ≠ 0 with hSdef
  have hSne : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hmσ₀⟩⟩
  have hS : IsCellFlag l P S := hd.mono (Finset.filter_subset _ _)
  obtain ⟨s₀, hs₀, htop₀⟩ := hS.exists_top hSne
  have hms₀ : m s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hsumS : ∑ σ ∈ S, m σ = 0 := by
    rw [← hm₀]
    exact Finset.sum_filter_of_ne fun σ _ h => h
  have hsmulS : ∑ σ ∈ S, m σ • c.point σ = 0 := by
    rw [← hmx]
    exact Finset.sum_filter_of_ne fun σ _ h h0 => h (by rw [h0, zero_smul])
  by_cases hrest : (S.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hS.mono (Finset.erase_subset s₀ S)).exists_top hrest
    obtain ⟨k, hk₀, hk₁⟩ := exists_ne_zero_of_signLE_ne (htop₀ s₁ (Finset.mem_of_mem_erase hs₁))
      (Finset.ne_of_mem_erase hs₁)
    have hl : ∀ q : E, (l k).linear q = l k q - l k 0 := fun q => by
      have h := (l k).linearMap_vsub q 0
      rwa [vsub_eq_sub, sub_zero, vsub_eq_sub] at h
    have hlin : ∑ σ ∈ S, m σ * l k (c.point σ) = 0 := by
      have h := congrArg (l k).linear hsmulS
      rw [map_sum, map_zero] at h
      simp_rw [map_smul, hl, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsumS, zero_mul, sub_zero] at h
      exact h
    have hzero : ∀ σ ∈ S.erase s₀, l k (c.point σ) = 0 := fun σ hσ =>
      eq_zero_of_mem_closedCell l (c.mem_closedCell
        (hS.mem_cells (Finset.mem_of_mem_erase hσ)) (htop₁ σ hσ)) hk₁
    rw [← Finset.add_sum_erase S _ hs₀,
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, mul_zero], add_zero] at hlin
    have hlk : l k (c.point s₀) ≠ 0 := by
      intro h0
      have h := congrFun (c.mem_openCell (hS.mem_cells hs₀)) k
      change SignType.sign (l k (c.point s₀)) = s₀ k at h
      rw [h0, sign_zero] at h
      exact hk₀ h.symm
    exact hms₀ ((mul_eq_zero.mp hlin).resolve_right hlk)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hs₀ hrest, Finset.sum_singleton] at hsumS
    exact hms₀ hsumS

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • c.point σ = w u • c.point u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧ y ∈ openSimplex ((d.erase u).image c.point) := by
  have hpos : 0 < ∑ σ ∈ d.erase u, w σ :=
    Finset.sum_pos (fun σ hσ => hw₀ σ (Finset.mem_of_mem_erase hσ)) hrest
  have hsum : ∑ σ ∈ d.erase u, w σ = 1 - w u := by
    rw [Finset.sum_erase_eq_sub hu, hw₁]
  have hlt : w u < 1 := by linarith
  have h1 : 0 < 1 - w u := sub_pos.mpr hlt
  have hy : (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ =
      ∑ σ ∈ d.erase u, (w σ / (1 - w u)) • c.point σ := by
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [Finset.smul_sum]
  have hw' : ∑ σ ∈ d.erase u, w σ / (1 - w u) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ h1.ne']
  have hmem : ∀ s : ι → SignType, (∀ σ ∈ d.erase u, SignLE σ s) →
      (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ ∈ closedCell l s := by
    intro s hs
    rw [hy]
    exact (convex_closedCell l s).sum_mem (fun σ hσ =>
        div_nonneg (hw₀ σ (Finset.mem_of_mem_erase hσ)).le h1.le) hw'
      fun σ hσ => c.mem_closedCell (hd.mem_cells (Finset.mem_of_mem_erase hσ)) (hs σ hσ)
  obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
  refine ⟨(1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ, hlt, ?_,
    hmem u fun σ hσ => htop σ (Finset.mem_of_mem_erase hσ), ?_, ?_⟩
  · rw [← Finset.add_sum_erase d _ hu, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  · exact notMem_openCell_of_mem_closedCell_of_signLE_ne l
      (htop s₁ (Finset.mem_of_mem_erase hs₁)) (Finset.ne_of_mem_erase hs₁) (hmem s₁ htop₁)
  · rw [mem_openSimplex_image_iff (c.injOn_flag (hd.mono (Finset.erase_subset u d)))]
    exact ⟨fun σ => w σ / (1 - w u),
      fun σ hσ => div_pos (hw₀ σ (Finset.mem_of_mem_erase hσ)) h1, hw', hy.symm⟩

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ openSimplex (d.image c.point)) : x ∈ openCell l u := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨y, hlt, hdecomp, hyc, -, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
    rw [← hwx, hdecomp]
    exact combo_mem_openCell l (c.mem_openCell (hd.mem_cells hu)) hyc (hw₀ u hu)
      (sub_pos.mpr hlt).le (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at hwx hw₁
    rw [← hwx, hw₁, one_smul]
    exact c.mem_openCell (hd.mem_cells hu)

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • c.point σ = ∑ σ ∈ d', w' σ • c.point σ) : w u = w' u := by
  classical
  have hp : c.point u ∈ openCell l u := c.mem_openCell (hd.mem_cells hu)
  by_cases hrest : (d.erase u).Nonempty
  · by_cases hrest' : (d'.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, hyc, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      obtain ⟨y', hlt', hdec', hyc', hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hy := ray_of_decomp hlt hdec
      have hy' := ray_of_decomp hlt' (heq.trans hdec')
      have hT := exit_unique l hp (inv_pos.mpr (sub_pos.mpr hlt)) (inv_pos.mpr (sub_pos.mpr hlt'))
        (by rw [← hy]; exact hyc) (by rw [← hy']; exact hyc') (by rw [← hy]; exact hyo)
        (by rw [← hy']; exact hyo')
      have := inv_inj.mp hT
      linarith
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at heq hw'₁
      rw [hw'₁, one_smul] at heq
      obtain ⟨y, hlt, hdec, -, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      rw [heq] at hdec
      apply hyo
      rw [eq_of_combo_eq hlt hdec]
      exact hp
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at heq hw₁
    rw [hw₁, one_smul] at heq
    by_cases hrest' : (d'.erase u).Nonempty
    · exfalso
      obtain ⟨y', hlt', hdec', -, hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      rw [← heq] at hdec'
      apply hyo'
      rw [eq_of_combo_eq hlt' hdec']
      exact hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at hw'₁
      rw [hw₁, hw'₁]

theorem eq_of_mem_openSimplex_image_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ openSimplex (d.image c.point) → x ∈ openSimplex (d'.image c.point) →
          d = d' := by
  classical
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := by
      by_contra hne''
      exact Set.disjoint_left.mp (openCell_disjoint l hne'')
        (mem_openCell_top l P c hd hu htop hx) (mem_openCell_top l P c hd' hu' htop' hx')
    subst huu'
    obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
    obtain ⟨w', hw'₀, hw'₁, hw'x⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd')).mp hx'
    have heq := hwx.trans hw'x.symm
    have hwu := top_coeff_eq l P c hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq
    by_cases hrest : (d.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, -, -, hy⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      have hrest' : (d'.erase u).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [eq_singleton_of_erase_eq_empty hu' h, Finset.sum_singleton] at hw'₁
        linarith
      obtain ⟨y', -, hdec', -, -, hy'⟩ := exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hyy' : y = y' := by
        have h := hdec.symm.trans (heq.trans hdec')
        rw [← hwu] at h
        exact smul_right_injective E (sub_pos.mpr hlt).ne' (add_left_cancel h)
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hrest hrest' hy (hyy' ▸ hy')
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      have hd1 := eq_singleton_of_erase_eq_empty hu hrest
      have hw1 : w u = 1 := by
        rw [hd1, Finset.sum_singleton] at hw₁
        exact hw₁
      have hemp : d'.erase u = ∅ := by
        by_contra hne''
        have h0 : ∑ σ ∈ d'.erase u, w' σ = 0 := by
          rw [Finset.sum_erase_eq_sub hu', hw'₁, ← hwu, hw1, sub_self]
        exact absurd h0 (Finset.sum_pos (fun σ hσ => hw'₀ σ (Finset.mem_of_mem_erase hσ))
          (Finset.nonempty_iff_ne_empty.mpr hne'')).ne'
      rw [hd1, eq_singleton_of_erase_eq_empty hu' hemp]

theorem eq_of_mem_openSimplex_image {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ openSimplex (d.image c.point))
    (hx' : x ∈ openSimplex (d'.image c.point)) : d = d' :=
  eq_of_mem_openSimplex_image_aux l P c d.card le_rfl hd hd' hne hne' hx hx'

theorem affineIndependent_image {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image c.point : Finset E) : Set E) → E) := by
  classical
  have hind : AffineIndependent ℝ fun σ : d => c.point σ := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : (ι → SignType) → ℝ := fun σ => if h : σ ∈ d then w ⟨σ, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ σ ∈ d, m σ = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ σ ∈ d, m σ • c.point σ = 0 := by
      rw [← Finset.sum_coe_sort d (fun σ => m σ • c.point σ)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero l P c hd hm₀ hmx i i.2
  have hrange : Set.range (fun σ : d => c.point σ) =
      ((d.image c.point : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

def derivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point}

omit [Finite ι] in
theorem derivedFaces_isRelLowerSet :
    IsRelLowerSet (derivedFaces l P c) Finset.Nonempty := by
  rintro f ⟨d, hd, hne, rfl⟩
  refine ⟨hne.image _, fun g hgf hg => ?_⟩
  refine ⟨d.filter fun σ => c.point σ ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
    (image_filter_mem_eq hgf).symm⟩
  obtain ⟨p, hp⟩ := hg
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hgf hp)
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩

theorem derivedFaces_indep {f : Finset E} (hf : f ∈ derivedFaces l P c) :
    AffineIndependent ℝ ((↑) : f → E) := by
  obtain ⟨d, hd, -, rfl⟩ := hf
  exact affineIndependent_image l P c hd

theorem derivedFaces_inter {f g : Finset E} (hf : f ∈ derivedFaces l P c)
    (hg : g ∈ derivedFaces l P c) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨d', hd', hne', rfl⟩ := hg
  rintro x ⟨hxf, hxg⟩
  obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
  obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
  rw [← image_filter_mem_eq hTf] at hxT
  rw [← image_filter_mem_eq hTg] at hxT'
  have heT : (d.filter fun σ => c.point σ ∈ T).Nonempty := by
    obtain ⟨p, hp⟩ := hTne
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTf hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heT' : (d'.filter fun σ => c.point σ ∈ T').Nonempty := by
    obtain ⟨p, hp⟩ := hTne'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTg hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heq := eq_of_mem_openSimplex_image l P c (hd.mono (Finset.filter_subset _ _))
    (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
  refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxT)
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ)), ?_⟩
  rw [heq] at hσ
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ))

noncomputable def derived : Geometry.SimplicialComplex ℝ E where
  faces := derivedFaces l P c
  isRelLowerSet_faces := derivedFaces_isRelLowerSet l P c
  indep hf := derivedFaces_indep l P c hf
  inter_subset_convexHull hf hg := derivedFaces_inter l P c hf hg

theorem mem_derived_faces_iff {f : Finset E} :
    f ∈ (derived l P c).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point :=
  Iff.rfl

theorem finite_derived_faces : (derived l P c).faces.Finite := by
  classical
  cases nonempty_fintype ι
  refine Set.Finite.subset (Set.Finite.image (fun d : Finset (ι → SignType) => d.image c.point)
    (Set.toFinite (univ : Set (Finset (ι → SignType))))) ?_
  rintro f ⟨d, -, -, rfl⟩
  exact ⟨d, mem_univ d, rfl⟩

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = c.point (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • c.point (signVec l x) + b • y := by
  have hσ : signVec l x ∈ cellsOf l P := signVec_mem_cellsOf l P hx
  have hp : c.point (signVec l x) ∈ openCell l (signVec l x) := c.mem_openCell hσ
  by_cases hxp : x = c.point (signVec l x)
  · exact Or.inl hxp
  · right
    have hxc : x ∈ closedCell l (signVec l x) :=
      openCell_subset_closedCell l _ (mem_openCell_signVec l x)
    obtain ⟨T, hT1, hyc, hyo⟩ := exists_exit_of_mem_openCell l
      (isCompact_closedCell_of_mem_cellsOf l P hP hPc hσ) hp hxc hxp
    have hT : 0 < T := by linarith
    refine ⟨1 - T⁻¹, T⁻¹, c.point (signVec l x) + T • (x - c.point (signVec l x)),
      ?_, inv_pos.mpr hT, by ring, closedCell_subset_of_isCellClosed l P hP hσ hyc, hyc, ?_, ?_⟩
    · rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hT1
    · intro heq
      exact hyo ((mem_openCell_iff l).mpr heq)
    · rw [smul_add, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, sub_smul, one_smul]
      abel

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  have hsingle : ∀ {x : E}, x ∈ P → x = c.point (signVec l x) →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
    intro x hx hxp
    refine ⟨{signVec l x}, IsCellFlag.singleton (signVec_mem_cellsOf l P hx),
      Finset.singleton_nonempty _, fun σ hσ => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hσ
      exact hσ ▸ SignLE.refl _
    · rw [Finset.image_singleton, Finset.coe_singleton]
      exact subset_convexHull ℝ _ (Set.mem_singleton_iff.mpr hxp)
  intro n
  induction n with
  | zero =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, -, -, -, -, hle, hne, -⟩
    · exact hsingle hx h
    · exfalso
      have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
      omega
  | succ n ih =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, ha, hb, hab, hy, hle, hne, hxy⟩
    · exact hsingle hx h
    · have hcard' : (signSupport (signVec l y)).card ≤ n := by
        have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hy hcard'
      refine ⟨insert (signVec l x) d₁, ⟨fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩,
        Finset.insert_nonempty _ _, fun σ hσ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact signVec_mem_cellsOf l P hx
        · exact hd₁.mem_cells hσ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ <;>
          rcases Finset.mem_insert.mp hτ with hτx | hτ
        · rw [hσx, hτx]
          exact Or.inl (SignLE.refl _)
        · rw [hσx]
          exact Or.inr ((htop₁ τ hτ).trans hle)
        · rw [hτx]
          exact Or.inl ((htop₁ σ hσ).trans hle)
        · exact hd₁.le_or_le hσ hτ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact SignLE.refl _
        · exact (htop₁ σ hσ).trans hle
      · have hmem : a • c.point (signVec l x) + b • y ∈
            convexHull ℝ (((insert (signVec l x) d₁).image c.point : Finset E) : Set E) := by
          refine (convex_convexHull ℝ _) ?_ ?_ ha hb.le hab
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
          · exact convexHull_mono (Finset.coe_subset.mpr
              (Finset.image_subset_image (Finset.subset_insert _ _))) hyd₁
        rw [← hxy] at hmem
        exact hmem

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  cases nonempty_fintype ι
  exact exists_cellFlag_aux l P c hP hPc _ hx le_rfl

theorem space_derived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (derived l P c).space = P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived l P c).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact closedCell_subset_of_isCellClosed l P hP (hd.mem_cells hu)
      (convexHull_image_subset_closedCell l P c hd htop hxf)
  · intro x hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_cellFlag l P c hP hPc hx
    exact (derived l P c).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd

theorem eq_biUnion_derived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hne, htop, hxd⟩ := exists_cellFlag l P c hP hPc (hCP hx)
    refine mem_biUnion (s := {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C})
      (t := fun s : Finset E => convexHull ℝ (s : Set E)) ⟨⟨d, hd, hne, rfl⟩, ?_⟩ hxd
    exact (convexHull_image_subset_closedCell l P c hd htop).trans (hC x hx)
  · exact iUnion₂_subset fun s hs => hs.2

end FiniteIota

end CellCenters

theorem convexHull_image_cellPt_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) ⊆ closedCell l u :=
  CellCenters.convexHull_image_subset_closedCell l P (canonicalCellCenters l P) hd htop

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_cellPt_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • cellPt l P σ = 0) : ∀ σ ∈ d, m σ = 0 :=
  CellCenters.eq_zero_of_sum_smul_eq_zero l P (canonicalCellCenters l P) hd hm₀ hmx

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • cellPt l P σ = w u • cellPt l P u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧ y ∈ openSimplex ((d.erase u).image (cellPt l P)) :=
  CellCenters.exists_decomp l P (canonicalCellCenters l P) hd hu htop hw₀ hw₁ hrest

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ openSimplex (d.image (cellPt l P))) : x ∈ openCell l u :=
  CellCenters.mem_openCell_top l P (canonicalCellCenters l P) hd hu htop hx

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • cellPt l P σ = ∑ σ ∈ d', w' σ • cellPt l P σ) : w u = w' u :=
  CellCenters.top_coeff_eq l P (canonicalCellCenters l P)
    hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq

theorem eq_of_mem_openSimplex_image_cellPt_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ openSimplex (d.image (cellPt l P)) → x ∈ openSimplex (d'.image (cellPt l P)) →
          d = d' :=
  CellCenters.eq_of_mem_openSimplex_image_aux l P (canonicalCellCenters l P)

theorem eq_of_mem_openSimplex_image_cellPt {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ openSimplex (d.image (cellPt l P)))
    (hx' : x ∈ openSimplex (d'.image (cellPt l P))) : d = d' :=
  CellCenters.eq_of_mem_openSimplex_image l P (canonicalCellCenters l P) hd hd' hne hne' hx hx'

theorem affineIndependent_image_cellPt {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image (cellPt l P) : Finset E) : Set E) → E) :=
  CellCenters.affineIndependent_image l P (canonicalCellCenters l P) hd

def cellDerivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P)}

omit [Finite ι] in
theorem cellDerivedFaces_isRelLowerSet :
    IsRelLowerSet (cellDerivedFaces l P) Finset.Nonempty :=
  CellCenters.derivedFaces_isRelLowerSet l P (canonicalCellCenters l P)

theorem cellDerivedFaces_indep {f : Finset E} (hf : f ∈ cellDerivedFaces l P) :
    AffineIndependent ℝ ((↑) : f → E) :=
  CellCenters.derivedFaces_indep l P (canonicalCellCenters l P) hf

theorem cellDerivedFaces_inter {f g : Finset E} (hf : f ∈ cellDerivedFaces l P)
    (hg : g ∈ cellDerivedFaces l P) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) :=
  CellCenters.derivedFaces_inter l P (canonicalCellCenters l P) hf hg

noncomputable def cellDerived : Geometry.SimplicialComplex ℝ E where
  faces := cellDerivedFaces l P
  isRelLowerSet_faces := cellDerivedFaces_isRelLowerSet l P
  indep hf := cellDerivedFaces_indep l P hf
  inter_subset_convexHull hf hg := cellDerivedFaces_inter l P hf hg

theorem mem_cellDerived_faces_iff {f : Finset E} :
    f ∈ (cellDerived l P).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P) :=
  Iff.rfl

theorem finite_cellDerived_faces : (cellDerived l P).faces.Finite :=
  CellCenters.finite_derived_faces l P (canonicalCellCenters l P)

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = cellPt l P (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • cellPt l P (signVec l x) + b • y :=
  CellCenters.exists_step l P (canonicalCellCenters l P) hP hPc hx

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag_aux l P (canonicalCellCenters l P) hP hPc

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag l P (canonicalCellCenters l P) hP hPc hx

theorem space_cellDerived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (cellDerived l P).space = P :=
  CellCenters.space_derived l P (canonicalCellCenters l P) hP hPc

theorem eq_biUnion_cellDerived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (cellDerived l P).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) :=
  CellCenters.eq_biUnion_derived_faces l P (canonicalCellCenters l P) hP hPc hC hCP

end FiniteIota

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_CellComplex


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Triangulation ====
section Mod_Triangulation
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSubdivision_of_forall_convexHull_eq_biUnion (K' K : Geometry.SimplicialComplex ℝ E)
    (hspace : K'.space = K.space)
    (h : ∀ t ∈ K.faces, convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E)) : IsSubdivision K' K := by
  refine ⟨hspace, fun f hf => ?_⟩
  have hx : (f.centroid ℝ id) ∈ openSimplex f :=
    centroid_mem_openSimplex (K'.nonempty_of_mem_faces hf)
  have hxK : f.centroid ℝ id ∈ K.space :=
    hspace ▸ K'.convexHull_subset_space hf (openSimplex_subset_convexHull f hx)
  obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hxK
  rw [h t ht] at hxt
  obtain ⟨f', ⟨hf', hf't⟩, hxf'⟩ := mem_iUnion₂.mp hxt
  refine ⟨t, ht, ?_⟩
  exact (convexHull_mono (Finset.coe_subset.mpr
    (face_subset_of_mem_openSimplex_of_mem_convexHull K' hf hf' hx hxf'))).trans hf't

variable [FiniteDimensional ℝ E]

theorem exists_simplicialComplex_of_forall_isHPolytope {J : Type*} [Finite J] (C : J → Set E)
    (hC : ∀ j, IsHPolytope (C j)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ j, C j ∧
      ∀ j, C j = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ C j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ L c hCeq using fun j => (hC j).2
  have := hκ
  let l : (Σ j, κ j) → E →ᵃ[ℝ] ℝ := fun p =>
    (L p.1 p.2).toAffineMap - AffineMap.const ℝ E (c p.1 p.2)
  have hl : ∀ (p : Σ j, κ j) (x : E), l p x = L p.1 p.2 x - c p.1 p.2 := fun p x => by
    simp [l]
  have hcell : ∀ j, IsCellClosed l (C j) := by
    intro j x hx y hy
    rw [hCeq j] at hx ⊢
    intro k
    have hxk : l ⟨j, k⟩ x ≤ 0 := by
      rw [hl]
      linarith [hx k]
    have hyk := (mem_closedCell_iff_forall l).mp hy ⟨j, k⟩
    have hsign : SignType.sign (l ⟨j, k⟩ x) = 0 ∨ SignType.sign (l ⟨j, k⟩ x) = -1 := by
      rcases hxk.lt_or_eq with h | h
      · exact Or.inr (sign_eq_neg_one_iff.mpr h)
      · exact Or.inl (sign_eq_zero_iff.mpr h)
    have hyk' : l ⟨j, k⟩ y ≤ 0 := by
      rcases hsign with h | h
      · exact (hyk.1 h).le
      · exact hyk.2.2 h
    rw [hl] at hyk'
    linarith
  have hP : IsCellClosed l (⋃ j, C j) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hcell j x hj).trans (subset_iUnion C j)
  have hPc : IsCompact (⋃ j, C j) := isCompact_iUnion fun j => (hC j).1
  refine ⟨cellDerived l (⋃ j, C j), finite_cellDerived_faces l _, space_cellDerived l _ hP hPc,
    fun j => eq_biUnion_cellDerived_faces l _ hP hPc (hcell j) (subset_iUnion C j)⟩

theorem IsPolyhedron.exists_simplicialComplex {P : Set E} (hP : IsPolyhedron P) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P := by
  classical
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  obtain ⟨K, hfin, hspace, -⟩ := exists_simplicialComplex_of_forall_isHPolytope C hC
  exact ⟨K, hfin, hspace⟩

theorem exists_isSubdivision_subcomplexes (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J : Type*} [Finite J] (Q : J → Set E) (hQ : ∀ j, IsPolyhedron (Q j))
    (hQK : ∀ j, Q j ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ j, Q j = ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ Q j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ C hC hQeq using hQ
  have := hκ
  let C' : K.faces ⊕ (Σ j, κ j) → Set E := fun p =>
    match p with
    | Sum.inl t => convexHull ℝ ((t : Finset E) : Set E)
    | Sum.inr ⟨j, i⟩ => C j i
  have hC' : ∀ p, IsHPolytope (C' p) := by
    rintro (t | ⟨j, i⟩)
    · exact isHPolytope_convexHull_of_affineIndependent _ (K.indep t.2)
    · exact hC j i
  obtain ⟨K', hfin, hspace, hunion⟩ := exists_simplicialComplex_of_forall_isHPolytope C' hC'
  have hspace' : K'.space = K.space := by
    rw [hspace]
    apply Subset.antisymm
    · refine iUnion_subset fun p => ?_
      rcases p with t | ⟨j, i⟩
      · exact K.convexHull_subset_space t.2
      · exact (subset_iUnion (C j) i).trans ((hQeq j).symm.subset.trans (hQK j))
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl ⟨t, ht⟩, hxt⟩
  refine ⟨K', isSubdivision_of_forall_convexHull_eq_biUnion K' K hspace'
    fun t ht => hunion (Sum.inl ⟨t, ht⟩), hfin, fun j => ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ ⋃ i, C j i := (hQeq j).subset hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx'
    have hxi' : x ∈ C' (Sum.inr ⟨j, i⟩) := hxi
    rw [hunion (Sum.inr ⟨j, i⟩)] at hxi'
    obtain ⟨s, ⟨hs, hsC⟩, hxs⟩ := mem_iUnion₂.mp hxi'
    exact mem_biUnion (s := {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ Q j})
      (t := fun s : Finset E => convexHull ℝ (s : Set E))
      ⟨hs, hsC.trans ((subset_iUnion (C j) i).trans (hQeq j).symm.subset)⟩ hxs
  · exact iUnion₂_subset fun s hs => hs.2

theorem exists_common_subdivision (K₁ K₂ : Geometry.SimplicialComplex ℝ E) [Finite K₁.faces]
    [Finite K₂.faces] (h : K₁.space = K₂.space) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision K K₁ ∧ IsSubdivision K K₂ ∧
      K.faces.Finite := by
  classical
  obtain ⟨K, hK₁, hfin, hunion⟩ := exists_isSubdivision_subcomplexes K₁
    (fun t : K₂.faces => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => isPolyhedron_convexHull_of_affineIndependent _ (K₂.indep t.2))
    (fun t => h ▸ K₂.convexHull_subset_space t.2)
  refine ⟨K, hK₁, isSubdivision_of_forall_convexHull_eq_biUnion K K₂ (hK₁.space_eq.trans h)
    fun t ht => hunion ⟨t, ht⟩, hfin⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Triangulation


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


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffineSimplicial ====
section Mod_PiecewiseAffineSimplicial
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineOn.exists_isSubdivision_affineOn_faces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hf : IsPiecewiseAffineOn f K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ s ∈ K'.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)) := by
  classical
  choose! ι hι C A hCA hnhds using hf
  choose! u hu using fun x (hx : x ∈ K.space) => mem_nhdsWithin.mp (hnhds x hx)
  have hcomp : IsCompact K.space := (isPolyhedron_space K).isCompact
  obtain ⟨t, ht, hcover⟩ := hcomp.elim_nhds_subcover u
    fun x hx => (hu x hx).1.mem_nhds (hu x hx).2.1
  have hfin : ∀ x : t, Finite (ι x) := fun x => hι x (ht x x.2)
  let Q : (Σ x : t, ι x) → Set E := fun p => C p.1 p.2
  have hQ : ∀ p, IsPolyhedron (Q p) := fun p => (hCA p.1 (ht p.1 p.1.2) p.2).1.isPolyhedron
  have hQK : ∀ p, Q p ⊆ K.space := fun p => (hCA p.1 (ht p.1 p.1.2) p.2).2.1
  obtain ⟨K', hK', hfin', hunion⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  refine ⟨K', hK', hfin', fun s hs => ?_⟩
  have hx₀ : s.centroid ℝ id ∈ openSimplex s :=
    centroid_mem_openSimplex (K'.nonempty_of_mem_faces hs)
  have hx₀K : s.centroid ℝ id ∈ K.space :=
    hK'.space_eq ▸ K'.convexHull_subset_space hs (openSimplex_subset_convexHull s hx₀)
  obtain ⟨x, hxt, hx₀u⟩ := mem_iUnion₂.mp (hcover hx₀K)
  have hxK : x ∈ K.space := ht x hxt
  obtain ⟨i, hx₀i⟩ := mem_iUnion.mp ((hu x hxK).2.2 ⟨hx₀u, hx₀K⟩)
  have hx₀Q : s.centroid ℝ id ∈ Q ⟨⟨x, hxt⟩, i⟩ := hx₀i
  rw [hunion ⟨⟨x, hxt⟩, i⟩] at hx₀Q
  obtain ⟨s', ⟨hs', hs'Q⟩, hx₀s'⟩ := mem_iUnion₂.mp hx₀Q
  have hss' : s ⊆ s' := face_subset_of_mem_openSimplex_of_mem_convexHull K' hs hs' hx₀ hx₀s'
  refine ⟨A x i, fun y hy => (hCA x hxK i).2.2 ?_⟩
  exact hs'Q (convexHull_mono (Finset.coe_subset.mpr hss') hy)

open Classical in
theorem exists_isSubdivision_affineOn_faces_finset
    {ι : Type*} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (I : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ I, IsPiecewiseAffineOn (f i) K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ i ∈ I, ∀ s ∈ K'.faces,
        ∃ A : E →ᵃ[ℝ] F, EqOn (f i) A (convexHull ℝ (s : Set E)) := by
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨K, IsSubdivision.refl K, Set.toFinite K.faces, ?_⟩
      simp
  | @insert i I hi ih =>
      have hfI : ∀ j ∈ I, IsPiecewiseAffineOn (f j) K.space :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      obtain ⟨K₁, hK₁, hfin₁, hface₁⟩ := ih hfI
      let _ : Finite K₁.faces := hfin₁.to_subtype
      have hfi : IsPiecewiseAffineOn (f i) K₁.space := by
        rw [hK₁.space_eq]
        exact hf i (Finset.mem_insert_self i I)
      obtain ⟨K₂, hK₂, hfin₂, hface₂⟩ :=
        hfi.exists_isSubdivision_affineOn_faces K₁
      refine ⟨K₂, hK₂.trans hK₁, hfin₂, ?_⟩
      intro j hj s hs
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hface₂ s hs
      · obtain ⟨t, ht, hst⟩ := hK₂.exists_face_subset hs
        obtain ⟨A, hA⟩ := hface₁ j hj t ht
        exact ⟨A, hA.mono hst⟩

open Classical in
theorem exists_isSubdivision_affineOn_faces_finite
    {ι : Type*} [Finite ι] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : ι → E → F) (hf : ∀ i, IsPiecewiseAffineOn (f i) K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ i, ∀ s ∈ K'.faces,
        ∃ A : E →ᵃ[ℝ] F, EqOn (f i) A (convexHull ℝ (s : Set E)) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨K', hK', hfin, hface⟩ :=
    exists_isSubdivision_affineOn_faces_finset K Finset.univ f (fun i _ => hf i)
  exact ⟨K', hK', hfin, fun i => hface i (Finset.mem_univ i)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PiecewiseAffineSimplicial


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


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PLImage ====
section Mod_PLImage
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineMap_apply_sum_smul (A : E →ᵃ[ℝ] F) {σ : Finset E} {μ : E → ℝ}
    (hμ : ∑ v ∈ σ, μ v = 1) : A (∑ v ∈ σ, μ v • v) = ∑ v ∈ σ, μ v • A v := by
  have h1 : ∑ v ∈ σ, μ v • v = σ.affineCombination ℝ id μ :=
    (Finset.affineCombination_eq_linear_combination σ id μ hμ).symm
  have h2 : ∑ v ∈ σ, μ v • A v = σ.affineCombination ℝ (A ∘ id) μ :=
    (Finset.affineCombination_eq_linear_combination σ (A ∘ id) μ hμ).symm
  rw [h1, h2, Finset.map_affineCombination σ id μ hμ A]

theorem affineIndependent_image_of_injOn_convexHull [DecidableEq F] (A : E →ᵃ[ℝ] F)
    {σ : Finset E} (hσ : AffineIndependent ℝ ((↑) : σ → E))
    (hinj : InjOn A (convexHull ℝ (σ : Set E))) :
    AffineIndependent ℝ ((↑) : {u // u ∈ σ.image A} → F) := by
  have hinjσ : ∀ v ∈ σ, ∀ w ∈ σ, A v = A w → v = w := fun v hv w hw h =>
    hinj (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)) h
  refine affineIndependent_of_forall_eq_zero fun a ha₀ ha₁ => ?_
  rw [Finset.sum_image hinjσ] at ha₀ ha₁
  have hsplit : ∀ v, max (-a (A v)) 0 = max (a (A v)) 0 - a (A v) := fun v => by
    linarith [max_zero_sub_max_neg_zero_eq_self (a (A v))]
  have hc' : ∑ v ∈ σ, max (-a (A v)) 0 = ∑ v ∈ σ, max (a (A v)) 0 := by
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ha₀, sub_zero]
  have hc0 : 0 ≤ ∑ v ∈ σ, max (a (A v)) 0 := Finset.sum_nonneg fun v _ => le_max_right _ _
  rcases hc0.lt_or_eq with hpos | hzero
  · set c := ∑ v ∈ σ, max (a (A v)) 0 with hc
    have hμ₁ : ∑ v ∈ σ, max (a (A v)) 0 * c⁻¹ = 1 := by
      rw [← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']
    have hν₁ : ∑ v ∈ σ, max (-a (A v)) 0 * c⁻¹ = 1 := by
      rw [← Finset.sum_mul, hc', mul_inv_cancel₀ hpos.ne']
    have hx₁ : ∑ v ∈ σ, (max (a (A v)) 0 * c⁻¹) • v ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem
        (fun v _ => mul_nonneg (le_max_right _ _) (inv_pos.mpr hpos).le) hμ₁
        fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hx₂ : ∑ v ∈ σ, (max (-a (A v)) 0 * c⁻¹) • v ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem
        (fun v _ => mul_nonneg (le_max_right _ _) (inv_pos.mpr hpos).le) hν₁
        fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hdiff : ∀ v, max (a (A v)) 0 * c⁻¹ - max (-a (A v)) 0 * c⁻¹ = a (A v) * c⁻¹ := fun v => by
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    have hAeq : A (∑ v ∈ σ, (max (a (A v)) 0 * c⁻¹) • v) =
        A (∑ v ∈ σ, (max (-a (A v)) 0 * c⁻¹) • v) := by
      rw [affineMap_apply_sum_smul A hμ₁, affineMap_apply_sum_smul A hν₁, ← sub_eq_zero,
        ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul, hdiff, mul_comm _ c⁻¹, mul_smul]
      rw [← Finset.smul_sum, ha₁, smul_zero]
    have hxx := hinj hx₁ hx₂ hAeq
    have h0 := eq_zero_of_sum_eq_zero_of_affineIndependent hσ
      (a := fun v => max (a (A v)) 0 * c⁻¹ - max (-a (A v)) 0 * c⁻¹)
      (by rw [Finset.sum_sub_distrib, hμ₁, hν₁, sub_self])
      (by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hxx, sub_self])
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h := h0 v hv
    rw [hdiff, mul_eq_zero] at h
    rcases h with h | h
    · exact h
    · exact absurd h (inv_pos.mpr hpos).ne'
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h1 : max (a (A v)) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).mp hzero.symm v hv
    have h2 : max (-a (A v)) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).mp
        (hc'.trans hzero.symm) v hv
    have h := max_zero_sub_max_neg_zero_eq_self (a (A v))
    rw [h1, h2, sub_self] at h
    exact h.symm

theorem IsPLHomeomorphOn.congr {f g : E → F} {P : Set E} {Q : Set F} (h : IsPLHomeomorphOn f P Q)
    (hfg : EqOn g f P) : IsPLHomeomorphOn g P Q := by
  have hbij : BijOn g P Q := h.bijOn.congr hfg.symm
  refine ⟨hbij, h.isPiecewiseAffineOn.congr hfg,
    h.isPiecewiseAffineOn_invFunOn.congr fun y hy => ?_⟩
  have h1 : Function.invFunOn g P y ∈ P := hbij.surjOn.mapsTo_invFunOn hy
  have h2 : g (Function.invFunOn g P y) = y := hbij.invOn_invFunOn.2 hy
  have h3 : Function.invFunOn f P y ∈ P := h.bijOn.surjOn.mapsTo_invFunOn hy
  have h4 : f (Function.invFunOn f P y) = y := h.bijOn.invOn_invFunOn.2 hy
  exact h.bijOn.injOn h1 h3 (by rw [← hfg h1, h2, h4])

theorem IsPLHomeomorphOn.homeomorph_symm {e : E ≃ₜ F} {P : Set E} {Q : Set F}
    (h : IsPLHomeomorphOn e P Q) : IsPLHomeomorphOn e.symm Q P := by
  refine h.symm.congr fun y hy => ?_
  exact e.injective ((e.apply_symm_apply y).trans (h.bijOn.invOn_invFunOn.2 hy).symm)

theorem simplicialMap_eq_of_forall_affineOn (K : Geometry.SimplicialComplex ℝ E) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) :
    EqOn (simplicialMap K f) f K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨A, hA⟩ := hf s hs
  rw [simplicialMap_eq_of_mem K f hs hxs, hA hxs]
  calc ∑ v ∈ s, weights s x v • f v = ∑ v ∈ s, weights s x v • A v :=
        Finset.sum_congr rfl fun v hv => by
          rw [hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    _ = A (∑ v ∈ s, weights s x v • v) := (affineMap_apply_sum_smul A (sum_weights hxs)).symm
    _ = A x := by rw [sum_weights_smul hxs]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem exists_simplicialComplex_image_of_affineOn_faces [DecidableEq F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hAff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : InjOn f K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = f '' K.space ∧
      (∀ t : Finset F, t ∈ L.faces ↔ ∃ s ∈ K.faces, t = s.image f) ∧
      IsPLHomeomorphOn f K.space L.space := by
  classical
  have hsm := simplicialMap_eq_of_forall_affineOn K f hAff
  choose A hA using hAff
  have hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image f} → F) := by
    intro σ hσ
    have himg : σ.image f = σ.image (A σ hσ) :=
      Finset.image_congr fun v hv => hA σ hσ (subset_convexHull ℝ _ hv)
    rw [himg]
    refine affineIndependent_image_of_injOn_convexHull (A σ hσ) (K.indep hσ) ?_
    intro x hx y hy hxy
    exact hinj (K.convexHull_subset_space hσ hx) (K.convexHull_subset_space hσ hy)
      (by rw [hA σ hσ hx, hA σ hσ hy, hxy])
  have hinj' : InjOn (simplicialMap K f) K.space := by
    intro x hx y hy hxy
    rw [hsm hx, hsm hy] at hxy
    exact hinj hx hy hxy
  refine ⟨simplicialImage K f hind hinj', simplicialImage_faces_finite K f hind hinj', ?_,
    fun _ => Iff.rfl, ?_⟩
  · rw [simplicialImage_space, hsm.image_eq]
  · exact (isPLHomeomorphOn_simplicialImage K f hind hinj').congr fun x hx => (hsm hx).symm

theorem exists_isPLHomeomorphOn_image (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {f : E → F} (hf : IsPiecewiseAffineOn f K.space) (hinj : InjOn f K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = f '' K.space ∧
      IsPLHomeomorphOn f K.space L.space := by
  classical
  obtain ⟨K', hK', hfin', hAff⟩ := hf.exists_isSubdivision_affineOn_faces K
  have : Finite K'.faces := hfin'.to_subtype
  have hspace : K'.space = K.space := hK'.space_eq
  obtain ⟨L, hfinL, hL, -, hpl⟩ := exists_simplicialComplex_image_of_affineOn_faces K' hAff
    (hspace.symm ▸ hinj)
  exact ⟨L, hfinL, by simpa only [hspace] using hL, by simpa only [hspace] using hpl⟩

theorem IsPolyhedron.image_of_isPiecewiseAffineOn {P : Set E} (hP : IsPolyhedron P) {f : E → F}
    (hf : IsPiecewiseAffineOn f P) (hinj : InjOn f P) : IsPolyhedron (f '' P) := by
  classical
  obtain ⟨K, hfin, rfl⟩ := hP.exists_simplicialComplex
  have := hfin.to_subtype
  obtain ⟨L, hfinL, hL, -⟩ := exists_isPLHomeomorphOn_image K hf hinj
  rw [← hL]
  have := hfinL.to_subtype
  exact isPolyhedron_space L

theorem IsPLBall.isPolyhedron {n : ℕ} {P : Set E} (hP : IsPLBall n P) : IsPolyhedron P := by
  obtain ⟨f, hf⟩ := hP
  rw [← hf.image_eq]
  exact (isHPolytope_stdSimplex _).isPolyhedron.image_of_isPiecewiseAffineOn
    hf.isPiecewiseAffineOn hf.bijOn.injOn

theorem IsPLHomeomorphOn.restrict {f : E → F} {P : Set E} {Q : Set F} (h : IsPLHomeomorphOn f P Q)
    {P₀ : Set E} (hP₀ : IsPolyhedron P₀) (hsub : P₀ ⊆ P) : IsPLHomeomorphOn f P₀ (f '' P₀) := by
  have hpl : IsPiecewiseAffineOn f P₀ := h.isPiecewiseAffineOn.mono_of_isPolyhedron hP₀ hsub
  have hinj : InjOn f P₀ := h.bijOn.injOn.mono hsub
  have himg : IsPolyhedron (f '' P₀) := hP₀.image_of_isPiecewiseAffineOn hpl hinj
  have himgQ : f '' P₀ ⊆ Q := (image_mono hsub).trans h.image_eq.subset
  refine ⟨hinj.bijOn_image, hpl, ?_⟩
  refine (h.isPiecewiseAffineOn_invFunOn.mono_of_isPolyhedron himg himgQ).congr fun y hy => ?_
  have hbij : BijOn f P₀ (f '' P₀) := hinj.bijOn_image
  have h1 : Function.invFunOn f P₀ y ∈ P₀ := hbij.surjOn.mapsTo_invFunOn hy
  have h2 : f (Function.invFunOn f P₀ y) = y := hbij.invOn_invFunOn.2 hy
  have h3 : Function.invFunOn f P y ∈ P := h.bijOn.surjOn.mapsTo_invFunOn (himgQ hy)
  have h4 : f (Function.invFunOn f P y) = y := h.bijOn.invOn_invFunOn.2 (himgQ hy)
  exact h.bijOn.injOn (hsub h1) h3 (h2.trans h4.symm)

theorem IsPLHomeomorphOn.isPolyhedron_preimage {f : E → F} {P : Set E} {Q : Set F}
    (h : IsPLHomeomorphOn f P Q) {R : Set F} (hR : IsPolyhedron R) (hRQ : R ⊆ Q) :
    IsPolyhedron (P ∩ f ⁻¹' R) := by
  have hsymm := h.symm
  have heq : P ∩ f ⁻¹' R = Function.invFunOn f P '' R := by
    ext x
    constructor
    · rintro ⟨hxP, hxR⟩
      exact ⟨f x, hxR, h.bijOn.invOn_invFunOn.1 hxP⟩
    · rintro ⟨y, hyR, rfl⟩
      refine ⟨h.bijOn.surjOn.mapsTo_invFunOn (hRQ hyR), ?_⟩
      rw [mem_preimage, h.bijOn.invOn_invFunOn.2 (hRQ hyR)]
      exact hyR
  rw [heq]
  exact hR.image_of_isPiecewiseAffineOn
    (hsymm.isPiecewiseAffineOn.mono_of_isPolyhedron hR hRQ) (hsymm.bijOn.injOn.mono hRQ)

theorem isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn {f : E → F} {P : Set E}
    {Q : Set F} (hP : IsPolyhedron P) (hf : IsPiecewiseAffineOn f P) (hbij : BijOn f P Q) :
    IsPLHomeomorphOn f P Q := by
  obtain ⟨K, hKfin, hK⟩ := hP.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  obtain ⟨L, -, hL, h⟩ := exists_isPLHomeomorphOn_image K (hK.symm ▸ hf)
    (hK.symm ▸ hbij.injOn)
  rwa [hL, hK, hbij.image_eq] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PLImage


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PLPiece ====
section Mod_PLPiece
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineWithinAt.union {f : E → F} {s t : Set E} {x : E}
    (hs : IsPiecewiseAffineWithinAt f s x) (ht : IsPiecewiseAffineWithinAt f t x) :
    IsPiecewiseAffineWithinAt f (s ∪ t) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hs
  obtain ⟨κ, hκ, D, B, hD, hDx⟩ := ht
  have := hι
  have := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim C D, Sum.elim A B, ?_, ?_⟩
  · rintro (i | j)
    · exact ⟨(hC i).1, (hC i).2.1.trans subset_union_left, (hC i).2.2⟩
    · exact ⟨(hD j).1, (hD j).2.1.trans subset_union_right, (hD j).2.2⟩
  · rw [iUnion_sum, nhdsWithin_union, Filter.mem_sup]
    exact ⟨Filter.mem_of_superset hCx subset_union_left,
      Filter.mem_of_superset hDx subset_union_right⟩

theorem IsPiecewiseAffineOn.union_of_open [FiniteDimensional ℝ E] {f : E → F} {s t : Set E}
    (hs : IsPiecewiseAffineOn f s) (ht : IsPiecewiseAffineOn f t)
    (hs' : ∀ x ∈ s, x ∉ t → ∃ O, IsOpen O ∧ x ∈ O ∧ (s ∪ t) ∩ O ⊆ s)
    (ht' : ∀ x ∈ t, x ∉ s → ∃ O, IsOpen O ∧ x ∈ O ∧ (s ∪ t) ∩ O ⊆ t) :
    IsPiecewiseAffineOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
  · exact (hs x hxs).union (ht x hxt)
  · obtain ⟨O, hO, hxO, hsub⟩ := hs' x hxs hxt
    have h := (hs x hxs).inter_of_mem_nhds (hO.mem_nhds hxO)
    have heq : s ∩ O = (s ∪ t) ∩ O :=
      Subset.antisymm (inter_subset_inter_left _ subset_union_left) fun y hy => ⟨hsub hy, hy.2⟩
    rw [heq] at h
    exact h.of_inter_of_mem_nhds (hO.mem_nhds hxO)
  · obtain ⟨O, hO, hxO, hsub⟩ := ht' x hxt hxs
    have h := (ht x hxt).inter_of_mem_nhds (hO.mem_nhds hxO)
    have heq : t ∩ O = (s ∪ t) ∩ O :=
      Subset.antisymm (inter_subset_inter_left _ subset_union_right) fun y hy => ⟨hsub hy, hy.2⟩
    rw [heq] at h
    exact h.of_inter_of_mem_nhds (hO.mem_nhds hxO)
  · exact absurd hx (by simp [hxs, hxt])

theorem IsPiecewiseAffineOn.union_of_isClosed [FiniteDimensional ℝ E] {f : E → F} {s t : Set E}
    (hs : IsPiecewiseAffineOn f s) (ht : IsPiecewiseAffineOn f t) (hsc : IsClosed s)
    (htc : IsClosed t) : IsPiecewiseAffineOn f (s ∪ t) := by
  refine hs.union_of_open ht (fun x _ hxt => ⟨tᶜ, htc.isOpen_compl, hxt, ?_⟩)
    fun x _ hxs => ⟨sᶜ, hsc.isOpen_compl, hxs, ?_⟩
  · rintro y ⟨hy | hy, hyt⟩
    · exact hy
    · exact absurd hy hyt
  · rintro y ⟨hy | hy, hys⟩
    · exact absurd hy hys
    · exact hy

theorem IsPLHomeomorphOn.union [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {P Q : Set E} {R S : Set F}
    (hf : IsPLHomeomorphOn f P R) (hg : IsPLHomeomorphOn f Q S)
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hmeet : f '' (P ∩ Q) = R ∩ S) :
    IsPLHomeomorphOn f (P ∪ Q) (R ∪ S) := by
  have hcross : ∀ x ∈ P, ∀ y ∈ Q, f x = f y → x = y := by
    intro x hx y hy hxy
    have hfy : f y ∈ R ∩ S := ⟨hxy ▸ hf.bijOn.mapsTo hx, hg.bijOn.mapsTo hy⟩
    obtain ⟨z, hz, hfz⟩ := hmeet.symm.subset hfy
    exact (hf.bijOn.injOn hx hz.1 (hxy.trans hfz.symm)).trans
      (hg.bijOn.injOn hz.2 hy hfz)
  have hinj : InjOn f (P ∪ Q) := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hf.bijOn.injOn hx hy hxy
    · exact hcross x hx y hy hxy
    · exact (hcross y hy x hx hxy.symm).symm
    · exact hg.bijOn.injOn hx hy hxy
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (hP.union hQ)
    (hf.isPiecewiseAffineOn.union_of_isClosed hg.isPiecewiseAffineOn hP.isClosed hQ.isClosed)
    (hf.bijOn.union hg.bijOn hinj)

open Classical in
theorem IsPLHomeomorphOn.piecewise [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f g : E → F} {P Q : Set E} {R S : Set F}
    (hf : IsPLHomeomorphOn f P R) (hg : IsPLHomeomorphOn g Q S)
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hfg : EqOn f g (P ∩ Q))
    (hmeet : f '' (P ∩ Q) = R ∩ S) :
    IsPLHomeomorphOn (P.piecewise f g) (P ∪ Q) (R ∪ S) := by
  have hleft : EqOn (P.piecewise f g) f P := P.piecewise_eqOn f g
  have hright : EqOn (P.piecewise f g) g Q := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [P.piecewise_eq_of_mem f g hxP, hfg ⟨hxP, hx⟩]
    · exact P.piecewise_eq_of_notMem f g hxP
  exact (hf.congr hleft).union (hg.congr hright) hP hQ
    (((hleft.mono inter_subset_left).image_eq).trans hmeet)

theorem IsPiecewiseAffineWithinAt.inter_preimage_of_isHPolytope [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {C : Set F}
    (hC : IsHPolytope C) : IsPiecewiseAffineWithinAt f (s ∩ f ⁻¹' C) x := by
  obtain ⟨ι, hι, Cs, A, hCA, hnhds⟩ := hf
  have := hι
  refine ⟨ι, inferInstance, fun i => Cs i ∩ A i ⁻¹' C, A, fun i =>
    ⟨(hCA i).1.inter_preimage hC _, ?_, (hCA i).2.2.mono inter_subset_left⟩, ?_⟩
  · rintro y ⟨hy, hyA⟩
    refine ⟨(hCA i).2.1 hy, ?_⟩
    rw [mem_preimage, (hCA i).2.2 hy]
    exact hyA
  · have heq : (⋃ i, Cs i ∩ A i ⁻¹' C) = (⋃ i, Cs i) ∩ f ⁻¹' C := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨i, hy, hyA⟩
        refine ⟨⟨i, hy⟩, ?_⟩
        rw [(hCA i).2.2 hy]
        exact hyA
      · rintro ⟨⟨i, hy⟩, hyf⟩
        refine ⟨i, hy, ?_⟩
        rw [← (hCA i).2.2 hy]
        exact hyf
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hnhds)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_preimage_of_isHPolytope [FiniteDimensional ℝ E] {f : E → F}
    {s : Set E} (hf : IsPiecewiseAffineOn f s) {C : Set F} (hC : IsHPolytope C) :
    IsPiecewiseAffineOn f (s ∩ f ⁻¹' C) :=
  fun x hx => (hf x hx.1).inter_preimage_of_isHPolytope hC

theorem IsPiecewiseAffineWithinAt.inter_of_isHPolytope {f : E → F}
    {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {C : Set E} (hC : IsHPolytope C) :
    IsPiecewiseAffineWithinAt f (s ∩ C) x := by
  obtain ⟨ι, hι, Cs, A, hCA, hnhds⟩ := hf
  have := hι
  refine ⟨ι, inferInstance, fun i => Cs i ∩ C, A, fun i => ⟨(hCA i).1.inter hC,
    inter_subset_inter_left _ (hCA i).2.1, (hCA i).2.2.mono inter_subset_left⟩, ?_⟩
  rw [← iUnion_inter]
  exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hnhds)
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_of_isHPolytope {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) {C : Set E} (hC : IsHPolytope C) :
    IsPiecewiseAffineOn f (s ∩ C) :=
  fun x hx => (hf x hx.1).inter_of_isHPolytope hC

theorem isPolyhedron_inter_preimage_of_isCompact [FiniteDimensional ℝ E] {f : E → F} {S : Set E}
    (hf : IsPiecewiseAffineOn f S) {C : Set F} (hC : IsHPolytope C)
    (hcomp : IsCompact (S ∩ f ⁻¹' C)) : IsPolyhedron (S ∩ f ⁻¹' C) := by
  classical
  choose! ι hι Cs A hCA hnhds using hf
  choose! u hu using fun x (hx : x ∈ S) => mem_nhdsWithin.mp (hnhds x hx)
  obtain ⟨t, ht, hcover⟩ := hcomp.elim_nhds_subcover u
    fun x hx => (hu x hx.1).1.mem_nhds (hu x hx.1).2.1
  have hfin : ∀ x : t, Finite (ι x) := fun x => hι x (ht x x.2).1
  have heq : S ∩ f ⁻¹' C = ⋃ p : (Σ x : t, ι x), Cs p.1 p.2 ∩ A p.1 p.2 ⁻¹' C := by
    apply Subset.antisymm
    · rintro y ⟨hyS, hyC⟩
      obtain ⟨x, hxt, hyu⟩ := mem_iUnion₂.mp (hcover ⟨hyS, hyC⟩)
      obtain ⟨i, hyi⟩ := mem_iUnion.mp ((hu x (ht x hxt).1).2.2 ⟨hyu, hyS⟩)
      refine mem_iUnion.mpr ⟨⟨⟨x, hxt⟩, i⟩, hyi, ?_⟩
      rw [mem_preimage, ← (hCA x (ht x hxt).1 i).2.2 hyi]
      exact hyC
    · refine iUnion_subset fun p => ?_
      rintro y ⟨hyC, hyA⟩
      refine ⟨(hCA p.1 (ht p.1 p.1.2).1 p.2).2.1 hyC, ?_⟩
      rw [mem_preimage, (hCA p.1 (ht p.1 p.1.2).1 p.2).2.2 hyC]
      exact hyA
  rw [heq]
  exact IsPolyhedron.iUnion fun p =>
    ((hCA p.1 (ht p.1 p.1.2).1 p.2).1.inter_preimage hC _).isPolyhedron

universe u

structure PLPieceIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  map : E → X
  bijOn : BijOn map complex.space Y
  continuousOn : ContinuousOn map complex.space
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' Y)

structure PLPiece (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  ambientDim : ℕ
  piece : PLPieceIn (EuclideanSpace ℝ (Fin ambientDim)) n X Y

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

def PLPiece.toPLTriangulation (T : PLPiece n X univ) : PLTriangulation n X where
  ambientDim := T.ambientDim
  complex := T.piece.complex
  finite_faces := T.piece.finite_faces.to_subtype
  map := T.piece.map
  bijOn := T.piece.bijOn
  continuousOn := T.piece.continuousOn
  isPiecewiseAffineOn_chart := T.piece.isPiecewiseAffineOn_chart
  isPiecewiseAffineOn_chart_symm := fun e he => by
    have := T.piece.isPiecewiseAffineOn_chart_symm e he
    rwa [preimage_univ, inter_univ] at this

def PLPieceIn.subdivide {Y : Set X} (T : PLPieceIn E n X Y)
    (K' : Geometry.SimplicialComplex ℝ E) (h : IsSubdivision K' T.complex)
    (hfin : K'.faces.Finite) : PLPieceIn E n X Y where
  complex := K'
  finite_faces := hfin
  map := T.map
  bijOn := by
    rw [h.space_eq]
    exact T.bijOn
  continuousOn := by
    rw [h.space_eq]
    exact T.continuousOn
  isPiecewiseAffineOn_chart := fun e he => by
    rw [h.space_eq]
    exact T.isPiecewiseAffineOn_chart e he
  isPiecewiseAffineOn_chart_symm := fun e he => by
    rw [h.space_eq]
    exact T.isPiecewiseAffineOn_chart_symm e he

theorem space_bot : (⊥ : Geometry.SimplicialComplex ℝ E).space = ∅ := by
  ext x
  simp only [Geometry.SimplicialComplex.space, mem_iUnion, mem_empty_iff_false, iff_false,
    not_exists]
  intro s hs
  exact absurd hs (Set.notMem_empty s)

noncomputable def PLPieceIn.empty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty X]
    :
    PLPieceIn E n X ∅ where
  complex := ⊥
  finite_faces := Set.finite_empty
  map := fun _ => Classical.arbitrary X
  bijOn := by
    rw [space_bot]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x),
      fun y hy => absurd hy (Set.notMem_empty y)⟩
  continuousOn := by
    rw [space_bot]
    exact continuousOn_empty _
  isPiecewiseAffineOn_chart := fun e _ => by
    rw [space_bot, empty_inter]
    exact fun x hx => absurd hx (Set.notMem_empty x)
  isPiecewiseAffineOn_chart_symm := fun e _ => by
    rw [preimage_empty, inter_empty]
    exact fun x hx => absurd hx (Set.notMem_empty x)

theorem PLPieceIn.isCompact [FiniteDimensional ℝ E] {Y : Set X} (T : PLPieceIn E n X Y) :
    IsCompact Y := by
  rw [← T.bijOn.image_eq]
  have := T.finite_faces.to_subtype
  exact (PiecewiseLinear.isPolyhedron_space T.complex).isCompact.image_of_continuousOn
    T.continuousOn

theorem PLPieceIn.isPolyhedron_space [FiniteDimensional ℝ E] {Y : Set X}
    (T : PLPieceIn E n X Y) : IsPolyhedron T.complex.space := by
  have := T.finite_faces.to_subtype
  exact PiecewiseLinear.isPolyhedron_space T.complex

theorem PLPieceIn.exists_transport [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq F] {Y : Set X} (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F) :
    ∃ T' : PLPieceIn F n X Y, T'.complex.faces = simplicialImageFaces T.complex L ∧
      ∀ x ∈ T.complex.space, T'.map (L x) = T.map x := by
  classical
  have := T.finite_faces.to_subtype
  have hind : ∀ s ∈ T.complex.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image L} → F) := fun _ hs =>
    affineIndependent_image_of_injOn_convexHull (L : E →ₗ[ℝ] F).toAffineMap (T.complex.indep hs)
      L.injective.injOn
  have hmap : EqOn (simplicialMap T.complex L) L T.complex.space :=
    simplicialMap_eq_of_forall_affineOn T.complex L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have hinj : InjOn (simplicialMap T.complex L) T.complex.space := fun x hx y hy hxy =>
    L.injective ((hmap hx).symm.trans (hxy.trans (hmap hy)))
  let K' := simplicialImage T.complex L hind hinj
  have hfin' : K'.faces.Finite := simplicialImage_faces_finite T.complex L hind hinj
  have hpl : IsPLHomeomorphOn L T.complex.space K'.space :=
    (isPLHomeomorphOn_simplicialImage T.complex L hind hinj).congr hmap.symm
  set Linv := Function.invFunOn (⇑L) T.complex.space with hLinv
  have hinvpl : IsPiecewiseAffineOn Linv K'.space := hpl.symm.isPiecewiseAffineOn
  have hinvbij : BijOn Linv K'.space T.complex.space := hpl.symm.bijOn
  have hinv_mem : ∀ z ∈ K'.space, Linv z ∈ T.complex.space := fun z hz => hinvbij.mapsTo hz
  refine ⟨⟨K', hfin', T.map ∘ Linv, T.bijOn.comp hinvbij,
    T.continuousOn.comp hinvpl.continuousOn hinvbij.mapsTo, fun e he => ?_, fun e he => ?_⟩, rfl,
        ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).comp hinvpl
    have heq : K'.space ∩ Linv ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source) =
        K'.space ∩ (T.map ∘ Linv) ⁻¹' e.source := by
      ext z
      constructor
      · rintro ⟨hz, -, hz'⟩
        exact ⟨hz, hz'⟩
      · rintro ⟨hz, hz'⟩
        exact ⟨hz, hinv_mem z hz, hz'⟩
    rw [heq] at h
    exact h.congr fun _ _ => rfl
  · have h := hpl.isPiecewiseAffineOn.comp (T.isPiecewiseAffineOn_chart_symm e he)
    have hsub : e.target ∩ e.symm ⁻¹' Y ⊆
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' T.complex.space := fun y hy =>
      T.bijOn.surjOn.mapsTo_invFunOn hy.2
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun y hy => ?_
    have hbij : BijOn (T.map ∘ Linv) K'.space Y := T.bijOn.comp hinvbij
    have h1 : Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y) ∈ K'.space :=
      hbij.surjOn.mapsTo_invFunOn hy.2
    have h2 : (T.map ∘ Linv) (Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y)) = e.symm y :=
      hbij.invOn_invFunOn.2 hy.2
    have h3 : Function.invFunOn T.map T.complex.space (e.symm y) ∈ T.complex.space :=
      T.bijOn.surjOn.mapsTo_invFunOn hy.2
    have h4 : T.map (Function.invFunOn T.map T.complex.space (e.symm y)) = e.symm y :=
      T.bijOn.invOn_invFunOn.2 hy.2
    have h5 : Linv (Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y)) =
        Function.invFunOn T.map T.complex.space (e.symm y) :=
      T.bijOn.injOn (hinv_mem _ h1) h3 (h2.trans h4.symm)
    have h6 : L (Linv (Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y))) =
        Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y) := hpl.bijOn.invOn_invFunOn.2 h1
    change Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y) =
      L (Function.invFunOn T.map T.complex.space (e.symm y))
    rw [← h5, h6]
  · intro x hx
    exact congrArg T.map (hpl.bijOn.invOn_invFunOn.1 hx)

theorem PLPieceIn.transport [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Y : Set X}
    (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F) : Nonempty (PLPieceIn F n X Y) := by
  classical
  obtain ⟨T', -, -⟩ := T.exists_transport L
  exact ⟨T'⟩

theorem PLPieceIn.exists_pLPiece [FiniteDimensional ℝ E] {Y : Set X} (T : PLPieceIn E n X Y) :
    Nonempty (PLPiece n X Y) := by
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  obtain ⟨T'⟩ := T.transport L
  exact ⟨⟨_, T'⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PLPiece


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


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Gluing ====
section Mod_Gluing
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem affineMap_apply_sum_smul_comp {ι : Type*} (A : G →ᵃ[ℝ] E) {σ : Finset ι} {μ : ι → ℝ}
    (p : ι → G) (hμ : ∑ i ∈ σ, μ i = 1) :
    A (∑ i ∈ σ, μ i • p i) = ∑ i ∈ σ, μ i • A (p i) := by
  have h1 : ∑ i ∈ σ, μ i • p i = σ.affineCombination ℝ p μ :=
    (Finset.affineCombination_eq_linear_combination σ p μ hμ).symm
  have h2 : ∑ i ∈ σ, μ i • A (p i) = σ.affineCombination ℝ (A ∘ p) μ :=
    (Finset.affineCombination_eq_linear_combination σ (A ∘ p) μ hμ).symm
  rw [h1, h2, Finset.map_affineCombination σ p μ hμ A]

theorem convexHull_subset_nonneg (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, 0 ≤ ℓ u) :
    convexHull ℝ (t : Set G) ⊆ {z | 0 ≤ ℓ z} :=
  convexHull_min (fun u hu => h u hu) (convex_halfSpace_ge ℓ.isLinear 0)

theorem mem_convexHull_filter_of_eq_zero (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, 0 ≤ ℓ u)
    {z : G} (hz : z ∈ convexHull ℝ (t : Set G)) (hz₀ : ℓ z = 0) :
    z ∈ convexHull ℝ ((t.filter fun u => ℓ u = 0 : Finset G) : Set G) := by
  obtain ⟨w, hw₀, hw₁, hwz⟩ := mem_convexHull_iff_exists_weights.mp hz
  have hsum : ∑ u ∈ t, w u * ℓ u = 0 := by
    rw [← hz₀, ← hwz, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  have hzero : ∀ u ∈ t, w u * ℓ u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u hu => mul_nonneg (hw₀ u hu) (h u hu)).mp hsum
  have hw' : ∀ u ∈ t, w u ≠ 0 → ℓ u = 0 := fun u hu hwu =>
    (mul_eq_zero.mp (hzero u hu)).resolve_left hwu
  refine mem_convexHull_iff_exists_weights.mpr
    ⟨w, fun u hu => hw₀ u (Finset.filter_subset _ _ hu), ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne hw', hw₁]
  · rw [Finset.sum_filter_of_ne fun u hu hne => hw' u hu fun h0 => hne (by rw [h0, zero_smul]),
      hwz]

theorem space_mono_of_faces_subset {K L : Geometry.SimplicialComplex ℝ E}
    (h : L.faces ⊆ K.faces) : L.space ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
  exact K.convexHull_subset_space (h hs) hxs

section Embedding

variable (K : Geometry.SimplicialComplex ℝ E) (Θ : E → G) (π : G →ᵃ[ℝ] E)
  (hπΘ : ∀ s ∈ K.faces, ∀ v ∈ s, π (Θ v) = v)
include hπΘ

theorem apply_simplicialMap_of_leftInverse {x : E} (hx : x ∈ K.space) :
    π (simplicialMap K Θ x) = x := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K Θ hs hxs, affineMap_apply_sum_smul_comp π Θ (sum_weights hxs)]
  calc ∑ v ∈ s, weights s x v • π (Θ v) = ∑ v ∈ s, weights s x v • v :=
        Finset.sum_congr rfl fun v hv => by rw [hπΘ s hs v hv]
    _ = x := sum_weights_smul hxs

theorem injOn_simplicialMap_of_leftInverse : InjOn (simplicialMap K Θ) K.space := by
  intro x hx y hy hxy
  rw [← apply_simplicialMap_of_leftInverse K Θ π hπΘ hx,
    ← apply_simplicialMap_of_leftInverse K Θ π hπΘ hy, hxy]

theorem affineIndependent_image_of_leftInverse [DecidableEq G] {s : Finset E} (hs : s ∈ K.faces) :
    AffineIndependent ℝ ((↑) : {u // u ∈ s.image Θ} → G) := by
  have hmem : ∀ u : {u // u ∈ s.image Θ}, π u ∈ s := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change π (Θ v) ∈ s
    rw [hπΘ s hs v hv]
    exact hv
  have hΘπ : ∀ u : {u // u ∈ s.image Θ}, Θ (π u) = u := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change Θ (π (Θ v)) = Θ v
    rw [hπΘ s hs v hv]
  let f : {u // u ∈ s.image Θ} ↪ {v // v ∈ s} :=
    ⟨fun u => ⟨π u, hmem u⟩, fun u u' h => Subtype.ext (by
      have h' : π u = π u' := congrArg Subtype.val h
      rw [← hΘπ u, ← hΘπ u', h'])⟩
  exact AffineIndependent.of_comp π ((K.indep hs).comp_embedding f)

noncomputable def embedComplex [DecidableEq G] : Geometry.SimplicialComplex ℝ G :=
  simplicialImage K Θ (fun _ hs => affineIndependent_image_of_leftInverse K Θ π hπΘ hs)
    (injOn_simplicialMap_of_leftInverse K Θ π hπΘ)

variable [DecidableEq G]

theorem mem_embedComplex_faces_iff {t : Finset G} :
    t ∈ (embedComplex K Θ π hπΘ).faces ↔ ∃ s ∈ K.faces, t = s.image Θ := Iff.rfl

theorem embedComplex_space : (embedComplex K Θ π hπΘ).space = simplicialMap K Θ '' K.space :=
  simplicialImage_space K Θ _ _

theorem embedComplex_faces_finite [Finite K.faces] : (embedComplex K Θ π hπΘ).faces.Finite :=
  simplicialImage_faces_finite K Θ _ _

theorem isPLHomeomorphOn_embedComplex [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [Finite K.faces] :
    IsPLHomeomorphOn (simplicialMap K Θ) K.space (embedComplex K Θ π hπΘ).space :=
  isPLHomeomorphOn_simplicialImage K Θ _ _

theorem mapsTo_embedComplex : MapsTo π (embedComplex K Θ π hπΘ).space K.space := by
  rw [embedComplex_space]
  rintro _ ⟨x, hx, rfl⟩
  rw [apply_simplicialMap_of_leftInverse K Θ π hπΘ hx]
  exact hx

theorem simplicialMap_apply_of_mem_embedComplex_space {z : G}
    (hz : z ∈ (embedComplex K Θ π hπΘ).space) : simplicialMap K Θ (π z) = z := by
  rw [embedComplex_space] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [apply_simplicialMap_of_leftInverse K Θ π hπΘ hx]

theorem injOn_embedComplex : InjOn π (embedComplex K Θ π hπΘ).space := by
  intro z hz z' hz' h
  rw [← simplicialMap_apply_of_mem_embedComplex_space K Θ π hπΘ hz,
    ← simplicialMap_apply_of_mem_embedComplex_space K Θ π hπΘ hz', h]

theorem simplicialMap_mem_embedComplex_space {x : E} (hx : x ∈ K.space) :
    simplicialMap K Θ x ∈ (embedComplex K Θ π hπΘ).space := by
  rw [embedComplex_space]
  exact ⟨x, hx, rfl⟩

end Embedding

theorem convexHull_subset_nonpos (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, ℓ u ≤ 0) :
    convexHull ℝ (t : Set G) ⊆ {z | ℓ z ≤ 0} :=
  convexHull_min (fun u hu => h u hu) (convex_halfSpace_le ℓ.isLinear 0)

theorem mem_convexHull_filter_of_eq_zero' (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, ℓ u ≤ 0)
    {z : G} (hz : z ∈ convexHull ℝ (t : Set G)) (hz₀ : ℓ z = 0) :
    z ∈ convexHull ℝ ((t.filter fun u => ℓ u = 0 : Finset G) : Set G) := by
  have := mem_convexHull_filter_of_eq_zero (-ℓ) (fun u hu => by
    rw [LinearMap.neg_apply]
    exact neg_nonneg.mpr (h u hu)) hz (by rw [LinearMap.neg_apply, hz₀, neg_zero])
  rwa [Finset.filter_congr (q := fun u => ℓ u = 0) fun u _ => by
    rw [LinearMap.neg_apply, neg_eq_zero]] at this

theorem nonempty_of_mem_convexHull {t : Finset G} {z : G} (hz : z ∈ convexHull ℝ (t : Set G)) :
    t.Nonempty := by
  refine Finset.nonempty_of_ne_empty fun h0 => ?_
  rw [h0, Finset.coe_empty, convexHull_empty] at hz
  exact hz

section GlueData

variable (K₁ : Geometry.SimplicialComplex ℝ E) (K₂ : Geometry.SimplicialComplex ℝ F)
  (A₁ : Geometry.SimplicialComplex ℝ E) (A₂ : Geometry.SimplicialComplex ℝ F)
  (ψ : E → F) (ψ' : F → E)

open Classical in
noncomputable def glueEmbed₁ (v : E) : E × F × ℝ := (v, ψ v, if {v} ∈ A₁.faces then 0 else 1)

open Classical in
noncomputable def glueEmbed₂ (w : F) : E × F × ℝ := (ψ' w, w, if {w} ∈ A₂.faces then 0 else -1)

variable (E F) in
def glueFst : E × F × ℝ →ᵃ[ℝ] E := AffineMap.fst

variable (E F) in
def glueSnd : E × F × ℝ →ᵃ[ℝ] F := AffineMap.fst.comp AffineMap.snd

variable (E F) in
def glueHeight : E × F × ℝ →ₗ[ℝ] ℝ := (LinearMap.snd ℝ F ℝ).comp (LinearMap.snd ℝ E (F × ℝ))

theorem continuous_glueFst : Continuous (glueFst E F) := continuous_fst

theorem continuous_glueSnd : Continuous (glueSnd E F) := continuous_fst.comp continuous_snd

theorem glueFst_glueEmbed₁ (v : E) : glueFst E F (glueEmbed₁ A₁ ψ v) = v := rfl

theorem glueSnd_glueEmbed₁ (v : E) : glueSnd E F (glueEmbed₁ A₁ ψ v) = ψ v := rfl

theorem glueSnd_glueEmbed₂ (w : F) : glueSnd E F (glueEmbed₂ A₂ ψ' w) = w := rfl

theorem glueFst_glueEmbed₂ (w : F) : glueFst E F (glueEmbed₂ A₂ ψ' w) = ψ' w := rfl

theorem glueHeight_glueEmbed₁_nonneg (v : E) : 0 ≤ glueHeight E F (glueEmbed₁ A₁ ψ v) := by
  change (0 : ℝ) ≤ (glueEmbed₁ A₁ ψ v).2.2
  rw [glueEmbed₁]
  split_ifs <;> norm_num

theorem glueHeight_glueEmbed₁_eq_zero_iff (v : E) :
    glueHeight E F (glueEmbed₁ A₁ ψ v) = 0 ↔ {v} ∈ A₁.faces := by
  change (glueEmbed₁ A₁ ψ v).2.2 = 0 ↔ _
  rw [glueEmbed₁]
  split_ifs with h <;> simp [h]

theorem glueHeight_glueEmbed₂_nonpos (w : F) : glueHeight E F (glueEmbed₂ A₂ ψ' w) ≤ 0 := by
  change (glueEmbed₂ A₂ ψ' w).2.2 ≤ 0
  rw [glueEmbed₂]
  split_ifs <;> norm_num

theorem glueHeight_glueEmbed₂_eq_zero_iff (w : F) :
    glueHeight E F (glueEmbed₂ A₂ ψ' w) = 0 ↔ {w} ∈ A₂.faces := by
  change (glueEmbed₂ A₂ ψ' w).2.2 = 0 ↔ _
  rw [glueEmbed₂]
  split_ifs with h <;> simp [h]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem glueEmbed₁_injective : Function.Injective (glueEmbed₁ A₁ ψ) :=
  fun _ _ h => congrArg Prod.fst h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glueEmbed₂_injective : Function.Injective (glueEmbed₂ A₂ ψ') :=
  fun _ _ h => congrArg (fun z : E × F × ℝ => z.2.1) h

variable [DecidableEq E] [DecidableEq F]

noncomputable def glued₁ : Geometry.SimplicialComplex ℝ (E × F × ℝ) :=
  embedComplex K₁ (glueEmbed₁ A₁ ψ) (glueFst E F) fun _ _ _ _ => rfl

noncomputable def glued₂ : Geometry.SimplicialComplex ℝ (E × F × ℝ) :=
  embedComplex K₂ (glueEmbed₂ A₂ ψ') (glueSnd E F) fun _ _ _ _ => rfl

theorem mem_glued₁_faces_iff {t : Finset (E × F × ℝ)} :
    t ∈ (glued₁ K₁ A₁ ψ).faces ↔ ∃ s ∈ K₁.faces, t = s.image (glueEmbed₁ A₁ ψ) := Iff.rfl

theorem mem_glued₂_faces_iff {t : Finset (E × F × ℝ)} :
    t ∈ (glued₂ K₂ A₂ ψ').faces ↔ ∃ s ∈ K₂.faces, t = s.image (glueEmbed₂ A₂ ψ') := Iff.rfl

theorem glued₁_space :
    (glued₁ K₁ A₁ ψ).space = simplicialMap K₁ (glueEmbed₁ A₁ ψ) '' K₁.space :=
  embedComplex_space K₁ _ _ _

theorem glued₂_space :
    (glued₂ K₂ A₂ ψ').space = simplicialMap K₂ (glueEmbed₂ A₂ ψ') '' K₂.space :=
  embedComplex_space K₂ _ _ _

theorem glued₁_faces_finite [Finite K₁.faces] : (glued₁ K₁ A₁ ψ).faces.Finite :=
  embedComplex_faces_finite K₁ _ _ _

theorem glued₂_faces_finite [Finite K₂.faces] : (glued₂ K₂ A₂ ψ').faces.Finite :=
  embedComplex_faces_finite K₂ _ _ _

omit [DecidableEq E] [DecidableEq F] in
theorem glueFst_simplicialMap {x : E} (hx : x ∈ K₁.space) :
    glueFst E F (simplicialMap K₁ (glueEmbed₁ A₁ ψ) x) = x :=
  apply_simplicialMap_of_leftInverse K₁ _ _ (fun _ _ _ _ => rfl) hx

omit [DecidableEq E] [DecidableEq F] in
theorem glueSnd_simplicialMap {y : F} (hy : y ∈ K₂.space) :
    glueSnd E F (simplicialMap K₂ (glueEmbed₂ A₂ ψ') y) = y :=
  apply_simplicialMap_of_leftInverse K₂ _ _ (fun _ _ _ _ => rfl) hy

theorem simplicialMap_glueFst {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    simplicialMap K₁ (glueEmbed₁ A₁ ψ) (glueFst E F z) = z :=
  simplicialMap_apply_of_mem_embedComplex_space K₁ _ _ _ hz

theorem simplicialMap_glueSnd {z : E × F × ℝ} (hz : z ∈ (glued₂ K₂ A₂ ψ').space) :
    simplicialMap K₂ (glueEmbed₂ A₂ ψ') (glueSnd E F z) = z :=
  simplicialMap_apply_of_mem_embedComplex_space K₂ _ _ _ hz

theorem glueFst_mem_of_mem_glued₁ {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    glueFst E F z ∈ K₁.space :=
  mapsTo_embedComplex K₁ _ _ _ hz

theorem glueSnd_mem_of_mem_glued₂ {z : E × F × ℝ} (hz : z ∈ (glued₂ K₂ A₂ ψ').space) :
    glueSnd E F z ∈ K₂.space :=
  mapsTo_embedComplex K₂ _ _ _ hz

theorem simplicialMap_mem_glued₁ {x : E} (hx : x ∈ K₁.space) :
    simplicialMap K₁ (glueEmbed₁ A₁ ψ) x ∈ (glued₁ K₁ A₁ ψ).space :=
  simplicialMap_mem_embedComplex_space K₁ _ _ _ hx

theorem simplicialMap_mem_glued₂ {y : F} (hy : y ∈ K₂.space) :
    simplicialMap K₂ (glueEmbed₂ A₂ ψ') y ∈ (glued₂ K₂ A₂ ψ').space :=
  simplicialMap_mem_embedComplex_space K₂ _ _ _ hy

theorem glueHeight_nonneg_of_mem_glued₁_face {t : Finset (E × F × ℝ)}
    (ht : t ∈ (glued₁ K₁ A₁ ψ).faces) : ∀ u ∈ t, 0 ≤ glueHeight E F u := by
  obtain ⟨s, -, rfl⟩ := ht
  intro u hu
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
  exact glueHeight_glueEmbed₁_nonneg A₁ ψ v

theorem glueHeight_nonpos_of_mem_glued₂_face {t : Finset (E × F × ℝ)}
    (ht : t ∈ (glued₂ K₂ A₂ ψ').faces) : ∀ u ∈ t, glueHeight E F u ≤ 0 := by
  obtain ⟨s, -, rfl⟩ := ht
  intro u hu
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hu
  exact glueHeight_glueEmbed₂_nonpos A₂ ψ' w

theorem glueHeight_nonneg_of_mem_glued₁ {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    0 ≤ glueHeight E F z := by
  obtain ⟨t, ht, hzt⟩ := (glued₁ K₁ A₁ ψ).mem_space_iff.mp hz
  exact convexHull_subset_nonneg _ (glueHeight_nonneg_of_mem_glued₁_face K₁ A₁ ψ ht) hzt

theorem glueHeight_nonpos_of_mem_glued₂ {z : E × F × ℝ} (hz : z ∈ (glued₂ K₂ A₂ ψ').space) :
    glueHeight E F z ≤ 0 := by
  obtain ⟨t, ht, hzt⟩ := (glued₂ K₂ A₂ ψ').mem_space_iff.mp hz
  exact convexHull_subset_nonpos _ (glueHeight_nonpos_of_mem_glued₂_face K₂ A₂ ψ' ht) hzt

theorem glueHeight_eq_zero_of_mem {z : E × F × ℝ} (hz₁ : z ∈ (glued₁ K₁ A₁ ψ).space)
    (hz₂ : z ∈ (glued₂ K₂ A₂ ψ').space) : glueHeight E F z = 0 :=
  le_antisymm (glueHeight_nonpos_of_mem_glued₂ K₂ A₂ ψ' hz₂)
    (glueHeight_nonneg_of_mem_glued₁ K₁ A₁ ψ hz₁)

structure IsGlueIso : Prop where
  image₁ : ∀ s ∈ A₁.faces, s.image ψ ∈ A₂.faces
  image₂ : ∀ t ∈ A₂.faces, t.image ψ' ∈ A₁.faces
  left : ∀ s ∈ A₁.faces, ∀ v ∈ s, ψ' (ψ v) = v
  right : ∀ t ∈ A₂.faces, ∀ u ∈ t, ψ (ψ' u) = u

variable {A₁ A₂ ψ ψ'}

theorem IsGlueIso.symm (h : IsGlueIso A₁ A₂ ψ ψ') : IsGlueIso A₂ A₁ ψ' ψ :=
  ⟨h.image₂, h.image₁, h.right, h.left⟩

theorem IsGlueIso.singleton_mem (h : IsGlueIso A₁ A₂ ψ ψ') {v : E} (hv : {v} ∈ A₁.faces) :
    {ψ v} ∈ A₂.faces := by
  have := h.image₁ _ hv
  rwa [Finset.image_singleton] at this

theorem IsGlueIso.image_image_left (h : IsGlueIso A₁ A₂ ψ ψ') {s : Finset E}
    (hs : s ∈ A₁.faces) : (s.image ψ).image ψ' = s := by
  rw [Finset.image_image]
  calc
    s.image (ψ' ∘ ψ) = s.image id := Finset.image_congr fun v hv => h.left s hs v hv
    _ = s := Finset.image_id

theorem IsGlueIso.image_image_right (h : IsGlueIso A₁ A₂ ψ ψ') {t : Finset F}
    (ht : t ∈ A₂.faces) : (t.image ψ').image ψ = t :=
  h.symm.image_image_left ht

theorem image_glueEmbed₁_eq (h : IsGlueIso A₁ A₂ ψ ψ') {s : Finset E} (hs : s ∈ A₁.faces) :
    s.image (glueEmbed₁ A₁ ψ) = (s.image ψ).image (glueEmbed₂ A₂ ψ') := by
  rw [Finset.image_image]
  refine Finset.image_congr fun v hv => ?_
  have hv₁ : {v} ∈ A₁.faces :=
    A₁.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  change glueEmbed₁ A₁ ψ v = glueEmbed₂ A₂ ψ' (ψ v)
  rw [glueEmbed₁, glueEmbed₂, if_pos hv₁, if_pos (h.singleton_mem hv₁), h.left s hs v hv]

theorem image_glueEmbed₂_eq (h : IsGlueIso A₁ A₂ ψ ψ') {t : Finset F} (ht : t ∈ A₂.faces) :
    t.image (glueEmbed₂ A₂ ψ') = (t.image ψ').image (glueEmbed₁ A₁ ψ) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun w hw => ?_
  have hw₂ : {w} ∈ A₂.faces :=
    A₂.down_closed ht (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  change glueEmbed₂ A₂ ψ' w = glueEmbed₁ A₁ ψ (ψ' w)
  rw [glueEmbed₁, glueEmbed₂, if_pos hw₂, if_pos (h.symm.singleton_mem hw₂), h.right t ht w hw]

theorem exists_face_filter_glued₁
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t : Finset (E × F × ℝ)} (ht : t ∈ (glued₁ K₁ A₁ ψ).faces)
    (hne : (t.filter fun u => glueHeight E F u = 0).Nonempty) :
    ∃ s ∈ A₁.faces, t.filter (fun u => glueHeight E F u = 0) = s.image (glueEmbed₁ A₁ ψ) := by
  classical
  obtain ⟨s, hs, rfl⟩ := ht
  rw [Finset.filter_image] at hne ⊢
  have hfilter : (s.filter fun v => glueHeight E F (glueEmbed₁ A₁ ψ v) = 0) =
      s.filter fun v => {v} ∈ A₁.faces :=
    Finset.filter_congr fun v _ => glueHeight_glueEmbed₁_eq_zero_iff A₁ ψ v
  rw [hfilter] at hne ⊢
  refine ⟨_, ?_, rfl⟩
  have hne' : (s.filter fun v => {v} ∈ A₁.faces).Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hu
    exact ⟨v, hv⟩
  exact hfull₁ _ (K₁.down_closed hs (Finset.filter_subset _ _) hne')
    fun v hv => (Finset.mem_filter.mp hv).2

theorem filter_mem_glued₂_of_mem_glued₁ (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t : Finset (E × F × ℝ)} (ht : t ∈ (glued₁ K₁ A₁ ψ).faces)
    (hne : (t.filter fun u => glueHeight E F u = 0).Nonempty) :
    t.filter (fun u => glueHeight E F u = 0) ∈ (glued₂ K₂ A₂ ψ').faces := by
  obtain ⟨s, hs, hst⟩ := exists_face_filter_glued₁ K₁ hfull₁ ht hne
  rw [hst, image_glueEmbed₁_eq h hs]
  exact ⟨_, hA₂ (h.image₁ s hs), rfl⟩

theorem convexHull_inter_subset_glued (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t₁ t₂ : Finset (E × F × ℝ)} (ht₁ : t₁ ∈ (glued₁ K₁ A₁ ψ).faces)
    (ht₂ : t₂ ∈ (glued₂ K₂ A₂ ψ').faces) :
    convexHull ℝ (t₁ : Set (E × F × ℝ)) ∩ convexHull ℝ (t₂ : Set (E × F × ℝ)) ⊆
      convexHull ℝ ((t₁ : Set (E × F × ℝ)) ∩ (t₂ : Set (E × F × ℝ))) := by
  rintro z ⟨hz₁, hz₂⟩
  have hz₀ : glueHeight E F z = 0 :=
    glueHeight_eq_zero_of_mem K₁ K₂ A₁ A₂ ψ ψ'
      ((glued₁ K₁ A₁ ψ).convexHull_subset_space ht₁ hz₁)
      ((glued₂ K₂ A₂ ψ').convexHull_subset_space ht₂ hz₂)
  have hz₁' := mem_convexHull_filter_of_eq_zero _
    (glueHeight_nonneg_of_mem_glued₁_face K₁ A₁ ψ ht₁) hz₁ hz₀
  have hz₂' := mem_convexHull_filter_of_eq_zero' _
    (glueHeight_nonpos_of_mem_glued₂_face K₂ A₂ ψ' ht₂) hz₂ hz₀
  have ht₁' := filter_mem_glued₂_of_mem_glued₁ K₁ K₂ h hA₂ hfull₁ ht₁
    (nonempty_of_mem_convexHull hz₁')
  have ht₂' := (glued₂ K₂ A₂ ψ').down_closed ht₂ (Finset.filter_subset _ _)
    (nonempty_of_mem_convexHull hz₂')
  refine convexHull_mono ?_ ((glued₂ K₂ A₂ ψ').inter_subset_convexHull ht₁' ht₂' ⟨hz₁', hz₂'⟩)
  exact inter_subset_inter (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    (Finset.coe_subset.mpr (Finset.filter_subset _ _))

noncomputable def gluedComplex (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    Geometry.SimplicialComplex ℝ (E × F × ℝ) where
  faces := (glued₁ K₁ A₁ ψ).faces ∪ (glued₂ K₂ A₂ ψ').faces
  isRelLowerSet_faces :=
    (glued₁ K₁ A₁ ψ).isRelLowerSet_faces.union (glued₂ K₂ A₂ ψ').isRelLowerSet_faces
  indep := by
    rintro t (ht | ht)
    · exact (glued₁ K₁ A₁ ψ).indep ht
    · exact (glued₂ K₂ A₂ ψ').indep ht
  inter_subset_convexHull := by
    rintro t₁ t₂ (ht₁ | ht₁) (ht₂ | ht₂)
    · exact (glued₁ K₁ A₁ ψ).inter_subset_convexHull ht₁ ht₂
    · exact convexHull_inter_subset_glued K₁ K₂ h hA₂ hfull₁ ht₁ ht₂
    · intro z hz
      have := convexHull_inter_subset_glued K₁ K₂ h hA₂ hfull₁ ht₂ ht₁ ⟨hz.2, hz.1⟩
      rwa [inter_comm] at this
    · exact (glued₂ K₂ A₂ ψ').inter_subset_convexHull ht₁ ht₂

theorem mem_gluedComplex_faces_iff (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t : Finset (E × F × ℝ)} :
    t ∈ (gluedComplex K₁ K₂ h hA₂ hfull₁).faces ↔
      t ∈ (glued₁ K₁ A₁ ψ).faces ∨ t ∈ (glued₂ K₂ A₂ ψ').faces := Iff.rfl

theorem gluedComplex_space (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    (gluedComplex K₁ K₂ h hA₂ hfull₁).space =
      (glued₁ K₁ A₁ ψ).space ∪ (glued₂ K₂ A₂ ψ').space := by
  change ⋃ t ∈ (glued₁ K₁ A₁ ψ).faces ∪ (glued₂ K₂ A₂ ψ').faces,
    convexHull ℝ (t : Set (E × F × ℝ)) = _
  exact biUnion_union _ _ _

theorem gluedComplex_faces_finite [Finite K₁.faces] [Finite K₂.faces]
    (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    (gluedComplex K₁ K₂ h hA₂ hfull₁).faces.Finite :=
  (glued₁_faces_finite K₁ A₁ ψ).union (glued₂_faces_finite K₂ A₂ ψ')

theorem glued₁_space_inter_glued₂_space (h : IsGlueIso A₁ A₂ ψ ψ') (hA₁ : A₁.faces ⊆ K₁.faces)
    (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    (glued₁ K₁ A₁ ψ).space ∩ (glued₂ K₂ A₂ ψ').space =
      simplicialMap K₁ (glueEmbed₁ A₁ ψ) '' A₁.space := by
  apply Subset.antisymm
  · rintro z ⟨hz₁, hz₂⟩
    obtain ⟨t₁, ht₁, hzt₁⟩ := (glued₁ K₁ A₁ ψ).mem_space_iff.mp hz₁
    have hz₀ : glueHeight E F z = 0 := glueHeight_eq_zero_of_mem K₁ K₂ A₁ A₂ ψ ψ' hz₁ hz₂
    have hz₁' := mem_convexHull_filter_of_eq_zero _
      (glueHeight_nonneg_of_mem_glued₁_face K₁ A₁ ψ ht₁) hzt₁ hz₀
    obtain ⟨s, hs, hst⟩ :=
      exists_face_filter_glued₁ K₁ hfull₁ ht₁ (nonempty_of_mem_convexHull hz₁')
    rw [hst, ← image_convexHull_simplicialMap K₁ _ (hA₁ hs)
      (glueEmbed₁_injective A₁ ψ).injOn] at hz₁'
    obtain ⟨x, hx, rfl⟩ := hz₁'
    exact ⟨x, A₁.convexHull_subset_space hs hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := A₁.mem_space_iff.mp hx
    have hmem := simplicialMap_mem_convexHull_image K₁ (glueEmbed₁ A₁ ψ) (hA₁ hs) hxs
    refine ⟨(glued₁ K₁ A₁ ψ).convexHull_subset_space ⟨s, hA₁ hs, rfl⟩ hmem, ?_⟩
    rw [image_glueEmbed₁_eq h hs] at hmem
    exact (glued₂ K₂ A₂ ψ').convexHull_subset_space ⟨_, hA₂ (h.image₁ s hs), rfl⟩ hmem

omit [DecidableEq E] [DecidableEq F] in
theorem glueSnd_simplicialMap_of_mem (hA₁ : A₁.faces ⊆ K₁.faces) {x : E} (hx : x ∈ A₁.space) :
    glueSnd E F (simplicialMap K₁ (glueEmbed₁ A₁ ψ) x) = simplicialMap A₁ ψ x := by
  obtain ⟨s, hs, hxs⟩ := A₁.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K₁ _ (hA₁ hs) hxs, simplicialMap_eq_of_mem A₁ ψ hs hxs,
    affineMap_apply_sum_smul_comp _ _ (sum_weights hxs)]
  exact Finset.sum_congr rfl fun v _ => rfl

end GlueData

section GlueMap

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [DecidableEq E] [DecidableEq F]

variable (K₁ : Geometry.SimplicialComplex ℝ E) (A₁ : Geometry.SimplicialComplex ℝ E) (ψ : E → F)
  (g₁ : E → X) (g₂ : F → X)

open Classical in
noncomputable def gluedMap (z : E × F × ℝ) : X :=
  if z ∈ (glued₁ K₁ A₁ ψ).space then g₁ (glueFst E F z) else g₂ (glueSnd E F z)

omit [TopologicalSpace X] in
theorem gluedMap_of_mem {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    gluedMap K₁ A₁ ψ g₁ g₂ z = g₁ (glueFst E F z) := by
  rw [gluedMap, if_pos hz]

omit [TopologicalSpace X] in
theorem gluedMap_of_notMem {z : E × F × ℝ} (hz : z ∉ (glued₁ K₁ A₁ ψ).space) :
    gluedMap K₁ A₁ ψ g₁ g₂ z = g₂ (glueSnd E F z) := by
  rw [gluedMap, if_neg hz]

variable {K₁ A₁ ψ g₁ g₂}

theorem PLPieceIn.exists_glue_of_full [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₂ : Geometry.SimplicialComplex ℝ F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hfull₁ : ∀ s ∈ T₁.complex.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      T.complex = gluedComplex T₁.complex T₂.complex h hA₂ hfull₁ ∧
        T.map = gluedMap T₁.complex A₁ ψ T₁.map T₂.map := by
  have hfin₁ := T₁.finite_faces.to_subtype
  have hfin₂ := T₂.finite_faces.to_subtype
  have hfinL₁ := (glued₁_faces_finite T₁.complex A₁ ψ).to_subtype
  have hfinL₂ := (glued₂_faces_finite T₂.complex A₂ ψ').to_subtype
  have hA₁sub : A₁.space ⊆ T₁.complex.space := space_mono_of_faces_subset hA₁
  have hι₁mem : ∀ x ∈ T₁.complex.space,
      simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) x ∈ (glued₁ T₁.complex A₁ ψ).space :=
    fun x hx => simplicialMap_mem_glued₁ _ _ _ hx
  have hι₂mem : ∀ y ∈ T₂.complex.space,
      simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') y ∈ (glued₂ T₂.complex A₂ ψ').space :=
    fun y hy => simplicialMap_mem_glued₂ _ _ _ hy
  have hπ₁ : ∀ x ∈ T₁.complex.space,
      glueFst E F (simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) x) = x :=
    fun x hx => glueFst_simplicialMap _ _ _ hx
  have hπ₂ : ∀ y ∈ T₂.complex.space,
      glueSnd E F (simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') y) = y :=
    fun y hy => glueSnd_simplicialMap _ _ _ hy
  have hι₁π : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space,
      simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) (glueFst E F z) = z :=
    fun z hz => simplicialMap_glueFst _ _ _ hz
  have hι₂π : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space,
      simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') (glueSnd E F z) = z :=
    fun z hz => simplicialMap_glueSnd _ _ _ hz
  have hπ₁mem : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space, glueFst E F z ∈ T₁.complex.space :=
    fun z hz => glueFst_mem_of_mem_glued₁ _ _ _ hz
  have hπ₂mem : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space, glueSnd E F z ∈ T₂.complex.space :=
    fun z hz => glueSnd_mem_of_mem_glued₂ _ _ _ hz
  have hinter := glued₁_space_inter_glued₂_space T₁.complex T₂.complex h hA₁ hA₂ hfull₁
  have hLspace := gluedComplex_space T₁.complex T₂.complex h hA₂ hfull₁
  have hg₁ : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = T₁.map (glueFst E F z) :=
    fun z hz => gluedMap_of_mem _ _ _ _ _ hz
  have hg₂ : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = T₂.map (glueSnd E F z) := by
    intro z hz
    rcases Classical.em (z ∈ (glued₁ T₁.complex A₁ ψ).space) with hz₁ | hz₁
    · rw [gluedMap_of_mem _ _ _ _ _ hz₁]
      have hz' : z ∈ (glued₁ T₁.complex A₁ ψ).space ∩ (glued₂ T₂.complex A₂ ψ').space :=
        ⟨hz₁, hz⟩
      rw [hinter] at hz'
      obtain ⟨x, hx, rfl⟩ := hz'
      rw [hπ₁ x (hA₁sub hx), glueSnd_simplicialMap_of_mem T₁.complex hA₁ hx, hcompat x hx]
    · exact gluedMap_of_notMem _ _ _ _ _ hz₁
  have hmaps : MapsTo (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (Y₁ ∪ Y₂) := by
    intro z hz
    rw [hLspace] at hz
    rcases Classical.em (z ∈ (glued₁ T₁.complex A₁ ψ).space) with hz₁ | hz₁
    · rw [hg₁ z hz₁]
      exact Or.inl (T₁.bijOn.mapsTo (hπ₁mem z hz₁))
    · have hz₂ : z ∈ (glued₂ T₂.complex A₂ ψ').space := hz.resolve_left hz₁
      rw [hg₂ z hz₂]
      exact Or.inr (T₂.bijOn.mapsTo (hπ₂mem z hz₂))
  have hsurj : SurjOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (Y₁ ∪ Y₂) := by
    rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := T₁.bijOn.surjOn hy
      refine ⟨simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) x, ?_, ?_⟩
      · rw [hLspace]
        exact Or.inl (hι₁mem x hx)
      · rw [hg₁ _ (hι₁mem x hx), hπ₁ x hx]
    · obtain ⟨x, hx, rfl⟩ := T₂.bijOn.surjOn hy
      refine ⟨simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') x, ?_, ?_⟩
      · rw [hLspace]
        exact Or.inr (hι₂mem x hx)
      · rw [hg₂ _ (hι₂mem x hx), hπ₂ x hx]
  have h11 : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space, ∀ z' ∈ (glued₁ T₁.complex A₁ ψ).space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = gluedMap T₁.complex A₁ ψ T₁.map T₂.map z' →
      z = z' := by
    intro z hz z' hz' hzz'
    rw [hg₁ z hz, hg₁ z' hz'] at hzz'
    rw [← hι₁π z hz, ← hι₁π z' hz', T₁.bijOn.injOn (hπ₁mem z hz) (hπ₁mem z' hz') hzz']
  have h22 : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space, ∀ z' ∈ (glued₂ T₂.complex A₂ ψ').space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = gluedMap T₁.complex A₁ ψ T₁.map T₂.map z' →
      z = z' := by
    intro z hz z' hz' hzz'
    rw [hg₂ z hz, hg₂ z' hz'] at hzz'
    rw [← hι₂π z hz, ← hι₂π z' hz', T₂.bijOn.injOn (hπ₂mem z hz) (hπ₂mem z' hz') hzz']
  have h12 : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space, ∀ z' ∈ (glued₂ T₂.complex A₂ ψ').space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = gluedMap T₁.complex A₁ ψ T₁.map T₂.map z' →
      z ∈ (glued₂ T₂.complex A₂ ψ').space := by
    intro z hz z' hz' hzz'
    have hy : gluedMap T₁.complex A₁ ψ T₁.map T₂.map z ∈ Y₁ ∩ Y₂ := by
      refine ⟨?_, ?_⟩
      · rw [hg₁ z hz]
        exact T₁.bijOn.mapsTo (hπ₁mem z hz)
      · rw [hzz', hg₂ z' hz']
        exact T₂.bijOn.mapsTo (hπ₂mem z' hz')
    rw [hoverlap] at hy
    obtain ⟨x, hx, hxz⟩ := hy
    rw [hg₁ z hz] at hxz
    have hxeq : x = glueFst E F z := T₁.bijOn.injOn (hA₁sub hx) (hπ₁mem z hz) hxz
    have hz' : z ∈ simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) '' A₁.space := by
      refine ⟨x, hx, ?_⟩
      rw [hxeq]
      exact hι₁π z hz
    rw [← hinter] at hz'
    exact hz'.2
  have hinj : InjOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
    intro z hz z' hz' hzz'
    rw [hLspace] at hz hz'
    rcases Classical.em (z ∈ (glued₂ T₂.complex A₂ ψ').space) with hz₂ | hz₂ <;>
      rcases Classical.em (z' ∈ (glued₂ T₂.complex A₂ ψ').space) with hz₂' | hz₂'
    · exact h22 z hz₂ z' hz₂' hzz'
    · exact absurd (h12 z' (hz'.resolve_right hz₂') z hz₂ hzz'.symm) hz₂'
    · exact absurd (h12 z (hz.resolve_right hz₂) z' hz₂' hzz') hz₂
    · exact h11 z (hz.resolve_right hz₂) z' (hz'.resolve_right hz₂') hzz'
  have hbij : BijOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (Y₁ ∪ Y₂) :=
    ⟨hmaps, hinj, hsurj⟩
  have hpoly₁ : IsPolyhedron (glued₁ T₁.complex A₁ ψ).space :=
    PiecewiseLinear.isPolyhedron_space (glued₁ T₁.complex A₁ ψ)
  have hpoly₂ : IsPolyhedron (glued₂ T₂.complex A₂ ψ').space :=
    PiecewiseLinear.isPolyhedron_space (glued₂ T₂.complex A₂ ψ')
  have hclosed₁ : IsClosed (glued₁ T₁.complex A₁ ψ).space := hpoly₁.isClosed
  have hclosed₂ : IsClosed (glued₂ T₂.complex A₂ ψ').space := hpoly₂.isClosed
  have hcont : ContinuousOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
    rw [hLspace]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed₁ hclosed₂
    · exact (T₁.continuousOn.comp continuous_glueFst.continuousOn hπ₁mem).congr hg₁
    · exact (T₂.continuousOn.comp continuous_glueSnd.continuousOn hπ₂mem).congr hg₂
  have hπ₁pl : IsPiecewiseAffineOn (glueFst E F) (glued₁ T₁.complex A₁ ψ).space :=
    (isPiecewiseAffineOn_of_affine (glueFst E F) isOpen_univ).mono_of_isPolyhedron hpoly₁
      (subset_univ _)
  have hπ₂pl : IsPiecewiseAffineOn (glueSnd E F) (glued₂ T₂.complex A₂ ψ').space :=
    (isPiecewiseAffineOn_of_affine (glueSnd E F) isOpen_univ).mono_of_isPolyhedron hpoly₂
      (subset_univ _)
  have hchart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
      IsPiecewiseAffineOn (e ∘ gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        ((gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∩
          gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source) := by
    intro e he
    rw [hLspace, union_inter_distrib_right]
    have hD₁ : IsPiecewiseAffineOn (e ∘ gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        ((glued₁ T₁.complex A₁ ψ).space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source) := by
      have h1 := (T₁.isPiecewiseAffineOn_chart e he).comp hπ₁pl
      have heq : (glued₁ T₁.complex A₁ ψ).space ∩
          glueFst E F ⁻¹' (T₁.complex.space ∩ T₁.map ⁻¹' e.source) =
          (glued₁ T₁.complex A₁ ψ).space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source := by
        ext z
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hz, -, hz'⟩
          refine ⟨hz, ?_⟩
          rw [hg₁ z hz]
          exact hz'
        · rintro ⟨hz, hz'⟩
          refine ⟨hz, hπ₁mem z hz, ?_⟩
          rw [← hg₁ z hz]
          exact hz'
      rw [heq] at h1
      refine h1.congr fun z hz => ?_
      change e (gluedMap T₁.complex A₁ ψ T₁.map T₂.map z) = e (T₁.map (glueFst E F z))
      rw [hg₁ z hz.1]
    have hD₂ : IsPiecewiseAffineOn (e ∘ gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        ((glued₂ T₂.complex A₂ ψ').space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source) :=
            by
      have h1 := (T₂.isPiecewiseAffineOn_chart e he).comp hπ₂pl
      have heq : (glued₂ T₂.complex A₂ ψ').space ∩
          glueSnd E F ⁻¹' (T₂.complex.space ∩ T₂.map ⁻¹' e.source) =
          (glued₂ T₂.complex A₂ ψ').space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source :=
              by
        ext z
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hz, -, hz'⟩
          refine ⟨hz, ?_⟩
          rw [hg₂ z hz]
          exact hz'
        · rintro ⟨hz, hz'⟩
          refine ⟨hz, hπ₂mem z hz, ?_⟩
          rw [← hg₂ z hz]
          exact hz'
      rw [heq] at h1
      refine h1.congr fun z hz => ?_
      change e (gluedMap T₁.complex A₁ ψ T₁.map T₂.map z) = e (T₂.map (glueSnd E F z))
      rw [hg₂ z hz.1]
    refine hD₁.union_of_open hD₂ ?_ ?_
    · intro z hz hz'
      refine ⟨(glued₂ T₂.complex A₂ ψ').spaceᶜ, hclosed₂.isOpen_compl,
        fun hz₂ => hz' ⟨hz₂, hz.2⟩, ?_⟩
      rintro w ⟨hw | hw, hw'⟩
      · exact hw
      · exact absurd hw.1 hw'
    · intro z hz hz'
      refine ⟨(glued₁ T₁.complex A₁ ψ).spaceᶜ, hclosed₁.isOpen_compl,
        fun hz₁ => hz' ⟨hz₁, hz.2⟩, ?_⟩
      rintro w ⟨hw | hw, hw'⟩
      · exact absurd hw.1 hw'
      · exact hw
  have hsymm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
      IsPiecewiseAffineOn (Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' (Y₁ ∪ Y₂)) := by
    intro e he
    rw [preimage_union, inter_union_distrib_left]
    have hW₁ : IsPiecewiseAffineOn (Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' Y₁) := by
      have h1 := (isPiecewiseAffineOn_simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)).comp
        (T₁.isPiecewiseAffineOn_chart_symm e he)
      have hsub : e.target ∩ e.symm ⁻¹' Y₁ ⊆
          (Function.invFunOn T₁.map T₁.complex.space ∘ e.symm) ⁻¹' T₁.complex.space :=
        fun y hy => T₁.bijOn.surjOn.mapsTo_invFunOn hy.2
      rw [inter_eq_left.mpr hsub] at h1
      refine h1.congr fun y hy => ?_
      change Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (e.symm y) =
        simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)
          (Function.invFunOn T₁.map T₁.complex.space (e.symm y))
      have hx₁ : Function.invFunOn T₁.map T₁.complex.space (e.symm y) ∈ T₁.complex.space :=
        T₁.bijOn.surjOn.mapsTo_invFunOn hy.2
      have hx₁' : T₁.map (Function.invFunOn T₁.map T₁.complex.space (e.symm y)) = e.symm y :=
        T₁.bijOn.invOn_invFunOn.2 hy.2
      have hmem : simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)
          (Function.invFunOn T₁.map T₁.complex.space (e.symm y)) ∈
          (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
        rw [hLspace]
        exact Or.inl (hι₁mem _ hx₁)
      have hgι : gluedMap T₁.complex A₁ ψ T₁.map T₂.map (simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)
          (Function.invFunOn T₁.map T₁.complex.space (e.symm y))) = e.symm y := by
        rw [hg₁ _ (hι₁mem _ hx₁), hπ₁ _ hx₁, hx₁']
      have hz := Function.invFunOn_pos ⟨_, hmem, hgι⟩
      exact hinj hz.1 hmem (hz.2.trans hgι.symm)
    have hW₂ : IsPiecewiseAffineOn (Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' Y₂) := by
      have h1 := (isPiecewiseAffineOn_simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')).comp
        (T₂.isPiecewiseAffineOn_chart_symm e he)
      have hsub : e.target ∩ e.symm ⁻¹' Y₂ ⊆
          (Function.invFunOn T₂.map T₂.complex.space ∘ e.symm) ⁻¹' T₂.complex.space :=
        fun y hy => T₂.bijOn.surjOn.mapsTo_invFunOn hy.2
      rw [inter_eq_left.mpr hsub] at h1
      refine h1.congr fun y hy => ?_
      change Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (e.symm y) =
        simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')
          (Function.invFunOn T₂.map T₂.complex.space (e.symm y))
      have hx₂ : Function.invFunOn T₂.map T₂.complex.space (e.symm y) ∈ T₂.complex.space :=
        T₂.bijOn.surjOn.mapsTo_invFunOn hy.2
      have hx₂' : T₂.map (Function.invFunOn T₂.map T₂.complex.space (e.symm y)) = e.symm y :=
        T₂.bijOn.invOn_invFunOn.2 hy.2
      have hmem : simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')
          (Function.invFunOn T₂.map T₂.complex.space (e.symm y)) ∈
          (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
        rw [hLspace]
        exact Or.inr (hι₂mem _ hx₂)
      have hgι : gluedMap T₁.complex A₁ ψ T₁.map T₂.map (simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')
          (Function.invFunOn T₂.map T₂.complex.space (e.symm y))) = e.symm y := by
        rw [hg₂ _ (hι₂mem _ hx₂), hπ₂ _ hx₂, hx₂']
      have hz := Function.invFunOn_pos ⟨_, hmem, hgι⟩
      exact hinj hz.1 hmem (hz.2.trans hgι.symm)
    refine hW₁.union_of_open hW₂ ?_ ?_
    · intro y hy hy'
      refine ⟨e.target ∩ e.symm ⁻¹' Y₂ᶜ, e.continuousOn_symm.isOpen_inter_preimage e.open_target
        T₂.isCompact.isClosed.isOpen_compl, ⟨hy.1, fun h2 => hy' ⟨hy.1, h2⟩⟩, ?_⟩
      rintro w ⟨hw | hw, -, hw'⟩
      · exact hw
      · exact absurd hw.2 hw'
    · intro y hy hy'
      refine ⟨e.target ∩ e.symm ⁻¹' Y₁ᶜ, e.continuousOn_symm.isOpen_inter_preimage e.open_target
        T₁.isCompact.isClosed.isOpen_compl, ⟨hy.1, fun h1 => hy' ⟨hy.1, h1⟩⟩, ?_⟩
      rintro w ⟨hw | hw, -, hw'⟩
      · exact absurd hw.2 hw'
      · exact hw
  exact ⟨⟨gluedComplex T₁.complex T₂.complex h hA₂ hfull₁,
    gluedComplex_faces_finite T₁.complex T₂.complex h hA₂ hfull₁,
    gluedMap T₁.complex A₁ ψ T₁.map T₂.map, hbij, hcont, hchart, hsymm⟩, rfl, rfl⟩

theorem PLPieceIn.glue_of_full [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₂ : Geometry.SimplicialComplex ℝ F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hfull₁ : ∀ s ∈ T₁.complex.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space) :
    Nonempty (PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂)) := by
  obtain ⟨T, -, -⟩ := T₁.exists_glue_of_full T₂ h hA₁ hA₂ hfull₁ hcompat hoverlap
  exact ⟨T⟩

end GlueMap

theorem mem_faces_of_mem_relDerived_of_forall_singleton_mem {K L L' : Geometry.SimplicialComplex ℝ
    E}
    {c : Finset E → E} (hL : L.faces ⊆ K.faces) (hL' : IsSubdivision L' L)
    (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s) [DecidableEq E] {f : Finset E}
    (hf : f ∈ (relDerived hL hL' hc).faces) (hv : ∀ v ∈ f, {v} ∈ L'.faces) : f ∈ L'.faces := by
  obtain ⟨τ, d, hrel, rfl⟩ := (mem_relDerived_faces_iff hL hL' hc).mp hf
  have hd : d = ∅ := by
    by_contra hne
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcs : c s ∈ L'.space :=
      L'.convexHull_subset_space
        (hv (c s) (Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)))
        (subset_convexHull ℝ _ (by simp))
    rw [hL'.space_eq] at hcs
    exact c_notMem_space hL hc (hrel.flag.mem_faces hs) (hrel.notMem s hs) hcs
  subst hd
  rw [Finset.image_empty, Finset.union_empty]
  rcases hrel.base with h0 | h0
  · rcases hrel.nonempty with hne | hne
    · exact absurd h0 hne.ne_empty
    · exact absurd hne Finset.not_nonempty_empty
  · exact h0

theorem PLPieceIn.glue {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space) :
    Nonempty (PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂)) := by
  have hfin₁ := T₁.finite_faces.to_subtype
  have hfinA₁ := (T₁.finite_faces.subset hA₁).to_subtype
  have hc := centroid_mem_openSimplex_of_mem_faces T₁.complex
  let T₁' := T₁.subdivide (relDerived hA₁ (IsSubdivision.refl A₁) hc)
    (relDerived_isSubdivision hA₁ (IsSubdivision.refl A₁) hc)
    (relDerived_faces_finite hA₁ (IsSubdivision.refl A₁) hc)
  exact T₁'.glue_of_full T₂ h (faces_subset_relDerived hA₁ (IsSubdivision.refl A₁) hc) hA₂
    (fun s hs hv => mem_faces_of_mem_relDerived_of_forall_singleton_mem hA₁
      (IsSubdivision.refl A₁) hc hs hv) hcompat hoverlap

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Gluing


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


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.RegularNeighborhood ====
section Mod_RegularNeighborhood
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def regularNeighborhoodFaces (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Set (Finset E) :=
  {t ∈ K.faces | ∃ u ∈ K.faces, t ⊆ u ∧ (convexHull ℝ (u : Set E) ∩ A).Nonempty}

def regularNeighborhoodIn (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := regularNeighborhoodFaces K A
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
  isRelLowerSet_faces := by
    rintro t ⟨ht, u, hu, htu, hA⟩
    exact ⟨K.nonempty_of_mem_faces ht, fun t' ht't ht' =>
      ⟨K.down_closed ht ht't ht', u, hu, ht't.trans htu, hA⟩⟩

theorem mem_regularNeighborhoodIn_faces_iff (K : Geometry.SimplicialComplex ℝ E) (A : Set E)
    {t : Finset E} : t ∈ (regularNeighborhoodIn K A).faces ↔
      t ∈ K.faces ∧ ∃ u ∈ K.faces, t ⊆ u ∧ (convexHull ℝ (u : Set E) ∩ A).Nonempty :=
  Iff.rfl

theorem regularNeighborhoodIn_le (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    regularNeighborhoodIn K A ≤ K :=
  fun _ ht => ht.1

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : Set E) :
    Finite (regularNeighborhoodIn K A).faces :=
  ((Set.toFinite K.faces).subset fun _ ht => ht.1).to_subtype

theorem space_regularNeighborhoodIn_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    (regularNeighborhoodIn K A).space ⊆ K.space := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := (regularNeighborhoodIn K A).mem_space_iff.mp hx
  exact K.convexHull_subset_space ht.1 hxt

theorem closedStar_subset_regularNeighborhoodIn (K : Geometry.SimplicialComplex ℝ E) (A : Set E)
    {x : E} (hx : x ∈ A) : closedStar K x ⊆ (regularNeighborhoodIn K A).space := by
  intro y hy
  unfold closedStar at hy
  rw [mem_iUnion₂] at hy
  obtain ⟨s, ⟨hs, hxs⟩, hys⟩ := hy
  exact (regularNeighborhoodIn K A).convexHull_subset_space
    ⟨hs, s, hs, Finset.Subset.refl s, ⟨x, hxs, hx⟩⟩ hys

theorem regularNeighborhoodIn_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (A : Set E) {x : E} (hx : x ∈ A) :
    (regularNeighborhoodIn K A).space ∈ 𝓝[K.space] x :=
  Filter.mem_of_superset (closedStar_mem_nhdsWithin K x)
    (closedStar_subset_regularNeighborhoodIn K A hx)

variable [DecidableEq E]

noncomputable def secondDerived (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E :=
  barycentricSubdivision (barycentricSubdivision K)

theorem secondDerived_isSubdivision (K : Geometry.SimplicialComplex ℝ E) :
    IsSubdivision (secondDerived K) K :=
  (barycentricSubdivision_isSubdivision _).trans (barycentricSubdivision_isSubdivision K)

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (secondDerived K).faces :=
  inferInstanceAs (Finite (barycentricSubdivision (barycentricSubdivision K)).faces)

noncomputable def regularNeighborhood (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Geometry.SimplicialComplex ℝ E :=
  regularNeighborhoodIn (secondDerived K) A

theorem regularNeighborhood_le (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    regularNeighborhood K A ≤ secondDerived K :=
  regularNeighborhoodIn_le _ _

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : Set E) :
    Finite (regularNeighborhood K A).faces :=
  inferInstanceAs (Finite (regularNeighborhoodIn (secondDerived K) A).faces)

theorem space_regularNeighborhood_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    (regularNeighborhood K A).space ⊆ K.space :=
  (space_regularNeighborhoodIn_subset _ _).trans (secondDerived_isSubdivision K).space_eq.subset

theorem regularNeighborhood_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (A : Set E) {x : E} (hx : x ∈ A) : (regularNeighborhood K A).space ∈ 𝓝[K.space] x := by
  rw [← (secondDerived_isSubdivision K).space_eq]
  exact regularNeighborhoodIn_mem_nhdsWithin (secondDerived K) A hx

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RegularNeighborhood


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex ====
section Mod_Subcomplex
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Restrict

variable (K : Geometry.SimplicialComplex ℝ E) (Q : Set E)

def restrict : Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Q}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsQ⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht => ⟨K.down_closed hs hts ht,
      (convexHull_mono (Finset.coe_subset.mpr hts)).trans hsQ⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_restrict_faces_iff {s : Finset E} :
    s ∈ (restrict K Q).faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q := Iff.rfl

theorem restrict_faces_subset : (restrict K Q).faces ⊆ K.faces := fun _ hs => hs.1

theorem restrict_faces_finite [Finite K.faces] : (restrict K Q).faces.Finite :=
  (Set.toFinite K.faces).subset (restrict_faces_subset K Q)

theorem restrict_space_subset : (restrict K Q).space ⊆ Q := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict K Q).mem_space_iff.mp hx
  exact hs.2 hxs

theorem restrict_space_of_eq_biUnion
    (h : Q = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Q}, convexHull ℝ (s : Set E)) :
    (restrict K Q).space = Q :=
  h.symm

theorem restrict_restrict (R : Set E) : restrict (restrict K Q) R = restrict K (Q ∩ R) := by
  ext s
  change ((s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q) ∧
    convexHull ℝ (s : Set E) ⊆ R) ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q ∩ R
  rw [subset_inter_iff]
  tauto

variable {K Q}

theorem restrict_space_mono {R : Set E} (hQR : Q ⊆ R) :
    (restrict K Q).space ⊆ (restrict K R).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict K Q).mem_space_iff.mp hx
  exact (restrict K R).convexHull_subset_space ⟨hs.1, hs.2.trans hQR⟩ hxs

theorem restrict_convexHull_space {s : Finset E} (hs : s ∈ K.faces) :
    (restrict K (convexHull ℝ (s : Set E))).space = convexHull ℝ (s : Set E) :=
  Subset.antisymm (restrict_space_subset _ _)
    ((restrict K _).convexHull_subset_space ⟨hs, subset_rfl⟩)

theorem restrict_union_space {P : Set E} (hP : (restrict K P).space = P)
    (hQ : (restrict K Q).space = Q) : (restrict K (P ∪ Q)).space = P ∪ Q := by
  refine Subset.antisymm (restrict_space_subset _ _) (union_subset ?_ ?_)
  · exact hP.symm.subset.trans (restrict_space_mono subset_union_left)
  · exact hQ.symm.subset.trans (restrict_space_mono subset_union_right)

theorem restrict_isSubdivision (L : Geometry.SimplicialComplex ℝ E)
    (hL : ∀ t ∈ L.faces, convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E)) :
    IsSubdivision (restrict K L.space) L := by
  refine ⟨Subset.antisymm (restrict_space_subset K L.space) fun x hx => ?_, ?_⟩
  · obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hx
    rw [hL t ht] at hxt
    obtain ⟨s, ⟨hs, hst⟩, hxs⟩ := mem_iUnion₂.mp hxt
    exact (restrict K L.space).convexHull_subset_space
      ⟨hs, hst.trans (L.convexHull_subset_space ht)⟩ hxs
  · rintro s ⟨hs, hsL⟩
    have hx : s.centroid ℝ id ∈ openSimplex s := centroid_mem_openSimplex (K.nonempty_of_mem_faces
        hs)
    have hxL : s.centroid ℝ id ∈ L.space := hsL (openSimplex_subset_convexHull s hx)
    obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
    rw [hL t ht] at hxt
    obtain ⟨s', ⟨hs', hs't⟩, hxs'⟩ := mem_iUnion₂.mp hxt
    refine ⟨t, ht, (convexHull_mono ?_).trans hs't⟩
    exact Finset.coe_subset.mpr (face_subset_of_mem_openSimplex_of_mem_convexHull K hs hs' hx hxs')

theorem exists_isSubdivision_restrict_space [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {Q : Set E} (hQ : IsPolyhedron Q)
    (hQK : Q ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      (restrict K' Q).space = Q := by
  obtain ⟨K', hK', hfin, hQ'⟩ :=
    exists_isSubdivision_subcomplexes K (fun _ : Unit => Q) (fun _ => hQ) fun _ => hQK
  exact ⟨K', hK', hfin, restrict_space_of_eq_biUnion K' Q (hQ' ())⟩

theorem exists_isSubdivision_restrict_isSubdivision [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hLK : L.space ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      IsSubdivision (restrict K' L.space) L := by
  obtain ⟨K', hK', hfin, hQ'⟩ := exists_isSubdivision_subcomplexes K
    (fun t : L.faces => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => isPolyhedron_convexHull_of_affineIndependent _ (L.indep t.2))
    fun t => (L.convexHull_subset_space t.2).trans hLK
  exact ⟨K', hK', hfin, restrict_isSubdivision L fun t ht => hQ' ⟨t, ht⟩⟩

theorem IsSubdivision.restrict {R : Geometry.SimplicialComplex ℝ E}
    (hR : IsSubdivision R K) (L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces) :
    IsSubdivision (restrict R L.space) L :=
  restrict_isSubdivision L fun _ ht => hR.convexHull_eq_biUnion (hLK ht)

theorem exists_isSubdivision_subcomplexes_closedStars_subset_cover [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J : Type*} [Finite J] (Q : J → Set E) (hQ : ∀ j, IsPolyhedron (Q j))
    (hQK : ∀ j, Q j ⊆ K.space) {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (((↑) : K.space → E) ⁻¹' U i)) (hcover : K.space ⊆ ⋃ i, U i) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      (∀ j, (restrict R (Q j)).space = Q j) ∧
      ∀ s ∈ R.faces, ∃ i, (⋃ v ∈ s, closedStar R v) ⊆ U i := by
  obtain ⟨K₀, hK₀, hfinite₀, hQ₀⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  have : Finite K₀.faces := hfinite₀.to_subtype
  have hU₀ : ∀ i, IsOpen (((↑) : K₀.space → E) ⁻¹' U i) := by
    rw [hK₀.space_eq]
    exact hU
  have hcover₀ : K₀.space ⊆ ⋃ i, U i := by rwa [hK₀.space_eq]
  obtain ⟨R, hR, hfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K₀ U hU₀ hcover₀
  refine ⟨R, hR.trans hK₀, hfinite, fun j => ?_, hstars⟩
  have hsub := hR.restrict (restrict K₀ (Q j)) (restrict_faces_subset K₀ (Q j))
  rw [restrict_space_of_eq_biUnion K₀ (Q j) (hQ₀ j)] at hsub
  exact hsub.space_eq.trans (restrict_space_of_eq_biUnion K₀ (Q j) (hQ₀ j))

end Restrict

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Subcomplex


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionTransport ====
section Mod_SubdivisionTransport
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Inverse

variable [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
  (hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image φ} → F))
  (hinj : InjOn (simplicialMap K φ) K.space)

theorem exists_isGlueIso_simplicialImage :
    ∃ φ' : F → E, IsGlueIso K (simplicialImage K φ hind hinj) φ φ' := by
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
  refine ⟨Function.invFunOn φ V, fun σ hσ => ⟨σ, hσ, rfl⟩, ?_, hψφ, ?_⟩
  · rintro t ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    have : σ.image (Function.invFunOn φ V ∘ φ) = σ.image id :=
      Finset.image_congr fun v hv => hψφ σ hσ v hv
    rw [this, Finset.image_id]
    exact hσ
  · rintro t ⟨σ, hσ, rfl⟩ u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [hψφ σ hσ v hv]

end Inverse

section Transport

variable [DecidableEq E] [DecidableEq F] {A : Geometry.SimplicialComplex ℝ E}
  {B : Geometry.SimplicialComplex ℝ F} {φ : E → F} {φ' : F → E}

theorem IsGlueIso.simplicialMap_simplicialMap_left (h : IsGlueIso A B φ φ') {x : E}
    (hx : x ∈ A.space) : simplicialMap B φ' (simplicialMap A φ x) = x :=
  simplicialMap_simplicialMap A B φ φ' h.image₁ h.left hx

theorem IsGlueIso.simplicialMap_simplicialMap_right (h : IsGlueIso A B φ φ') {y : F}
    (hy : y ∈ B.space) : simplicialMap A φ (simplicialMap B φ' y) = y :=
  simplicialMap_simplicialMap B A φ' φ h.image₂ h.right hy

theorem IsGlueIso.mapsTo_left (h : IsGlueIso A B φ φ') :
    MapsTo (simplicialMap A φ) A.space B.space :=
  simplicialMap_mapsTo A B φ h.image₁

theorem IsGlueIso.mapsTo_right (h : IsGlueIso A B φ φ') :
    MapsTo (simplicialMap B φ') B.space A.space :=
  simplicialMap_mapsTo B A φ' h.image₂

theorem IsGlueIso.bijOn_left (h : IsGlueIso A B φ φ') :
    BijOn (simplicialMap A φ) A.space B.space :=
  InvOn.bijOn ⟨fun _ hx => h.simplicialMap_simplicialMap_left hx,
    fun _ hy => h.simplicialMap_simplicialMap_right hy⟩ h.mapsTo_left h.mapsTo_right

theorem IsGlueIso.bijOn_right (h : IsGlueIso A B φ φ') :
    BijOn (simplicialMap B φ') B.space A.space :=
  InvOn.bijOn ⟨fun _ hy => h.simplicialMap_simplicialMap_right hy,
    fun _ hx => h.simplicialMap_simplicialMap_left hx⟩ h.mapsTo_right h.mapsTo_left

theorem IsGlueIso.image_left (h : IsGlueIso A B φ φ') :
    simplicialMap A φ '' A.space = B.space :=
  h.bijOn_left.image_eq

theorem IsGlueIso.image_right (h : IsGlueIso A B φ φ') :
    simplicialMap B φ' '' B.space = A.space :=
  h.bijOn_right.image_eq

theorem IsGlueIso.injOn_right (h : IsGlueIso A B φ φ') : InjOn (simplicialMap B φ') B.space :=
  h.bijOn_right.injOn

theorem IsGlueIso.trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [DecidableEq G]
    {C : Geometry.SimplicialComplex ℝ G} {ψ : F → G} {ψ' : G → F}
    (h : IsGlueIso A B φ φ') (h' : IsGlueIso B C ψ ψ') :
    IsGlueIso A C (ψ ∘ φ) (φ' ∘ ψ') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← Finset.image_image]
    exact h'.image₁ _ (h.image₁ s hs)
  · intro s hs
    rw [← Finset.image_image]
    exact h.image₂ _ (h'.image₂ s hs)
  · intro s hs v hv
    simp only [Function.comp_apply]
    rw [h'.left _ (h.image₁ s hs) (φ v) (Finset.mem_image_of_mem φ hv), h.left s hs v hv]
  · intro s hs v hv
    simp only [Function.comp_apply]
    rw [h.right _ (h'.image₂ s hs) (ψ' v) (Finset.mem_image_of_mem ψ' hv), h'.right s hs v hv]

theorem IsGlueIso.simplicialMap_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : IsGlueIso A B φ φ') (ψ : F → G) {x : E} (hx : x ∈ A.space) :
    simplicialMap B ψ (simplicialMap A φ x) = simplicialMap A (ψ ∘ φ) x := by
  obtain ⟨s, hs, hxs⟩ := A.mem_space_iff.mp hx
  have hinj : ∀ v ∈ s, ∀ w ∈ s, φ v = φ w → v = w := by
    intro v hv w hw hvw
    rw [← h.left s hs v hv, ← h.left s hs w hw, hvw]
  let μ : F → ℝ := weights s x ∘ φ'
  have hμ (v : E) (hv : v ∈ s) : μ (φ v) = weights s x v :=
    congrArg (weights s x) (h.left s hs v hv)
  have hsum : ∑ v ∈ s.image φ, μ v = 1 := by
    rw [Finset.sum_image hinj]
    exact (Finset.sum_congr rfl fun v hv => hμ v hv).trans (sum_weights hxs)
  have hvec : ∑ v ∈ s.image φ, μ v • v = simplicialMap A φ x := by
    rw [Finset.sum_image hinj, simplicialMap_eq_of_mem A φ hs hxs]
    exact Finset.sum_congr rfl fun v hv => by rw [hμ v hv]
  have hmem := simplicialMap_mem_convexHull_image A φ hs hxs
  rw [simplicialMap_eq_of_mem B ψ (h.image₁ s hs) hmem,
    simplicialMap_eq_of_mem A (ψ ∘ φ) hs hxs, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun v hv => by
    rw [weights_eq (B.indep (h.image₁ s hs)) hmem hsum hvec _ (Finset.mem_image_of_mem φ hv), hμ v
        hv]
    rfl

theorem IsGlueIso.faces_eq_simplicialImageFaces (h : IsGlueIso A B φ φ') :
    B.faces = simplicialImageFaces A φ := by
  ext t
  constructor
  · intro ht
    refine ⟨t.image φ', h.image₂ t ht, ?_⟩
    rw [Finset.image_image]
    have heq : t.image (φ ∘ φ') = t.image id :=
      Finset.image_congr fun v hv => h.right t ht v hv
    rw [heq, Finset.image_id]
  · rintro ⟨s, hs, rfl⟩
    exact h.image₁ s hs

theorem IsGlueIso.exists_subcomplex (h : IsGlueIso A B φ φ')
    (C : Geometry.SimplicialComplex ℝ E) (hC : C.faces ⊆ A.faces) :
    ∃ D : Geometry.SimplicialComplex ℝ F, D.faces ⊆ B.faces ∧ IsGlueIso C D φ φ' := by
  have hCB : simplicialImageFaces C φ ⊆ B.faces := by
    rintro t ⟨s, hs, rfl⟩
    exact h.image₁ s (hC hs)
  let D : Geometry.SimplicialComplex ℝ F :=
    { faces := simplicialImageFaces C φ
      isRelLowerSet_faces := simplicialImageFaces_isRelLowerSet C φ
      indep := fun hs => B.indep (hCB hs)
      inter_subset_convexHull := fun hs ht => B.inter_subset_convexHull (hCB hs) (hCB ht) }
  refine ⟨D, hCB, fun s hs => ⟨s, hs, rfl⟩, ?_,
    fun s hs v hv => h.left s (hC hs) v hv, fun s hs v hv => h.right s (hCB hs) v hv⟩
  rintro t ⟨s, hs, rfl⟩
  rw [Finset.image_image]
  have heq : s.image (φ' ∘ φ) = s.image id :=
    Finset.image_congr fun v hv => h.left s (hC hs) v hv
  rwa [heq, Finset.image_id]

theorem IsGlueIso.image_regularNeighborhoodIn (h : IsGlueIso A B φ φ') {C : Set E}
    (hCA : C ⊆ A.space) :
    simplicialMap A φ '' (regularNeighborhoodIn A C).space =
      (regularNeighborhoodIn B (simplicialMap A φ '' C)).space := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyC⟩, hxs⟩ := (regularNeighborhoodIn A C).mem_space_iff.mp hx
    have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    exact (regularNeighborhoodIn B (simplicialMap A φ '' C)).convexHull_subset_space
      ⟨h.image₁ t ht, t.image φ, h.image₁ t ht, Finset.Subset.refl _,
        simplicialMap A φ y, simplicialMap_mem_convexHull_image A φ ht hyt, y, hyC, rfl⟩
      (simplicialMap_mem_convexHull_image A φ ht hxt)
  · intro z hz
    obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyC⟩, hzs⟩ :=
      (regularNeighborhoodIn B (simplicialMap A φ '' C)).mem_space_iff.mp hz
    have hzt := convexHull_mono (Finset.coe_subset.mpr hst) hzs
    obtain ⟨u, hu, rfl⟩ := h.faces_eq_simplicialImageFaces.subset ht
    have himage := image_convexHull_simplicialMap A φ hu
      (injOn_of_injOn_simplicialMap A φ h.bijOn_left.injOn hu)
    obtain ⟨x, hxu, hfx⟩ := himage.symm.subset hzt
    obtain ⟨w, hwu, hfw⟩ := himage.symm.subset hyt
    obtain ⟨a, ha, hfa⟩ := hyC
    have haw : a = w := h.bijOn_left.injOn (hCA ha) (A.convexHull_subset_space hu hwu)
      (hfa.trans hfw.symm)
    exact ⟨x, (regularNeighborhoodIn A C).convexHull_subset_space
      ⟨hu, u, hu, Finset.Subset.refl u, w, hwu, haw ▸ ha⟩ hxu, hfx⟩

theorem IsGlueIso.exists_isSubdivision [FiniteDimensional ℝ F] (h : IsGlueIso A B φ φ')
    (B₂ : Geometry.SimplicialComplex ℝ F) (hB₂ : IsSubdivision B₂ B) [Finite B₂.faces] :
    ∃ A₂ : Geometry.SimplicialComplex ℝ E, IsSubdivision A₂ A ∧ A₂.faces.Finite ∧
      IsGlueIso A₂ B₂ (simplicialMap A φ) (simplicialMap B φ') := by
  have haff : ∀ t ∈ B₂.faces, ∃ Af : F →ᵃ[ℝ] E,
      EqOn (simplicialMap B φ') Af (convexHull ℝ (t : Set F)) := fun t ht => by
    obtain ⟨t', ht', htt'⟩ := hB₂.exists_face_subset ht
    obtain ⟨Af, hAf⟩ := exists_affineMap_eqOn_simplicialMap B φ' ht'
    exact ⟨Af, hAf.mono htt'⟩
  have hsimp : EqOn (simplicialMap B₂ (simplicialMap B φ')) (simplicialMap B φ') B₂.space :=
    simplicialMap_eq_of_forall_affineOn B₂ _ haff
  have hinjB : InjOn (simplicialMap B φ') B₂.space := by
    rw [hB₂.space_eq]
    exact h.injOn_right
  have hinj : InjOn (simplicialMap B₂ (simplicialMap B φ')) B₂.space :=
    fun y hy y' hy' hyy' => hinjB hy hy' (by rw [← hsimp hy, ← hsimp hy']; exact hyy')
  have hind : ∀ t ∈ B₂.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ t.image (simplicialMap B φ')} → E) := fun t ht => by
    obtain ⟨Af, hAf⟩ := haff t ht
    have himg : t.image (simplicialMap B φ') = t.image Af :=
      Finset.image_congr fun u hu => hAf (subset_convexHull ℝ _ hu)
    rw [himg]
    refine affineIndependent_image_of_injOn_convexHull Af (B₂.indep ht) fun y hy y' hy' hyy' =>
      hinjB (B₂.convexHull_subset_space ht hy) (B₂.convexHull_subset_space ht hy') ?_
    rw [hAf hy, hAf hy']
    exact hyy'
  have hmemB : ∀ t ∈ B₂.faces, ∀ u ∈ t, u ∈ B.space := fun t ht u hu =>
    hB₂.space_eq ▸ B₂.convexHull_subset_space ht (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
  refine ⟨simplicialImage B₂ (simplicialMap B φ') hind hinj, ⟨?_, ?_⟩,
    simplicialImage_faces_finite _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [simplicialImage_space, hsimp.image_eq, hB₂.space_eq, h.image_right]
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨t', ht', htt'⟩ := hB₂.exists_face_subset ht
    refine ⟨t'.image φ', h.image₂ t' ht', ?_⟩
    rw [← image_convexHull_simplicialMap B₂ _ ht (injOn_of_injOn_simplicialMap B₂ _ hinj ht),
      ← image_convexHull_simplicialMap B φ' ht'
        (injOn_of_injOn_simplicialMap B φ' h.injOn_right ht')]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, htt' hy, (hsimp (B₂.convexHull_subset_space ht hy)).symm⟩
  · rintro s ⟨t, ht, rfl⟩
    rw [Finset.image_image]
    have himg : t.image (simplicialMap A φ ∘ simplicialMap B φ') = t.image id :=
      Finset.image_congr fun u hu => h.simplicialMap_simplicialMap_right (hmemB t ht u hu)
    rw [himg, Finset.image_id]
    exact ht
  · intro t ht
    exact ⟨t, ht, rfl⟩
  · rintro s ⟨t, ht, rfl⟩ v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [h.simplicialMap_simplicialMap_right (hmemB t ht u hu)]
  · intro t ht u hu
    exact h.simplicialMap_simplicialMap_right (hmemB t ht u hu)

end Transport

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SubdivisionTransport


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PieceTransport ====
section Mod_PieceTransport
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isGlueIso_of_faces_eq_linearEquiv [DecidableEq E] [DecidableEq F]
    (K : Geometry.SimplicialComplex ℝ E) (K' : Geometry.SimplicialComplex ℝ F) (L : E ≃ₗ[ℝ] F)
    (hfaces : K'.faces = simplicialImageFaces K L) : IsGlueIso K K' L L.symm := by
  refine ⟨fun s hs => hfaces.symm.subset ⟨s, hs, rfl⟩, ?_,
    fun _ _ v _ => L.symm_apply_apply v, fun _ _ v _ => L.apply_symm_apply v⟩
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hfaces.subset ht
  rw [Finset.image_image]
  have heq : s.image (L.symm ∘ L) = s.image id :=
    Finset.image_congr fun v _ => L.symm_apply_apply v
  rwa [heq, Finset.image_id]

theorem PLPieceIn.exists_transport_with_regularNeighborhood
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces) :
    ∃ T' : PLPieceIn F n X Y, ∃ B' : Geometry.SimplicialComplex ℝ F,
      B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' L L.symm ∧
        (∀ x ∈ B.space, T'.map (L x) = T.map x) ∧
          T'.map '' (regularNeighborhoodIn T'.complex B'.space).space =
            T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  obtain ⟨T', hfaces, hmap⟩ := T.exists_transport L
  have hiso := isGlueIso_of_faces_eq_linearEquiv T.complex T'.complex L hfaces
  obtain ⟨B', hB', hisoB⟩ := hiso.exists_subcomplex B hB
  have hsub := space_mono_of_faces_subset hB
  have hsimp : EqOn (simplicialMap T.complex L) L T.complex.space :=
    simplicialMap_eq_of_forall_affineOn T.complex L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have hsimpB : EqOn (simplicialMap B L) L B.space :=
    simplicialMap_eq_of_forall_affineOn B L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have himageB : simplicialMap T.complex L '' B.space = B'.space :=
    ((hsimp.mono hsub).image_eq.trans hsimpB.image_eq.symm).trans hisoB.image_left
  have hreg : L '' (regularNeighborhoodIn T.complex B.space).space =
      (regularNeighborhoodIn T'.complex B'.space).space := by
    have hh := hiso.image_regularNeighborhoodIn hsub
    rw [himageB] at hh
    exact (hsimp.mono (space_regularNeighborhoodIn_subset _ _)).image_eq.symm.trans hh
  refine ⟨T', B', hB', hisoB, fun x hx => hmap x (hsub hx), ?_⟩
  rw [← hreg, image_image]
  exact (show EqOn (T'.map ∘ L) T.map (regularNeighborhoodIn T.complex B.space).space from
    fun x hx => hmap x (space_regularNeighborhoodIn_subset _ _ hx)).image_eq

open Classical in
theorem PLPieceIn.exists_pLPiece_with_regularNeighborhood [FiniteDimensional ℝ E] [DecidableEq E]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : PLPieceIn E n X Y) (B : Geometry.SimplicialComplex ℝ E)
    (hB : B.faces ⊆ T.complex.faces) :
    ∃ T' : PLPiece n X Y,
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : E → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → E,
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space =
                  T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  obtain ⟨T', B', hB', hiso, hmap, hreg⟩ := T.exists_transport_with_regularNeighborhood L B hB
  refine ⟨⟨Module.finrank ℝ E, T'⟩, B', L, L.symm, hB', hiso, ?_, hreg⟩
  intro x hx
  have heq := simplicialMap_eq_of_forall_affineOn B L
    (fun _ _ => ⟨(L : E →ₗ[ℝ] _).toAffineMap, fun _ _ => rfl⟩) hx
  exact (congrArg T'.map heq).trans (hmap x hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PieceTransport


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.LinkSubdivision ====
section Mod_LinkSubdivision
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsSubdivision.singleton_mem {K' K : Geometry.SimplicialComplex ℝ E}
    (h : IsSubdivision K' K) {p : E} (hp : {p} ∈ K.faces) : {p} ∈ K'.faces := by
  have hpK : p ∈ K.space :=
    K.convexHull_subset_space hp (subset_convexHull ℝ _ (by simp))
  have hpK' : p ∈ K'.space := h.space_eq ▸ hpK
  have hσ := carrierFace_mem hpK'
  have hpσ := mem_openSimplex_carrierFace hpK'
  obtain ⟨t, ht, hsub⟩ := h.exists_face_subset hσ
  have hpt : p ∈ t :=
    mem_of_mem_convexHull_of_singleton_mem K hp ht
      (hsub (openSimplex_subset_convexHull _ hpσ))
  have hvert : ((carrierFace K' p : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) :=
    (subset_convexHull ℝ _).trans hsub
  have hsingle : ((carrierFace K' p : Finset E) : Set E) ⊆
      convexHull ℝ (({p} : Finset E) : Set E) :=
    subset_convexHull_of_mem_openSimplex (K.indep ht) (Finset.singleton_subset_iff.mpr hpt)
      hvert hpσ (subset_convexHull ℝ _ (by simp))
  have heq : carrierFace K' p = {p} := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro v hv
      have := hsingle (Finset.mem_coe.mpr hv)
      rw [Finset.coe_singleton, convexHull_singleton] at this
      exact Finset.mem_singleton.mpr this
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      obtain ⟨w, hw₀, hw₁, hwp⟩ := hpσ
      by_contra hvσ
      obtain ⟨u, hu⟩ := K'.nonempty_of_mem_faces hσ
      have := hsingle (Finset.mem_coe.mpr hu)
      rw [Finset.coe_singleton, convexHull_singleton] at this
      exact hvσ (this ▸ hu)
  rw [← heq]
  exact hσ

theorem exists_isPLHomeomorphOn_geometricLink_of_isSubdivision [FiniteDimensional ℝ E]
    [DecidableEq E] {K' K : Geometry.SimplicialComplex ℝ E} [Finite K'.faces]
    (h : IsSubdivision K' K) {p : E} (hp : {p} ∈ K.faces) :
    ∃ f : E → E, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K' {p}).space
      (SimplicialComplex.geometricLink K {p}).space := by
  have hp' : {p} ∈ K'.faces := h.singleton_mem hp
  refine exists_isPLHomeomorphOn_of_radial p (SimplicialComplex.geometricLink K {p})
    (SimplicialComplex.geometricLink K' {p}) (isRadiallyInjective_geometricLink K)
    (isConeBase_geometricLink K') ?_ ?_
  · intro σ hσ
    obtain ⟨hσne, hpσ, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K' p σ).mp hσ
    obtain ⟨t, ht, hsub⟩ := h.exists_face_subset hins
    have hpt : p ∈ t := mem_of_mem_convexHull_of_singleton_mem K hp ht
      (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))))
    refine ⟨t.erase p, ?_, fun w hw => ?_⟩
    · refine (SimplicialComplex.mem_geometricLink_singleton K p _).mpr
        ⟨?_, Finset.notMem_erase p t, by rwa [Finset.insert_erase hpt]⟩
      obtain ⟨w, hw⟩ := hσne
      have hwt : w ∈ convexHull ℝ (t : Set E) :=
        hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
      rcases hne with h0 | h0
      · exact (K.nonempty_of_mem_faces ht).ne_empty h0
      · rw [h0, Finset.coe_singleton, convexHull_singleton] at hwt
        exact hpσ (hwt ▸ hw)
    · have hwt : w ∈ convexHull ℝ ((insert p (t.erase p) : Finset E) : Set E) := by
        rw [Finset.insert_erase hpt]
        exact hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      exact exists_ray_mem_convexHull_of_mem_convexHull_insert hwt (ne_of_mem_of_not_mem hw hpσ)
  · intro x hx
    have hxp : x ≠ p := ne_of_mem_of_not_mem hx (notMem_geometricLink_space K)
    refine exists_ray_mem_geometricLink_space K' hp' (fun t ht0 ht1 => ?_) hxp
    rw [h.space_eq]
    exact mem_convexHull_insert_of_mem_geometricLink_space K hx ht0.le ht1

theorem isPLSphere_geometricLink_iff_of_isSubdivision [FiniteDimensional ℝ E] [DecidableEq E]
    {K' K : Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (h : IsSubdivision K' K) {p : E}
    (hp : {p} ∈ K.faces) {n : ℕ} :
    IsPLSphere n (SimplicialComplex.geometricLink K' {p}).space ↔
      IsPLSphere n (SimplicialComplex.geometricLink K {p}).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_geometricLink_of_isSubdivision h hp
  exact ⟨fun hs => hs.of_isPLHomeomorphOn hf, fun hs => hs.of_isPLHomeomorphOn hf.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_LinkSubdivision


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.LinkEuclidean ====
section Mod_LinkEuclidean
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedStar_subset_space (K : Geometry.SimplicialComplex ℝ E) (x : E) :
    closedStar K x ⊆ K.space :=
  iUnion₂_subset fun _ hs => K.convexHull_subset_space hs.1

theorem closedStar_mem_nhds (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x : E}
    (hK : K.space ∈ 𝓝 x) : closedStar K x ∈ 𝓝 x := by
  obtain ⟨U, hU, hUK⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (closedStar_mem_nhdsWithin K x)
  exact Filter.mem_of_superset (Filter.inter_mem hU hK) hUK

section Facets

variable [DecidableEq E]

theorem erase_mem_simplexBoundary_faces {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 2 ≤ T.card) {v : E} (hv : v ∈ T) : T.erase v ∈ (simplexBoundary T hT).faces := by
  refine ⟨Finset.erase_subset v T, ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  · intro h
    have := Finset.notMem_erase v T
    rw [h] at this
    exact this hv

theorem affineIndependent_insert_erase {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {p : E} (hp : p ∈ openSimplex T) {v : E} (hv : v ∈ T) :
    AffineIndependent ℝ ((↑) : {x // x ∈ (insert p (T.erase v) : Finset E)} → E) := by
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hpos : ∀ u ∈ T, 0 < weights T p u := (mem_openSimplex_self_iff hT hpT).mp hp
  have hpv : p ∉ T.erase v := notMem_erase_of_mem_openSimplex hT hp hv
  refine affineIndependent_of_forall_eq_zero fun a ha₀ ha₁ => ?_
  rw [Finset.sum_insert hpv] at ha₀ ha₁
  let f : E → ℝ := fun u => if u = v then 0 else a u
  have hf : ∀ u ∈ T.erase v, f u = a u := fun u hu => by
    simp only [f, if_neg (Finset.ne_of_mem_erase hu)]
  have hsum_f : ∑ u ∈ T, f u = ∑ u ∈ T.erase v, a u := by
    rw [← Finset.sum_erase T (by simp [f] : f v = 0)]
    exact Finset.sum_congr rfl hf
  have hsmul_f : ∑ u ∈ T, f u • u = ∑ u ∈ T.erase v, a u • u := by
    rw [← Finset.sum_erase (f := fun u => f u • u) (a := v) T (by simp [f])]
    exact Finset.sum_congr rfl fun u hu => by rw [hf u hu]
  let b : E → ℝ := fun u => a p * weights T p u + f u
  have hb₀ : ∑ u ∈ T, b u = 0 := by
    simp only [b]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_weights hpT, mul_one, hsum_f]
    exact ha₀
  have hb₁ : ∑ u ∈ T, b u • u = 0 := by
    simp only [b, add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_weights_smul hpT, hsmul_f]
    exact ha₁
  have hzero := eq_zero_of_sum_eq_zero_of_affineIndependent hT hb₀ hb₁
  have hap : a p = 0 := by
    have h := hzero v hv
    simp only [b, f, if_true, add_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h (hpos v hv).ne'
  intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  · rw [h]
    exact hap
  · have h' := hzero u (Finset.mem_of_mem_erase h)
    simp only [b, hap, zero_mul, zero_add, hf u h] at h'
    exact h'

theorem exists_facet_convexHull_insert_subset
    (K : Geometry.SimplicialComplex ℝ E) {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {p : E} (hp : p ∈ openSimplex T) (hTnhds : convexHull ℝ (T : Set E) ∈ 𝓝 p)
    (hunion : ∀ v ∈ T, convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) =
      ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆
        convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E)}, convexHull ℝ (s : Set E))
    {σ : Finset E} (hins : insert p σ ∈ K.faces) :
    ∃ v ∈ T, convexHull ℝ ((insert p σ : Finset E) : Set E) ⊆
      convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) := by
  set c := (insert p σ).centroid ℝ id with hc
  have hcopen : c ∈ openSimplex (insert p σ) :=
    centroid_mem_openSimplex (Finset.insert_nonempty p σ)
  have hcconv : c ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    openSimplex_subset_convexHull _ hcopen
  have hpconv : p ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))
  have htend : Filter.Tendsto (fun t : ℝ => p + t • (c - p)) (𝓝[>] 0) (𝓝 p) := by
    have hcont : Continuous fun t : ℝ => p + t • (c - p) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      p + t • (c - p) ∈ convexHull ℝ (T : Set E) ∧ t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [htend.eventually_mem hTnhds, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 h2
      using ⟨h1, h2⟩
  obtain ⟨t, hxt, ht0, ht1⟩ := hev.exists
  have hxconv : p + t • (c - p) ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) := by
    rw [add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpconv hcconv (by linarith) ht0.le (by ring)
  have hxopen : p + t • (c - p) ∈ openSimplex (insert p σ) := by
    rw [mem_openSimplex_self_iff (K.indep hins) hxconv]
    intro u hu
    rw [add_smul_sub_eq_combo, weights_combo (K.indep hins) hpconv hcconv (by linarith) ht0.le
      (by ring) u hu]
    have h1 := weights_nonneg hpconv hu
    have h2 := (mem_openSimplex_self_iff (K.indep hins) hcconv).mp hcopen u hu
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) h1, mul_pos ht0 h2]
  obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase hT hp hxt
  refine ⟨v, hv, ?_⟩
  rw [hunion v hv] at hxv
  obtain ⟨s, ⟨hs, hsQ⟩, hxs⟩ := mem_iUnion₂.mp hxv
  have hsub : insert p σ ⊆ s :=
    face_subset_of_mem_openSimplex_of_mem_convexHull K hins hs hxopen hxs
  exact (convexHull_mono (Finset.coe_subset.mpr hsub)).trans hsQ

end Facets

theorem isPLSphere_geometricLink_of_mem_nhds [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (hK : K.space ∈ 𝓝 p) :
    IsPLSphere n (SimplicialComplex.geometricLink K {p}).space := by
  classical
  obtain ⟨T, hT, hcard, hpT, hTstar, hTnhds⟩ :=
    exists_affineIndependent_openSimplex_subset hn p (closedStar_mem_nhds K hK)
  have hcard2 : 2 ≤ T.card := by omega
  have hpconvT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hpT
  have hconeT : ∀ v ∈ T, convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) ⊆
      convexHull ℝ (T : Set E) := by
    intro v hv
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with h | h
    · rw [h]
      exact hpconvT
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase h))
  let Q : T → Set E := fun v => convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E)
  have hQ : ∀ v, IsPolyhedron (Q v) := fun v =>
    isPolyhedron_convexHull_of_affineIndependent _ (affineIndependent_insert_erase hT hpT v.2)
  have hQK : ∀ v, Q v ⊆ K.space := fun v =>
    (hconeT v v.2).trans (hTstar.trans (closedStar_subset_space K p))
  obtain ⟨K'', hK'', hfin'', hunion⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  have : Finite K''.faces := hfin''.to_subtype
  have hp'' : {p} ∈ K''.faces := hK''.singleton_mem hp
  rw [← isPLSphere_geometricLink_iff_of_isSubdivision hK'' hp]
  have hray : IsRadiallyInjective p (simplexBoundary T hT).space := by
    rw [simplexBoundary_space T hT hcard2]
    exact isRadiallyInjective_boundary hT hpT
  have hadapt : ∀ σ ∈ (SimplicialComplex.geometricLink K'' {p}).faces,
      ∃ τ ∈ (simplexBoundary T hT).faces, ∀ w ∈ σ,
        ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E) := by
    intro σ hσ
    obtain ⟨-, hpσ, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K'' p σ).mp hσ
    obtain ⟨v, hv, hsub⟩ := exists_facet_convexHull_insert_subset K'' hT hpT hTnhds
      (fun v hv => hunion ⟨v, hv⟩) hins
    refine ⟨T.erase v, erase_mem_simplexBoundary_faces hT hcard2 hv, fun w hw => ?_⟩
    have hwmem : w ∈ convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) :=
      hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
    exact exists_ray_mem_convexHull_of_mem_convexHull_insert hwmem (ne_of_mem_of_not_mem hw hpσ)
  have hsurj : ∀ x ∈ (simplexBoundary T hT).space,
      ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ (SimplicialComplex.geometricLink K'' {p}).space := by
    intro x hx
    rw [simplexBoundary_space T hT hcard2] at hx
    have hxp : x ≠ p := fun h => notMem_boundary_of_mem_openSimplex hT hpT (h ▸ hx)
    have hxT : x ∈ convexHull ℝ (T : Set E) := by
      obtain ⟨v, -, hxv⟩ := mem_iUnion₂.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hxv
    refine exists_ray_mem_geometricLink_space K'' hp'' (fun t ht0 ht1 => ?_) hxp
    rw [hK''.space_eq]
    refine (hTstar.trans (closedStar_subset_space K p)) ?_
    rw [add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpconvT hxT (by linarith) ht0.le (by ring)
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_of_radial p (simplexBoundary T hT)
    (SimplicialComplex.geometricLink K'' {p}) hray (isConeBase_geometricLink K'') hadapt hsurj
  rw [simplexBoundary_space T hT hcard2] at hf
  exact (isPLSphere_biUnion_erase T hT hcard).of_isPLHomeomorphOn hf.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_LinkEuclidean


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.ConeExtension ====
section Mod_ConeExtension
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineMap_apply_eq_sum_weights_smul (A : E →ᵃ[ℝ] F) {σ : Finset E} {z : E}
    (hz : z ∈ convexHull ℝ (σ : Set E)) : A z = ∑ v ∈ σ, weights σ z v • A v := by
  have hw := sum_weights hz
  have h1 : ∑ v ∈ σ, weights σ z v • v = σ.affineCombination ℝ id (weights σ z) :=
    (Finset.affineCombination_eq_linear_combination σ id (weights σ z) hw).symm
  have h2 : ∑ v ∈ σ, weights σ z v • A v = σ.affineCombination ℝ (A ∘ id) (weights σ z) :=
    (Finset.affineCombination_eq_linear_combination σ (A ∘ id) (weights σ z) hw).symm
  conv_lhs => rw [← sum_weights_smul hz]
  rw [h1, h2, Finset.map_affineCombination σ id (weights σ z) hw A]

section ConeMap

variable [DecidableEq E]

theorem simplicialMap_coneComplex_apply {p : E} {L : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) {φ : E → F} {q : F} (hφp : φ p = q) {f : E → F} {σ : Finset E}
    (hσ : σ ∈ L.faces) {A : E →ᵃ[ℝ] F} (hA : EqOn f A (convexHull ℝ (σ : Set E)))
    (hφ : ∀ v ∈ σ, φ v = f v) {z : E} (hz : z ∈ convexHull ℝ (σ : Set E)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : simplicialMap (coneComplex h) φ (p + s • (z - p)) = q + s • (f z - q) := by
  have hins : insert p σ ∈ (coneComplex h).faces := Or.inr (Or.inr ⟨σ, hσ, rfl⟩)
  have hpσ : p ∉ σ := h.notMem_face hσ
  have hx : p + s • (z - p) ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    mem_convexHull_insert_of_combo hz hs0 hs1
  rw [simplicialMap_eq_of_mem _ φ hins hx]
  have hw : ∀ v ∈ insert p σ, weights (insert p σ) (p + s • (z - p)) v =
      if v = p then 1 - s else s * weights σ z v := by
    refine weights_eq ((coneComplex h).indep hins) hx ?_ ?_
    · rw [Finset.sum_insert hpσ, if_pos rfl,
        Finset.sum_congr rfl fun v hv => if_neg (ne_of_mem_of_not_mem hv hpσ), ← Finset.mul_sum,
        sum_weights hz]
      ring
    · rw [Finset.sum_insert hpσ, if_pos rfl,
        Finset.sum_congr rfl fun v hv => by rw [if_neg (ne_of_mem_of_not_mem hv hpσ)]]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, sum_weights_smul hz, add_smul_sub_eq_combo]
  rw [Finset.sum_congr rfl fun v hv => by rw [hw v hv], Finset.sum_insert hpσ, if_pos rfl, hφp,
    Finset.sum_congr rfl fun v hv => by
      rw [if_neg (ne_of_mem_of_not_mem hv hpσ), hφ v hv,
        hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]]
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, ← affineMap_apply_eq_sum_weights_smul A hz, ← hA hz, add_smul_sub_eq_combo]

theorem simplicialMap_coneComplex_apex {p : E} {L : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) {φ : E → F} {q : F} (hφp : φ p = q) :
    simplicialMap (coneComplex h) φ p = q := by
  rw [simplicialMap_vertex _ φ (Or.inr (Or.inl rfl)), hφp]

theorem simplicialMap_coneComplex_eq_of_mem_space {p : E} {L : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) {φ : E → F} {q : F} (hφp : φ p = q) {f : E → F}
    (hAff : ∀ σ ∈ L.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (σ : Set E)))
    (hφ : ∀ σ ∈ L.faces, ∀ v ∈ σ, φ v = f v) {z : E} (hz : z ∈ L.space) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : simplicialMap (coneComplex h) φ (p + s • (z - p)) = q + s • (f z - q) := by
  obtain ⟨σ, hσ, hzσ⟩ := L.mem_space_iff.mp hz
  obtain ⟨A, hA⟩ := hAff σ hσ
  exact simplicialMap_coneComplex_apply h hφp hσ hA (hφ σ hσ) hzσ hs0 hs1

end ConeMap

theorem exists_isPLHomeomorphOn_coneComplex [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] {p : E} {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsConeBase p L) {q : F} {L' : Geometry.SimplicialComplex ℝ F} [Finite L'.faces]
    (hL' : IsConeBase q L') {f : E → F} (hf : IsPLHomeomorphOn f L.space L'.space) :
    ∃ g : E → F, IsPLHomeomorphOn g (coneComplex hL).space (coneComplex hL').space ∧
      EqOn g f L.space ∧ g p = q ∧
      ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → g (p + s • (z - p)) = q + s • (f z - q) := by
  obtain ⟨L₁, hL₁, hfin₁, hAff⟩ := hf.isPiecewiseAffineOn.exists_isSubdivision_affineOn_faces L
  obtain ⟨L'₁, hL'₁, hfin'₁, hAff'⟩ :=
    hf.isPiecewiseAffineOn_invFunOn.exists_isSubdivision_affineOn_faces L'
  have h₁ : IsConeBase p L₁ := hL.of_isSubdivision hL₁
  have h'₁ : IsConeBase q L'₁ := hL'.of_isSubdivision hL'₁
  have hC₁ : Finite (coneComplex h₁).faces := (coneComplex_faces_finite h₁ hfin₁).to_subtype
  have hC'₁ : Finite (coneComplex h'₁).faces := (coneComplex_faces_finite h'₁ hfin'₁).to_subtype
  set f' : F → E := Function.invFunOn f L.space with hf'def
  let φ : E → F := fun v => if v = p then q else f v
  let φ' : F → E := fun u => if u = q then p else f' u
  have hφp : φ p = q := by simp [φ]
  have hφ'q : φ' q = p := by simp [φ']
  have hφ : ∀ σ ∈ L₁.faces, ∀ v ∈ σ, φ v = f v := fun σ hσ v hv => by
    simp only [φ, if_neg (ne_of_mem_of_not_mem hv (h₁.notMem_face hσ))]
  have hφ' : ∀ σ ∈ L'₁.faces, ∀ v ∈ σ, φ' v = f' v := fun σ hσ v hv => by
    simp only [φ', if_neg (ne_of_mem_of_not_mem hv (h'₁.notMem_face hσ))]
  set g := simplicialMap (coneComplex h₁) φ with hgdef
  set g' := simplicialMap (coneComplex h'₁) φ' with hg'def
  have hspace : (coneComplex h₁).space = (coneComplex hL).space :=
    (coneComplex_isSubdivision hL hL₁).space_eq
  have hspace' : (coneComplex h'₁).space = (coneComplex hL').space :=
    (coneComplex_isSubdivision hL' hL'₁).space_eq
  have hg_apply : ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      g (p + s • (z - p)) = q + s • (f z - q) := fun z hz s hs0 hs1 =>
    simplicialMap_coneComplex_eq_of_mem_space h₁ hφp hAff hφ (hL₁.space_eq ▸ hz) hs0 hs1
  have hg'_apply : ∀ w ∈ L'.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      g' (q + s • (w - q)) = p + s • (f' w - p) := fun w hw s hs0 hs1 =>
    simplicialMap_coneComplex_eq_of_mem_space h'₁ hφ'q hAff' hφ' (hL'₁.space_eq ▸ hw) hs0 hs1
  have hgp : g p = q := simplicialMap_coneComplex_apex h₁ hφp
  have hg'q : g' q = p := simplicialMap_coneComplex_apex h'₁ hφ'q
  have hff' : ∀ z ∈ L.space, f' (f z) = z := fun z hz => hf.bijOn.invOn_invFunOn.1 hz
  have hf'f : ∀ w ∈ L'.space, f (f' w) = w := fun w hw => hf.bijOn.invOn_invFunOn.2 hw
  have hmaps : MapsTo g (coneComplex hL).space (coneComplex hL').space := by
    intro x hx
    rcases (mem_coneComplex_space_iff hL).mp hx with hxp | ⟨z, hz, s, hs, hs', rfl⟩
    · rw [hxp, hgp]
      exact apex_mem_coneComplex_space hL'
    · rw [hg_apply z hz s hs.le hs']
      exact (mem_coneComplex_space_iff hL').mpr (Or.inr ⟨f z, hf.bijOn.mapsTo hz, s, hs, hs', rfl⟩)
  have hmaps' : MapsTo g' (coneComplex hL').space (coneComplex hL).space := by
    intro y hy
    rcases (mem_coneComplex_space_iff hL').mp hy with hyq | ⟨w, hw, s, hs, hs', rfl⟩
    · rw [hyq, hg'q]
      exact apex_mem_coneComplex_space hL
    · rw [hg'_apply w hw s hs.le hs']
      exact (mem_coneComplex_space_iff hL).mpr
        (Or.inr ⟨f' w, hf.bijOn.surjOn.mapsTo_invFunOn hw, s, hs, hs', rfl⟩)
  have hinv : InvOn g' g (coneComplex hL).space (coneComplex hL').space := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases (mem_coneComplex_space_iff hL).mp hx with hxp | ⟨z, hz, s, hs, hs', rfl⟩
      · rw [hxp, hgp, hg'q]
      · rw [hg_apply z hz s hs.le hs', hg'_apply _ (hf.bijOn.mapsTo hz) s hs.le hs', hff' z hz]
    · rcases (mem_coneComplex_space_iff hL').mp hy with hyq | ⟨w, hw, s, hs, hs', rfl⟩
      · rw [hyq, hg'q, hgp]
      · rw [hg'_apply w hw s hs.le hs', hg_apply _ (hf.bijOn.surjOn.mapsTo_invFunOn hw) s hs.le hs',
          hf'f w hw]
  have hbij : BijOn g (coneComplex hL).space (coneComplex hL').space := hinv.bijOn hmaps hmaps'
  refine ⟨g, ⟨hbij, ?_, ?_⟩, fun z hz => ?_, hgp, hg_apply⟩
  · rw [← hspace]
    exact isPiecewiseAffineOn_simplicialMap _ φ
  · have hpl : IsPiecewiseAffineOn g' (coneComplex hL').space := by
      rw [← hspace']
      exact isPiecewiseAffineOn_simplicialMap _ φ'
    refine hpl.congr fun y hy => ?_
    have h1 := hbij.invOn_invFunOn
    exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (hmaps' hy) ((h1.2 hy).trans (hinv.2 hy).symm)
  · have := hg_apply z hz 1 zero_le_one le_rfl
    rwa [one_smul, add_sub_cancel, one_smul, add_sub_cancel] at this

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ConeExtension


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone ====
section Mod_StdSimplexCone
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Std

variable (n : ℕ)

noncomputable def stdVertices : Finset (Fin (n + 2) → ℝ) :=
  Finset.univ.image fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ)

noncomputable def stdCenter : Fin (n + 2) → ℝ := fun _ => ((n : ℝ) + 2)⁻¹

theorem stdVertex_injective :
    Function.Injective fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) := by
  intro i j h
  by_contra hij
  have h1 : (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) i = (Pi.single j (1 : ℝ) : Fin (n + 2) → ℝ) i :=
    congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

theorem coe_stdVertices :
    ((stdVertices n : Finset (Fin (n + 2) → ℝ)) : Set (Fin (n + 2) → ℝ)) =
      Set.range fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) := by
  rw [stdVertices, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem stdVertices_affineIndependent :
    AffineIndependent ℝ ((↑) : stdVertices n → (Fin (n + 2) → ℝ)) := by
  have hlin : LinearIndependent ℝ fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) :=
      by
    have h := (Pi.basisFun ℝ (Fin (n + 2))).linearIndependent
    have heq : (⇑(Pi.basisFun ℝ (Fin (n + 2))) : Fin (n + 2) → Fin (n + 2) → ℝ) =
        fun i => Pi.single i 1 := funext fun i => by simp
    rwa [heq] at h
  have h := hlin.affineIndependent.range
  rwa [← coe_stdVertices] at h

theorem card_stdVertices : (stdVertices n).card = n + 2 := by
  rw [stdVertices, Finset.card_image_of_injective _ (stdVertex_injective n), Finset.card_univ,
    Fintype.card_fin]

theorem two_le_card_stdVertices : 2 ≤ (stdVertices n).card := by
  rw [card_stdVertices]
  omega

theorem convexHull_stdVertices :
    convexHull ℝ ((stdVertices n : Finset (Fin (n + 2) → ℝ)) : Set (Fin (n + 2) → ℝ)) =
      stdSimplex ℝ (Fin (n + 2)) := by
  have hfun : (fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ)) =
      fun i j => if i = j then (1 : ℝ) else 0 := by
    funext i j
    rw [Pi.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [coe_stdVertices, hfun, convexHull_basis_eq_stdSimplex]

theorem stdCenter_mem_openSimplex : stdCenter n ∈ openSimplex (stdVertices n) := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  refine ⟨fun _ => ((n : ℝ) + 2)⁻¹, fun _ _ => inv_pos.mpr (by positivity), ?_, ?_⟩
  · rw [Finset.sum_const, card_stdVertices, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
      mul_inv_cancel₀ hn2]
  · rw [stdVertices, Finset.sum_image fun i _ j _ h => stdVertex_injective n h]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl

theorem isConeBase_std :
    IsConeBase (stdCenter n) (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)) :=
  isConeBase_simplexBoundary _ (two_le_card_stdVertices n) (stdCenter_mem_openSimplex n)

theorem coneComplex_std_space :
    (coneComplex (isConeBase_std n)).space = stdSimplex ℝ (Fin (n + 2)) := by
  rw [← convexHull_stdVertices]
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · rintro (hxp | ⟨z, hz, s, hs, hs', rfl⟩)
    · rw [hxp]
      exact openSimplex_subset_convexHull _ (stdCenter_mem_openSimplex n)
    · rw [simplexBoundary_space _ _ (two_le_card_stdVertices n)] at hz
      obtain ⟨v, -, hzv⟩ := mem_iUnion₂.mp hz
      have hzT : z ∈ convexHull ℝ ((stdVertices n : Finset _) : Set _) :=
        convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v _)) hzv
      rw [add_smul_sub_eq_combo]
      exact (convex_convexHull ℝ _) (openSimplex_subset_convexHull _ (stdCenter_mem_openSimplex n))
        hzT (by linarith) hs.le (by ring)
  · intro hx
    obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase (stdVertices_affineIndependent n)
      (stdCenter_mem_openSimplex n) hx
    rcases exists_combo_of_mem_convexHull_insert
      (notMem_erase_of_mem_openSimplex (stdVertices_affineIndependent n)
        (stdCenter_mem_openSimplex n) hv) hxv with
      hxp | ⟨z, hz, s, hs, hs', rfl⟩
    · exact Or.inl hxp
    · refine Or.inr ⟨z, ?_, s, hs, hs', rfl⟩
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨_, erase_mem_simplexBoundary_faces _ (two_le_card_stdVertices n) hv, hz⟩

theorem isPLSphere_simplexBoundary_std :
    IsPLSphere n (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space := by
  rw [simplexBoundary_space _ _ (two_le_card_stdVertices n)]
  exact isPLSphere_biUnion_erase _ (stdVertices_affineIndependent n) (card_stdVertices n)

end Std

theorem IsConeBase.isPLBall_of_isPLSphere [FiniteDimensional ℝ E] [DecidableEq E] {p : E}
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsConeBase p L) {n : ℕ}
    (hsph : IsPLSphere n L.space) : IsPLBall (n + 1) (coneComplex hL).space := by
  obtain ⟨f, hf⟩ := hsph
  obtain ⟨f₀, hf₀⟩ := isPLSphere_simplexBoundary_std n
  have hfin : Finite (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hhomeo := hf₀.symm.trans hf
  obtain ⟨g, hg, -, -, -⟩ := exists_isPLHomeomorphOn_coneComplex (isConeBase_std n) hL hhomeo
  rw [coneComplex_std_space] at hg
  exact ⟨g, hg⟩

theorem isPLBall_closedStar [FiniteDimensional ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces) {n : ℕ}
    (hsph : IsPLSphere n (SimplicialComplex.geometricLink K {p}).space) :
    IsPLBall (n + 1) (closedStar K p) := by
  rw [closedStar_eq_coneComplex_space K hp]
  exact (isConeBase_geometricLink K).isPLBall_of_isPLSphere hsph

theorem IsCombinatorialManifold.isPLBall_closedStar [FiniteDimensional ℝ E]
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 1) K) {p : E} (hp : {p} ∈ K.faces) :
    IsPLBall (n + 1) (closedStar K p) := by
  classical
  exact PiecewiseLinear.isPLBall_closedStar K hp (by convert hK p hp)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_StdSimplexCone


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.StarComplex ====
section Mod_StarComplex
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Star

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (v : E)

def starComplex : Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | insert v s ∈ K.faces}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hvs⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht => ⟨K.down_closed hs hts ht,
      K.down_closed hvs (Finset.insert_subset_insert v hts) (Finset.insert_nonempty v t)⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_starComplex_faces_iff {s : Finset E} :
    s ∈ (starComplex K v).faces ↔ s ∈ K.faces ∧ insert v s ∈ K.faces := Iff.rfl

theorem starComplex_faces_subset : (starComplex K v).faces ⊆ K.faces := fun _ hs => hs.1

theorem starComplex_faces_finite [Finite K.faces] : (starComplex K v).faces.Finite :=
  (Set.toFinite K.faces).subset (starComplex_faces_subset K v)

theorem starComplex_space (hv : {v} ∈ K.faces) : (starComplex K v).space = closedStar K v := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨hs, hvs⟩, hxs⟩ := (starComplex K v).mem_space_iff.mp hx
    refine mem_biUnion (x := insert v s) ⟨hvs, subset_convexHull ℝ _ (by simp)⟩ ?_
    exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert v s)) hxs
  · intro x hx
    obtain ⟨s, ⟨hs, hvs⟩, hxs⟩ := mem_iUnion₂.mp hx
    have hvs' : v ∈ s := mem_of_mem_convexHull_of_singleton_mem K hv hs hvs
    refine (starComplex K v).convexHull_subset_space ⟨hs, ?_⟩ hxs
    rw [Finset.insert_eq_of_mem hvs']
    exact hs

theorem geometricLink_starComplex :
    SimplicialComplex.geometricLink (starComplex K v) {v} = SimplicialComplex.geometricLink K {v} :=
        by
  ext t
  rw [SimplicialComplex.mem_geometricLink_singleton, SimplicialComplex.mem_geometricLink_singleton,
    mem_starComplex_faces_iff, Finset.insert_idem]
  tauto

theorem singleton_mem_starComplex (hv : {v} ∈ K.faces) : {v} ∈ (starComplex K v).faces := by
  refine ⟨hv, ?_⟩
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
  exact hv

end Star

section LinkIso

variable [DecidableEq E] [DecidableEq F] {K : Geometry.SimplicialComplex ℝ E}
  {L : Geometry.SimplicialComplex ℝ F} {φ : E → F} {φ' : F → E}

theorem IsGlueIso.isPLHomeomorphOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Finite K.faces] [Finite L.faces] (h : IsGlueIso K L φ φ') :
    IsPLHomeomorphOn (simplicialMap K φ) K.space L.space :=
  isPLHomeomorphOn_simplicialMap K L φ φ' h.image₁ h.image₂ h.left h.right

theorem IsGlueIso.notMem_image (h : IsGlueIso K L φ φ') {t : Finset E} {v : E}
    (hvt : insert v t ∈ K.faces) (hv : v ∉ t) : φ v ∉ t.image φ := by
  intro hmem
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hmem
  have h1 := h.left _ hvt w (Finset.mem_insert_of_mem hw)
  have h2 := h.left _ hvt v (Finset.mem_insert_self v t)
  rw [hwv] at h1
  rw [h1] at h2
  exact hv (h2 ▸ hw)

theorem IsGlueIso.geometricLink (h : IsGlueIso K L φ φ') {v : E} (hv : {v} ∈ K.faces) :
    IsGlueIso (SimplicialComplex.geometricLink K {v}) (SimplicialComplex.geometricLink L {φ v})
      φ φ' := by
  have hφv : {φ v} ∈ L.faces := h.singleton_mem hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [SimplicialComplex.mem_geometricLink_singleton] at ht ⊢
    obtain ⟨htne, hvt, hins⟩ := ht
    refine ⟨htne.image φ, h.notMem_image hins hvt, ?_⟩
    rw [← Finset.image_insert]
    exact h.image₁ _ hins
  · intro t ht
    rw [SimplicialComplex.mem_geometricLink_singleton] at ht ⊢
    obtain ⟨htne, hvt, hins⟩ := ht
    have hins' := h.image₂ _ hins
    rw [Finset.image_insert, h.left _ hv v (Finset.mem_singleton_self v)] at hins'
    refine ⟨htne.image φ', ?_, hins'⟩
    have := h.symm.notMem_image hins hvt
    rwa [h.left _ hv v (Finset.mem_singleton_self v)] at this
  · intro t ht w hw
    rw [SimplicialComplex.mem_geometricLink_singleton] at ht
    exact h.left _ ht.2.2 w (Finset.mem_insert_of_mem hw)
  · intro t ht u hu
    rw [SimplicialComplex.mem_geometricLink_singleton] at ht
    exact h.right _ ht.2.2 u (Finset.mem_insert_of_mem hu)

theorem IsGlueIso.isPLSphere_geometricLink [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Finite K.faces] [Finite L.faces] (h : IsGlueIso K L φ φ') {v : E} (hv : {v} ∈ K.faces)
    {n : ℕ} (hL : IsPLSphere n (SimplicialComplex.geometricLink L {φ v}).space) :
    IsPLSphere n (SimplicialComplex.geometricLink K {v}).space := by
  have hfinK : Finite (SimplicialComplex.geometricLink K {v}).faces :=
    ((Set.toFinite K.faces).subset (SimplicialComplex.geometricLink_le K {v})).to_subtype
  have hfinL : Finite (SimplicialComplex.geometricLink L {φ v}).faces :=
    ((Set.toFinite L.faces).subset (SimplicialComplex.geometricLink_le L {φ v})).to_subtype
  exact hL.of_isPLHomeomorphOn (h.geometricLink hv).symm.isPLHomeomorphOn

end LinkIso

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_StarComplex


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.LinkHalfSpace ====
section Mod_LinkHalfSpace
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Facet

variable [DecidableEq E] {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E}
  (ha : a ∈ T) {p : E} (hp : p ∈ openSimplex (T.erase a))
include hT hp

omit hT in
theorem mem_convexHull_of_mem_openSimplex_erase : p ∈ convexHull ℝ (T : Set E) :=
  convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset a T))
    (openSimplex_subset_convexHull _ hp)

theorem weights_pos_of_mem_openSimplex_erase {v : E} (hv : v ∈ T.erase a) : 0 < weights T p v := by
  have hpF : p ∈ convexHull ℝ ((T.erase a : Finset E) : Set E) := openSimplex_subset_convexHull _ hp
  have hpos := (mem_openSimplex_self_iff (affineIndependent_of_subset hT (Finset.erase_subset a T))
    hpF).mp hp v hv
  rwa [← weights_eq_of_subset_of_mem hT (Finset.erase_subset a T) hpF hv] at hpos

include ha in
theorem weights_apex_eq_zero : weights T p a = 0 :=
  weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset a T)
    (openSimplex_subset_convexHull _ hp) ha (Finset.notMem_erase a T)

theorem notMem_far_of_mem_openSimplex_erase :
    p ∉ ⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  intro h
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp h
  have hpos := weights_pos_of_mem_openSimplex_erase hT hp hv
  have hzero := weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hpv
    (Finset.mem_of_mem_erase hv) (Finset.notMem_erase v T)
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

theorem not_radial_lt_one_far {x y : E}
    (hx : x ∈ ⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E))
    (hy : y ∈ ⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E)) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hyx : y = p + t • (x - p)) : False := by
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
  have hxT : x ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset u T)) hxu
  have hpT : p ∈ convexHull ℝ (T : Set E) := mem_convexHull_of_mem_openSimplex_erase hp
  have hyv0 : weights T y v = 0 :=
    weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hyv
      (Finset.mem_of_mem_erase hv) (Finset.notMem_erase v T)
  have hpv : 0 < weights T p v := weights_pos_of_mem_openSimplex_erase hT hp hv
  have hxv : 0 ≤ weights T x v := weights_nonneg hxT (Finset.mem_of_mem_erase hv)
  have hcombo := weights_combo hT hpT hxT (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring) v
    (Finset.mem_of_mem_erase hv)
  rw [← add_smul_sub_eq_combo, ← hyx, hyv0] at hcombo
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - t) hpv, mul_nonneg ht0.le hxv]

theorem isRadiallyInjective_far :
    IsRadiallyInjective p (⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E)) := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with h | h | h
  · exact (not_radial_lt_one_far hT hp hx hy ht h hyx).elim
  · rw [hyx, h, one_smul, add_sub_cancel]
  · have hxy : x = p + t⁻¹ • (y - p) := by
      rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (not_radial_lt_one_far hT hp hy hx (inv_pos.mpr ht)
      (inv_lt_one_of_one_lt₀ h) hxy).elim

theorem notMem_erase_of_mem_openSimplex_erase {v : E} (hv : v ∈ T.erase a) : p ∉ T.erase v := by
  intro hpv
  have hpT : p ∈ convexHull ℝ (T : Set E) := mem_convexHull_of_mem_openSimplex_erase hp
  have hpos := weights_pos_of_mem_openSimplex_erase hT hp hv
  have hpT' : p ∈ T := Finset.mem_of_mem_erase hpv
  have hne : v ≠ p := (Finset.ne_of_mem_erase hpv).symm
  have hzero : weights T p v = 0 := by
    have h := weights_eq hT hpT (w := fun u => if u = p then 1 else 0) (by simp [hpT'])
      (by simp [ite_smul, hpT']) v (Finset.mem_of_mem_erase hv)
    simpa [hne] using h
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

theorem affineIndependent_insert_erase_far {v : E} (hv : v ∈ T.erase a) :
    AffineIndependent ℝ ((↑) : {x // x ∈ (insert p (T.erase v) : Finset E)} → E) := by
  have hpT : p ∈ convexHull ℝ (T : Set E) := mem_convexHull_of_mem_openSimplex_erase hp
  have hpos : 0 < weights T p v := weights_pos_of_mem_openSimplex_erase hT hp hv
  have hpv : p ∉ T.erase v := notMem_erase_of_mem_openSimplex_erase hT hp hv
  have hvT : v ∈ T := Finset.mem_of_mem_erase hv
  refine affineIndependent_of_forall_eq_zero fun c hc₀ hc₁ => ?_
  rw [Finset.sum_insert hpv] at hc₀ hc₁
  let f : E → ℝ := fun u => if u = v then 0 else c u
  have hf : ∀ u ∈ T.erase v, f u = c u := fun u hu => by
    simp only [f, if_neg (Finset.ne_of_mem_erase hu)]
  have hsum_f : ∑ u ∈ T, f u = ∑ u ∈ T.erase v, c u := by
    rw [← Finset.sum_erase T (by simp [f] : f v = 0)]
    exact Finset.sum_congr rfl hf
  have hsmul_f : ∑ u ∈ T, f u • u = ∑ u ∈ T.erase v, c u • u := by
    rw [← Finset.sum_erase (f := fun u => f u • u) (a := v) T (by simp [f])]
    exact Finset.sum_congr rfl fun u hu => by rw [hf u hu]
  let b : E → ℝ := fun u => c p * weights T p u + f u
  have hb₀ : ∑ u ∈ T, b u = 0 := by
    simp only [b]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_weights hpT, mul_one, hsum_f]
    exact hc₀
  have hb₁ : ∑ u ∈ T, b u • u = 0 := by
    simp only [b, add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_weights_smul hpT, hsmul_f]
    exact hc₁
  have hzero := eq_zero_of_sum_eq_zero_of_affineIndependent hT hb₀ hb₁
  have hcp : c p = 0 := by
    have h := hzero v hvT
    simp only [b, f, if_true, add_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hpos.ne'
  intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  · rw [h]
    exact hcp
  · have h' := hzero u (Finset.mem_of_mem_erase h)
    simp only [b, hcp, zero_mul, zero_add, hf u h] at h'
    exact h'

include ha in
theorem exists_mem_convexHull_insert_erase_far {x : E} (hx : x ∈ convexHull ℝ (T : Set E)) :
    ∃ v ∈ T.erase a, x ∈ convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) := by
  have hpT : p ∈ convexHull ℝ (T : Set E) := mem_convexHull_of_mem_openSimplex_erase hp
  have hpos : ∀ v ∈ T.erase a, 0 < weights T p v := fun v hv =>
    weights_pos_of_mem_openSimplex_erase hT hp hv
  have hpa : weights T p a = 0 := weights_apex_eq_zero hT ha hp
  have hne : (T.erase a).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hpF : p ∈ convexHull ℝ ((T.erase a : Finset E) : Set E) :=
      openSimplex_subset_convexHull _ hp
    rw [h, Finset.coe_empty, convexHull_empty] at hpF
    exact hpF
  obtain ⟨v₀, hv₀, hmin⟩ :=
    Finset.exists_min_image (T.erase a) (fun v => weights T x v / weights T p v) hne
  set s : ℝ := weights T x v₀ / weights T p v₀ with hs
  have hv₀T : v₀ ∈ T := Finset.mem_of_mem_erase hv₀
  have hs0 : 0 ≤ s := div_nonneg (weights_nonneg hx hv₀T) (hpos v₀ hv₀).le
  have hcoef : ∀ v ∈ T, 0 ≤ weights T x v - s * weights T p v := fun v hv => by
    by_cases hva : v = a
    · rw [hva, hpa, mul_zero, sub_zero]
      exact weights_nonneg hx ha
    · have h := hmin v (Finset.mem_erase.mpr ⟨hva, hv⟩)
      rw [le_div_iff₀ (hpos v (Finset.mem_erase.mpr ⟨hva, hv⟩))] at h
      linarith
  have hcoef₀ : weights T x v₀ - s * weights T p v₀ = 0 := by
    rw [hs, div_mul_cancel₀ _ (hpos v₀ hv₀).ne', sub_self]
  have hpv₀ : p ∉ T.erase v₀ := notMem_erase_of_mem_openSimplex_erase hT hp hv₀
  have hsumT : ∑ v ∈ T, (weights T x v - s * weights T p v) = 1 - s := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hx, sum_weights hpT, mul_one]
  have hsum_erase : ∑ v ∈ T.erase v₀, (weights T x v - s * weights T p v) = 1 - s := by
    rw [← hsumT, ← Finset.add_sum_erase T _ hv₀T, hcoef₀, zero_add]
  have hsmulT : ∑ v ∈ T, (weights T x v - s * weights T p v) • v = x - s • p := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_weights_smul hx, sum_weights_smul hpT]
  have hsmul_erase : ∑ v ∈ T.erase v₀, (weights T x v - s * weights T p v) • v = x - s • p := by
    rw [← hsmulT, ← Finset.add_sum_erase T _ hv₀T, hcoef₀, zero_smul, zero_add]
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
      exact hcoef u (Finset.mem_of_mem_erase h)
  · rw [Finset.sum_insert hpv₀, hcp, Finset.sum_congr rfl hcu, hsum_erase]
    ring
  · rw [Finset.sum_insert hpv₀, hcp, Finset.sum_congr rfl fun u hu => by rw [hcu u hu],
      hsmul_erase]
    abel

end Facet

section FarComplex

variable [DecidableEq E] {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E}
  (ha : a ∈ T)
include hT ha

omit [DecidableEq E] in
theorem singleton_apex_mem_simplexBoundary_faces (hcard : 2 ≤ T.card) :
    ({a} : Finset E) ∈ (simplexBoundary T hT).faces := by
  refine ⟨Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty a, fun h => ?_⟩
  have hc := congrArg Finset.card h
  rw [Finset.card_singleton] at hc
  omega

theorem closedStar_simplexBoundary_apex (hcard : 2 ≤ T.card) :
    closedStar (simplexBoundary T hT) a =
      ⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨⟨hsT, -, hsT'⟩, has⟩, hxs⟩ := mem_iUnion₂.mp hx
    have haS : a ∈ s := mem_of_mem_convexHull_of_affineIndependent hT hsT ha has
    obtain ⟨v, hvT, hvs⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsT, hsT'⟩)
    have hva : v ≠ a := fun h => hvs (h ▸ haS)
    refine mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hva, hvT⟩, ?_⟩
    refine convexHull_mono (Finset.coe_subset.mpr fun u hu => ?_) hxs
    exact Finset.mem_erase.mpr ⟨fun h => hvs (h ▸ hu), hsT hu⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨T.erase v,
      ⟨erase_mem_simplexBoundary_faces hT hcard (Finset.mem_of_mem_erase hv), ?_⟩, hxv⟩
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hv).symm, ha⟩))

theorem geometricLink_simplexBoundary_apex :
    SimplicialComplex.geometricLink (simplexBoundary T hT) {a} =
      simplexBoundary (T.erase a) (affineIndependent_of_subset hT (Finset.erase_subset a T)) := by
  ext τ
  rw [SimplicialComplex.mem_geometricLink_singleton, mem_simplexBoundary_faces_iff,
    mem_simplexBoundary_faces_iff]
  constructor
  · rintro ⟨hne, haτ, hsub, -, hneT⟩
    refine ⟨fun u hu => Finset.mem_erase.mpr ⟨fun h => haτ (h ▸ hu),
      hsub (Finset.mem_insert_of_mem hu)⟩, hne, fun h => hneT ?_⟩
    rw [h, Finset.insert_erase ha]
  · rintro ⟨hsub, hne, hneF⟩
    have haτ : a ∉ τ := fun h => Finset.notMem_erase a T (hsub h)
    refine ⟨hne, haτ, Finset.insert_subset ha (hsub.trans (Finset.erase_subset a T)),
      Finset.insert_nonempty _ _, fun h => hneF ?_⟩
    rw [← h, Finset.erase_insert haτ]

theorem isPLBall_far [FiniteDimensional ℝ E] {n : ℕ} (hcard : T.card = n + 2) :
    IsPLBall n (⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E)) := by
  have hcard2 : 2 ≤ T.card := by omega
  have hcardF : (T.erase a).card = n + 1 := by
    have h1 := Finset.card_erase_of_mem ha
    omega
  cases n with
  | zero =>
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcardF
    have hv₀T : v₀ ∈ T := Finset.mem_of_mem_erase (hv₀ ▸ Finset.mem_singleton_self v₀)
    rw [hv₀, Finset.set_biUnion_singleton]
    refine isPLBall_convexHull_of_affineIndependent _
      (affineIndependent_of_subset hT (Finset.erase_subset v₀ T)) ?_
    have h1 := Finset.card_erase_of_mem hv₀T
    omega
  | succ m =>
    rw [← closedStar_simplexBoundary_apex hT ha hcard2]
    have hfin := (simplexBoundary_faces_finite T hT).to_subtype
    refine isPLBall_closedStar (simplexBoundary T hT)
      (singleton_apex_mem_simplexBoundary_faces hT ha hcard2) ?_
    rw [geometricLink_simplexBoundary_apex hT ha, simplexBoundary_space (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T)) (by omega)]
    exact isPLSphere_biUnion_erase (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T)) (by omega)

theorem isConeBase_far {p : E} (hp : p ∈ openSimplex (T.erase a)) (hcard : 2 ≤ T.card) :
    IsConeBase p (starComplex (simplexBoundary T hT) a) where
  notMem_space := by
    rw [starComplex_space _ _ (singleton_apex_mem_simplexBoundary_faces hT ha hcard),
      closedStar_simplexBoundary_apex hT ha hcard]
    exact notMem_far_of_mem_openSimplex_erase hT hp
  indep := by
    rintro σ ⟨hσ, hsub, -, hne⟩
    obtain ⟨v, hvT, hvσ⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hva : v ≠ a := fun h => hvσ (h ▸ Finset.mem_insert_self a σ)
    have hσv : σ ⊆ T.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hvσ (h ▸ Finset.mem_insert_of_mem hu), hσ.1 hu⟩
    refine (affineIndependent_insert_erase_far hT hp (Finset.mem_erase.mpr ⟨hva, hvT⟩)).mono
      (t := ((insert p (T.erase v) : Finset E) : Set E)) ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset_insert (Finset.coe_subset.mpr hσv)
  radial := by
    rw [starComplex_space _ _ (singleton_apex_mem_simplexBoundary_faces hT ha hcard),
      closedStar_simplexBoundary_apex hT ha hcard]
    exact isRadiallyInjective_far hT hp

theorem starComplex_simplexBoundary_apex_space (hcard : 2 ≤ T.card) :
    (starComplex (simplexBoundary T hT) a).space =
      ⋃ v ∈ T.erase a, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  rw [starComplex_space _ _ (singleton_apex_mem_simplexBoundary_faces hT ha hcard),
    closedStar_simplexBoundary_apex hT ha hcard]

omit ha in
theorem starComplex_simplexBoundary_apex_faces_finite :
    (starComplex (simplexBoundary T hT) a).faces.Finite :=
  (simplexBoundary_faces_finite T hT).subset (starComplex_faces_subset _ _)

end FarComplex

section HalfSimplex

theorem exists_openSimplex_nhds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) (hn : Module.finrank ℝ F = n) (p : F) {U : Set F}
    (hU : U ∈ 𝓝 p) :
    ∃ T : Finset F, AffineIndependent ℝ ((↑) : T → F) ∧ T.card = n + 1 ∧ p ∈ openSimplex T ∧
      convexHull ℝ (T : Set F) ⊆ U ∧ convexHull ℝ (T : Set F) ∈ 𝓝 p := by
  classical
  cases n with
  | zero =>
    have hsub : Subsingleton F :=
      ⟨fun x y => ((finrank_zero_iff_forall_zero.mp hn) x).trans
        ((finrank_zero_iff_forall_zero.mp hn) y).symm⟩
    have hsub' : Subsingleton {x // x ∈ ({p} : Finset F)} :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    have huniv : convexHull ℝ (({p} : Finset F) : Set F) = univ :=
      eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x p]
        exact subset_convexHull ℝ _ (by simp)
    refine ⟨{p}, affineIndependent_of_subsingleton ℝ _, Finset.card_singleton p,
      ⟨fun _ => 1, by simp, by simp, by simp⟩, ?_, ?_⟩
    · rw [huniv]
      intro x _
      rw [Subsingleton.elim x p]
      exact mem_of_mem_nhds hU
    · rw [huniv]
      exact Filter.univ_mem
  | succ m => exact exists_affineIndependent_openSimplex_subset hn p hU

theorem exists_halfSimplex [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {p : E} (hp : ℓ p = 0) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ (T : Finset E) (a : E), AffineIndependent ℝ ((↑) : T → E) ∧ T.card = n + 2 ∧ a ∈ T ∧
      p ∈ openSimplex (T.erase a) ∧ convexHull ℝ (T : Set E) ⊆ U ∧
      convexHull ℝ (T : Set E) ⊆ {x | 0 ≤ ℓ x} ∧
      convexHull ℝ (T : Set E) ∈ 𝓝[{x | 0 ≤ ℓ x}] p := by
  classical
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hℓ
  rw [LinearMap.zero_apply] at hx₀
  set e₀ : E := (ℓ x₀)⁻¹ • x₀ with he₀
  have hℓe₀ : ℓ e₀ = 1 := by rw [he₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀]
  have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr fun c =>
    ⟨c • e₀, by rw [map_smul, hℓe₀, smul_eq_mul, mul_one]⟩
  have hfinW : Module.finrank ℝ (LinearMap.ker ℓ) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, hn] at h
    omega
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨F', hF', hcardF', h0F', hF'ball, hF'nhds⟩ := exists_openSimplex_nhds n hfinW
    (0 : LinearMap.ker ℓ) (Metric.ball_mem_nhds (0 : LinearMap.ker ℓ) (half_pos hr))
  let A : LinearMap.ker ℓ →ᵃ[ℝ] E :=
    (LinearMap.ker ℓ).subtype.toAffineMap + AffineMap.const ℝ (LinearMap.ker ℓ) p
  have hA : ∀ w : LinearMap.ker ℓ, A w = p + w := fun w => by
    simp only [A, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      Submodule.coe_subtype, AffineMap.const_apply, add_comm]
  have hAinj : Function.Injective A := fun w w' h => by
    rw [hA, hA] at h
    exact Subtype.ext (add_left_cancel h)
  set F : Finset E := F'.image A with hFdef
  have hFind : AffineIndependent ℝ ((↑) : F → E) :=
    affineIndependent_image_of_injOn_convexHull A hF' hAinj.injOn
  have hcardF : F.card = n + 1 := by
    rw [hFdef, Finset.card_image_of_injective _ hAinj, hcardF']
  have hpF : p ∈ openSimplex F := by
    obtain ⟨w, hwpos, hwsum, hwzero⟩ := h0F'
    rw [hFdef, mem_openSimplex_image_iff hAinj.injOn]
    refine ⟨w, hwpos, hwsum, ?_⟩
    rw [← affineMap_apply_sum_smul_comp A (fun v => v) hwsum, hwzero, hA, Submodule.coe_zero,
      add_zero]
  set ε : ℝ := r / (2 * (‖e₀‖ + 1)) with hε
  have hεpos : 0 < ε := div_pos hr (by positivity)
  set a : E := p + ε • e₀ with ha
  have hℓa : ℓ a = ε := by
    rw [ha, map_add, hp, map_smul, hℓe₀, smul_eq_mul, mul_one, zero_add]
  have hℓF : ∀ x ∈ F, ℓ x = 0 := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hA, map_add, hp, zero_add]
    exact LinearMap.mem_ker.mp w.2
  have haF : a ∉ F := fun h => by
    have := hℓF a h
    rw [hℓa] at this
    exact hεpos.ne' this
  set T : Finset E := insert a F with hTdef
  have hTind : AffineIndependent ℝ ((↑) : T → E) := by
    rw [hTdef, affineIndependent_insert_iff haF hFind]
    rintro ⟨c, -, hca⟩
    have h0 : ℓ a = 0 := by
      rw [← hca, map_sum]
      exact Finset.sum_eq_zero fun v hv => by rw [map_smul, hℓF v hv, smul_zero]
    rw [hℓa] at h0
    exact hεpos.ne' h0
  have hcardT : T.card = n + 2 := by
    rw [hTdef, Finset.card_insert_of_notMem haF, hcardF]
  have haT : a ∈ T := Finset.mem_insert_self a F
  have hTerase : T.erase a = F := by rw [hTdef, Finset.erase_insert haF]
  have haconv : a ∈ convexHull ℝ (T : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.mpr haT)
  have hFconv : convexHull ℝ (F : Set E) ⊆ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert a F))
  refine ⟨T, a, hTind, hcardT, haT, by rw [hTerase]; exact hpF, ?_, ?_, ?_⟩
  · refine (convexHull_min ?_ (convex_ball p r)).trans hrU
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with h | h
    · rw [h, ha, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hεpos.le]
      calc ε * ‖e₀‖ ≤ ε * (‖e₀‖ + 1) := by nlinarith [norm_nonneg e₀]
        _ = r / 2 := by
          rw [hε]
          field_simp
        _ < r := half_lt_self hr
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      rw [hA, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hwball := hF'ball (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
      rw [Metric.mem_ball, dist_zero_right] at hwball
      exact lt_trans hwball (half_lt_self hr)
  · refine convexHull_subset_nonneg ℓ fun u hu => ?_
    rcases Finset.mem_insert.mp hu with h | h
    · rw [h, hℓa]
      exact hεpos.le
    · rw [hℓF u h]
  · obtain ⟨r', hr', hr'F⟩ := Metric.mem_nhds_iff.mp hF'nhds
    let π : E → LinearMap.ker ℓ := fun x => ⟨x - ℓ x • e₀, by
      rw [LinearMap.mem_ker, map_sub, map_smul, hℓe₀, smul_eq_mul, mul_one, sub_self]⟩
    have hℓcont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
    have hπcont : Continuous π :=
      Continuous.subtype_mk (continuous_id.sub (hℓcont.smul continuous_const)) _
    have hπ0 : π 0 = 0 := Subtype.ext (by simp [π])
    have hπval : ∀ x, ((π x : LinearMap.ker ℓ) : E) = x - ℓ x • e₀ := fun x => rfl
    let V : Set E := {x | ‖π (x - p)‖ < r' / 2} ∩ {x | ℓ (x - p) < ε / 2}
    have hVopen : IsOpen V := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt (hπcont.comp (continuous_id.sub continuous_const)).norm continuous_const
      · exact isOpen_lt (hℓcont.comp (continuous_id.sub continuous_const)) continuous_const
    have hpV : p ∈ V := by
      refine ⟨?_, ?_⟩
      · change ‖π (p - p)‖ < r' / 2
        rw [sub_self, hπ0, norm_zero]
        exact half_pos hr'
      · change ℓ (p - p) < ε / 2
        rw [sub_self, map_zero]
        exact half_pos hεpos
    refine mem_nhdsWithin.mpr ⟨V, hVopen, hpV, ?_⟩
    rintro x ⟨⟨hx1, hx2⟩, hx0⟩
    change ‖π (x - p)‖ < r' / 2 at hx1
    change ℓ (x - p) < ε / 2 at hx2
    change 0 ≤ ℓ x at hx0
    have ht0 : 0 ≤ ℓ (x - p) := by
      rw [map_sub, hp, sub_zero]
      exact hx0
    set s : ℝ := ℓ (x - p) / ε with hs
    have hs0 : 0 ≤ s := div_nonneg ht0 hεpos.le
    have hs1 : s < 1 / 2 := by
      rw [hs, div_lt_iff₀ hεpos]
      linarith
    have h1s : 0 < 1 - s := by linarith
    have hts : ℓ (x - p) = s * ε := by rw [hs, div_mul_cancel₀ _ hεpos.ne']
    have hwz : (1 - s)⁻¹ • π (x - p) ∈ convexHull ℝ (F' : Set (LinearMap.ker ℓ)) := by
      refine hr'F ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1s.le)]
      have hinv : (1 - s)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1s (by norm_num)]
        linarith
      calc (1 - s)⁻¹ * ‖π (x - p)‖ ≤ 2 * ‖π (x - p)‖ := by nlinarith [norm_nonneg (π (x - p))]
        _ < 2 * (r' / 2) := by nlinarith
        _ = r' := by ring
    have hz : A ((1 - s)⁻¹ • π (x - p)) ∈ convexHull ℝ (F : Set E) := by
      rw [hFdef, Finset.coe_image, ← AffineMap.image_convexHull]
      exact ⟨_, hwz, rfl⟩
    have hxcombo : x = (1 - s) • A ((1 - s)⁻¹ • π (x - p)) + s • a := by
      clear_value e₀
      rw [hA, ha, Submodule.coe_smul, hπval, map_sub, hp, sub_zero]
      have hℓx : ℓ x = s * ε := by
        rw [← hts, map_sub, hp, sub_zero]
      rw [hℓx, smul_add, smul_smul, mul_inv_cancel₀ h1s.ne', one_smul, smul_add, smul_smul,
        sub_smul, one_smul]
      abel
    rw [hxcombo]
    exact (convex_convexHull ℝ _) (hFconv hz) haconv h1s.le hs0 (by ring)

end HalfSimplex

section Cover

variable [DecidableEq E]

theorem exists_facet_convexHull_insert_subset_far (K : Geometry.SimplicialComplex ℝ E)
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E} (ha : a ∈ T) {p : E}
    (hp : p ∈ openSimplex (T.erase a)) (hTnhds : convexHull ℝ (T : Set E) ∈ 𝓝[K.space] p)
    (hunion : ∀ v ∈ T.erase a, convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) =
      ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆
        convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E)}, convexHull ℝ (s : Set E))
    {σ : Finset E} (hins : insert p σ ∈ K.faces) :
    ∃ v ∈ T.erase a, convexHull ℝ ((insert p σ : Finset E) : Set E) ⊆
      convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) := by
  set c := (insert p σ).centroid ℝ id with hc
  have hcopen : c ∈ openSimplex (insert p σ) :=
    centroid_mem_openSimplex (Finset.insert_nonempty p σ)
  have hcconv : c ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    openSimplex_subset_convexHull _ hcopen
  have hpconv : p ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))
  have hsegK : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p + t • (c - p) ∈ K.space := fun t ht0 ht1 => by
    refine K.convexHull_subset_space hins ?_
    rw [add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpconv hcconv (by linarith) ht0 (by ring)
  have htend : Filter.Tendsto (fun t : ℝ => p + t • (c - p)) (𝓝[>] 0) (𝓝[K.space] p) := by
    have hcont : Continuous fun t : ℝ => p + t • (c - p) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : Filter.Tendsto (fun t : ℝ => p + t • (c - p)) (𝓝[>] 0) (𝓝 p) := by
      have := hcont.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hsegK t ht.1.le ht.2.le
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      p + t • (c - p) ∈ convexHull ℝ (T : Set E) ∧ t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [htend.eventually_mem hTnhds, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 h2
      using ⟨h1, h2⟩
  obtain ⟨t, hxt, ht0, ht1⟩ := hev.exists
  have hxconv : p + t • (c - p) ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) := by
    rw [add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpconv hcconv (by linarith) ht0.le (by ring)
  have hxopen : p + t • (c - p) ∈ openSimplex (insert p σ) := by
    rw [mem_openSimplex_self_iff (K.indep hins) hxconv]
    intro u hu
    rw [add_smul_sub_eq_combo, weights_combo (K.indep hins) hpconv hcconv (by linarith) ht0.le
      (by ring) u hu]
    have h1 := weights_nonneg hpconv hu
    have h2 := (mem_openSimplex_self_iff (K.indep hins) hcconv).mp hcopen u hu
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) h1, mul_pos ht0 h2]
  obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase_far hT ha hp hxt
  refine ⟨v, hv, ?_⟩
  rw [hunion v hv] at hxv
  obtain ⟨s, ⟨hs, hsQ⟩, hxs⟩ := mem_iUnion₂.mp hxv
  have hsub : insert p σ ⊆ s :=
    face_subset_of_mem_openSimplex_of_mem_convexHull K hins hs hxopen hxs
  exact (convexHull_mono (Finset.coe_subset.mpr hsub)).trans hsQ

end Cover

theorem isPLBall_geometricLink_of_halfSpace [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hpℓ : ℓ p = 0)
    (hK : ∃ V ∈ 𝓝 p, K.space ∩ V = {x | 0 ≤ ℓ x} ∩ V) :
    IsPLBall n (SimplicialComplex.geometricLink K {p}).space := by
  classical
  obtain ⟨V, hV, hKV⟩ := hK
  obtain ⟨Vo, hVoV, hVo, hpVo⟩ := _root_.mem_nhds_iff.mp hV
  obtain ⟨O, hO, hpO, hOstar⟩ := mem_nhdsWithin.mp (closedStar_mem_nhdsWithin K p)
  obtain ⟨T, a, hT, hcard, ha, hpT, hTU, hTH, hTnhds⟩ :=
    exists_halfSimplex hn ℓ hℓ hpℓ (Filter.inter_mem (hO.mem_nhds hpO) (hVo.mem_nhds hpVo))
  have hcard2 : 2 ≤ T.card := by omega
  have hTstar : convexHull ℝ (T : Set E) ⊆ closedStar K p := by
    intro x hx
    have hxOV := hTU hx
    have hxK : x ∈ K.space := by
      have hmem : x ∈ {x | 0 ≤ ℓ x} ∩ V := ⟨hTH hx, hVoV hxOV.2⟩
      rw [← hKV] at hmem
      exact hmem.1
    exact hOstar ⟨hxOV.1, hxK⟩
  have hTK : convexHull ℝ (T : Set E) ⊆ K.space := hTstar.trans (closedStar_subset_space K p)
  have hTnhdsK : convexHull ℝ (T : Set E) ∈ 𝓝[K.space] p := by
    obtain ⟨W, hW, hpW, hWT⟩ := mem_nhdsWithin.mp hTnhds
    refine mem_nhdsWithin.mpr ⟨W ∩ Vo, hW.inter hVo, ⟨hpW, hpVo⟩, ?_⟩
    rintro x ⟨⟨hxW, hxVo⟩, hxK⟩
    have hmem : x ∈ K.space ∩ V := ⟨hxK, hVoV hxVo⟩
    rw [hKV] at hmem
    exact hWT ⟨hxW, hmem.1⟩
  have hpconvT : p ∈ convexHull ℝ (T : Set E) := mem_convexHull_of_mem_openSimplex_erase hpT
  have hconeT : ∀ v ∈ T.erase a, convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) ⊆
      convexHull ℝ (T : Set E) := by
    intro v hv
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro u hu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with h | h
    · rw [h]
      exact hpconvT
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase h))
  let Q : T.erase a → Set E := fun v =>
    convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E)
  have hQ : ∀ v, IsPolyhedron (Q v) := fun v =>
    isPolyhedron_convexHull_of_affineIndependent _ (affineIndependent_insert_erase_far hT hpT v.2)
  have hQK : ∀ v, Q v ⊆ K.space := fun v => (hconeT v v.2).trans hTK
  obtain ⟨K'', hK'', hfin'', hunion⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  have : Finite K''.faces := hfin''.to_subtype
  have hp'' : {p} ∈ K''.faces := hK''.singleton_mem hp
  obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_geometricLink_of_isSubdivision hK'' hp
  refine IsPLBall.of_isPLHomeomorphOn ?_ hg
  have hfinFar := (starComplex_simplexBoundary_apex_faces_finite hT (a := a)).to_subtype
  have hray : IsRadiallyInjective p (starComplex (simplexBoundary T hT) a).space := by
    rw [starComplex_simplexBoundary_apex_space hT ha hcard2]
    exact isRadiallyInjective_far hT hpT
  have hadapt : ∀ σ ∈ (SimplicialComplex.geometricLink K'' {p}).faces,
      ∃ τ ∈ (starComplex (simplexBoundary T hT) a).faces, ∀ w ∈ σ,
        ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E) := by
    intro σ hσ
    obtain ⟨-, hpσ, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K'' p σ).mp hσ
    obtain ⟨v, hv, hsub⟩ := exists_facet_convexHull_insert_subset_far K'' hT ha hpT
      (by rw [hK''.space_eq]; exact hTnhdsK) (fun v hv => hunion ⟨v, hv⟩) hins
    refine ⟨T.erase v, ⟨erase_mem_simplexBoundary_faces hT hcard2 (Finset.mem_of_mem_erase hv), ?_⟩,
      fun w hw => ?_⟩
    · rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hv).symm, ha⟩)]
      exact erase_mem_simplexBoundary_faces hT hcard2 (Finset.mem_of_mem_erase hv)
    · have hwmem : w ∈ convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) :=
        hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      exact exists_ray_mem_convexHull_of_mem_convexHull_insert hwmem (ne_of_mem_of_not_mem hw hpσ)
  have hsurj : ∀ x ∈ (starComplex (simplexBoundary T hT) a).space,
      ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ (SimplicialComplex.geometricLink K'' {p}).space := by
    intro x hx
    rw [starComplex_simplexBoundary_apex_space hT ha hcard2] at hx
    have hxp : x ≠ p := fun h => notMem_far_of_mem_openSimplex_erase hT hpT (h ▸ hx)
    have hxT : x ∈ convexHull ℝ (T : Set E) := by
      obtain ⟨v, -, hxv⟩ := mem_iUnion₂.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hxv
    refine exists_ray_mem_geometricLink_space K'' hp'' (fun t ht0 ht1 => ?_) hxp
    rw [hK''.space_eq]
    refine hTK ?_
    rw [add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpconvT hxT (by linarith) ht0.le (by ring)
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_of_radial p (starComplex (simplexBoundary T hT) a)
    (SimplicialComplex.geometricLink K'' {p}) hray (isConeBase_geometricLink K'') hadapt hsurj
  refine IsPLBall.of_isPLHomeomorphOn ?_ hf.symm
  rw [starComplex_simplexBoundary_apex_space hT ha hcard2]
  exact isPLBall_far hT ha hcard

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_LinkHalfSpace


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex ====
section Mod_SimplexComplex
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Simplex

variable (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))

def simplexComplex : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ s ⊆ T}
  isRelLowerSet_faces := by
    rintro s ⟨hne, hsT⟩
    exact ⟨hne, fun t hts ht => ⟨ht, hts.trans hsT⟩⟩
  indep hs := affineIndependent_of_subset hT hs.2
  inter_subset_convexHull hs ht := convexHull_inter_subset_of_affineIndependent hT hs.2 ht.2

theorem mem_simplexComplex_faces_iff {s : Finset E} :
    s ∈ (simplexComplex T hT).faces ↔ s.Nonempty ∧ s ⊆ T := Iff.rfl

theorem simplexComplex_faces_finite : (simplexComplex T hT).faces.Finite :=
  (Set.toFinite (T.powerset : Set (Finset E))).subset fun _ hs =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr hs.2)

theorem simplexComplex_space (hne : T.Nonempty) :
    (simplexComplex T hT).space = convexHull ℝ (T : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := (simplexComplex T hT).mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs
  · exact (simplexComplex T hT).convexHull_subset_space ⟨hne, subset_rfl⟩

theorem simplexComplex_space_subset : (simplexComplex T hT).space ⊆ convexHull ℝ (T : Set E) := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (simplexComplex T hT).mem_space_iff.mp hx
  exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs

theorem simplexBoundary_faces_subset_simplexComplex :
    (simplexBoundary T hT).faces ⊆ (simplexComplex T hT).faces := fun _ hs => ⟨hs.2.1, hs.1⟩

theorem isConeBase_simplexComplex [DecidableEq E] {p : E} (hpT : p ∉ T)
    (hpind : AffineIndependent ℝ ((↑) : {x // x ∈ (insert p T : Finset E)} → E)) :
    IsConeBase p (simplexComplex T hT) where
  notMem_space := fun hp =>
    notMem_convexHull_of_affineIndependent_insert hpT hpind (simplexComplex_space_subset T hT hp)
  indep := by
    rintro σ ⟨-, hσT⟩
    refine hpind.mono (t := ((insert p T : Finset E) : Set E)) ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset_insert (Finset.coe_subset.mpr hσT)
  radial := by
    intro x hx y hy t ht hyx
    have hxT : x ∈ convexHull ℝ (T : Set E) := simplexComplex_space_subset T hT hx
    have hyT : y ∈ convexHull ℝ (T : Set E) := simplexComplex_space_subset T hT hy
    by_contra hne
    have ht1 : t ≠ 1 := fun h => hne (by rw [hyx, h, one_smul, add_sub_cancel])
    have h1t : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    obtain ⟨a, -, ha1, hax⟩ := mem_convexHull_iff_exists_weights.mp hxT
    obtain ⟨b, -, hb1, hby⟩ := mem_convexHull_iff_exists_weights.mp hyT
    refine (affineIndependent_insert_iff hpT hT).mp hpind ⟨fun v => (b v - t * a v) / (1 - t), ?_,
        ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ha1, hb1, mul_one,
        div_self h1t]
    · calc ∑ v ∈ T, ((b v - t * a v) / (1 - t)) • v
          = (1 - t)⁻¹ • (∑ v ∈ T, b v • v - t • ∑ v ∈ T, a v • v) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [div_eq_inv_mul, mul_smul, sub_smul, mul_smul]
        _ = p := by
            rw [hby, hax, hyx]
            have hcombo : p + t • (x - p) - t • x = (1 - t) • p := by
              rw [smul_sub, sub_smul, one_smul]
              abel
            rw [hcombo, smul_smul, inv_mul_cancel₀ h1t, one_smul]

end Simplex

theorem IsConeBase.isPLBall_of_isPLBall [FiniteDimensional ℝ E] [DecidableEq E] {p : E}
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsConeBase p L) {n : ℕ}
    (hB : IsPLBall n L.space) : IsPLBall (n + 1) (coneComplex hL).space := by
  classical
  let q : Fin (n + 2) → ℝ := Pi.single 0 1
  have hq : q ∈ stdVertices n := by
    rw [stdVertices]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have hT₀ : AffineIndependent ℝ ((↑) : (stdVertices n).erase q → Fin (n + 2) → ℝ) :=
    affineIndependent_of_subset (stdVertices_affineIndependent n) (Finset.erase_subset q _)
  have hqT₀ : q ∉ (stdVertices n).erase q := Finset.notMem_erase q _
  have hins : insert q ((stdVertices n).erase q) = stdVertices n := Finset.insert_erase hq
  have hind : AffineIndependent ℝ
      ((↑) : {x // x ∈ (insert q ((stdVertices n).erase q) : Finset (Fin (n + 2) → ℝ))} →
        Fin (n + 2) → ℝ) := by
    rw [hins]
    exact stdVertices_affineIndependent n
  have hcard : ((stdVertices n).erase q).card = n + 1 := by
    have h1 := Finset.card_erase_of_mem hq
    have h2 := card_stdVertices n
    omega
  have hne : ((stdVertices n).erase q).Nonempty := Finset.card_pos.mp (by omega)
  have hcone := isConeBase_simplexComplex _ hT₀ hqT₀ hind
  have hfin := (simplexComplex_faces_finite _ hT₀).to_subtype
  have hball : IsPLBall n (simplexComplex _ hT₀).space := by
    rw [simplexComplex_space _ hT₀ hne]
    exact isPLBall_convexHull_of_affineIndependent _ hT₀ hcard
  obtain ⟨f, hf⟩ := hB
  obtain ⟨f₀, hf₀⟩ := hball
  obtain ⟨g, hg, -, -, -⟩ := exists_isPLHomeomorphOn_coneComplex hL hcone (hf.symm.trans hf₀)
  have hspace' : (coneComplex hcone).space =
      convexHull ℝ ((insert q ((stdVertices n).erase q) : Finset (Fin (n + 2) → ℝ)) :
        Set (Fin (n + 2) → ℝ)) := by
    ext x
    rw [mem_coneComplex_space_iff, simplexComplex_space _ hT₀ hne]
    constructor
    · rintro (rfl | ⟨z, hz, s, hs0, hs1, rfl⟩)
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self q _))
      · exact mem_convexHull_insert_of_combo hz hs0.le hs1
    · intro hx
      rcases exists_combo_of_mem_convexHull_insert hqT₀ hx with h | ⟨z, hz, s, hs0, hs1, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, hz, s, hs0, hs1, h⟩
  have hspace : (coneComplex hcone).space = stdSimplex ℝ (Fin (n + 2)) := by
    rw [hspace', hins, convexHull_stdVertices]
  rw [hspace] at hg
  exact ⟨_, hg.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplexComplex


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.SimplexAvoiding ====
section Mod_SimplexAvoiding
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nonempty_of_mem_openSimplex {s : Finset E} {p : E} (hp : p ∈ openSimplex s) :
    s.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨w, -, hw1, -⟩ := hp
  rw [h, Finset.sum_empty] at hw1
  exact zero_ne_one hw1

section Avoiding

variable (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (A : Finset (Finset E))

def simplexAvoiding : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ s ⊆ T ∧ ∀ σ ∈ A, ¬ σ ⊆ s}
  isRelLowerSet_faces := by
    rintro s ⟨hne, hsT, hA⟩
    exact ⟨hne, fun t hts ht => ⟨ht, hts.trans hsT, fun σ hσ hσt => hA σ hσ (hσt.trans hts)⟩⟩
  indep hs := affineIndependent_of_subset hT hs.2.1
  inter_subset_convexHull hs ht := convexHull_inter_subset_of_affineIndependent hT hs.2.1 ht.2.1

theorem mem_simplexAvoiding_faces_iff {s : Finset E} :
    s ∈ (simplexAvoiding T hT A).faces ↔ s.Nonempty ∧ s ⊆ T ∧ ∀ σ ∈ A, ¬ σ ⊆ s := Iff.rfl

theorem simplexAvoiding_faces_subset :
    (simplexAvoiding T hT A).faces ⊆ (simplexComplex T hT).faces := fun _ hs => ⟨hs.1, hs.2.1⟩

theorem simplexAvoiding_faces_finite : (simplexAvoiding T hT A).faces.Finite :=
  (simplexComplex_faces_finite T hT).subset (simplexAvoiding_faces_subset T hT A)

theorem simplexAvoiding_faces_mono {B : Finset (Finset E)} (hAB : A ⊆ B) :
    (simplexAvoiding T hT B).faces ⊆ (simplexAvoiding T hT A).faces :=
  fun _ hs => ⟨hs.1, hs.2.1, fun σ hσ => hs.2.2 σ (hAB hσ)⟩

theorem simplexAvoiding_space_subset :
    (simplexAvoiding T hT A).space ⊆ convexHull ℝ (T : Set E) := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (simplexAvoiding T hT A).mem_space_iff.mp hx
  exact convexHull_mono (Finset.coe_subset.mpr hs.2.1) hxs

theorem simplexAvoiding_singleton_self : simplexAvoiding T hT {T} = simplexBoundary T hT := by
  ext s
  rw [mem_simplexAvoiding_faces_iff, mem_simplexBoundary_faces_iff]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨hne, hsT, hTs⟩
    refine ⟨hsT, hne, fun h => hTs ?_⟩
    subst h
    exact Finset.Subset.refl _
  · rintro ⟨hsT, hne, hsT'⟩
    exact ⟨hne, hsT, fun h => hsT' (Finset.Subset.antisymm hsT h)⟩

end Avoiding

section Weights

variable {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))

include hT

theorem weights_pos_of_mem_openSimplex_of_subset {σ₀ : Finset E} (hσ₀T : σ₀ ⊆ T) {p : E}
    (hp : p ∈ openSimplex σ₀) {v : E} (hv : v ∈ σ₀) : 0 < weights T p v := by
  have hpσ : p ∈ convexHull ℝ (σ₀ : Set E) := openSimplex_subset_convexHull _ hp
  have hpos := (mem_openSimplex_self_iff (affineIndependent_of_subset hT hσ₀T) hpσ).mp hp v hv
  rwa [← weights_eq_of_subset_of_mem hT hσ₀T hpσ hv] at hpos

theorem exists_mem_convexHull_insert_erase_of_mem_openSimplex [DecidableEq E] {σ₀ : Finset E}
    (hσ₀T : σ₀ ⊆ T)
    {p : E} (hp : p ∈ openSimplex σ₀) {x : E} (hx : x ∈ convexHull ℝ (T : Set E)) :
    ∃ v ∈ σ₀, x ∈ convexHull ℝ ((insert p (T.erase v) : Finset E) : Set E) := by
  have hpσ : p ∈ convexHull ℝ (σ₀ : Set E) := openSimplex_subset_convexHull _ hp
  have hpT : p ∈ convexHull ℝ (T : Set E) := convexHull_mono (Finset.coe_subset.mpr hσ₀T) hpσ
  have hpos : ∀ v ∈ σ₀, 0 < weights T p v := fun v hv =>
    weights_pos_of_mem_openSimplex_of_subset hT hσ₀T hp hv
  have hzero : ∀ v ∈ T, v ∉ σ₀ → weights T p v = 0 := fun v hv hvσ =>
    weights_eq_zero_of_subset_of_notMem hT hσ₀T hpσ hv hvσ
  have hne : σ₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, convexHull_empty] at hpσ
    exact hpσ
  obtain ⟨v₀, hv₀, hmin⟩ :=
    Finset.exists_min_image σ₀ (fun v => weights T x v / weights T p v) hne
  set s : ℝ := weights T x v₀ / weights T p v₀ with hs
  have hv₀T : v₀ ∈ T := hσ₀T hv₀
  have hs0 : 0 ≤ s := div_nonneg (weights_nonneg hx hv₀T) (hpos v₀ hv₀).le
  have hcoef : ∀ v ∈ T, 0 ≤ weights T x v - s * weights T p v := fun v hv => by
    by_cases hvσ : v ∈ σ₀
    · have h := hmin v hvσ
      rw [le_div_iff₀ (hpos v hvσ)] at h
      linarith
    · rw [hzero v hv hvσ, mul_zero, sub_zero]
      exact weights_nonneg hx hv
  have hcoef₀ : weights T x v₀ - s * weights T p v₀ = 0 := by
    rw [hs, div_mul_cancel₀ _ (hpos v₀ hv₀).ne', sub_self]
  have hpv₀ : p ∉ T.erase v₀ := by
    intro hpv
    have hpT' : p ∈ T := Finset.mem_of_mem_erase hpv
    have h0 : weights T p v₀ = 0 :=
      weights_eq_zero_of_subset_of_notMem hT (Finset.singleton_subset_iff.mpr hpT')
        (subset_convexHull ℝ _ (by simp)) hv₀T
        (fun h => (Finset.mem_erase.mp hpv).1 (Finset.mem_singleton.mp h).symm)
    exact (hpos v₀ hv₀).ne' h0
  have hsumT : ∑ v ∈ T, (weights T x v - s * weights T p v) = 1 - s := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hx, sum_weights hpT, mul_one]
  have hsum_erase : ∑ v ∈ T.erase v₀, (weights T x v - s * weights T p v) = 1 - s := by
    rw [← hsumT, ← Finset.add_sum_erase T _ hv₀T, hcoef₀, zero_add]
  have hsmulT : ∑ v ∈ T, (weights T x v - s * weights T p v) • v = x - s • p := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_weights_smul hx, sum_weights_smul hpT]
  have hsmul_erase : ∑ v ∈ T.erase v₀, (weights T x v - s * weights T p v) • v = x - s • p := by
    rw [← hsmulT, ← Finset.add_sum_erase T _ hv₀T, hcoef₀, zero_smul, zero_add]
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
      exact hcoef u (Finset.mem_of_mem_erase h)
  · rw [Finset.sum_insert hpv₀, hcp, Finset.sum_congr rfl hcu, hsum_erase]
    ring
  · rw [Finset.sum_insert hpv₀, hcp, Finset.sum_congr rfl fun u hu => by rw [hcu u hu],
      hsmul_erase]
    abel

theorem affineIndependent_insert_of_not_subset [DecidableEq E] {σ₀ : Finset E} (hσ₀T : σ₀ ⊆ T)
    {p : E}
    (hp : p ∈ openSimplex σ₀) {s : Finset E} (hsT : s ⊆ T) (hs : ¬ σ₀ ⊆ s) :
    AffineIndependent ℝ ((↑) : {x // x ∈ (insert p s : Finset E)} → E) := by
  obtain ⟨v, hvσ, hvs⟩ := Finset.not_subset.mp hs
  have hpT : p ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hσ₀T) (openSimplex_subset_convexHull _ hp)
  have hpos : 0 < weights T p v := weights_pos_of_mem_openSimplex_of_subset hT hσ₀T hp hvσ
  have hps : p ∉ s := by
    intro hps
    have h0 : weights T p v = 0 :=
      weights_eq_zero_of_subset_of_notMem hT hsT
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hps)) (hσ₀T hvσ) hvs
    exact hpos.ne' h0
  rw [affineIndependent_insert_iff hps (affineIndependent_of_subset hT hsT)]
  rintro ⟨c, hc1, hcp⟩
  have hw : ∀ u ∈ T, weights T p u = if u ∈ s then c u else 0 := by
    refine weights_eq hT hpT ?_ ?_
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsT, hc1]
    · simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsT, hcp]
  have h := hw v (hσ₀T hvσ)
  rw [if_neg hvs] at h
  exact hpos.ne' h

variable {A : Finset (Finset E)} {σ₀ : Finset E} (hσ₀ : σ₀ ∈ A) (hσ₀T : σ₀ ⊆ T) {p : E}
  (hp : p ∈ openSimplex σ₀)

include hσ₀ hσ₀T

theorem exists_weights_eq_zero_of_mem_simplexAvoiding_space {x : E}
    (hx : x ∈ (simplexAvoiding T hT A).space) : ∃ v ∈ σ₀, weights T x v = 0 := by
  obtain ⟨s, ⟨-, hsT, hA⟩, hxs⟩ := (simplexAvoiding T hT A).mem_space_iff.mp hx
  obtain ⟨v, hvσ, hvs⟩ := Finset.not_subset.mp (hA σ₀ hσ₀)
  exact ⟨v, hvσ, weights_eq_zero_of_subset_of_notMem hT hsT hxs (hσ₀T hvσ) hvs⟩

include hp

theorem notMem_simplexAvoiding_space : p ∉ (simplexAvoiding T hT A).space := by
  intro h
  obtain ⟨v, hv, hv0⟩ := exists_weights_eq_zero_of_mem_simplexAvoiding_space hT hσ₀ hσ₀T h
  exact (weights_pos_of_mem_openSimplex_of_subset hT hσ₀T hp hv).ne' hv0

theorem not_radial_lt_one_simplexAvoiding {x y : E} (hx : x ∈ (simplexAvoiding T hT A).space)
    (hy : y ∈ (simplexAvoiding T hT A).space) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hyx : y = p + t • (x - p)) : False := by
  obtain ⟨v, hv, hyv0⟩ := exists_weights_eq_zero_of_mem_simplexAvoiding_space hT hσ₀ hσ₀T hy
  have hxT : x ∈ convexHull ℝ (T : Set E) := simplexAvoiding_space_subset T hT A hx
  have hpT : p ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hσ₀T) (openSimplex_subset_convexHull _ hp)
  have hpv : 0 < weights T p v := weights_pos_of_mem_openSimplex_of_subset hT hσ₀T hp hv
  have hxv : 0 ≤ weights T x v := weights_nonneg hxT (hσ₀T hv)
  have hcombo := weights_combo hT hpT hxT (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring) v
    (hσ₀T hv)
  rw [← add_smul_sub_eq_combo, ← hyx, hyv0] at hcombo
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - t) hpv, mul_nonneg ht0.le hxv]

theorem isRadiallyInjective_simplexAvoiding :
    IsRadiallyInjective p (simplexAvoiding T hT A).space := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with h | h | h
  · exact (not_radial_lt_one_simplexAvoiding hT hσ₀ hσ₀T hp hx hy ht h hyx).elim
  · rw [hyx, h, one_smul, add_sub_cancel]
  · have hxy : x = p + t⁻¹ • (y - p) := by
      rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (not_radial_lt_one_simplexAvoiding hT hσ₀ hσ₀T hp hy hx (inv_pos.mpr ht)
      (inv_lt_one_of_one_lt₀ h) hxy).elim

theorem isConeBase_simplexAvoiding : IsConeBase p (simplexAvoiding T hT A) where
  notMem_space := notMem_simplexAvoiding_space hT hσ₀ hσ₀T hp
  indep s hs := by
    classical
    have h : AffineIndependent ℝ ((↑) : ((insert p s : Finset E) : Set E) → E) :=
      affineIndependent_insert_of_not_subset hT hσ₀T hp hs.2.1 (hs.2.2 σ₀ hσ₀)
    rwa [Finset.coe_insert] at h
  radial := isRadiallyInjective_simplexAvoiding hT hσ₀ hσ₀T hp

end Weights

section Ball

variable {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))

theorem simplexAvoiding_singleton_space [DecidableEq E] (σ₀ : Finset E) :
    (simplexAvoiding T hT {σ₀}).space =
      ⋃ v ∈ σ₀, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion₂]
  constructor
  · rintro ⟨s, ⟨-, hsT, hA⟩, hxs⟩
    obtain ⟨v, hvσ, hvs⟩ := Finset.not_subset.mp (hA σ₀ (Finset.mem_singleton_self σ₀))
    refine ⟨v, hvσ, convexHull_mono (Finset.coe_subset.mpr fun u hu => ?_) hxs⟩
    exact Finset.mem_erase.mpr ⟨fun h => hvs (h ▸ hu), hsT hu⟩
  · rintro ⟨v, hvσ, hxv⟩
    rcases (T.erase v).eq_empty_or_nonempty with h | hne
    · rw [h, Finset.coe_empty, convexHull_empty] at hxv
      exact hxv.elim
    · refine ⟨T.erase v, ⟨hne, Finset.erase_subset v T, ?_⟩, hxv⟩
      simp only [Finset.mem_singleton, forall_eq]
      intro h
      exact Finset.notMem_erase v T (h hvσ)

theorem IsConeBase.of_faces_subset {p : E} {L L' : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) (hL' : L'.faces ⊆ L.faces) : IsConeBase p L' := by
  have hsp : L'.space ⊆ L.space := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := L'.mem_space_iff.mp hx
    exact L.convexHull_subset_space (hL' hs) hxs
  exact ⟨fun hp => h.notMem_space (hsp hp), fun σ hσ => h.indep σ (hL' hσ),
    fun x hx y hy t ht hyx => h.radial x (hsp hx) y (hsp hy) t ht hyx⟩

theorem simplexAvoiding_singleton_eq_coneComplex [DecidableEq E] {σ₀ : Finset E} {a : E}
    (ha : a ∈ T) (haσ : a ∉ σ₀) (hne : σ₀.Nonempty)
    (hL : IsConeBase a
      (simplexAvoiding (T.erase a) (affineIndependent_of_subset hT (Finset.erase_subset a T))
        {σ₀})) :
    simplexAvoiding T hT {σ₀} = coneComplex hL := by
  ext s
  rw [mem_coneComplex_faces_iff]
  simp only [mem_simplexAvoiding_faces_iff, Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨hsne, hsT, hσs⟩
    by_cases has : a ∈ s
    · rcases (s.erase a).eq_empty_or_nonempty with h | h
      · exact Or.inr (Or.inl (((Finset.erase_eq_empty_iff s a).mp h).resolve_left hsne.ne_empty))
      · refine Or.inr (Or.inr ⟨s.erase a, ⟨h, Finset.erase_subset_erase a hsT, fun hσ => ?_⟩,
          (Finset.insert_erase has).symm⟩)
        exact hσs (hσ.trans (Finset.erase_subset a s))
    · exact Or.inl ⟨hsne, fun u hu => Finset.mem_erase.mpr ⟨fun h => has (h ▸ hu), hsT hu⟩, hσs⟩
  · rintro (⟨hsne, hsT, hσs⟩ | rfl | ⟨σ, ⟨hσne, hσT, hσσ⟩, rfl⟩)
    · exact ⟨hsne, hsT.trans (Finset.erase_subset a T), hσs⟩
    · refine ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr ha, fun h => haσ ?_⟩
      obtain ⟨v, hv⟩ := hne
      have hva := Finset.mem_singleton.mp (h hv)
      exact hva ▸ hv
    · refine ⟨Finset.insert_nonempty a σ,
        Finset.insert_subset ha (hσT.trans (Finset.erase_subset a T)), fun h => hσσ ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp (h hv) with rfl | hvσ
      · exact absurd hv haσ
      · exact hvσ

theorem isPLBall_simplexAvoiding_singleton [FiniteDimensional ℝ E] {n : ℕ}
    (hcard : T.card = n + 2) {σ₀ : Finset E} (hσ₀T : σ₀ ⊆ T) (hne : σ₀.Nonempty)
    (hσ₀ : σ₀ ≠ T) : IsPLBall n (simplexAvoiding T hT {σ₀}).space := by
  classical
  induction n generalizing T σ₀ with
  | zero =>
    obtain ⟨a, haT, haσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hσ₀T, hσ₀⟩)
    have hσ₀T' : σ₀ ⊆ T.erase a := fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => haσ (h ▸ hv), hσ₀T hv⟩
    have hcase : T.erase a = σ₀ := by
      refine (Finset.eq_of_subset_of_card_le hσ₀T' ?_).symm
      have h1 := Finset.card_erase_of_mem haT
      have h2 := Finset.card_pos.mpr hne
      omega
    rw [simplexAvoiding_singleton_space hT σ₀, ← hcase]
    exact isPLBall_far hT haT hcard
  | succ m ih =>
    obtain ⟨a, haT, haσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hσ₀T, hσ₀⟩)
    have hσ₀T' : σ₀ ⊆ T.erase a := fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => haσ (h ▸ hv), hσ₀T hv⟩
    by_cases hcase : T.erase a = σ₀
    · rw [simplexAvoiding_singleton_space hT σ₀, ← hcase]
      exact isPLBall_far hT haT hcard
    · have hT' : AffineIndependent ℝ ((↑) : T.erase a → E) :=
        affineIndependent_of_subset hT (Finset.erase_subset a T)
      have hind : AffineIndependent ℝ
          ((↑) : {x // x ∈ (insert a (T.erase a) : Finset E)} → E) := by
        rw [Finset.insert_erase haT]
        exact hT
      have hL : IsConeBase a (simplexAvoiding (T.erase a) hT' {σ₀}) :=
        (isConeBase_simplexComplex (T.erase a) hT' (Finset.notMem_erase a T) hind).of_faces_subset
          (simplexAvoiding_faces_subset _ _ _)
      have hcard' : (T.erase a).card = m + 2 := by
        have h1 := Finset.card_erase_of_mem haT
        omega
      have hfin := (simplexAvoiding_faces_finite (T.erase a) hT' {σ₀}).to_subtype
      rw [simplexAvoiding_singleton_eq_coneComplex hT haT haσ hne hL]
      exact hL.isPLBall_of_isPLBall (ih hT' hcard' hσ₀T' hne fun h => hcase h.symm)

end Ball

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplexAvoiding


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.StellarSphere ====
section Mod_StellarSphere
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section UnionComplex

variable (K₁ K₂ : Geometry.SimplicialComplex ℝ E)
  (h : ∀ s ∈ K₁.faces, ∀ t ∈ K₂.faces,
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ ((s : Set E) ∩ (t : Set E)))

def unionComplex : Geometry.SimplicialComplex ℝ E where
  faces := K₁.faces ∪ K₂.faces
  isRelLowerSet_faces := K₁.isRelLowerSet_faces.union K₂.isRelLowerSet_faces
  indep := by
    rintro s (hs | hs)
    · exact K₁.indep hs
    · exact K₂.indep hs
  inter_subset_convexHull := by
    rintro s t (hs | hs) (ht | ht)
    · exact K₁.inter_subset_convexHull hs ht
    · exact h s hs t ht
    · rw [Set.inter_comm (convexHull ℝ (s : Set E)), Set.inter_comm (s : Set E)]
      exact h t ht s hs
    · exact K₂.inter_subset_convexHull hs ht

theorem mem_unionComplex_faces_iff {t : Finset E} :
    t ∈ (unionComplex K₁ K₂ h).faces ↔ t ∈ K₁.faces ∨ t ∈ K₂.faces := Iff.rfl

theorem unionComplex_faces_finite (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite) :
    (unionComplex K₁ K₂ h).faces.Finite := h₁.union h₂

theorem unionComplex_space : (unionComplex K₁ K₂ h).space = K₁.space ∪ K₂.space := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_unionComplex_faces_iff, Set.mem_union]
  constructor
  · rintro ⟨s, hs | hs, hxs⟩
    · exact Or.inl ⟨s, hs, hxs⟩
    · exact Or.inr ⟨s, hs, hxs⟩
  · rintro (⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩)
    · exact ⟨s, Or.inl hs, hxs⟩
    · exact ⟨s, Or.inr hs, hxs⟩

end UnionComplex

section Swap

variable {α : Type*} [DecidableEq α]

def swapVertex (a c v : α) : α := if v = a then c else v

theorem swapVertex_self (a c : α) : swapVertex a c a = c := by simp [swapVertex]

theorem swapVertex_of_ne {a c v : α} (h : v ≠ a) : swapVertex a c v = v := if_neg h

theorem swapVertex_swapVertex {a c v : α} (h : v ≠ c) :
    swapVertex c a (swapVertex a c v) = v := by
  by_cases hva : v = a
  · subst hva
    rw [swapVertex_self, swapVertex_self]
  · rw [swapVertex_of_ne hva, swapVertex_of_ne h]

theorem image_swapVertex_of_notMem {a c : α} {s : Finset α} (h : a ∉ s) :
    s.image (swapVertex a c) = s := by
  conv_rhs => rw [← Finset.image_id (s := s)]
  exact Finset.image_congr fun v hv => swapVertex_of_ne (ne_of_mem_of_not_mem hv h)

theorem image_swapVertex_of_mem {a c : α} {s : Finset α} (h : a ∈ s) :
    s.image (swapVertex a c) = insert c (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.image_insert, swapVertex_self, image_swapVertex_of_notMem (Finset.notMem_erase a s)]

end Swap

section Stellar

variable [DecidableEq E] {T σ₀ : Finset E} {a c : E} (hT : AffineIndependent ℝ ((↑) : T → E))
  (hT' : AffineIndependent ℝ ((↑) : T.erase a → E)) (hσ₀T : σ₀ ⊆ T) (ha : a ∈ σ₀)
  (hc : c ∈ openSimplex (T \ σ₀))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include ha in
theorem sdiff_subset_erase_of_mem : T \ σ₀ ⊆ T.erase a := fun v hv => by
  obtain ⟨hvT, hvσ⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_erase.mpr ⟨fun h => hvσ (h ▸ ha), hvT⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hσ₀T ha in
theorem erase_eq_union_sdiff_of_mem : T.erase a = σ₀.erase a ∪ T \ σ₀ := by
  ext v
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hva, hvT⟩
    by_cases hvσ : v ∈ σ₀
    · exact Or.inl ⟨hva, hvσ⟩
    · exact Or.inr ⟨hvT, hvσ⟩
  · rintro (⟨hva, hvσ⟩ | ⟨hvT, hvσ⟩)
    · exact ⟨hva, hσ₀T hvσ⟩
    · exact ⟨fun h => hvσ (h ▸ ha), hvT⟩

include hT' ha hc

theorem isConeBase_stellar :
    IsConeBase c (simplexAvoiding (T.erase a) hT' {σ₀.erase a, T \ σ₀}) :=
  isConeBase_simplexAvoiding hT' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (sdiff_subset_erase_of_mem ha) hc

theorem stellar_cross {s : Finset E} (hs : s ∈ (simplexAvoiding (T.erase a) hT' {T \ σ₀}).faces)
    {t : Finset E} (ht : t ∈ (coneComplex (isConeBase_stellar hT' ha hc)).faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  have hτ₀ : T \ σ₀ ∈ ({T \ σ₀} : Finset (Finset E)) := Finset.mem_singleton_self _
  have hτ₀T' : T \ σ₀ ⊆ T.erase a := sdiff_subset_erase_of_mem ha
  have hcB : c ∉ (simplexAvoiding (T.erase a) hT' {T \ σ₀}).space :=
    notMem_simplexAvoiding_space hT' hτ₀ hτ₀T' hc
  rcases (mem_coneComplex_faces_iff _).mp ht with ht | rfl | ⟨σ, hσ, rfl⟩
  · exact convexHull_inter_subset_of_affineIndependent hT' hs.2.1 ht.2.1
  · rintro x ⟨hxs, hxc⟩
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxc
    subst hxc
    exact absurd ((simplexAvoiding _ hT' _).convexHull_subset_space hs hxs) hcB
  · rintro x ⟨hxs, hxt⟩
    have hcσ : c ∉ σ := (isConeBase_stellar hT' ha hc).notMem_face hσ
    have hxσ : x ∈ convexHull ℝ (σ : Set E) := by
      rcases exists_combo_of_mem_convexHull_insert hcσ hxt with rfl | ⟨z, hz, r, hr0, hr1, rfl⟩
      · exact absurd ((simplexAvoiding _ hT' _).convexHull_subset_space hs hxs) hcB
      · rcases hr1.lt_or_eq with hr1 | rfl
        · exfalso
          have hzB : z ∈ (simplexAvoiding (T.erase a) hT' {T \ σ₀}).space :=
            (simplexAvoiding _ hT' _).convexHull_subset_space
              (simplexAvoiding_faces_mono _ hT' _ (Finset.subset_insert _ _) hσ) hz
          exact not_radial_lt_one_simplexAvoiding hT' hτ₀ hτ₀T' hc hzB
            ((simplexAvoiding _ hT' _).convexHull_subset_space hs hxs) hr0 hr1 rfl
        · rwa [one_smul, add_sub_cancel]
    refine convexHull_mono (Set.inter_subset_inter_right _ ?_)
      (convexHull_inter_subset_of_affineIndependent hT' hs.2.1 hσ.2.1 ⟨hxs, hxσ⟩)
    rw [Finset.coe_insert]
    exact Set.subset_insert c _

def stellarComplex : Geometry.SimplicialComplex ℝ E :=
  unionComplex (simplexAvoiding (T.erase a) hT' {T \ σ₀})
    (coneComplex (isConeBase_stellar hT' ha hc)) fun _ hs _ ht =>
      stellar_cross hT' ha hc hs ht

theorem mem_stellarComplex_faces_iff {t : Finset E} :
    t ∈ (stellarComplex hT' ha hc).faces ↔
      t ∈ (simplexAvoiding (T.erase a) hT' {T \ σ₀}).faces ∨
        t ∈ (coneComplex (isConeBase_stellar hT' ha hc)).faces := Iff.rfl

theorem stellarComplex_faces_finite : (stellarComplex hT' ha hc).faces.Finite :=
  unionComplex_faces_finite _ _ _ (simplexAvoiding_faces_finite _ _ _)
    (coneComplex_faces_finite _ (simplexAvoiding_faces_finite _ _ _))

include hσ₀T in
theorem stellarComplex_space (hσ' : (σ₀.erase a).Nonempty) :
    (stellarComplex hT' ha hc).space = (simplexBoundary (T.erase a) hT').space := by
  have hτ₀T' : T \ σ₀ ⊆ T.erase a := sdiff_subset_erase_of_mem ha
  have hτ₀ne : (T \ σ₀).Nonempty := nonempty_of_mem_openSimplex hc
  have hσ'T' : σ₀.erase a ⊆ T.erase a := Finset.erase_subset_erase a hσ₀T
  have hdisj : ∀ v ∈ σ₀.erase a, v ∉ T \ σ₀ := fun v hv h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_of_mem_erase hv)
  rw [stellarComplex, unionComplex_space]
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨s, ⟨hsne, hsT, hA⟩, hxs⟩ := (simplexAvoiding _ hT' _).mem_space_iff.mp hx
      refine (simplexBoundary _ hT').convexHull_subset_space ?_ hxs
      refine mem_simplexBoundary_faces_iff.mpr ⟨hsT, hsne, fun h => ?_⟩
      exact hA _ (Finset.mem_singleton_self _) (h ▸ hτ₀T')
    · rcases (mem_coneComplex_space_iff _).mp hx with rfl | ⟨z, hz, r, hr0, hr1, rfl⟩
      · refine (simplexBoundary _ hT').convexHull_subset_space
          (mem_simplexBoundary_faces_iff.mpr ⟨hτ₀T', hτ₀ne, fun h => ?_⟩)
          (openSimplex_subset_convexHull _ hc)
        obtain ⟨v, hv⟩ := hσ'
        exact hdisj v hv (h ▸ hσ'T' hv)
      · obtain ⟨σ, ⟨hσne, hσT, hA⟩, hzσ⟩ := (simplexAvoiding _ hT' _).mem_space_iff.mp hz
        refine (simplexBoundary _ hT').convexHull_subset_space (s := T \ σ₀ ∪ σ)
          (mem_simplexBoundary_faces_iff.mpr
            ⟨Finset.union_subset hτ₀T' hσT, hτ₀ne.mono Finset.subset_union_left, fun h => ?_⟩) ?_
        · apply hA (σ₀.erase a) (Finset.mem_insert_self _ _)
          intro v hv
          have hv' : v ∈ T \ σ₀ ∪ σ := by
            rw [h]
            exact hσ'T' hv
          rcases Finset.mem_union.mp hv' with h' | h'
          · exact absurd h' (hdisj v hv)
          · exact h'
        · rw [add_smul_sub_eq_combo]
          exact (convex_convexHull ℝ _)
            (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)
              (openSimplex_subset_convexHull _ hc))
            (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hzσ)
            (by linarith) hr0.le (by ring)
  · intro x hx
    obtain ⟨F, hF, hxF⟩ := (simplexBoundary _ hT').mem_space_iff.mp hx
    obtain ⟨hFT, hFne, hFne'⟩ := mem_simplexBoundary_faces_iff.mp hF
    by_cases hτ₀F : T \ σ₀ ⊆ F
    · have hF' : AffineIndependent ℝ ((↑) : F → E) := affineIndependent_of_subset hT' hFT
      obtain ⟨w, hw, hxw⟩ :=
        exists_mem_convexHull_insert_erase_of_mem_openSimplex hF' hτ₀F hc hxF
      refine Or.inr ((coneComplex _).convexHull_subset_space ?_ hxw)
      rw [mem_coneComplex_faces_iff]
      rcases (F.erase w).eq_empty_or_nonempty with h | hne
      · rw [h, Finset.insert_empty]
        exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨F.erase w, ⟨hne, (Finset.erase_subset w F).trans hFT, ?_⟩, rfl⟩)
        intro σ hσ hσsub
        rcases Finset.mem_insert.mp hσ with h | hσ
        · rw [h] at hσsub
          apply hFne'
          refine Finset.Subset.antisymm hFT ?_
          rw [erase_eq_union_sdiff_of_mem hσ₀T ha]
          exact Finset.union_subset (hσsub.trans (Finset.erase_subset w F)) hτ₀F
        · rw [Finset.mem_singleton] at hσ
          subst hσ
          exact Finset.notMem_erase w F (hσsub hw)
    · refine Or.inl ((simplexAvoiding _ hT' _).convexHull_subset_space ⟨hFne, hFT, ?_⟩ hxF)
      intro σ hσ
      rw [Finset.mem_singleton] at hσ
      subst hσ
      exact hτ₀F

include hσ₀T in
theorem isGlueIso_stellar (hσ' : (σ₀.erase a).Nonempty) :
    IsGlueIso (simplexAvoiding T hT {σ₀, T \ σ₀}) (stellarComplex hT' ha hc) (swapVertex a c)
      (swapVertex c a) := by
  have hτ₀T : T \ σ₀ ⊆ T := Finset.sdiff_subset
  have haτ₀ : a ∉ T \ σ₀ := fun h => (Finset.mem_sdiff.mp h).2 ha
  have haT : a ∈ T := hσ₀T ha
  have hτ₀ne : (T \ σ₀).Nonempty := nonempty_of_mem_openSimplex hc
  have hcT : ∀ s : Finset E, s ⊆ T → c ∈ s → T \ σ₀ ⊆ s := by
    intro s hsT hcs
    have heq : T \ σ₀ = {c} :=
      eq_of_mem_openSimplex_of_mem_openSimplex hT hτ₀T
        (Finset.singleton_subset_iff.mpr (hsT hcs)) hc (mem_openSimplex_singleton c)
    rw [heq]
    exact Finset.singleton_subset_iff.mpr hcs
  have hca : c ≠ a := by
    intro h
    obtain ⟨v, hv⟩ := hτ₀ne
    have hsub := hcT {a} (Finset.singleton_subset_iff.mpr haT) (h ▸ Finset.mem_singleton_self a)
    have hva := Finset.mem_singleton.mp (hsub hv)
    exact haτ₀ (hva ▸ hv)
  have hcJ : ∀ s ∈ (simplexAvoiding T hT {σ₀, T \ σ₀}).faces, c ∉ s := fun s hs hcs =>
    hs.2.2 (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hcT s hs.2.1 hcs)
  have hcB : ∀ s ∈ (simplexAvoiding (T.erase a) hT' {T \ σ₀}).faces, c ∉ s := fun s hs hcs =>
    hs.2.2 (T \ σ₀) (Finset.mem_singleton_self _)
      (hcT s (hs.2.1.trans (Finset.erase_subset a T)) hcs)
  have hcJ' : ∀ s ∈ (simplexAvoiding (T.erase a) hT' {σ₀.erase a, T \ σ₀}).faces, c ∉ s :=
    fun s hs hcs => hs.2.2 (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (hcT s (hs.2.1.trans (Finset.erase_subset a T)) hcs)
  have haS : ∀ t ∈ (stellarComplex hT' ha hc).faces, a ∉ t := by
    intro t ht
    rcases (mem_stellarComplex_faces_iff hT' ha hc).mp ht with ht | ht
    · exact fun h => Finset.notMem_erase a T (ht.2.1 h)
    · rcases (mem_coneComplex_faces_iff _).mp ht with ht | rfl | ⟨σ, hσ, rfl⟩
      · exact fun h => Finset.notMem_erase a T (ht.2.1 h)
      · exact fun h => hca (Finset.mem_singleton.mp h).symm
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hca h.symm
        · exact Finset.notMem_erase a T (hσ.2.1 h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hsne, hsT, hA⟩ := hs
    have hσ₀s : ¬ σ₀ ⊆ s := hA σ₀ (Finset.mem_insert_self _ _)
    have hτ₀s : ¬ T \ σ₀ ⊆ s := hA _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [mem_stellarComplex_faces_iff]
    by_cases has : a ∈ s
    · rw [image_swapVertex_of_mem has]
      refine Or.inr ?_
      rw [mem_coneComplex_faces_iff]
      rcases (s.erase a).eq_empty_or_nonempty with h | hne
      · rw [h, Finset.insert_empty]
        exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨s.erase a, ⟨hne, Finset.erase_subset_erase a hsT, ?_⟩, rfl⟩)
        intro σ hσ hσsub
        rcases Finset.mem_insert.mp hσ with h | hσ
        · rw [h] at hσsub
          apply hσ₀s
          intro v hv
          by_cases hva : v = a
          · exact hva ▸ has
          · exact Finset.mem_of_mem_erase (hσsub (Finset.mem_erase.mpr ⟨hva, hv⟩))
        · rw [Finset.mem_singleton] at hσ
          subst hσ
          exact hτ₀s (hσsub.trans (Finset.erase_subset a s))
    · rw [image_swapVertex_of_notMem has]
      refine Or.inl ⟨hsne, fun v hv => Finset.mem_erase.mpr ⟨fun h => has (h ▸ hv), hsT hv⟩, ?_⟩
      intro σ hσ
      rw [Finset.mem_singleton] at hσ
      subst hσ
      exact hτ₀s
  · intro t ht
    rcases (mem_stellarComplex_faces_iff hT' ha hc).mp ht with ht | ht
    · obtain ⟨htne, htT, hA⟩ := ht
      rw [image_swapVertex_of_notMem (hcB t ⟨htne, htT, hA⟩)]
      refine ⟨htne, htT.trans (Finset.erase_subset a T), ?_⟩
      intro σ hσ hσsub
      rcases Finset.mem_insert.mp hσ with h | hσ
      · rw [h] at hσsub
        exact Finset.notMem_erase a T (htT (hσsub ha))
      · rw [Finset.mem_singleton] at hσ
        subst hσ
        exact hA _ (Finset.mem_singleton_self _) hσsub
    · rcases (mem_coneComplex_faces_iff _).mp ht with ht | rfl | ⟨σ, hσ, rfl⟩
      · obtain ⟨htne, htT, hA⟩ := ht
        rw [image_swapVertex_of_notMem (hcJ' t ⟨htne, htT, hA⟩)]
        refine ⟨htne, htT.trans (Finset.erase_subset a T), ?_⟩
        intro σ hσ hσsub
        rcases Finset.mem_insert.mp hσ with h | hσ
        · rw [h] at hσsub
          exact Finset.notMem_erase a T (htT (hσsub ha))
        · rw [Finset.mem_singleton] at hσ
          subst hσ
          exact hA _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hσsub
      · rw [Finset.image_singleton, swapVertex_self]
        refine ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr haT, ?_⟩
        intro σ hσ hσsub
        rcases Finset.mem_insert.mp hσ with h | hσ
        · rw [h] at hσsub
          obtain ⟨v, hv⟩ := hσ'
          have hva := Finset.mem_singleton.mp (hσsub (Finset.mem_of_mem_erase hv))
          exact (Finset.mem_erase.mp hv).1 hva
        · rw [Finset.mem_singleton] at hσ
          subst hσ
          obtain ⟨v, hv⟩ := hτ₀ne
          have hva := Finset.mem_singleton.mp (hσsub hv)
          exact haτ₀ (hva ▸ hv)
      · obtain ⟨hσne, hσT, hA⟩ := hσ
        rw [Finset.image_insert, swapVertex_self,
          image_swapVertex_of_notMem (hcJ' σ ⟨hσne, hσT, hA⟩)]
        refine ⟨Finset.insert_nonempty a σ,
          Finset.insert_subset haT (hσT.trans (Finset.erase_subset a T)), ?_⟩
        intro ρ hρ hρsub
        rcases Finset.mem_insert.mp hρ with h | hρ
        · rw [h] at hρsub
          apply hA (σ₀.erase a) (Finset.mem_insert_self _ _)
          intro v hv
          rcases Finset.mem_insert.mp (hρsub (Finset.mem_of_mem_erase hv)) with h | h
          · exact absurd h (Finset.mem_erase.mp hv).1
          · exact h
        · rw [Finset.mem_singleton] at hρ
          subst hρ
          apply hA (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          intro v hv
          rcases Finset.mem_insert.mp (hρsub hv) with h | h
          · exact absurd (h ▸ hv) haτ₀
          · exact h
  · intro s hs v hv
    exact swapVertex_swapVertex (ne_of_mem_of_not_mem hv (hcJ s hs))
  · intro t ht v hv
    exact swapVertex_swapVertex (ne_of_mem_of_not_mem hv (haS t ht))

end Stellar

theorem isPLSphere_simplexAvoiding_pair [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = n + 3)
    {σ₀ : Finset E} (hσ₀T : σ₀ ⊆ T) (hne : σ₀.Nonempty) (hσ₀ : σ₀ ≠ T) :
    IsPLSphere n (simplexAvoiding T hT {σ₀, T \ σ₀}).space := by
  obtain ⟨a, ha⟩ := hne
  have hT' : AffineIndependent ℝ ((↑) : T.erase a → E) :=
    affineIndependent_of_subset hT (Finset.erase_subset a T)
  have haT : a ∈ T := hσ₀T ha
  have hcard' : (T.erase a).card = n + 2 := by
    have := Finset.card_erase_of_mem haT
    omega
  have hτ₀ne : (T \ σ₀).Nonempty := by
    obtain ⟨v, hvT, hvσ⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hσ₀T, hσ₀⟩)
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvσ⟩⟩
  rcases (σ₀.erase a).eq_empty_or_nonempty with hσ' | hσ'
  · have hσ₀a : σ₀ = {a} :=
      ((Finset.erase_eq_empty_iff σ₀ a).mp hσ').resolve_left (Finset.Nonempty.ne_empty ⟨a, ha⟩)
    have heq : simplexAvoiding T hT {σ₀, T \ σ₀} = simplexBoundary (T.erase a) hT' := by
      ext s
      rw [mem_simplexAvoiding_faces_iff, mem_simplexBoundary_faces_iff, hσ₀a,
        Finset.sdiff_singleton_eq_erase]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        Finset.singleton_subset_iff]
      constructor
      · rintro ⟨hsne, hsT, has, hTs⟩
        refine ⟨fun v hv => Finset.mem_erase.mpr ⟨fun h => has (h ▸ hv), hsT hv⟩, hsne, fun h => ?_⟩
        subst h
        exact hTs (Finset.Subset.refl _)
      · rintro ⟨hsT, hsne, hsT'⟩
        exact ⟨hsne, hsT.trans (Finset.erase_subset a T), fun h => Finset.notMem_erase a T (hsT h),
          fun h => hsT' (Finset.Subset.antisymm hsT h)⟩
    rw [heq, simplexBoundary_space _ hT' (by omega)]
    exact isPLSphere_biUnion_erase _ hT' hcard'
  · have hc : (T \ σ₀).centroid ℝ id ∈ openSimplex (T \ σ₀) := centroid_mem_openSimplex hτ₀ne
    have hiso := isGlueIso_stellar hT hT' hσ₀T ha hc hσ'
    have hfinJ := (simplexAvoiding_faces_finite T hT {σ₀, T \ σ₀}).to_subtype
    have hfinS := (stellarComplex_faces_finite hT' ha hc).to_subtype
    have hS : IsPLSphere n (stellarComplex hT' ha hc).space := by
      rw [stellarComplex_space hT' hσ₀T ha hc hσ', simplexBoundary_space _ hT' (by omega)]
      exact isPLSphere_biUnion_erase _ hT' hcard'
    exact hS.of_isPLHomeomorphOn hiso.isPLHomeomorphOn.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_StellarSphere


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.RelativeSubdivision ====
section Mod_RelativeSubdivision
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regularNeighborhoodIn_space_subset_of_isSubdivision
    {K R : Geometry.SimplicialComplex ℝ E} (hR : IsSubdivision R K) (A : Set E) :
    (regularNeighborhoodIn R A).space ⊆ (regularNeighborhoodIn K A).space := by
  intro x hx
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyA⟩, hxs⟩ := (regularNeighborhoodIn R A).mem_space_iff.mp hx
  obtain ⟨u, hu, htu⟩ := hR.exists_face_subset ht
  exact (regularNeighborhoodIn K A).convexHull_subset_space
    ⟨hu, u, hu, Finset.Subset.refl u, y, htu hyt, hyA⟩
      (htu (convexHull_mono (Finset.coe_subset.mpr hst) hxs))

theorem exists_isSubdivision_extension_of_disjoint_with_face_control
    {K A B : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) (hAB : Disjoint A.space B.space)
    {B' : Geometry.SimplicialComplex ℝ E} [Finite B'.faces] (hB' : IsSubdivision B' B) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ B'.faces ⊆ R.faces ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B'.faces) → s ∈ B'.faces) ∧
          ∀ s ∈ R.faces, s ∈ B'.faces ∨ ∃ t ∈ K.faces, t ∉ B.faces ∧
            convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let H := unionComplex A B (fun _ hs _ ht => K.inter_subset_convexHull (hA hs) (hB ht))
  have hAB' : Disjoint A.space B'.space := hB'.space_eq.symm ▸ hAB
  have hcross : ∀ s ∈ A.faces, ∀ t ∈ B'.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    rintro s hs t ht x ⟨hxs, hxt⟩
    exact (Set.disjoint_left.mp hAB' (A.convexHull_subset_space hs hxs)
      (B'.convexHull_subset_space ht hxt)).elim
  let H' := unionComplex A B' hcross
  have hHK : H.faces ⊆ K.faces := fun _ hs => hs.elim (fun h => hA h) (fun h => hB h)
  have hH' : IsSubdivision H' H := by
    refine ⟨?_, ?_⟩
    · exact (unionComplex_space A B' hcross).trans
        ((congrArg (A.space ∪ ·) hB'.space_eq).trans (unionComplex_space A B _).symm)
    · rintro s (hs | hs)
      · exact ⟨s, Or.inl hs, Subset.refl _⟩
      · obtain ⟨t, ht, hst⟩ := hB'.exists_face_subset hs
        exact ⟨t, Or.inr ht, hst⟩
  have hfinA := (Set.toFinite K.faces).subset hA
  have := (unionComplex_faces_finite A B' hcross hfinA (Set.toFinite _)).to_subtype
  let R := relDerived hHK hH' (centroid_mem_openSimplex_of_mem_faces K)
  have hHR : H'.faces ⊆ R.faces := faces_subset_relDerived _ _ _
  refine ⟨R, relDerived_isSubdivision _ _ _, relDerived_faces_finite _ _ _,
    fun _ hs => hHR (Or.inl hs), fun _ hs => hHR (Or.inr hs), ?_, ?_⟩
  · intro s hs hv
    have hsH := mem_faces_of_mem_relDerived_of_forall_singleton_mem hHK hH'
      (centroid_mem_openSimplex_of_mem_faces K) hs (fun v hvs => Or.inr (hv v hvs))
    rcases hsH with hsA | hsB
    · obtain ⟨v, hvs⟩ := A.nonempty_of_mem_faces hsA
      exact (Set.disjoint_left.mp hAB' (A.convexHull_subset_space hsA (subset_convexHull ℝ _ hvs))
        (B'.convexHull_subset_space (hv v hvs) (subset_convexHull ℝ _ (by simp)))).elim
    · exact hsB
  · rintro s ⟨τ, d, h, rfl⟩
    rcases d.eq_empty_or_nonempty with hd | hd
    · subst hd
      rw [Finset.image_empty, Finset.union_empty]
      rcases h.base with hτ | hτ
      · have hne := h.nonempty.resolve_right Finset.not_nonempty_empty
        simp [hτ] at hne
      · rcases hτ with hτA | hτB
        · right
          refine ⟨τ, hA hτA, ?_, Subset.refl _⟩
          intro hτB
          obtain ⟨v, hv⟩ := A.nonempty_of_mem_faces hτA
          exact Set.disjoint_left.mp hAB (A.convexHull_subset_space hτA (subset_convexHull ℝ _ hv))
            (B.convexHull_subset_space hτB (subset_convexHull ℝ _ hv))
        · exact Or.inl hτB
    · obtain ⟨t, ht, htop⟩ := h.flag.exists_top hd
      exact Or.inr ⟨t, h.flag.mem_faces ht, fun htB => h.notMem t ht (Or.inr htB),
        convexHull_min (h.points_subset (centroid_mem_openSimplex_of_mem_faces K) ht htop)
          (convex_convexHull ℝ _)⟩

theorem exists_isSubdivision_extension_of_disjoint
    {K A B : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) (hAB : Disjoint A.space B.space)
    {B' : Geometry.SimplicialComplex ℝ E} [Finite B'.faces] (hB' : IsSubdivision B' B) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ B'.faces ⊆ R.faces ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B'.faces) → s ∈ B'.faces := by
  obtain ⟨R, hR, hfin, hAR, hB'R, hfull, -⟩ :=
    exists_isSubdivision_extension_of_disjoint_with_face_control hA hB hAB hB'
  exact ⟨R, hR, hfin, hAR, hB'R, hfull⟩

theorem subset_restrict_compl_space_of_disjoint_regularNeighborhoodIn
    (K A : Geometry.SimplicialComplex ℝ E) {Q : Set E} (hQK : Q ⊆ K.space)
    (hdis : Disjoint (regularNeighborhoodIn K A.space).space Q) :
    Q ⊆ (restrict K A.spaceᶜ).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hQK hx)
  refine (restrict K A.spaceᶜ).convexHull_subset_space ⟨hs, fun y hys hyA => ?_⟩ hxs
  apply Set.disjoint_left.mp hdis ?_ hx
  exact (regularNeighborhoodIn K A.space).convexHull_subset_space
    ⟨hs, s, hs, Finset.Subset.refl s, y, hys, hyA⟩ hxs

theorem exists_isSubdivision_restrict_space_preserving_subcomplex [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {Q : Set E} (hQ : IsPolyhedron Q) (hQK : Q ⊆ K.space)
    (hdis : Disjoint (regularNeighborhoodIn K A.space).space Q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (restrict R Q).space = Q := by
  classical
  let B := restrict K A.spaceᶜ
  have := (restrict_faces_finite K A.spaceᶜ).to_subtype
  have hQB := subset_restrict_compl_space_of_disjoint_regularNeighborhoodIn K A hQK hdis
  obtain ⟨B', hB', hfinB', hQ'⟩ := exists_isSubdivision_restrict_space B hQ hQB
  have := hfinB'.to_subtype
  have hAB : Disjoint A.space B.space := by
    rw [Set.disjoint_left]
    exact fun x hx hxb => restrict_space_subset K A.spaceᶜ hxb hx
  obtain ⟨R, hR, hfinR, hAR, hB'R, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hA (restrict_faces_subset K A.spaceᶜ) hAB hB'
  refine ⟨R, hR, hfinR, hAR, Subset.antisymm (restrict_space_subset R Q) ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict B' Q).mem_space_iff.mp (hQ'.symm ▸ hx)
  exact (restrict R Q).convexHull_subset_space ⟨hB'R hs.1, hs.2⟩ hxs

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeSubdivision


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.RelativeMesh ====
section Mod_RelativeMesh
open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isSubdivision_diam_lt_preserving_subcomplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {N : ℕ} (hcard : ∀ s ∈ K.faces, s.card ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ ∀ s ∈ R.faces,
        convexHull ℝ (s : Set E) ⊆ (regularNeighborhoodIn K A.space).space ∨
          diam (convexHull ℝ (s : Set E)) < ε := by
  classical
  let B := restrict K A.spaceᶜ
  have := (restrict_faces_finite K A.spaceᶜ).to_subtype
  obtain ⟨B', hB', hfinB', -, hdiam⟩ :=
    exists_isSubdivision_diam_lt B (fun s hs => hcard s hs.1) hε
  have := hfinB'.to_subtype
  have hAB : Disjoint A.space B.space := by
    rw [Set.disjoint_left]
    exact fun x hx hxb => restrict_space_subset K A.spaceᶜ hxb hx
  obtain ⟨R, hR, hfin, hAR, -, -, hfaces⟩ :=
    exists_isSubdivision_extension_of_disjoint_with_face_control hA
      (restrict_faces_subset K A.spaceᶜ) hAB hB'
  refine ⟨R, hR, hfin, hAR, fun s hs => ?_⟩
  rcases hfaces s hs with hsB | ⟨t, ht, htB, hst⟩
  · exact Or.inr (hdiam s hsB)
  · left
    have hmeet : (convexHull ℝ (t : Set E) ∩ A.space).Nonempty := by
      by_contra h
      apply htB
      refine ⟨ht, fun x hx hxA => h ⟨x, hx, hxA⟩⟩
    exact hst.trans ((regularNeighborhoodIn K A.space).convexHull_subset_space
      ⟨ht, t, ht, Finset.Subset.refl t, hmeet⟩)

theorem regularNeighborhoodIn_space_subset_cthickening
    (K : Geometry.SimplicialComplex ℝ E) {A D S : Set E} {ε r : ℝ}
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hfaces : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ D ∨
      diam (convexHull ℝ (s : Set E)) < ε)
    (hDS : D ⊆ S) (hAS : A ⊆ cthickening r S) :
    (regularNeighborhoodIn K A).space ⊆ cthickening (ε + r) S := by
  intro x hx
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyA⟩, hxs⟩ :=
    (regularNeighborhoodIn K A).mem_space_iff.mp hx
  have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
  rcases hfaces t ht with htD | hdiam
  · exact self_subset_cthickening S (hDS (htD hxt))
  · apply cthickening_cthickening_subset hε hr S
    exact mem_cthickening_of_dist_le x y ε (cthickening r S) (hAS hyA)
      ((dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hxt hyt).trans
        hdiam.le)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeMesh


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.RelativeGluing ====
section Mod_RelativeGluing
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Neighborhood

variable [DecidableEq E] [DecidableEq F]

theorem glueHeight_eq_one_of_mem_glued₁ {B A : Geometry.SimplicialComplex ℝ E}
    (hdis : Disjoint B.space A.space) (ψ : E → F) {z : E × F × ℝ}
    (hz : z ∈ (glued₁ B A ψ).space) : glueHeight E F z = 1 := by
  obtain ⟨s, ⟨t, ht, rfl⟩, hz⟩ := (glued₁ B A ψ).mem_space_iff.mp hz
  have hvert : ∀ v ∈ t.image (glueEmbed₁ A ψ), glueHeight E F v = 1 := by
    rintro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxA : {x} ∉ A.faces := fun hh => Set.disjoint_left.mp hdis
      (B.convexHull_subset_space ht (subset_convexHull ℝ _ hx))
      (A.convexHull_subset_space hh (subset_convexHull ℝ _ (by simp)))
    simp only [glueEmbed₁, glueHeight, LinearMap.comp_apply, LinearMap.snd_apply, if_neg hxA]
  obtain ⟨w, _, hw, rfl⟩ := mem_convexHull_iff_exists_weights.mp hz
  rw [map_sum]
  calc
    _ = ∑ v ∈ t.image (glueEmbed₁ A ψ), w v := Finset.sum_congr rfl fun v hv => by
      rw [map_smul, hvert v hv, smul_eq_mul, mul_one]
    _ = 1 := hw

theorem regularNeighborhoodIn_gluedComplex_subset
    (K₁ A₁ B : Geometry.SimplicialComplex ℝ E) (K₂ A₂ : Geometry.SimplicialComplex ℝ F)
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hdis : Disjoint B.space A₁.space) :
    (regularNeighborhoodIn (gluedComplex K₁ K₂ h hA₂ hfull) (glued₁ B A₁ ψ).space).space ⊆
      (glued₁ K₁ A₁ ψ).space ∩ (glueFst E F) ⁻¹' (regularNeighborhoodIn K₁ B.space).space := by
  intro z hz
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyB⟩, hzs⟩ :=
    (regularNeighborhoodIn (gluedComplex K₁ K₂ h hA₂ hfull) (glued₁ B A₁ ψ).space).mem_space_iff.mp
        hz
  have hzt := convexHull_mono (Finset.coe_subset.mpr hst) hzs
  rcases ht with ht | ht
  · have hzG := (glued₁ K₁ A₁ ψ).convexHull_subset_space ht hzt
    refine ⟨hzG, ?_⟩
    obtain ⟨u, hu, rfl⟩ := ht
    have hpre (x : E × F × ℝ)
        (hx : x ∈ convexHull ℝ ((u.image (glueEmbed₁ A₁ ψ) : Finset (E × F × ℝ)) : Set (E × F × ℝ)))
            :
        glueFst E F x ∈ convexHull ℝ (u : Set E) := by
      rw [← image_convexHull_simplicialMap K₁ _ hu (glueEmbed₁_injective A₁ ψ).injOn] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rwa [glueFst_simplicialMap K₁ A₁ ψ (K₁.convexHull_subset_space hu ha)]
    exact (regularNeighborhoodIn K₁ B.space).convexHull_subset_space
      ⟨hu, u, hu, Finset.Subset.refl u, glueFst E F y, hpre y hyt,
        glueFst_mem_of_mem_glued₁ B A₁ ψ hyB⟩ (hpre z hzt)
  · have hnonpos := glueHeight_nonpos_of_mem_glued₂ K₂ A₂ ψ'
      ((glued₂ K₂ A₂ ψ').convexHull_subset_space ht hyt)
    rw [glueHeight_eq_one_of_mem_glued₁ hdis ψ hyB] at hnonpos
    exact (not_le_of_gt zero_lt_one hnonpos).elim

end Neighborhood

theorem PLPieceIn.exists_glue_with_regularNeighborhood {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T₁.complex.faces)
    (hdis : Disjoint B.space A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × F × ℝ),
        ∃ φ : E → E × F × ℝ, ∃ φ' : E × F × ℝ → E,
          B'.faces ⊆ T.complex.faces ∧ IsGlueIso B B' φ φ' ∧
            (∀ x ∈ B.space, T.map (simplicialMap B φ x) = T₁.map x) ∧
              T.map '' (regularNeighborhoodIn T.complex B'.space).space ⊆
                T₁.map '' (regularNeighborhoodIn T₁.complex B.space).space := by
  classical
  have := T₁.finite_faces.to_subtype
  have := (T₁.finite_faces.subset hA₁).to_subtype
  obtain ⟨R, hR, hfinR, hBR, hA₁R, hfull⟩ :=
    exists_isSubdivision_extension_of_disjoint hB hA₁ hdis (IsSubdivision.refl A₁)
  let T₁' := T₁.subdivide R hR hfinR
  obtain ⟨T, hTcomplex, hTmap⟩ := T₁'.exists_glue_of_full T₂ h hA₁R hA₂ hfull hcompat hoverlap
  let φ := glueEmbed₁ A₁ ψ
  have hπ : ∀ s ∈ B.faces, ∀ v ∈ s, glueFst E F (φ v) = v := fun _ _ _ _ => rfl
  let B' := embedComplex B φ (glueFst E F) hπ
  obtain ⟨φ', hiso⟩ := exists_isGlueIso_simplicialImage B φ
    (fun _ hs => affineIndependent_image_of_leftInverse B φ (glueFst E F) hπ hs)
    (injOn_simplicialMap_of_leftInverse B φ (glueFst E F) hπ)
  refine ⟨T, B', φ, φ', ?_, hiso, ?_, ?_⟩
  · intro s hs
    rw [hTcomplex]
    obtain ⟨t, ht, rfl⟩ := hs
    exact Or.inl ⟨t, hBR ht, rfl⟩
  · intro x hx
    have hxR := space_mono_of_faces_subset hBR hx
    have heq : simplicialMap B φ x = simplicialMap R φ x := by
      obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
      rw [simplicialMap_eq_of_mem B φ hs hxs, simplicialMap_eq_of_mem R φ (hBR hs) hxs]
    rw [hTmap, heq]
    change gluedMap R A₁ ψ T₁.map T₂.map (simplicialMap R (glueEmbed₁ A₁ ψ) x) = T₁.map x
    rw [gluedMap_of_mem _ _ _ _ _ (simplicialMap_mem_glued₁ R A₁ ψ hxR),
      glueFst_simplicialMap R A₁ ψ hxR]
  · rintro y ⟨z, hz, rfl⟩
    rw [hTcomplex] at hz
    have hbound := regularNeighborhoodIn_gluedComplex_subset R A₁ B T₂.complex A₂ h hA₂ hfull hdis
        hz
    refine ⟨glueFst E F z, regularNeighborhoodIn_space_subset_of_isSubdivision hR B.space hbound.2,
        ?_⟩
    rw [hTmap]
    exact (gluedMap_of_mem R A₁ ψ T₁.map T₂.map hbound.1).symm

theorem PLPieceIn.exists_glue_preserving_subcomplex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T₁.complex.faces)
    (hdis : Disjoint B.space A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × F × ℝ),
        ∃ φ : E → E × F × ℝ, ∃ φ' : E × F × ℝ → E,
          B'.faces ⊆ T.complex.faces ∧ IsGlueIso B B' φ φ' ∧
            ∀ x ∈ B.space, T.map (simplicialMap B φ x) = T₁.map x := by
  obtain ⟨T, B', φ, φ', hB', hiso, hmap, -⟩ :=
    T₁.exists_glue_with_regularNeighborhood T₂ h hA₁ hA₂ hcompat hoverlap B hB hdis
  exact ⟨T, B', φ, φ', hB', hiso, hmap⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeGluing


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PieceRestrict ====
section Mod_PieceRestrict
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineWithinAt.inter_of_isPolyhedron {f : E → F} {s : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f s x) {P : Set E} (hP : IsPolyhedron P) :
    IsPiecewiseAffineWithinAt f (s ∩ P) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hP
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter (hD q.2), ?_, (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  · exact inter_subset_inter ((hC q.1).2.1) (subset_iUnion D q.2)
  · have heq : (⋃ q : ι × κ, C q.1 ∩ D q.2) = (⋃ i, C i) ∩ ⋃ j, D j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, Prod.exists]
      exact ⟨fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
        fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩⟩
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hCx)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_of_isPolyhedron {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) {P : Set E} (hP : IsPolyhedron P) :
    IsPiecewiseAffineOn f (s ∩ P) :=
  fun x hx => (hf x hx.1).inter_of_isPolyhedron hP

theorem IsPiecewiseAffineWithinAt.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {P : Set F}
    (hP : IsPolyhedron P) : IsPiecewiseAffineWithinAt f (s ∩ f ⁻¹' P) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hP
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ A q.1 ⁻¹' D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter_preimage (hD q.2) _, ?_,
      (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  · rintro y ⟨hyC, hyD⟩
    refine ⟨(hC q.1).2.1 hyC, ?_⟩
    rw [mem_preimage, (hC q.1).2.2 hyC]
    exact mem_iUnion.mpr ⟨q.2, hyD⟩
  · have heq : (⋃ q : ι × κ, C q.1 ∩ A q.1 ⁻¹' D q.2) =
        (⋃ i, C i) ∩ f ⁻¹' ⋃ j, D j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, Prod.exists]
      constructor
      · rintro ⟨i, j, hyC, hyD⟩
        refine ⟨⟨i, hyC⟩, j, ?_⟩
        rwa [(hC i).2.2 hyC]
      · rintro ⟨⟨i, hyC⟩, j, hyD⟩
        refine ⟨i, j, hyC, ?_⟩
        rwa [← (hC i).2.2 hyC]
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hCx)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) {P : Set F}
    (hP : IsPolyhedron P) : IsPiecewiseAffineOn f (s ∩ f ⁻¹' P) :=
  fun x hx => (hf x hx.1).inter_preimage_of_isPolyhedron hP

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [FiniteDimensional ℝ E]

def PLPieceIn.restrict {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    PLPieceIn E n X (T.map '' L.space) := by
  have hsub : L.space ⊆ T.complex.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
    exact T.complex.convexHull_subset_space (hL hs) hxs
  have hfin : L.faces.Finite := T.finite_faces.subset hL
  have : Finite L.faces := hfin.to_subtype
  have hbij : BijOn T.map L.space (T.map '' L.space) :=
    (T.bijOn.injOn.mono hsub).bijOn_image
  refine ⟨L, hfin, T.map, hbij, T.continuousOn.mono hsub, fun e he => ?_, fun e he => ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).inter_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (T.complex.space ∩ T.map ⁻¹' e.source) ∩ L.space =
        L.space ∩ T.map ⁻¹' e.source := by
      ext x
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩⟩
    rwa [heq] at h
  · have h := (T.isPiecewiseAffineOn_chart_symm e he).inter_preimage_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (e.target ∩ e.symm ⁻¹' Y) ∩
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' L.space =
        e.target ∩ e.symm ⁻¹' (T.map '' L.space) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyY⟩, hyL⟩
        exact ⟨hy, Function.invFunOn T.map T.complex.space (e.symm y), hyL,
          T.bijOn.invOn_invFunOn.2 hyY⟩
      · rintro ⟨hy, z, hz, hzy⟩
        refine ⟨⟨hy, ?_⟩, ?_⟩
        · change e.symm y ∈ Y
          rw [← hzy]
          exact T.bijOn.mapsTo (hsub hz)
        · change Function.invFunOn T.map T.complex.space (e.symm y) ∈ L.space
          rw [← hzy, T.bijOn.invOn_invFunOn.1 (hsub hz)]
          exact hz
    rw [heq] at h
    refine h.congr fun y hy => ?_
    have hmem := hbij.surjOn.mapsTo_invFunOn hy.2
    have hY := (image_mono hsub).trans T.bijOn.mapsTo.image_subset hy.2
    exact T.bijOn.injOn (hsub hmem) (T.bijOn.surjOn.mapsTo_invFunOn hY)
      ((hbij.invOn_invFunOn.2 hy.2).trans (T.bijOn.invOn_invFunOn.2 hY).symm)

theorem PLPieceIn.restrict_complex {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    (T.restrict L hL).complex = L := rfl

theorem PLPieceIn.restrict_map {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    (T.restrict L hL).map = T.map := rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PieceRestrict


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.ChartPiece ====
section Mod_ChartPiece
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

noncomputable def chartComplex {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
  hC.isPolyhedron.exists_simplicialComplex.choose

theorem chartComplex_faces_finite {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    (chartComplex hC).faces.Finite :=
  hC.isPolyhedron.exists_simplicialComplex.choose_spec.1

theorem chartComplex_space {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    (chartComplex hC).space = C :=
  hC.isPolyhedron.exists_simplicialComplex.choose_spec.2

variable (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
theorem injOn_symm_of_subset_target {C : Set (EuclideanSpace ℝ (Fin n))} (hCe : C ⊆ e.target) :
    InjOn e.symm C :=
  e.symm.injOn.mono (by
    rw [OpenPartialHomeomorph.symm_source]
    exact hCe)

theorem isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPolyhedron C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (e' ∘ e.symm) (C ∩ e.symm ⁻¹' e'.source) := by
  have hpl : IsPiecewiseAffineOn (e.symm ≫ₕ e') (e.target ∩ e.symm ⁻¹' e'.source) := by
    have h := (mem_plGroupoid_iff.mp (StructureGroupoid.compatible (plGroupoid n) he he')).1
    rwa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at h
  have h := hpl.inter_of_isPolyhedron hC
  have hdom : e.target ∩ e.symm ⁻¹' e'.source ∩ C = C ∩ e.symm ⁻¹' e'.source := by
    ext y
    constructor
    · rintro ⟨⟨-, hy⟩, hyC⟩
      exact ⟨hyC, hy⟩
    · rintro ⟨hyC, hy⟩
      exact ⟨⟨hCe hyC, hy⟩, hyC⟩
  rw [hdom] at h
  exact h.congr fun _ _ => rfl

theorem isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPolyhedron C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (Function.invFunOn e.symm C ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (e.symm '' C)) := by
  have hpl : IsPiecewiseAffineOn (e'.symm ≫ₕ e) (e'.target ∩ e'.symm ⁻¹' e.source) := by
    have h := (mem_plGroupoid_iff.mp (StructureGroupoid.compatible (plGroupoid n) he' he)).1
    rwa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at h
  have h := hpl.inter_preimage_of_isPolyhedron hC
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have hdom : e'.target ∩ e'.symm ⁻¹' e.source ∩ (e'.symm ≫ₕ e) ⁻¹' C =
      e'.target ∩ e'.symm ⁻¹' (e.symm '' C) := by
    rw [himg]
    ext y
    simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply]
    tauto
  rw [hdom] at h
  refine h.congr fun y hy => ?_
  obtain ⟨-, hy⟩ := hy
  rw [mem_preimage, himg] at hy
  change Function.invFunOn e.symm C (e'.symm y) = e (e'.symm y)
  calc
    Function.invFunOn e.symm C (e'.symm y) = Function.invFunOn e.symm C (e.symm (e (e'.symm y))) :=
        by
      rw [e.left_inv hy.1]
    _ = e (e'.symm y) := (injOn_symm_of_subset_target e hCe).leftInvOn_invFunOn hy.2

theorem isPiecewiseAffineOn_chart_symm_chart [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (e' ∘ e.symm) (C ∩ e.symm ⁻¹' e'.source) :=
  isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron e he hC.isPolyhedron hCe e' he'

theorem isPiecewiseAffineOn_chart_chart_symm [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (Function.invFunOn e.symm C ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (e.symm '' C)) :=
  isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron e he hC.isPolyhedron hCe e' he'

noncomputable def chartPiece [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    PLPieceIn (EuclideanSpace ℝ (Fin n)) n X (e.symm '' C) where
  complex := chartComplex hC
  finite_faces := chartComplex_faces_finite hC
  map := e.symm
  bijOn := by
    rw [chartComplex_space]
    exact (injOn_symm_of_subset_target e hCe).bijOn_image
  continuousOn := by
    rw [chartComplex_space]
    exact e.continuousOn_symm.mono hCe
  isPiecewiseAffineOn_chart := fun e' he' => by
    rw [chartComplex_space]
    exact isPiecewiseAffineOn_chart_symm_chart e he hC hCe e' he'
  isPiecewiseAffineOn_chart_symm := fun e' he' => by
    rw [chartComplex_space]
    exact isPiecewiseAffineOn_chart_chart_symm e he hC hCe e' he'

theorem chartPiece_map [HasGroupoid X (plGroupoid n)] (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    (chartPiece e he hC hCe).map = e.symm := rfl

theorem chartPiece_space [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) : (chartPiece e he hC hCe).complex.space = C :=
  chartComplex_space hC

theorem exists_isHPolytope_image_symm_mem_nhds (x : X) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧
      C ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C ∈ 𝓝 x := by
  have hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := mem_chart_source _ x
  obtain ⟨C, hC, hCe, hCnhds⟩ := exists_isHPolytope_subset_mem_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hx))
  refine ⟨C, hC, hCe, ?_⟩
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) x).symm_image_eq_source_inter_preimage hCe]
  exact Filter.inter_mem ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hx)
    (((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousAt hx).preimage_mem_nhds hCnhds)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ChartPiece


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.ChartGlue ====
section Mod_ChartGlue
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {X : Type u}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPieceIn.image_inter_preimage {Y : Set X} (T : PLPieceIn E n X Y) (V : Set X) :
    T.map '' (T.complex.space ∩ T.map ⁻¹' V) = Y ∩ V := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxV⟩, rfl⟩
    exact ⟨T.bijOn.mapsTo hx, hxV⟩
  · rintro y ⟨hy, hyV⟩
    obtain ⟨x, hx, rfl⟩ := T.bijOn.surjOn hy
    exact ⟨x, ⟨hx, hyV⟩, rfl⟩

theorem PLPieceIn.isPolyhedron_inter_preimage_chart [FiniteDimensional ℝ E] [T2Space X]
    {Y : Set X} (T : PLPieceIn E n X Y) (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    IsPolyhedron (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) := by
  have hfin := T.finite_faces.to_subtype
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have heq : T.complex.space ∩ T.map ⁻¹' e.source ∩ (e ∘ T.map) ⁻¹' C =
      T.complex.space ∩ T.map ⁻¹' (e.symm '' C) := by
    rw [himg]
    ext x
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
    tauto
  have hclosed : IsClosed (e.symm '' C) :=
    (hC.isPolyhedron.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hCe)).isClosed
  have hcomp : IsCompact (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) :=
    (PiecewiseLinear.isPolyhedron_space T.complex).isCompact.of_isClosed_subset
      (T.continuousOn.preimage_isClosed_of_isClosed
        (PiecewiseLinear.isPolyhedron_space T.complex).isClosed hclosed) inter_subset_left
  rw [← heq] at hcomp ⊢
  exact isPolyhedron_inter_preimage_of_isCompact (T.isPiecewiseAffineOn_chart e he) hC hcomp

open Classical in
theorem PLPieceIn.exists_glue_chart_with_regularNeighborhood [FiniteDimensional ℝ E] [DecidableEq E]
    [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces)
    (hdis : Disjoint (regularNeighborhoodIn T.complex B.space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) :
    ∃ T' : PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × EuclideanSpace ℝ (Fin n) × ℝ),
        ∃ φ : E → E × EuclideanSpace ℝ (Fin n) × ℝ,
          ∃ φ' : E × EuclideanSpace ℝ (Fin n) × ℝ → E,
            B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.map (simplicialMap B φ x) = T.map x) ∧
                T'.map '' (regularNeighborhoodIn T'.complex B'.space).space ⊆
                  T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  have hfinK := T.finite_faces.to_subtype
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have hApoly := T.isPolyhedron_inter_preimage_chart e he hC hCe
  obtain ⟨K₁, hK₁, hfin₁, hBK₁, hA₁space⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex T.complex B hB hApoly
      inter_subset_left hdis
  have hBQ : Disjoint B.space (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) :=
    hdis.mono_left fun x hx => mem_of_mem_nhdsWithin (space_mono_of_faces_subset hB hx)
      (regularNeighborhoodIn_mem_nhdsWithin T.complex B.space hx)
  have hfinK₁ := hfin₁.to_subtype
  have hfinA₁ :=
    (restrict_faces_finite K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).to_subtype
  have hplA : IsPiecewiseAffineOn (e ∘ T.map)
      (PiecewiseLinear.restrict K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).space := by
    rw [hA₁space]
    refine (T.isPiecewiseAffineOn_chart e he).mono_of_isPolyhedron hApoly ?_
    rintro x ⟨hx, hxV⟩
    rw [mem_preimage, himg] at hxV
    exact ⟨hx, hxV.1⟩
  obtain ⟨A₂, hA₂, hfinA₂, hAff⟩ := hplA.exists_isSubdivision_affineOn_faces _
  have hfinA₂' := hfinA₂.to_subtype
  have hA₂space : A₂.space = T.complex.space ∩ T.map ⁻¹' (e.symm '' C) :=
    hA₂.space_eq.trans hA₁space
  have hBA₁ : Disjoint B.space
      (PiecewiseLinear.restrict K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).space :=
    hA₁space.symm ▸ hBQ
  obtain ⟨K₂, hK₂, hfinK₂, hBK₂, hA₂K₂, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hBK₁ (restrict_faces_subset K₁ _) hBA₁ hA₂
  have hfinK₂' := hfinK₂.to_subtype
  have hinjA : InjOn (e ∘ T.map) A₂.space := by
    rw [hA₂space]
    refine e.injOn.comp (T.bijOn.injOn.mono inter_subset_left) ?_
    rintro x ⟨hx, hxV⟩
    rw [mem_preimage, himg] at hxV
    exact hxV.1
  have hsimpA : EqOn (simplicialMap A₂ (e ∘ T.map)) (e ∘ T.map) A₂.space :=
    simplicialMap_eq_of_forall_affineOn A₂ _ hAff
  have hinjB : InjOn (simplicialMap A₂ (e ∘ T.map)) A₂.space := fun x hx y hy hxy =>
    hinjA hx hy (by rw [← hsimpA hx, ← hsimpA hy]; exact hxy)
  have hindB : ∀ s ∈ A₂.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image (e ∘ T.map)} → EuclideanSpace ℝ (Fin n)) :=
    fun s hs => by
      obtain ⟨Af, hAf⟩ := hAff s hs
      have himgs : s.image (e ∘ T.map) = s.image Af :=
        Finset.image_congr fun v hv => hAf (subset_convexHull ℝ _ hv)
      rw [himgs]
      refine affineIndependent_image_of_injOn_convexHull Af (A₂.indep hs) fun x hx y hy hxy =>
        hinjA (A₂.convexHull_subset_space hs hx) (A₂.convexHull_subset_space hs hy) ?_
      rw [hAf hx, hAf hy]
      exact hxy
  obtain ⟨φ', hφ'⟩ := exists_isGlueIso_simplicialImage A₂ (e ∘ T.map) hindB hinjB
  have hfinB := (simplicialImage_faces_finite A₂ (e ∘ T.map) hindB hinjB).to_subtype
  have hBspace : (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space =
      e '' (T.map '' (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) := by
    rw [simplicialImage_space, hsimpA.image_eq, hA₂space, image_comp]
  have hBC : (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space ⊆
      (chartPiece e he hC hCe).complex.space := by
    rw [hBspace, chartPiece_space, T.image_inter_preimage, himg]
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact hy.2
  have hfinKc := (chartPiece e he hC hCe).finite_faces.to_subtype
  obtain ⟨Kc₁, hKc₁, hfinc₁, hB₂⟩ := exists_isSubdivision_restrict_isSubdivision
    (chartPiece e he hC hCe).complex (simplicialImage A₂ (e ∘ T.map) hindB hinjB) hBC
  have hfinKc₁ := hfinc₁.to_subtype
  have hfinB₂ :=
    (restrict_faces_finite Kc₁ (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space).to_subtype
  obtain ⟨A₃, hA₃, hfinA₃, hiso⟩ := hφ'.exists_isSubdivision _ hB₂
  have hfinA₃' := hfinA₃.to_subtype
  have hBA₂ : Disjoint B.space A₂.space := hA₂space.symm ▸ hBQ
  obtain ⟨K₃, hK₃, hfinK₃, hBK₃, hA₃K₃, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hBK₂ hA₂K₂ hBA₂ hA₃
  have hcompat : ∀ x ∈ A₃.space,
      ((chartPiece e he hC hCe).subdivide Kc₁ hKc₁ hfinc₁).map
        (simplicialMap A₃ (simplicialMap A₂ (e ∘ T.map)) x) =
      (T.subdivide _ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).map x := by
    intro x hx
    change e.symm (simplicialMap A₃ (simplicialMap A₂ (e ∘ T.map)) x) = T.map x
    have hxA₂ : x ∈ A₂.space := hA₃.space_eq ▸ hx
    have haff₃ : ∀ s ∈ A₃.faces, ∃ Af : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        EqOn (simplicialMap A₂ (e ∘ T.map)) Af (convexHull ℝ (s : Set E)) := fun s hs => by
      obtain ⟨s', hs', hss'⟩ := hA₃.exists_face_subset hs
      obtain ⟨Af, hAf⟩ := exists_affineMap_eqOn_simplicialMap A₂ (e ∘ T.map) hs'
      exact ⟨Af, hAf.mono hss'⟩
    rw [simplicialMap_eq_of_forall_affineOn A₃ _ haff₃ hx, hsimpA hxA₂]
    have hxV : T.map x ∈ e.symm '' C :=
      (hA₂space ▸ hxA₂ : x ∈ T.complex.space ∩ T.map ⁻¹' (e.symm '' C)).2
    rw [himg] at hxV
    exact e.left_inv hxV.1
  have hoverlap : Y ∩ e.symm '' C =
      (T.subdivide _ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).map '' A₃.space := by
    change Y ∩ e.symm '' C = T.map '' A₃.space
    rw [hA₃.space_eq, hA₂space, T.image_inter_preimage]
  obtain ⟨T', B', φ, φ', hB', hiso', hmap, hneigh⟩ :=
    (T.subdivide K₃ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).exists_glue_with_regularNeighborhood
    ((chartPiece e he hC hCe).subdivide Kc₁ hKc₁ hfinc₁) hiso hA₃K₃
    (restrict_faces_subset Kc₁ _) hcompat hoverlap B hBK₃ (hA₃.space_eq.symm ▸ hBA₂)
  exact ⟨T', B', φ, φ', hB', hiso', hmap, hneigh.trans
    (image_mono (regularNeighborhoodIn_space_subset_of_isSubdivision
      (hK₃.trans (hK₂.trans hK₁)) B.space))⟩

open Classical in
theorem PLPieceIn.exists_glue_chart_preserving_subcomplex [FiniteDimensional ℝ E] [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces)
    (hdis : Disjoint (regularNeighborhoodIn T.complex B.space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) :
    ∃ T' : PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × EuclideanSpace ℝ (Fin n) × ℝ),
        ∃ φ : E → E × EuclideanSpace ℝ (Fin n) × ℝ,
          ∃ φ' : E × EuclideanSpace ℝ (Fin n) × ℝ → E,
            B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              ∀ x ∈ B.space, T'.map (simplicialMap B φ x) = T.map x := by
  obtain ⟨T', B', φ, φ', hB', hiso, hmap, -⟩ :=
    T.exists_glue_chart_with_regularNeighborhood e he hC hCe B hB hdis
  exact ⟨T', B', φ, φ', hB', hiso, hmap⟩

theorem PLPieceIn.exists_glue_chart [FiniteDimensional ℝ E] [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    Nonempty (PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C)) := by
  classical
  have hdis : Disjoint (regularNeighborhoodIn T.complex
      (⊥ : Geometry.SimplicialComplex ℝ E).space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) := by
    rw [Set.disjoint_left]
    intro x hx _
    obtain ⟨s, ⟨_, t, _, _, y, _, hy⟩, _⟩ :=
      (regularNeighborhoodIn T.complex
        (⊥ : Geometry.SimplicialComplex ℝ E).space).mem_space_iff.mp hx
    simp only [space_bot, Set.mem_empty_iff_false] at hy
  obtain ⟨T', -⟩ := T.exists_glue_chart_preserving_subcomplex e he hC hCe ⊥
    (fun _ hs => hs.elim) hdis
  exact ⟨T'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ChartGlue


-- ==== DifferentialGeometry.Topology.PiecewiseLinear.PieceParametrization ====
section Mod_PieceParametrization
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem PLPieceIn.isClosedEmbedding [T2Space X] {Y : Set X} (T : PLPieceIn E n X Y) :
    IsClosedEmbedding (fun x : T.complex.space => T.map x) := by
  let _ : CompactSpace T.complex.space := isCompact_iff_compactSpace.mp
      T.isPolyhedron_space.isCompact
  exact T.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hxy => Subtype.ext (T.bijOn.injOn x.2 y.2 hxy))

noncomputable def PLPieceIn.homeomorph [T2Space X] {Y : Set X} (T : PLPieceIn E n X Y) :
    T.complex.space ≃ₜ Y :=
  T.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    change range (T.map ∘ ((↑) : T.complex.space → E)) = Y
    rw [range_comp, Subtype.range_coe, T.bijOn.image_eq]))

theorem PLPieceIn.homeomorph_apply_coe [T2Space X] {Y : Set X} (T : PLPieceIn E n X Y)
    (x : T.complex.space) : (T.homeomorph x : X) = T.map x := rfl
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def PLPieceIn.precomp {Y : Set X} (T : PLPieceIn F n X Y)
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) {f : E → F}
    (hf : IsPLHomeomorphOn f K.space T.complex.space) : PLPieceIn E n X Y := by
  have hbij : BijOn (T.map ∘ f) K.space Y := T.bijOn.comp hf.bijOn
  refine ⟨K, hK, T.map ∘ f, hbij,
    T.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn hf.bijOn.mapsTo, ?_, ?_⟩
  · intro e he
    have h := (T.isPiecewiseAffineOn_chart e he).comp hf.isPiecewiseAffineOn
    have heq : K.space ∩ f ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source) =
        K.space ∩ (T.map ∘ f) ⁻¹' e.source := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
        fun hx => ⟨hx.1, hf.bijOn.mapsTo hx.1, hx.2⟩⟩
    rw [heq] at h
    exact h.congr fun _ _ => rfl
  · intro e he
    have h := hf.symm.isPiecewiseAffineOn.comp (T.isPiecewiseAffineOn_chart_symm e he)
    have hsub : e.target ∩ e.symm ⁻¹' Y ⊆
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' T.complex.space :=
      fun _ hy => T.bijOn.surjOn.mapsTo_invFunOn hy.2
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun y hy => ?_
    have hyT : Function.invFunOn T.map T.complex.space (e.symm y) ∈ T.complex.space :=
      T.bijOn.surjOn.mapsTo_invFunOn hy.2
    apply hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy.2)
      (hf.bijOn.surjOn.mapsTo_invFunOn hyT)
    change (T.map ∘ f) (Function.invFunOn (T.map ∘ f) K.space (e.symm y)) =
      T.map (f (Function.invFunOn f K.space
        (Function.invFunOn T.map T.complex.space (e.symm y))))
    rw [hbij.invOn_invFunOn.2 hy.2, hf.bijOn.invOn_invFunOn.2 hyT,
      T.bijOn.invOn_invFunOn.2 hy.2]

theorem PLPieceIn.precomp_complex {Y : Set X} (T : PLPieceIn F n X Y)
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) {f : E → F}
    (hf : IsPLHomeomorphOn f K.space T.complex.space) : (T.precomp K hK hf).complex = K := rfl

theorem PLPieceIn.precomp_map {Y : Set X} (T : PLPieceIn F n X Y)
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) {f : E → F}
    (hf : IsPLHomeomorphOn f K.space T.complex.space) : (T.precomp K hK hf).map = T.map ∘ f := rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PieceParametrization


-- ==== CompactEmbeddingApproximation (minimal) ====
section Mod_CompactInv
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
theorem continuousOn_invFunOn_image_of_isCompact {X Y : Type*} [Nonempty X] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hinj : InjOn f s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ s), (hs.inter_left hC).image_of_continuousOn (hf.mono inter_subset_right)
    |>.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxC, hxs⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hinj.leftInvOn_invFunOn hxs]; exact hxC, ⟨x, hxs, rfl⟩⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_CompactInv

-- ==== ExhaustionGeneral (minimal) ====
section Mod_ExhMinimal
open Set Topology
open scoped Manifold
namespace DifferentialGeometry.Topology.PiecewiseLinear
universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
theorem exists_isHPolytope_image_symm_mem_nhds_subset {U : Set X} (hU : IsOpen U)
    {x : X} (hxU : x ∈ U) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧
      C ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C ∈ 𝓝 x ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C ⊆ U := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have htarget : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds
        (by simpa only [e.left_inv hx] using hU.mem_nhds hxU))
  obtain ⟨C, hC, hCt, hCnhds⟩ := exists_isHPolytope_subset_mem_nhds htarget
  have hCe : C ⊆ e.target := hCt.trans inter_subset_left
  refine ⟨C, hC, hCe, ?_, ?_⟩
  · change e.symm '' C ∈ 𝓝 x
    rw [e.symm_image_eq_source_inter_preimage hCe]
    exact Filter.inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx).preimage_mem_nhds
        hCnhds)
  · rintro y ⟨z, hz, rfl⟩
    exact (hCt hz).2
end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ExhMinimal

-- ==== RelativeExhaustion (homology-free core) ====
section Mod_RelExhCore
open Set Topology Metric
open scoped Manifold
namespace DifferentialGeometry.Topology.PiecewiseLinear
universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [T2Space X] [HasGroupoid X (plGroupoid n)]
open Classical in
theorem PLPiece.exists_union_chart_with_regularNeighborhood {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (hdis : Disjoint (T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space)
      (e.symm '' C)) :
    ∃ T' : PLPiece n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space ⊆
                  T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space := by
  have hdis' : Disjoint (regularNeighborhoodIn T.piece.complex B.space).space
      (T.piece.complex.space ∩ T.piece.map ⁻¹' (e.symm '' C)) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩ hy.2
  obtain ⟨Q, A, φ, φ', hA, hiso, hmap, hreg⟩ :=
    T.piece.exists_glue_chart_with_regularNeighborhood e he hC hCe B hB hdis'
  obtain ⟨T', B', ψ, ψ', hB', hiso', hmap', hreg'⟩ := Q.exists_pLPiece_with_regularNeighborhood A hA
  refine ⟨T', B', ψ ∘ φ, φ' ∘ ψ', hB', hiso.trans hiso', ?_, hreg'.subset.trans hreg⟩
  intro x hx
  rw [← hiso.simplicialMap_comp ψ hx]
  exact (hmap' _ (hiso.mapsTo_left hx)).trans (hmap x hx)

open Classical in
theorem PLPiece.exists_union_charts_with_regularNeighborhood {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces) {ι : Type*} (V : ι → Set X)
    (hV : ∀ i, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      e ∈ atlas (EuclideanSpace ℝ (Fin n)) X ∧
        ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧ C ⊆ e.target ∧ V i = e.symm '' C)
    (t : Finset ι)
    (hdis : ∀ i ∈ t, Disjoint (T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space)
      (V i)) :
    ∃ T' : PLPiece n X (Y ∪ ⋃ i ∈ t, V i),
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space ⊆
                  T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space := by
  revert hdis
  induction t using Finset.induction_on with
  | empty =>
    intro _
    have hset : Y ∪ ⋃ i ∈ (∅ : Finset ι), V i = Y := by simp
    rw [hset]
    refine ⟨T, B, id, id, hB, ⟨fun s hs => by simpa using hs,
      fun s hs => by simpa using hs, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, Subset.refl _⟩
    intro x hx
    exact congrArg T.piece.map (simplicialMap_eq_of_forall_affineOn B id
      (fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩) hx)
  | @insert a t _ ih =>
    intro hdis
    obtain ⟨T₁, B₁, φ, φ', hB₁, hiso, hmap, hreg⟩ :=
      ih (fun i hi => hdis i (Finset.mem_insert_of_mem hi))
    obtain ⟨e, he, C, hC, hCe, hVa⟩ := hV a
    have hdis₁ : Disjoint (T₁.piece.map '' (regularNeighborhoodIn T₁.piece.complex B₁.space).space)
        (e.symm '' C) := hVa ▸ (hdis a (Finset.mem_insert_self a t)).mono_left hreg
    have hset : (Y ∪ ⋃ i ∈ t, V i) ∪ e.symm '' C = Y ∪ ⋃ i ∈ insert a t, V i := by
      rw [Finset.set_biUnion_insert, ← hVa]
      ext x
      simp only [mem_union]
      tauto
    rw [← hset]
    obtain ⟨T₂, B₂, ψ, ψ', hB₂, hiso', hmap', hreg'⟩ :=
      T₁.exists_union_chart_with_regularNeighborhood B₁ hB₁ e he hC hCe hdis₁
    refine ⟨T₂, B₂, ψ ∘ φ, φ' ∘ ψ', hB₂, hiso.trans hiso', ?_, hreg'.trans hreg⟩
    intro x hx
    rw [← hiso.simplicialMap_comp ψ hx]
    exact (hmap' _ (hiso.mapsTo_left hx)).trans (hmap x hx)

open Classical in
theorem PLPiece.exists_neighborhood_preserving_subcomplex {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces)
    (hBY : T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space ⊆ interior Y)
    {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hYU : Y ⊆ U) (hCU : C ⊆ U) :
    ∃ Q : Set X, ∃ T' : PLPiece n X Q,
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            Y ∪ C ⊆ interior Q ∧ Q ⊆ U ∧ B'.faces ⊆ T'.piece.complex.faces ∧
              IsGlueIso B B' φ φ' ∧
                (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x) ∧
                  T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space ⊆
                    T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space := by
  let D := T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space
  have hDc : IsCompact D :=
    (T.piece.restrict (regularNeighborhoodIn T.piece.complex B.space) (fun _ hs => hs.1)).isCompact
  let S := (Y ∪ C) \ interior Y
  have hS : IsCompact S := (T.piece.isCompact.union hC).diff isOpen_interior
  have hSU : S ⊆ U \ D := by
    intro x hx
    exact ⟨hx.1.elim (fun h => hYU h) (fun h => hCU h), fun h => hx.2 (hBY h)⟩
  have hlocal : ∀ x : S, ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope P ∧
      P ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).target ∧
        (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).symm '' P ∈ 𝓝 (x : X) ∧
          (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).symm '' P ⊆ U \ D := fun x =>
    exists_isHPolytope_image_symm_mem_nhds_subset (hU.sdiff hDc.isClosed) (hSU x.property)
  choose P hP hPe hPx hPU using hlocal
  let V : S → Set X := fun x => (chartAt (EuclideanSpace ℝ (Fin n)) (x : X)).symm '' P x
  have hcover : S ⊆ ⋃ x : S, interior (V x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hPx ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : S => interior (V x))
    (fun _ => isOpen_interior) hcover
  have hV : ∀ i : S, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      e ∈ atlas (EuclideanSpace ℝ (Fin n)) X ∧
        ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope P ∧ P ⊆ e.target ∧ V i = e.symm '' P :=
    fun i => ⟨chartAt _ (i : X), chart_mem_atlas _ _, P i, hP i, hPe i, rfl⟩
  have hdis : ∀ i ∈ t, Disjoint D (V i) := by
    intro i _
    rw [Set.disjoint_left]
    exact fun x hx hy => (hPU i hy).2 hx
  obtain ⟨T', B', φ, φ', hB', hiso, hmap, hreg⟩ :=
    T.exists_union_charts_with_regularNeighborhood B hB V hV t hdis
  refine ⟨Y ∪ ⋃ i ∈ t, V i, T', B', φ, φ', ?_, ?_, hB', hiso, hmap, hreg⟩
  · intro x hx
    by_cases hxY : x ∈ interior Y
    · exact interior_mono subset_union_left hxY
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht ⟨hx, hxY⟩)
      exact interior_mono (fun y hy => Or.inr (mem_iUnion₂.mpr ⟨i, hi, hy⟩)) hxi
  · refine union_subset hYU (iUnion₂_subset fun i _ => ?_)
    exact (hPU i).trans sdiff_subset

omit [HasGroupoid X (plGroupoid n)] in
open Classical in
theorem PLPieceIn.exists_subdivided_core_preserving_subcomplex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set X} (T : PLPieceIn E n X Q) (A : Geometry.SimplicialComplex ℝ E)
    (hA : A.faces ⊆ T.complex.faces)
    (hAQ : T.map '' (regularNeighborhoodIn T.complex A.space).space ⊆ interior Q)
    {C : Set X} (hC : IsCompact C) (hCQ : C ⊆ interior Q) :
    ∃ (T' : PLPieceIn E n X Q) (L : Geometry.SimplicialComplex ℝ E),
      L.faces ⊆ T'.complex.faces ∧ A.faces ⊆ L.faces ∧ C ⊆ T'.map '' L.space ∧
        T'.map = T.map ∧
          T'.map '' (regularNeighborhoodIn T'.complex L.space).space ⊆ interior Q := by
  have := T.finite_faces.to_subtype
  have hcompact := (PiecewiseLinear.isPolyhedron_space T.complex).isCompact
  obtain ⟨O, hO, hpre⟩ := continuousOn_iff'.mp T.continuousOn (interior Q) isOpen_interior
  let D := (regularNeighborhoodIn T.complex A.space).space
  let C' := T.complex.space ∩ T.map ⁻¹' C
  have hC' : IsCompact C' := hcompact.of_isClosed_subset
    (T.continuousOn.preimage_isClosed_of_isClosed hcompact.isClosed hC.isClosed) inter_subset_left
  have hD : IsCompact D := (PiecewiseLinear.isPolyhedron_space
    (regularNeighborhoodIn T.complex A.space)).isCompact
  have hC'O : C' ⊆ O := by
    intro x hx
    have hh : x ∈ T.map ⁻¹' interior Q ∩ T.complex.space := ⟨hCQ hx.2, hx.1⟩
    rw [hpre] at hh
    exact hh.1
  have hDO : D ⊆ O := by
    intro x hx
    have hh : x ∈ T.map ⁻¹' interior Q ∩ T.complex.space :=
      ⟨hAQ ⟨x, hx, rfl⟩, space_regularNeighborhoodIn_subset _ _ hx⟩
    rw [hpre] at hh
    exact hh.1
  have hAD : A.space ⊆ D := fun x hx =>
    mem_of_mem_nhdsWithin (space_mono_of_faces_subset hA hx)
      (regularNeighborhoodIn_mem_nhdsWithin T.complex A.space hx)
  obtain ⟨δ, hδ, hthick⟩ := (hC'.union hD).exists_cthickening_subset_open hO
    (union_subset hC'O hDO)
  let ε := δ / 4
  have hε : 0 < ε := div_pos hδ (by norm_num)
  have hcardE : ∀ s ∈ T.complex.faces, s.card ≤ Module.finrank ℝ E + 1 := fun s hs => by
    have h := (T.complex.indep hs).card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : s → E)))
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.add_le_add_right h2 1)
  obtain ⟨R, hR, hfinR, hAR, hfaces⟩ := exists_isSubdivision_diam_lt_preserving_subcomplex
    T.complex A hA hcardE hε
  have := hfinR.to_subtype
  let L₀ := regularNeighborhoodIn R (C' ∪ A.space)
  let L₁ := regularNeighborhoodIn R L₀.space
  have hbase : C' ∪ A.space ⊆ cthickening 0 (C' ∪ D) :=
    (union_subset subset_union_left (hAD.trans subset_union_right)).trans
      (self_subset_cthickening _)
  have hbound₀ : L₀.space ⊆ cthickening ε (C' ∪ D) := by
    simpa only [add_zero] using regularNeighborhoodIn_space_subset_cthickening R hε.le le_rfl
      hfaces subset_union_right hbase
  have hbound₁ : L₁.space ⊆ cthickening (ε + ε) (C' ∪ D) :=
    regularNeighborhoodIn_space_subset_cthickening R hε.le hε.le hfaces subset_union_right hbound₀
  have hL₁O : L₁.space ⊆ O :=
    hbound₁.trans ((cthickening_mono (by dsimp [ε]; linarith) _).trans hthick)
  have hAL₀ : A.faces ⊆ L₀.faces := fun s hs =>
    ⟨hAR hs, s, hAR hs, Finset.Subset.refl s,
      s.centroid ℝ id, s.centroid_mem_convexHull (A.nonempty_of_mem_faces hs),
        Or.inr (A.convexHull_subset_space hs
          (s.centroid_mem_convexHull (A.nonempty_of_mem_faces hs)))⟩
  have hL₀R : L₀.faces ⊆ R.faces := fun _ hs => hs.1
  have hC'L₀ : C' ⊆ L₀.space := fun x hx =>
    mem_of_mem_nhdsWithin (hR.space_eq.symm ▸ hx.1)
      (regularNeighborhoodIn_mem_nhdsWithin R (C' ∪ A.space) (Or.inl hx))
  refine ⟨T.subdivide R hR hfinR, L₀, hL₀R, hAL₀, ?_, rfl, ?_⟩
  · intro y hy
    obtain ⟨x, hxK, rfl⟩ := T.bijOn.surjOn (interior_subset (hCQ hy))
    exact ⟨x, hC'L₀ ⟨hxK, hy⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxK : x ∈ T.complex.space := hR.space_eq ▸ space_regularNeighborhoodIn_subset _ _ hx
    have hh : x ∈ O ∩ T.complex.space := ⟨hL₁O hx, hxK⟩
    rw [← hpre] at hh
    exact hh.1

open Classical in
theorem PLPiece.exists_neighborhood_with_core {Y : Set X} (T : PLPiece n X Y)
    (B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim)))
    (hB : B.faces ⊆ T.piece.complex.faces)
    (hBY : T.piece.map '' (regularNeighborhoodIn T.piece.complex B.space).space ⊆ interior Y)
    {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hYU : Y ⊆ U) (hCU : C ⊆ U) :
    ∃ Q : Set X, ∃ T' : PLPiece n X Q,
      ∃ L A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim),
            Q ⊆ U ∧ L.faces ⊆ T'.piece.complex.faces ∧ Y ∪ C ⊆ T'.piece.map '' L.space ∧
              Y ∪ C ⊆ interior Q ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex L.space).space ⊆
                  interior Q ∧ A.faces ⊆ L.faces ∧ IsGlueIso B A φ φ' ∧
                    ∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.piece.map x := by
  obtain ⟨Q, TQ, A, φ, φ', hYQ, hQU, hA, hiso, hmap, hreg⟩ :=
    T.exists_neighborhood_preserving_subcomplex B hB hBY hC hU hYU hCU
  have hAQ : TQ.piece.map '' (regularNeighborhoodIn TQ.piece.complex A.space).space ⊆
      interior Q := hreg.trans (hBY.trans (interior_subset.trans (fun _ hy => hYQ (Or.inl hy))))
  obtain ⟨TP, L, hL, hAL, hcover, hTP, hdeep⟩ :=
    TQ.piece.exists_subdivided_core_preserving_subcomplex A hA hAQ
      (T.piece.isCompact.union hC) hYQ
  refine ⟨Q, ⟨TQ.ambientDim, TP⟩, L, A, φ, φ', hQU, hL, hcover, hYQ, hdeep, hAL, hiso, ?_⟩
  intro x hx
  change TP.map (simplicialMap B φ x) = T.piece.map x
  rw [hTP]
  exact hmap x hx

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelExhCore

-- ==== LocallyFinitePieceTower (minimal) ====
section Mod_LFTower
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
universe u
open Classical in
structure LocallyFinitePieceTower (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (U : Set X) where
  N : ℕ → Set X
  piece : ∀ i, PLPiece n X (N i)
  subset_nhdsWithin : ∀ i, ∀ x ∈ N i, N (i + 1) ∈ 𝓝[U] x
  iUnion_eq : ⋃ i, N i = U
  core : ∀ i, Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (piece i).ambientDim))
  core_le : ∀ i, (core i).faces ⊆ (piece i).piece.complex.faces
  subset_core : ∀ i, N i ⊆ (piece (i + 1)).piece.map '' (core (i + 1)).space
  coreImage : ∀ i,
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (piece (i + 1)).ambientDim))
  coreImage_le : ∀ i, (coreImage i).faces ⊆ (core (i + 1)).faces
  embed : ∀ i, EuclideanSpace ℝ (Fin (piece i).ambientDim) →
    EuclideanSpace ℝ (Fin (piece (i + 1)).ambientDim)
  embedInv : ∀ i, EuclideanSpace ℝ (Fin (piece (i + 1)).ambientDim) →
    EuclideanSpace ℝ (Fin (piece i).ambientDim)
  embed_isGlueIso : ∀ i, IsGlueIso (core i) (coreImage i) (embed i) (embedInv i)
  map_embed : ∀ i, ∀ x ∈ (core i).space,
    (piece (i + 1)).piece.map (simplicialMap (core i) (embed i) x) = (piece i).piece.map x

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}

namespace LocallyFinitePieceTower

variable (T : LocallyFinitePieceTower n X U)

def coreSpace (i : ℕ) : Set X := (T.piece i).piece.map '' (T.core i).space

theorem subset (i : ℕ) : T.N i ⊆ U :=
  (subset_iUnion T.N i).trans T.iUnion_eq.subset

theorem core_space_subset (i : ℕ) : T.coreSpace i ⊆ T.N i := by
  rintro x ⟨y, hy, rfl⟩
  exact (T.piece i).piece.bijOn.mapsTo (space_mono_of_faces_subset (T.core_le i) hy)

theorem core_space_subset_union (i : ℕ) : T.coreSpace i ⊆ U :=
  (T.core_space_subset i).trans (T.subset i)

theorem monotone : Monotone T.N :=
  monotone_nat_of_le_succ fun i => (T.subset_core i).trans (T.core_space_subset (i + 1))

theorem core_space_monotone : Monotone T.coreSpace :=
  monotone_nat_of_le_succ fun i => (T.core_space_subset i).trans (T.subset_core i)

theorem iUnion_core_space : ⋃ i, T.coreSpace i = U := by
  apply Subset.antisymm
  · exact iUnion_subset T.core_space_subset_union
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (T.iUnion_eq.symm ▸ hx)
    exact mem_iUnion.mpr ⟨i + 1, T.subset_core i hi⟩

theorem exists_mem_core_space {x : X} (hx : x ∈ U) : ∃ i, x ∈ T.coreSpace i :=
  mem_iUnion.mp (T.iUnion_core_space.symm ▸ hx)

theorem core_faces_finite (i : ℕ) : (T.core i).faces.Finite :=
  (T.piece i).piece.finite_faces.subset (T.core_le i)

theorem coreImage_faces_finite (i : ℕ) : (T.coreImage i).faces.Finite :=
  (T.core_faces_finite (i + 1)).subset (T.coreImage_le i)

theorem isCompact (i : ℕ) : IsCompact (T.N i) := (T.piece i).piece.isCompact

theorem isCompact_core_space (i : ℕ) : IsCompact (T.coreSpace i) :=
  ((T.piece i).piece.restrict (T.core i) (T.core_le i)).isCompact

open Classical in
theorem embed_isPLHomeomorphOn (i : ℕ) :
    IsPLHomeomorphOn (simplicialMap (T.core i) (T.embed i))
      (T.core i).space (T.coreImage i).space := by
  have := (T.core_faces_finite i).to_subtype
  have := (T.coreImage_faces_finite i).to_subtype
  exact (T.embed_isGlueIso i).isPLHomeomorphOn

open Classical in
theorem embed_mapsTo_core (i : ℕ) :
    MapsTo (simplicialMap (T.core i) (T.embed i)) (T.core i).space (T.core (i + 1)).space :=
  fun _ hx => space_mono_of_faces_subset (T.coreImage_le i)
    ((T.embed_isGlueIso i).mapsTo_left hx)

theorem core_space_mem_nhdsWithin {i : ℕ} {x : X} (hx : x ∈ T.N i) :
    T.coreSpace (i + 2) ∈ 𝓝[U] x :=
  Filter.mem_of_superset (T.subset_nhdsWithin i x hx) (T.subset_core (i + 1))

theorem subset_interior (hU : IsOpen U) (i : ℕ) : T.N i ⊆ interior (T.N (i + 1)) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have h := T.subset_nhdsWithin i x hx
  rwa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds (T.subset i hx))] at h

theorem exists_core_of_isCompact {C : Set X} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ i, C ⊆ (T.piece i).piece.map '' (T.core i).space := by
  classical
  let O : ℕ → Set X := fun i => interior (T.N (i + 1) ∪ Uᶜ)
  have hO (i : ℕ) : T.N i ⊆ O i := by
    intro x hx
    obtain ⟨V, hV, hVN⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (T.subset_nhdsWithin i x hx)
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset hV fun y hy => ?_
    by_cases hyU : y ∈ U
    · exact Or.inl (hVN ⟨hy, hyU⟩)
    · exact Or.inr hyU
  have hcover : C ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (T.iUnion_eq.symm ▸ hCU hx)
    exact mem_iUnion.mpr ⟨i, hO i hi⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover O (fun _ => isOpen_interior) hcover
  refine ⟨s.sup id + 2, fun x hx => T.subset_core (s.sup id + 1) ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
  rcases interior_subset hxi with hxi | hxi
  · exact T.monotone (Nat.add_le_add_right (Finset.le_sup hi) 1) hxi
  · exact (hxi (hCU hx)).elim

theorem core_space_eventually {C : Set X} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∀ᶠ i in Filter.atTop, C ⊆ T.coreSpace i := by
  obtain ⟨i, hi⟩ := T.exists_core_of_isCompact hC hCU
  exact Filter.eventually_atTop.mpr ⟨i, fun j hij => hi.trans (T.core_space_monotone hij)⟩

theorem exists_glue_of_eqOn {Y : Type*} (f : ℕ → X → Y)
    (hf : ∀ i, EqOn (f (i + 1)) (f i) (T.coreSpace i)) :
    ∃ g : U → Y, ∀ i, ∀ x (hx : x ∈ T.coreSpace i),
      g ⟨x, T.core_space_subset_union i hx⟩ = f i x := by
  classical
  have hmono {i j : ℕ} (hij : i ≤ j) : EqOn (f j) (f i) (T.coreSpace i) := by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hij ih =>
      intro x hx
      exact (hf j (T.core_space_monotone hij hx)).trans (ih hx)
  refine ⟨fun x => f (Nat.find (T.exists_mem_core_space x.property)) x, ?_⟩
  intro i x hx
  have hle := Nat.find_min' (T.exists_mem_core_space (T.core_space_subset_union i hx)) hx
  exact (hmono hle (Nat.find_spec
    (T.exists_mem_core_space (T.core_space_subset_union i hx)))).symm

open Classical in
theorem exists_glue {Y : Type*}
    (f : ∀ i, EuclideanSpace ℝ (Fin (T.piece i).ambientDim) → Y)
    (hf : ∀ i, ∀ x ∈ (T.core i).space,
      f (i + 1) (simplicialMap (T.core i) (T.embed i) x) = f i x) :
    ∃ g : U → Y, ∀ i, ∀ x (hx : x ∈ (T.core i).space),
      g ⟨(T.piece i).piece.map x, T.core_space_subset_union i ⟨x, hx, rfl⟩⟩ = f i x := by
  let a (i : ℕ) := Function.invFunOn (T.piece i).piece.map (T.piece i).piece.complex.space
  have ha (i : ℕ) {x} (hx : x ∈ (T.core i).space) : a i ((T.piece i).piece.map x) = x :=
    (T.piece i).piece.bijOn.injOn.leftInvOn_invFunOn (space_mono_of_faces_subset (T.core_le i) hx)
  have hfa (i : ℕ) : EqOn (f (i + 1) ∘ a (i + 1)) (f i ∘ a i) (T.coreSpace i) := by
    rintro y ⟨x, hx, rfl⟩
    change f (i + 1) (a (i + 1) ((T.piece i).piece.map x)) = f i (a i ((T.piece i).piece.map x))
    rw [ha i hx, ← T.map_embed i x hx, ha (i + 1) (T.embed_mapsTo_core i hx)]
    exact hf i x hx
  obtain ⟨g, hg⟩ := T.exists_glue_of_eqOn (fun i => f i ∘ a i) hfa
  refine ⟨g, fun i x hx => ?_⟩
  exact (hg i _ ⟨x, hx, rfl⟩).trans (congrArg (f i) (ha i hx))

open Classical in
def ofPiece (P : PLPiece n X U) : LocallyFinitePieceTower n X U where
  N := fun _ => U
  piece := fun _ => P
  subset_nhdsWithin := fun _ _ _ => self_mem_nhdsWithin
  iUnion_eq := iUnion_const _
  core := fun _ => P.piece.complex
  core_le := fun _ => Subset.refl _
  subset_core := fun _ => P.piece.bijOn.image_eq.symm.subset
  coreImage := fun _ => P.piece.complex
  coreImage_le := fun _ => Subset.refl _
  embed := fun _ => id
  embedInv := fun _ => id
  embed_isGlueIso := fun _ => ⟨fun s hs => by simpa using hs,
    fun s hs => by simpa using hs, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  map_embed := by
    intro i x hx
    exact congrArg P.piece.map (simplicialMap_eq_of_forall_affineOn P.piece.complex id
      (fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩) hx)

end LocallyFinitePieceTower

structure LocallyFinitePLPieceIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  complex : Geometry.SimplicialComplex ℝ E
  locallyFinite : LocallyFinite (fun s : complex.faces =>
    (Subtype.val : complex.space → E) ⁻¹'
      convexHull ℝ ((s : Finset E) : Set E))
  map : E → X
  bijOn : BijOn map complex.space Y
  continuousOn : ContinuousOn map complex.space
  isEmbedding : IsEmbedding (fun x : complex.space => map x)
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' Y)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_LFTower

-- ==== ExistsLocallyFinitePLPieceInOfIsOpen (momentComplex + toLocallyFinitePLPieceIn) ====
section Mod_ExistsLF
open Set Topology Filter
namespace DifferentialGeometry.Topology.PiecewiseLinear
universe u

theorem simplicialMap_eqOn_of_eqOn_vertices {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) {φ ψ : E → F} (h : EqOn φ ψ K.vertices) :
    EqOn (simplicialMap K φ) (simplicialMap K ψ) K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K φ hs hxs, simplicialMap_eq_of_mem K ψ hs hxs]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))]

theorem add_smul_sub_mem_openSimplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset E} {x y : E}
    (hx : x ∈ openSimplex s) (hy : y ∈ convexHull ℝ (s : Set E))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : x + r • (y - x) ∈ openSimplex s := by
  obtain ⟨α, hαpos, hαsum, hαx⟩ := hx
  obtain ⟨β, hβpos, hβsum, hβy⟩ := mem_convexHull_iff_exists_weights.mp hy
  refine ⟨fun v => (1 - r) * α v + r * β v, fun v hv => ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr1) (hαpos v hv))
      (mul_nonneg hr (hβpos v hv))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hαsum, hβsum]
    ring
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hαx, hβy]
    simp only [sub_smul, one_smul, smul_sub]
    abel

def momentPoint (N : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => t ^ (i.val + 1)

theorem momentPoint_injective {N : ℕ} (hN : 0 < N) : Function.Injective (momentPoint N) := by
  intro s t h
  have h0 : s ^ (0 + 1) = t ^ (0 + 1) :=
    congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨0, hN⟩ : Fin N)) h
  simpa using h0

theorem affineIndependent_momentPoint {N : ℕ} {S : Finset (EuclideanSpace ℝ (Fin N))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin N))) ⊆ range (momentPoint N))
    (hcard : S.card ≤ N + 1) : AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin N)) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw0 hw1 e₀ he₀
  choose t ht using fun e : S => Set.mem_range.mp (hS e.2)
  have hpow : ∀ k ≤ N, ∑ e ∈ s, w e * t e ^ k = 0 := by
    intro k hk
    rcases k with _ | k
    · simpa using hw0
    · have h := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨k, by omega⟩ : Fin N)) hw1
      rw [map_sum, map_zero] at h
      refine (Finset.sum_congr rfl fun e _ => ?_).trans h
      rw [map_smul, smul_eq_mul]
      exact congrArg (w e * ·)
        (congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨k, by omega⟩ : Fin N)) (ht e))
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℝ,
      Q = ∏ e ∈ s.erase e₀, (Polynomial.X - Polynomial.C (t e)) := ⟨_, rfl⟩
  have hdeg : Q.natDegree < N + 1 := by
    have h1 := Polynomial.natDegree_prod_le (s.erase e₀)
      fun e => Polynomial.X - Polynomial.C (t e)
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
    have h2 := Finset.card_erase_lt_of_mem he₀
    have h3 : s.card ≤ S.card := (Finset.card_le_univ s).trans (Fintype.card_coe S).le
    rw [hQ]
    omega
  have hsum : ∑ e ∈ s, w e * Q.eval (t e) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have h := hpow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    calc ∑ e ∈ s, w e * (Q.coeff k * t e ^ k) = Q.coeff k * ∑ e ∈ s, w e * t e ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := by rw [h, mul_zero]
  have hzero : ∀ e ∈ s, e ≠ e₀ → Q.eval (t e) = 0 := by
    intro e he hne
    rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, he⟩) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hne : Q.eval (t e₀) ≠ 0 := by
    rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun e he => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro h
    exact (Finset.mem_erase.mp he).1 (Subtype.ext (by rw [← ht e, ← ht e₀, h]))
  rw [Finset.sum_eq_single e₀ (fun e he hne' => by rw [hzero e he hne', mul_zero])
    (fun h => absurd he₀ h)] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hne

def momentComplex (N : ℕ) (S : Set (Finset (EuclideanSpace ℝ (Fin N))))
    (hS : IsRelLowerSet S Finset.Nonempty)
    (hrange : ∀ s ∈ S, (s : Set (EuclideanSpace ℝ (Fin N))) ⊆ range (momentPoint N))
    (hcard : ∀ s ∈ S, 2 * s.card ≤ N + 1) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)) where
  faces := S
  isRelLowerSet_faces := hS
  indep hs := affineIndependent_momentPoint (hrange _ hs) (by have := hcard _ hs; omega)
  inter_subset_convexHull {s t} hs ht := by
    classical
    refine (AffineIndependent.convexHull_inter ?_ Finset.subset_union_left
      Finset.subset_union_right).symm.subset
    refine affineIndependent_momentPoint ?_ ?_
    · rw [Finset.coe_union]
      exact union_subset (hrange s hs) (hrange t ht)
    · have h1 := Finset.card_union_le s t
      have h2 := hcard s hs
      have h3 := hcard t ht
      omega

theorem exists_eqOn_of_eqOn_succ {α β : Type*} {S : ℕ → Set α} (hS : Monotone S)
    (f : ℕ → α → β) (hf : ∀ i, EqOn (f (i + 1)) (f i) (S i)) :
    ∃ g : α → β, ∀ i, EqOn g (f i) (S i) := by
  classical
  have hmono : ∀ i j, i ≤ j → EqOn (f j) (f i) (S i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hij ih => exact fun x hx => (hf j (hS hij hx)).trans (ih hx)
  refine ⟨fun x => if h : ∃ i, x ∈ S i then f (Nat.find h) x else f 0 x, fun i x hx => ?_⟩
  have h : ∃ i, x ∈ S i := ⟨i, hx⟩
  exact (dif_pos h).trans (hmono _ _ (Nat.find_min' h hx) (Nat.find_spec h)).symm

theorem IsPiecewiseAffineWithinAt.of_subset_of_mem_nhdsWithin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s t : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f t x) (hts : t ⊆ s)
    (ht : t ∈ 𝓝[s] x) : IsPiecewiseAffineWithinAt f s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  refine ⟨ι, hι, C, A, fun i => ⟨(hC i).1, (hC i).2.1.trans hts, (hC i).2.2⟩, ?_⟩
  rw [nhdsWithin_restrict'' s ht, inter_eq_right.mpr hts]
  exact hCx

theorem simplicialMap_comp_eqOn {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [DecidableEq F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F) (φ : E → F)
    (ψ : F → G) (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    EqOn (fun x => simplicialMap L ψ (simplicialMap K φ x)) (simplicialMap K (ψ ∘ φ))
      K.space := by
  have haff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] G,
      EqOn (fun x => simplicialMap L ψ (simplicialMap K φ x)) A (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨A, hA⟩ := exists_affineMap_eqOn_simplicialMap K φ hs
    obtain ⟨B, hB⟩ := exists_affineMap_eqOn_simplicialMap L ψ (hφ s hs)
    refine ⟨B.comp A, fun x hx => ?_⟩
    change simplicialMap L ψ (simplicialMap K φ x) = B (A x)
    rw [← hA hx]
    exact hB (simplicialMap_mem_convexHull_image K φ hs hx)
  intro x hx
  refine (simplicialMap_eq_of_forall_affineOn K _ haff hx).symm.trans
    (simplicialMap_eqOn_of_eqOn_vertices K (fun v hv => ?_) hx)
  have hv' := hφ {v} hv
  rw [Finset.image_singleton] at hv'
  change simplicialMap L ψ (simplicialMap K φ v) = ψ (φ v)
  rw [simplicialMap_vertex K φ hv, simplicialMap_vertex L ψ hv']

namespace LocallyFinitePieceTower

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {U : Set X} (T : LocallyFinitePieceTower n X U)

theorem exists_injOn_nat_vertices (i : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin (T.piece i).ambientDim) → ℕ, InjOn c (T.core i).vertices :=
  Set.countable_iff_exists_injOn.mp
    ((T.core_faces_finite i).preimage Finset.singleton_injective.injOn).countable

noncomputable def vertexCode (i : ℕ) : EuclideanSpace ℝ (Fin (T.piece i).ambientDim) → ℕ :=
  Classical.choose (T.exists_injOn_nat_vertices i)

theorem injOn_vertexCode (i : ℕ) : InjOn (T.vertexCode i) (T.core i).vertices :=
  Classical.choose_spec (T.exists_injOn_nat_vertices i)

open Classical in
noncomputable def vertexParam (i : ℕ) : EuclideanSpace ℝ (Fin (T.piece i).ambientDim) → ℕ :=
  Nat.rec (motive := fun i => EuclideanSpace ℝ (Fin (T.piece i).ambientDim) → ℕ)
    (fun v => Nat.pair 0 (T.vertexCode 0 v))
    (fun i p w => if {w} ∈ (T.coreImage i).faces then p (T.embedInv i w)
      else Nat.pair (i + 1) (T.vertexCode (i + 1) w)) i

theorem vertexParam_zero (v : EuclideanSpace ℝ (Fin (T.piece 0).ambientDim)) :
    T.vertexParam 0 v = Nat.pair 0 (T.vertexCode 0 v) :=
  rfl

open Classical in
theorem vertexParam_succ (i : ℕ) (w : EuclideanSpace ℝ (Fin (T.piece (i + 1)).ambientDim)) :
    T.vertexParam (i + 1) w = if {w} ∈ (T.coreImage i).faces then
      T.vertexParam i (T.embedInv i w) else Nat.pair (i + 1) (T.vertexCode (i + 1) w) :=
  rfl

theorem unpair_vertexParam_fst_le (i : ℕ) :
    ∀ v : EuclideanSpace ℝ (Fin (T.piece i).ambientDim),
      (Nat.unpair (T.vertexParam i v)).1 ≤ i := by
  induction i with
  | zero =>
    intro v
    rw [vertexParam_zero, Nat.unpair_pair]
  | succ i ih =>
    intro w
    rw [vertexParam_succ]
    split_ifs
    · exact (ih _).trans (Nat.le_succ i)
    · rw [Nat.unpair_pair]

theorem injOn_vertexParam (i : ℕ) : InjOn (T.vertexParam i) (T.core i).vertices := by
  induction i with
  | zero =>
    intro v hv w hw h
    rw [vertexParam_zero, vertexParam_zero] at h
    exact T.injOn_vertexCode 0 hv hw (Nat.pair_eq_pair.mp h).2
  | succ i ih =>
    intro v hv w hw h
    rw [vertexParam_succ, vertexParam_succ] at h
    have hiso := T.embed_isGlueIso i
    by_cases hvA : {v} ∈ (T.coreImage i).faces <;> by_cases hwA : {w} ∈ (T.coreImage i).faces
    · rw [if_pos hvA, if_pos hwA] at h
      have hv' : T.embedInv i v ∈ (T.core i).vertices := hiso.symm.singleton_mem hvA
      have hw' : T.embedInv i w ∈ (T.core i).vertices := hiso.symm.singleton_mem hwA
      calc v = T.embed i (T.embedInv i v) :=
            (hiso.right _ hvA v (Finset.mem_singleton_self v)).symm
        _ = T.embed i (T.embedInv i w) := by rw [ih hv' hw' h]
        _ = w := hiso.right _ hwA w (Finset.mem_singleton_self w)
    · rw [if_pos hvA, if_neg hwA] at h
      have h1 := T.unpair_vertexParam_fst_le i (T.embedInv i v)
      rw [h, Nat.unpair_pair] at h1
      omega
    · rw [if_neg hvA, if_pos hwA] at h
      have h1 := T.unpair_vertexParam_fst_le i (T.embedInv i w)
      rw [← h, Nat.unpair_pair] at h1
      omega
    · rw [if_neg hvA, if_neg hwA] at h
      exact T.injOn_vertexCode (i + 1) hv hw (Nat.pair_eq_pair.mp h).2

theorem vertexParam_embed (i : ℕ) {v : EuclideanSpace ℝ (Fin (T.piece i).ambientDim)}
    (hv : {v} ∈ (T.core i).faces) : T.vertexParam (i + 1) (T.embed i v) = T.vertexParam i v := by
  rw [vertexParam_succ, if_pos ((T.embed_isGlueIso i).singleton_mem hv),
    (T.embed_isGlueIso i).left _ hv v (Finset.mem_singleton_self v)]

noncomputable def vertexPos (i : ℕ) (v : EuclideanSpace ℝ (Fin (T.piece i).ambientDim)) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  momentPoint (2 * n + 1) (T.vertexParam i v)

theorem injOn_vertexPos (i : ℕ) : InjOn (T.vertexPos i) (T.core i).vertices :=
  fun _ hv _ hw h =>
    T.injOn_vertexParam i hv hw (Nat.cast_injective (momentPoint_injective (by omega) h))

theorem vertexPos_embed (i : ℕ) {v : EuclideanSpace ℝ (Fin (T.piece i).ambientDim)}
    (hv : {v} ∈ (T.core i).faces) : T.vertexPos (i + 1) (T.embed i v) = T.vertexPos i v :=
  congrArg (fun k : ℕ => momentPoint (2 * n + 1) k) (T.vertexParam_embed i hv)

variable (hcard : ∀ i, ∀ s ∈ (T.core i).faces, s.card ≤ n + 1)

noncomputable def limitComplex :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  momentComplex (2 * n + 1) (⋃ i, simplicialImageFaces (T.core i) (T.vertexPos i))
    (by
      intro t ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      obtain ⟨hne, hdown⟩ := simplicialImageFaces_isRelLowerSet (T.core i) (T.vertexPos i) hi
      exact ⟨hne, fun b hb hbne => mem_iUnion.mpr ⟨i, hdown hb hbne⟩⟩)
    (by
      intro t ht x hx
      obtain ⟨i, σ, -, rfl⟩ := mem_iUnion.mp ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨_, rfl⟩)
    (by
      intro t ht
      obtain ⟨i, σ, hσ, rfl⟩ := mem_iUnion.mp ht
      have h := (Finset.card_image_le (s := σ) (f := T.vertexPos i)).trans (hcard i σ hσ)
      omega)

theorem mem_limitComplex_faces_of_mem (i : ℕ)
    {σ : Finset (EuclideanSpace ℝ (Fin (T.piece i).ambientDim))} (hσ : σ ∈ (T.core i).faces) :
    σ.image (T.vertexPos i) ∈ (T.limitComplex hcard).faces :=
  mem_iUnion.mpr ⟨i, σ, hσ, rfl⟩

include hcard in
theorem injOn_simplicialMap_vertexPos (i : ℕ) :
    InjOn (simplicialMap (T.core i) (T.vertexPos i)) (T.core i).space := by
  have hψφ : ∀ s ∈ (T.core i).faces, ∀ v ∈ s,
      Function.invFunOn (T.vertexPos i) (T.core i).vertices (T.vertexPos i v) = v :=
    fun s hs v hv => (T.injOn_vertexPos i).leftInvOn_invFunOn
      ((T.core i).down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  intro x hx y hy hxy
  rw [← simplicialMap_simplicialMap (T.core i) (T.limitComplex hcard) (T.vertexPos i) _
      (fun s hs => T.mem_limitComplex_faces_of_mem hcard i hs) hψφ hx,
    ← simplicialMap_simplicialMap (T.core i) (T.limitComplex hcard) (T.vertexPos i) _
      (fun s hs => T.mem_limitComplex_faces_of_mem hcard i hs) hψφ hy, hxy]

include hcard in
theorem affineIndependent_image_vertexPos (i : ℕ) :
    ∀ σ ∈ (T.core i).faces, AffineIndependent ℝ
      ((↑) : {u // u ∈ σ.image (T.vertexPos i)} → EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  fun _ hσ => (T.limitComplex hcard).indep (T.mem_limitComplex_faces_of_mem hcard i hσ)

noncomputable def levelComplex (i : ℕ) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  simplicialImage (T.core i) (T.vertexPos i) (T.affineIndependent_image_vertexPos hcard i)
    (T.injOn_simplicialMap_vertexPos hcard i)

theorem mem_levelComplex_faces_iff (i : ℕ) {t : Finset (EuclideanSpace ℝ (Fin (2 * n + 1)))} :
    t ∈ (T.levelComplex hcard i).faces ↔ ∃ σ ∈ (T.core i).faces, t = σ.image (T.vertexPos i) :=
  Iff.rfl

theorem mem_limitComplex_faces_iff {t : Finset (EuclideanSpace ℝ (Fin (2 * n + 1)))} :
    t ∈ (T.limitComplex hcard).faces ↔ ∃ i, t ∈ (T.levelComplex hcard i).faces :=
  mem_iUnion

theorem levelComplex_faces_subset_limitComplex (i : ℕ) :
    (T.levelComplex hcard i).faces ⊆ (T.limitComplex hcard).faces :=
  fun _ ht => (T.mem_limitComplex_faces_iff hcard).mpr ⟨i, ht⟩

theorem levelComplex_space (i : ℕ) :
    (T.levelComplex hcard i).space =
      simplicialMap (T.core i) (T.vertexPos i) '' (T.core i).space :=
  simplicialImage_space _ _ _ _

theorem levelComplex_faces_finite (i : ℕ) : (T.levelComplex hcard i).faces.Finite := by
  have : Finite (T.core i).faces := (T.core_faces_finite i).to_subtype
  exact simplicialImage_faces_finite (T.core i) (T.vertexPos i)
    (T.affineIndependent_image_vertexPos hcard i) (T.injOn_simplicialMap_vertexPos hcard i)

theorem levelComplex_faces_subset_succ (i : ℕ) :
    (T.levelComplex hcard i).faces ⊆ (T.levelComplex hcard (i + 1)).faces := by
  intro t ht
  obtain ⟨σ, hσ, rfl⟩ := (T.mem_levelComplex_faces_iff hcard i).mp ht
  refine (T.mem_levelComplex_faces_iff hcard (i + 1)).mpr
    ⟨σ.image (T.embed i), T.coreImage_le i ((T.embed_isGlueIso i).image₁ σ hσ), ?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr fun v hv => (T.vertexPos_embed i ((T.core i).down_closed hσ
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))).symm

theorem levelComplex_mono : Monotone fun i => (T.levelComplex hcard i).faces :=
  monotone_nat_of_le_succ (T.levelComplex_faces_subset_succ hcard)

theorem levelComplex_space_mono : Monotone fun i => (T.levelComplex hcard i).space :=
  fun _ _ hij => space_mono_of_faces_subset (T.levelComplex_mono hcard hij)

theorem mem_limitComplex_space {z : EuclideanSpace ℝ (Fin (2 * n + 1))} :
    z ∈ (T.limitComplex hcard).space ↔ ∃ i, z ∈ (T.levelComplex hcard i).space := by
  constructor
  · intro hz
    obtain ⟨s, hs, hzs⟩ := (T.limitComplex hcard).mem_space_iff.mp hz
    obtain ⟨i, hi⟩ := (T.mem_limitComplex_faces_iff hcard).mp hs
    exact ⟨i, (T.levelComplex hcard i).convexHull_subset_space hi hzs⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, hs, hzs⟩ := (T.levelComplex hcard i).mem_space_iff.mp hi
    exact (T.limitComplex hcard).convexHull_subset_space
      (T.levelComplex_faces_subset_limitComplex hcard i hs) hzs

theorem levelComplex_space_subset (i : ℕ) :
    (T.levelComplex hcard i).space ⊆ (T.limitComplex hcard).space :=
  fun _ hz => (T.mem_limitComplex_space hcard).mpr ⟨i, hz⟩

noncomputable def levelPiece (i : ℕ) :
    PLPieceIn (EuclideanSpace ℝ (Fin (2 * n + 1))) n X (T.coreSpace i) :=
  haveI : Finite (T.core i).faces := (T.core_faces_finite i).to_subtype
  ((T.piece i).piece.restrict (T.core i) (T.core_le i)).precomp (T.levelComplex hcard i)
    (T.levelComplex_faces_finite hcard i)
    (isPLHomeomorphOn_simplicialImage (T.core i) (T.vertexPos i)
      (T.affineIndependent_image_vertexPos hcard i) (T.injOn_simplicialMap_vertexPos hcard i)).symm

theorem levelPiece_complex (i : ℕ) : (T.levelPiece hcard i).complex = T.levelComplex hcard i :=
  rfl

theorem levelPiece_map (i : ℕ) :
    (T.levelPiece hcard i).map = (T.piece i).piece.map ∘
      Function.invFunOn (simplicialMap (T.core i) (T.vertexPos i)) (T.core i).space :=
  rfl

theorem levelPiece_map_simplicialMap (i : ℕ)
    {x : EuclideanSpace ℝ (Fin (T.piece i).ambientDim)} (hx : x ∈ (T.core i).space) :
    (T.levelPiece hcard i).map (simplicialMap (T.core i) (T.vertexPos i) x) =
      (T.piece i).piece.map x := by
  rw [levelPiece_map, Function.comp_apply,
    (T.injOn_simplicialMap_vertexPos hcard i).leftInvOn_invFunOn hx]

theorem levelPiece_map_eqOn_succ (i : ℕ) :
    EqOn (T.levelPiece hcard (i + 1)).map (T.levelPiece hcard i).map
      (T.levelComplex hcard i).space := by
  intro z hz
  rw [T.levelComplex_space hcard i] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hy : simplicialMap (T.core i) (T.embed i) x ∈ (T.core (i + 1)).space :=
    T.embed_mapsTo_core i hx
  have hcomp : simplicialMap (T.core (i + 1)) (T.vertexPos (i + 1))
      (simplicialMap (T.core i) (T.embed i) x) = simplicialMap (T.core i) (T.vertexPos i) x :=
    (simplicialMap_comp_eqOn (T.core i) (T.core (i + 1)) (T.embed i) (T.vertexPos (i + 1))
      (fun s hs => T.coreImage_le i ((T.embed_isGlueIso i).image₁ s hs)) hx).trans
      (simplicialMap_eqOn_of_eqOn_vertices (T.core i) (fun v hv => T.vertexPos_embed i hv) hx)
  calc (T.levelPiece hcard (i + 1)).map (simplicialMap (T.core i) (T.vertexPos i) x)
      = (T.levelPiece hcard (i + 1)).map (simplicialMap (T.core (i + 1)) (T.vertexPos (i + 1))
          (simplicialMap (T.core i) (T.embed i) x)) := by rw [hcomp]
    _ = (T.piece (i + 1)).piece.map (simplicialMap (T.core i) (T.embed i) x) :=
        T.levelPiece_map_simplicialMap hcard (i + 1) hy
    _ = (T.piece i).piece.map x := T.map_embed i x hx
    _ = (T.levelPiece hcard i).map (simplicialMap (T.core i) (T.vertexPos i) x) :=
        (T.levelPiece_map_simplicialMap hcard i hx).symm

theorem exists_limitMap : ∃ F : EuclideanSpace ℝ (Fin (2 * n + 1)) → X,
    ∀ i, EqOn F (T.levelPiece hcard i).map (T.levelComplex hcard i).space :=
  exists_eqOn_of_eqOn_succ (T.levelComplex_space_mono hcard)
    (fun i => (T.levelPiece hcard i).map) (T.levelPiece_map_eqOn_succ hcard)

noncomputable def limitMap : EuclideanSpace ℝ (Fin (2 * n + 1)) → X :=
  Classical.choose (T.exists_limitMap hcard)

theorem limitMap_eqOn (i : ℕ) :
    EqOn (T.limitMap hcard) (T.levelPiece hcard i).map (T.levelComplex hcard i).space :=
  Classical.choose_spec (T.exists_limitMap hcard) i

theorem continuousOn_limitMap_levelComplex (i : ℕ) :
    ContinuousOn (T.limitMap hcard) (T.levelComplex hcard i).space :=
  (T.levelPiece hcard i).continuousOn.congr (T.limitMap_eqOn hcard i)

theorem injOn_limitMap_levelComplex (i : ℕ) :
    InjOn (T.limitMap hcard) (T.levelComplex hcard i).space :=
  (T.levelPiece hcard i).bijOn.injOn.congr (T.limitMap_eqOn hcard i).symm

theorem image_limitMap_levelComplex (i : ℕ) :
    T.limitMap hcard '' (T.levelComplex hcard i).space = T.coreSpace i :=
  (Set.image_congr fun _ hz => T.limitMap_eqOn hcard i hz).trans
    (T.levelPiece hcard i).bijOn.image_eq

theorem limitMap_mem_coreSpace (i : ℕ) {z : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : z ∈ (T.levelComplex hcard i).space) : T.limitMap hcard z ∈ T.coreSpace i :=
  (T.image_limitMap_levelComplex hcard i).subset (mem_image_of_mem _ hz)

theorem mem_levelComplex_faces_of_mem_space (i : ℕ) {v : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hv : v ∈ (T.levelComplex hcard i).space)
    {σ : Finset (EuclideanSpace ℝ (Fin (2 * n + 1)))} (hσ : σ ∈ (T.limitComplex hcard).faces)
    (hvσ : v ∈ σ) : σ ∈ (T.levelComplex hcard (i + 2)).faces := by
  obtain ⟨m, hm⟩ := (T.mem_limitComplex_faces_iff hcard).mp hσ
  have hle : i + 2 ≤ max m (i + 2) := le_max_right m (i + 2)
  have hσj : σ ∈ (T.levelComplex hcard (max m (i + 2))).faces :=
    T.levelComplex_mono hcard (le_max_left m (i + 2)) hm
  have hvj : v ∈ (T.levelComplex hcard (max m (i + 2))).space :=
    T.levelComplex_space_mono hcard ((Nat.le_add_right i 2).trans hle) hv
  have hW : T.coreSpace (i + 2) ∈ 𝓝[U] (T.limitMap hcard v) :=
    T.core_space_mem_nhdsWithin (T.core_space_subset i (T.limitMap_mem_coreSpace hcard i hv))
  have hmaps : T.limitMap hcard '' (T.levelComplex hcard (max m (i + 2))).space ⊆ U := by
    rw [T.image_limitMap_levelComplex hcard]
    exact T.core_space_subset_union _
  have hpre : T.limitMap hcard ⁻¹' T.coreSpace (i + 2) ∈
      𝓝[(T.levelComplex hcard (max m (i + 2))).space] v :=
    (T.continuousOn_limitMap_levelComplex hcard _ v hvj).preimage_mem_nhdsWithin'
      (nhdsWithin_mono _ hmaps hW)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  have hσne : σ.Nonempty := ⟨v, hvσ⟩
  have hb : σ.centroid ℝ id ∈ openSimplex σ := centroid_mem_openSimplex hσne
  have hvhull : v ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hvσ)
  have hcts : Continuous fun r : ℝ => σ.centroid ℝ id + r • (v - σ.centroid ℝ id) := by
    fun_prop
  have hnear : ∀ᶠ r in 𝓝 (1 : ℝ),
      σ.centroid ℝ id + r • (v - σ.centroid ℝ id) ∈ Metric.ball v ε :=
    hcts.continuousAt.eventually_mem (by simpa using Metric.ball_mem_nhds v hε)
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ :=
    ((show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and
      (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hyopen : σ.centroid ℝ id + r • (v - σ.centroid ℝ id) ∈ openSimplex σ :=
    add_smul_sub_mem_openSimplex hb hvhull hr0.le hr1
  have hyj : σ.centroid ℝ id + r • (v - σ.centroid ℝ id) ∈
      (T.levelComplex hcard (max m (i + 2))).space :=
    (T.levelComplex hcard _).convexHull_subset_space hσj (openSimplex_subset_convexHull σ hyopen)
  have hFy : T.limitMap hcard (σ.centroid ℝ id + r • (v - σ.centroid ℝ id)) ∈
      T.limitMap hcard '' (T.levelComplex hcard (i + 2)).space := by
    rw [T.image_limitMap_levelComplex hcard]
    exact hball ⟨hr, hyj⟩
  obtain ⟨y', hy', hFy'⟩ := hFy
  have hyy : y' = σ.centroid ℝ id + r • (v - σ.centroid ℝ id) :=
    T.injOn_limitMap_levelComplex hcard _ (T.levelComplex_space_mono hcard hle hy') hyj hFy'
  rw [hyy] at hy'
  obtain ⟨τ, hτ, hyτ⟩ := (T.levelComplex hcard (i + 2)).mem_space_iff.mp hy'
  have hτj : τ ∈ (T.levelComplex hcard (max m (i + 2))).faces := T.levelComplex_mono hcard hle hτ
  exact (T.levelComplex hcard (i + 2)).down_closed hτ
    (face_subset_of_mem_openSimplex_of_mem_convexHull _ hσj hτj hyopen hyτ) hσne

theorem finite_setOf_mem_limitComplex_faces (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    {s | s ∈ (T.limitComplex hcard).faces ∧ v ∈ s}.Finite := by
  by_cases h : ∃ s ∈ (T.limitComplex hcard).faces, v ∈ s
  · obtain ⟨s₀, hs₀, hvs₀⟩ := h
    obtain ⟨m, hm⟩ := (T.mem_limitComplex_faces_iff hcard).mp hs₀
    have hvm : v ∈ (T.levelComplex hcard m).space :=
      (T.levelComplex hcard m).convexHull_subset_space hm
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvs₀))
    exact (T.levelComplex_faces_finite hcard (m + 2)).subset
      fun s hs => T.mem_levelComplex_faces_of_mem_space hcard m hvm hs.1 hs.2
  · exact Set.finite_empty.subset fun s hs => h ⟨s, hs.1, hs.2⟩

theorem locallyFinite_convexHull_limitComplex :
    LocallyFinite fun s : (T.limitComplex hcard).faces =>
      convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin (2 * n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) := by
  intro z
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] ℝ,
      ∀ t : ℝ, ℓ (momentPoint (2 * n + 1) t) = t :=
    ⟨EuclideanSpace.projₗ (⟨0, by omega⟩ : Fin (2 * n + 1)), fun t => pow_one t⟩
  refine ⟨{y | ℓ y < ℓ z + 1}, (isOpen_lt (LinearMap.continuous_of_finiteDimensional ℓ)
    continuous_const).mem_nhds (lt_add_one (ℓ z)), ?_⟩
  refine (((Set.finite_Iio ⌈ℓ z + 1⌉₊).biUnion fun k _ =>
    T.finite_setOf_mem_limitComplex_faces hcard (momentPoint (2 * n + 1) k)).preimage
      Subtype.val_injective.injOn).subset ?_
  rintro ⟨s, hs⟩ ⟨y, hys, hyW⟩
  obtain ⟨v, hvs, hv⟩ : ∃ v ∈ s, ℓ v < ℓ z + 1 := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd (show ℓ z + 1 ≤ ℓ y from convexHull_min (fun v hv => hcon v hv)
      (convex_halfSpace_ge ℓ.isLinear (ℓ z + 1)) hys) (not_le.mpr hyW)
  obtain ⟨m, hm⟩ := (T.mem_limitComplex_faces_iff hcard).mp hs
  obtain ⟨σ, -, rfl⟩ := (T.mem_levelComplex_faces_iff hcard m).mp hm
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hvs
  refine mem_iUnion₂.mpr ⟨T.vertexParam m u, ?_, hs, hvs⟩
  rw [Set.mem_Iio, Nat.lt_ceil, ← hℓ (T.vertexParam m u)]
  exact hv

theorem levelComplex_space_mem_nhdsWithin (i : ℕ) {z : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : z ∈ (T.levelComplex hcard i).space) :
    (T.levelComplex hcard (i + 2)).space ∈ 𝓝[(T.limitComplex hcard).space] z := by
  have hev := (T.locallyFinite_convexHull_limitComplex hcard).eventually_subset
    (fun s => (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed) z
  obtain ⟨τ, hτ, hzτ⟩ := (T.levelComplex hcard i).mem_space_iff.mp hz
  refine mem_nhdsWithin_iff_eventually.mpr (hev.mono fun y hy hyK => ?_)
  obtain ⟨s, hs, hys⟩ := (T.limitComplex hcard).mem_space_iff.mp hyK
  have hzs : z ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) := @hy ⟨s, hs⟩ hys
  have hinter := (T.limitComplex hcard).inter_subset_convexHull hs
    (T.levelComplex_faces_subset_limitComplex hcard i hτ) ⟨hzs, hzτ⟩
  obtain ⟨v, hvs, hvτ⟩ : ((s : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ∩ τ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, convexHull_empty] at hinter
    exact hinter
  have hvi : v ∈ (T.levelComplex hcard i).space :=
    (T.levelComplex hcard i).convexHull_subset_space hτ (subset_convexHull ℝ _ hvτ)
  exact (T.levelComplex hcard (i + 2)).convexHull_subset_space
    (T.mem_levelComplex_faces_of_mem_space hcard i hvi hs hvs) hys

theorem continuousOn_limitMap :
    ContinuousOn (T.limitMap hcard) (T.limitComplex hcard).space := by
  intro z hz
  obtain ⟨i, hi⟩ := (T.mem_limitComplex_space hcard).mp hz
  exact (T.continuousOn_limitMap_levelComplex hcard (i + 2) z
    (T.levelComplex_space_mono hcard (Nat.le_add_right i 2) hi)).mono_of_mem_nhdsWithin
    (T.levelComplex_space_mem_nhdsWithin hcard i hi)

theorem injOn_limitMap : InjOn (T.limitMap hcard) (T.limitComplex hcard).space := by
  intro z hz w hw h
  obtain ⟨i, hi⟩ := (T.mem_limitComplex_space hcard).mp hz
  obtain ⟨j, hj⟩ := (T.mem_limitComplex_space hcard).mp hw
  exact T.injOn_limitMap_levelComplex hcard (max i j)
    (T.levelComplex_space_mono hcard (le_max_left i j) hi)
    (T.levelComplex_space_mono hcard (le_max_right i j) hj) h

theorem bijOn_limitMap : BijOn (T.limitMap hcard) (T.limitComplex hcard).space U := by
  refine ⟨fun z hz => ?_, T.injOn_limitMap hcard, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := (T.mem_limitComplex_space hcard).mp hz
    exact T.core_space_subset_union i (T.limitMap_mem_coreSpace hcard i hi)
  · obtain ⟨i, hi⟩ := T.exists_mem_core_space hx
    rw [← T.image_limitMap_levelComplex hcard i] at hi
    obtain ⟨z, hz, hzx⟩ := hi
    exact ⟨z, T.levelComplex_space_subset hcard i hz, hzx⟩

theorem invFunOn_limitMap_eq (i : ℕ) {x : X} (hx : x ∈ T.coreSpace i) :
    Function.invFunOn (T.limitMap hcard) (T.limitComplex hcard).space x =
      Function.invFunOn (T.levelPiece hcard i).map (T.levelComplex hcard i).space x := by
  have ha : Function.invFunOn (T.levelPiece hcard i).map (T.levelComplex hcard i).space x ∈
      (T.levelComplex hcard i).space :=
    (T.levelPiece hcard i).bijOn.surjOn.mapsTo_invFunOn hx
  have hFa : T.limitMap hcard
      (Function.invFunOn (T.levelPiece hcard i).map (T.levelComplex hcard i).space x) = x :=
    (T.limitMap_eqOn hcard i ha).trans ((T.levelPiece hcard i).bijOn.surjOn.rightInvOn_invFunOn hx)
  calc Function.invFunOn (T.limitMap hcard) (T.limitComplex hcard).space x
      = Function.invFunOn (T.limitMap hcard) (T.limitComplex hcard).space (T.limitMap hcard
          (Function.invFunOn (T.levelPiece hcard i).map (T.levelComplex hcard i).space x)) := by
        rw [hFa]
    _ = Function.invFunOn (T.levelPiece hcard i).map (T.levelComplex hcard i).space x :=
        (T.injOn_limitMap hcard).leftInvOn_invFunOn (T.levelComplex_space_subset hcard i ha)

theorem continuousOn_invFunOn_limitMap [T2Space X] :
    ContinuousOn (Function.invFunOn (T.limitMap hcard) (T.limitComplex hcard).space) U := by
  intro x hx
  obtain ⟨i, hi⟩ := T.exists_mem_core_space hx
  have hW : T.coreSpace (i + 2) ∈ 𝓝[U] x := T.core_space_mem_nhdsWithin (T.core_space_subset i hi)
  have hxW : x ∈ T.coreSpace (i + 2) := T.core_space_monotone (Nat.le_add_right i 2) hi
  have hc : ContinuousOn (Function.invFunOn (T.levelPiece hcard (i + 2)).map
      (T.levelComplex hcard (i + 2)).space) (T.coreSpace (i + 2)) := by
    have h := continuousOn_invFunOn_image_of_isCompact
      (T.levelPiece hcard (i + 2)).isPolyhedron_space.isCompact
      (T.levelPiece hcard (i + 2)).continuousOn (T.levelPiece hcard (i + 2)).bijOn.injOn
    rw [(T.levelPiece hcard (i + 2)).bijOn.image_eq, levelPiece_complex] at h
    exact h
  exact ((hc x hxW).congr (fun y hy => T.invFunOn_limitMap_eq hcard (i + 2) hy)
    (T.invFunOn_limitMap_eq hcard (i + 2) hxW)).mono_of_mem_nhdsWithin hW

theorem isEmbedding_limitMap [T2Space X] :
    IsEmbedding fun z : (T.limitComplex hcard).space => T.limitMap hcard z := by
  have hbij := T.bijOn_limitMap hcard
  have hg : Continuous fun z : (T.limitComplex hcard).space =>
      (⟨T.limitMap hcard z, hbij.mapsTo z.2⟩ : U) :=
    (continuousOn_iff_continuous_domRestrict.mp (T.continuousOn_limitMap hcard)).subtype_mk
      fun z => hbij.mapsTo z.2
  have hf : Continuous fun x : U => (⟨Function.invFunOn (T.limitMap hcard)
      (T.limitComplex hcard).space x, hbij.surjOn.mapsTo_invFunOn x.2⟩ :
        (T.limitComplex hcard).space) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (T.continuousOn_invFunOn_limitMap hcard)).subtype_mk fun x => hbij.surjOn.mapsTo_invFunOn x.2
  have hleft : Function.LeftInverse (fun x : U => (⟨Function.invFunOn (T.limitMap hcard)
      (T.limitComplex hcard).space x, hbij.surjOn.mapsTo_invFunOn x.2⟩ :
        (T.limitComplex hcard).space))
      (fun z : (T.limitComplex hcard).space => (⟨T.limitMap hcard z, hbij.mapsTo z.2⟩ : U)) :=
    fun z => Subtype.ext (hbij.injOn.leftInvOn_invFunOn z.2)
  exact IsEmbedding.subtypeVal.comp (hleft.isEmbedding hf hg)

theorem isPiecewiseAffineOn_chart_limitMap : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ T.limitMap hcard)
      ((T.limitComplex hcard).space ∩ T.limitMap hcard ⁻¹' e.source) := by
  intro e he z hz
  obtain ⟨i, hi⟩ := (T.mem_limitComplex_space hcard).mp hz.1
  have hz2 : z ∈ (T.levelComplex hcard (i + 2)).space :=
    T.levelComplex_space_mono hcard (Nat.le_add_right i 2) hi
  have hP : IsPiecewiseAffineOn (e ∘ (T.levelPiece hcard (i + 2)).map)
      ((T.levelComplex hcard (i + 2)).space ∩ (T.levelPiece hcard (i + 2)).map ⁻¹' e.source) :=
    (T.levelPiece hcard (i + 2)).isPiecewiseAffineOn_chart e he
  have hze : z ∈ (T.levelPiece hcard (i + 2)).map ⁻¹' e.source := by
    rw [mem_preimage, ← T.limitMap_eqOn hcard (i + 2) hz2]
    exact hz.2
  have hset : (T.levelComplex hcard (i + 2)).space ∩
      (T.levelPiece hcard (i + 2)).map ⁻¹' e.source =
        ((T.limitComplex hcard).space ∩ T.limitMap hcard ⁻¹' e.source) ∩
          (T.levelComplex hcard (i + 2)).space := by
    ext y
    constructor
    · rintro ⟨hy, hye⟩
      refine ⟨⟨T.levelComplex_space_subset hcard (i + 2) hy, ?_⟩, hy⟩
      rw [mem_preimage, T.limitMap_eqOn hcard (i + 2) hy]
      exact hye
    · rintro ⟨⟨-, hye⟩, hy⟩
      refine ⟨hy, ?_⟩
      rw [mem_preimage, ← T.limitMap_eqOn hcard (i + 2) hy]
      exact hye
  have hPz := hP z ⟨hz2, hze⟩
  rw [hset] at hPz
  refine (hPz.congr (g := e ∘ T.limitMap hcard) fun y hy => ?_).of_subset_of_mem_nhdsWithin
    inter_subset_left (inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ inter_subset_left
      (T.levelComplex_space_mem_nhdsWithin hcard i hi)))
  exact congrArg e (T.limitMap_eqOn hcard (i + 2) hy.2)

theorem isPiecewiseAffineOn_chart_symm_limitMap : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn
      (Function.invFunOn (T.limitMap hcard) (T.limitComplex hcard).space ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' U) := by
  intro e he y hy
  obtain ⟨i, hi⟩ := T.exists_mem_core_space hy.2
  have hiW : e.symm y ∈ T.coreSpace (i + 2) := T.core_space_monotone (Nat.le_add_right i 2) hi
  have hP : IsPiecewiseAffineOn (Function.invFunOn (T.levelPiece hcard (i + 2)).map
      (T.levelComplex hcard (i + 2)).space ∘ e.symm) (e.target ∩ e.symm ⁻¹' T.coreSpace (i + 2)) :=
    (T.levelPiece hcard (i + 2)).isPiecewiseAffineOn_chart_symm e he
  have hW : T.coreSpace (i + 2) ∈ 𝓝[U] (e.symm y) :=
    T.core_space_mem_nhdsWithin (T.core_space_subset i hi)
  have hc : ContinuousWithinAt e.symm (e.target ∩ e.symm ⁻¹' U) y :=
    (e.continuousOn_symm y hy.1).mono inter_subset_left
  have hpre : e.symm ⁻¹' T.coreSpace (i + 2) ∈ 𝓝[e.target ∩ e.symm ⁻¹' U] y :=
    hc.preimage_mem_nhdsWithin' (nhdsWithin_mono _ (image_subset_iff.mpr fun _ hy' => hy'.2) hW)
  refine ((hP y ⟨hy.1, hiW⟩).congr
    (g := Function.invFunOn (T.limitMap hcard) (T.limitComplex hcard).space ∘ e.symm)
    fun y' hy' => ?_).of_subset_of_mem_nhdsWithin
    (inter_subset_inter_right _ (preimage_mono (T.core_space_subset_union (i + 2))))
    (mem_of_superset (inter_mem self_mem_nhdsWithin hpre) fun y' hy' => ⟨hy'.1.1, hy'.2⟩)
  exact T.invFunOn_limitMap_eq hcard (i + 2) hy'.2

noncomputable def toLocallyFinitePLPieceIn [T2Space X] :
    LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin (2 * n + 1))) n X U where
  complex := T.limitComplex hcard
  locallyFinite :=
    (T.locallyFinite_convexHull_limitComplex hcard).preimage_continuous continuous_subtype_val
  map := T.limitMap hcard
  bijOn := T.bijOn_limitMap hcard
  continuousOn := T.continuousOn_limitMap hcard
  isEmbedding := T.isEmbedding_limitMap hcard
  isPiecewiseAffineOn_chart := T.isPiecewiseAffineOn_chart_limitMap hcard
  isPiecewiseAffineOn_chart_symm := T.isPiecewiseAffineOn_chart_symm_limitMap hcard

end LocallyFinitePieceTower
end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ExistsLF


-- ==== Homology-free tower existence, card_le_four, and OMA.solution ====
section Solution
open Set Topology Metric
open DifferentialGeometry.Topology.PiecewiseLinear

private structure PieceWithInteriorCore (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (U : Set X) where
  support : Set X
  piece : PLPiece n X support
  core : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin piece.ambientDim))
  subset : support ⊆ U
  core_le : core.faces ⊆ piece.piece.complex.faces
  regularNeighborhood_subset : piece.piece.map ''
    (regularNeighborhoodIn piece.piece.complex core.space).space ⊆ interior support

private theorem exists_tower_univ {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [T2Space X] [SecondCountableTopology X]
    [Nonempty X] [HasGroupoid X (plGroupoid 3)] :
    Nonempty (LocallyFinitePieceTower 3 X univ) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  let C : ℕ → Set X := fun i => compactCovering X i
  have hC : ∀ i, IsCompact (C i) := fun i => isCompact_compactCovering X i
  have hcover : ∀ x : X, ∃ i, x ∈ C i := fun x => exists_mem_compactCovering x
  let S := PieceWithInteriorCore 3 X univ
  let start : S := {
    support := ∅
    piece := ⟨0, PLPieceIn.empty (EuclideanSpace ℝ (Fin 0))⟩
    core := ⊥
    subset := empty_subset _
    core_le := fun _ hs => False.elim hs
    regularNeighborhood_subset := by
      rintro _ ⟨x, hx, rfl⟩
      have hxK := space_regularNeighborhoodIn_subset _ _ hx
      change x ∈ (⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space at hxK
      simp only [space_bot, Set.mem_empty_iff_false] at hxK }
  have hstep : ∀ i (P : S), ∃ Q : S,
      ∃ A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin Q.piece.ambientDim)),
        ∃ φ : EuclideanSpace ℝ (Fin P.piece.ambientDim) → EuclideanSpace ℝ (Fin Q.piece.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin Q.piece.ambientDim) → EuclideanSpace ℝ (Fin P.piece.ambientDim),
            P.support ∪ C i ⊆ Q.piece.piece.map '' Q.core.space ∧
              P.support ∪ C i ⊆ interior Q.support ∧ A.faces ⊆ Q.core.faces ∧
                IsGlueIso P.core A φ φ' ∧ ∀ x ∈ P.core.space,
                  Q.piece.piece.map (simplicialMap P.core φ x) = P.piece.piece.map x := by
    intro i P
    obtain ⟨Y, T, L, A, φ, φ', hYU, hL, hcov, hinterior, hdeep, hA, hiso, hmap⟩ :=
      P.piece.exists_neighborhood_with_core P.core P.core_le P.regularNeighborhood_subset
        (hC i) isOpen_univ (subset_univ _) (subset_univ _)
    exact ⟨⟨Y, T, L, hYU, hL, hdeep⟩, A, φ, φ', hcov, hinterior, hA, hiso, hmap⟩
  choose f A φ φ' hcore hinterior hA hiso hmap using hstep
  let seq : ℕ → S := Nat.rec start (fun i P => f i P)
  exact ⟨{
    N := fun i => (seq i).support
    piece := fun i => (seq i).piece
    subset_nhdsWithin := fun i x hx => mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (hinterior i (seq i) (Or.inl hx)))
    iUnion_eq := eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i + 1, interior_subset (hinterior i (seq i) (Or.inr hi))⟩
    core := fun i => (seq i).core
    core_le := fun i => (seq i).core_le
    subset_core := fun i _ hx => hcore i (seq i) (Or.inl hx)
    coreImage := fun i => A i (seq i)
    coreImage_le := fun i => hA i (seq i)
    embed := fun i => φ i (seq i)
    embedInv := fun i => φ' i (seq i)
    embed_isGlueIso := fun i => hiso i (seq i)
    map_embed := fun i => hmap i (seq i) }⟩

private theorem exists_nonempty_open_subset_of_finite_closed_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {V : Set X} {F : ι → Set X}
    (hVopen : IsOpen V) (hVne : V.Nonempty) (hFclosed : ∀ i, IsClosed (F i))
    (hcov : V ⊆ ⋃ i, F i) : ∃ (i : ι) (W : Set X), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ F i := by
  classical
  have hfin : (Set.univ : Set ι).Finite := Set.finite_univ
  suffices ∀ (t : Finset ι) (U : Set X), IsOpen U → U.Nonempty → U ⊆ V → U ⊆ ⋃ i ∈ t, F i →
      ∃ (i : ι) (W : Set X), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ F i by
    exact this hfin.toFinset V hVopen hVne Subset.rfl (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion₂.mpr ⟨i, hfin.mem_toFinset.mpr (mem_univ i), hi⟩)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro U _ hUne _ hUcov
    obtain ⟨x, hx⟩ := hUne
    have h := hUcov hx
    simp at h
  | @insert a s _ ih =>
    intro U hUopen hUne hUV hUcov
    by_cases hsub : U ⊆ F a
    · exact ⟨a, U, hUopen, hUne, hUV, hsub⟩
    · rw [not_subset] at hsub
      obtain ⟨x₀, hx₀U, hx₀F⟩ := hsub
      let U' := U \ F a
      have hU'open : IsOpen U' := hUopen.sdiff (hFclosed a)
      have hU'ne : U'.Nonempty := ⟨x₀, hx₀U, hx₀F⟩
      have hU'V : U' ⊆ V := sdiff_subset.trans hUV
      have hU'cov : U' ⊆ ⋃ i ∈ s, F i := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hUcov hx.1)
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact (hx.2 hxi).elim
        · exact mem_iUnion₂.mpr ⟨i, his, hxi⟩
      exact ih U' hU'open hU'ne hU'V hU'cov

private theorem card_le_four_of_pLPieceIn {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {Y : Set X} (T : PLPieceIn E 3 X Y) {s : Finset E} (hs : s ∈ T.complex.faces) :
    s.card ≤ 4 := by
  classical
  have hsne : s.Nonempty := T.complex.nonempty_of_mem_faces hs
  let k : ℕ := s.card - 1
  have hk : k + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hsne)
  let eqv : Fin (k + 1) ≃ s :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hk.symm)).symm
  let p₀ : E := (eqv 0 : E)
  let L : (Fin k → ℝ) →ₗ[ℝ] E :=
    ∑ j : Fin k, (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ).smulRight ((eqv j.succ : E) - p₀)
  let A : (Fin k → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun y => L y + p₀
      linear := L
      map_vadd' := fun u v => by simp only [vadd_eq_add, map_add]; abel }
  have hLapply : ∀ y : Fin k → ℝ, L y = ∑ j : Fin k, y j • ((eqv j.succ : E) - p₀) := by
    intro y
    change (∑ j : Fin k, (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ).smulRight
      ((eqv j.succ : E) - p₀)) y = _
    simp [LinearMap.sum_apply]
  have hindep : AffineIndependent ℝ (fun i : Fin (k + 1) => (eqv i : E)) :=
    (T.complex.indep hs).comp_embedding eqv.toEmbedding
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [hLapply] at hy
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun i : Fin (k + 1) => (eqv i : E)) 0).mp hindep
    have hsum0 : ∑ j : {i : Fin (k + 1) // i ≠ 0},
        (y (j.1.pred j.2)) • ((eqv j.1 : E) -ᵥ (eqv 0 : E)) = 0 := by
      have hre : ∑ j : Fin k, y j • ((eqv j.succ : E) -ᵥ (eqv 0 : E)) = 0 := by
        simpa [vsub_eq_sub, p₀] using hy
      rw [← hre]
      refine Finset.sum_nbij (fun j : {i : Fin (k + 1) // i ≠ 0} => j.1.pred j.2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
        dsimp only at hab
        exact Subtype.ext (by dsimp only; rw [← Fin.succ_pred a ha, ← Fin.succ_pred b hb, hab])
      · intro j _
        exact ⟨⟨j.succ, Fin.succ_ne_zero j⟩, Finset.mem_univ _, Fin.pred_succ j⟩
      · rintro ⟨a, ha⟩ _
        simp [Fin.succ_pred a ha]
    have hzero := Fintype.linearIndependent_iff.mp hli
      (fun j : {i : Fin (k + 1) // i ≠ 0} => y (j.1.pred j.2)) hsum0
    funext j
    simpa [Fin.pred_succ] using hzero ⟨j.succ, Fin.succ_ne_zero j⟩
  have hAinj : Function.Injective A := fun u v huv => by
    have : L u = L v := add_right_cancel huv
    exact hLinj this
  let B : Set (Fin k → ℝ) := {y | (∀ j, 0 < y j) ∧ ∑ j : Fin k, y j < 1}
  have hBopen : IsOpen B := by
    have heq : B = (⋂ j : Fin k, {y : Fin k → ℝ | 0 < y j}) ∩
        {y : Fin k → ℝ | ∑ j : Fin k, y j < 1} := by
      ext y; simp [B]
    rw [heq]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  let y₀ : Fin k → ℝ := fun _ => 1 / (k + 1 : ℝ)
  have hy₀B : y₀ ∈ B := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [y₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hBA : ∀ y ∈ B, A y ∈ convexHull ℝ (s : Set E) := by
    intro y hy
    let w : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ j : Fin k, y j) y
    have hw0 : ∀ i : Fin (k + 1), 0 ≤ w i := fun i =>
      Fin.cases (by simp only [w, Fin.cons_zero]; linarith [hy.2])
        (fun j => by simp only [w, Fin.cons_succ]; exact (hy.1 j).le) i
    have hw1 : ∑ i : Fin (k + 1), w i = 1 := by
      rw [Fin.sum_univ_succ]
      change (1 - ∑ j : Fin k, y j) + ∑ j : Fin k, y j = 1
      ring
    have hcm := Finset.univ.centerMass_mem_convexHull (s := (s : Set E)) (w := w)
      (z := fun i : Fin (k + 1) => (eqv i : E)) (fun i _ => hw0 i)
      (by rw [hw1]; exact zero_lt_one) (fun i _ => Finset.mem_coe.mpr (eqv i).2)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Fin.sum_univ_succ] at hcm
    have hAeq : A y = w 0 • (eqv 0 : E) + ∑ j : Fin k, w j.succ • (eqv j.succ : E) := by
      change L y + p₀ = (1 - ∑ j : Fin k, y j) • p₀ + ∑ j : Fin k, y j • (eqv j.succ : E)
      rw [hLapply, sub_smul, one_smul, Finset.sum_smul]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib]
      abel
    rwa [hAeq]
  have hAy₀ : A y₀ ∈ T.complex.space := T.complex.convexHull_subset_space hs (hBA y₀ hy₀B)
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) (T.map (A y₀))
  have hemem : T.map (A y₀) ∈ e.source := mem_chart_source _ _
  have hpa := T.isPiecewiseAffineOn_chart e (chart_mem_atlas _ _) (A y₀) ⟨hAy₀, hemem⟩
  obtain ⟨ι, hι, C, F, hC, hCnhds⟩ := hpa
  have hAcont : Continuous (A : (Fin k → ℝ) → E) := by
    have : (A : (Fin k → ℝ) → E) = fun y => L y + p₀ := rfl
    rw [this]
    exact L.continuous_of_finiteDimensional.add continuous_const
  have hpre_src : T.map ⁻¹' e.source ∈ 𝓝[T.complex.space] (A y₀) :=
    (T.continuousOn (A y₀) hAy₀) (e.open_source.mem_nhds hemem)
  rw [inter_comm, nhdsWithin_inter_of_mem hpre_src] at hCnhds
  obtain ⟨U, hUopen, hAy₀U, hUsub⟩ := mem_nhdsWithin.mp hCnhds
  let V : Set (Fin k → ℝ) := B ∩ A ⁻¹' U
  have hVopen : IsOpen V := hBopen.inter (hUopen.preimage hAcont)
  have hVne : V.Nonempty := ⟨y₀, hy₀B, hAy₀U⟩
  have hVcov : V ⊆ ⋃ i, A ⁻¹' C i := by
    intro y hy
    have hmem : A y ∈ U ∩ T.complex.space := ⟨hy.2, T.complex.convexHull_subset_space hs (hBA y hy.1)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUsub hmem)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, W, hWopen, ⟨p, hpW⟩, hWV, hWC⟩ :=
    exists_nonempty_open_subset_of_finite_closed_cover hVopen hVne
      (fun i => (hC i).1.isCompact.isClosed.preimage hAcont) hVcov
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWopen p hpW
  have hlin_inj : Function.Injective ((F i).comp A).linear := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let r : ℝ := δ / (2 * ‖v‖)
    have hr : 0 < r := div_pos hδ (by positivity)
    have hpv_ball : p + r • v ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hEq : r * ‖v‖ = δ / 2 := by dsimp [r]; field_simp
      linarith
    have hpC : A p ∈ C i := hWC hpW
    have hpvC : A (p + r • v) ∈ C i := hWC (hball hpv_ball)
    have hFeq : (F i) (A (p + r • v)) = (F i) (A p) := by
      have h1 := ((F i).comp A).map_vadd p (r • v)
      change ((F i).comp A) (r • v +ᵥ p) = ((F i).comp A).linear (r • v) +ᵥ ((F i).comp A) p at h1
      rw [vadd_eq_add, vadd_eq_add, add_comm (r • v) p, map_smul, hv, smul_zero, zero_add] at h1
      exact h1
    have heeq : e (T.map (A (p + r • v))) = e (T.map (A p)) := by
      change (e ∘ T.map) (A (p + r • v)) = (e ∘ T.map) (A p)
      rw [(hC i).2.2 hpvC, (hC i).2.2 hpC, hFeq]
    have hTeq : T.map (A (p + r • v)) = T.map (A p) :=
      e.injOn ((hC i).2.1 hpvC).2 ((hC i).2.1 hpC).2 heeq
    have hAeq : A (p + r • v) = A p :=
      T.bijOn.injOn ((hC i).2.1 hpvC).1 ((hC i).2.1 hpC).1 hTeq
    have hpveq : p + r • v = p := hAinj hAeq
    have hrveq : r • v = 0 := add_left_cancel (hpveq.trans (add_zero p).symm)
    exact (smul_eq_zero.mp hrveq).elim hr.ne' hv0
  have hdim := LinearMap.finrank_le_finrank_of_injective hlin_inj
  simp only [Module.finrank_fin_fun, finrank_euclideanSpace_fin] at hdim
  omega

private theorem isHPolytope_of_fin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {C : Set A}
    (h : IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {y | ∀ j, l j y ≤ c j}) :
    IsHPolytope C :=
  let ⟨hc, k, l, c, heq⟩ := h
  ⟨hc, Fin k, inferInstance, l, c, heq⟩

private theorem isHPolytope_to_fin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {C : Set A} (h : IsHPolytope C) :
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {y | ∀ j, l j y ≤ c j} := by
  obtain ⟨hc, ι, hι, l, c, heq⟩ := h
  obtain ⟨k, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨hc, k, l ∘ eqv.symm, c ∘ eqv.symm, heq.trans ?_⟩
  ext y
  simp only [mem_ofPred_eq, Function.comp_apply]
  exact ⟨fun h j => h (eqv.symm j), fun h i => by simpa using h (eqv i)⟩

private theorem isPiecewiseAffineWithinAt_of_fin {A B : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {s : Set A} {x : A}
    (h : ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x) :
    IsPiecewiseAffineWithinAt f s x := by
  obtain ⟨m, C, F, hC, hnhds⟩ := h
  exact ⟨Fin m, inferInstance, C, F, fun i => ⟨isHPolytope_of_fin (hC i).1, (hC i).2⟩, hnhds⟩

private theorem isPiecewiseAffineWithinAt_to_fin {A B : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {s : Set A} {x : A} (h : IsPiecewiseAffineWithinAt f s x) :
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x := by
  obtain ⟨ι, hι, C, F, hC, hnhds⟩ := h
  obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, C ∘ eqv.symm, F ∘ eqv.symm, fun i =>
    ⟨isHPolytope_to_fin (hC (eqv.symm i)).1, (hC (eqv.symm i)).2⟩, ?_⟩
  have heq : (⋃ i : Fin m, C (eqv.symm i)) = ⋃ j : ι, C j := by
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨eqv.symm i, hi⟩, fun ⟨j, hj⟩ => ⟨eqv j, by simpa using hj⟩⟩
  simpa only [Function.comp_apply, heq] using hnhds

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro M _ _ _ _ a ha
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := a
  have : HasGroupoid M (plGroupoid 3) :=
    { compatible := fun he he' =>
        mem_plGroupoid_of_isPiecewiseAffineOn fun x hx =>
          isPiecewiseAffineWithinAt_of_fin (ha _ he _ he' x hx) }
  obtain ⟨T⟩ := exists_tower_univ (X := M)
  have hcard : ∀ i, ∀ s ∈ (T.core i).faces, s.card ≤ 3 + 1 := fun i s hs =>
    card_le_four_of_pLPieceIn (T.piece i).piece (T.core_le i hs)
  let P : LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin 7)) 3 M univ :=
    T.toLocallyFinitePLPieceIn hcard
  refine ⟨P.complex, P.map, P.locallyFinite, ?_, P.bijOn, P.continuousOn, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, σ, hσ, rfl⟩ := mem_iUnion.mp hs
    exact (Finset.card_image_le (s := σ) (f := T.vertexPos i)).trans (hcard i σ hσ)
  · intro e he x hx
    exact isPiecewiseAffineWithinAt_to_fin (P.isPiecewiseAffineOn_chart e he x hx)
  · intro e he y hy
    have hP := P.isPiecewiseAffineOn_chart_symm e he y ⟨hy, mem_univ _⟩
    have hset : e.target ∩ e.symm ⁻¹' (univ : Set M) = e.target := by simp
    rw [hset] at hP
    exact isPiecewiseAffineWithinAt_to_fin hP

end Solution

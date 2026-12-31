import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduce Two-Atlas Controlled Globalization (`...H2.R1.H3`) into three classical components
following `ExistsLocallyFinitePLPieceInOfIsOpen.lean`, `SubdivisionSubordinateToCover.lean`,
and `Section34Control.lean` + `Section34Terminal.lean` + `LabelledCellAssembly.lean` in
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`,
Apache-2.0, Copyright (c) 2026 DifferentialGeometry contributors):
* `H1`: Locally finite PL triangulation (`ExistsLocallyFinitePLPieceInOfIsOpen`) — every
  nonempty second-countable T2 PL 3-manifold `(M, a)` admits a locally finite PL triangulation
  `(K, F)` embedded in `ℝ^7` with simplices of cardinality ≤ 4;
* `H2`: Subordinate relative-derived subdivision (`SubdivisionSubordinateToCover`) — every
  locally finite simplicial complex `K` in `ℝ^7` (with simplices of cardinality ≤ 4) and open
  cover `O` of `K.space` admit a locally finite subdivision `K'` of `K` whose closed vertex
  stars are subordinate to `O`;
* `H3`: Controlled PL homeomorphism approximation — given `(M, a₁, a₂)`, chart-local Moise 34.1
  for `(M, a₂)`, a locally finite PL triangulation `(K, F)` of `(M, a₁)` in `ℝ^7`, and a
  locally finite family of chart-contained `a₂`-PL 3-balls `γ t '' Δ_3` containing
  `F '' star_closed K t` in their interiors, there exists a forward-PA bijection `f : K.space → M`
  into `(M, a₂)` such that every `x ∈ K.space` has `F x` and `f x` in a common carrier ball
  `γ t '' Δ_3`.

In `main`, we refine the input cover `(ι, γ₀)` strictly into `interior (γ₀ i '' Δ_3)` via a
compact-exhaustion affine simplex cover, triangulate `(M, a₁)` via `H1`, subdivide `K₀` into `K₁`
subordinate to the refined cover via `H2`, build locally finite carriers `γ₁` (following
`exists_section34CarrierControl_of_cellCover`), invoke `H3` to obtain `f : K₁.space → M`,
subdivide `K₁` a second time into `K₂` via `H2` subordinate to
`{F ⁻¹' interior (γ₀ i '' Δ_3) ∩ f ⁻¹' interior (γ₀ i '' Δ_3)}`, and extract the required
stepwise 3D PL cell diagram directly from the simplices of `K₂`.
-/

open Set Topology Metric
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let E7 := EuclideanSpace ℝ (Fin 7)
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    (a : ChartedSpace E M),
    (∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source, PA t t.source x) →
    ∃ (K : Geometry.SimplicialComplex ℝ E7) (F : E7 → M),
      LocallyFinite (fun s : K.faces => (Subtype.val : K.space → E7) ⁻¹' convexHull ℝ (s.1 : Set E7)) ∧
      (∀ s ∈ K.faces, s.card ≤ 4) ∧ BijOn F K.space univ ∧ ContinuousOn F K.space ∧
      (∀ e ∈ a.atlas, ∀ x ∈ K.space ∩ F ⁻¹' e.source, PA (e ∘ F) (K.space ∩ F ⁻¹' e.source) x) ∧
      (∀ e ∈ a.atlas, ∀ y ∈ e.target, PA (Function.invFunOn F K.space ∘ e.symm) e.target y)

def H2 : Prop :=
  let E7 := EuclideanSpace ℝ (Fin 7)
  ∀ (K : Geometry.SimplicialComplex ℝ E7) (ι : Type) (O : ι → Set E7),
    LocallyFinite (fun s : K.faces => (Subtype.val : K.space → E7) ⁻¹' convexHull ℝ (s.1 : Set E7)) →
    (∀ s ∈ K.faces, s.card ≤ 4) → (∀ i, IsOpen (O i)) → K.space ⊆ ⋃ i, O i →
    ∃ K' : Geometry.SimplicialComplex ℝ E7, K'.space = K.space ∧
      (∀ f ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (f : Set E7) ⊆ convexHull ℝ (s : Set E7)) ∧
      (∀ f ∈ K'.faces, f.card ≤ 4) ∧
      LocallyFinite (fun s : K'.faces => (Subtype.val : K'.space → E7) ⁻¹' convexHull ℝ (s.1 : Set E7)) ∧
      ∀ t ∈ K'.faces, ∃ i, ∀ w ∈ t, ∀ s ∈ K'.faces, w ∈ s → convexHull ℝ (s : Set E7) ⊆ O i

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3); let E7 := EuclideanSpace ℝ (Fin 7)
  let V3 := Fin 4 → ℝ; let Δ3 := stdSimplex ℝ (Fin 4)
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let pl {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) :=
    ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source, PA t t.source x
  let FE {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (α : V3 → M) :=
    ContinuousOn α Δ3 ∧ InjOn α Δ3 ∧ ∀ x ∈ Δ3, PA (a.chartAt (α x) ∘ α) Δ3 x
  ∀ (M : Type) [MetricSpace M] [SecondCountableTopology M] (a₁ a₂ : ChartedSpace E M), pl a₁ → pl a₂ →
  (∀ e ∈ a₂.atlas, ∀ g : V3 → M, ContinuousOn g Δ3 → InjOn g Δ3 → g '' Δ3 ⊆ e.source →
    ∀ ε : ℝ, 0 < ε → ∃ f : V3 → M, FE a₂ f ∧ f '' Δ3 ⊆ e.source ∧ ∀ x ∈ Δ3, dist (f x) (g x) < ε) →
  ∀ (K : Geometry.SimplicialComplex ℝ E7) (F : E7 → M) (γ : Finset E7 → V3 → M),
  LocallyFinite (fun s : K.faces => (Subtype.val : K.space → E7) ⁻¹' convexHull ℝ (s.1 : Set E7)) →
  BijOn F K.space univ → ContinuousOn F K.space →
  (∀ e ∈ a₁.atlas, ∀ x ∈ K.space ∩ F ⁻¹' e.source, PA (e ∘ F) (K.space ∩ F ⁻¹' e.source) x) →
  (∀ e ∈ a₁.atlas, ∀ y ∈ e.target, PA (Function.invFunOn F K.space ∘ e.symm) e.target y) →
  (∀ t ∈ K.faces, FE a₂ (γ t) ∧ (∃ e ∈ a₂.atlas, γ t '' Δ3 ⊆ e.source) ∧
    ∀ w ∈ t, ∀ s ∈ K.faces, w ∈ s → F '' convexHull ℝ (s : Set E7) ⊆ interior (γ t '' Δ3)) →
  LocallyFinite (fun t : K.faces => γ t.1 '' Δ3) →
  ∃ f : E7 → M, BijOn f K.space univ ∧ ContinuousOn f K.space ∧
    (∀ x ∈ K.space, PA (a₂.chartAt (f x) ∘ f) K.space x) ∧
    ∀ x ∈ K.space, ∃ t ∈ K.faces, F x ∈ γ t '' Δ3 ∧ f x ∈ γ t '' Δ3

section Helpers

private theorem affineMap_apply_eq {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (F : A →ᵃ[ℝ] B) (y : A) :
    F y = F.linear y + F 0 := by
  have h := F.map_vadd (0 : A) y
  simpa [vadd_eq_add] using h

private theorem continuous_affineMap {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (F : A →ᵃ[ℝ] B) :
    Continuous (F : A → B) := by
  have hfun : (F : A → B) = fun y => F.linear y + F 0 := funext (affineMap_apply_eq F)
  rw [hfun]
  exact F.linear.continuous_of_finiteDimensional.add continuous_const

private theorem isHP_inter_preimage_affine {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {C : Set A} {D : Set B}
    (hC : IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {y | ∀ j, l j y ≤ c j})
    (hD : IsCompact D ∧ ∃ (k : ℕ) (l : Fin k → B →ₗ[ℝ] ℝ) (c : Fin k → ℝ), D = {y | ∀ j, l j y ≤ c j})
    (F : A →ᵃ[ℝ] B) :
    IsCompact (C ∩ F ⁻¹' D) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C ∩ F ⁻¹' D = {y | ∀ j, l j y ≤ c j} := by
  obtain ⟨hCcpt, k₁, l₁, c₁, hCeq⟩ := hC
  obtain ⟨hDcpt, k₂, l₂, c₂, hDeq⟩ := hD
  refine ⟨hCcpt.inter_right (hDcpt.isClosed.preimage (continuous_affineMap F)), k₁ + k₂,
    Sum.elim l₁ (fun j => (l₂ j).comp F.linear) ∘ finSumFinEquiv.symm,
    Sum.elim c₁ (fun j => c₂ j - l₂ j (F 0)) ∘ finSumFinEquiv.symm, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, hCeq, hDeq, mem_ofPred_eq]
  constructor
  · rintro ⟨hy₁, hy₂⟩ r
    simp only [Function.comp_apply]
    cases finSumFinEquiv.symm r with
    | inl i => exact hy₁ i
    | inr j =>
      have hval : l₂ j (F y) = l₂ j (F.linear y) + l₂ j (F 0) := by
        rw [affineMap_apply_eq F y, map_add]
      have hj := hy₂ j
      rw [hval] at hj
      simp only [Sum.elim_inr, LinearMap.comp_apply]
      linarith
  · intro hy
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := hy (finSumFinEquiv (Sum.inl i))
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using hi
    · have hj := hy (finSumFinEquiv (Sum.inr j))
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        LinearMap.comp_apply] at hj
      rw [affineMap_apply_eq F y, map_add]
      linarith

private theorem isHP_stdSimplex_fin (n : ℕ) :
    IsCompact (stdSimplex ℝ (Fin n)) ∧
      ∃ (k : ℕ) (l : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        stdSimplex ℝ (Fin n) = {y | ∀ j, l j y ≤ c j} := by
  refine ⟨isCompact_stdSimplex ℝ (Fin n), n + 2,
    Sum.elim (fun i : Fin n => -(LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ))
      (fun j : Fin 2 => if j = 0 then ∑ i : Fin n, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)
        else -(∑ i : Fin n, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ))) ∘ finSumFinEquiv.symm,
    Sum.elim (fun _ : Fin n => (0 : ℝ)) (fun j : Fin 2 => if j = 0 then (1 : ℝ) else -1) ∘
      finSumFinEquiv.symm, ?_⟩
  ext x
  simp only [stdSimplex, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1⟩ r
    simp only [Function.comp_apply]
    cases finSumFinEquiv.symm r with
    | inl i =>
      simp only [Sum.elim_inl, LinearMap.neg_apply, LinearMap.proj_apply]
      linarith [h0 i]
    | inr j =>
      by_cases hj : j = 0
      · simp [hj, h1.le]
      · simp [hj, h1.ge]
  · intro hx
    refine ⟨fun i => ?_, le_antisymm ?_ ?_⟩
    · have hi := hx (finSumFinEquiv (Sum.inl i))
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        LinearMap.neg_apply, LinearMap.proj_apply] at hi
      linarith
    · have hle := hx (finSumFinEquiv (Sum.inr 0))
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, ↓reduceIte,
        LinearMap.sum_apply, LinearMap.proj_apply] using hle
    · have hge := hx (finSumFinEquiv (Sum.inr 1))
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, ↓reduceIte, LinearMap.neg_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, neg_le_neg_iff] using hge

private theorem isPAAt_comp_affine_mapsTo {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {s : Set A} {t : Set B} {x : A}
    (hs : IsCompact s ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), s = {y | ∀ j, l j y ≤ c j})
    (F : A →ᵃ[ℝ] B) {g : B → C} (hmap : MapsTo F s t)
    (hg : ∃ (m : ℕ) (D : Fin m → Set B) (G : Fin m → B →ᵃ[ℝ] C),
      (∀ j, (IsCompact (D j) ∧ ∃ (k : ℕ) (l : Fin k → B →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        D j = {y | ∀ r, l r y ≤ c r}) ∧ D j ⊆ t ∧ EqOn g (G j) (D j)) ∧
      (⋃ j, D j) ∈ 𝓝[t] (F x)) :
    ∃ (m : ℕ) (K : Fin m → Set A) (H : Fin m → A →ᵃ[ℝ] C),
      (∀ j, (IsCompact (K j) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        K j = {y | ∀ r, l r y ≤ c r}) ∧ K j ⊆ s ∧ EqOn (g ∘ F) (H j) (K j)) ∧
      (⋃ j, K j) ∈ 𝓝[s] x := by
  obtain ⟨m, D, G, hD, hDnhds⟩ := hg
  have htend : Filter.Tendsto F (𝓝[s] x) (𝓝[t] (F x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F
      (continuous_affineMap F).continuousAt.continuousWithinAt
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => hmap hy)
  have hpre : F ⁻¹' (⋃ j, D j) ∈ 𝓝[s] x := htend hDnhds
  refine ⟨m, fun j => s ∩ F ⁻¹' D j, fun j => (G j).comp F, fun j =>
    ⟨isHP_inter_preimage_affine hs (hD j).1 F, inter_subset_left, fun y hy => ?_⟩, ?_⟩
  · simp only [Function.comp_apply, AffineMap.coe_comp]
    exact (hD j).2.2 hy.2
  · refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre) ?_
    rintro y ⟨hys, hyD⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
    exact mem_iUnion.mpr ⟨j, hys, hyj⟩

private theorem continuousWithinAt_of_isPAAt {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {s : Set A} {x : A}
    (hf : ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x) :
    ContinuousWithinAt f s x := by
  classical
  obtain ⟨m, C, F, hC, hCnhds⟩ := hf
  intro U hU
  have hpiece : ∀ i : Fin m, ∃ W ∈ 𝓝 x, W ∩ C i ⊆ f ⁻¹' U := by
    intro i
    by_cases hxi : x ∈ C i
    · have hU' : U ∈ 𝓝 (F i x) := (hC i).2.2 hxi ▸ hU
      refine ⟨F i ⁻¹' U, (continuous_affineMap (F i)).continuousAt hU', fun y hy => ?_⟩
      show f y ∈ U
      rw [(hC i).2.2 hy.2]
      exact hy.1
    · refine ⟨(C i)ᶜ, (hC i).1.1.isClosed.isOpen_compl.mem_nhds hxi, fun y hy => ?_⟩
      exact (hy.1 hy.2).elim
  choose W hWnhds hWsub using hpiece
  have hWinter : (⋂ i : Fin m, W i) ∈ 𝓝 x := Filter.iInter_mem.mpr hWnhds
  change f ⁻¹' U ∈ 𝓝[s] x
  refine Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hWinter) hCnhds) ?_
  rintro y ⟨hyW, hyC⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hyC
  exact hWsub i ⟨mem_iInter.mp hyW i, hyi⟩

private theorem exists_plCellCover {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (a : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (ha : ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, let t := e.symm.trans e'; ∀ x ∈ t.source,
      ∃ (m : ℕ) (C : Fin m → Set (EuclideanSpace ℝ (Fin 3)))
        (F : Fin m → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)),
        (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
          (c : Fin k → ℝ), C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ t.source ∧ EqOn t (F i) (C i)) ∧
        (⋃ i, C i) ∈ 𝓝[t.source] x)
    (N : M → Set M) (hN : ∀ y, N y ∈ 𝓝 y) :
    ∃ (ι : Type) (γ : ι → (Fin 4 → ℝ) → M),
      (∀ i, (ContinuousOn (γ i) (stdSimplex ℝ (Fin 4)) ∧ InjOn (γ i) (stdSimplex ℝ (Fin 4)) ∧
          ∀ x ∈ stdSimplex ℝ (Fin 4),
            ∃ (m : ℕ) (C : Fin m → Set (Fin 4 → ℝ))
              (F : Fin m → (Fin 4 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)),
              (∀ j, (IsCompact (C j) ∧ ∃ (k : ℕ) (l : Fin k → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
                C j = {y | ∀ r, l r y ≤ c r}) ∧ C j ⊆ stdSimplex ℝ (Fin 4) ∧
                EqOn (a.chartAt (γ i x) ∘ γ i) (F j) (C j)) ∧
              (⋃ j, C j) ∈ 𝓝[stdSimplex ℝ (Fin 4)] x) ∧
        (∃ e ∈ a.atlas, γ i '' stdSimplex ℝ (Fin 4) ⊆ e.source) ∧
        ∃ y, γ i '' stdSimplex ℝ (Fin 4) ⊆ N y) ∧
      LocallyFinite (fun i => γ i '' stdSimplex ℝ (Fin 4)) ∧
      (⋃ i, interior (γ i '' stdSimplex ℝ (Fin 4))) = univ := by
  classical
  let E3 := EuclideanSpace ℝ (Fin 3)
  let V3 := Fin 4 → ℝ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  have : WeaklyLocallyCompactSpace M := inferInstance
  have : SigmaCompactSpace M := inferInstance
  let K₀ : CompactExhaustion M := CompactExhaustion.choice M
  let K : CompactExhaustion M := K₀.shiftr.shiftr
  let shell : ℕ → Set M := fun n => K (n + 2) \ interior (K (n + 1))
  let margin : ℕ → Set M := fun n => interior (K (n + 3)) \ K n
  have hshell_cpt : ∀ n, IsCompact (shell n) := fun n => (K.isCompact (n + 2)).diff isOpen_interior
  have hmargin_open : ∀ n, IsOpen (margin n) := fun n =>
    isOpen_interior.sdiff (K.isCompact n).isClosed
  have hshell_sub : ∀ n, shell n ⊆ margin n := fun n x hx =>
    ⟨K.subset_interior_succ (n + 2) hx.1, fun hxn => hx.2 (K.subset_interior_succ n hxn)⟩
  have hlocal : ∀ n (x : shell n), ∃ γ : V3 → M,
      ContinuousOn γ (stdSimplex ℝ (Fin 4)) ∧ InjOn γ (stdSimplex ℝ (Fin 4)) ∧
      (∀ z ∈ stdSimplex ℝ (Fin 4),
        ∃ (m : ℕ) (C : Fin m → Set V3) (F : Fin m → V3 →ᵃ[ℝ] E3),
          (∀ j, (IsCompact (C j) ∧ ∃ (k : ℕ) (l : Fin k → V3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
            C j = {y | ∀ r, l r y ≤ c r}) ∧ C j ⊆ stdSimplex ℝ (Fin 4) ∧
            EqOn (a.chartAt (γ z) ∘ γ) (F j) (C j)) ∧
          (⋃ j, C j) ∈ 𝓝[stdSimplex ℝ (Fin 4)] z) ∧
      (∃ e ∈ a.atlas, γ '' stdSimplex ℝ (Fin 4) ⊆ e.source) ∧
      γ '' stdSimplex ℝ (Fin 4) ⊆ margin n ∩ N (x : M) ∧
      (x : M) ∈ interior (γ '' stdSimplex ℝ (Fin 4)) := by
    intro n x
    obtain ⟨O, hON, hOopen, hxO⟩ := mem_nhds_iff.mp (hN (x : M))
    let e := a.chartAt (x : M)
    let U := margin n ∩ O ∩ e.source
    have hUopen : IsOpen U := ((hmargin_open n).inter hOopen).inter e.open_source
    have hxU : (x : M) ∈ U := ⟨⟨hshell_sub n x.2, hxO⟩, a.mem_chart_source (x : M)⟩
    have hVopen : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hUopen
    have hexV : e (x : M) ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source (a.mem_chart_source (x : M)), by
        simp only [mem_preimage, e.left_inv (a.mem_chart_source (x : M))]
        exact hxU⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hVopen (e (x : M)) hexV
    let p : E3 := e (x : M)
    let L : V3 →ₗ[ℝ] E3 :=
      { toFun := fun v => WithLp.toLp 2 fun j : Fin 3 => (r / 2) * v j.succ
        map_add' := fun u v => by
          ext j
          change (r / 2) * (u j.succ + v j.succ) = (r / 2) * u j.succ + (r / 2) * v j.succ
          ring
        map_smul' := fun c v => by
          ext j
          change (r / 2) * (c * v j.succ) = c * ((r / 2) * v j.succ)
          ring }
    let A : V3 →ᵃ[ℝ] E3 :=
      { toFun := fun v => L v + (p - WithLp.toLp 2 fun _ : Fin 3 => r / 8)
        linear := L
        map_vadd' := fun u v => by simp only [vadd_eq_add, map_add]; abel }
    have hAapply : ∀ (v : V3) (j : Fin 3), (A v) j = p j + (r / 2) * (v j.succ - 1 / 4) := by
      intro v j
      change (r / 2) * v j.succ + (p j - r / 8) = p j + (r / 2) * (v j.succ - 1 / 4)
      ring
    have hAball : MapsTo A (stdSimplex ℝ (Fin 4)) (Metric.ball p r) := by
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      refine (Real.sqrt_lt' hr).mpr ?_
      have hcoord : ∀ j : Fin 3, ‖(A v - p) j‖ ^ 2 ≤ (3 * r / 8) ^ 2 := by
        intro j
        have h0 : 0 ≤ v j.succ := hv.1 j.succ
        have h1 : v j.succ ≤ 1 := by
          simpa [hv.2] using Finset.single_le_sum (f := v) (fun i _ => hv.1 i) (Finset.mem_univ j.succ)
        have hdiff : (A v - p) j = (r / 2) * (v j.succ - 1 / 4) := by
          change (A v) j - p j = (r / 2) * (v j.succ - 1 / 4)
          rw [hAapply]
          ring
        have hsq : (v j.succ - 1 / 4) ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith
        rw [hdiff, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (r / 2), hsq]
      rw [Fin.sum_univ_three]
      nlinarith [hcoord 0, hcoord 1, hcoord 2]
    have hAinj : InjOn A (stdSimplex ℝ (Fin 4)) := by
      intro u hu v hv huv
      have hsucc : ∀ j : Fin 3, u j.succ = v j.succ := by
        intro j
        have hj : (A u) j = (A v) j := congrArg (fun w : E3 => w j) huv
        rw [hAapply, hAapply] at hj
        nlinarith
      have h0 : u 0 = v 0 := by
        have hsu := hu.2; have hsv := hv.2
        rw [Fin.sum_univ_four] at hsu hsv
        have h1 : u 1 = v 1 := hsucc 0
        have h2 : u 2 = v 2 := hsucc 1
        have h3 : u 3 = v 3 := hsucc 2
        linarith
      funext i
      fin_cases i
      · exact h0
      · exact hsucc 0
      · exact hsucc 1
      · exact hsucc 2
    have hBsub : Metric.ball p (r / 32) ⊆ A '' stdSimplex ℝ (Fin 4) := by
      intro q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have hcoord : ∀ j : Fin 3, |q j - p j| < r / 32 := by
        intro j
        have hle : ‖(q - p) j‖ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) j
        have heq : ‖(q - p) j‖ = |q j - p j| := by
          rw [Real.norm_eq_abs]
          rfl
        linarith
      let dd : Fin 3 → ℝ := fun j => 1 / 4 + (2 / r) * (q j - p j)
      have hdb : ∀ j : Fin 3, 3 / 16 < dd j ∧ dd j < 5 / 16 := by
        intro j
        have hj := abs_lt.mp (hcoord j)
        have h2r : 0 < 2 / r := div_pos two_pos hr
        have h1 : -(1 / 16 : ℝ) < (2 / r) * (q j - p j) := by
          have := mul_lt_mul_of_pos_left hj.1 h2r
          have hEq : (2 / r) * -(r / 32) = -(1 / 16) := by field_simp; ring
          linarith
        have h2 : (2 / r) * (q j - p j) < 1 / 16 := by
          have := mul_lt_mul_of_pos_left hj.2 h2r
          have hEq : (2 / r) * (r / 32) = 1 / 16 := by field_simp; ring
          linarith
        dsimp only [dd]
        constructor <;> linarith
      refine ⟨Fin.cons (1 - (dd 0 + dd 1 + dd 2)) dd, ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · change 0 ≤ 1 - (dd 0 + dd 1 + dd 2); linarith [(hdb 0).2, (hdb 1).2, (hdb 2).2]
        · change 0 ≤ dd 0; linarith [(hdb 0).1]
        · change 0 ≤ dd 1; linarith [(hdb 1).1]
        · change 0 ≤ dd 2; linarith [(hdb 2).1]
      · rw [Fin.sum_univ_four]; change (1 - (dd 0 + dd 1 + dd 2)) + dd 0 + dd 1 + dd 2 = 1; ring
      · ext j
        rw [hAapply]
        change p j + (r / 2) * (dd j - 1 / 4) = q j
        dsimp only [dd]
        have hr0 : r ≠ 0 := hr.ne'
        field_simp
        ring
    have hAtgt : MapsTo A (stdSimplex ℝ (Fin 4)) e.target := fun z hz => (hrsub (hAball hz)).1
    have hAU : ∀ z ∈ stdSimplex ℝ (Fin 4), e.symm (A z) ∈ U := fun z hz => (hrsub (hAball hz)).2
    refine ⟨e.symm ∘ A, e.symm.continuousOn.comp (continuous_affineMap A).continuousOn hAtgt,
      e.symm.injOn.comp hAinj hAtgt, ?_, ⟨e, a.chart_mem_atlas (x : M), ?_⟩, ?_, ?_⟩
    · intro z hz
      let e' := a.chartAt (e.symm (A z))
      have hAz_src : A z ∈ (e.symm.trans e').source :=
        ⟨hAtgt hz, a.mem_chart_source (e.symm (A z))⟩
      have hpa' := ha e (a.chart_mem_atlas (x : M)) e' (a.chart_mem_atlas (e.symm (A z))) (A z) hAz_src
      have hopen := (e.symm.trans e').open_source
      obtain ⟨m, D, G, hD, hDnhds⟩ := hpa'
      rw [hopen.nhdsWithin_eq hAz_src] at hDnhds
      have hpre : A ⁻¹' (⋃ j, D j) ∈ 𝓝[stdSimplex ℝ (Fin 4)] z :=
        (continuous_affineMap A).continuousAt.continuousWithinAt hDnhds
      refine ⟨m, fun j => stdSimplex ℝ (Fin 4) ∩ A ⁻¹' D j, fun j => (G j).comp A, fun j =>
        ⟨isHP_inter_preimage_affine (isHP_stdSimplex_fin 4) (hD j).1 A, inter_subset_left,
          fun y hy => (hD j).2.2 hy.2⟩, ?_⟩
      refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre) ?_
      rintro y ⟨hys, hyD⟩
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
      exact mem_iUnion.mpr ⟨j, hys, hyj⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact e.map_target (hAtgt hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hAU z hz).1.1, hON (hAU z hz).1.2⟩
    · have hnhdsE : A '' stdSimplex ℝ (Fin 4) ∈ 𝓝 p :=
        Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hBsub
      have hpre : e ⁻¹' (A '' stdSimplex ℝ (Fin 4)) ∩ e.source ∈ 𝓝 (x : M) :=
        Filter.inter_mem ((e.continuousAt (a.mem_chart_source (x : M))).preimage_mem_nhds hnhdsE)
          (e.open_source.mem_nhds (a.mem_chart_source (x : M)))
      refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hpre ?_)
      rintro y ⟨⟨z, hz, hyz⟩, hysrc⟩
      exact ⟨z, hz, by change e.symm (A z) = y; rw [hyz, e.left_inv hysrc]⟩
  choose γ hγc hγinj hγpa hγchart hγsub hγint using hlocal
  have hfin_cov : ∀ n, ∃ (q : ℕ) (a_n : Fin q → shell n),
      shell n ⊆ ⋃ j, interior (γ n (a_n j) '' stdSimplex ℝ (Fin 4)) := by
    intro n
    obtain ⟨t, ht⟩ := (hshell_cpt n).elim_finite_subcover
      (fun x : shell n => interior (γ n x '' stdSimplex ℝ (Fin 4))) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hγint n ⟨x, hx⟩⟩)
    let eqv := Fintype.equivFin t
    refine ⟨Fintype.card t, fun j => (eqv.symm j).1, fun z hz => ?_⟩
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht hz)
    refine mem_iUnion.mpr ⟨eqv ⟨x, hxt⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hzx
  choose q a_n ha_n using hfin_cov
  refine ⟨Σ n : ℕ, Fin (q n), fun i => γ i.1 (a_n i.1 i.2), ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨hγc i.1 (a_n i.1 i.2), hγinj i.1 (a_n i.1 i.2), hγpa i.1 (a_n i.1 i.2)⟩,
      hγchart i.1 (a_n i.1 i.2),
      ⟨(a_n i.1 i.2 : M), (hγsub i.1 (a_n i.1 i.2)).trans inter_subset_right⟩⟩
  · intro y
    obtain ⟨k, hyk⟩ := K.exists_mem y
    refine ⟨interior (K (k + 1)), isOpen_interior.mem_nhds (K.subset_interior_succ k hyk), ?_⟩
    let finSet : Finset (Σ n : ℕ, Fin (q n)) :=
      (Finset.range (k + 1)).sigma fun _ => Finset.univ
    refine finSet.finite_toSet.subset ?_
    rintro ⟨n, j⟩ ⟨z, hzC, hzV⟩
    have hlt : n < k + 1 := by
      by_contra hle
      exact (hγsub n (a_n n j) hzC).1.2 (K.subset (Nat.le_of_not_lt hle) (interior_subset hzV))
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩)
  · refine eq_univ_of_forall fun y => ?_
    let m := K₀.find y
    have hm := K₀.mem_sdiff_shiftr_find y
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (ha_n m ⟨hm.1, fun hyi => hm.2 (interior_subset hyi)⟩)
    exact mem_iUnion.mpr ⟨⟨m, j⟩, hyj⟩

private theorem exists_affine_simplex_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Finset E) (htne : t.Nonempty) (hindep : AffineIndependent ℝ ((↑) : t → E)) :
    let d := t.card - 1
    ∃ A : (Fin (d + 1) → ℝ) →ᵃ[ℝ] E,
      InjOn A (stdSimplex ℝ (Fin (d + 1))) ∧
      A '' stdSimplex ℝ (Fin (d + 1)) = convexHull ℝ (t : Set E) ∧
      A '' {x ∈ stdSimplex ℝ (Fin (d + 1)) | ∃ i, x i = 0} =
        ⋃ s ∈ {s : Finset E | s ⊂ t ∧ s.Nonempty}, convexHull ℝ (s : Set E) := by
  classical
  intro d
  have hd : d + 1 = t.card := Nat.sub_add_cancel (Finset.card_pos.mpr htne)
  let eqv : Fin (d + 1) ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans hd.symm)).symm
  let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] E :=
    ∑ k : Fin (d + 1), (LinearMap.proj k : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (eqv k : E)
  let A : (Fin (d + 1) → ℝ) →ᵃ[ℝ] E := L.toAffineMap
  have hAapply : ∀ x : Fin (d + 1) → ℝ, A x = ∑ k : Fin (d + 1), x k • (eqv k : E) := by
    intro x
    change (∑ k : Fin (d + 1), (LinearMap.proj k : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (eqv k : E)) x = _
    simp [LinearMap.sum_apply]
  have hindep' : AffineIndependent ℝ (fun k : Fin (d + 1) => (eqv k : E)) :=
    hindep.comp_embedding eqv.toEmbedding
  have hAaff : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)),
      A x = Finset.univ.affineCombination ℝ (fun k : Fin (d + 1) => (eqv k : E)) x := by
    intro x hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hx.2, hAapply]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hAaff x hx, hAaff y hy] at hxy
    exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp hindep' x y hx.2 hy.2 hxy
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hAapply]
      have hcm := Finset.univ.centerMass_mem_convexHull (s := (t : Set E)) (w := x)
        (z := fun k : Fin (d + 1) => (eqv k : E)) (fun k _ => hx.1 k) (by rw [hx.2]; exact zero_lt_one)
        (fun k _ => Finset.mem_coe.mpr (eqv k).2)
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hx.2] at hcm
    · intro y hy
      rw [Finset.convexHull_eq] at hy
      obtain ⟨w, hw0, hw1, rfl⟩ := hy
      let x : Fin (d + 1) → ℝ := fun k => w (eqv k)
      have hxsum : ∑ k : Fin (d + 1), x k = 1 := by
        calc ∑ k : Fin (d + 1), w (eqv k)
            = ∑ v : t, w v := Equiv.sum_comp eqv (fun v : t => w v)
          _ = ∑ v ∈ t, w v := Finset.sum_coe_sort t w
          _ = 1 := hw1
      refine ⟨x, ⟨fun k => hw0 _ (eqv k).2, hxsum⟩, ?_⟩
      rw [hAapply, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      calc ∑ k : Fin (d + 1), w (eqv k) • (eqv k : E)
          = ∑ v : t, w v • (v : E) := Equiv.sum_comp eqv (fun v : t => w v • (v : E))
        _ = ∑ v ∈ t, w v • v := Finset.sum_coe_sort t (fun v => w v • v)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, k₀, hxk₀⟩, rfl⟩
      let s : Finset E := t.erase (eqv k₀)
      have hs_sub : s ⊂ t := Finset.erase_ssubset (eqv k₀).2
      have hne_exists : ∃ k₁ : Fin (d + 1), k₁ ≠ k₀ ∧ x k₁ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hsum0 : ∑ k : Fin (d + 1), x k = 0 :=
          Finset.sum_eq_zero fun k _ => by
            by_cases hk : k = k₀
            · exact hk ▸ hxk₀
            · exact hcon k hk
        linarith [hx.2]
      obtain ⟨k₁, hk₁ne, -⟩ := hne_exists
      have hs_ne : s.Nonempty := ⟨eqv k₁, Finset.mem_erase.mpr
        ⟨fun h => hk₁ne (eqv.injective (Subtype.ext h)), (eqv k₁).2⟩⟩
      refine mem_iUnion₂.mpr ⟨s, ⟨hs_sub, hs_ne⟩, ?_⟩
      rw [hAapply]
      have hsum_er : ∑ k ∈ Finset.univ.erase k₀, x k = 1 := by
        have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k₀)
        linarith [hx.2]
      have hcm := (Finset.univ.erase k₀).centerMass_mem_convexHull (s := (s : Set E)) (w := x)
        (z := fun k : Fin (d + 1) => (eqv k : E)) (fun k _ => hx.1 k)
        (by rw [hsum_er]; exact zero_lt_one) fun k hk =>
          Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hk).1 (eqv.injective (Subtype.ext h)), (eqv k).2⟩)
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_er] at hcm
      have hAeq : ∑ k : Fin (d + 1), x k • (eqv k : E) =
          ∑ k ∈ Finset.univ.erase k₀, x k • (eqv k : E) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun k => x k • (eqv k : E)) (Finset.mem_univ k₀)
        rw [hxk₀, zero_smul, zero_add] at h1
        exact h1.symm
      rwa [hAeq]
    · refine iUnion₂_subset fun s hs y hy => ?_
      obtain ⟨hs_sub, _⟩ := hs
      rw [Finset.convexHull_eq] at hy
      obtain ⟨w, hw0, hw1, rfl⟩ := hy
      obtain ⟨v₀, hv₀t, hv₀s⟩ := Finset.exists_of_ssubset hs_sub
      let x : Fin (d + 1) → ℝ := fun k => if (eqv k : E) ∈ s then w (eqv k) else 0
      have hxsum : ∑ k : Fin (d + 1), x k = 1 := by
        calc ∑ k : Fin (d + 1), x k
            = ∑ v : t, (if (v : E) ∈ s then w v else 0) :=
              Equiv.sum_comp eqv (fun v : t => if (v : E) ∈ s then w v else 0)
          _ = ∑ v ∈ t, (if v ∈ s then w v else 0) :=
              Finset.sum_coe_sort t (fun v => if v ∈ s then w v else 0)
          _ = ∑ v ∈ s, w v := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext v
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hv => hs_sub.subset hv
          _ = 1 := hw1
      refine ⟨x, ⟨⟨fun k => by dsimp only [x]; split_ifs with h; exact hw0 _ h; exact le_rfl,
        hxsum⟩, eqv.symm ⟨v₀, hv₀t⟩, by dsimp only [x]; simp [hv₀s]⟩, ?_⟩
      rw [hAapply, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      calc ∑ k : Fin (d + 1), x k • (eqv k : E)
          = ∑ v : t, (if (v : E) ∈ s then w v else 0) • (v : E) :=
            Equiv.sum_comp eqv (fun v : t => (if (v : E) ∈ s then w v else 0) • (v : E))
        _ = ∑ v ∈ t, (if v ∈ s then w v else 0) • v :=
            Finset.sum_coe_sort t (fun v => (if v ∈ s then w v else 0) • v)
        _ = ∑ v ∈ t, (if v ∈ s then w v • v else 0) :=
            Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        _ = ∑ v ∈ s, w v • v := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext v
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hv => hs_sub.subset hv

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  classical
  intro hTri hSubdiv hApprox M _ _ a₁ a₂ ha₁ ha₂ hChartM ι γ₀ hγ₀ hγ₀LF hγ₀cov
  rcases isEmpty_or_nonempty M with hE | hNE
  · refine ⟨Empty, Empty.elim, fun l => l.elim, fun l => l.elim, fun l => l.elim, fun k => k.elim,
      locallyFinite_of_finite _, ?_, fun l => l.elim⟩
    ext x
    exact (hE.false x).elim
  have : Nonempty M := hNE
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E7 := EuclideanSpace ℝ (Fin 7)
  have hi₀_ex : ∀ y : M, ∃ i : ι, y ∈ interior (γ₀ i '' stdSimplex ℝ (Fin 4)) := fun y =>
    mem_iUnion.mp (hγ₀cov.symm ▸ mem_univ y)
  choose i₀ hi₀ using hi₀_ex
  let N : M → Set M := fun y => interior (γ₀ (i₀ y) '' stdSimplex ℝ (Fin 4))
  have hN : ∀ y : M, N y ∈ 𝓝 y := fun y => isOpen_interior.mem_nhds (hi₀ y)
  obtain ⟨ι', γ', hγ', hγ'LF, hγ'cov⟩ := exists_plCellCover a₂ ha₂ N hN
  have hι'ne : Nonempty ι' := by
    obtain ⟨y₀⟩ := hNE
    obtain ⟨j, _⟩ := mem_iUnion.mp (hγ'cov.symm ▸ mem_univ y₀)
    exact ⟨j⟩
  obtain ⟨K₀, F, hK₀LF, hK₀card, hFbij, hFcont, hFpa, hFinvpa⟩ := hTri M a₁ ha₁
  have hFinv_cont : Continuous (Function.invFunOn F K₀.space) := by
    rw [continuous_iff_continuousAt]
    intro y
    let e := a₁.chartAt y
    have hey : y ∈ e.source := a₁.mem_chart_source y
    have hc : ContinuousAt (Function.invFunOn F K₀.space ∘ e.symm) (e y) :=
      (continuousWithinAt_of_isPAAt
        (hFinvpa e (a₁.chart_mem_atlas y) (e y) (e.map_source hey))).continuousAt
        (e.open_target.mem_nhds (e.map_source hey))
    have hcomp : ContinuousAt ((Function.invFunOn F K₀.space ∘ e.symm) ∘ e) y :=
      hc.comp (e.continuousAt hey)
    refine hcomp.congr ?_
    filter_upwards [e.open_source.mem_nhds hey] with z hz
    simp only [Function.comp_apply, e.left_inv hz]
  let hF : K₀.space ≃ₜ M :=
    { toFun := fun x => F x.1
      invFun := fun y => ⟨Function.invFunOn F K₀.space y, hFbij.surjOn.mapsTo_invFunOn (mem_univ y)⟩
      left_inv := fun x => Subtype.ext (hFbij.injOn.leftInvOn_invFunOn x.2)
      right_inv := fun y => hFbij.surjOn.rightInvOn_invFunOn (mem_univ y)
      continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hFcont
      continuous_invFun := hFinv_cont.subtype_mk _ }
  have hO₁_ex : ∀ j : ι', ∃ O : Set E7, IsOpen O ∧
      F ⁻¹' interior (γ' j '' stdSimplex ℝ (Fin 4)) ∩ K₀.space = O ∩ K₀.space :=
    fun j => continuousOn_iff'.mp hFcont (interior (γ' j '' stdSimplex ℝ (Fin 4))) isOpen_interior
  choose O₁ hO₁open hO₁eq using hO₁_ex
  have hK₀O₁ : K₀.space ⊆ ⋃ j, O₁ j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hγ'cov.symm ▸ mem_univ (F x))
    have hmem : x ∈ O₁ j ∩ K₀.space := hO₁eq j ▸ ⟨hj, hx⟩
    exact mem_iUnion.mpr ⟨j, hmem.1⟩
  obtain ⟨K₁, hK₁sp, -, hK₁card, hK₁LF, hK₁sub⟩ := hSubdiv K₀ ι' O₁ hK₀LF hK₀card hO₁open hK₀O₁
  let idx : Finset E7 → ι' := fun t =>
    if ht : t ∈ K₁.faces then (hK₁sub t ht).choose else Classical.arbitrary ι'
  have hidx : ∀ t ∈ K₁.faces, ∀ w ∈ t, ∀ s ∈ K₁.faces, w ∈ s →
      convexHull ℝ (s : Set E7) ⊆ O₁ (idx t) := by
    intro t ht
    dsimp only [idx]
    rw [dif_pos ht]
    exact (hK₁sub t ht).choose_spec
  let γ₁ : Finset E7 → (Fin 4 → ℝ) → M := fun t => γ' (idx t)
  have hK₁subM : ∀ t ∈ K₁.faces, ∀ w ∈ t, ∀ s ∈ K₁.faces, w ∈ s →
      F '' convexHull ℝ (s : Set E7) ⊆ interior (γ₁ t '' stdSimplex ℝ (Fin 4)) := by
    intro t ht w hw s hs hws
    rintro _ ⟨x, hx, rfl⟩
    have hxO : x ∈ O₁ (idx t) := hidx t ht w hw s hs hws hx
    have hxK : x ∈ K₀.space := hK₁sp ▸ K₁.convexHull_subset_space hs hx
    have hmem : x ∈ F ⁻¹' interior (γ' (idx t) '' stdSimplex ℝ (Fin 4)) ∩ K₀.space :=
      hO₁eq (idx t) ▸ ⟨hxO, hxK⟩
    exact hmem.1
  have hγ₁LF : LocallyFinite (fun t : K₁.faces => γ₁ t.1 '' stdSimplex ℝ (Fin 4)) := by
    have hfib : ∀ j : ι', {t : K₁.faces | idx t.1 = j}.Finite := by
      intro j
      have hCj_cpt : IsCompact (γ' j '' stdSimplex ℝ (Fin 4)) :=
        (isCompact_stdSimplex ℝ (Fin 4)).image_of_continuousOn (hγ' j).1.1
      let CjK : Set K₁.space :=
        (fun x : K₁.space => (⟨x.1, hK₁sp ▸ x.2⟩ : K₀.space)) ⁻¹' (hF.symm '' (γ' j '' stdSimplex ℝ (Fin 4)))
      have hCjK_cpt : IsCompact CjK := by
        let eqvK : K₁.space ≃ₜ K₀.space :=
          { toFun := fun x => ⟨x.1, hK₁sp ▸ x.2⟩
            invFun := fun x => ⟨x.1, hK₁sp.symm ▸ x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := continuous_subtype_val.subtype_mk _
            continuous_invFun := continuous_subtype_val.subtype_mk _ }
        exact (eqvK.isClosedEmbedding.isCompact_preimage (hCj_cpt.image hF.symm.continuous))
      refine (hK₁LF.finite_nonempty_inter_compact hCjK_cpt).subset ?_
      intro t ht
      obtain ⟨w, hwt⟩ := K₁.nonempty_of_mem_faces t.2
      have hwcv : w ∈ convexHull ℝ (t.1 : Set E7) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hwt)
      have hwsp : w ∈ K₁.space := K₁.convexHull_subset_space t.2 hwcv
      have hFw : F w ∈ γ' j '' stdSimplex ℝ (Fin 4) := by
        have hmem := hK₁subM t.1 t.2 w hwt t.1 t.2 hwt ⟨w, hwcv, rfl⟩
        change F w ∈ interior (γ' (idx t.1) '' stdSimplex ℝ (Fin 4)) at hmem
        rw [ht] at hmem
        exact interior_subset hmem
      refine ⟨⟨w, hwsp⟩, hwcv, ⟨F w, hFw, ?_⟩⟩
      exact Subtype.ext (hFbij.injOn.leftInvOn_invFunOn (hK₁sp ▸ hwsp))
    intro y
    obtain ⟨V, hV, hfin⟩ := hγ'LF y
    refine ⟨V, hV, (hfin.biUnion fun j _ => hfib j).subset ?_⟩
    rintro t ⟨z, hzC, hzV⟩
    exact mem_iUnion₂.mpr ⟨idx t.1, ⟨z, hzC, hzV⟩, rfl⟩
  have hFbij₁ : BijOn F K₁.space univ := hK₁sp.symm ▸ hFbij
  have hFcont₁ : ContinuousOn F K₁.space := hK₁sp.symm ▸ hFcont
  have hFpa₁ : ∀ e ∈ a₁.atlas, ∀ x ∈ K₁.space ∩ F ⁻¹' e.source,
      ∃ (m : ℕ) (C : Fin m → Set E7) (G : Fin m → E7 →ᵃ[ℝ] E3),
        (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → E7 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
          C i = {y | ∀ j, l j y ≤ c j}) ∧ C i ⊆ K₁.space ∩ F ⁻¹' e.source ∧ EqOn (e ∘ F) (G i) (C i)) ∧
        (⋃ i, C i) ∈ 𝓝[K₁.space ∩ F ⁻¹' e.source] x := by
    rw [hK₁sp]
    exact hFpa
  have hFinvpa₁ : ∀ e ∈ a₁.atlas, ∀ y ∈ e.target,
      ∃ (m : ℕ) (C : Fin m → Set E3) (G : Fin m → E3 →ᵃ[ℝ] E7),
        (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
          C i = {z | ∀ j, l j z ≤ c j}) ∧ C i ⊆ e.target ∧
          EqOn (Function.invFunOn F K₁.space ∘ e.symm) (G i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[e.target] y := by
    rw [hK₁sp]
    exact hFinvpa
  obtain ⟨f, hfbij, hfcont, hfpa, hfclose⟩ :=
    hApprox M a₁ a₂ ha₁ ha₂ hChartM K₁ F γ₁ hK₁LF hFbij₁ hFcont₁ hFpa₁ hFinvpa₁
      (fun t ht => ⟨(hγ' (idx t)).1, (hγ' (idx t)).2.1, hK₁subM t ht⟩) hγ₁LF
  have hO₂_ex : ∀ i : ι, ∃ O : Set E7, IsOpen O ∧
      (F ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4)) ∩
        f ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4))) ∩ K₁.space = O ∩ K₁.space := by
    intro i
    obtain ⟨U₁, hU₁open, hU₁eq⟩ := continuousOn_iff'.mp hFcont₁
      (interior (γ₀ i '' stdSimplex ℝ (Fin 4))) isOpen_interior
    obtain ⟨U₂, hU₂open, hU₂eq⟩ := continuousOn_iff'.mp hfcont
      (interior (γ₀ i '' stdSimplex ℝ (Fin 4))) isOpen_interior
    refine ⟨U₁ ∩ U₂, hU₁open.inter hU₂open, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨hxF, hxf⟩, hxK⟩
      have h1 : x ∈ U₁ ∩ K₁.space := hU₁eq ▸ ⟨hxF, hxK⟩
      have h2 : x ∈ U₂ ∩ K₁.space := hU₂eq ▸ ⟨hxf, hxK⟩
      exact ⟨⟨h1.1, h2.1⟩, hxK⟩
    · rintro ⟨⟨hx1, hx2⟩, hxK⟩
      have h1 : x ∈ F ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4)) ∩ K₁.space := hU₁eq.symm ▸ ⟨hx1, hxK⟩
      have h2 : x ∈ f ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4)) ∩ K₁.space := hU₂eq.symm ▸ ⟨hx2, hxK⟩
      exact ⟨⟨h1.1, h2.1⟩, hxK⟩
  choose O₂ hO₂open hO₂eq using hO₂_ex
  have hK₁O₂ : K₁.space ⊆ ⋃ i, O₂ i := by
    intro x hx
    obtain ⟨t, -, hFx, hfx⟩ := hfclose x hx
    obtain ⟨y₀, hy₀⟩ := (hγ' (idx t)).2.2
    have hmem : x ∈ O₂ (i₀ y₀) ∩ K₁.space := hO₂eq (i₀ y₀) ▸ ⟨⟨hy₀ hFx, hy₀ hfx⟩, hx⟩
    exact mem_iUnion.mpr ⟨i₀ y₀, hmem.1⟩
  obtain ⟨K₂, hK₂sp, -, hK₂card, hK₂LF, hK₂sub⟩ := hSubdiv K₁ ι O₂ hK₁LF hK₁card hO₂open hK₁O₂
  have hK₂sp₀ : K₂.space = K₀.space := hK₂sp.trans hK₁sp
  have hparam : ∀ t : K₂.faces, ∃ A : (Fin (t.1.card - 1 + 1) → ℝ) →ᵃ[ℝ] E7,
      InjOn A (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) ∧
      A '' stdSimplex ℝ (Fin (t.1.card - 1 + 1)) = convexHull ℝ (t.1 : Set E7) ∧
      A '' {x ∈ stdSimplex ℝ (Fin (t.1.card - 1 + 1)) | ∃ i, x i = 0} =
        ⋃ s ∈ {s : Finset E7 | s ⊂ t.1 ∧ s.Nonempty}, convexHull ℝ (s : Set E7) :=
    fun t => exists_affine_simplex_param t.1 (K₂.nonempty_of_mem_faces t.2) (K₂.indep t.2)
  choose aff haff_inj haff_im haff_bd using hparam
  refine ⟨K₂.faces, fun t => t.1.card - 1, fun t => F ∘ aff t, fun t => f ∘ aff t, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hcard_le : t.1.card - 1 ≤ 3 := by have := hK₂card t.1 t.2; omega
    have hmapsK₂ : MapsTo (aff t) (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) K₂.space := by
      intro x hx
      refine K₂.convexHull_subset_space t.2 ?_
      rw [← haff_im t]
      exact ⟨x, hx, rfl⟩
    have hmapsK₁ : MapsTo (aff t) (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) K₁.space :=
      hK₂sp ▸ hmapsK₂
    have hFE₁ : ContinuousOn (F ∘ aff t) (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) ∧
        InjOn (F ∘ aff t) (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) ∧
        ∀ x ∈ stdSimplex ℝ (Fin (t.1.card - 1 + 1)),
          ∃ (m : ℕ) (C : Fin m → Set (Fin (t.1.card - 1 + 1) → ℝ))
            (G : Fin m → (Fin (t.1.card - 1 + 1) → ℝ) →ᵃ[ℝ] E3),
            (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → (Fin (t.1.card - 1 + 1) → ℝ) →ₗ[ℝ] ℝ)
              (c : Fin k → ℝ), C i = {y | ∀ j, l j y ≤ c j}) ∧
              C i ⊆ stdSimplex ℝ (Fin (t.1.card - 1 + 1)) ∧
              EqOn (a₁.chartAt ((F ∘ aff t) x) ∘ (F ∘ aff t)) (G i) (C i)) ∧
            (⋃ i, C i) ∈ 𝓝[stdSimplex ℝ (Fin (t.1.card - 1 + 1))] x := by
      refine ⟨hFcont₁.comp (continuous_affineMap (aff t)).continuousOn hmapsK₁,
        hFbij₁.injOn.comp (haff_inj t) hmapsK₁, fun x hx => ?_⟩
      let e := a₁.chartAt (F (aff t x))
      have hxe : aff t x ∈ K₁.space ∩ F ⁻¹' e.source := ⟨hmapsK₁ hx, a₁.mem_chart_source _⟩
      have hpa := hFpa₁ e (a₁.chart_mem_atlas _) (aff t x) hxe
      have hpre_nhds : F ⁻¹' e.source ∈ 𝓝[K₁.space] (aff t x) :=
        (hFcont₁ (aff t x) (hmapsK₁ hx)) (e.open_source.mem_nhds (a₁.mem_chart_source _))
      have hpa' : ∃ (m : ℕ) (D : Fin m → Set E7) (G : Fin m → E7 →ᵃ[ℝ] E3),
          (∀ j, (IsCompact (D j) ∧ ∃ (k : ℕ) (l : Fin k → E7 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
            D j = {y | ∀ r, l r y ≤ c r}) ∧ D j ⊆ K₁.space ∧ EqOn (e ∘ F) (G j) (D j)) ∧
          (⋃ j, D j) ∈ 𝓝[K₁.space] (aff t x) := by
        obtain ⟨m, D, G, hD, hDnhds⟩ := hpa
        refine ⟨m, D, G, fun j => ⟨(hD j).1, (hD j).2.1.trans inter_subset_left, (hD j).2.2⟩, ?_⟩
        rw [inter_comm, nhdsWithin_inter_of_mem hpre_nhds] at hDnhds
        exact hDnhds
      exact isPAAt_comp_affine_mapsTo (isHP_stdSimplex_fin _) (aff t) hmapsK₁ hpa'
    have hFE₂ : ContinuousOn (f ∘ aff t) (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) ∧
        InjOn (f ∘ aff t) (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) ∧
        ∀ x ∈ stdSimplex ℝ (Fin (t.1.card - 1 + 1)),
          ∃ (m : ℕ) (C : Fin m → Set (Fin (t.1.card - 1 + 1) → ℝ))
            (G : Fin m → (Fin (t.1.card - 1 + 1) → ℝ) →ᵃ[ℝ] E3),
            (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → (Fin (t.1.card - 1 + 1) → ℝ) →ₗ[ℝ] ℝ)
              (c : Fin k → ℝ), C i = {y | ∀ j, l j y ≤ c j}) ∧
              C i ⊆ stdSimplex ℝ (Fin (t.1.card - 1 + 1)) ∧
              EqOn (a₂.chartAt ((f ∘ aff t) x) ∘ (f ∘ aff t)) (G i) (C i)) ∧
            (⋃ i, C i) ∈ 𝓝[stdSimplex ℝ (Fin (t.1.card - 1 + 1))] x :=
      ⟨hfcont.comp (continuous_affineMap (aff t)).continuousOn hmapsK₁,
        hfbij.injOn.comp (haff_inj t) hmapsK₁, fun x hx =>
        isPAAt_comp_affine_mapsTo (isHP_stdSimplex_fin _) (aff t) hmapsK₁ (hfpa (aff t x) (hmapsK₁ hx))⟩
    have hstep_mem : ∀ s : Finset E7, s ⊂ t.1 → s.Nonempty →
        ∃ m : K₂.faces, m.1 = s ∧ m.1.card - 1 < t.1.card - 1 ∧
          (F ∘ aff m) '' stdSimplex ℝ (Fin (m.1.card - 1 + 1)) ⊆
            (F ∘ aff t) '' {x ∈ stdSimplex ℝ (Fin (t.1.card - 1 + 1)) | ∃ i, x i = 0} ∧
          (f ∘ aff m) '' stdSimplex ℝ (Fin (m.1.card - 1 + 1)) ⊆
            (f ∘ aff t) '' {x ∈ stdSimplex ℝ (Fin (t.1.card - 1 + 1)) | ∃ i, x i = 0} := by
      intro s hst hsne
      have hsK : s ∈ K₂.faces := K₂.down_closed t.2 hst.subset hsne
      refine ⟨⟨s, hsK⟩, rfl, ?_, ?_, ?_⟩
      · dsimp only
        have hlt := Finset.card_lt_card hst
        have hpos := Finset.card_pos.mpr hsne
        omega
      · rw [image_comp, image_comp, haff_im ⟨s, hsK⟩, haff_bd t]
        dsimp only
        exact image_mono (subset_biUnion_of_mem (u := fun s : Finset E7 => convexHull ℝ (s : Set E7))
          (show s ∈ {s : Finset E7 | s ⊂ t.1 ∧ s.Nonempty} from ⟨hst, hsne⟩))
      · rw [image_comp, image_comp, haff_im ⟨s, hsK⟩, haff_bd t]
        dsimp only
        exact image_mono (subset_biUnion_of_mem (u := fun s : Finset E7 => convexHull ℝ (s : Set E7))
          (show s ∈ {s : Finset E7 | s ⊂ t.1 ∧ s.Nonempty} from ⟨hst, hsne⟩))
    refine ⟨hcard_le, hFE₁, hFE₂, ?_, ?_⟩
    · dsimp only
      intro y hy
      rw [image_comp, haff_bd t] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨s, ⟨hst, hsne⟩, hzs⟩ := mem_iUnion₂.mp hz
      obtain ⟨m, rfl, hmlt, hmS, hmT⟩ := hstep_mem s hst hsne
      refine mem_iUnion₂.mpr ⟨m, ⟨hmlt, hmS, hmT⟩, ?_⟩
      rw [image_comp, haff_im m]
      exact ⟨z, hzs, rfl⟩
    · dsimp only
      intro y hy
      rw [image_comp, haff_bd t] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨s, ⟨hst, hsne⟩, hzs⟩ := mem_iUnion₂.mp hz
      obtain ⟨m, rfl, hmlt, hmS, hmT⟩ := hstep_mem s hst hsne
      refine mem_iUnion₂.mpr ⟨m, ⟨hmlt, hmS, hmT⟩, ?_⟩
      rw [image_comp, haff_im m]
      exact ⟨z, hzs, rfl⟩
  · intro k k' hne
    dsimp only
    have hinter : convexHull ℝ (k.1 : Set E7) ∩ convexHull ℝ (k'.1 : Set E7) ⊆
        (aff k '' {x ∈ stdSimplex ℝ (Fin (k.1.card - 1 + 1)) | ∃ i, x i = 0}) ∪
        (aff k' '' {x ∈ stdSimplex ℝ (Fin (k'.1.card - 1 + 1)) | ∃ i, x i = 0}) := by
      intro z hz
      have hzk : z ∈ convexHull ℝ ((k.1 ∩ k'.1 : Finset E7) : Set E7) := by
        rw [Finset.coe_inter]
        exact K₂.inter_subset_convexHull k.2 k'.2 hz
      rcases (k.1 ∩ k'.1).eq_empty_or_nonempty with hemp | hnon
      · rw [hemp, Finset.coe_empty, convexHull_empty] at hzk
        exact hzk.elim
      · by_cases hsub : k.1 ⊆ k'.1
        · have hss : k.1 ∩ k'.1 ⊂ k'.1 := lt_of_le_of_ne Finset.inter_subset_right fun heq =>
            hne (Subtype.ext (Finset.Subset.antisymm hsub (heq ▸ Finset.inter_subset_left)))
          rw [haff_bd k']
          exact Or.inr (mem_iUnion₂.mpr ⟨k.1 ∩ k'.1, ⟨hss, hnon⟩, hzk⟩)
        · have hss : k.1 ∩ k'.1 ⊂ k.1 := lt_of_le_of_ne Finset.inter_subset_left fun heq =>
            hsub (heq ▸ Finset.inter_subset_right)
          rw [haff_bd k]
          exact Or.inl (mem_iUnion₂.mpr ⟨k.1 ∩ k'.1, ⟨hss, hnon⟩, hzk⟩)
    have hcvK₁ : ∀ t : K₂.faces, convexHull ℝ (t.1 : Set E7) ⊆ K₁.space := fun t =>
      hK₂sp ▸ K₂.convexHull_subset_space t.2
    refine ⟨?_, ?_⟩
    · rw [image_comp, image_comp, image_comp, image_comp, haff_im k, haff_im k',
        ← hFbij₁.injOn.image_inter (hcvK₁ k) (hcvK₁ k'), ← image_union]
      exact image_mono hinter
    · rw [image_comp, image_comp, image_comp, image_comp, haff_im k, haff_im k',
        ← hfbij.injOn.image_inter (hcvK₁ k) (hcvK₁ k'), ← image_union]
      exact image_mono hinter
  · dsimp only
    let eqvK : K₂.space ≃ₜ M :=
      { toFun := fun x => hF ⟨x.1, hK₂sp₀ ▸ x.2⟩
        invFun := fun y => ⟨(hF.symm y).1, hK₂sp₀.symm ▸ (hF.symm y).2⟩
        left_inv := fun x => Subtype.ext (by
          change (hF.symm (hF ⟨x.1, hK₂sp₀ ▸ x.2⟩)).1 = x.1
          rw [hF.symm_apply_apply])
        right_inv := fun y => by
          change hF ⟨(hF.symm y).1, _⟩ = y
          exact hF.apply_symm_apply y
        continuous_toFun := hF.continuous.comp (continuous_subtype_val.subtype_mk _)
        continuous_invFun := (continuous_subtype_val.comp hF.symm.continuous).subtype_mk _ }
    have hpre : (fun t : K₂.faces => (F ∘ aff t) '' stdSimplex ℝ (Fin (t.1.card - 1 + 1))) =
        (fun t : K₂.faces => eqvK.symm ⁻¹' ((Subtype.val : K₂.space → E7) ⁻¹' convexHull ℝ (t.1 : Set E7))) := by
      funext t
      rw [image_comp, haff_im t]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show (hF.symm (F z)).1 ∈ convexHull ℝ (t.1 : Set E7)
        have hzK₀ : z ∈ K₀.space := hK₂sp₀ ▸ K₂.convexHull_subset_space t.2 hz
        have hEq : (hF.symm (F z)).1 = z := hFbij.injOn.leftInvOn_invFunOn hzK₀
        rwa [hEq]
      · intro hy
        refine ⟨(hF.symm y).1, hy, ?_⟩
        exact hFbij.surjOn.rightInvOn_invFunOn (mem_univ y)
    rw [hpre]
    exact hK₂LF.preimage_continuous eqvK.symm.continuous
  · dsimp only
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨z, hzK₀, rfl⟩ := hFbij.surjOn (mem_univ y)
    have hzK₂ : z ∈ K₂.space := hK₂sp₀.symm ▸ hzK₀
    obtain ⟨t, ht, hzt⟩ := K₂.mem_space_iff.mp hzK₂
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [image_comp, haff_im ⟨t, ht⟩]
    exact ⟨z, hzt, rfl⟩
  · intro t
    dsimp only
    obtain ⟨i, hi⟩ := hK₂sub t.1 t.2
    obtain ⟨w, hwt⟩ := K₂.nonempty_of_mem_faces t.2
    have hcvO : convexHull ℝ (t.1 : Set E7) ⊆ O₂ i := hi w hwt t.1 t.2 hwt
    refine ⟨i, union_subset ?_ ?_⟩
    · rw [image_comp, haff_im t]
      rintro _ ⟨z, hz, rfl⟩
      have hmem : z ∈ (F ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4)) ∩
          f ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4))) ∩ K₁.space :=
        hO₂eq i ▸ ⟨hcvO hz, hK₂sp ▸ K₂.convexHull_subset_space t.2 hz⟩
      exact interior_subset hmem.1.1
    · rw [image_comp, haff_im t]
      rintro _ ⟨z, hz, rfl⟩
      have hmem : z ∈ (F ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4)) ∩
          f ⁻¹' interior (γ₀ i '' stdSimplex ℝ (Fin 4))) ∩ K₁.space :=
        hO₂eq i ▸ ⟨hcvO hz, hK₂sp ▸ K₂.convexHull_subset_space t.2 hz⟩
      exact interior_subset hmem.1.2

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

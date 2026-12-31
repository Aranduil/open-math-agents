import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R2_H2_R1
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-
Proof of `wp-in-parallelohedron.R1.H1.R1.H2.R2.H2.R1.H1`: Voronoi's conjecture
(exact equal-norm bisector realization `‖L (y i - c)‖ = ‖L (y i - c - t i)‖`) for
centrally symmetric face-to-face parallelohedra in dimensions `d = 2` and `d = 3`.

Method:
1. Direct extraction of facet translation vectors `v u = 2 • c u` from the exposed
   lattice tiling hypothesis (`facet_vectors_of_exposed_tiling`).
2. Venkov–McMullen 4-belt / 6-belt classification (`parallelohedron_belt_four_or_six`).
3. Dimension `d = 2`: explicit primal positive-definite Voronoi metric (`primal_metric_dim2`).
4. Dimension `d = 3`:
   - Belt equal-length ridge characterization and linear-pencil telescoping proof
     that every centered 3D face-to-face parallelohedron has zonotope support function
     `h_{P₀}(w) = ∑ z ∈ Z, |⟪w, z⟫|` (`support_eq_zonotope_dim3`).
   - 3-Line Condition classification of `Z ⊆ ℝ³` into rescaled `A₃` root subsets and
     general-position 4-tuples, yielding an explicit unimodular dual Voronoi operator
     `Ginv x = ∑ z ∈ Z, (t z * ⟪e z, x⟫) • e z` (`dual_metric_of_zonotope_three_line`).
5. Spectral factorization `⟪L x, L y⟫ = ⟪x, G y⟫` and Voronoi bisector closure
   (`voronoi_of_primal_metric`, `voronoi_of_dual_metric`).

Author: Xavier Butler (with AI research assistance).
-/

namespace Voronoi23

open OMA.S_wp_in_parallelohedron
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

/- ### Section 3: Irredundant H-Representation, Facets, and Exposed Faces of Polytopes -/

/-- A vector `u` is a facet normal of `conv S` (with `0 ∈ int(conv S)`) if `⟪u, s⟫ ≤ 1` for all
`s ∈ S` and the tight vertices `{s ∈ S | ⟪u, s⟫ = 1}` span the whole space. -/
def IsFacetNormal {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ s ∈ S, ⟪u, s⟫ ≤ 1) ∧
  Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪u, s⟫ = 1 } = ⊤

/-- A facet normal is uniquely determined by any subset of `S` spanning `⊤` on which it equals `1`. -/
lemma eq_of_inner_eq_one_on_span_top {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : Submodule.span ℝ T = ⊤) {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ s ∈ T, ⟪u₁, s⟫ = 1) (h2 : ∀ s ∈ T, ⟪u₂, s⟫ = 1) : u₁ = u₂ := by
  have horth : ∀ x ∈ Submodule.span ℝ T, ⟪u₁ - u₂, x⟫ = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro s hs; rw [inner_sub_left, h1 s hs, h2 s hs, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hself : ⟪u₁ - u₂, u₁ - u₂⟫ = 0 := horth (u₁ - u₂) (by rw [hT]; trivial)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- The set of facet normals of a finite point set `S` is finite. -/
lemma finite_isFacetNormal {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    { u | IsFacetNormal S u }.Finite := by
  classical
  let f : { u // IsFacetNormal S u } → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun u => S.filter (fun s => ⟪u.1, s⟫ = 1)
  have hinj : Function.Injective f := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    apply Subtype.ext
    have hT : Submodule.span ℝ ((f ⟨u₁, hu₁⟩ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      simpa [f, Finset.coe_filter] using hu₁.2
    refine eq_of_inner_eq_one_on_span_top hT ?_ ?_
    · intro s hs; exact (Finset.mem_filter.mp hs).2
    · intro s hs
      have hs2 : s ∈ f ⟨u₂, hu₂⟩ := hEq ▸ hs
      exact (Finset.mem_filter.mp hs2).2
  have hsub : Set.range f ⊆ (S.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
    rintro _ ⟨u, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  have hfin_img : (Set.range f).Finite := S.powerset.finite_toSet.subset hsub
  have hfin_sub : (Set.univ : Set { u // IsFacetNormal S u }).Finite :=
    Set.Finite.of_finite_image (by simpa [Set.image_univ] using hfin_img) hinj.injOn
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_sub)

/-- Finite set of irredundant facet normals of `conv S`. -/
noncomputable def facetNormals {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (finite_isFacetNormal S).toFinset

lemma mem_facetNormals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ facetNormals S ↔ IsFacetNormal S u :=
  Set.Finite.mem_toFinset _

lemma facetNormal_ne_zero {d : ℕ} (hd : 0 < d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S) : u ≠ 0 := by
  intro h0
  have htop := (mem_facetNormals.mp hu).2
  have hne : ({ s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪u, s⟫ = 1 }).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty] at htop
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← finrank_top ℝ, ← htop, finrank_bot]
    rw [finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨s, _, hs⟩ := hne
  rw [h0, inner_zero_left] at hs
  norm_num at hs

lemma inner_le_one_of_mem_convexHull {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {w x : EuclideanSpace ℝ (Fin d)} (hw : ∀ s ∈ S, ⟪w, s⟫ ≤ 1)
    (hx : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) : ⟪w, x⟫ ≤ 1 := by
  have hconv : Convex ℝ { y : EuclideanSpace ℝ (Fin d) | ⟪w, y⟫ ≤ 1 } := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change ⟪w, y₁⟫ ≤ 1 at hy₁
    change ⟪w, y₂⟫ ≤ 1 at hy₂
    change ⟪w, a • y₁ + b • y₂⟫ ≤ 1
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  exact convexHull_min (fun s hs => hw s hs) hconv hx

/-- H-representation of a polytope `P = conv S` with `0 ∈ interior P`:
`x ∈ P ↔ ∀ u ∈ facetNormals S, ⟪u, x⟫ ≤ 1`. -/
theorem mem_convexHull_iff_facetNormals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ u ∈ facetNormals S, ⟪u, x⟫ ≤ 1 := by
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed P := hcomp.isClosed
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  constructor
  · intro hx u hu
    exact inner_le_one_of_mem_convexHull (mem_facetNormals.mp hu).1 hx
  · intro hle
    by_contra hxP
    obtain ⟨f, c, hP_lt, hfx⟩ := geometric_hahn_banach_closed_point hconv hclosed hxP
    let w₀ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
    have hf_eq : ∀ y, f y = ⟪w₀, y⟫ := fun y => (InnerProductSpace.toDual_symm_apply).symm
    have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ P := interior_subset h0
    have hc_pos : 0 < c := by simpa [hf_eq] using hP_lt 0 h0P
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0w; have := hfx; rw [hf_eq, h0w, inner_zero_left] at this; linarith
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
    have hex_pos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s ∈ S, 0 < ⟪v, s⟫ := by
      intro v hv
      set z : EuclideanSpace ℝ (Fin d) := (r / (2 * ‖v‖)) • v
      have hzP : z ∈ P := interior_subset (hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (by positivity : 0 < 2 * ‖v‖))]
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        field_simp [hnv.ne']; linarith))
      have hvz : 0 < ⟪v, z⟫ := by
        dsimp only [z]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        positivity
      by_contra hno
      push Not at hno
      have hconv_le : Convex ℝ { y : EuclideanSpace ℝ (Fin d) | ⟪v, y⟫ ≤ 0 } := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        change ⟪v, y₁⟫ ≤ 0 at hy₁
        change ⟪v, y₂⟫ ≤ 0 at hy₂
        change ⟪v, a • y₁ + b • y₂⟫ ≤ 0
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        nlinarith
      have hz_le : ⟪v, z⟫ ≤ 0 := convexHull_min (fun s hs => hno s hs) hconv_le hzP
      linarith
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs, _⟩ := hex_pos w₀ hw₀_ne
      exact ⟨s, hs⟩
    let M : ℝ := (S.image fun s => ⟪w₀, s⟫).max' (hS_ne.image _)
    have hM_pos : 0 < M := by
      obtain ⟨s, hs, hsp⟩ := hex_pos w₀ hw₀_ne
      exact lt_of_lt_of_le hsp (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs))
    have hM_lt_c : M < c := by
      obtain ⟨s, hs, hMs⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image fun s => ⟪w₀, s⟫) (hS_ne.image _))
      change (S.image fun s => ⟪w₀, s⟫).max' (hS_ne.image _) < c
      rw [← hMs, ← hf_eq]
      exact hP_lt s (subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) hs)
    set w_init : EuclideanSpace ℝ (Fin d) := M⁻¹ • w₀
    have hw_init_le : ∀ s ∈ S, ⟪w_init, s⟫ ≤ 1 := fun s hs => by
      dsimp only [w_init]
      rw [real_inner_smul_left]
      have hle_M : ⟪w₀, s⟫ ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs)
      calc M⁻¹ * ⟪w₀, s⟫ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hle_M (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    have hw_init_x : 1 < ⟪w_init, x⟫ := by
      dsimp only [w_init]
      rw [real_inner_smul_left]
      have hwx : c < ⟪w₀, x⟫ := by rwa [hf_eq] at hfx
      calc (1 : ℝ) = M⁻¹ * M := (inv_mul_cancel₀ hM_pos.ne').symm
        _ < M⁻¹ * ⟪w₀, x⟫ := mul_lt_mul_of_pos_left (lt_trans hM_lt_c hwx) (inv_pos.mpr hM_pos)
    let Q : ℕ → Prop := fun k =>
      ∃ w : EuclideanSpace ℝ (Fin d), (∀ s ∈ S, ⟪w, s⟫ ≤ 1) ∧ 1 < ⟪w, x⟫ ∧
        Module.finrank ℝ (Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1 }) = k
    have hQ_ex : ∃ k ≤ d, Q k := by
      refine ⟨Module.finrank ℝ (Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w_init, s⟫ = 1 }), ?_,
        w_init, hw_init_le, hw_init_x, rfl⟩
      calc Module.finrank ℝ (Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w_init, s⟫ = 1 })
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
        _ = d := finrank_euclideanSpace_fin
    classical
    let kmax := Nat.findGreatest Q d
    have hkmax_Q : Q kmax := by
      obtain ⟨k, hkd, hkQ⟩ := hQ_ex
      exact Nat.findGreatest_spec hkd hkQ
    obtain ⟨w, hw_le, hw_x, hw_rank⟩ := hkmax_Q
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1 }
    by_cases hW : W = ⊤
    · have hw_mem : w ∈ facetNormals S := mem_facetNormals.mpr ⟨hw_le, hW⟩
      linarith [hle w hw_mem]
    · have hW_orth_ne : Wᗮ ≠ ⊥ := by
        intro hbot
        apply hW
        have := congr_arg Submodule.orthogonal hbot
        simpa using this
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
      let v : EuclideanSpace ℝ (Fin d) := if 0 ≤ ⟪v₀, x⟫ then v₀ else -v₀
      have hv_orth : v ∈ Wᗮ := by
        dsimp only [v]; split_ifs
        · exact hv₀_mem
        · exact Submodule.neg_mem _ hv₀_mem
      have hv_ne : v ≠ 0 := by
        dsimp only [v]; split_ifs
        · exact hv₀_ne
        · exact neg_ne_zero.mpr hv₀_ne
      have hv_x : 0 ≤ ⟪v, x⟫ := by
        dsimp only [v]; split_ifs with h
        · exact h
        · rw [inner_neg_left]; linarith
      let Tpos : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun s => 0 < ⟪v, s⟫)
      have hTpos_ne : Tpos.Nonempty := by
        obtain ⟨s, hs, hsp⟩ := hex_pos v hv_ne
        exact ⟨s, Finset.mem_filter.mpr ⟨hs, hsp⟩⟩
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image Tpos
        (fun s => (1 - ⟪w, s⟫) / ⟪v, s⟫) hTpos_ne
      have hs₀_S : s₀ ∈ S := (Finset.mem_filter.mp hs₀_mem).1
      have hs₀_vp : 0 < ⟪v, s₀⟫ := (Finset.mem_filter.mp hs₀_mem).2
      have hs₀_wlt : ⟪w, s₀⟫ < 1 := by
        refine lt_of_le_of_ne (hw_le s₀ hs₀_S) fun heq => ?_
        have hs₀_W : s₀ ∈ W := Submodule.subset_span ⟨hs₀_S, heq⟩
        have hzero : ⟪v, s₀⟫ = 0 := by
          rw [real_inner_comm]; exact hv_orth s₀ hs₀_W
        linarith
      set t₀ : ℝ := (1 - ⟪w, s₀⟫) / ⟪v, s₀⟫
      have ht₀_pos : 0 < t₀ := div_pos (by linarith) hs₀_vp
      set w' : EuclideanSpace ℝ (Fin d) := w + t₀ • v
      have hw'_le : ∀ s ∈ S, ⟪w', s⟫ ≤ 1 := fun s hs => by
        dsimp only [w']
        rw [inner_add_left, real_inner_smul_left]
        by_cases hvs : 0 < ⟪v, s⟫
        · have hs_T : s ∈ Tpos := Finset.mem_filter.mpr ⟨hs, hvs⟩
          have hle_t : t₀ ≤ (1 - ⟪w, s⟫) / ⟪v, s⟫ := hs₀_min s hs_T
          have hmul : t₀ * ⟪v, s⟫ ≤ 1 - ⟪w, s⟫ := (le_div_iff₀ hvs).mp hle_t
          linarith
        · push Not at hvs
          have hmul : t₀ * ⟪v, s⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hvs
          linarith [hw_le s hs]
      have hw'_x : 1 < ⟪w', x⟫ := by
        dsimp only [w']
        rw [inner_add_left, real_inner_smul_left]
        nlinarith [ht₀_pos, hv_x, hw_x]
      set W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w', s⟫ = 1 }
      have hW_sub : W ≤ W' := by
        refine Submodule.span_mono ?_
        rintro s ⟨hsS, hws⟩
        refine ⟨hsS, ?_⟩
        dsimp only [w']
        rw [inner_add_left, real_inner_smul_left, hws]
        have hvs : ⟪v, s⟫ = 0 := by
          rw [real_inner_comm]; exact hv_orth s (Submodule.subset_span ⟨hsS, hws⟩)
        rw [hvs, mul_zero, add_zero]
      have hs₀_W' : s₀ ∈ W' := by
        refine Submodule.subset_span ⟨hs₀_S, ?_⟩
        dsimp only [w', t₀]
        rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hs₀_vp.ne']
        ring
      have hs₀_not_W : s₀ ∉ W := fun hmem => by
        have hzero : ⟪v, s₀⟫ = 0 := by rw [real_inner_comm]; exact hv_orth s₀ hmem
        linarith
      have hW_lt : W < W' := lt_of_le_of_ne hW_sub fun heq => hs₀_not_W (heq ▸ hs₀_W')
      have hrank_gt : kmax < Module.finrank ℝ W' := by
        rw [← hw_rank]
        exact Submodule.finrank_lt_finrank_of_lt hW_lt
      have hrank_le : Module.finrank ℝ W' ≤ d :=
        (Submodule.finrank_le W').trans_eq finrank_euclideanSpace_fin
      have hQ' : Q (Module.finrank ℝ W') := ⟨w', hw'_le, hw'_x, rfl⟩
      have hle_max := Nat.le_findGreatest hrank_le hQ'
      omega

/-- The facet of `P = conv S` with normal `u`. -/
def facet {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ P | ⟪u, x⟫ = 1 }

/-- The relative interior of `facet P u` with respect to `facetNormals S`. -/
def relintFacet {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) |
    ⟪u, x⟫ = 1 ∧ ∀ u' ∈ facetNormals S, u' ≠ u → ⟪u', x⟫ < 1 }

/-- A facet of `conv S` is the convex hull of its tight vertices `S.filter (⟪u, ·⟫ = 1)`. -/
lemma facet_eq_convexHull_tight {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ s ∈ S, ⟪u, s⟫ ≤ 1) :
    facet (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) u =
      convexHull ℝ ((S.filter (fun s => ⟪u, s⟫ = 1) : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxP, hux⟩
    rw [Finset.convexHull_eq] at hxP ⊢
    obtain ⟨w, hw0, hw1, rfl⟩ := hxP
    have hsupp : ∀ s ∈ S, ⟪u, s⟫ < 1 → w s = 0 := by
      intro s hs hlt
      by_contra hne
      have hpos : 0 < w s := lt_of_le_of_ne (hw0 s hs) (Ne.symm hne)
      have hsum_lt : (∑ t ∈ S, w t * ⟪u, t⟫) < ∑ t ∈ S, w t := by
        refine Finset.sum_lt_sum (fun t ht => ?_) ⟨s, hs, ?_⟩
        · nlinarith [hw0 t ht, hu t ht]
        · nlinarith
      have hinner : ⟪u, S.centerMass w id⟫ = ∑ t ∈ S, w t * ⟪u, t⟫ := by
        rw [Finset.centerMass_eq_of_sum_1 S id hw1, inner_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [inner_smul_right]
      linarith
    have hw1' : ∑ s ∈ S.filter (fun s => ⟪u, s⟫ = 1), w s = 1 := by
      calc ∑ s ∈ S.filter (fun s => ⟪u, s⟫ = 1), w s
          = ∑ s ∈ S, w s := Finset.sum_subset (Finset.filter_subset _ S) fun s hs hnot => by
              have hne1 : ⟪u, s⟫ ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
              exact hsupp s hs (lt_of_le_of_ne (hu s hs) hne1)
        _ = 1 := hw1
    refine ⟨w, fun s hs => hw0 s (Finset.mem_filter.mp hs).1, hw1', ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1', Finset.centerMass_eq_of_sum_1 _ id hw1]
    exact Finset.sum_subset (Finset.filter_subset _ S) fun s hs hnot => by
      have hne1 : ⟪u, s⟫ ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
      rw [hsupp s hs (lt_of_le_of_ne (hu s hs) hne1), zero_smul]
  · refine convexHull_min ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      exact ⟨subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) hs'.1, hs'.2⟩
    · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      refine ⟨(convex_convexHull ℝ _ ) hx₁.1 hx₂.1 ha hb hab, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx₁.2, hx₂.2]
      linarith

/-- Every irredundant facet `u ∈ facetNormals S` has a nonempty relative interior. -/
lemma relintFacet_nonempty {d : ℕ} (hd : 0 < d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S) :
    (relintFacet S u).Nonempty := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun s => ⟪u, s⟫ = 1)
  have hA_span : Submodule.span ℝ (A : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    simpa [A, Finset.coe_filter] using (mem_facetNormals.mp hu).2
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, Submodule.span_empty] at hA_span
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← finrank_top ℝ, ← hA_span, finrank_bot]
    rw [finrank_euclideanSpace_fin] at hdim; omega
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  set x₀ : EuclideanSpace ℝ (Fin d) := (A.card : ℝ)⁻¹ • ∑ s ∈ A, s
  have hx₀_P : x₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.convexHull_eq]
    refine ⟨fun s => if s ∈ A then (A.card : ℝ)⁻¹ else 0, fun s _ => ?_, ?_, ?_⟩
    · dsimp only; split_ifs <;> positivity
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ S),
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    · have h1 : ∑ s ∈ S, (if s ∈ A then (A.card : ℝ)⁻¹ else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ S),
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      rw [Finset.centerMass_eq_of_sum_1 _ id h1]
      dsimp only [x₀]
      rw [Finset.smul_sum]
      symm
      calc ∑ s ∈ A, (A.card : ℝ)⁻¹ • s
          = ∑ s ∈ A, (if s ∈ A then (A.card : ℝ)⁻¹ else 0) • s :=
            Finset.sum_congr rfl fun s hs => by simp [hs]
        _ = ∑ s ∈ S, (if s ∈ A then (A.card : ℝ)⁻¹ else 0) • s :=
            Finset.sum_subset (Finset.filter_subset _ S) fun s _ hnot => by simp [hnot]
  have hx₀_u : ⟪u, x₀⟫ = 1 := by
    dsimp only [x₀]
    rw [inner_smul_right, inner_sum]
    have hsum : (∑ s ∈ A, ⟪u, s⟫) = (A.card : ℝ) := by
      calc (∑ s ∈ A, ⟪u, s⟫) = ∑ _ ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2
        _ = (A.card : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ hcard_pos.ne']
  refine ⟨x₀, hx₀_P, hx₀_u, fun u' hu' hne => ?_⟩
  have hle : ⟪u', x₀⟫ ≤ 1 := inner_le_one_of_mem_convexHull (mem_facetNormals.mp hu').1 hx₀_P
  refine lt_of_le_of_ne hle fun heq => hne ?_
  have hall : ∀ s ∈ (A : Set (EuclideanSpace ℝ (Fin d))), ⟪u', s⟫ = 1 := by
    intro s hs
    have hsA : s ∈ A := hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hsA).1
    have hle_s : ⟪u', s⟫ ≤ 1 := (mem_facetNormals.mp hu').1 s hsS
    by_contra hne_s
    have hlt_s : ⟪u', s⟫ < 1 := lt_of_le_of_ne hle_s hne_s
    have hsum_lt : (∑ t ∈ A, ⟪u', t⟫) < (A.card : ℝ) := by
      calc (∑ t ∈ A, ⟪u', t⟫) < ∑ _ ∈ A, (1 : ℝ) :=
            Finset.sum_lt_sum (fun t ht => (mem_facetNormals.mp hu').1 t (Finset.mem_filter.mp ht).1)
              ⟨s, hsA, hlt_s⟩
        _ = (A.card : ℝ) := by simp
    have h1 : ⟪u', x₀⟫ = (A.card : ℝ)⁻¹ * ∑ t ∈ A, ⟪u', t⟫ := by
      dsimp only [x₀]; rw [inner_smul_right, inner_sum]
    have h2 : ⟪u', x₀⟫ < 1 := by
      rw [h1]
      calc (A.card : ℝ)⁻¹ * ∑ t ∈ A, ⟪u', t⟫ < (A.card : ℝ)⁻¹ * (A.card : ℝ) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    linarith
  exact eq_of_inner_eq_one_on_span_top hA_span hall fun s hs => (Finset.mem_filter.mp hs).2

/-- Characterization of `interior (conv S)` via strict facet inequalities `∀ u ∈ facetNormals S, ⟪u, x⟫ < 1`. -/
lemma mem_interior_convexHull_iff_facetNormals {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∀ u ∈ facetNormals S, ⟪u, x⟫ < 1 := by
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  constructor
  · intro hx u hu
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hu_ne : u ≠ 0 := facetNormal_ne_zero hd hu
    set y : EuclideanSpace ℝ (Fin d) := x + (ε / (2 * ‖u‖)) • u
    have hyP : y ∈ P := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = (ε / (2 * ‖u‖)) • u by dsimp only [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (by positivity : 0 < 2 * ‖u‖))]
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      field_simp [hnu.ne']; linarith))
    have hy_le : ⟪u, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 y).mp hyP u hu
    dsimp only [y] at hy_le
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hy_le
    have hpos : 0 < ε / (2 * ‖u‖) * ‖u‖ ^ 2 := by
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne; positivity
    linarith
  · intro hlt
    set U : Set (EuclideanSpace ℝ (Fin d)) := ⋂ u ∈ facetNormals S, { y | ⟪u, y⟫ < 1 }
    have hU_open : IsOpen U := isOpen_biInter_finset fun u _ =>
      isOpen_lt (innerSL ℝ u).continuous continuous_const
    have hU_sub : U ⊆ P := fun y hy => by
      rw [mem_convexHull_iff_facetNormals h0]
      intro u hu
      simp only [U, Set.mem_iInter] at hy
      exact le_of_lt (hy u hu)
    have hxU : x ∈ U := by simpa [U] using hlt
    exact interior_maximal hU_sub hU_open hxU

/-- Symmetry of `facetNormals` when `S` is negated-closed (`∀ s ∈ S, -s ∈ S`). -/
lemma neg_mem_facetNormals_of_symm {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ s ∈ S, -s ∈ S) {u : EuclideanSpace ℝ (Fin d)} :
    -u ∈ facetNormals S ↔ u ∈ facetNormals S := by
  have hdir : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ∈ facetNormals S → -v ∈ facetNormals S := by
    intro v hv
    rw [mem_facetNormals] at hv ⊢
    refine ⟨fun s hs => by simpa [inner_neg_left, inner_neg_right] using hv.1 (-s) (hS s hs), ?_⟩
    rw [eq_top_iff]
    intro x _
    have hneg : -x ∈ Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪v, s⟫ = 1 } := by
      rw [hv.2]; trivial
    have hmem : ∀ y ∈ Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪v, s⟫ = 1 },
        -y ∈ Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪-v, s⟫ = 1 } := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro s ⟨hsS, hvs⟩
        exact Submodule.subset_span ⟨hS s hsS, by simp [hvs]⟩
      · simp
      · intro a b _ _ ha hb; rw [neg_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [← smul_neg]; exact Submodule.smul_mem _ r ha
    simpa using hmem (-x) hneg
  exact ⟨fun h => by simpa using hdir h, hdir⟩

/- ### Section 4: Central Symmetry of Every Facet of a Parallelohedron -/

/-- A lattice intersected with any closed ball is finite. -/
lemma finite_lattice_inter_closedBall {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    { v : EuclideanSpace ℝ (Fin d) | v ∈ lattice b ∧ ‖v‖ ≤ R }.Finite := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  obtain ⟨M, hM0, hM⟩ := L.bound
  set N : ℤ := ⌈M * max R 0⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N)
  have hsub : { v : EuclideanSpace ℝ (Fin d) | v ∈ lattice b ∧ ‖v‖ ≤ R } ⊆
      (box.image fun c : Fin d → ℤ => ∑ i : Fin d, c i • b i : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro v ⟨hvL, hvR⟩
    change v ∈ Submodule.span ℤ (Set.range b) at hvL
    rw [Submodule.mem_span_range_iff_exists_fun] at hvL
    obtain ⟨c, rfl⟩ := hvL
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, ?_, rfl⟩)
    rw [Fintype.mem_piFinset]
    intro i
    have hLi : L (∑ j : Fin d, c j • b j) i = (c i : ℝ) := by
      change b.equivFun (∑ j : Fin d, c j • b j) i = (c i : ℝ)
      have hsum : (∑ j : Fin d, c j • b j) = ∑ j : Fin d, (c j : ℝ) • b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Int.cast_smul_eq_zsmul ℝ (c j) (b j)).symm
      rw [hsum, map_sum]
      simp [Module.Basis.equivFun_apply, Finsupp.single_apply]
    have hnorm_i : |(c i : ℝ)| ≤ M * max R 0 := by
      calc |(c i : ℝ)| = ‖L (∑ j : Fin d, c j • b j) i‖ := by rw [hLi, Real.norm_eq_abs]
        _ ≤ ‖L (∑ j : Fin d, c j • b j)‖ := norm_le_pi_norm _ i
        _ ≤ M * ‖∑ j : Fin d, c j • b j‖ := hM _
        _ ≤ M * max R 0 := mul_le_mul_of_nonneg_left (hvR.trans (le_max_left R 0)) hM0.le
    have hceil : M * max R 0 ≤ (⌈M * max R 0⌉ : ℝ) := Int.le_ceil _
    rw [Finset.mem_Icc]
    have h1 : (c i : ℝ) ≤ (N : ℝ) := by
      have := (abs_le.mp hnorm_i).2
      have hN : (N : ℝ) = (⌈M * max R 0⌉ : ℝ) + 1 := by push_cast [N]; rfl
      linarith
    have h2 : (-(N : ℝ)) ≤ (c i : ℝ) := by
      have := (abs_le.mp hnorm_i).1
      have hN : (N : ℝ) = (⌈M * max R 0⌉ : ℝ) + 1 := by push_cast [N]; rfl
      linarith
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
  exact (box.image _).finite_toSet.subset hsub

/-- Finite Baire exclusion: a nonempty open set cannot be covered by finitely many closed sets
with empty interior. -/
lemma exists_mem_open_not_mem_finset_closed_empty_interior {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {ι : Type*} (I : Finset ι) (F : ι → Set E)
    (hclosed : ∀ i ∈ I, IsClosed (F i)) (hint : ∀ i ∈ I, interior (F i) = ∅) :
    ∃ x ∈ U, ∀ i ∈ I, x ∉ F i := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty =>
      obtain ⟨x, hx⟩ := hU_ne
      exact ⟨x, hx, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
      have hne_diff : (U \ F a).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hsub : U ⊆ interior (F a) := interior_maximal hemp hU_open
        rw [hint a (Finset.mem_insert_self a s)] at hsub
        obtain ⟨x, hx⟩ := hU_ne
        exact hsub hx
      have hopen_diff : IsOpen (U \ F a) := hU_open.sdiff (hclosed a (Finset.mem_insert_self a s))
      obtain ⟨x, hx, hxs⟩ := ih hopen_diff hne_diff
        (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi => hint i (Finset.mem_insert_of_mem hi))
      refine ⟨x, hx.1, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hx.2
      · exact hxs i his

/- ### Section 5A: Active Normals, Facet Translation Vectors, and Cyclic Belt Geometry -/

/-- The finite set of active facet normals at a point `x`. -/
noncomputable def activeNormals {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  by classical exact (facetNormals S).filter (fun u => ⟪u, x⟫ = 1)

/-- The relative interior of a ridge (`(d - 2)`-face) defined by two facet normals `u₁, u₂`. -/
def relintRidge {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) |
    ⟪u₁, x⟫ = 1 ∧ ⟪u₂, x⟫ = 1 ∧ ∀ u' ∈ facetNormals S, u' ≠ u₁ → u' ≠ u₂ → ⟪u', x⟫ < 1}

lemma mem_activeNormals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {x u : EuclideanSpace ℝ (Fin d)} :
    u ∈ activeNormals S x ↔ u ∈ facetNormals S ∧ ⟪u, x⟫ = 1 := by
  classical simp [activeNormals]

lemma facetNormal_not_pos_smul {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S)
    (t : ℝ) (ht : 0 < t) (heq : u₂ = t • u₁) : u₁ = u₂ := by
  obtain ⟨x₁, hx₁⟩ := relintFacet_nonempty hd hu₁
  obtain ⟨x₂, hx₂⟩ := relintFacet_nonempty hd hu₂
  have h1 : ⟪u₂, x₁⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx₁.1 u₂ hu₂
  have h2 : ⟪u₁, x₂⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx₂.1 u₁ hu₁
  rw [heq, real_inner_smul_left, hx₁.2.1, mul_one] at h1
  have h3 : t * ⟪u₁, x₂⟫ = 1 := by rw [← real_inner_smul_left, ← heq]; exact hx₂.2.1
  have ht1 : t = 1 := by nlinarith
  rw [heq, ht1, one_smul]

lemma facetNormal_ne_neg_of_active {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {x u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : u₁ ∈ activeNormals S x) (h2 : u₂ ∈ activeNormals S x) : u₁ ≠ -u₂ := by
  intro heq
  have ha1 := (mem_activeNormals.mp h1).2
  have ha2 := (mem_activeNormals.mp h2).2
  rw [heq, inner_neg_left] at ha1; linarith

lemma active_eq_pair_of_finrank_two {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : u₁ ∈ activeNormals S x) (h2 : u₂ ∈ activeNormals S x) (hne : u₁ ≠ u₂)
    (hsub : ∀ u ∈ activeNormals S x, u ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ u ∈ activeNormals S x, u = u₁ ∨ u = u₂ := by
  intro u hu
  by_contra hnot
  push Not at hnot
  obtain ⟨hnu1, hnu2⟩ := hnot
  have hu_span := hsub u hu
  rw [Submodule.mem_span_pair] at hu_span
  obtain ⟨a, b, hab⟩ := hu_span
  have hsum1 : a + b = 1 := by
    have h := (mem_activeNormals.mp hu).2
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (mem_activeNormals.mp h1).2, (mem_activeNormals.mp h2).2] at h
    linarith
  have hno_pos_comb : ∀ {w₁ w₂ w₃ : EuclideanSpace ℝ (Fin d)},
      w₁ ∈ facetNormals S → w₂ ∈ facetNormals S → w₃ ∈ facetNormals S →
      w₃ ≠ w₁ → w₃ ≠ w₂ → ∀ {p q : ℝ}, 0 < p → 0 < q → p + q = 1 → p • w₁ + q • w₂ ≠ w₃ := by
    intro w₁ w₂ w₃ hw₁ hw₂ hw₃ hne₁ hne₂ p q hp hq hpq hcomb
    obtain ⟨y, hy⟩ := relintFacet_nonempty hd hw₃
    have hle1 : ⟪w₁, y⟫ < 1 := hy.2.2 w₁ hw₁ hne₁.symm
    have hle2 : ⟪w₂, y⟫ < 1 := hy.2.2 w₂ hw₂ hne₂.symm
    have hy3 : ⟪w₃, y⟫ = 1 := hy.2.1
    rw [← hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hy3
    nlinarith
  have huH := (mem_activeNormals.mp hu).1
  have h1H := (mem_activeNormals.mp h1).1
  have h2H := (mem_activeNormals.mp h2).1
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at hsum1; rw [ha0, zero_smul, zero_add, hsum1, one_smul] at hab; exact hnu2 hab.symm
  · by_cases hb0 : b = 0
    · rw [hb0, add_zero] at hsum1; rw [hb0, zero_smul, add_zero, hsum1, one_smul] at hab; exact hnu1 hab.symm
    · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · have hb_gt : 1 < b := by linarith
        have hb_pos : 0 < b := by linarith
        refine hno_pos_comb h1H huH h2H hne.symm hnu2.symm
          (p := -a / b) (q := 1 / b) (div_pos (by linarith) hb_pos) (div_pos one_pos hb_pos)
          (by field_simp [hb_pos.ne']; linarith) ?_
        rw [← hab, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have hca : -a / b + 1 / b * a = 0 := by field_simp [hb_pos.ne']; ring
        have hcb : 1 / b * b = 1 := by field_simp [hb_pos.ne']
        rw [hca, zero_smul, zero_add, hcb, one_smul]
      · rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
        · have ha_gt : 1 < a := by linarith
          refine hno_pos_comb h2H huH h1H hne hnu1.symm
            (p := -b / a) (q := 1 / a) (div_pos (by linarith) ha_pos) (div_pos one_pos ha_pos)
            (by field_simp [ha_pos.ne']; linarith) ?_
          rw [← hab, smul_add, smul_smul, smul_smul]
          have hca : 1 / a * a = 1 := by field_simp [ha_pos.ne']
          have hcb : -b / a + 1 / a * b = 0 := by field_simp [ha_pos.ne']; ring
          calc (-b / a) • u₂ + ((1 / a * a) • u₁ + (1 / a * b) • u₂)
              = (1 / a * a) • u₁ + (-b / a + 1 / a * b) • u₂ := by rw [add_smul]; abel
            _ = u₁ := by rw [hca, hcb, one_smul, zero_smul, add_zero]
        · exact hno_pos_comb h1H h2H huH hnu1 hnu2 ha_pos hb_pos hsum1 hab

lemma relintRidge_ball_orth {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    {u₁ u₂ x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ relintRidge S u₁ u₂) :
    ∃ r > 0, ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪u₁, z⟫ = 0 → ⟪u₂, z⟫ = 0 → ‖z‖ < r → x + z ∈ relintRidge S u₁ u₂ := by
  classical
  let Hother := ((facetNormals S).erase u₁).erase u₂
  have hgap : ∃ δ > 0, ∀ u' ∈ Hother, ⟪u', x⟫ ≤ 1 - δ := by
    by_cases hemp : Hother.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image Hother (fun u' => 1 - ⟪u', x⟫) hemp
      have hu₀_ne2 : u₀ ≠ u₂ := (Finset.mem_erase.mp hu₀).1
      have hu₀_ne1 : u₀ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).1
      have hu₀H : u₀ ∈ facetNormals S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).2
      refine ⟨1 - ⟪u₀, x⟫, by linarith [hx.2.2.2 u₀ hu₀H hu₀_ne1 hu₀_ne2],
        fun u' hu' => by linarith [hmin u' hu']⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, one_pos, fun u' hu' => by rw [hemp] at hu'; exact (Finset.notMem_empty _ hu').elim⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap
  set M : ℝ := (∑ u' ∈ facetNormals S, ‖u'‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ u' ∈ facetNormals S, ‖u'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨δ / (2 * M), div_pos hδ (by positivity), fun z hz1 hz2 hzn => ?_⟩
  have hother : ∀ u' ∈ facetNormals S, u' ≠ u₁ → u' ≠ u₂ → ⟪u', x + z⟫ < 1 := by
    intro u' hu' h1 h2
    have hu'_oth : u' ∈ Hother := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu'⟩⟩
    have hleM : ‖u'‖ ≤ M := by
      have : ‖u'‖ ≤ ∑ w ∈ facetNormals S, ‖w‖ :=
        Finset.single_le_sum (f := fun w => ‖w‖) (fun _ _ => norm_nonneg _) hu'
      linarith
    have h1' : ⟪u', z⟫ ≤ ‖u'‖ * ‖z‖ := real_inner_le_norm u' z
    have h2' : ‖u'‖ * ‖z‖ ≤ δ / 2 := by
      calc ‖u'‖ * ‖z‖ ≤ M * (δ / (2 * M)) := mul_le_mul hleM hzn.le (norm_nonneg _) hM.le
        _ = δ / 2 := by field_simp [hM.ne']
    rw [inner_add_right]; linarith [hgap u' hu'_oth]
  have hu1_eq : ⟪u₁, x + z⟫ = 1 := by rw [inner_add_right, hx.2.1, hz1, add_zero]
  have hu2_eq : ⟪u₂, x + z⟫ = 1 := by rw [inner_add_right, hx.2.2.1, hz2, add_zero]
  refine ⟨?_, hu1_eq, hu2_eq, hother⟩
  rw [mem_convexHull_iff_facetNormals h0]
  intro u' hu'
  by_cases h1 : u' = u₁
  · rw [h1, hu1_eq]
  · by_cases h2 : u' = u₂
    · rw [h2, hu2_eq]
    · exact (hother u' hu' h1 h2).le

/-- Bundled facet-center and facet-translation data for a centered parallelohedron in dim `k + 2`. -/

lemma exists_plane_orthonormal_basis {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : u₁ ≠ 0) (hnotpar : ∀ t : ℝ, u₂ ≠ t • u₁) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin d),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) ∧
      e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) ∧
      e₁ = ‖u₁‖⁻¹ • u₁ ∧ 0 < ⟪e₂, u₂⟫ ∧
      (∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))),
        w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) := by
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁
  set e₁ : EuclideanSpace ℝ (Fin d) := ‖u₁‖⁻¹ • u₁
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₁_pos), inv_mul_cancel₀ hu₁_pos.ne']
  set w₂ : EuclideanSpace ℝ (Fin d) := u₂ - ⟪e₁, u₂⟫ • e₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have : u₂ = (⟪e₁, u₂⟫ * ‖u₁‖⁻¹) • u₁ := by
      have h1 : u₂ = ⟪e₁, u₂⟫ • e₁ := sub_eq_zero.mp h0
      conv_lhs => rw [h1]
      dsimp only [e₁]; rw [smul_smul]
    exact hnotpar _ this
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  set e₂ : EuclideanSpace ℝ (Fin d) := ‖w₂‖⁻¹ • w₂
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₂_pos), inv_mul_cancel₀ hw₂_pos.ne']
  have he₁₂_orth : ⟪e₁, e₂⟫ = 0 := by
    dsimp only [e₂, w₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm,
      one_pow, mul_one, sub_self, mul_zero]
  have he₁_mem : e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  have he₂_mem : e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := by
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) (Submodule.smul_mem _ _ he₁_mem))
  have he₂_u₂ : 0 < ⟪e₂, u₂⟫ := by
    have h1 : ⟪w₂, u₂⟫ = ‖w₂‖ ^ 2 := by
      have horth : ⟪w₂, ⟪e₁, u₂⟫ • e₁⟫ = 0 := by
        rw [inner_smul_right]
        have hwe : ⟪w₂, e₁⟫ = 0 := by
          rw [real_inner_comm]; dsimp only [w₂]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, sub_self]
        rw [hwe, mul_zero]
      have hdecomp : u₂ = w₂ + ⟪e₁, u₂⟫ • e₁ := by dsimp only [w₂]; abel
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
    dsimp only [e₂]; rw [real_inner_smul_left, h1]
    have : ‖w₂‖⁻¹ * ‖w₂‖ ^ 2 = ‖w₂‖ := by field_simp [hw₂_pos.ne']
    rw [this]; exact hw₂_pos
  refine ⟨e₁, e₂, he₁_norm, he₂_norm, he₁₂_orth, he₁_mem, he₂_mem, rfl, he₂_u₂, fun w hw => ?_⟩
  rw [Submodule.mem_span_pair] at hw
  obtain ⟨a, b, rfl⟩ := hw
  have hu₁_eq : u₁ = ‖u₁‖ • e₁ := by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hu₁_pos.ne', one_smul]
  have hu₂_eq : u₂ = ⟪e₁, u₂⟫ • e₁ + ‖w₂‖ • e₂ := by
    have h2 : ‖w₂‖ • e₂ = w₂ := by dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hw₂_pos.ne', one_smul]
    rw [h2]; dsimp only [w₂]; abel
  have hcomb : a • u₁ + b • u₂ = (a * ‖u₁‖ + b * ⟪e₁, u₂⟫) • e₁ + (b * ‖w₂‖) • e₂ := by
    conv_lhs => rw [hu₁_eq, hu₂_eq]
    module
  have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂_orth]
  have h1 : ⟪e₁, (a * ‖u₁‖ + b * ⟪e₁, u₂⟫) • e₁ + (b * ‖w₂‖) • e₂⟫ = a * ‖u₁‖ + b * ⟪e₁, u₂⟫ := by
    rw [inner_add_right, inner_smul_right e₁ e₁, inner_smul_right e₁ e₂, he11, he₁₂_orth]; ring
  have h2 : ⟪e₂, (a * ‖u₁‖ + b * ⟪e₁, u₂⟫) • e₁ + (b * ‖w₂‖) • e₂⟫ = b * ‖w₂‖ := by
    rw [inner_add_right, inner_smul_right e₂ e₁, inner_smul_right e₂ e₂, he21, he22]; ring
  rw [hcomb, h1, h2]

/-- Oriented 2D determinant with respect to an orthonormal pair `(e₁, e₂)`. -/
noncomputable def det2 {d : ℕ} (e₁ e₂ w₁ w₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪e₁, w₁⟫ * ⟪e₂, w₂⟫ - ⟪e₂, w₁⟫ * ⟪e₁, w₂⟫

lemma sin_nonpos_of_pi_le {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) : Real.sin x ≤ 0 := by
  rw [← neg_nonneg, ← Real.sin_sub_pi]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- Angle in `[0, 2π)` of a vector in the 2D plane spanned by `(e₁, e₂)`. -/
noncomputable def planeAng {d : ℕ} (e₁ e₂ w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let a := Complex.arg ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  if 0 ≤ a then a else a + 2 * Real.pi

lemma planeAng_mem_Ico {d : ℕ} (e₁ e₂ w : EuclideanSpace ℝ (Fin d)) :
    planeAng e₁ e₂ w ∈ Ico 0 (2 * Real.pi) := by
  dsimp only [planeAng]
  set a := Complex.arg ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  have hle : a ≤ Real.pi := Complex.arg_le_pi _
  have hgt : -Real.pi < a := Complex.neg_pi_lt_arg _
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

lemma planeAng_cos_sin {d : ℕ} {e₁ e₂ w : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hw_span : w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) (hw : w ≠ 0) :
    Real.cos (planeAng e₁ e₂ w) = ⟪e₁, w⟫ / ‖w‖ ∧
    Real.sin (planeAng e₁ e₂ w) = ⟪e₂, w⟫ / ‖w‖ := by
  set z : ℂ := ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  have hz_norm : ‖z‖ = ‖w‖ := by
    have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 : ‖z‖ ^ 2 = ⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z]; ring
      have h2 : ‖w‖ ^ 2 = ⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [hw_span]
        have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          he11, he22, he₁₂, he21]
        ring
      rw [h1, h2]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; exact hw (norm_eq_zero.mp hz_norm.symm)
  dsimp only [planeAng]
  split_ifs
  · exact ⟨by rw [Complex.cos_arg hz_ne, hz_norm], by rw [Complex.sin_arg, hz_norm]⟩
  · exact ⟨by rw [Real.cos_add_two_pi, Complex.cos_arg hz_ne, hz_norm],
           by rw [Real.sin_add_two_pi, Complex.sin_arg, hz_norm]⟩

lemma det2_eq_norm_mul_sin {d : ℕ} {e₁ e₂ w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hw₁_span : w₁ = ⟪e₁, w₁⟫ • e₁ + ⟪e₂, w₁⟫ • e₂) (hw₁ : w₁ ≠ 0)
    (hw₂_span : w₂ = ⟪e₁, w₂⟫ • e₁ + ⟪e₂, w₂⟫ • e₂) (hw₂ : w₂ ≠ 0) :
    det2 e₁ e₂ w₁ w₂ = ‖w₁‖ * ‖w₂‖ * Real.sin (planeAng e₁ e₂ w₂ - planeAng e₁ e₂ w₁) := by
  obtain ⟨hc1, hs1⟩ := planeAng_cos_sin he₁ he₂ he₁₂ hw₁_span hw₁
  obtain ⟨hc2, hs2⟩ := planeAng_cos_sin he₁ he₂ he₁₂ hw₂_span hw₂
  have h1 : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw₁
  have h2 : ‖w₂‖ ≠ 0 := norm_ne_zero_iff.mpr hw₂
  rw [Real.sin_sub, hs2, hc1, hc2, hs1]; dsimp only [det2]
  field_simp [h1, h2]

lemma planeAng_neg {d : ℕ} {e₁ e₂ w : EuclideanSpace ℝ (Fin d)}
    (hw_span : w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) (hw : w ≠ 0) :
    (planeAng e₁ e₂ w < Real.pi → planeAng e₁ e₂ (-w) = planeAng e₁ e₂ w + Real.pi) ∧
    (Real.pi ≤ planeAng e₁ e₂ w → planeAng e₁ e₂ (-w) = planeAng e₁ e₂ w - Real.pi) := by
  set z : ℂ := ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  have hneg_z : (⟨⟪e₁, -w⟫, ⟪e₂, -w⟫⟩ : ℂ) = -z := by
    apply Complex.ext <;> simp [z, inner_neg_right]
  have hz_ne : z ≠ 0 := by
    intro h0; apply hw
    have hre : ⟪e₁, w⟫ = 0 := by simpa [z] using congr_arg Complex.re h0
    have him : ⟪e₂, w⟫ = 0 := by simpa [z] using congr_arg Complex.im h0
    rw [hw_span, hre, him, zero_smul, zero_smul, add_zero]
  constructor
  · intro hlt
    dsimp only [planeAng] at hlt ⊢
    rw [hneg_z]
    have harg_nonneg : 0 ≤ Complex.arg z := by
      by_contra hneg; push Not at hneg
      rw [if_neg (not_le.mpr hneg)] at hlt
      linarith [Complex.neg_pi_lt_arg z]
    rw [if_pos harg_nonneg] at hlt ⊢
    change Complex.arg z < Real.pi at hlt
    by_cases him0 : z.im = 0
    · have hre_pos : 0 < z.re := by
        rcases lt_trichotomy z.re 0 with hre_neg | hre0 | hre_pos
        · have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
          rw [hz_eq, Complex.arg_ofReal_of_neg hre_neg] at hlt; linarith
        · exfalso; exact hz_ne (Complex.ext hre0 him0)
        · exact hre_pos
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
      have harg_z : Complex.arg z = 0 := by rw [hz_eq, Complex.arg_ofReal_of_nonneg hre_pos.le]
      have harg_nz : Complex.arg (-z) = Real.pi := by
        rw [hz_eq, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hre_pos)]
      rw [harg_z, harg_nz, if_pos Real.pi_pos.le, zero_add]
    · have him_pos : 0 < z.im := by
        rcases lt_or_gt_of_ne him0 with him_neg | him_pos
        · exfalso; exact not_lt.mpr harg_nonneg (Complex.arg_neg_iff.mpr him_neg)
        · exact him_pos
      have harg_nz : Complex.arg (-z) = Complex.arg z - Real.pi :=
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos
      rw [harg_nz, if_neg (by linarith)]; ring
  · intro hge
    dsimp only [planeAng] at hge ⊢
    rw [hneg_z]
    by_cases harg_neg : Complex.arg z < 0
    · rw [if_neg (not_le.mpr harg_neg)] at hge ⊢
      have him_neg : z.im < 0 := Complex.arg_neg_iff.mp harg_neg
      have harg_nz : Complex.arg (-z) = Complex.arg z + Real.pi :=
        Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg
      have hnonneg : 0 ≤ Complex.arg z + Real.pi := by linarith [Complex.neg_pi_lt_arg z]
      rw [harg_nz, if_pos hnonneg]; ring
    · push Not at harg_neg
      rw [if_pos harg_neg] at hge ⊢
      have harg_pi : Complex.arg z = Real.pi := le_antisymm (Complex.arg_le_pi z) hge
      have him0 : z.im = 0 := by
        have hs := Complex.sin_arg z
        rw [harg_pi, Real.sin_pi] at hs
        have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
        exact (div_eq_zero_iff.mp hs.symm).resolve_right hnz
      have hre_neg : z.re < 0 := by
        have hc := Complex.cos_arg hz_ne
        rw [harg_pi, Real.cos_pi] at hc
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have : z.re = -‖z‖ := by field_simp [hpos.ne'] at hc; linarith
        linarith
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
      have harg_nz : Complex.arg (-z) = 0 := by
        rw [hz_eq, ← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr hre_neg.le)]
      rw [harg_nz, if_pos le_rfl, harg_pi, sub_self]

lemma ridge_reflect_step {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    (hS_symm : ∀ s ∈ S, -s ∈ S)
    {u₁ u₂ x : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx : x ∈ relintRidge S u₁ u₂) :
    ∃ u₃ ∈ facetNormals S, u₃ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ∧ u₃ ≠ u₂ ∧
      v u₂ - x ∈ relintRidge S u₂ u₃ ∧
      (∃ a b : ℝ, a < 0 ∧ u₃ = a • u₁ + b • u₂) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  set x' : EuclideanSpace ℝ (Fin (k + 2)) := v u₂ - x
  have hxF2 : x ∈ facet P u₂ := ⟨hx.1, hx.2.2.1⟩
  have hx'F2 : x' ∈ facet P u₂ := hv_symm u₂ hu₂ x hxF2
  obtain ⟨r, hr, hball⟩ := relintRidge_ball_orth h0 hx
  have hact_W : ∀ u' ∈ activeNormals S x', u' ∈ W := by
    intro u' hu'
    have hperp : ∀ z : EuclideanSpace ℝ (Fin (k + 2)), ⟪u₁, z⟫ = 0 → ⟪u₂, z⟫ = 0 → ⟪u', z⟫ = 0 := by
      intro z hz1 hz2
      by_contra hnz
      have hz_ne : z ≠ 0 := fun h => hnz (by rw [h, inner_zero_right])
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      set t : ℝ := r / (2 * ‖z‖)
      have ht : 0 < t := div_pos hr (by positivity)
      have hplus_norm : ‖t • z‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; dsimp only [t]; field_simp [hz_pos.ne']; linarith
      have hminus_norm : ‖(-t) • z‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]; dsimp only [t]; field_simp [hz_pos.ne']; linarith
      have hp : x + t • z ∈ facet P u₂ := by
        have h := hball (t • z) (by rw [inner_smul_right, hz1, mul_zero])
          (by rw [inner_smul_right, hz2, mul_zero]) hplus_norm
        exact ⟨h.1, h.2.2.1⟩
      have hm : x + (-t) • z ∈ facet P u₂ := by
        have h := hball ((-t) • z) (by rw [inner_smul_right, hz1, mul_zero])
          (by rw [inner_smul_right, hz2, mul_zero]) hminus_norm
        exact ⟨h.1, h.2.2.1⟩
      have hp' : x' - t • z ∈ P := by
        have h := (hv_symm u₂ hu₂ _ hp).1
        have heq : v u₂ - (x + t • z) = x' - t • z := by dsimp only [x']; abel
        rwa [heq] at h
      have hm' : x' + t • z ∈ P := by
        have h := (hv_symm u₂ hu₂ _ hm).1
        have heq : v u₂ - (x + (-t) • z) = x' + t • z := by dsimp only [x']; rw [neg_smul]; abel
        rwa [heq] at h
      have hle1 : ⟪u', x' - t • z⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hp' u' (mem_activeNormals.mp hu').1
      have hle2 : ⟪u', x' + t • z⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hm' u' (mem_activeNormals.mp hu').1
      rw [inner_sub_right, inner_smul_right, (mem_activeNormals.mp hu').2] at hle1
      rw [inner_add_right, inner_smul_right, (mem_activeNormals.mp hu').2] at hle2
      have : t * ⟪u', z⟫ = 0 := by linarith
      exact hnz ((mul_eq_zero.mp this).resolve_left ht.ne')
    have hu'_mem : u' ∈ Wᗮᗮ := by
      intro z hz
      rw [real_inner_comm]
      exact hperp z (hz u₁ (Submodule.subset_span (Set.mem_insert _ _)))
        (hz u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    rwa [Submodule.orthogonal_orthogonal] at hu'_mem
  have hx'_not_rel : x' ∉ relintFacet S u₂ := by
    intro hrel
    have hshift : x' - v u₂ ∈ relintFacet S (-u₂) := (hrelint_shift u₂ hu₂ x').mp hrel
    have heq : x' - v u₂ = -x := by dsimp only [x']; abel
    rw [heq] at hshift
    have h1 := hshift.2.2 (-u₁) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁) (neg_injective.ne hne)
    rw [inner_neg_left, inner_neg_right, hx.2.1] at h1
    linarith
  have hex3 : ∃ u₃ ∈ activeNormals S x', u₃ ≠ u₂ := by
    by_contra hall; push Not at hall
    apply hx'_not_rel
    refine ⟨hx'F2.1, hx'F2.2, fun u' hu' hne' => ?_⟩
    have hle : ⟪u', x'⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx'F2.1 u' hu'
    refine lt_of_le_of_ne hle fun heq => hne' (hall u' (mem_activeNormals.mpr ⟨hu', heq⟩))
  obtain ⟨u₃, hu₃_act, hu₃_ne2⟩ := hex3
  have hu₃H : u₃ ∈ facetNormals S := (mem_activeNormals.mp hu₃_act).1
  have hu₃W : u₃ ∈ W := hact_W u₃ hu₃_act
  have hu₂_act : u₂ ∈ activeNormals S x' := mem_activeNormals.mpr ⟨hu₂, hx'F2.2⟩
  have hu₃_span : u₃ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := hu₃W
  rw [Submodule.mem_span_pair] at hu₃_span
  obtain ⟨a, b, hab⟩ := hu₃_span
  have hu1_x' : ⟪u₁, x'⟫ < 1 := by
    have hc1 : ⟪u₁, c u₂⟫ < 1 := (hc_rel u₂ hu₂).2.2 u₁ hu₁ hne
    dsimp only [x']; rw [hv_eq u₂ hu₂, two_smul, inner_sub_right, inner_add_right, hx.2.1]; linarith
  have hu3_x : ⟪u₃, x⟫ < 1 := by
    have hc3 : ⟪u₃, c u₂⟫ < 1 := (hc_rel u₂ hu₂).2.2 u₃ hu₃H hu₃_ne2
    have h1 : ⟪u₃, x'⟫ = 1 := (mem_activeNormals.mp hu₃_act).2
    dsimp only [x'] at h1; rw [hv_eq u₂ hu₂, two_smul, inner_sub_right, inner_add_right] at h1; linarith
  have ha_neg : a < 0 := by
    have hdiff : ⟪u₃, x' - x⟫ = a * ⟪u₁, x' - x⟫ + b * ⟪u₂, x' - x⟫ := by
      rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h2 : ⟪u₂, x' - x⟫ = 0 := by rw [inner_sub_right, hx'F2.2, hx.2.2.1, sub_self]
    have h1 : ⟪u₁, x' - x⟫ < 0 := by rw [inner_sub_right, hx.2.1]; linarith
    have h3 : 0 < ⟪u₃, x' - x⟫ := by rw [inner_sub_right, (mem_activeNormals.mp hu₃_act).2]; linarith
    rw [h2, mul_zero, add_zero] at hdiff
    nlinarith
  have hW_eq : W ≤ Submodule.span ℝ ({u₂, u₃} : Set _) := by
    rw [Submodule.span_le]
    intro w hw
    rcases hw with rfl | rfl
    · rw [SetLike.mem_coe, Submodule.mem_span_pair]
      refine ⟨-b / a, 1 / a, ?_⟩
      rw [← hab, smul_add, smul_smul, smul_smul]
      have hca : 1 / a * a = 1 := by field_simp [ha_neg.ne]
      have hcb : -b / a + 1 / a * b = 0 := by field_simp [ha_neg.ne]; ring
      calc (-b / a) • u₂ + ((1 / a * a) • w + (1 / a * b) • u₂)
          = (1 / a * a) • w + (-b / a + 1 / a * b) • u₂ := by rw [add_smul]; abel
        _ = w := by rw [hca, hcb, one_smul, zero_smul, add_zero]
    · exact Submodule.subset_span (Set.mem_insert _ _)
  have hpair := active_eq_pair_of_finrank_two (Nat.succ_pos _) hu₂_act hu₃_act hu₃_ne2.symm
    (fun u hu => hW_eq (hact_W u hu))
  refine ⟨u₃, hu₃H, hu₃W, hu₃_ne2, ⟨hx'F2.1, hx'F2.2, (mem_activeNormals.mp hu₃_act).2, fun u' hu' h2' h3' => ?_⟩,
    a, b, ha_neg, hab.symm⟩
  have hle : ⟪u', x'⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx'F2.1 u' hu'
  refine lt_of_le_of_ne hle fun heq => ?_
  rcases hpair u' (mem_activeNormals.mpr ⟨hu', heq⟩) with rfl | rfl
  · exact h2' rfl
  · exact h3' rfl

/-- No belt normal can lie strictly inside the positive cone spanned by two consecutive active
belt normals of a ridge. -/
lemma no_belt_normal_between {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    {e₁ e₂ u_a u_b u' x : EuclideanSpace ℝ (Fin d)}
    (h_span : ∀ w ∈ ({u_a, u_b, u'} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (hu_aH : u_a ∈ facetNormals S) (hu_bH : u_b ∈ facetNormals S) (hu'H : u' ∈ facetNormals S)
    (hx : x ∈ relintRidge S u_a u_b)
    (hab : 0 < det2 e₁ e₂ u_a u_b)
    (h1 : 0 < det2 e₁ e₂ u_a u') (h2 : 0 < det2 e₁ e₂ u' u_b) : False := by
  set D := det2 e₁ e₂ u_a u_b
  set c₁ := det2 e₁ e₂ u' u_b / D
  set c₂ := det2 e₁ e₂ u_a u' / D
  have hc₁ : 0 < c₁ := div_pos h2 hab
  have hc₂ : 0 < c₂ := div_pos h1 hab
  have hcomb : u' = c₁ • u_a + c₂ • u_b := by
    have hsp_a := h_span u_a (Set.mem_insert _ _)
    have hsp_b := h_span u_b (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hsp_u := h_span u' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [hsp_u]; conv_rhs => rw [hsp_a, hsp_b]
    have h1' : ⟪e₁, u'⟫ = c₁ * ⟪e₁, u_a⟫ + c₂ * ⟪e₁, u_b⟫ := by
      have hD : D ≠ 0 := hab.ne'
      dsimp only [c₁, c₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      dsimp only [D, det2]; ring
    have h2' : ⟪e₂, u'⟫ = c₁ * ⟪e₂, u_a⟫ + c₂ * ⟪e₂, u_b⟫ := by
      have hD : D ≠ 0 := hab.ne'
      dsimp only [c₁, c₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      dsimp only [D, det2]; ring
    rw [h1', h2']; module
  obtain ⟨y, hy⟩ := relintFacet_nonempty hd hu'H
  have hya : ⟪u_a, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hy.1 u_a hu_aH
  have hyb : ⟪u_b, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hy.1 u_b hu_bH
  have hy' : 1 = c₁ * ⟪u_a, y⟫ + c₂ * ⟪u_b, y⟫ := by
    have := hy.2.1; rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left] at this; exact this.symm
  have hsum_ge : 1 ≤ c₁ + c₂ := by nlinarith
  have hne_a : u' ≠ u_a := by intro h; rw [h] at h1; dsimp only [det2] at h1; linarith
  have hne_b : u' ≠ u_b := by intro h; rw [h] at h2; dsimp only [det2] at h2; linarith
  have hx' : ⟪u', x⟫ < 1 := hx.2.2.2 u' hu'H hne_a hne_b
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2.1, hx.2.2.1] at hx'
  linarith

/-- Cyclic ordering and ridge-reflection structure of a belt of facet normals lying in the
2D plane `W = span {u₁, u₂}` of a ridge `relintRidge S u₁ u₂`. -/
lemma belt_cyclic_structure {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    let W := Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin (k + 2))))
    ∃ (e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))) (m : ℕ) (_ : 2 ≤ m)
      (u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2)))
      (θ : Fin (2 * m) → ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      e₁ ∈ W ∧ e₂ ∈ W ∧ (∀ w ∈ W, w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) ∧
      Function.Injective u ∧
      (∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ ∃ j, u j = w) ∧
      u ⟨0, by omega⟩ = u₁ ∧
      u ⟨1, by omega⟩ = u₂ ∧
      (∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j) ∧
      (∀ j : Fin (2 * m), θ j = planeAng e₁ e₂ (u j)) ∧
      StrictMono θ ∧
      θ ⟨0, by omega⟩ = 0 ∧
      (∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi) ∧
      (∀ j : Fin (2 * m), ∃ x ∈ relintRidge S (u j) (u ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩), True) := by
  classical
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero (Nat.succ_pos _) hu₁
  have hnotpar : ∀ t : ℝ, u₂ ≠ t • u₁ := by
    intro t ht
    have h1 := hx₀.2.1; have h2 := hx₀.2.2.1
    rw [ht, real_inner_smul_left, h1, mul_one] at h2
    rw [h2, one_smul] at ht; exact hne ht.symm
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, he₁W, he₂W, he₁_eq, he₂_u₂, hW_span⟩ :=
    exists_plane_orthonormal_basis hu₁_ne hnotpar
  let B : Finset (EuclideanSpace ℝ (Fin (k + 2))) := (facetNormals S).filter (fun w => w ∈ W)
  have hB_mem : ∀ w, w ∈ B ↔ w ∈ facetNormals S ∧ w ∈ W := fun w => by simp [B]
  have hB_symm : ∀ w ∈ B, -w ∈ B := fun w hw => by
    rw [hB_mem] at hw ⊢
    exact ⟨(neg_mem_facetNormals_of_symm hS_symm).mpr hw.1, Submodule.neg_mem W hw.2⟩
  have hB_ne0 : ∀ w ∈ B, w ≠ 0 := fun w hw => facetNormal_ne_zero (Nat.succ_pos _) (hB_mem w |>.mp hw).1
  have hang_inj : Set.InjOn (planeAng e₁ e₂) (B : Set _) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1_mem := (hB_mem w₁).mp hw₁
    have h2_mem := (hB_mem w₂).mp hw₂
    have h1_ne := hB_ne0 w₁ hw₁
    have h2_ne := hB_ne0 w₂ hw₂
    obtain ⟨hc1, hs1⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span w₁ h1_mem.2) h1_ne
    obtain ⟨hc2, hs2⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span w₂ h2_mem.2) h2_ne
    rw [heq] at hc1 hs1
    have hpos1 : 0 < ‖w₁‖ := norm_pos_iff.mpr h1_ne
    have hpos2 : 0 < ‖w₂‖ := norm_pos_iff.mpr h2_ne
    have hsmul : w₂ = (‖w₂‖ / ‖w₁‖) • w₁ := by
      have ha : ⟪e₁, w₂⟫ = ‖w₂‖ / ‖w₁‖ * ⟪e₁, w₁⟫ := by
        have h : ⟪e₁, w₁⟫ / ‖w₁‖ = ⟪e₁, w₂⟫ / ‖w₂‖ := hc1.symm.trans hc2
        field_simp [hpos1.ne', hpos2.ne'] at h ⊢; linarith
      have hb : ⟪e₂, w₂⟫ = ‖w₂‖ / ‖w₁‖ * ⟪e₂, w₁⟫ := by
        have h : ⟪e₂, w₁⟫ / ‖w₁‖ = ⟪e₂, w₂⟫ / ‖w₂‖ := hs1.symm.trans hs2
        field_simp [hpos1.ne', hpos2.ne'] at h ⊢; linarith
      calc w₂ = ⟪e₁, w₂⟫ • e₁ + ⟪e₂, w₂⟫ • e₂ := hW_span w₂ h2_mem.2
        _ = (‖w₂‖ / ‖w₁‖) • (⟪e₁, w₁⟫ • e₁ + ⟪e₂, w₁⟫ • e₂) := by rw [ha, hb, smul_add, smul_smul, smul_smul]
        _ = (‖w₂‖ / ‖w₁‖) • w₁ := by rw [← hW_span w₁ h1_mem.2]
    exact facetNormal_not_pos_smul (Nat.succ_pos _) h0 h1_mem.1 h2_mem.1 _ (div_pos hpos2 hpos1) hsmul
  let B_low : Finset (EuclideanSpace ℝ (Fin (k + 2))) := B.filter (fun w => planeAng e₁ e₂ w < Real.pi)
  let B_high : Finset (EuclideanSpace ℝ (Fin (k + 2))) := B.filter (fun w => Real.pi ≤ planeAng e₁ e₂ w)
  have hB_high_eq : B_high = B_low.image (fun w => -w) := by
    ext w; simp only [B_high, B_low, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hwB, hge⟩
      refine ⟨-w, ⟨hB_symm w hwB, ?_⟩, neg_neg w⟩
      have h1 := (planeAng_neg (hW_span w (hB_mem w |>.mp hwB).2) (hB_ne0 w hwB)).2 hge
      have hlt := (planeAng_mem_Ico e₁ e₂ w).2
      linarith
    · rintro ⟨y, ⟨hyB, hlt⟩, rfl⟩
      refine ⟨hB_symm y hyB, ?_⟩
      have h1 := (planeAng_neg (hW_span y (hB_mem y |>.mp hyB).2) (hB_ne0 y hyB)).1 hlt
      have hge := (planeAng_mem_Ico e₁ e₂ y).1
      linarith
  set m : ℕ := B_low.card
  have hu₁_ang : planeAng e₁ e₂ u₁ = 0 := by
    have h1 : ⟪e₁, u₁⟫ = ‖u₁‖ := by
      rw [he₁_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [(norm_pos_iff.mpr hu₁_ne).ne']
    have h2 : ⟪e₂, u₁⟫ = 0 := by
      have : u₁ = ‖u₁‖ • e₁ := by
        rw [he₁_eq, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hu₁_ne).ne', one_smul]
      rw [this, inner_smul_right, real_inner_comm, he₁₂, mul_zero]
    dsimp only [planeAng]
    have hz : (⟨⟪e₁, u₁⟫, ⟪e₂, u₁⟫⟩ : ℂ) = (‖u₁‖ : ℂ) := by apply Complex.ext <;> simp [h1, h2]
    rw [hz, Complex.arg_ofReal_of_nonneg (norm_nonneg _), if_pos le_rfl]
  have hu₂_ang_pos : 0 < planeAng e₁ e₂ u₂ ∧ planeAng e₁ e₂ u₂ < Real.pi := by
    have h2_mem : u₂ ∈ B := (hB_mem u₂).mpr ⟨hu₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    have h2_ne : u₂ ≠ 0 := hB_ne0 u₂ h2_mem
    obtain ⟨_, hs2⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span u₂ (hB_mem u₂ |>.mp h2_mem).2) h2_ne
    have hsin : 0 < Real.sin (planeAng e₁ e₂ u₂) := by rw [hs2]; exact div_pos he₂_u₂ (norm_pos_iff.mpr h2_ne)
    have hmem := planeAng_mem_Ico e₁ e₂ u₂
    constructor
    · refine lt_of_le_of_ne hmem.1 fun h0' => ?_
      rw [← h0', Real.sin_zero] at hsin; exact lt_irrefl _ hsin
    · by_contra hge; push Not at hge
      have hsin_le : Real.sin (planeAng e₁ e₂ u₂) ≤ 0 :=
        sin_nonpos_of_pi_le hge hmem.2.le
      linarith
  have hu₁_low : u₁ ∈ B_low := Finset.mem_filter.mpr
    ⟨(hB_mem u₁).mpr ⟨hu₁, Submodule.subset_span (Set.mem_insert _ _)⟩, by rw [hu₁_ang]; exact Real.pi_pos⟩
  have hu₂_low : u₂ ∈ B_low := Finset.mem_filter.mpr
    ⟨(hB_mem u₂).mpr ⟨hu₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩, hu₂_ang_pos.2⟩
  have hm_ge2 : 2 ≤ m := by
    have hsub : ({u₁, u₂} : Finset _) ⊆ B_low := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hcard : ({u₁, u₂} : Finset _).card = 2 := Finset.card_pair hne
    rw [← hcard]; exact Finset.card_le_card hsub
  let A_low : Finset ℝ := B_low.image (planeAng e₁ e₂)
  have hA_low_card : A_low.card = m :=
    Finset.card_image_of_injOn (hang_inj.mono (by intro w hw; exact (Finset.mem_filter.mp hw).1))
  let θ_low : Fin m ↪o ℝ := A_low.orderEmbOfFin hA_low_card
  have hex_u_low : ∀ j : Fin m, ∃ w ∈ B_low, planeAng e₁ e₂ w = θ_low j := fun j => by
    have hmem : θ_low j ∈ A_low := A_low.orderEmbOfFin_mem hA_low_card j
    exact Finset.mem_image.mp hmem
  choose u_low hu_low_mem hu_low_ang using hex_u_low
  let u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2)) := fun j =>
    if h : j.1 < m then u_low ⟨j.1, h⟩ else -u_low ⟨j.1 - m, by omega⟩
  let θ : Fin (2 * m) → ℝ := fun j => planeAng e₁ e₂ (u j)
  have hu_mem_B : ∀ j, u j ∈ B := fun j => by
    dsimp only [u]; split_ifs with h
    · exact (Finset.mem_filter.mp (hu_low_mem ⟨j.1, h⟩)).1
    · exact hB_symm _ (Finset.mem_filter.mp (hu_low_mem ⟨j.1 - m, by omega⟩)).1
  have hθ_low : ∀ j : Fin m, θ ⟨j.1, by omega⟩ = θ_low j := fun j => by
    dsimp only [θ, u]; rw [dif_pos j.2]; exact hu_low_ang j
  have hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi := fun j => by
    dsimp only [θ, u]
    rw [dif_neg (by omega), dif_pos j.2]
    have hsub : j.1 + m - m = j.1 := by omega
    have hfin : (⟨j.1 + m - m, by omega⟩ : Fin m) = j := Fin.ext hsub
    rw [hfin]
    have hmem := hu_low_mem j
    have hB' := (Finset.mem_filter.mp hmem).1
    have hlt := (Finset.mem_filter.mp hmem).2
    exact (planeAng_neg (hW_span _ (hB_mem _ |>.mp hB').2) (hB_ne0 _ hB')).1 hlt
  have hθ_strict : StrictMono θ := by
    intro a b hab
    have ha_lt := a.2; have hb_lt := b.2
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · have ha' : a = ⟨a.1, by omega⟩ := rfl
      have hb' : b = ⟨b.1, by omega⟩ := rfl
      rw [ha', hb', hθ_low ⟨a.1, ha⟩, hθ_low ⟨b.1, hb⟩]
      exact θ_low.strictMono (show (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ from hab)
    · have ha' : a = ⟨a.1, by omega⟩ := rfl
      have hb' : b = ⟨(b.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb', hθ_high ⟨b.1 - m, by omega⟩]
      have h1 : θ a < Real.pi := by
        dsimp only [θ, u]; rw [dif_pos ha]; exact (Finset.mem_filter.mp (hu_low_mem ⟨a.1, ha⟩)).2
      have h2 : 0 ≤ θ ⟨b.1 - m, by omega⟩ := (planeAng_mem_Ico e₁ e₂ _).1
      linarith
    · have : a.1 < b.1 := hab; omega
    · have ha' : a = ⟨(a.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hb' : b = ⟨(b.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha', hb', hθ_high ⟨a.1 - m, by omega⟩, hθ_high ⟨b.1 - m, by omega⟩,
        hθ_low ⟨a.1 - m, by omega⟩, hθ_low ⟨b.1 - m, by omega⟩]
      have hlt : θ_low ⟨a.1 - m, by omega⟩ < θ_low ⟨b.1 - m, by omega⟩ :=
        θ_low.strictMono (show (⟨a.1 - m, by omega⟩ : Fin m) < ⟨b.1 - m, by omega⟩ by
          have : a.1 < b.1 := hab; change a.1 - m < b.1 - m; omega)
      linarith
  have hu_inj : Function.Injective u := fun a b hab => by
    have : θ a = θ b := by dsimp only [θ]; rw [hab]
    exact hθ_strict.injective this
  have hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ ∃ j, u j = w := fun w => by
    rw [← hB_mem]
    constructor
    · intro hwB
      by_cases hlt : planeAng e₁ e₂ w < Real.pi
      · have hw_low : w ∈ B_low := Finset.mem_filter.mpr ⟨hwB, hlt⟩
        have hmemA : planeAng e₁ e₂ w ∈ A_low := Finset.mem_image_of_mem _ hw_low
        have hrange := A_low.range_orderEmbOfFin hA_low_card
        have hmemR : planeAng e₁ e₂ w ∈ Set.range θ_low := by rw [hrange]; exact hmemA
        obtain ⟨j, hj⟩ := hmemR
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp only [u]; rw [dif_pos j.2]
        exact hang_inj (Finset.mem_filter.mp (hu_low_mem j)).1 hwB ((hu_low_ang j).trans hj)
      · push Not at hlt
        have hw_high : w ∈ B_high := Finset.mem_filter.mpr ⟨hwB, hlt⟩
        rw [hB_high_eq] at hw_high
        obtain ⟨y, hy_low, rfl⟩ := Finset.mem_image.mp hw_high
        have hmemA : planeAng e₁ e₂ y ∈ A_low := Finset.mem_image_of_mem _ hy_low
        have hrange := A_low.range_orderEmbOfFin hA_low_card
        have hmemR : planeAng e₁ e₂ y ∈ Set.range θ_low := by rw [hrange]; exact hmemA
        obtain ⟨j, hj⟩ := hmemR
        refine ⟨⟨j.1 + m, by omega⟩, ?_⟩
        dsimp only [u]; rw [dif_neg (by omega)]
        have hfin : (⟨j.1 + m - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
        rw [hfin]
        have hy_eq : u_low j = y := hang_inj (Finset.mem_filter.mp (hu_low_mem j)).1
          (Finset.mem_filter.mp hy_low).1 ((hu_low_ang j).trans hj)
        rw [hy_eq]
    · rintro ⟨j, rfl⟩; exact hu_mem_B j
  have hu_neg : ∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j := by
    intro j
    have hj_lt := j.2
    by_cases hj : j.1 < m
    · have hmod : (j.1 + m) % (2 * m) = j.1 + m := Nat.mod_eq_of_lt (by omega)
      dsimp only [u]
      simp only [hmod, dif_neg (show ¬(j.1 + m < m) by omega), dif_pos hj]
      have hfin : (⟨j.1 + m - m, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
    · have hmod : (j.1 + m) % (2 * m) = j.1 - m := by
        have h1 : j.1 + m = (j.1 - m) + 2 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      dsimp only [u]
      simp only [hmod, dif_pos (show j.1 - m < m by omega), dif_neg hj, neg_neg]
  have hu0 : u ⟨0, by omega⟩ = u₁ := by
    obtain ⟨j, hj⟩ := (hu_surj u₁).mp ⟨hu₁, Submodule.subset_span (Set.mem_insert _ _)⟩
    have hj0 : j = ⟨0, by omega⟩ := by
      by_contra hne0
      have hgt : (⟨0, by omega⟩ : Fin (2 * m)) < j := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have hlt : θ ⟨0, by omega⟩ < θ j := hθ_strict hgt
      have hge0 : 0 ≤ θ ⟨0, by omega⟩ := (planeAng_mem_Ico e₁ e₂ _).1
      have hθj : θ j = 0 := by dsimp only [θ]; rw [hj]; exact hu₁_ang
      linarith
    rw [← hj0, hj]
  have hθ0 : θ ⟨0, by omega⟩ = 0 := by dsimp only [θ]; rw [hu0]; exact hu₁_ang
  have hdet2_pos_of_ang : ∀ a b : Fin (2 * m),
      (0 < θ b - θ a ∧ θ b - θ a < Real.pi) ∨ (0 < θ b + 2 * Real.pi - θ a ∧ θ b + 2 * Real.pi - θ a < Real.pi) →
      0 < det2 e₁ e₂ (u a) (u b) := by
    intro a b hcond
    have haB := hu_mem_B a; have hbB := hu_mem_B b
    rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hB_mem _ |>.mp haB).2) (hB_ne0 _ haB)
      (hW_span _ (hB_mem _ |>.mp hbB).2) (hB_ne0 _ hbB)]
    have hna : 0 < ‖u a‖ := norm_pos_iff.mpr (hB_ne0 _ haB)
    have hnb : 0 < ‖u b‖ := norm_pos_iff.mpr (hB_ne0 _ hbB)
    have hsin : 0 < Real.sin (θ b - θ a) := by
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      · rw [← Real.sin_add_two_pi (θ b - θ a), show θ b - θ a + 2 * Real.pi = θ b + 2 * Real.pi - θ a by ring]
        exact Real.sin_pos_of_pos_of_lt_pi h1 h2
    exact mul_pos (mul_pos hna hnb) hsin
  have hu1 : u ⟨1, by omega⟩ = u₂ := by
    obtain ⟨j₂, hj₂⟩ := (hu_surj u₂).mp ⟨hu₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    have hj₂_pos : 0 < j₂.1 := by
      by_contra h0'; push Not at h0'
      have : j₂ = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero h0')
      rw [this, hu0] at hj₂; exact hne hj₂
    have hj₂_eq1 : j₂.1 = 1 := by
      by_contra hne1
      have hgt1 : 1 < j₂.1 := by omega
      have h1lt : (⟨0, by omega⟩ : Fin (2 * m)) < ⟨1, by omega⟩ := by change 0 < 1; omega
      have h2lt : (⟨1, by omega⟩ : Fin (2 * m)) < j₂ := hgt1
      have hθ1_gt : 0 < θ ⟨1, by omega⟩ := by rw [← hθ0]; exact hθ_strict h1lt
      have hθ1_lt : θ ⟨1, by omega⟩ < θ j₂ := hθ_strict h2lt
      have hθ2_lt : θ j₂ < Real.pi := by dsimp only [θ]; rw [hj₂]; exact hu₂_ang_pos.2
      have hdet02 : 0 < det2 e₁ e₂ (u ⟨0, by omega⟩) (u j₂) :=
        hdet2_pos_of_ang _ _ (Or.inl ⟨by linarith, by linarith⟩)
      have hdet01 : 0 < det2 e₁ e₂ (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) :=
        hdet2_pos_of_ang _ _ (Or.inl ⟨by linarith, by linarith⟩)
      have hdet12 : 0 < det2 e₁ e₂ (u ⟨1, by omega⟩) (u j₂) :=
        hdet2_pos_of_ang _ _ (Or.inl ⟨by linarith, by linarith⟩)
      rw [hu0] at hdet02 hdet01
      rw [hj₂] at hdet02 hdet12
      have h1B : u ⟨1, by omega⟩ ∈ B := hu_mem_B ⟨1, by omega⟩
      exact no_belt_normal_between (Nat.succ_pos _) h0
        (fun w hw => hW_span w (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · exact (hB_mem _ |>.mp h1B).2))
        hu₁ hu₂ (hB_mem _ |>.mp h1B).1 hx₀ hdet02 hdet01 hdet12
    have : j₂ = ⟨1, by omega⟩ := Fin.ext hj₂_eq1
    rw [← this, hj₂]
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hdet_next : ∀ j : Fin (2 * m), 0 < det2 e₁ e₂ (u j) (u (nextIdx j)) := by
    intro j
    have hj_lt := j.2
    by_cases hlast : j.1 + 1 < 2 * m
    · have hmod : (nextIdx j).1 = j.1 + 1 := Nat.mod_eq_of_lt hlast
      have hlt : θ j < θ (nextIdx j) := hθ_strict (show j < nextIdx j by change j.1 < (nextIdx j).1; omega)
      have hdiff_lt : θ (nextIdx j) - θ j < Real.pi := by
        by_cases hjm : j.1 < m
        · have hne_lt : nextIdx j < ⟨j.1 + m, by omega⟩ := by
            change (nextIdx j).1 < j.1 + m; omega
          have h1 := hθ_strict hne_lt
          rw [hθ_high ⟨j.1, hjm⟩] at h1; linarith
        · have hlt2 : θ (nextIdx j) < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ _).2
          have hge1 : Real.pi ≤ θ j := by
            have hj_eq : j = ⟨(j.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj_eq, hθ_high ⟨j.1 - m, by omega⟩]
            linarith [(planeAng_mem_Ico e₁ e₂ (u ⟨j.1 - m, by omega⟩)).1]
          linarith
      exact hdet2_pos_of_ang j (nextIdx j) (Or.inl ⟨by linarith, hdiff_lt⟩)
    · have hj_last : j.1 = 2 * m - 1 := by omega
      have hmod : nextIdx j = ⟨0, by omega⟩ := Fin.ext (by
        change (j.1 + 1) % (2 * m) = 0; rw [show j.1 + 1 = 2 * m by omega, Nat.mod_self])
      rw [hmod]
      have hθ_ge : Real.pi < θ j := by
        have hlt_m : (⟨m, by omega⟩ : Fin (2 * m)) < j := by change m < j.1; omega
        have h1 := hθ_strict hlt_m
        have hm_eq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hm_eq, hθ_high ⟨0, by omega⟩, hθ0, zero_add] at h1
        exact h1
      have hθ_lt : θ j < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ _).2
      exact hdet2_pos_of_ang j ⟨0, by omega⟩ (Or.inr ⟨by linarith [hθ0], by linarith [hθ0]⟩)
  have hridge_all : ∀ t : ℕ, ∃ x ∈ relintRidge S
      (u ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩)
      (u (nextIdx ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩)), True := by
    intro t
    induction t with
    | zero =>
      refine ⟨x₀, ?_, trivial⟩
      have h0' : (⟨0 % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext (by simp)
      have h1' : nextIdx ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
      rw [h0', h1', hu0, hu1]; exact hx₀
    | succ t ih =>
      obtain ⟨x, hx, _⟩ := ih
      set j : Fin (2 * m) := ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩
      set j1 : Fin (2 * m) := nextIdx j
      have hj1_eq : (⟨(t + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = j1 := by
        apply Fin.ext; dsimp only [j1, nextIdx, j]; simp [Nat.add_mod]
      rw [hj1_eq]
      have hjH : u j ∈ facetNormals S := (hB_mem _ |>.mp (hu_mem_B j)).1
      have hj1H : u j1 ∈ facetNormals S := (hB_mem _ |>.mp (hu_mem_B j1)).1
      have hj_ne : u j ≠ u j1 := fun h => by
        have hdet := hdet_next j
        rw [h] at hdet; dsimp only [det2] at hdet; linarith
      obtain ⟨u₃, hu₃H, hu₃_sp, hu₃_ne, hx', a, b, ha_neg, hu₃_eq⟩ :=
        ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm hjH hj1H hj_ne hx
      have hu₃W : u₃ ∈ W := by
        have hsub : Submodule.span ℝ ({u j, u j1} : Set _) ≤ W := by
          rw [Submodule.span_le]; intro w hw
          rcases hw with rfl | rfl
          · exact (hB_mem _ |>.mp (hu_mem_B j)).2
          · exact (hB_mem _ |>.mp (hu_mem_B j1)).2
        exact hsub hu₃_sp
      obtain ⟨j₃, hj₃⟩ := (hu_surj u₃).mp ⟨hu₃H, hu₃W⟩
      have hdet13 : 0 < det2 e₁ e₂ (u j1) (u j₃) := by
        rw [hj₃, hu₃_eq]
        have hlin : det2 e₁ e₂ (u j1) (a • u j + b • u j1) = (-a) * det2 e₁ e₂ (u j) (u j1) := by
          dsimp only [det2]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, inner_smul_right]; ring
        rw [hlin]
        exact mul_pos (by linarith) (hdet_next j)
      have hj₃_eq : j₃ = nextIdx j1 := by
        by_contra hne3
        set j2 := nextIdx j1
        have hdet12 : 0 < det2 e₁ e₂ (u j1) (u j2) := hdet_next j1
        have hsin_pos : 0 < Real.sin (θ j₃ - θ j1) := by
          rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hB_mem _ |>.mp (hu_mem_B j1)).2)
            (hB_ne0 _ (hu_mem_B j1)) (hW_span _ (hB_mem _ |>.mp (hu_mem_B j₃)).2)
            (hB_ne0 _ (hu_mem_B j₃))] at hdet13
          have hna : 0 < ‖u j1‖ := norm_pos_iff.mpr (hB_ne0 _ (hu_mem_B j1))
          have hnb : 0 < ‖u j₃‖ := norm_pos_iff.mpr (hB_ne0 _ (hu_mem_B j₃))
          nlinarith [mul_pos hna hnb]
        have hgap13 : (0 < θ j₃ - θ j1 ∧ θ j₃ - θ j1 < Real.pi) ∨
            (0 < θ j₃ + 2 * Real.pi - θ j1 ∧ θ j₃ + 2 * Real.pi - θ j1 < Real.pi) := by
          have hm1_ge : 0 ≤ θ j1 := (planeAng_mem_Ico e₁ e₂ (u j1)).1
          have hm1_lt : θ j1 < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ (u j1)).2
          have hm3_ge : 0 ≤ θ j₃ := (planeAng_mem_Ico e₁ e₂ (u j₃)).1
          have hm3_lt : θ j₃ < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ (u j₃)).2
          by_cases hle : θ j1 ≤ θ j₃
          · refine Or.inl ⟨lt_of_le_of_ne (by linarith) fun h => by
              have : θ j₃ - θ j1 = 0 := by linarith
              rw [this, Real.sin_zero] at hsin_pos; exact lt_irrefl _ hsin_pos, ?_⟩
            by_contra hge; push Not at hge
            have : Real.sin (θ j₃ - θ j1) ≤ 0 := sin_nonpos_of_pi_le hge (by linarith)
            linarith
          · push Not at hle
            refine Or.inr ⟨by linarith, ?_⟩
            by_contra hge; push Not at hge
            have hsin' : Real.sin (θ j₃ + 2 * Real.pi - θ j1) ≤ 0 :=
              sin_nonpos_of_pi_le hge (by linarith)
            have heq' : Real.sin (θ j₃ + 2 * Real.pi - θ j1) = Real.sin (θ j₃ - θ j1) := by
              rw [show θ j₃ + 2 * Real.pi - θ j1 = (θ j₃ - θ j1) + 2 * Real.pi by ring, Real.sin_add_two_pi]
            linarith
        have hdet23 : 0 < det2 e₁ e₂ (u j2) (u j₃) := by
          rcases hgap13 with ⟨hpos, hlt⟩ | ⟨hpos, hlt⟩
          · have hj1_lt_j3 : j1 < j₃ := hθ_strict.lt_iff_lt.mp (by linarith)
            have hj2_lt_j3 : j2 < j₃ := by
              have hle : j1.1 + 1 ≤ j₃.1 := hj1_lt_j3
              have hlt2m : j1.1 + 1 < 2 * m := lt_of_le_of_lt hle j₃.2
              have hj2_val : j2.1 = j1.1 + 1 := Nat.mod_eq_of_lt hlt2m
              exact lt_of_le_of_ne (by change j2.1 ≤ j₃.1; omega) (fun h => hne3 h.symm)
            have hθ12 : θ j1 < θ j2 := hθ_strict (show j1 < j2 by
              have : j1.1 + 1 < 2 * m := lt_of_le_of_lt hj1_lt_j3 j₃.2
              change j1.1 < (j1.1 + 1) % (2 * m); rw [Nat.mod_eq_of_lt this]; omega)
            have hθ23 : θ j2 < θ j₃ := hθ_strict hj2_lt_j3
            exact hdet2_pos_of_ang j2 j₃ (Or.inl ⟨by linarith, by linarith⟩)
          · by_cases hlast : j1.1 + 1 < 2 * m
            · have hj2_val : j2.1 = j1.1 + 1 := Nat.mod_eq_of_lt hlast
              have hθ12 : θ j1 < θ j2 := hθ_strict (show j1 < j2 by change j1.1 < j2.1; omega)
              have hθ2_lt : θ j2 < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ _).2
              exact hdet2_pos_of_ang j2 j₃ (Or.inr ⟨by linarith [(planeAng_mem_Ico e₁ e₂ (u j₃)).1], by linarith⟩)
            · have hj2_0 : j2 = ⟨0, by omega⟩ := Fin.ext (by
                change (j1.1 + 1) % (2 * m) = 0; rw [show j1.1 + 1 = 2 * m by omega, Nat.mod_self])
              have hj2_lt_j3 : j2 < j₃ := by
                rw [hj2_0]; exact Nat.pos_of_ne_zero (fun h => hne3 (by rw [hj2_0]; exact Fin.ext h))
              have hθ23 : θ j2 < θ j₃ := hθ_strict hj2_lt_j3
              have hθ2_0 : θ j2 = 0 := by rw [hj2_0]; exact hθ0
              exact hdet2_pos_of_ang j2 j₃ (Or.inl ⟨by linarith, by linarith [(planeAng_mem_Ico e₁ e₂ (u j1)).2]⟩)
        exact no_belt_normal_between (Nat.succ_pos _) h0
          (fun w hw => hW_span w (by
            rcases hw with rfl | rfl | rfl
            · exact (hB_mem _ |>.mp (hu_mem_B j1)).2
            · exact (hB_mem _ |>.mp (hu_mem_B j₃)).2
            · exact (hB_mem _ |>.mp (hu_mem_B j2)).2))
          hj1H (hB_mem _ |>.mp (hu_mem_B j₃)).1 (hB_mem _ |>.mp (hu_mem_B j2)).1
          (by rwa [← hj₃] at hx') hdet13 hdet12 hdet23
      rw [← hj₃_eq, hj₃]; exact ⟨v (u j1) - x, hx', trivial⟩
  refine ⟨e₁, e₂, m, hm_ge2, u, θ, he₁, he₂, he₁₂, he₁W, he₂W, hW_span, hu_inj, hu_surj,
    hu0, hu1, hu_neg, fun _ => rfl, hθ_strict, hθ0, hθ_high, fun j => ?_⟩
  obtain ⟨x, hx, _⟩ := hridge_all j.1
  have hmod : (⟨j.1 % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  rw [hmod] at hx
  exact ⟨x, hx, trivial⟩

/- ### Section 5B: Belt Length `{4, 6}` and the 6-Belt Relation `v₀ - v₁ + v₂ = 0` -/

/-- The open arc `(a, b)` wrapped modulo `2π` into `[0, 2π)`. -/
def arcOpen (a b : ℝ) : Set ℝ :=
  {t ∈ Ico 0 (2 * Real.pi) | ∃ n : ℤ, t + (n : ℝ) * (2 * Real.pi) ∈ Ioo a b}

lemma arcOpen_measurableSet (a b : ℝ) : MeasurableSet (arcOpen a b) := by
  have heq : arcOpen a b = Ico 0 (2 * Real.pi) ∩
      ⋃ n : ℤ, (fun t : ℝ => t + (n : ℝ) * (2 * Real.pi)) ⁻¹' Ioo a b := by
    ext t; constructor
    · rintro ⟨ht, n, hn⟩; exact ⟨ht, Set.mem_iUnion.mpr ⟨n, hn⟩⟩
    · rintro ⟨ht, h⟩; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h; exact ⟨ht, n, hn⟩
  rw [heq]
  exact measurableSet_Ico.inter (MeasurableSet.iUnion fun _ =>
    measurableSet_Ioo.preimage (measurable_id.add_const _))

lemma volume_arcOpen {a b : ℝ} (hab : a < b) (hle : b - a ≤ 2 * Real.pi) :
    volume (arcOpen a b) = ENNReal.ofReal (b - a) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊a / (2 * Real.pi)⌋
  set a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
  set b' : ℝ := b - (k : ℝ) * (2 * Real.pi)
  have ha'0 : 0 ≤ a' := by
    have h1 : (k : ℝ) ≤ a / (2 * Real.pi) := Int.floor_le _
    rw [le_div_iff₀ h2pi] at h1; dsimp only [a']; linarith
  have ha'2 : a' < 2 * Real.pi := by
    have h1 : a / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2pi] at h1; dsimp only [a']; linarith
  have hdiff : b' - a' = b - a := by dsimp only [a', b']; ring
  have hshift : arcOpen a b = arcOpen a' b' := by
    ext t
    refine and_congr_right fun _ => ⟨fun ⟨n, h1, h2⟩ => ⟨n - k, ?_, ?_⟩, fun ⟨n, h1, h2⟩ => ⟨n + k, ?_, ?_⟩⟩
    · push_cast; dsimp only [a']; linarith
    · push_cast; dsimp only [b']; linarith
    · push_cast; dsimp only [a'] at h1; linarith
    · push_cast; dsimp only [b'] at h2; linarith
  rw [hshift]
  by_cases hb'2 : b' ≤ 2 * Real.pi
  · have heq : arcOpen a' b' = Ioo a' b' := by
      ext t; constructor
      · rintro ⟨⟨ht0, ht2⟩, ⟨n, hn1, hn2⟩⟩
        have hn0 : n = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
            nlinarith
        rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn1 hn2; exact ⟨hn1, hn2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨0, by simpa using h1, by simpa using h2⟩⟩
    rw [heq, Real.volume_Ioo, hdiff]
  · push Not at hb'2
    have hdisj : Disjoint (Ico 0 (b' - 2 * Real.pi)) (Ioo a' (2 * Real.pi)) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 => by linarith [ht1.2, ht2.1]
    have heq : arcOpen a' b' = Ico 0 (b' - 2 * Real.pi) ∪ Ioo a' (2 * Real.pi) := by
      ext t; constructor
      · rintro ⟨⟨ht0, ht2⟩, ⟨n, hn1, hn2⟩⟩
        have hnc : n = 0 ∨ n = 1 := by
          by_contra hnot; push Not at hnot
          rcases (show n ≤ -1 ∨ 2 ≤ n by omega) with h1 | h2
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast h1
            nlinarith
          · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
            nlinarith
        rcases hnc with rfl | rfl
        · rw [Int.cast_zero, zero_mul, add_zero] at hn1 hn2; exact Or.inr ⟨hn1, ht2⟩
        · rw [Int.cast_one, one_mul] at hn1 hn2; exact Or.inl ⟨ht0, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, ⟨1, by rw [Int.cast_one, one_mul]; linarith, by rw [Int.cast_one, one_mul]; linarith⟩⟩
        · exact ⟨⟨by linarith, h2⟩, ⟨0, by simpa using h1, by simp; linarith⟩⟩
    rw [heq, measure_union hdisj measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; linarith

lemma cos_lt_zero_iff_arcOpen {α t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) :
    Real.cos (t - α) < 0 ↔ t ∈ arcOpen (α + Real.pi / 2) (α + 3 * Real.pi / 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  constructor
  · intro hcos
    set k : ℤ := ⌊(t - α + Real.pi / 2) / (2 * Real.pi)⌋
    set s : ℝ := (t - α) - (k : ℝ) * (2 * Real.pi)
    have hs_ge : -Real.pi / 2 ≤ s := by
      have h1 := Int.floor_le ((t - α + Real.pi / 2) / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at h1; dsimp only [s]; linarith
    have hs_lt : s < 3 * Real.pi / 2 := by
      have h1 := Int.lt_floor_add_one ((t - α + Real.pi / 2) / (2 * Real.pi))
      rw [div_lt_iff₀ h2pi] at h1; dsimp only [s]; linarith
    have hcos_s : Real.cos s < 0 := by
      have : Real.cos (t - α) = Real.cos s := by
        rw [show t - α = s + (k : ℝ) * (2 * Real.pi) by dsimp only [s]; ring, Real.cos_add_int_mul_two_pi]
      linarith
    have hs_gt : Real.pi / 2 < s := by
      by_contra hle; push Not at hle
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩]
    refine ⟨ht, ⟨-k, ?_, ?_⟩⟩ <;> (push_cast; dsimp only [s] at hs_gt hs_lt; linarith)
  · rintro ⟨_, ⟨n, h1, h2⟩⟩
    rw [show Real.cos (t - α) = Real.cos (t + (n : ℝ) * (2 * Real.pi) - α) by
      rw [show t + (n : ℝ) * (2 * Real.pi) - α = (t - α) + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]]
    set s := t + (n : ℝ) * (2 * Real.pi) - α
    rw [show s = (s - Real.pi) + Real.pi by ring, Real.cos_add_pi, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩

lemma arcOpen_inter_consec {α Δ t : ℝ} (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi) :
    t ∈ arcOpen (α + Real.pi / 2) (α + 3 * Real.pi / 2) ∩
      arcOpen (α + Δ + Real.pi / 2) (α + Δ + 3 * Real.pi / 2) ↔
    t ∈ arcOpen (α + Δ + Real.pi / 2) (α + 3 * Real.pi / 2) := by
  constructor
  · rintro ⟨⟨ht, ⟨n₁, h1a, h1b⟩⟩, ⟨_, ⟨n₂, h2a, h2b⟩⟩⟩
    have hneq : n₁ = n₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (show n₁ + 1 ≤ n₂ by omega)
        nlinarith [Real.pi_pos]
      · have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (show n₂ + 1 ≤ n₁ by omega)
        nlinarith [Real.pi_pos]
    subst hneq; exact ⟨ht, ⟨n₁, h2a, h1b⟩⟩
  · rintro ⟨ht, ⟨n, ha, hb⟩⟩
    exact ⟨⟨ht, ⟨n, by linarith, hb⟩⟩, ⟨ht, ⟨n, ha, by linarith⟩⟩⟩

/-- Existence of a generic point `x ∈ relintRidge S u₁ u₂` where every touching lattice tile
`w +ᵥ P` has all its active normals at `x - w` lying in `span {u₁, u₂}`. -/
lemma exists_generic_ridge_point {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    {u₁ u₂ x₀ e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁W : e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (he₂W : e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (hW_span : ∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    ∃ x ∈ relintRidge S u₁ u₂,
      ∀ w ∈ lattice b, x - w ∈ convexHull ℝ (S : Set _) →
        ∀ u' ∈ activeNormals S (x - w), u' ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := by
  classical
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have h10 : (1 : Fin (k + 2)) ≠ 0 := fun h => by have := congr_arg Fin.val h; simp at this
  let s01 : Set (Fin (k + 2)) := {0, 1}
  let f01 : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) := fun i => if i = 0 then e₁ else e₂
  have horth : Orthonormal ℝ (s01.domRestrict f01) := by
    constructor
    · rintro ⟨i, hi⟩; rcases hi with rfl | rfl
      · simpa [f01] using he₁
      · simpa [f01, h10] using he₂
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
      have hne' : i ≠ j := fun h => hne (Subtype.ext h)
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hne' rfl).elim
      · simpa [f01, h10] using he₁₂
      · simpa [f01, h10] using (real_inner_comm e₁ e₂ ▸ he₁₂)
      · exact (hne' rfl).elim
  obtain ⟨e, he⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he0 : e 0 = e₁ := by simpa [f01] using he 0 (Set.mem_insert _ _)
  have he1 : e 1 = e₂ := by simpa [f01, h10] using he 1 (Set.mem_insert_of_mem _ rfl)
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    { toFun := fun z => ∑ j : Fin k, z j • e j.succ.succ
      map_add' := fun z₁ z₂ => by
        change ∑ j : Fin k, (z₁ j + z₂ j) • e j.succ.succ = _; simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        change ∑ j : Fin k, (r * z j) • e j.succ.succ = r • ∑ j : Fin k, z j • e j.succ.succ
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [smul_smul] }
  have hL_orth_e : ∀ z, ⟪e₁, L z⟫ = 0 ∧ ⟪e₂, L z⟫ = 0 := fun z => by
    constructor
    · change ⟪e₁, ∑ j : Fin k, z j • e j.succ.succ⟫ = 0
      rw [inner_sum, ← he0]; refine Finset.sum_eq_zero fun j _ => by
        rw [inner_smul_right, e.orthonormal.2 (Fin.succ_ne_zero _).symm, mul_zero]
    · change ⟪e₂, ∑ j : Fin k, z j • e j.succ.succ⟫ = 0
      rw [inner_sum, ← he1]; refine Finset.sum_eq_zero fun j _ => by
        have hne : (1 : Fin (k + 2)) ≠ j.succ.succ := fun h => by have := congr_arg Fin.val h; simp at this
        rw [inner_smul_right, e.orthonormal.2 hne, mul_zero]
  have hL_norm : ∀ z, ‖L z‖ = ‖z‖ := fun z => by
    have hsq : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      change ⟪∑ j : Fin k, z j • e j.succ.succ, ∑ j : Fin k, z j • e j.succ.succ⟫ = _
      rw [sum_inner]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
          e.orthonormal.1 _, one_pow, mul_one, Real.norm_eq_abs, sq_abs, sq]
      · intro j' _ hne
        rw [real_inner_smul_left, inner_smul_right,
          e.orthonormal.2 (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hne.symm)), mul_zero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    nlinarith [norm_nonneg (L z), norm_nonneg z]
  obtain ⟨r, hr, hball⟩ := relintRidge_ball_orth h0 hx₀
  obtain ⟨R, hR⟩ := (S.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall 0
  let V_G := (finite_lattice_inter_closedBall b (2 * R + 1)).toFinset
  let H_out := (facetNormals S).filter (fun u' => u' ∉ W)
  let A : (EuclideanSpace ℝ (Fin (k + 2)) × EuclideanSpace ℝ (Fin (k + 2))) → Set (EuclideanSpace ℝ (Fin k)) :=
    fun p => {z | ⟪p.2, x₀ + L z - p.1⟫ = 1}
  have hA_cl : ∀ p ∈ V_G ×ˢ H_out, IsClosed (A p) := fun p _ =>
    isClosed_eq ((innerSL ℝ p.2).continuous.comp
      ((continuous_const.add L.toContinuousLinearMap.continuous).sub continuous_const)) continuous_const
  have hA_int : ∀ p ∈ V_G ×ˢ H_out, interior (A p) = ∅ := by
    intro p hp
    have hp_notW : p.2 ∉ W := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hex_j : ∃ j : Fin k, ⟪p.2, e j.succ.succ⟫ ≠ 0 := by
      by_contra hall; push Not at hall; apply hp_notW
      have hrep := e.sum_repr' p.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, he0, Fin.succ_zero_eq_one, he1] at hrep
      have hrest : ∑ j : Fin k, ⟪e j.succ.succ, p.2⟫ • e j.succ.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [real_inner_comm, hall j, zero_smul]
      rw [hrest, add_zero] at hrep; rw [← hrep]
      exact Submodule.add_mem W (Submodule.smul_mem W _ he₁W) (Submodule.smul_mem W _ he₂W)
    obtain ⟨j, hj⟩ := hex_j
    rw [Set.eq_empty_iff_forall_notMem]; intro z hz
    obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
    set dj : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (ρ / 2)
    have hdj_norm : ‖dj‖ = ρ / 2 := by
      dsimp only [dj]; rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
    have hz1_mem : z ∈ A p := interior_subset hz
    have hz1 : ⟪p.2, x₀ + L z - p.1⟫ = 1 := hz1_mem
    have hz2_mem : z + dj ∈ A p := interior_subset (hB (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hdj_norm]; linarith))
    have hz2 : ⟪p.2, x₀ + L (z + dj) - p.1⟫ = 1 := hz2_mem
    have hLdj : L dj = (ρ / 2) • e j.succ.succ := by
      change ∑ i : Fin k, (EuclideanSpace.single j (ρ / 2)) i • e i.succ.succ = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    have hdiff : ⟪p.2, x₀ + L (z + dj) - p.1⟫ - ⟪p.2, x₀ + L z - p.1⟫ = (ρ / 2) * ⟪p.2, e j.succ.succ⟫ := by
      rw [map_add, hLdj, ← inner_sub_right]
      rw [show x₀ + (L z + (ρ / 2) • e j.succ.succ) - p.1 - (x₀ + L z - p.1) = (ρ / 2) • e j.succ.succ by abel,
        inner_smul_right]
    exact hj ((mul_eq_zero.mp (by linarith : (ρ / 2) * ⟪p.2, e j.succ.succ⟫ = 0)).resolve_left (half_pos hρ).ne')
  obtain ⟨z, hz_ball, hz_not⟩ := exists_mem_open_not_mem_finset_closed_empty_interior
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩ (V_G ×ˢ H_out) A hA_cl hA_int
  have hz_orth : ∀ w ∈ W, ⟪w, L z⟫ = 0 := fun w hw => by
    rw [hW_span w hw, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (hL_orth_e z).1, (hL_orth_e z).2]; ring
  have hx_rel : x₀ + L z ∈ relintRidge S u₁ u₂ :=
    hball (L z) (hz_orth u₁ (Submodule.subset_span (Set.mem_insert _ _)))
      (hz_orth u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      (by rw [hL_norm]; simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
  refine ⟨x₀ + L z, hx_rel, fun w hwL hxwP u' hu' => ?_⟩
  by_contra hnotW
  have hw_norm : ‖w‖ ≤ 2 * R + 1 := by
    have h1 : ‖x₀ + L z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx_rel.1
    have h2 : ‖x₀ + L z - w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxwP
    rw [show w = (x₀ + L z) - (x₀ + L z - w) by abel]; linarith [norm_sub_le (x₀ + L z) (x₀ + L z - w)]
  exact hz_not (w, u') (Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hwL, hw_norm⟩,
    Finset.mem_filter.mpr ⟨(mem_activeNormals.mp hu').1, hnotW⟩⟩) (mem_activeNormals.mp hu').2

/-- Helper classifying the active belt normals of a boundary point `y ∈ P \ interior P`
whose active normals all lie in a 2D belt plane `W`. -/
lemma belt_active_singleton_or_consec {k m : ℕ} (hm : 2 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2)))}
    {e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hW_span : ∀ w ∈ W, w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    {u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2))} {θ : Fin (2 * m) → ℝ}
    (hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ ∃ j, u j = w)
    (hu_neg : ∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j)
    (hθ_eq : ∀ j, θ j = planeAng e₁ e₂ (u j))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    {y : EuclideanSpace ℝ (Fin (k + 2))} (hyP : y ∈ convexHull ℝ (S : Set _))
    (hy_act_ne : (activeNormals S y).Nonempty)
    (hy_act_W : ∀ u' ∈ activeNormals S y, u' ∈ W) :
    (∃ j : Fin (2 * m), activeNormals S y = {u j}) ∨
    (∃ j : Fin (2 * m), activeNormals S y = {u j, u ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩}) := by
  classical
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hu_mem : ∀ j, u j ∈ facetNormals S ∧ u j ∈ W := fun j => (hu_surj (u j)).mpr ⟨j, rfl⟩
  have hu_ne0 : ∀ j, u j ≠ 0 := fun j => facetNormal_ne_zero (Nat.succ_pos _) (hu_mem j).1
  obtain ⟨ua, hua⟩ := hy_act_ne
  obtain ⟨ja, rfl⟩ := (hu_surj ua).mp ⟨(mem_activeNormals.mp hua).1, hy_act_W ua hua⟩
  by_cases hex2 : ∃ ub ∈ activeNormals S y, ub ≠ u ja
  · obtain ⟨ub, hub, hne_ab⟩ := hex2
    obtain ⟨jb, rfl⟩ := (hu_surj ub).mp ⟨(mem_activeNormals.mp hub).1, hy_act_W ub hub⟩
    have hnotopp : u jb ≠ -u ja := facetNormal_ne_neg_of_active hub hua
    have hdet_ne : det2 e₁ e₂ (u ja) (u jb) ≠ 0 := by
      intro h0'
      rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem ja).2) (hu_ne0 ja)
        (hW_span _ (hu_mem jb).2) (hu_ne0 jb), ← hθ_eq, ← hθ_eq] at h0'
      have hsin0 : Real.sin (θ jb - θ ja) = 0 := (mul_eq_zero.mp h0').resolve_left
        (mul_ne_zero (norm_ne_zero_iff.mpr (hu_ne0 ja)) (norm_ne_zero_iff.mpr (hu_ne0 jb)))
      have h1 := planeAng_mem_Ico e₁ e₂ (u ja); rw [← hθ_eq] at h1
      have h2 := planeAng_mem_Ico e₁ e₂ (u jb); rw [← hθ_eq] at h2
      rw [Real.sin_eq_zero_iff] at hsin0; obtain ⟨n, hn⟩ := hsin0
      have hnc : n = -1 ∨ n = 0 ∨ n = 1 := by
        by_contra hnot'; push Not at hnot'
        rcases (show n ≤ -2 ∨ 2 ≤ n by omega) with hle2 | hge2
        · have : (n : ℝ) ≤ -2 := by exact_mod_cast hle2
          nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
        · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge2
          nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      have hopp_of_pi : ∀ a b : Fin (2 * m), θ b - θ a = Real.pi → u b = -u a := fun a b hpi => by
        have ha_lt : a.1 < m := by
          by_contra hge; push Not at hge
          have ha' : a = ⟨(a.1 - m) + m, by omega⟩ := Fin.ext (by have := a.2; dsimp only; omega)
          have hge_pi : Real.pi ≤ θ a := by
            have h0le : 0 ≤ θ ⟨a.1 - m, by have := a.2; omega⟩ := by rw [hθ_eq]; exact (planeAng_mem_Ico e₁ e₂ _).1
            rw [ha', hθ_high ⟨a.1 - m, by have := a.2; omega⟩]; linarith
          have hb_lt := planeAng_mem_Ico e₁ e₂ (u b); rw [← hθ_eq] at hb_lt; linarith [hb_lt.2]
        have hb_eq : b = oppIdx a := hθ_strict.injective (by
          have ho : oppIdx a = ⟨a.1 + m, by omega⟩ := Fin.ext (by dsimp only [oppIdx]; exact Nat.mod_eq_of_lt (by omega))
          have hθo : θ (oppIdx a) = θ ⟨a.1 + m, by omega⟩ := congr_arg θ ho
          rw [hθo, hθ_high ⟨a.1, ha_lt⟩]; linarith)
        rw [hb_eq, hu_neg]
      rcases hnc with rfl | rfl | rfl
      · push_cast at hn; apply hnotopp; rw [hopp_of_pi jb ja (by linarith), neg_neg]
      · push_cast at hn; exact hne_ab (by rw [hθ_strict.injective (by linarith : θ jb = θ ja)])
      · push_cast at hn; exact hnotopp (hopp_of_pi ja jb (by linarith))
    have hW_sub : W ≤ Submodule.span ℝ ({u ja, u jb} : Set _) := by
      intro z hzW; rw [Submodule.mem_span_pair]
      set D := det2 e₁ e₂ (u ja) (u jb)
      refine ⟨det2 e₁ e₂ z (u jb) / D, det2 e₁ e₂ (u ja) z / D, ?_⟩
      have h1 : det2 e₁ e₂ z (u jb) / D * ⟪e₁, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₁, u jb⟫ = ⟪e₁, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]; dsimp only [D, det2]; ring
      have h2 : det2 e₁ e₂ z (u jb) / D * ⟪e₂, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₂, u jb⟫ = ⟪e₂, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]; dsimp only [D, det2]; ring
      calc (det2 e₁ e₂ z (u jb) / D) • u ja + (det2 e₁ e₂ (u ja) z / D) • u jb
          = (det2 e₁ e₂ z (u jb) / D) • (⟪e₁, u ja⟫ • e₁ + ⟪e₂, u ja⟫ • e₂) +
            (det2 e₁ e₂ (u ja) z / D) • (⟪e₁, u jb⟫ • e₁ + ⟪e₂, u jb⟫ • e₂) := by
              rw [← hW_span (u ja) (hu_mem ja).2, ← hW_span (u jb) (hu_mem jb).2]
        _ = (det2 e₁ e₂ z (u jb) / D * ⟪e₁, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₁, u jb⟫) • e₁ +
            (det2 e₁ e₂ z (u jb) / D * ⟪e₂, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₂, u jb⟫) • e₂ := by module
        _ = z := by rw [h1, h2, ← hW_span z hzW]
    have hpair := active_eq_pair_of_finrank_two (Nat.succ_pos _) hua hub hne_ab.symm
      (fun u' hu' => hW_sub (hy_act_W u' hu'))
    have hset_eq : activeNormals S y = {u ja, u jb} := by
      ext u'; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hpair u', fun h => by rcases h with rfl | rfl <;> assumption⟩
    have hy_rel : y ∈ relintRidge S (u ja) (u jb) := by
      refine ⟨hyP, (mem_activeNormals.mp hua).2, (mem_activeNormals.mp hub).2, fun u' hu' h1' h2' => ?_⟩
      refine lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hyP u' hu') fun heq => ?_
      have hm' : u' ∈ activeNormals S y := mem_activeNormals.mpr ⟨hu', heq⟩
      rw [hset_eq, Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl; exact h1' rfl; exact h2' rfl
    have hdet_pos : ∀ p q : Fin (2 * m),
        (0 < θ q - θ p ∧ θ q - θ p < Real.pi) ∨
        (0 < θ q + 2 * Real.pi - θ p ∧ θ q + 2 * Real.pi - θ p < Real.pi) →
        0 < det2 e₁ e₂ (u p) (u q) := by
      intro p q hc
      rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem p).2) (hu_ne0 p)
        (hW_span _ (hu_mem q).2) (hu_ne0 q), ← hθ_eq, ← hθ_eq]
      have hs : 0 < Real.sin (θ q - θ p) := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
        · rw [← Real.sin_add_two_pi (θ q - θ p), show θ q - θ p + 2 * Real.pi = θ q + 2 * Real.pi - θ p by ring]
          exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      exact mul_pos (mul_pos (norm_pos_iff.mpr (hu_ne0 p)) (norm_pos_iff.mpr (hu_ne0 q))) hs
    have hstep : ∀ a b : Fin (2 * m), y ∈ relintRidge S (u a) (u b) →
        0 < det2 e₁ e₂ (u a) (u b) → b = nextIdx a := by
      intro a b hrel hdet; by_contra hneb
      set a1 := nextIdx a
      have hsin : 0 < Real.sin (θ b - θ a) := by
        rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem a).2) (hu_ne0 a)
          (hW_span _ (hu_mem b).2) (hu_ne0 b), ← hθ_eq, ← hθ_eq] at hdet
        nlinarith [mul_pos (norm_pos_iff.mpr (hu_ne0 a)) (norm_pos_iff.mpr (hu_ne0 b))]
      have hm1 := planeAng_mem_Ico e₁ e₂ (u a); rw [← hθ_eq] at hm1
      have hm2 := planeAng_mem_Ico e₁ e₂ (u b); rw [← hθ_eq] at hm2
      have hdet1 : 0 < det2 e₁ e₂ (u a) (u a1) := by
        by_cases hlast : a.1 + 1 < 2 * m
        · have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt hlast
          have hlt : θ a < θ a1 := hθ_strict (by change a.1 < a1.1; omega)
          have hdiff : θ a1 - θ a < Real.pi := by
            by_cases ham : a.1 < m
            · have hlt' : a1 < ⟨a.1 + m, by omega⟩ := by change a1.1 < a.1 + m; omega
              have h1 := hθ_strict hlt'; rw [hθ_high ⟨a.1, ham⟩] at h1; linarith
            · have ha_lt := a.2
              have ha' : a = ⟨(a.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hge : Real.pi ≤ θ a := by
                have h0le : 0 ≤ θ ⟨a.1 - m, by omega⟩ := by rw [hθ_eq]; exact (planeAng_mem_Ico e₁ e₂ _).1
                rw [ha', hθ_high ⟨a.1 - m, by omega⟩]; linarith
              have hm3 := planeAng_mem_Ico e₁ e₂ (u a1); rw [← hθ_eq] at hm3; linarith [hm3.2]
          exact hdet_pos a a1 (Or.inl ⟨by linarith, hdiff⟩)
        · have ha1_0 : a1 = ⟨0, by omega⟩ := Fin.ext (by
            have := a.2; dsimp only [a1, nextIdx]; rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self])
          have hge : Real.pi < θ a := by
            have ha_lt := a.2
            have h1 := hθ_strict (show (⟨m, by omega⟩ : Fin (2 * m)) < a by change m < a.1; omega)
            have hm_eq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hm_eq, hθ_high ⟨0, by omega⟩, hθ0, zero_add] at h1; exact h1
          rw [ha1_0]; exact hdet_pos a ⟨0, by omega⟩ (Or.inr ⟨by linarith [hθ0, hm1.2], by linarith [hθ0]⟩)
      have hdet2 : 0 < det2 e₁ e₂ (u a1) (u b) := by
        by_cases hle : θ a ≤ θ b
        · have hlt_pi : θ b - θ a < Real.pi := by
            by_contra hge; push Not at hge
            linarith [sin_nonpos_of_pi_le hge (by linarith [hm1.1, hm2.2])]
          have ha_lt_b : a < b := hθ_strict.lt_iff_lt.mp (lt_of_le_of_ne hle fun h => by
            rw [h, sub_self, Real.sin_zero] at hsin; exact lt_irrefl _ hsin)
          have hlast : a.1 + 1 < 2 * m := lt_of_le_of_lt ha_lt_b b.2
          have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt hlast
          have ha1_lt_b : a1 < b := lt_of_le_of_ne (by change a1.1 ≤ b.1; have : a.1 < b.1 := ha_lt_b; omega) (fun h => hneb h.symm)
          exact hdet_pos a1 b (Or.inl ⟨by linarith [hθ_strict ha1_lt_b], by linarith [hθ_strict (show a < a1 by change a.1 < a1.1; omega)]⟩)
        · push Not at hle
          have hlt_pi : θ b + 2 * Real.pi - θ a < Real.pi := by
            by_contra hge; push Not at hge
            have h1 := sin_nonpos_of_pi_le hge (by linarith [hm1.1, hm2.2])
            rw [show θ b + 2 * Real.pi - θ a = (θ b - θ a) + 2 * Real.pi by ring, Real.sin_add_two_pi] at h1; linarith
          by_cases hlast : a.1 + 1 < 2 * m
          · have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt hlast
            have hm3 := planeAng_mem_Ico e₁ e₂ (u a1); rw [← hθ_eq] at hm3
            exact hdet_pos a1 b (Or.inr ⟨by linarith [hm2.1, hm3.2], by linarith [hθ_strict (show a < a1 by change a.1 < a1.1; omega)]⟩)
          · have ha1_0 : a1 = ⟨0, by omega⟩ := Fin.ext (by
              have := a.2; dsimp only [a1, nextIdx]; rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self])
            have ha1_lt_b : a1 < b := by rw [ha1_0]; exact Nat.pos_of_ne_zero (fun h => hneb (by rw [ha1_0]; exact Fin.ext h))
            have hθa1_0 : θ a1 = 0 := by rw [ha1_0, hθ0]
            exact hdet_pos a1 b (Or.inl ⟨by linarith [hθ_strict ha1_lt_b, hθa1_0], by linarith [hm1.2, hθa1_0]⟩)
      exact no_belt_normal_between (Nat.succ_pos _) h0
        (fun z hz => hW_span z (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hu_mem a).2
          · exact (hu_mem b).2
          · exact (hu_mem a1).2))
        (hu_mem a).1 (hu_mem b).1 (hu_mem a1).1 hrel hdet hdet1 hdet2
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hEq := hstep jb ja ⟨hy_rel.1, hy_rel.2.2.1, hy_rel.2.1, fun u' hu' h1' h2' => hy_rel.2.2.2 u' hu' h2' h1'⟩
        (by dsimp only [det2] at hneg ⊢; linarith)
      exact Or.inr ⟨jb, by rw [hset_eq, Finset.pair_comm, hEq]⟩
    · exact Or.inr ⟨ja, by rw [hset_eq, hstep ja jb hy_rel hpos]⟩
  · push Not at hex2
    exact Or.inl ⟨ja, by ext u'; simp only [Finset.mem_singleton]; exact ⟨fun h => hex2 u' h, fun h => h ▸ hua⟩⟩

/-- Wrapping a real angle into `[0, 2π)`. -/
noncomputable def wrap2pi (s : ℝ) : ℝ :=
  s - (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

lemma wrap2pi_mem (s : ℝ) : wrap2pi s ∈ Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨?_, ?_⟩
  · have := Int.floor_le (s / (2 * Real.pi)); rw [le_div_iff₀ h2pi] at this; dsimp only [wrap2pi]; linarith
  · have := Int.lt_floor_add_one (s / (2 * Real.pi)); rw [div_lt_iff₀ h2pi] at this; dsimp only [wrap2pi]; linarith

lemma wrap2pi_mem_arcOpen (a b s : ℝ) :
    wrap2pi s ∈ arcOpen a b ↔ ∃ n : ℤ, s + (n : ℝ) * (2 * Real.pi) ∈ Ioo a b :=
  ⟨fun ⟨_, ⟨n, h1, h2⟩⟩ => ⟨n - ⌊s / (2 * Real.pi)⌋, by push_cast; dsimp only [wrap2pi] at h1; linarith,
    by push_cast; dsimp only [wrap2pi] at h2; linarith⟩,
   fun ⟨n, h1, h2⟩ => ⟨wrap2pi_mem s, ⟨n + ⌊s / (2 * Real.pi)⌋, by push_cast; dsimp only [wrap2pi]; linarith,
    by push_cast; dsimp only [wrap2pi]; linarith⟩⟩⟩

lemma cos_wrap2pi_sub (s α : ℝ) : Real.cos (wrap2pi s - α) = Real.cos (s - α) := by
  rw [show wrap2pi s - α = (s - α) + (-⌊s / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by
    dsimp only [wrap2pi]; push_cast; ring, Real.cos_add_int_mul_two_pi]

lemma cos_eq_zero_iff_int (x : ℝ) : Real.cos x = 0 ↔ ∃ n : ℤ, x = ((2 * n + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
  rw [← Real.sin_add_pi_div_two, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast; linarith
  · rintro ⟨n, hn⟩; refine ⟨n + 1, ?_⟩; push_cast at hn ⊢; linarith

/-- Angle-gap and endpoint-detection toolkit for a centrally symmetric `2m`-gon. -/
lemma belt_circle_angle_helpers {m : ℕ} (hm : 2 ≤ m)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j)) :
    ∃ δ₀ > 0, (∀ j, 2 * δ₀ ≤ Δ j) ∧ (∀ j, Δ j + 2 * δ₀ ≤ Real.pi) ∧
      (∀ (a b : Fin (2 * m)) (k' : ℤ),
        |θ a - θ b - (k' : ℝ) * Real.pi| = 0 ∨ 2 * δ₀ ≤ |θ a - θ b - (k' : ℝ) * Real.pi|) ∧
      (∀ (a b : Fin (2 * m)) (q : ℤ), θ a + (q : ℝ) * (2 * Real.pi) = θ b → a = b) ∧
      (∀ a : Fin (2 * m), ∃ q : ℤ,
        θ a + Real.pi = θ ⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ + (q : ℝ) * (2 * Real.pi)) ∧
      (∀ (j r₁ : Fin (2 * m)) (a' b' : ℝ),
        (∃ q : ℤ, a' = θ r₁ + Real.pi / 2 + (q : ℝ) * (2 * Real.pi)) →
        wrap2pi (θ j + 3 * Real.pi / 2 + δ₀) ∈ arcOpen a' b' →
        wrap2pi (θ j + 3 * Real.pi / 2 - δ₀) ∉ arcOpen a' b' →
        r₁ = ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∧
      (∀ (j r₂ : Fin (2 * m)) (a' b' : ℝ),
        (∃ q : ℤ, b' = θ r₂ + 3 * Real.pi / 2 + (q : ℝ) * (2 * Real.pi)) →
        wrap2pi (θ j + Real.pi / 2 - δ₀) ∈ arcOpen a' b' →
        wrap2pi (θ j + Real.pi / 2 + δ₀) ∉ arcOpen a' b' →
        r₂ = ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∧
      (∀ (j : Fin (2 * m)) (c : ℤ) (sgn : ℝ), (sgn = δ₀ ∨ sgn = -δ₀) →
        ∀ r : Fin (2 * m), Real.cos (wrap2pi (θ j + ((2 * c + 1 : ℤ) : ℝ) * (Real.pi / 2) + sgn) - θ r) ≠ 0) := by
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * m))) Δ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δ₀ : ℝ := Δ j_min / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (hΔ_pos j_min)
  have h2δ_le : ∀ j, 2 * δ₀ ≤ Δ j := fun j => by dsimp only [δ₀]; linarith [hj_min j (Finset.mem_univ j)]
  have hΔ_add_2δ : ∀ j : Fin (2 * m), Δ j + 2 * δ₀ ≤ Real.pi := fun j => by
    have hlow : ∀ i : Fin m, Δ ⟨i.1, by omega⟩ + 2 * δ₀ ≤ Real.pi := fun i => by
      set i' : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hne' : i' ≠ i := fun h => by
        have hv := congr_arg Fin.val h; dsimp only [i'] at hv; have := i.2
        by_cases hl : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, i'} : Finset (Fin m)))
        (fun r _ _ => (hΔ_pos ⟨r.1, by omega⟩).le)
      rw [Finset.sum_pair hne'.symm, hΔ_sum] at hsum
      linarith [h2δ_le ⟨i'.1, by omega⟩]
    by_cases hj : j.1 < m
    · exact hlow ⟨j.1, hj⟩
    · have hj_lt := j.2
      have h1 : Δ j = Δ (oppIdx ⟨j.1 - m, by omega⟩) :=
        congr_arg Δ (Fin.ext (by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1, hΔ_opp]; exact hlow ⟨j.1 - m, by omega⟩
  have hθ_opp_mod : ∀ a : Fin (2 * m), ∃ q : ℤ, θ a + Real.pi = θ (oppIdx a) + (q : ℝ) * (2 * Real.pi) := fun a => by
    by_cases ha : a.1 < m
    · refine ⟨0, ?_⟩
      have ho : θ (oppIdx a) = θ ⟨a.1 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [oppIdx]; exact Nat.mod_eq_of_lt (by omega)))
      rw [ho, hθ_high ⟨a.1, ha⟩]; simp
    · refine ⟨1, ?_⟩; have ha_lt := a.2
      have ho : θ (oppIdx a) = θ ⟨a.1 - m, by omega⟩ := congr_arg θ (Fin.ext (by
        dsimp only [oppIdx]; rw [show a.1 + m = (a.1 - m) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
      have ha_eq : θ a = θ ⟨(a.1 - m) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
      rw [ho, ha_eq, hθ_high ⟨a.1 - m, by omega⟩]; push_cast; ring
  have hθ_mod_2pi : ∀ (a b : Fin (2 * m)) (q : ℤ), θ a + (q : ℝ) * (2 * Real.pi) = θ b → a = b := by
    intro a b q heq; have h1 := hθ_mem a; have h2 := hθ_mem b
    have hq0 : q = 0 := by
      by_contra hne'; rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
        nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      · have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
    rw [hq0, Int.cast_zero, zero_mul, add_zero] at heq; exact hθ_strict.injective heq
  have hθ_pi_gap : ∀ (a b : Fin (2 * m)) (k' : ℤ),
      |θ a - θ b - (k' : ℝ) * Real.pi| = 0 ∨ 2 * δ₀ ≤ |θ a - θ b - (k' : ℝ) * Real.pi| := by
    intro a b k'
    have hex_b' : ∃ b' : Fin (2 * m), ∃ q : ℤ, θ b + (k' : ℝ) * Real.pi = θ b' + (q : ℝ) * (2 * Real.pi) := by
      rcases Int.even_or_odd k' with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨b, q, by rw [hq]; push_cast; ring⟩
      · obtain ⟨q₀, hq₀⟩ := hθ_opp_mod b
        exact ⟨oppIdx b, q + q₀, by rw [hq]; push_cast; linarith⟩
    obtain ⟨b', q, hb'⟩ := hex_b'
    rw [show θ a - θ b - (k' : ℝ) * Real.pi = θ a - θ b' - (q : ℝ) * (2 * Real.pi) by linarith]
    have h1 := hθ_mem a; have h2 := hθ_mem b'
    by_cases hq0 : q = 0
    · rw [hq0, Int.cast_zero, zero_mul, sub_zero]
      by_cases heq : a = b'
      · rw [heq, sub_self, abs_zero]; exact Or.inl rfl
      · refine Or.inr ?_; rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hθ_le : θ (nextIdx a) ≤ θ b' := hθ_strict.monotone (by
            change (a.1 + 1) % (2 * m) ≤ b'.1; rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hlt b'.2)]; exact hlt)
          have hΔa := (hθ_next a).1 (lt_of_le_of_lt hlt b'.2)
          rw [abs_of_neg (by linarith [hθ_strict hlt])]; linarith [h2δ_le a]
        · have hθ_le : θ (nextIdx b') ≤ θ a := hθ_strict.monotone (by
            change (b'.1 + 1) % (2 * m) ≤ a.1; rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hgt a.2)]; exact hgt)
          have hΔb := (hθ_next b').1 (lt_of_le_of_lt hgt a.2)
          rw [abs_of_pos (by linarith [hθ_strict hgt])]; linarith [h2δ_le b']
    · refine Or.inr ?_
      set lastIdx : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      have ha_le : θ a ≤ θ lastIdx := hθ_strict.monotone (by have := a.2; change a.1 ≤ 2 * m - 1; omega)
      have hb'_le : θ b' ≤ θ lastIdx := hθ_strict.monotone (by have := b'.2; change b'.1 ≤ 2 * m - 1; omega)
      have hΔlast : Δ lastIdx = 2 * Real.pi - θ lastIdx := by
        have h2m := (hθ_next lastIdx).2 (by dsimp only [lastIdx]; omega)
        have h0' : θ ⟨(lastIdx.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ ⟨0, by omega⟩ :=
          congr_arg θ (Fin.ext (by dsimp only [lastIdx]; rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]))
        rw [h0', hθ0] at h2m; linarith
      rcases lt_or_gt_of_ne hq0 with hqn | hqp
      · have hq1 : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
        rw [abs_of_pos (by nlinarith [Real.pi_pos, h1.1, h2.2])]
        nlinarith [Real.pi_pos, h1.1, hb'_le, hΔlast, h2δ_le lastIdx]
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        rw [abs_of_neg (by nlinarith [Real.pi_pos, h1.2, h2.1])]
        nlinarith [Real.pi_pos, h2.1, ha_le, hΔlast, h2δ_le lastIdx]
  refine ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, hθ_pi_gap, hθ_mod_2pi, hθ_opp_mod, ?_, ?_, ?_⟩
  · intro j r₁ a' b' ⟨q₁, ha'⟩ hin hout
    rw [wrap2pi_mem_arcOpen] at hin hout; obtain ⟨n, hna, hnb⟩ := hin
    have hna_le : θ j + 3 * Real.pi / 2 - δ₀ + (n : ℝ) * (2 * Real.pi) ≤ a' := by
      by_contra hgt; push Not at hgt; exact hout ⟨n, hgt, by linarith⟩
    have hclose : |θ j - θ r₁ - ((2 * (q₁ - n) - 1 : ℤ) : ℝ) * Real.pi| ≤ δ₀ := by
      rw [abs_le]; push_cast; constructor <;> linarith
    rcases hθ_pi_gap j r₁ (2 * (q₁ - n) - 1) with h0' | hge
    · have heq := abs_eq_zero.mp h0'; obtain ⟨q_opp, hq_opp⟩ := hθ_opp_mod j
      exact (hθ_mod_2pi (oppIdx j) r₁ (q_opp - (q₁ - n)) (by push_cast at heq ⊢; linarith)).symm
    · linarith
  · intro j r₂ a' b' ⟨q₂, hb'⟩ hin hout
    rw [wrap2pi_mem_arcOpen] at hin hout; obtain ⟨n, hna, hnb⟩ := hin
    have hnb_ge : b' ≤ θ j + Real.pi / 2 + δ₀ + (n : ℝ) * (2 * Real.pi) := by
      by_contra hlt; push Not at hlt; exact hout ⟨n, by linarith, hlt⟩
    have hclose : |θ j - θ r₂ - ((2 * (q₂ - n) + 1 : ℤ) : ℝ) * Real.pi| ≤ δ₀ := by
      rw [abs_le]; push_cast; constructor <;> linarith
    rcases hθ_pi_gap j r₂ (2 * (q₂ - n) + 1) with h0' | hge
    · have heq := abs_eq_zero.mp h0'; obtain ⟨q_opp, hq_opp⟩ := hθ_opp_mod j
      exact (hθ_mod_2pi (oppIdx j) r₂ (q_opp - (q₂ - n) - 1) (by push_cast at heq ⊢; linarith)).symm
    · linarith
  · intro j c sgn hsgn r
    rw [cos_wrap2pi_sub, ne_eq, cos_eq_zero_iff_int]; rintro ⟨n, hn⟩
    have heq : θ j - θ r - ((n - c : ℤ) : ℝ) * Real.pi = -sgn := by push_cast at hn ⊢; linarith
    rcases hθ_pi_gap j r (n - c) with h0' | hge
    · rw [heq, abs_neg] at h0'
      rcases hsgn with rfl | rfl
      · rw [abs_of_pos hδ₀_pos] at h0'; linarith
      · rw [abs_neg, abs_of_pos hδ₀_pos] at h0'; linarith
    · rw [heq, abs_neg] at hge
      rcases hsgn with rfl | rfl
      · rw [abs_of_pos hδ₀_pos] at hge; linarith
      · rw [abs_neg, abs_of_pos hδ₀_pos] at hge; linarith

/-- Single CCW-neighbor step for a 2D circle tiling by cones of a `2m`-gon. -/
lemma belt_circle_ccw_step {m : ℕ} (hm : 2 ≤ m)
    {ι : Type*} [DecidableEq ι] (V_x : Finset ι)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j))
    (openArc : ι → Set ℝ)
    (hopenArc_disj : ∀ w₁ ∈ V_x, ∀ w₂ ∈ V_x, w₁ ≠ w₂ → Disjoint (openArc w₁) (openArc w₂))
    (hopenArc_cov : ∀ t ∈ Ico 0 (2 * Real.pi), (∀ j : Fin (2 * m), Real.cos (t - θ j) ≠ 0) →
      ∃ w ∈ V_x, t ∈ openArc w)
    (hopenArc_class : ∀ w ∈ V_x,
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) ∨
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)))
    {w : ι} (hw : w ∈ V_x) (j : Fin (2 * m))
    (hw_arc : openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) ∨
      openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) :
    let opp : Fin (2 * m) := ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
    let prev : Fin (2 * m) := ⟨(opp.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    ∃ w' ∈ V_x, openArc w' = arcOpen (θ opp + Real.pi / 2) (θ opp + 3 * Real.pi / 2) ∨
      openArc w' = arcOpen (θ prev + Δ prev + Real.pi / 2) (θ prev + 3 * Real.pi / 2) := by
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun r => ⟨(r.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun r => ⟨(r.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin (2 * m) → Fin (2 * m) := fun r => ⟨(r.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ r : Fin (2 * m), nextIdx (prevIdx r) = r := fun r => Fin.ext (by
    have := r.2; dsimp only [nextIdx, prevIdx]
    rw [show ((r.1 + 2 * m - 1) % (2 * m) + 1) % (2 * m) = (r.1 + 2 * m - 1 + 1) % (2 * m) by simp [Nat.add_mod],
      show r.1 + 2 * m - 1 + 1 = r.1 + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2])
  have hnext_inj : Function.Injective nextIdx := fun a b hab => by
    have ha := a.2; have hb := b.2; have h := congr_arg Fin.val hab; dsimp only [nextIdx] at h
    apply Fin.ext; by_cases h1 : a.1 + 1 < 2 * m <;> by_cases h2 : b.1 + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, show b.1 + 1 = 2 * m by omega, Nat.mod_self] at h; omega
    · rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  obtain ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, _, _, _, hleft_detect, _, hncos_shift⟩ :=
    belt_circle_angle_helpers hm θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_opp hΔ_sum hθ_next
  have hδ₀_lt_pi : δ₀ < Real.pi := by linarith [h2δ_le ⟨0, by omega⟩, hΔ_lt ⟨0, by omega⟩]
  have hC_end : ∀ r : Fin (2 * m), ∃ q : ℤ, θ r + Δ r + Real.pi / 2 = θ (nextIdx r) + Real.pi / 2 + (q : ℝ) * (2 * Real.pi) := fun r => by
    by_cases hlast : r.1 + 1 < 2 * m
    · exact ⟨0, by rw [(hθ_next r).1 hlast]; simp⟩
    · exact ⟨1, by rw [← (hθ_next r).2 hlast]; push_cast; ring⟩
  have hw_in : wrap2pi (θ j + 3 * Real.pi / 2 - δ₀) ∈ openArc w := by
    rcases hw_arc with hE | hC
    · rw [hE, wrap2pi_mem_arcOpen]; exact ⟨0, by simp; linarith, by simp; linarith⟩
    · rw [hC, wrap2pi_mem_arcOpen]
      exact ⟨0, by simp; linarith [hΔ_add_2δ j, hδ₀_pos], by simp; linarith [hδ₀_pos]⟩
  have hncos := hncos_shift j 1 δ₀ (Or.inl rfl)
  rw [show θ j + ((2 * (1 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) + δ₀ = θ j + 3 * Real.pi / 2 + δ₀ by push_cast; ring] at hncos
  obtain ⟨w', hw'Vx, hw'in⟩ := hopenArc_cov _ (wrap2pi_mem _) hncos
  have hw'_ne : w' ≠ w := fun heq => by
    subst heq; rcases hw_arc with hE | hC
    · rw [hE, wrap2pi_mem_arcOpen] at hw'in; obtain ⟨n, h1, h2⟩ := hw'in
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      · simp at h2; linarith
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    · rw [hC, wrap2pi_mem_arcOpen] at hw'in; obtain ⟨n, h1, h2⟩ := hw'in
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos, hΔ_pos j]
      · simp at h2; linarith
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
  have hw'out : wrap2pi (θ j + 3 * Real.pi / 2 - δ₀) ∉ openArc w' :=
    Set.disjoint_left.mp (hopenArc_disj w hw w' hw'Vx hw'_ne.symm) hw_in
  refine ⟨w', hw'Vx, ?_⟩
  rcases hopenArc_class w' hw'Vx with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr] at hw'in hw'out
    have := hleft_detect j r _ _ ⟨0, by simp⟩ hw'in hw'out
    rw [this] at hr; exact Or.inl hr
  · rw [hr] at hw'in hw'out
    have h1 := hleft_detect j (nextIdx r) _ _ (hC_end r) hw'in hw'out
    have hr_eq : r = prevIdx (oppIdx j) := hnext_inj (by rw [h1, hnext_prev])
    rw [hr_eq] at hr; exact Or.inr hr

/-- No-edge-cone + CCW-neighbor lemma for a 2D circle tiling by cones of a `2m`-gon (`m ≥ 4`). -/
lemma belt_circle_ccw_and_no_edge {m : ℕ} (hm4 : 4 ≤ m)
    {ι : Type*} [DecidableEq ι] (V_x : Finset ι) (w₀ : ι) (hw₀ : w₀ ∈ V_x)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j))
    (openArc : ι → Set ℝ)
    (hopenArc_sub : ∀ w ∈ V_x, openArc w ⊆ Ico 0 (2 * Real.pi))
    (hopenArc_disj : ∀ w₁ ∈ V_x, ∀ w₂ ∈ V_x, w₁ ≠ w₂ → Disjoint (openArc w₁) (openArc w₂))
    (hopenArc_cov : ∀ t ∈ Ico 0 (2 * Real.pi), (∀ j : Fin (2 * m), Real.cos (t - θ j) ≠ 0) →
      ∃ w ∈ V_x, t ∈ openArc w)
    (hopenArc_class : ∀ w ∈ V_x,
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) ∨
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)))
    (hw₀_arc : openArc w₀ = arcOpen (θ ⟨0, by omega⟩ + Δ ⟨0, by omega⟩ + Real.pi / 2)
      (θ ⟨0, by omega⟩ + 3 * Real.pi / 2)) :
    ∀ (w : ι) (_ : w ∈ V_x) (j : Fin (2 * m)),
      openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) →
      ∃ w' ∈ V_x,
        openArc w' = arcOpen
          (θ ⟨((j.1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ +
           Δ ⟨((j.1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + Real.pi / 2)
          (θ ⟨((j.1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 3 * Real.pi / 2) := by
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ j : Fin (2 * m), nextIdx (prevIdx j) = j := fun j => Fin.ext (by
    have := j.2; dsimp only [nextIdx, prevIdx]
    rw [show ((j.1 + 2 * m - 1) % (2 * m) + 1) % (2 * m) = (j.1 + 2 * m - 1 + 1) % (2 * m) by simp [Nat.add_mod],
      show j.1 + 2 * m - 1 + 1 = j.1 + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
  obtain ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, _, _, hθ_opp_mod, _, hright_detect, hncos_shift⟩ :=
    belt_circle_angle_helpers (by omega) θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_opp hΔ_sum hθ_next
  have hδ₀_lt_pi : δ₀ < Real.pi := by linarith [h2δ_le ⟨0, by omega⟩, hΔ_lt ⟨0, by omega⟩]
  have hC_end : ∀ r : Fin (2 * m), ∃ q : ℤ, θ r + Δ r + Real.pi / 2 = θ (nextIdx r) + Real.pi / 2 + (q : ℝ) * (2 * Real.pi) := fun r => by
    by_cases hlast : r.1 + 1 < 2 * m
    · exact ⟨0, by rw [(hθ_next r).1 hlast]; simp⟩
    · exact ⟨1, by rw [← (hθ_next r).2 hlast]; push_cast; ring⟩
  have hΔ_mod : ∀ s : Fin (2 * m), Δ s = Δ ⟨s.1 % m, by have := Nat.mod_lt s.1 (show 0 < m by omega); omega⟩ := fun s => by
    by_cases hs : s.1 < m
    · congr 1; exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt hs).symm)
    · have hs_lt := s.2
      have h1 : Δ s = Δ (oppIdx ⟨s.1 - m, by omega⟩) :=
        congr_arg Δ (Fin.ext (by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1, hΔ_opp]; congr 1; apply Fin.ext; dsimp only
      conv_rhs => rw [show s.1 = (s.1 - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hccw := fun (w : ι) (hw : w ∈ V_x) (j : Fin (2 * m)) h =>
    belt_circle_ccw_step (by omega) V_x θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next
      openArc hopenArc_disj hopenArc_cov hopenArc_class hw j h
  have hno_E : ∀ w ∈ V_x, ∀ r : Fin (2 * m), openArc w ≠ arcOpen (θ r + Real.pi / 2) (θ r + 3 * Real.pi / 2) := by
    intro w hw r hE
    have hnot_oppE : ∀ w' ∈ V_x, openArc w' ≠ arcOpen (θ (oppIdx r) + Real.pi / 2) (θ (oppIdx r) + 3 * Real.pi / 2) := by
      intro w' hw' hE'
      have hne_0w : w₀ ≠ w := fun h => by
        rw [← h, hw₀_arc] at hE; have hv := congr_arg volume hE
        rw [volume_arcOpen (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [hΔ_pos ⟨0, by omega⟩, Real.pi_pos]),
          volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
          ENNReal.ofReal_eq_ofReal_iff (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [Real.pi_pos])] at hv
        linarith [hΔ_pos ⟨0, by omega⟩]
      have hne_0w' : w₀ ≠ w' := fun h => by
        rw [← h, hw₀_arc] at hE'; have hv := congr_arg volume hE'
        rw [volume_arcOpen (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [hΔ_pos ⟨0, by omega⟩, Real.pi_pos]),
          volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
          ENNReal.ofReal_eq_ofReal_iff (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [Real.pi_pos])] at hv
        linarith [hΔ_pos ⟨0, by omega⟩]
      have hne_ww' : w ≠ w' := fun h => by
        rw [← h, hE] at hE'
        have hin : wrap2pi (θ r + Real.pi) ∈ arcOpen (θ r + Real.pi / 2) (θ r + 3 * Real.pi / 2) := by
          rw [wrap2pi_mem_arcOpen]; exact ⟨0, by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
        rw [hE', wrap2pi_mem_arcOpen] at hin; obtain ⟨n, h1, h2⟩ := hin
        obtain ⟨q, hq⟩ := hθ_opp_mod r
        rcases (show n + q ≤ -1 ∨ n + q = 0 ∨ 1 ≤ n + q by omega) with hle | heq | hge
        · have hnr : ((n + q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
          push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2]
        · have hnr : (n : ℝ) + (q : ℝ) = 0 := by exact_mod_cast heq
          nlinarith [Real.pi_pos, hq, h1, h2]
        · have hnr : (1 : ℝ) ≤ ((n + q : ℤ) : ℝ) := by exact_mod_cast hge
          push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2]
      have hvol_le : volume (openArc w ∪ openArc w' ∪ openArc w₀) ≤ volume (Ico (0 : ℝ) (2 * Real.pi)) :=
        measure_mono fun t ht => by rcases ht with (ht | ht) | ht <;> exact hopenArc_sub _ (by assumption) ht
      rw [measure_union (Disjoint.union_left (hopenArc_disj w hw w₀ hw₀ hne_0w.symm)
          (hopenArc_disj w' hw' w₀ hw₀ hne_0w'.symm)) (by rw [hw₀_arc]; exact arcOpen_measurableSet _ _),
        measure_union (hopenArc_disj w hw w' hw' hne_ww') (by rw [hE']; exact arcOpen_measurableSet _ _),
        hE, hE', hw₀_arc, volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        volume_arcOpen (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [hΔ_pos ⟨0, by omega⟩, Real.pi_pos]),
        Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [hΔ_lt ⟨0, by omega⟩]),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
      linarith [hΔ_lt ⟨0, by omega⟩]
    have hw_right : wrap2pi (θ r + Real.pi / 2 + δ₀) ∈ openArc w := by
      rw [hE, wrap2pi_mem_arcOpen]; exact ⟨0, by simp; linarith, by simp; linarith⟩
    have hncos_cw := hncos_shift r 0 (-δ₀) (Or.inr rfl)
    rw [show θ r + ((2 * (0 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) + -δ₀ = θ r + Real.pi / 2 - δ₀ by push_cast; ring] at hncos_cw
    obtain ⟨w_cw, hw_cw_Vx, hw_cw_in⟩ := hopenArc_cov _ (wrap2pi_mem _) hncos_cw
    have hcw_ne : w_cw ≠ w := fun h => by
      subst h; rw [hE, wrap2pi_mem_arcOpen] at hw_cw_in; obtain ⟨n, h1, h2⟩ := hw_cw_in
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      · linarith
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    have hcw_out : wrap2pi (θ r + Real.pi / 2 + δ₀) ∉ openArc w_cw :=
      Set.disjoint_left.mp (hopenArc_disj w hw w_cw hw_cw_Vx hcw_ne.symm) hw_right
    have hcw_C : openArc w_cw = arcOpen (θ (oppIdx r) + Δ (oppIdx r) + Real.pi / 2) (θ (oppIdx r) + 3 * Real.pi / 2) := by
      rcases hopenArc_class w_cw hw_cw_Vx with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs] at hw_cw_in hcw_out
        have hs_eq := hright_detect r s _ _ ⟨0, by simp⟩ hw_cw_in hcw_out
        rw [hs_eq] at hs; exact (hnot_oppE w_cw hw_cw_Vx hs).elim
      · rw [hs] at hw_cw_in hcw_out
        have hs_eq := hright_detect r s _ _ ⟨0, by simp⟩ hw_cw_in hcw_out
        rwa [hs_eq] at hs
    obtain ⟨w_ccw, hw_ccw_Vx, hccw_arc⟩ := hccw w hw r (Or.inl hE)
    have hccw_C := hccw_arc.resolve_left (hnot_oppE w_ccw hw_ccw_Vx)
    have hne_ccw_w : w_ccw ≠ w := fun h => by
      rw [h, hE] at hccw_C; have hv := congr_arg volume hccw_C
      rw [volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        volume_arcOpen (by linarith [hΔ_lt (prevIdx (oppIdx r))]) (by linarith [hΔ_pos (prevIdx (oppIdx r)), Real.pi_pos]),
        ENNReal.ofReal_eq_ofReal_iff (by linarith [Real.pi_pos]) (by linarith [hΔ_lt (prevIdx (oppIdx r))])] at hv
      linarith [hΔ_pos (prevIdx (oppIdx r))]
    have hne_ccw_cw : w_ccw ≠ w_cw := fun h => by
      rw [h, hcw_C] at hccw_C
      have hin : wrap2pi (θ (oppIdx r) + 3 * Real.pi / 2 - δ₀) ∈
          arcOpen (θ (oppIdx r) + Δ (oppIdx r) + Real.pi / 2) (θ (oppIdx r) + 3 * Real.pi / 2) := by
        rw [wrap2pi_mem_arcOpen]
        exact ⟨0, by simp; linarith [hΔ_add_2δ (oppIdx r), hδ₀_pos], by simp; linarith [hδ₀_pos]⟩
      rw [hccw_C, wrap2pi_mem_arcOpen] at hin; obtain ⟨n, h1, h2⟩ := hin
      obtain ⟨q, hq⟩ := hC_end (prevIdx (oppIdx r)); rw [hnext_prev] at hq
      rcases (show n - q ≤ -1 ∨ n - q = 0 ∨ 1 ≤ n - q by omega) with hle | heq | hge
      · have hnr : ((n - q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
        push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2, hΔ_lt (prevIdx (oppIdx r)), h2δ_le (prevIdx (oppIdx r)), hδ₀_lt_pi]
      · have hnr : (n : ℝ) = (q : ℝ) := by exact_mod_cast (show n = q by omega)
        nlinarith [hq, h1, h2, h2δ_le (prevIdx (oppIdx r)), hδ₀_pos]
      · have hnr : (1 : ℝ) ≤ ((n - q : ℤ) : ℝ) := by exact_mod_cast hge
        push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2, h2δ_le (prevIdx (oppIdx r)), hδ₀_pos]
    have hvol_le : volume (openArc w ∪ openArc w_ccw ∪ openArc w_cw) ≤ volume (Ico (0 : ℝ) (2 * Real.pi)) :=
      measure_mono fun t ht => by rcases ht with (ht | ht) | ht <;> exact hopenArc_sub _ (by assumption) ht
    rw [measure_union (Disjoint.union_left (hopenArc_disj w hw w_cw hw_cw_Vx hcw_ne.symm)
        (hopenArc_disj w_ccw hw_ccw_Vx w_cw hw_cw_Vx hne_ccw_cw)) (by rw [hcw_C]; exact arcOpen_measurableSet _ _),
      measure_union (hopenArc_disj w hw w_ccw hw_ccw_Vx hne_ccw_w.symm) (by rw [hccw_C]; exact arcOpen_measurableSet _ _),
      hE, hccw_C, hcw_C,
      volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      volume_arcOpen (by linarith [hΔ_lt (prevIdx (oppIdx r))]) (by linarith [hΔ_pos (prevIdx (oppIdx r)), Real.pi_pos]),
      volume_arcOpen (by linarith [hΔ_lt (oppIdx r)]) (by linarith [hΔ_pos (oppIdx r), Real.pi_pos]),
      Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [hΔ_lt (prevIdx (oppIdx r))]),
      ← ENNReal.ofReal_add (by linarith [Real.pi_pos, hΔ_lt (prevIdx (oppIdx r))]) (by linarith [hΔ_lt (oppIdx r)]),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    set a₁ : Fin m := ⟨(prevIdx (oppIdx r)).1 % m, Nat.mod_lt _ (by omega)⟩
    set a₂ : Fin m := ⟨(oppIdx r).1 % m, Nat.mod_lt _ (by omega)⟩
    have ha12_ne : a₁ ≠ a₂ := fun h => by
      have hval := congr_arg Fin.val h; dsimp only [a₁, a₂, prevIdx] at hval
      rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩] at hval
      have h1 : (((oppIdx r).1 + 2 * m - 1) % m + 1) % m = (oppIdx r).1 % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (oppIdx r).1 + 2 * m - 1 + 1 = (oppIdx r).1 + m * 2 by omega, Nat.add_mul_mod_self_left]
      rw [hval] at h1
      have hlt := Nat.mod_lt (oppIdx r).1 (show 0 < m by omega)
      by_cases hlt1 : (oppIdx r).1 % m + 1 < m
      · rw [Nat.mod_eq_of_lt hlt1] at h1; omega
      · rw [show (oppIdx r).1 % m + 1 = m by omega, Nat.mod_self] at h1; omega
    have hcard : ({a₁, a₂} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_pair ha12_ne, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a₃, _, ha₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₃
    have hsum3 : ∑ i ∈ ({a₁, a₂, a₃} : Finset (Fin m)), Δ ⟨i.1, by omega⟩ ≤ Real.pi := by
      rw [← hΔ_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (hΔ_pos _).le)
    rw [Finset.sum_insert (by simp [ha12_ne, Ne.symm ha₃.1]), Finset.sum_pair (Ne.symm ha₃.2)] at hsum3
    rw [hΔ_mod (prevIdx (oppIdx r)), hΔ_mod (oppIdx r)] at hvol_le
    linarith [hΔ_pos ⟨a₃.1, by omega⟩]
  intro w hw j hC
  obtain ⟨w', hw', h'⟩ := hccw w hw j (Or.inr hC)
  exact ⟨w', hw', h'.resolve_left (hno_E w' hw' (oppIdx j))⟩

/-- Pure 1D circle-packing contradiction: a centrally symmetric `2m`-gon with `m ≥ 4` cannot
have its vertex/edge cones tile `S¹` with disjoint interiors when `C 0` is present. -/
lemma belt_circle_packing_le_three {m : ℕ} (hm4 : 4 ≤ m)
    {ι : Type*} [DecidableEq ι] (V_x : Finset ι) (w₀ : ι) (hw₀ : w₀ ∈ V_x)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j))
    (openArc : ι → Set ℝ)
    (hopenArc_sub : ∀ w ∈ V_x, openArc w ⊆ Ico 0 (2 * Real.pi))
    (hopenArc_disj : ∀ w₁ ∈ V_x, ∀ w₂ ∈ V_x, w₁ ≠ w₂ → Disjoint (openArc w₁) (openArc w₂))
    (hopenArc_cov : ∀ t ∈ Ico 0 (2 * Real.pi), (∀ j : Fin (2 * m), Real.cos (t - θ j) ≠ 0) →
      ∃ w ∈ V_x, t ∈ openArc w)
    (hopenArc_class : ∀ w ∈ V_x,
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) ∨
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)))
    (hw₀_arc : openArc w₀ = arcOpen (θ ⟨0, by omega⟩ + Δ ⟨0, by omega⟩ + Real.pi / 2)
      (θ ⟨0, by omega⟩ + 3 * Real.pi / 2)) : False := by
  have hccw_C := belt_circle_ccw_and_no_edge hm4 V_x w₀ hw₀ θ Δ hθ_mem hθ_strict hθ0 hθ_high
    hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next openArc hopenArc_sub hopenArc_disj hopenArc_cov hopenArc_class hw₀_arc
  obtain ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, hθ_pi_gap, hθ_mod_2pi, _, _, _, _⟩ :=
    belt_circle_angle_helpers (by omega) θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_opp hΔ_sum hθ_next
  let rSeq : ℕ → Fin (2 * m) := fun t => ⟨(t * (m - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hrSeq_step : ∀ t : ℕ,
      (⟨(((rSeq t).1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = rSeq (t + 1) := fun t => by
    apply Fin.ext; dsimp only [rSeq]
    rw [show ((t * (m - 1)) % (2 * m) + m) % (2 * m) = (t * (m - 1) + m) % (2 * m) by simp [Nat.add_mod]]
    have hlt := Nat.mod_lt (t * (m - 1) + m) (show 0 < 2 * m by omega)
    rw [show (t * (m - 1) + m) % (2 * m) + 2 * m - 1 = (t * (m - 1) + m) % (2 * m) + (2 * m - 1) by omega,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show t * (m - 1) + m + (2 * m - 1) = (t + 1) * (m - 1) + 2 * m by
        have : (t + 1) * (m - 1) = t * (m - 1) + (m - 1) := by ring
        omega,
      Nat.add_mod_right]
  have htile_seq : ∀ t : ℕ, ∃ w ∈ V_x, openArc w = arcOpen (θ (rSeq t) + Δ (rSeq t) + Real.pi / 2) (θ (rSeq t) + 3 * Real.pi / 2) := by
    intro t; induction t with
    | zero => refine ⟨w₀, hw₀, ?_⟩; have : rSeq 0 = ⟨0, by omega⟩ := Fin.ext (by simp [rSeq]); rwa [this]
    | succ t ih =>
      obtain ⟨w, hw, harc⟩ := ih
      obtain ⟨w', hw', harc'⟩ := hccw_C w hw (rSeq t) harc
      exact ⟨w', hw', by rwa [hrSeq_step t] at harc'⟩
  choose wSeq hwSeq_Vx hwSeq_arc using htile_seq
  have hper_ex : ∃ K : ℕ, 0 < K ∧ (K * (m - 1)) % (2 * m) = 0 := ⟨2 * m, by omega, by rw [Nat.mul_mod_right]⟩
  set K : ℕ := Nat.find hper_ex
  have hK_spec := Nat.find_spec hper_ex
  have hm_dvd_K : m ∣ K := by
    have hcop : Nat.Coprime m (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact hcop.dvd_of_dvd_mul_right (dvd_trans ⟨2, by ring⟩ (Nat.dvd_of_mod_eq_zero hK_spec.2))
  obtain ⟨q, hKq⟩ := hm_dvd_K
  have hKpos : 0 < K := hK_spec.1
  have hq_pos : 0 < q := by nlinarith
  have hrSeq_inj : ∀ a b : Fin K, rSeq a.1 = rSeq b.1 → a = b := by
    intro a b hab; by_contra hne'
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm (Ne.symm hne') (by have : a.1 ≠ b.1 := fun h => hne' (Fin.ext h); omega)
    have hval := congr_arg Fin.val hab; dsimp only [rSeq] at hval
    have hdvd : 2 * m ∣ (b.1 - a.1) * (m - 1) := by
      rw [Nat.sub_mul]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right (m - 1) hlt.le)).mp hval
    exact Nat.find_min hper_ex (by have := b.2; omega) ⟨by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
  have hwSeq_inj : ∀ a b : Fin K, wSeq a.1 = wSeq b.1 → a = b := by
    intro a b hab
    have harc_eq : openArc (wSeq a.1) = openArc (wSeq b.1) := by rw [hab]
    rw [hwSeq_arc a.1, hwSeq_arc b.1] at harc_eq
    have hin : wrap2pi (θ (rSeq a.1) + 3 * Real.pi / 2 - δ₀) ∈
        arcOpen (θ (rSeq b.1) + Δ (rSeq b.1) + Real.pi / 2) (θ (rSeq b.1) + 3 * Real.pi / 2) := by
      rw [← harc_eq, wrap2pi_mem_arcOpen]
      exact ⟨0, by simp; linarith [hΔ_add_2δ (rSeq a.1), hδ₀_pos], by simp; linarith [hδ₀_pos]⟩
    have hout : wrap2pi (θ (rSeq a.1) + 3 * Real.pi / 2 + δ₀) ∉
        arcOpen (θ (rSeq b.1) + Δ (rSeq b.1) + Real.pi / 2) (θ (rSeq b.1) + 3 * Real.pi / 2) := by
      rw [← harc_eq, wrap2pi_mem_arcOpen]; rintro ⟨n, h1, h2⟩
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos, hΔ_pos (rSeq a.1), h2δ_le ⟨0, by omega⟩, hΔ_lt ⟨0, by omega⟩]
      · simp at h2; linarith [hδ₀_pos]
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    rw [wrap2pi_mem_arcOpen] at hin hout; obtain ⟨n, hna, hnb⟩ := hin
    have hnb_ge : θ (rSeq b.1) + 3 * Real.pi / 2 ≤ θ (rSeq a.1) + 3 * Real.pi / 2 + δ₀ + (n : ℝ) * (2 * Real.pi) := by
      by_contra hlt; push Not at hlt; exact hout ⟨n, by linarith, hlt⟩
    have hclose : |θ (rSeq a.1) - θ (rSeq b.1) - ((-2 * n : ℤ) : ℝ) * Real.pi| ≤ δ₀ := by
      rw [abs_le]; push_cast; constructor <;> linarith
    rcases hθ_pi_gap (rSeq a.1) (rSeq b.1) (-2 * n) with h0' | hge
    · have heq := abs_eq_zero.mp h0'
      exact hrSeq_inj a b (hθ_mod_2pi (rSeq a.1) (rSeq b.1) n (by push_cast at heq; linarith))
    · linarith
  have hvol_sum : ∑ t : Fin K, volume (openArc (wSeq t.1)) ≤ volume (Ico (0 : ℝ) (2 * Real.pi)) := by
    rw [← measure_biUnion_finset (fun a _ b _ hne' =>
        hopenArc_disj _ (hwSeq_Vx a.1) _ (hwSeq_Vx b.1) (fun h => hne' (hwSeq_inj a b h)))
      (fun a _ => by rw [hwSeq_arc a.1]; exact arcOpen_measurableSet _ _)]
    exact measure_mono fun y hy => by obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hy; exact hopenArc_sub _ (hwSeq_Vx a.1) ha
  have hsum_real : ∑ t : Fin K, (Real.pi - Δ (rSeq t.1)) ≤ 2 * Real.pi := by
    have h1 : ∑ t : Fin K, volume (openArc (wSeq t.1)) = ENNReal.ofReal (∑ t : Fin K, (Real.pi - Δ (rSeq t.1))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ => by linarith [hΔ_lt (rSeq t.1)]]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hwSeq_arc t.1, volume_arcOpen (by linarith [hΔ_lt (rSeq t.1)]) (by linarith [hΔ_pos (rSeq t.1), Real.pi_pos])]
      congr 1; ring
    rw [h1, Real.volume_Ico, sub_zero, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_sum; exact hvol_sum
  have hΔ_mod : ∀ s : Fin (2 * m), Δ s = Δ ⟨s.1 % m, by have := Nat.mod_lt s.1 (show 0 < m by omega); omega⟩ := fun s => by
    by_cases hs : s.1 < m
    · congr 1; exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt hs).symm)
    · have hs_lt := s.2
      have h1 : Δ s = Δ ⟨((s.1 - m) + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        congr_arg Δ (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1, hΔ_opp ⟨s.1 - m, by omega⟩]; congr 1; apply Fin.ext; dsimp only
      conv_rhs => rw [show s.1 = (s.1 - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsum_Δ : ∑ t : Fin K, Δ (rSeq t.1) = (q : ℝ) * Real.pi := by
    let e : Fin q × Fin m ≃ Fin K :=
      { toFun := fun p => ⟨p.1.1 * m + p.2.1, by rw [hKq]; have := p.1.2; have := p.2.2; nlinarith⟩
        invFun := fun t => (⟨t.1 / m, Nat.div_lt_of_lt_mul (by rw [← hKq]; exact t.2)⟩,
          ⟨t.1 % m, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · change (a.1 * m + b.1) / m = a.1; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.2, add_zero]
          · change (a.1 * m + b.1) % m = b.1; rw [Nat.mul_add_mod_of_lt b.2]
        right_inv := fun t => Fin.ext (by change t.1 / m * m + t.1 % m = t.1; rw [Nat.mul_comm]; exact Nat.div_add_mod t.1 m) }
    rw [← Fintype.sum_equiv e (fun p => Δ (rSeq (e p).1)) (fun t => Δ (rSeq t.1)) (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ a : Fin q, ∑ j : Fin m, Δ (rSeq (e (a, j)).1) = Real.pi := fun a => by
      let f : Fin m ≃ Fin m :=
        { toFun := fun j => ⟨(m - j.1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(m - j.1) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun j => Fin.ext (by
            dsimp only; have hj := j.2; by_cases h0' : j.1 = 0
            · simp [h0']
            · rw [Nat.mod_eq_of_lt (show m - j.1 < m by omega), show m - (m - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj])
          right_inv := fun j => Fin.ext (by
            dsimp only; have hj := j.2; by_cases h0' : j.1 = 0
            · simp [h0']
            · rw [Nat.mod_eq_of_lt (show m - j.1 < m by omega), show m - (m - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj]) }
      rw [← hΔ_sum]
      refine Fintype.sum_equiv f _ _ fun j => ?_
      rw [hΔ_mod (rSeq (e (a, j)).1)]; congr 1; apply Fin.ext
      change (((a.1 * m + j.1) * (m - 1)) % (2 * m)) % m = (m - j.1) % m
      rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩]
      have hj := j.2
      rw [show ((a.1 * m + j.1) * (m - 1)) % m = (j.1 * (m - 1)) % m by
        rw [add_mul, show a.1 * m * (m - 1) = m * (a.1 * (m - 1)) by ring, Nat.mul_add_mod]]
      by_cases h0' : j.1 = 0
      · simp [h0']
      · rw [Nat.mod_eq_of_lt (show m - j.1 < m by omega),
          show j.1 * (m - 1) = m * (j.1 - 1) + (m - j.1) by
            have h1 : m * (j.1 - 1) + m = j.1 * m := by
              have hj1 : j.1 = (j.1 - 1) + 1 := by omega
              conv_rhs => rw [hj1]
              rw [add_mul, one_mul, Nat.mul_comm]
            have h2 : j.1 * (m - 1) + j.1 = j.1 * m := by
              calc j.1 * (m - 1) + j.1 = j.1 * (m - 1) + j.1 * 1 := by simp
                _ = j.1 * ((m - 1) + 1) := by rw [← mul_add]
                _ = j.1 * m := by rw [Nat.sub_add_cancel (by omega)]
            omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (show m - j.1 < m by omega)]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_Δ, hKq, Nat.cast_mul] at hsum_real
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have h3le : (3 : ℝ) ≤ ((m : ℝ) - 1) * (q : ℝ) := by nlinarith
  nlinarith [Real.pi_pos, h3le, hsum_real]

/-- For a 6-belt (`m = 3`) around `relintRidge S u₁ u₂`, computes the exact reflected ridges
`x - v u₁ ∈ relintRidge S u₃ (-u₁)`, `x - v u₂ ∈ relintRidge S (-u₂) (-u₃)` and the
Venkov–McMullen 6-belt relation `v u₁ - v u₂ + v u₃ = 0`. -/
lemma six_belt_shifts_and_relation {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hW_span : ∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (u : Fin 6 → EuclideanSpace ℝ (Fin (k + 2))) (θ : Fin 6 → ℝ)
    (hu_inj : Function.Injective u)
    (hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔ ∃ j, u j = w)
    (hu0 : u 0 = u₁) (hu1 : u 1 = u₂)
    (hu_neg : ∀ j : Fin 6, u ⟨(j.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ = -u j)
    (hθ_eq : ∀ j, θ j = planeAng e₁ e₂ (u j))
    (hθ_strict : StrictMono θ) (hθ0 : θ 0 = 0)
    (hθ_high : ∀ j : Fin 3, θ ⟨j.1 + 3, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi) :
    let W := Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin (k + 2))))
    let u₃ := u 2
    u₃ ∈ facetNormals S ∧ u₃ ∈ W ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ u₃ ≠ -u₁ ∧ u₃ ≠ -u₂ ∧
      (∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _)) ∧
      v u₁ - v u₂ + v u₃ = 0 ∧
      (∀ x ∈ relintRidge S u₁ u₂,
        x - v u₁ ∈ relintRidge S u₃ (-u₁) ∧ x - v u₂ ∈ relintRidge S (-u₂) (-u₃)) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  set u₃ : EuclideanSpace ℝ (Fin (k + 2)) := u 2
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_symm : ∀ x ∈ P, -x ∈ P := fun x hx => by
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u' hu'; simpa [inner_neg_left, inner_neg_right] using hx (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
  have hu_mem : ∀ j : Fin 6, u j ∈ facetNormals S ∧ u j ∈ W := fun j => (hu_surj (u j)).mpr ⟨j, rfl⟩
  have hu_ne0 : ∀ j : Fin 6, u j ≠ 0 := fun j => facetNormal_ne_zero (Nat.succ_pos _) (hu_mem j).1
  let nextIdx : Fin 6 → Fin 6 := fun j => ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin 6 → Fin 6 := fun j => ⟨(j.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
  have hneg0 : u 3 = -u₁ := by have h := hu_neg 0; rw [hu0] at h; exact h
  have hneg1 : u 4 = -u₂ := by have h := hu_neg 1; rw [hu1] at h; exact h
  have hneg2 : u 5 = -u₃ := by have h := hu_neg 2; exact h
  have hne31 : u₃ ≠ u₁ := fun h => by rw [← hu0] at h; exact absurd (hu_inj h) (by decide)
  have hne32 : u₃ ≠ u₂ := fun h => by rw [← hu1] at h; exact absurd (hu_inj h) (by decide)
  have hne3n1 : u₃ ≠ -u₁ := fun h => by rw [← hneg0] at h; exact absurd (hu_inj h) (by decide)
  have hne3n2 : u₃ ≠ -u₂ := fun h => by rw [← hneg1] at h; exact absurd (hu_inj h) (by decide)
  have hB_eq : ∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _) := by
    intro w; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [hu_surj w]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j
      · exact Or.inl hu0
      · exact Or.inr (Or.inl hu1)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hneg0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg2))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hu0⟩
      · exact ⟨1, hu1⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, hneg0⟩
      · exact ⟨4, hneg1⟩
      · exact ⟨5, hneg2⟩
  have hθ3 : θ 3 = Real.pi := by have := hθ_high 0; simpa [hθ0] using this
  have hθ4 : θ 4 = θ 1 + Real.pi := hθ_high 1
  have hθ5 : θ 5 = θ 2 + Real.pi := hθ_high 2
  have hdet_pos : ∀ j : Fin 6, 0 < det2 e₁ e₂ (u j) (u (nextIdx j)) := by
    intro j
    rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem j).2) (hu_ne0 j)
      (hW_span _ (hu_mem (nextIdx j)).2) (hu_ne0 (nextIdx j)), ← hθ_eq, ← hθ_eq]
    have hlt01 : 0 < θ 1 := by rw [← hθ0]; exact hθ_strict (by decide)
    have hlt12 : θ 1 < θ 2 := hθ_strict (by decide)
    have hlt23 : θ 2 < Real.pi := by rw [← hθ3]; exact hθ_strict (by decide)
    have hsin : 0 < Real.sin (θ (nextIdx j) - θ j) := by
      fin_cases j
      · change 0 < Real.sin (θ 1 - θ 0); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ0]) (by linarith [hθ0])
      · change 0 < Real.sin (θ 2 - θ 1); exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      · change 0 < Real.sin (θ 3 - θ 2); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ3]) (by linarith [hθ3])
      · change 0 < Real.sin (θ 4 - θ 3); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ3, hθ4]) (by linarith [hθ3, hθ4])
      · change 0 < Real.sin (θ 5 - θ 4); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ4, hθ5]) (by linarith [hθ4, hθ5])
      · change 0 < Real.sin (θ 0 - θ 5); rw [← Real.sin_add_two_pi]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ0, hθ5]) (by linarith [hθ0, hθ5])
    exact mul_pos (mul_pos (norm_pos_iff.mpr (hu_ne0 j)) (norm_pos_iff.mpr (hu_ne0 (nextIdx j)))) hsin
  have hrefl_next : ∀ (j : Fin 6) (x : EuclideanSpace ℝ (Fin (k + 2))),
      x ∈ relintRidge S (u j) (u (nextIdx j)) →
      v (u (nextIdx j)) - x ∈ relintRidge S (u (nextIdx j)) (u (nextIdx (nextIdx j))) := by
    intro j x hx
    have hj_ne : u j ≠ u (nextIdx j) := fun h => by
      have := hu_inj h; fin_cases j <;> simp [nextIdx] at this
    obtain ⟨w₃, hw₃H, hw₃sp, _, hx', a, b, ha_neg, hw₃_eq⟩ :=
      ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm (hu_mem j).1 (hu_mem (nextIdx j)).1 hj_ne hx
    have hw₃W : w₃ ∈ W := (Submodule.span_le.mpr fun z hz => by
      rcases hz with rfl | rfl; exact (hu_mem j).2; exact (hu_mem (nextIdx j)).2) hw₃sp
    obtain ⟨j₃, hj₃⟩ := (hu_surj w₃).mp ⟨hw₃H, hw₃W⟩
    have hdet13 : 0 < det2 e₁ e₂ (u (nextIdx j)) (u j₃) := by
      rw [hj₃, hw₃_eq]
      have hlin : det2 e₁ e₂ (u (nextIdx j)) (a • u j + b • u (nextIdx j)) =
          (-a) * det2 e₁ e₂ (u j) (u (nextIdx j)) := by
        dsimp only [det2]; rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_smul_right]; ring
      rw [hlin]; exact mul_pos (by linarith) (hdet_pos j)
    have hj₃_eq : j₃ = nextIdx (nextIdx j) := by
      by_contra hne3
      have hnot_opp : j₃ ≠ oppIdx (nextIdx j) := fun heq => by
        rw [heq, hu_neg] at hdet13; dsimp only [det2] at hdet13; rw [inner_neg_right, inner_neg_right] at hdet13; linarith
      have hnot_self : j₃ ≠ nextIdx j := fun heq => by rw [heq] at hdet13; dsimp only [det2] at hdet13; linarith
      have hnot_j : j₃ ≠ j := fun heq => by rw [heq] at hdet13; have := hdet_pos j; dsimp only [det2] at hdet13 this; linarith
      have hnot_prev : j₃ ≠ oppIdx (nextIdx (nextIdx j)) := fun heq => by
        rw [heq, hu_neg] at hdet13; have := hdet_pos (nextIdx j)
        dsimp only [det2] at hdet13 this; rw [inner_neg_right, inner_neg_right] at hdet13; linarith
      have h3step : j₃ = nextIdx (nextIdx (nextIdx j)) := by
        fin_cases j <;> fin_cases j₃ <;> simp [nextIdx, oppIdx] at hne3 hnot_opp hnot_self hnot_j hnot_prev ⊢
      exact no_belt_normal_between (Nat.succ_pos _) h0
        (fun z hz => hW_span z (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hu_mem (nextIdx j)).2
          · exact (hu_mem j₃).2
          · exact (hu_mem (nextIdx (nextIdx j))).2))
        (hu_mem (nextIdx j)).1 (hu_mem j₃).1 (hu_mem (nextIdx (nextIdx j))).1
        (by rwa [← hj₃] at hx') hdet13 (hdet_pos (nextIdx j)) (by rw [h3step]; exact hdet_pos (nextIdx (nextIdx j)))
    rw [← hj₃_eq, hj₃]; exact hx'
  have hneg_ridge : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))},
      y ∈ relintRidge S a b → -y ∈ relintRidge S (-a) (-b) := by
    intro a b y hy
    refine ⟨hP_symm y hy.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.1,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.2.1, fun u' hu' h1' h2' => ?_⟩
    have h := hy.2.2.2 (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
      (fun h' => h1' (by rw [← neg_neg u', h'])) (fun h' => h2' (by rw [← neg_neg u', h']))
    simpa [inner_neg_left, inner_neg_right] using h
  have hshift_rel : ∀ x ∈ relintRidge S u₁ u₂,
      x - v u₁ ∈ relintRidge S u₃ (-u₁) ∧ x - v u₂ ∈ relintRidge S (-u₂) (-u₃) := by
    intro x hx
    constructor
    · have hx_sw : x ∈ relintRidge S u₂ u₁ :=
        ⟨hx.1, hx.2.2.1, hx.2.1, fun u' hu' h1' h2' => hx.2.2.2 u' hu' h2' h1'⟩
      obtain ⟨w₃, hw₃H, hw₃sp, _, hx', a, b, ha_neg, hw₃_eq⟩ :=
        ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm hu₂ hu₁ hne.symm hx_sw
      have hw₃W : w₃ ∈ W := (Submodule.span_le.mpr fun z hz => by
        rcases hz with rfl | rfl
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)) hw₃sp
      obtain ⟨j₃, hj₃⟩ := (hu_surj w₃).mp ⟨hw₃H, hw₃W⟩
      have hdet30 : 0 < det2 e₁ e₂ (u j₃) (u 0) := by
        rw [hj₃, hw₃_eq, hu0]
        have hlin : det2 e₁ e₂ (a • u₂ + b • u₁) u₁ = (-a) * det2 e₁ e₂ u₁ u₂ := by
          dsimp only [det2]; rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, inner_smul_right]; ring
        rw [hlin, ← hu0, ← hu1]; exact mul_pos (by linarith) (hdet_pos 0)
      have hj₃_eq : j₃ = 5 := by
        by_contra hne5
        have hnot0 : j₃ ≠ 0 := fun h => by rw [h] at hdet30; dsimp only [det2] at hdet30; linarith
        have hnot3 : j₃ ≠ 3 := fun h => by
          rw [h, hneg0, hu0] at hdet30; dsimp only [det2] at hdet30; rw [inner_neg_right, inner_neg_right] at hdet30; linarith
        have hnot1 : j₃ ≠ 1 := fun h => by
          rw [h] at hdet30; have h01 : 0 < det2 e₁ e₂ (u 0) (u 1) := hdet_pos 0
          dsimp only [det2] at hdet30 h01; linarith
        have hnot2 : j₃ ≠ 2 := fun h => by
          rw [h] at hdet30
          have h12 : 0 < det2 e₁ e₂ (u 0) (u 2) := by
            rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem 0).2) (hu_ne0 0)
              (hW_span _ (hu_mem 2).2) (hu_ne0 2), ← hθ_eq, ← hθ_eq, hθ0, sub_zero]
            exact mul_pos (mul_pos (norm_pos_iff.mpr (hu_ne0 0)) (norm_pos_iff.mpr (hu_ne0 2)))
              (Real.sin_pos_of_pos_of_lt_pi (by rw [← hθ0]; exact hθ_strict (by decide)) (by rw [← hθ3]; exact hθ_strict (by decide)))
          dsimp only [det2] at hdet30 h12; linarith
        have hj₃_4 : j₃ = 4 := by fin_cases j₃ <;> simp at hne5 hnot0 hnot1 hnot2 hnot3 ⊢
        have hx'_sw : v u₁ - x ∈ relintRidge S (u 4) (u 0) := by
          rw [hj₃_4] at hj₃; rw [hj₃, hu0]
          exact ⟨hx'.1, hx'.2.2.1, hx'.2.1, fun u' hu' h1' h2' => hx'.2.2.2 u' hu' h2' h1'⟩
        rw [hj₃_4] at hdet30
        exact no_belt_normal_between (Nat.succ_pos _) h0
          (fun z hz => hW_span z (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl; exact (hu_mem 4).2; exact (hu_mem 0).2; exact (hu_mem 5).2))
          (hu_mem 4).1 (hu_mem 0).1 (hu_mem 5).1 hx'_sw hdet30 (hdet_pos 4) (hdet_pos 5)
      rw [hj₃_eq, hneg2] at hj₃
      have hneg_x' := hneg_ridge (show v u₁ - x ∈ relintRidge S u₁ (-u₃) by rw [hj₃]; exact hx')
      rw [show -(v u₁ - x) = x - v u₁ by abel, neg_neg] at hneg_x'
      exact ⟨hneg_x'.1, hneg_x'.2.2.1, hneg_x'.2.1, fun u' hu' h1' h2' => hneg_x'.2.2.2 u' hu' h2' h1'⟩
    · have h1 := hrefl_next 0 x (by change x ∈ relintRidge S (u 0) (u 1); rwa [hu0, hu1])
      have h1' : v u₂ - x ∈ relintRidge S u₂ u₃ := by
        change v (u 1) - x ∈ relintRidge S (u 1) (u 2) at h1; rwa [hu1] at h1
      have h2 := hneg_ridge h1'
      rwa [show -(v u₂ - x) = x - v u₂ by abel] at h2
  have h6rel : v u₁ - v u₂ + v u₃ = 0 := by
    have hy0_rel : v u₁ - x₀ ∈ relintRidge S (-u₃) u₁ := by
      have h1 := hneg_ridge (hshift_rel x₀ hx₀).1
      rwa [show -(x₀ - v u₁) = v u₁ - x₀ by abel, neg_neg] at h1
    set y₀ := v u₁ - x₀
    have hx1_rel : v u₂ - x₀ ∈ relintRidge S u₂ u₃ := by
      have h1 := hrefl_next 0 x₀ (by change x₀ ∈ relintRidge S (u 0) (u 1); rwa [hu0, hu1])
      change v (u 1) - x₀ ∈ relintRidge S (u 1) (u 2) at h1; rwa [hu1] at h1
    have hx2_rel : v u₃ - (v u₂ - x₀) ∈ relintRidge S u₃ (-u₁) := by
      have h1 := hrefl_next 1 (v u₂ - x₀) (by change v u₂ - x₀ ∈ relintRidge S (u 1) (u 2); rwa [hu1])
      change v (u 2) - (v u₂ - x₀) ∈ relintRidge S (u 2) (u 3) at h1; rwa [hneg0] at h1
    have hspan_n3_1 : W ≤ Submodule.span ℝ ({-u₃, u₁} : Set _) := by
      have hdet : det2 e₁ e₂ (-u₃) u₁ ≠ 0 := by
        have := hdet_pos 5; rw [hneg2, show nextIdx 5 = 0 by decide, hu0] at this; exact this.ne'
      intro z hzW; rw [Submodule.mem_span_pair]
      set D := det2 e₁ e₂ (-u₃) u₁
      refine ⟨det2 e₁ e₂ z u₁ / D, det2 e₁ e₂ (-u₃) z / D, ?_⟩
      have h1 : det2 e₁ e₂ z u₁ / D * ⟪e₁, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₁, u₁⟫ = ⟪e₁, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; dsimp only [D, det2]; ring
      have h2 : det2 e₁ e₂ z u₁ / D * ⟪e₂, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₂, u₁⟫ = ⟪e₂, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; dsimp only [D, det2]; ring
      calc (det2 e₁ e₂ z u₁ / D) • (-u₃) + (det2 e₁ e₂ (-u₃) z / D) • u₁
          = (det2 e₁ e₂ z u₁ / D) • (⟪e₁, -u₃⟫ • e₁ + ⟪e₂, -u₃⟫ • e₂) +
            (det2 e₁ e₂ (-u₃) z / D) • (⟪e₁, u₁⟫ • e₁ + ⟪e₂, u₁⟫ • e₂) := by
              rw [← hW_span (-u₃) (Submodule.neg_mem W (hu_mem 2).2), ← hW_span u₁ (by rw [← hu0]; exact (hu_mem 0).2)]
        _ = (det2 e₁ e₂ z u₁ / D * ⟪e₁, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₁, u₁⟫) • e₁ +
            (det2 e₁ e₂ z u₁ / D * ⟪e₂, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₂, u₁⟫) • e₂ := by module
        _ = z := by rw [h1, h2, ← hW_span z hzW]
    let G₀ : Set (EuclideanSpace ℝ (Fin (k + 2))) := facet P (-u₃) ∩ facet P u₁
    set Δv := v u₁ - v u₂ + v u₃
    have hG₀_step : ∀ y ∈ G₀, y - Δv ∈ G₀ := by
      intro y hy
      have horth : ∀ w ∈ W, ⟪w, y - y₀⟫ = 0 := fun w hw => by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan_n3_1 hw)
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_right, hy.1.2, hy0_rel.2.1, inner_sub_right, hy.2.2, hy0_rel.2.2.1]; ring
      have hy1_F1 := hv_symm u₁ hu₁ y hy.2
      have hy1_u2 : ⟪u₂, v u₁ - y⟫ = 1 := by
        rw [show v u₁ - y = x₀ - (y - y₀) by dsimp only [y₀]; abel, inner_sub_right, hx₀.2.2.1,
          horth u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), sub_zero]
      have hy2_F2 := hv_symm u₂ hu₂ _ ⟨hy1_F1.1, hy1_u2⟩
      have hy2_u3 : ⟪u₃, v u₂ - (v u₁ - y)⟫ = 1 := by
        rw [show v u₂ - (v u₁ - y) = (v u₂ - x₀) + (y - y₀) by dsimp only [y₀]; abel, inner_add_right,
          hx1_rel.2.2.1, horth u₃ (hu_mem 2).2, add_zero]
      have hy3_F3 := hv_symm u₃ (hu_mem 2).1 _ ⟨hy2_F2.1, hy2_u3⟩
      have hy3_nu1 : ⟪-u₁, v u₃ - (v u₂ - (v u₁ - y))⟫ = 1 := by
        rw [show v u₃ - (v u₂ - (v u₁ - y)) = (v u₃ - (v u₂ - x₀)) - (y - y₀) by dsimp only [y₀]; abel,
          inner_sub_right, hx2_rel.2.2.1, horth (-u₁) (Submodule.neg_mem W (by rw [← hu0]; exact (hu_mem 0).2)), sub_zero]
      have hneg3 : y - Δv = -(v u₃ - (v u₂ - (v u₁ - y))) := by dsimp only [Δv]; abel
      rw [hneg3]
      exact ⟨⟨hP_symm _ hy3_F3.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy3_F3.2⟩,
        ⟨hP_symm _ hy3_F3.1, by rw [inner_neg_right, ← inner_neg_left]; exact hy3_nu1⟩⟩
    have hiter : ∀ n : ℕ, y₀ - (n : ℝ) • Δv ∈ G₀ := fun n => by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_smul, sub_zero]
        exact ⟨⟨hy0_rel.1, hy0_rel.2.1⟩, ⟨hy0_rel.1, hy0_rel.2.2.1⟩⟩
      | succ n ih =>
        have h := hG₀_step _ ih
        rwa [show y₀ - (n : ℝ) • Δv - Δv = y₀ - ((n + 1 : ℕ) : ℝ) • Δv by push_cast; rw [add_smul, one_smul]; abel] at h
    obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall 0
    by_contra hne0
    have hpos : 0 < ‖Δv‖ := norm_pos_iff.mpr hne0
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * R + 1) / ‖Δv‖)
    have h1 : ‖y₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy0_rel.1
    have h2 : ‖y₀ - (n : ℝ) • Δv‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hiter n).1.1
    have h3 : (n : ℝ) * ‖Δv‖ ≤ 2 * R := by
      have hnorm : ‖(n : ℝ) • Δv‖ = (n : ℝ) * ‖Δv‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [← hnorm, show (n : ℝ) • Δv = y₀ - (y₀ - (n : ℝ) • Δv) by abel]
      linarith [norm_sub_le y₀ (y₀ - (n : ℝ) • Δv)]
    rw [div_lt_iff₀ hpos] at hn; linarith
  exact ⟨(hu_mem 2).1, (hu_mem 2).2, hne31, hne32, hne3n1, hne3n2, hB_eq, h6rel, hshift_rel⟩

/-- For a 4-belt (`m = 2`) around `relintRidge S u₁ u₂`, computes the three shifted ridges
`x - v u₁`, `x - v u₂`, `x - (v u₁ + v u₂)`. -/
lemma four_belt_shifts {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hB4 : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔
      w ∈ ({u₁, u₂, -u₁, -u₂} : Finset _)) :
    ∀ x ∈ relintRidge S u₁ u₂,
      x - v u₁ ∈ relintRidge S u₂ (-u₁) ∧
      x - v u₂ ∈ relintRidge S (-u₂) u₁ ∧
      x - (v u₁ + v u₂) ∈ relintRidge S (-u₁) (-u₂) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have hP_symm : ∀ x ∈ P, -x ∈ P := fun x hx => by
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u' hu'; simpa [inner_neg_left, inner_neg_right] using hx (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
  have hneg_ridge : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))}, y ∈ relintRidge S a b → -y ∈ relintRidge S (-a) (-b) := by
    intro a b y hy
    refine ⟨hP_symm y hy.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.1,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.2.1, fun u' hu' h1' h2' => ?_⟩
    have h := hy.2.2.2 (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
      (fun h' => h1' (by rw [← neg_neg u', h'])) (fun h' => h2' (by rw [← neg_neg u', h']))
    simpa [inner_neg_left, inner_neg_right] using h
  intro x hx
  have hu1W : u₁ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hu2W : u₂ ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hne1n2 : u₁ ≠ -u₂ := facetNormal_ne_neg_of_active (mem_activeNormals.mpr ⟨hu₁, hx.2.1⟩) (mem_activeNormals.mpr ⟨hu₂, hx.2.2.1⟩)
  have hrefl_4 : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))},
      a ∈ facetNormals S → b ∈ facetNormals S → a ∈ W → b ∈ W → a ≠ b → a ≠ -b →
      (∀ z, z ∈ facetNormals S ∧ z ∈ W → z = a ∨ z = b ∨ z = -a ∨ z = -b) →
      y ∈ relintRidge S a b → v b - y ∈ relintRidge S b (-a) := by
    intro a b y haH hbH haW hbW hab hanb hmem4 hy
    obtain ⟨w₃, hw₃H, hw₃sp, hw₃ne, hy', c₁, c₂, hc₁_neg, hw₃_eq⟩ :=
      ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm haH hbH hab hy
    have hw₃W : w₃ ∈ W := (Submodule.span_le.mpr fun z hz => by rcases hz with rfl | rfl; exact haW; exact hbW) hw₃sp
    have hw₃_eq_na : w₃ = -a := by
      rcases hmem4 w₃ ⟨hw₃H, hw₃W⟩ with rfl | rfl | rfl | rfl
      · exfalso
        have h1 : (1 - c₁) • w₃ = c₂ • b := by
          calc (1 - c₁) • w₃ = w₃ - c₁ • w₃ := by rw [sub_smul, one_smul]
            _ = (c₁ • w₃ + c₂ • b) - c₁ • w₃ := by nth_rw 1 [hw₃_eq]
            _ = c₂ • b := by abel
        have hne1 : 1 - c₁ ≠ 0 := by linarith
        have hb_par : w₃ = (c₂ / (1 - c₁)) • b := by
          rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hne1, one_smul]
        have h2 := hy.2.1; rw [hb_par, real_inner_smul_left, hy.2.2.1, mul_one] at h2
        rw [h2, one_smul] at hb_par; exact hab hb_par
      · exact (hw₃ne rfl).elim
      · rfl
      · exfalso; exact facetNormal_ne_neg_of_active (mem_activeNormals.mpr ⟨hbH, hy'.2.1⟩)
          (mem_activeNormals.mpr ⟨hw₃H, hy'.2.2.1⟩) (neg_neg b).symm
    rwa [hw₃_eq_na] at hy'
  have hm4_12 : ∀ z, z ∈ facetNormals S ∧ z ∈ W → z = u₁ ∨ z = u₂ ∨ z = -u₁ ∨ z = -u₂ := fun z hz => by
    simpa [Finset.mem_insert, Finset.mem_singleton] using (hB4 z).mp hz
  have hm4_21 : ∀ z, z ∈ facetNormals S ∧ z ∈ W → z = u₂ ∨ z = u₁ ∨ z = -u₂ ∨ z = -u₁ := fun z hz => by
    rcases hm4_12 z hz with h | h | h | h <;> tauto
  have hm4_n12 : ∀ z, z ∈ facetNormals S ∧ z ∈ W → z = -u₁ ∨ z = u₂ ∨ z = - -u₁ ∨ z = -u₂ := fun z hz => by
    rw [neg_neg]; rcases hm4_12 z hz with h | h | h | h <;> tauto
  have hx_sw : x ∈ relintRidge S u₂ u₁ := ⟨hx.1, hx.2.2.1, hx.2.1, fun u' hu' h1' h2' => hx.2.2.2 u' hu' h2' h1'⟩
  have h1 : x - v u₁ ∈ relintRidge S u₂ (-u₁) := by
    have hr := hneg_ridge (hrefl_4 hu₂ hu₁ hu2W hu1W hne.symm (fun h => hne1n2 (by rw [h, neg_neg])) hm4_21 hx_sw)
    rw [show -(v u₁ - x) = x - v u₁ by abel, neg_neg] at hr
    exact ⟨hr.1, hr.2.2.1, hr.2.1, fun u' hu' h1' h2' => hr.2.2.2 u' hu' h2' h1'⟩
  have h2 : x - v u₂ ∈ relintRidge S (-u₂) u₁ := by
    have hr := hneg_ridge (hrefl_4 hu₁ hu₂ hu1W hu2W hne hne1n2 hm4_12 hx)
    rwa [show -(v u₂ - x) = x - v u₂ by abel, neg_neg] at hr
  have h3 : x - (v u₁ + v u₂) ∈ relintRidge S (-u₁) (-u₂) := by
    have h1_sw : x - v u₁ ∈ relintRidge S (-u₁) u₂ :=
      ⟨h1.1, h1.2.2.1, h1.2.1, fun u' hu' h1' h2' => h1.2.2.2 u' hu' h2' h1'⟩
    have hr := hneg_ridge (hrefl_4 ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁) hu₂
      (Submodule.neg_mem W hu1W) hu2W (fun h => hne1n2 (by rw [← h, neg_neg])) (fun h => hne (neg_injective h)) hm4_n12 h1_sw)
    rw [show -(v u₂ - (x - v u₁)) = x - (v u₁ + v u₂) by abel, neg_neg] at hr
    exact ⟨hr.1, hr.2.2.1, hr.2.1, fun u' hu' h1' h2' => hr.2.2.2 u' hu' h2' h1'⟩
  exact ⟨h1, h2, h3⟩

/-- Local neighborhood radius around a point `x ∈ P` in a lattice tiling `P + lattice b`. -/
lemma exists_local_tile_radius {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hxP : x ∈ convexHull ℝ (S : Set _)) :
    ∃ (V_x : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
      0 < ε ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ V_x ∧
      (∀ w ∈ V_x, w ∈ lattice b ∧ x - w ∈ convexHull ℝ (S : Set _)) ∧
      (∀ w ∈ lattice b, ∀ y ∈ Metric.ball x (2 * ε), y - w ∈ convexHull ℝ (S : Set _) → w ∈ V_x) ∧
      (∀ w ∈ V_x, ∀ u' ∈ facetNormals S, u' ∉ activeNormals S (x - w) →
        ∀ dir : EuclideanSpace ℝ (Fin d), ‖dir‖ = 1 → ⟪u', x + ε • dir - w⟫ < 1) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set _)
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall 0
  let V_all := (finite_lattice_inter_closedBall b (2 * R + 2)).toFinset
  let V_x := V_all.filter (fun w => x - w ∈ P)
  have h0_Vx : (0 : EuclideanSpace ℝ (Fin d)) ∈ V_x := by
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨Submodule.zero_mem _, ?_⟩, by rw [sub_zero]; exact hxP⟩
    rw [norm_zero]; linarith [show 0 ≤ R from by simpa [Metric.mem_closedBall] using hR (interior_subset h0)]
  have hε₁_ex : ∃ ε₁ > 0, ∀ w ∈ lattice b, ∀ y ∈ Metric.ball x ε₁, y - w ∈ P → w ∈ V_x := by
    let V_miss := V_all.filter (fun w => x - w ∉ P)
    have hdist : ∀ w : EuclideanSpace ℝ (Fin d), ∃ δ > 0, w ∈ V_miss → ∀ y ∈ Metric.ball x δ, y - w ∉ P := fun w => by
      by_cases hw : w ∈ V_miss
      · obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp
          ((hP_comp.isClosed.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds (Finset.mem_filter.mp hw).2)
        exact ⟨δ, hδ, fun _ y hy => hB hy⟩
      · exact ⟨1, one_pos, fun h => (hw h).elim⟩
    choose δ_f hδ_pos hδ_miss using hdist
    have hmin_ex : ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ∀ w ∈ V_miss, ε₁ ≤ δ_f w := by
      by_cases hemp : V_miss.Nonempty
      · obtain ⟨w₀, hw₀, hw₀_min⟩ := Finset.exists_min_image V_miss δ_f hemp
        exact ⟨min 1 (δ_f w₀), lt_min one_pos (hδ_pos w₀), min_le_left _ _, fun w hw => (min_le_right _ _).trans (hw₀_min w hw)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, one_pos, le_rfl, fun w hw => by rw [hemp] at hw; exact (Finset.notMem_empty _ hw).elim⟩
    obtain ⟨ε₁, hε₁, hε₁_le1, hε₁_min⟩ := hmin_ex
    refine ⟨ε₁, hε₁, fun w hwL y hy hywP => ?_⟩
    have hw_norm : ‖w‖ ≤ 2 * R + 2 := by
      have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxP
      have h2 : ‖y - w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hywP
      have h3 : ‖y - x‖ < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hε₁_le1
      rw [show w = x + (y - x) - (y - w) by abel]
      linarith [norm_sub_le (x + (y - x)) (y - w), norm_add_le x (y - x)]
    have hw_all : w ∈ V_all := (Set.Finite.mem_toFinset _).mpr ⟨hwL, hw_norm⟩
    by_contra hnotVx
    have hw_miss : w ∈ V_miss := Finset.mem_filter.mpr ⟨hw_all, fun h => hnotVx (Finset.mem_filter.mpr ⟨hw_all, h⟩)⟩
    exact hδ_miss w hw_miss y (Metric.ball_subset_ball (hε₁_min w hw_miss) hy) hywP
  obtain ⟨ε₁, hε₁, hε₁_cov⟩ := hε₁_ex
  let P_inact := (V_x ×ˢ facetNormals S).filter (fun p => p.2 ∉ activeNormals S (x - p.1))
  set M : ℝ := (∑ u' ∈ facetNormals S, ‖u'‖) + 1
  have hM : 0 < M := by have : 0 ≤ ∑ u' ∈ facetNormals S, ‖u'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _; linarith
  have hgap_ex : ∃ δ > 0, ∀ p ∈ P_inact, ⟪p.2, x - p.1⟫ ≤ 1 - δ := by
    by_cases hemp : P_inact.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image P_inact (fun p => 1 - ⟪p.2, x - p.1⟫) hemp
      have hlt : ⟪p₀.2, x - p₀.1⟫ < 1 := lt_of_le_of_ne
        ((mem_convexHull_iff_facetNormals h0 _).mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).1).2 p₀.2
          (Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).2)
        fun heq => (Finset.mem_filter.mp hp₀).2 (mem_activeNormals.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).2, heq⟩)
      exact ⟨1 - ⟪p₀.2, x - p₀.1⟫, by linarith, fun p hp => by linarith [hp₀_min p hp]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, one_pos, fun p hp => by rw [hemp] at hp; exact (Finset.notMem_empty _ hp).elim⟩
  obtain ⟨δ_g, hδ_g, hgap⟩ := hgap_ex
  set ε : ℝ := min (ε₁ / 2) (δ_g / (2 * M))
  have hε0 : 0 < ε := lt_min (half_pos hε₁) (div_pos hδ_g (by positivity))
  refine ⟨V_x, ε, hε0, h0_Vx,
    fun w hw => ⟨((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩,
    fun w hwL y hy hywP => hε₁_cov w hwL y (Metric.ball_subset_ball (by linarith [min_le_left (ε₁ / 2) (δ_g / (2 * M))]) hy) hywP,
    fun w hw u' hu' hnot dir hdir => ?_⟩
  have hle := hgap (w, u') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hu'⟩, hnot⟩)
  have hu'M : ‖u'‖ ≤ M := by
    have := Finset.single_le_sum (f := fun a => ‖a‖) (fun _ _ => norm_nonneg _) hu'; linarith
  rw [show x + ε • dir - w = (x - w) + ε • dir by abel, inner_add_right, inner_smul_right]
  have hcs : ⟪u', dir⟫ ≤ M := (by simpa [hdir] using real_inner_le_norm u' dir : ⟪u', dir⟫ ≤ ‖u'‖).trans hu'M
  have hprod : ε * ⟪u', dir⟫ ≤ δ_g / 2 := by
    calc ε * ⟪u', dir⟫ ≤ ε * M := mul_le_mul_of_nonneg_left hcs hε0.le
      _ ≤ (δ_g / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = δ_g / 2 := by field_simp [hM.ne']
  linarith

/-- Rules out belts of length `2m ≥ 8` (`m ≥ 4`) by projecting the local lattice tiling at a
generic ridge point onto the unit circle of the 2D belt plane. -/
lemma belt_m_le_three_of_tiling {k m : ℕ} (hm4 : 4 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))))
    {u₁ u₂ x₀ e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁W : e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (he₂W : e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (hW_span : ∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2))) (θ Δ : Fin (2 * m) → ℝ)
    (hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔ ∃ j, u j = w)
    (hu0 : u ⟨0, by omega⟩ = u₁) (hu1 : u ⟨1, by omega⟩ = u₂)
    (hu_neg : ∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j)
    (hθ_eq : ∀ j, θ j = planeAng e₁ e₂ (u j)) (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j)) :
    False := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hu_mem : ∀ j, u j ∈ facetNormals S ∧ u j ∈ W := fun j => (hu_surj (u j)).mpr ⟨j, rfl⟩
  have hu_ne0 : ∀ j, u j ≠ 0 := fun j => facetNormal_ne_zero (Nat.succ_pos _) (hu_mem j).1
  have hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi) := fun j => by rw [hθ_eq]; exact planeAng_mem_Ico e₁ e₂ _
  obtain ⟨x, hx_rel, hx_gen⟩ := exists_generic_ridge_point h0 b he₁ he₂ he₁₂ he₁W he₂W hW_span hx₀
  obtain ⟨V_x, ε, hε0, h0_Vx, hVx_mem, hε_cov, hε_inact⟩ := exists_local_tile_radius h0 b hx_rel.1
  let φ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun t => Real.cos t • e₁ + Real.sin t • e₂
  have hφ_norm : ∀ t, ‖φ t‖ = 1 := fun t => by
    have hsq : ‖φ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
      have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
      dsimp only [φ]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        he11, he22, he₁₂, he21]; nlinarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (φ t)]
  have hφ_inn : ∀ (j : Fin (2 * m)) (t : ℝ), ⟪u j, φ t⟫ = ‖u j‖ * Real.cos (t - θ j) := fun j t => by
    obtain ⟨hc, hs⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem j).2) (hu_ne0 j)
    rw [← hθ_eq j] at hc hs
    have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
    conv_lhs => rw [hW_span (u j) (hu_mem j).2]
    dsimp only [φ]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      he11, he22, he₁₂, he21]
    rw [Real.cos_sub, hc, hs]; field_simp [(norm_ne_zero_iff.mpr (hu_ne0 j))]; ring
  let openArc : EuclideanSpace ℝ (Fin (k + 2)) → Set ℝ := fun w => {t ∈ Ico 0 (2 * Real.pi) | x + ε • φ t - w ∈ interior P}
  have hopenArc_E : ∀ w ∈ V_x, ∀ j : Fin (2 * m), activeNormals S (x - w) = {u j} →
      openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) := fun w hw j hact => by
    have h1 : ⟪u j, x - w⟫ = 1 := (mem_activeNormals.mp (by rw [hact]; exact Finset.mem_singleton_self _)).2
    ext t; constructor
    · rintro ⟨ht, hint⟩
      have hlt := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mp hint (u j) (hu_mem j).1
      rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn] at hlt
      exact (cos_lt_zero_iff_arcOpen ht).mp (by nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j))])
    · intro harc; refine ⟨harc.1, (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' => ?_⟩
      by_cases hm : u' ∈ activeNormals S (x - w)
      · rw [hact, Finset.mem_singleton] at hm; subst hm
        rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn]
        nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j)), (cos_lt_zero_iff_arcOpen harc.1).mpr harc]
      · exact hε_inact w hw u' hu' hm (φ t) (hφ_norm t)
  have hopenArc_C : ∀ w ∈ V_x, ∀ j : Fin (2 * m), activeNormals S (x - w) = {u j, u (nextIdx j)} →
      openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) := fun w hw j hact => by
    have h1 : ⟪u j, x - w⟫ = 1 := (mem_activeNormals.mp (by rw [hact]; exact Finset.mem_insert_self _ _)).2
    have h2 : ⟪u (nextIdx j), x - w⟫ = 1 :=
      (mem_activeNormals.mp (by rw [hact]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
    have hnext_arc : arcOpen (θ (nextIdx j) + Real.pi / 2) (θ (nextIdx j) + 3 * Real.pi / 2) =
        arcOpen (θ j + Δ j + Real.pi / 2) (θ j + Δ j + 3 * Real.pi / 2) := by
      by_cases hlast : j.1 + 1 < 2 * m
      · rw [(hθ_next j).1 hlast]
      · have hmod := (hθ_next j).2 hlast
        ext t; refine and_congr_right fun _ => ⟨fun ⟨n, a, b⟩ => ⟨n + 1, by push_cast; linarith, by push_cast; linarith⟩,
          fun ⟨n, a, b⟩ => ⟨n - 1, by push_cast; linarith, by push_cast; linarith⟩⟩
    ext t; constructor
    · rintro ⟨ht, hint⟩
      have hlt1 := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mp hint (u j) (hu_mem j).1
      have hlt2 := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mp hint (u (nextIdx j)) (hu_mem (nextIdx j)).1
      rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn] at hlt1
      rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h2, hφ_inn] at hlt2
      have ha1 := (cos_lt_zero_iff_arcOpen ht).mp (show Real.cos (t - θ j) < 0 by nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j))])
      have ha2 := (cos_lt_zero_iff_arcOpen ht).mp (show Real.cos (t - θ (nextIdx j)) < 0 by nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 (nextIdx j)))])
      rw [hnext_arc] at ha2; exact (arcOpen_inter_consec (hΔ_pos j) (hΔ_lt j)).mp ⟨ha1, ha2⟩
    · intro harc; obtain ⟨ha1, ha2⟩ := (arcOpen_inter_consec (hΔ_pos j) (hΔ_lt j)).mpr harc
      rw [← hnext_arc] at ha2
      refine ⟨harc.1, (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' => ?_⟩
      by_cases hm : u' ∈ activeNormals S (x - w)
      · rw [hact, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn]
          nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j)), (cos_lt_zero_iff_arcOpen harc.1).mpr ha1]
        · rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h2, hφ_inn]
          nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 (nextIdx j))), (cos_lt_zero_iff_arcOpen harc.1).mpr ha2]
      · exact hε_inact w hw u' hu' hm (φ t) (hφ_norm t)
  have h0_act : activeNormals S (x - 0) = {u ⟨0, by omega⟩, u (nextIdx ⟨0, by omega⟩)} := by
    have h1' : nextIdx ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
    rw [h1', hu0, hu1]; ext u'; simp only [mem_activeNormals, sub_zero, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hH, heq⟩ => by by_contra h'; push Not at h'; linarith [hx_rel.2.2.2 u' hH h'.1 h'.2],
      fun h => by rcases h with rfl | rfl; exact ⟨hu₁, hx_rel.2.1⟩; exact ⟨hu₂, hx_rel.2.2.1⟩⟩
  exact belt_circle_packing_le_three hm4 V_x 0 h0_Vx θ Δ hθ_mem hθ_strict hθ0 hθ_high
    hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next openArc (fun _ _ _ ht => ht.1)
    (fun w₁ hw₁ w₂ hw₂ hne' => Set.disjoint_left.mpr fun t ht1 ht2 =>
      Set.disjoint_left.mp (hdisj w₁ (hVx_mem w₁ hw₁).1 w₂ (hVx_mem w₂ hw₂).1 hne')
        ⟨x + ε • φ t - w₁, ht1.2, add_sub_cancel w₁ _⟩ ⟨x + ε • φ t - w₂, ht2.2, add_sub_cancel w₂ _⟩)
    (fun t ht hncos => by
      obtain ⟨w, hwL, hmemP⟩ := hcov (x + ε • φ t)
      have hwVx : w ∈ V_x := hε_cov w hwL _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0, hφ_norm, mul_one]
        linarith) hmemP
      refine ⟨w, hwVx, ht, (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' => ?_⟩
      by_cases hact : u' ∈ activeNormals S (x - w)
      · refine lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hmemP u' hu') fun heq => ?_
        obtain ⟨j, rfl⟩ := (hu_surj u').mp ⟨hu', hx_gen w hwL (hVx_mem w hwVx).2 u' hact⟩
        rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right,
          (mem_activeNormals.mp hact).2, hφ_inn] at heq
        exact hncos j ((mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : ε * (‖u j‖ * Real.cos (t - θ j)) = 0)).resolve_left hε0.ne')).resolve_left
          (norm_ne_zero_iff.mpr (hu_ne0 j)))
      · exact hε_inact w hwVx u' hu' hact (φ t) (hφ_norm t))
    (fun w hw => by
      have hwL : w ∈ lattice b := (hVx_mem w hw).1
      have hxwP : x - w ∈ P := (hVx_mem w hw).2
      have hact_ne : (activeNormals S (x - w)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hint : x - w ∈ interior P := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' =>
          lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hxwP u' hu') fun heq =>
            by have := mem_activeNormals.mpr ⟨hu', heq⟩; rw [hemp] at this; exact Finset.notMem_empty _ this
        by_cases hw0 : w = 0
        · rw [hw0, sub_zero] at hint; linarith [(mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 x).mp hint u₁ hu₁, hx_rel.2.1]
        · have hcl : x ∈ closure (interior P) := by
            rw [hP_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩, hP_comp.isClosed.closure_eq]; exact hx_rel.1
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl _ ((Homeomorph.addLeft w).isOpenMap _ isOpen_interior)
            ⟨x - w, hint, add_sub_cancel w x⟩
          exact Set.disjoint_left.mp (hdisj 0 (Submodule.zero_mem _) w hwL (Ne.symm hw0)) ⟨y, hy2, zero_add y⟩ hy1
      rcases belt_active_singleton_or_consec (by omega) h0 he₁ he₂ he₁₂ hW_span hu_surj hu_neg hθ_eq hθ_strict hθ0 hθ_high
        hxwP hact_ne (hx_gen w hwL hxwP) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨j, hopenArc_E w hw j hj⟩
      · exact Or.inr ⟨j, hopenArc_C w hw j hj⟩)
    (hopenArc_C 0 h0_Vx ⟨0, by omega⟩ h0_act)

/-- Venkov–McMullen Belt Theorem: every belt around a ridge of a centered parallelohedron
has length `4` or `6`, and for a `6`-belt `v u₁ - v u₂ + v u₃ = 0`. -/
theorem parallelohedron_belt_four_or_six {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    let W := Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin (k + 2))))
    ((∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, -u₁, -u₂} : Finset _)) ∧
      ∀ x ∈ relintRidge S u₁ u₂,
        x - v u₁ ∈ relintRidge S u₂ (-u₁) ∧
        x - v u₂ ∈ relintRidge S (-u₂) u₁ ∧
        x - (v u₁ + v u₂) ∈ relintRidge S (-u₁) (-u₂)) ∨
    (∃ u₃ ∈ facetNormals S, u₃ ∈ W ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ u₃ ≠ -u₁ ∧ u₃ ≠ -u₂ ∧
      (∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _)) ∧
      v u₁ - v u₂ + v u₃ = 0 ∧
      (∀ x ∈ relintRidge S u₁ u₂,
        x - v u₁ ∈ relintRidge S u₃ (-u₁) ∧
        x - v u₂ ∈ relintRidge S (-u₂) (-u₃))) := by
  classical
  obtain ⟨e₁, e₂, m, hm_ge2, u, θ, he₁, he₂, he₁₂, he₁W, he₂W, hW_span, hu_inj, hu_surj,
    hu0, hu1, hu_neg, hθ_eq, hθ_strict, hθ0, hθ_high, _⟩ :=
    belt_cyclic_structure hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne hx₀
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi) := fun j => by rw [hθ_eq]; exact planeAng_mem_Ico e₁ e₂ _
  let Δ : Fin (2 * m) → ℝ := fun j => if j.1 + 1 < 2 * m then θ (nextIdx j) - θ j else 2 * Real.pi - θ j
  have hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ (nextIdx j) = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ (nextIdx j) + 2 * Real.pi = θ j + Δ j) := fun j => by
    constructor <;> intro h <;> dsimp only [Δ]
    · rw [if_pos h]; ring
    · rw [if_neg h]
      have h0' : θ (nextIdx j) = θ ⟨0, by omega⟩ := congr_arg θ (Fin.ext (by
        have := j.2; dsimp only [nextIdx]; rw [show j.1 + 1 = 2 * m by omega, Nat.mod_self]))
      rw [h0', hθ0]; ring
  have hΔ_pos : ∀ j, 0 < Δ j := fun j => by
    dsimp only [Δ]; split_ifs with h
    · linarith [hθ_strict (show j < nextIdx j by change j.1 < (j.1 + 1) % (2 * m); rw [Nat.mod_eq_of_lt h]; omega)]
    · linarith [(hθ_mem j).2]
  have hΔ_opp : ∀ j : Fin (2 * m), Δ (oppIdx j) = Δ j := fun j => by
    have hj_lt := j.2
    by_cases h1 : j.1 + 1 < m
    · have ho : (oppIdx j).1 = j.1 + m := Nat.mod_eq_of_lt (by omega)
      dsimp only [Δ]; rw [if_pos (by omega), if_pos (by omega)]
      have eA : θ (nextIdx (oppIdx j)) = θ ⟨(j.1 + 1) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [ho, Nat.mod_eq_of_lt (by omega)]; omega))
      have eB : θ (oppIdx j) = θ ⟨j.1 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
      have eC : θ (nextIdx j) = θ ⟨j.1 + 1, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)))
      rw [eA, eB, eC, hθ_high ⟨j.1 + 1, by omega⟩, hθ_high ⟨j.1, by omega⟩]; ring
    · by_cases h2 : j.1 + 1 = m
      · have ho : (oppIdx j).1 = 2 * m - 1 := by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only [Δ]; rw [if_neg (by omega), if_pos (by omega)]
        have eB : θ (oppIdx j) = θ ⟨j.1 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
        have eC : θ (nextIdx j) = θ ⟨0 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
        rw [eB, eC, hθ_high ⟨j.1, by omega⟩, hθ_high ⟨0, by omega⟩, hθ0]; ring
      · by_cases h3 : j.1 + 1 < 2 * m
        · have ho : (oppIdx j).1 = j.1 - m := by
            dsimp only [oppIdx]; rw [show j.1 + m = (j.1 - m) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp only [Δ]; rw [if_pos (by omega), if_pos h3]
          have eA : θ (nextIdx (oppIdx j)) = θ ⟨j.1 - m + 1, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [ho, Nat.mod_eq_of_lt (by omega)]))
          have eB : θ (oppIdx j) = θ ⟨j.1 - m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          have eC : θ (nextIdx j) = θ ⟨(j.1 - m + 1) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [Nat.mod_eq_of_lt h3]; omega))
          have eD : θ j = θ ⟨(j.1 - m) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          rw [eA, eB, eC, eD, hθ_high ⟨j.1 - m + 1, by omega⟩, hθ_high ⟨j.1 - m, by omega⟩]; ring
        · have ho : (oppIdx j).1 = m - 1 := by
            dsimp only [oppIdx]; rw [show j.1 + m = (m - 1) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp only [Δ]; rw [if_pos (by omega), if_neg h3]
          have eA : θ (nextIdx (oppIdx j)) = θ ⟨0 + m, by omega⟩ := congr_arg θ (Fin.ext (by
            dsimp only [nextIdx]; rw [ho, Nat.mod_eq_of_lt (by omega)]; omega))
          have eB : θ (oppIdx j) = θ ⟨m - 1, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          have eD : θ j = θ ⟨(m - 1) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          rw [eA, eB, eD, hθ_high ⟨0, by omega⟩, hθ_high ⟨m - 1, by omega⟩, hθ0]; ring
  have hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi := by
    have htele : ∀ n (hn : n ≤ m), ∑ i : Fin n, Δ ⟨i.1, by omega⟩ = θ ⟨n, by omega⟩ := fun n hn => by
      induction n with
      | zero => simp [hθ0]
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]
        have hstep : Δ ⟨n, by omega⟩ = θ ⟨n + 1, by omega⟩ - θ ⟨n, by omega⟩ := by
          dsimp only [Δ]; rw [if_pos (by omega)]
          rw [congr_arg θ (Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)) : nextIdx ⟨n, by omega⟩ = ⟨n + 1, by omega⟩)]
        rw [hstep]; ring
    have hθm : θ ⟨m, by omega⟩ = θ ⟨0 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
    rw [htele m le_rfl, hθm, hθ_high ⟨0, by omega⟩, hθ0, zero_add]
  have hΔ_lt : ∀ j, Δ j < Real.pi := fun j => by
    have hlow : ∀ i : Fin m, Δ ⟨i.1, by omega⟩ < Real.pi := fun i => by
      set i' : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hne' : i' ≠ i := fun h => by
        have hv := congr_arg Fin.val h; dsimp only [i'] at hv; have := i.2
        by_cases hl : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, i'} : Finset (Fin m)))
        (fun r _ _ => (hΔ_pos ⟨r.1, by omega⟩).le)
      rw [Finset.sum_pair hne'.symm, hΔ_sum] at hsum; linarith [hΔ_pos ⟨i'.1, by omega⟩]
    by_cases hj : j.1 < m
    · exact hlow ⟨j.1, hj⟩
    · have hj_lt := j.2
      rw [congr_arg Δ (Fin.ext (by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega) : j = oppIdx ⟨j.1 - m, by omega⟩),
        hΔ_opp]; exact hlow ⟨j.1 - m, by omega⟩
  have hm_2_or_3 : m = 2 ∨ m = 3 := by
    by_contra hnot; push Not at hnot
    exact belt_m_le_three_of_tiling (by omega) h0 b hcov hdisj hu₁ hu₂ hx₀ he₁ he₂ he₁₂ he₁W he₂W hW_span
      u θ Δ hu_surj hu0 hu1 hu_neg hθ_eq hθ_strict hθ0 hθ_high hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next
  rcases hm_2_or_3 with rfl | rfl
  · have hu0' : u 0 = u₁ := hu0
    have hu1' : u 1 = u₂ := hu1
    have hB4 : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔ w ∈ ({u₁, u₂, -u₁, -u₂} : Finset _) := by
      intro w; simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hu_surj w]
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j
        · exact Or.inl hu0'
        · exact Or.inr (Or.inl hu1')
        · exact Or.inr (Or.inr (Or.inl (by have h := hu_neg 0; rw [hu0'] at h; exact h)))
        · exact Or.inr (Or.inr (Or.inr (by have h := hu_neg 1; rw [hu1'] at h; exact h)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, hu0'⟩
        · exact ⟨1, hu1'⟩
        · exact ⟨2, by have h := hu_neg 0; rw [hu0'] at h; exact h⟩
        · exact ⟨3, by have h := hu_neg 1; rw [hu1'] at h; exact h⟩
    exact Or.inl ⟨hB4, four_belt_shifts hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne hB4⟩
  · exact Or.inr ⟨u 2, six_belt_shifts_and_relation hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift
      hu₁ hu₂ hne hx₀ he₁ he₂ he₁₂ hW_span u θ hu_inj hu_surj hu0 hu1 hu_neg hθ_eq hθ_strict hθ0 hθ_high⟩

/- ### Part 1: Facet Translation Vectors from Exposed Lattice Tiling -/

/-- If `x + n • w ∈ P` for all `n : ℕ` and `P` is bounded, then `w = 0`. -/
lemma eq_zero_of_add_nsmul_mem_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hbd : Bornology.IsBounded P) {x w : E} (h : ∀ n : ℕ, x + (n : ℝ) • w ∈ P) :
    w = 0 := by
  by_contra hw
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨n, hn⟩ := exists_nat_gt ((max R 0 + ‖x‖ + 1) / ‖w‖)
  have hmem := hR (h n)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have htri : (n : ℝ) * ‖w‖ - ‖x‖ ≤ ‖x + (n : ℝ) • w‖ := by
    have h1 := norm_sub_le (x + (n : ℝ) • w) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at h1
    linarith
  have hmul : max R 0 + ‖x‖ + 1 < (n : ℝ) * ‖w‖ := (div_lt_iff₀ hwn).mp hn
  linarith [le_max_left R 0]

/-- Small tangential perturbation stays inside `facet (convexHull ℝ S) u` from a relative-interior point. -/
lemma relintFacet_add_smul_mem {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)))
    {u x₀ w : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S)
    (hx₀ : x₀ ∈ relintFacet S u) (hw : ⟪u, w⟫ = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      x₀ + δ • w ∈ facet (convexHull ℝ (S : Set _)) u ∧
      x₀ - δ • w ∈ facet (convexHull ℝ (S : Set _)) u := by
  classical
  let H' : Finset (EuclideanSpace ℝ (Fin d)) := (facetNormals S).erase u
  have h1p : ∀ δ : ℝ, ⟪u, x₀ + δ • w⟫ = 1 := fun δ => by
    rw [inner_add_right, inner_smul_right, hx₀.2.1, hw, mul_zero, add_zero]
  have h1m : ∀ δ : ℝ, ⟪u, x₀ - δ • w⟫ = 1 := fun δ => by
    rw [inner_sub_right, inner_smul_right, hx₀.2.1, hw, mul_zero, sub_zero]
  by_cases hH' : H'.Nonempty
  · let gaps : Finset ℝ := H'.image (fun u' => 1 - ⟪u', x₀⟫)
    have hgap : 0 < gaps.min' (hH'.image _) := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨u', hu', rfl⟩
      have ⟨hu'ne, hu'H⟩ := Finset.mem_erase.mp hu'
      linarith [hx₀.2.2 u' hu'H hu'ne]
    set g := gaps.min' (hH'.image _)
    let M : ℝ := (facetNormals S).sup' ⟨u, hu⟩ (fun u' => ‖u'‖)
    have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr (facetNormal_ne_zero hd hu))
      (Finset.le_sup' (f := fun u' : EuclideanSpace ℝ (Fin d) => ‖u'‖) hu)
    let δ : ℝ := g / (2 * M * (‖w‖ + 1))
    have hδ : 0 < δ := by positivity
    have hbound_aux : ∀ u' ∈ facetNormals S, u' ≠ u → δ * |⟪u', w⟫| ≤ (1 - ⟪u', x₀⟫) / 2 := by
      intro u' hu' hne
      have hg_le : g ≤ 1 - ⟪u', x₀⟫ :=
        Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨u', Finset.mem_erase.mpr ⟨hne, hu'⟩, rfl⟩)
      have hu'M : ‖u'‖ ≤ M := Finset.le_sup' (f := fun a : EuclideanSpace ℝ (Fin d) => ‖a‖) hu'
      have hcs : |⟪u', w⟫| ≤ M * ‖w‖ :=
        (abs_real_inner_le_norm u' w).trans (mul_le_mul_of_nonneg_right hu'M (norm_nonneg w))
      have h1 : δ * |⟪u', w⟫| ≤ δ * (M * (‖w‖ + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) hδ.le
      have h2 : δ * (M * (‖w‖ + 1)) = g / 2 := by
        dsimp only [δ]; field_simp [hM_pos.ne', (show (0 : ℝ) < ‖w‖ + 1 by positivity).ne']
      linarith
    refine ⟨δ, hδ, ⟨(mem_convexHull_iff_facetNormals h0 _).mpr fun u' hu' => ?_, h1p δ⟩,
      ⟨(mem_convexHull_iff_facetNormals h0 _).mpr fun u' hu' => ?_, h1m δ⟩⟩
    · by_cases heq : u' = u
      · subst heq; linarith [h1p δ]
      · have hb := hbound_aux u' hu' heq
        rw [inner_add_right, inner_smul_right]
        linarith [mul_le_mul_of_nonneg_left (le_abs_self (⟪u', w⟫)) hδ.le, hx₀.2.2 u' hu' heq]
    · by_cases heq : u' = u
      · subst heq; linarith [h1m δ]
      · have hb := hbound_aux u' hu' heq
        rw [inner_sub_right, inner_smul_right]
        linarith [mul_le_mul_of_nonneg_left (neg_le_abs (⟪u', w⟫)) hδ.le, hx₀.2.2 u' hu' heq]
  · refine ⟨1, zero_lt_one, ⟨(mem_convexHull_iff_facetNormals h0 _).mpr fun u' hu' => ?_, h1p 1⟩,
      ⟨(mem_convexHull_iff_facetNormals h0 _).mpr fun u' hu' => ?_, h1m 1⟩⟩
    · have heq : u' = u := by by_contra hne; exact hH' ⟨u', Finset.mem_erase.mpr ⟨hne, hu'⟩⟩
      subst heq; linarith [h1p 1]
    · have heq : u' = u := by by_contra hne; exact hH' ⟨u', Finset.mem_erase.mpr ⟨hne, hu'⟩⟩
      subst heq; linarith [h1m 1]

/-- Any proper exposed face of `convexHull ℝ S` containing a point of `relintFacet S u` equals `facet P u`. -/
lemma exposed_eq_facet_of_mem_relint {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)))
    {u x₀ : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S)
    (hx₀ : x₀ ∈ relintFacet S u)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF_exp : IsExposed ℝ (convexHull ℝ (S : Set _)) F)
    (hx₀F : x₀ ∈ F) (hF_ne : F ≠ convexHull ℝ (S : Set _)) :
    F = facet (convexHull ℝ (S : Set _)) u := by
  obtain ⟨l, hFl⟩ := hF_exp ⟨x₀, hx₀F⟩
  have hl_ne : l ≠ 0 := by
    intro hl0; apply hF_ne; rw [hFl]; ext z; simp [hl0]
  have hx₀_max : ∀ y ∈ convexHull ℝ (S : Set _), l y ≤ l x₀ := (hFl ▸ hx₀F).2
  have hl_orth : ∀ w : EuclideanSpace ℝ (Fin d), ⟪u, w⟫ = 0 → l w = 0 := by
    intro w hw
    obtain ⟨δ, hδ, hp, hm⟩ := relintFacet_add_smul_mem hd h0 hu hx₀ hw
    have h1 := hx₀_max _ hp.1
    have h2 := hx₀_max _ hm.1
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp (by linarith : δ * l w = 0)).resolve_left hδ.ne'
  have hu_ne : u ≠ 0 := facetNormal_ne_zero hd hu
  have hl_eq : ∀ y : EuclideanSpace ℝ (Fin d), l y = (l u / ‖u‖ ^ 2) * ⟪u, y⟫ := fun y => by
    let w := y - (⟪u, y⟫ / ‖u‖ ^ 2) • u
    have hw : ⟪u, w⟫ = 0 := by
      dsimp only [w]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hu_ne]; ring
    have hlw := hl_orth w hw
    dsimp only [w] at hlw; rw [map_sub, map_smul, smul_eq_mul] at hlw
    linarith [show ⟪u, y⟫ / ‖u‖ ^ 2 * l u = (l u / ‖u‖ ^ 2) * ⟪u, y⟫ by ring]
  have hc_pos : 0 < l u / ‖u‖ ^ 2 := by
    have h0_le := hx₀_max 0 (interior_subset h0)
    rw [map_zero, hl_eq x₀, hx₀.2.1, mul_one] at h0_le
    rcases lt_or_eq_of_le h0_le with hpos | heq0
    · exact hpos
    · exfalso; apply hl_ne; ext y; rw [hl_eq y, ← heq0, zero_mul]; rfl
  rw [hFl]; ext y; simp only [Set.mem_ofPred_eq, facet]
  constructor
  · rintro ⟨hyP, hymax⟩
    refine ⟨hyP, le_antisymm ((mem_convexHull_iff_facetNormals h0 y).mp hyP u hu) ?_⟩
    have hle := hymax x₀ hx₀.1
    rw [hl_eq x₀, hl_eq y, hx₀.2.1, mul_one] at hle
    nlinarith
  · rintro ⟨hyP, hy1⟩
    refine ⟨hyP, fun z hzP => ?_⟩
    rw [hl_eq z, hl_eq y, hy1, mul_one]
    simpa [mul_one] using mul_le_mul_of_nonneg_left ((mem_convexHull_iff_facetNormals h0 z).mp hzP u hu) hc_pos.le

/-- Existence of a lattice shift realizing each facet `facet P u` as `P ∩ (P + t)`. -/
lemma exists_facet_shift_of_exposed {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ t ∈ lattice b, x - t ∈ convexHull ℝ (S : Set _))
    (hexp : ∀ t ∈ lattice b, t ≠ 0 →
      IsExposed ℝ (convexHull ℝ (S : Set _)) {y ∈ convexHull ℝ (S : Set _) | y - t ∈ convexHull ℝ (S : Set _)})
    {u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ facetNormals S) :
    ∃ t ∈ lattice b, t ≠ 0 ∧
      {y ∈ convexHull ℝ (S : Set _) | y - t ∈ convexHull ℝ (S : Set _)} =
        facet (convexHull ℝ (S : Set _)) u := by
  classical
  have hd : 0 < k + 2 := by omega
  have hP_comp : IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) :=
    S.finite_toSet.isCompact_convexHull ℝ
  have hP_closed : IsClosed (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) := hP_comp.isClosed
  have hP_bd : Bornology.IsBounded (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) := hP_comp.isBounded
  obtain ⟨x₀, hx₀⟩ := relintFacet_nonempty hd hu
  have hseq : ∀ n : ℕ, ∃ t ∈ lattice b, t ≠ 0 ∧
      (1 + ((n : ℝ) + 1)⁻¹) • x₀ - t ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
    intro n
    obtain ⟨t, ht, hmem⟩ := hcov ((1 + ((n : ℝ) + 1)⁻¹) • x₀)
    refine ⟨t, ht, ?_, hmem⟩
    intro ht0; subst ht0; rw [sub_zero] at hmem
    have hle := (mem_convexHull_iff_facetNormals h0 _).mp hmem u hu
    rw [inner_smul_right, hx₀.2.1, mul_one] at hle
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  choose t ht_lat ht_ne ht_mem using hseq
  obtain ⟨R, hR⟩ := hP_bd.subset_closedBall (0 : EuclideanSpace ℝ (Fin (k + 2)))
  have hbd_t : ∀ n : ℕ, ‖t n‖ ≤ 2 * ‖x₀‖ + max R 0 := by
    intro n
    have hmemR := hR (ht_mem n)
    rw [Metric.mem_closedBall, dist_zero_right] at hmemR
    calc ‖t n‖ = ‖(1 + ((n : ℝ) + 1)⁻¹) • x₀ - ((1 + ((n : ℝ) + 1)⁻¹) • x₀ - t n)‖ := by congr 1; abel
      _ ≤ ‖(1 + ((n : ℝ) + 1)⁻¹) • x₀‖ + ‖(1 + ((n : ℝ) + 1)⁻¹) • x₀ - t n‖ := norm_sub_le _ _
      _ = (1 + ((n : ℝ) + 1)⁻¹) * ‖x₀‖ + ‖(1 + ((n : ℝ) + 1)⁻¹) • x₀ - t n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ 2 * ‖x₀‖ + max R 0 := by
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        nlinarith [norm_nonneg x₀, le_max_left R 0]
  have hrange_fin : (Set.range t).Finite :=
    (finite_lattice_inter_closedBall b (2 * ‖x₀‖ + max R 0)).subset fun _ ⟨n, hn⟩ => hn ▸ ⟨ht_lat n, hbd_t n⟩
  have hinf_fiber : ∃ v ∈ Set.range t, (t ⁻¹' {v}).Infinite := by
    by_contra hall; push Not at hall
    have huniv : (Set.univ : Set ℕ) = ⋃ v ∈ Set.range t, t ⁻¹' {v} := by ext n; simp
    exact Set.infinite_univ (huniv ▸ hrange_fin.biUnion fun v hv => hall v hv)
  obtain ⟨v₀, ⟨n₀, rfl⟩, hinf⟩ := hinf_fiber
  have hx₀_v₀ : x₀ - t n₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
    rw [← hP_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x₀‖ / ε)
    obtain ⟨m, hm_eq, hm_gt⟩ : ∃ m ∈ t ⁻¹' {t n₀}, N < m := by
      by_contra hall; push Not at hall
      exact hinf ((Set.finite_le_nat N).subset fun m hm => hall m hm)
    have htm : t m = t n₀ := hm_eq
    refine ⟨(1 + ((m : ℝ) + 1)⁻¹) • x₀ - t n₀, htm ▸ ht_mem m, ?_⟩
    rw [dist_eq_norm, show x₀ - t n₀ - ((1 + ((m : ℝ) + 1)⁻¹) • x₀ - t n₀) =
      -(((m : ℝ) + 1)⁻¹ • x₀) by module, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hgt : ‖x₀‖ / ε < (m : ℝ) + 1 := lt_trans hN (by exact_mod_cast (by omega : N < m + 1))
    have hmul := (div_lt_iff₀ hε).mp hgt
    rw [inv_mul_eq_div, div_lt_iff₀ hm_pos]; linarith
  have hF_ne : {y ∈ convexHull ℝ (S : Set _) | y - t n₀ ∈ convexHull ℝ (S : Set _)} ≠
      convexHull ℝ (S : Set _) := by
    intro hEq
    have hwalk : ∀ m : ℕ, (0 : EuclideanSpace ℝ (Fin (k + 2))) + (m : ℝ) • (-t n₀) ∈
        convexHull ℝ (S : Set _) := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero, zero_smul, add_zero]; exact interior_subset h0
      | succ m ih =>
        have hstep : (0 + (m : ℝ) • (-t n₀)) - t n₀ ∈ convexHull ℝ (S : Set _) := (hEq.symm ▸ ih).2
        have hrew : (0 : EuclideanSpace ℝ (Fin (k + 2))) + ((m + 1 : ℕ) : ℝ) • (-t n₀) =
            (0 + (m : ℝ) • (-t n₀)) - t n₀ := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
        rw [hrew]; exact hstep
    exact ht_ne n₀ (neg_eq_zero.mp (eq_zero_of_add_nsmul_mem_bounded hP_bd hwalk))
  exact ⟨t n₀, ht_lat n₀, ht_ne n₀,
    exposed_eq_facet_of_mem_relint hd h0 hu hx₀ (hexp (t n₀) (ht_lat n₀) (ht_ne n₀)) ⟨hx₀.1, hx₀_v₀⟩ hF_ne⟩

/-- The opposite-shift exposed face of `facet P u` is `facet P (-u)`. -/
lemma facet_shift_eq_neg_facet {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hexp : ∀ t ∈ lattice b, t ≠ 0 →
      IsExposed ℝ (convexHull ℝ (S : Set _)) {y ∈ convexHull ℝ (S : Set _) | y - t ∈ convexHull ℝ (S : Set _)})
    {u t : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ facetNormals S)
    (ht_lat : t ∈ lattice b) (ht_ne : t ≠ 0)
    (ht_fac : {y ∈ convexHull ℝ (S : Set _) | y - t ∈ convexHull ℝ (S : Set _)} =
      facet (convexHull ℝ (S : Set _)) u) :
    ∀ x, x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - t ∈ facet (convexHull ℝ (S : Set _)) (-u) := by
  have hd : 0 < k + 2 := by omega
  have hP_bd : Bornology.IsBounded (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) :=
    (S.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hP_symm : ∀ (x : EuclideanSpace ℝ (Fin (k + 2))), x ∈ convexHull ℝ (S : Set _) → -x ∈ convexHull ℝ (S : Set _) := fun x hx => by
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro w hw
    simpa [inner_neg_left, inner_neg_right] using hx (-w) ((neg_mem_facetNormals_of_symm hS_symm).mpr hw)
  have hnu : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
  have hneg_lat : -t ∈ lattice b := (Submodule.span ℤ (Set.range b)).neg_mem ht_lat
  have hneg_ne : -t ≠ 0 := neg_ne_zero.mpr ht_ne
  have hFneg_eq : {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} =
      (fun z => z - t) '' facet (convexHull ℝ (S : Set _)) u := by
    ext y; simp only [Set.mem_ofPred_eq, sub_neg_eq_add, Set.mem_image]
    constructor
    · rintro ⟨hyP, hytP⟩
      refine ⟨y + t, ?_, add_sub_cancel_right y t⟩
      rw [← ht_fac]; exact ⟨hytP, by rwa [add_sub_cancel_right]⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← ht_fac] at hz; exact ⟨hz.2, by rw [sub_add_cancel]; exact hz.1⟩
  obtain ⟨x₀, hx₀⟩ := relintFacet_nonempty hd hu
  have hFneg_ne : {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)}.Nonempty :=
    ⟨x₀ - t, hFneg_eq ▸ ⟨x₀, ⟨hx₀.1, hx₀.2.1⟩, rfl⟩⟩
  obtain ⟨l, hl_eq_set⟩ := hexp (-t) hneg_lat hneg_ne hFneg_ne
  have hl_ne : l ≠ 0 := by
    intro hl0
    have hEq : {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} =
        convexHull ℝ (S : Set _) := by rw [hl_eq_set]; ext z; simp [hl0]
    have hwalk : ∀ m : ℕ, (0 : EuclideanSpace ℝ (Fin (k + 2))) + (m : ℝ) • t ∈
        convexHull ℝ (S : Set _) := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero, zero_smul, add_zero]; exact interior_subset h0
      | succ m ih =>
        have hstep : (0 + (m : ℝ) • t) - (-t) ∈ convexHull ℝ (S : Set _) := (hEq.symm ▸ ih).2
        have hrew : (0 : EuclideanSpace ℝ (Fin (k + 2))) + ((m + 1 : ℕ) : ℝ) • t =
            (0 + (m : ℝ) • t) - (-t) := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_neg_eq_add]; abel
        rw [hrew]; exact hstep
    exact ht_ne (eq_zero_of_add_nsmul_mem_bounded hP_bd hwalk)
  have hx₀F : x₀ - t ∈ {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} :=
    hFneg_eq ▸ ⟨x₀, ⟨hx₀.1, hx₀.2.1⟩, rfl⟩
  have hmax : ∀ y ∈ convexHull ℝ (S : Set _), l y ≤ l (x₀ - t) := (hl_eq_set ▸ hx₀F).2
  have hl_orth : ∀ w : EuclideanSpace ℝ (Fin (k + 2)), ⟪u, w⟫ = 0 → l w = 0 := by
    intro w hw
    obtain ⟨δ, hδ, hp, hm⟩ := relintFacet_add_smul_mem hd h0 hu hx₀ hw
    have hp' : (x₀ - t) + δ • w ∈ convexHull ℝ (S : Set _) := by
      have hmem : (x₀ + δ • w) - t ∈ {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} :=
        hFneg_eq ▸ ⟨x₀ + δ • w, hp, rfl⟩
      simpa [add_sub_right_comm] using hmem.1
    have hm' : (x₀ - t) - δ • w ∈ convexHull ℝ (S : Set _) := by
      have hmem : (x₀ - δ • w) - t ∈ {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} :=
        hFneg_eq ▸ ⟨x₀ - δ • w, hm, rfl⟩
      simpa [sub_right_comm] using hmem.1
    have h1 := hmax _ hp'
    have h2 := hmax _ hm'
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp (by linarith : δ * l w = 0)).resolve_left hδ.ne'
  have hu_ne : u ≠ 0 := facetNormal_ne_zero hd hu
  have hl_form : ∀ y : EuclideanSpace ℝ (Fin (k + 2)), l y = (l u / ‖u‖ ^ 2) * ⟪u, y⟫ := fun y => by
    let w := y - (⟪u, y⟫ / ‖u‖ ^ 2) • u
    have hw : ⟪u, w⟫ = 0 := by
      dsimp only [w]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hu_ne]; ring
    have hlw := hl_orth w hw
    dsimp only [w] at hlw; rw [map_sub, map_smul, smul_eq_mul] at hlw
    linarith [show ⟪u, y⟫ / ‖u‖ ^ 2 * l u = (l u / ‖u‖ ^ 2) * ⟪u, y⟫ by ring]
  have hcoeff_ne : l u / ‖u‖ ^ 2 ≠ 0 := by
    intro hc0; apply hl_ne; ext y; rw [hl_form y, hc0, zero_mul]; rfl
  have hcoeff_neg : l u / ‖u‖ ^ 2 < 0 := by
    rcases lt_or_gt_of_ne hcoeff_ne with hneg | hpos
    · exact hneg
    · exfalso
      have hFneg_pos : {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} =
          facet (convexHull ℝ (S : Set _)) u := by
        rw [hl_eq_set]; ext y; simp only [Set.mem_ofPred_eq, facet]
        constructor
        · rintro ⟨hyP, hymax⟩
          refine ⟨hyP, le_antisymm ((mem_convexHull_iff_facetNormals h0 y).mp hyP u hu) ?_⟩
          have hle := hymax x₀ hx₀.1
          rw [hl_form x₀, hl_form y, hx₀.2.1, mul_one] at hle; nlinarith
        · rintro ⟨hyP, hy1⟩
          refine ⟨hyP, fun z hzP => ?_⟩
          rw [hl_form z, hl_form y, hy1, mul_one]
          simpa [mul_one] using mul_le_mul_of_nonneg_left ((mem_convexHull_iff_facetNormals h0 z).mp hzP u hu) hpos.le
      have hwalk : ∀ m : ℕ, x₀ + (m : ℝ) • (-t) ∈ convexHull ℝ (S : Set _) := by
        intro m
        have hmf : x₀ + (m : ℝ) • (-t) ∈ facet (convexHull ℝ (S : Set _)) u := by
          induction m with
          | zero => rw [Nat.cast_zero, zero_smul, add_zero]; exact ⟨hx₀.1, hx₀.2.1⟩
          | succ m ih =>
            have hstep : (x₀ + (m : ℝ) • (-t)) - t ∈
                {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} :=
              hFneg_eq ▸ ⟨_, ih, rfl⟩
            rw [hFneg_pos] at hstep
            have hrew : x₀ + ((m + 1 : ℕ) : ℝ) • (-t) = (x₀ + (m : ℝ) • (-t)) - t := by
              rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
            rw [hrew]; exact hstep
        exact hmf.1
      exact ht_ne (neg_eq_zero.mp (eq_zero_of_add_nsmul_mem_bounded hP_bd hwalk))
  have hFneg_facet : {y ∈ convexHull ℝ (S : Set _) | y - (-t) ∈ convexHull ℝ (S : Set _)} =
      facet (convexHull ℝ (S : Set _)) (-u) := by
    rw [hl_eq_set]; ext y; simp only [Set.mem_ofPred_eq, facet, inner_neg_left]
    constructor
    · rintro ⟨hyP, hymax⟩
      refine ⟨hyP, le_antisymm ?_ ?_⟩
      · have hle := (mem_convexHull_iff_facetNormals h0 y).mp hyP (-u) hnu
        simpa [inner_neg_left] using hle
      · have hle := hymax (-x₀) (hP_symm x₀ hx₀.1)
        rw [hl_form (-x₀), hl_form y, inner_neg_right, hx₀.2.1] at hle; nlinarith
    · rintro ⟨hyP, hy1⟩
      refine ⟨hyP, fun z hzP => ?_⟩
      rw [hl_form z, hl_form y]
      have hle := (mem_convexHull_iff_facetNormals h0 z).mp hzP (-u) hnu
      rw [inner_neg_left] at hle; nlinarith
  intro x
  constructor
  · intro hx; rw [← hFneg_facet, hFneg_eq]; exact ⟨x, hx, rfl⟩
  · intro hxv; rw [← hFneg_facet, hFneg_eq] at hxv
    rcases hxv with ⟨z, hz, hzx⟩; rwa [sub_left_inj.mp hzx] at hz

/-- Full facet-vector package extracted directly from an exposed face-to-face lattice tiling. -/
lemma facet_vectors_of_exposed_tiling {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ t ∈ lattice b, x - t ∈ convexHull ℝ (S : Set _))
    (hexp : ∀ t ∈ lattice b, t ≠ 0 →
      IsExposed ℝ (convexHull ℝ (S : Set _)) {y ∈ convexHull ℝ (S : Set _) | y - t ∈ convexHull ℝ (S : Set _)}) :
    ∃ (c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))),
      (∀ u ∈ facetNormals S, v u ∈ lattice b ∧ v u ≠ 0) ∧
      (∀ u ∈ facetNormals S, c u ∈ relintFacet S u) ∧
      (∀ u ∈ facetNormals S, v u = 2 • c u) ∧
      (∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
        v u - x ∈ facet (convexHull ℝ (S : Set _)) u) ∧
      (∀ u ∈ facetNormals S, v (-u) = -v u) ∧
      (∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2) ∧
      (∀ u ∈ facetNormals S, ∀ x,
        x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u)) ∧
      (∀ u ∈ facetNormals S, ∀ x,
        x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u)) := by
  classical
  have hd : 0 < k + 2 := by omega
  have hP_bd : Bornology.IsBounded (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) :=
    (S.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hP_symm : ∀ (x : EuclideanSpace ℝ (Fin (k + 2))), x ∈ convexHull ℝ (S : Set _) → -x ∈ convexHull ℝ (S : Set _) := fun x hx => by
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u hu
    simpa [inner_neg_left, inner_neg_right] using hx (-u) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu)
  have hex : ∀ u ∈ facetNormals S, ∃ t ∈ lattice b, t ≠ 0 ∧ {y ∈ convexHull ℝ (S : Set _) | y - t ∈ convexHull ℝ (S : Set _)} = facet (convexHull ℝ (S : Set _)) u := fun u hu => exists_facet_shift_of_exposed h0 b hcov hexp hu
  let v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun u => if hu : u ∈ facetNormals S then (hex u hu).choose else 0
  have hv_lat : ∀ u ∈ facetNormals S, v u ∈ lattice b := fun u hu => by
    dsimp only [v]; rw [dif_pos hu]; exact (hex u hu).choose_spec.1
  have hv_ne : ∀ u ∈ facetNormals S, v u ≠ 0 := fun u hu => by
    dsimp only [v]; rw [dif_pos hu]; exact (hex u hu).choose_spec.2.1
  have hv_fac : ∀ u ∈ facetNormals S,
      {y ∈ convexHull ℝ (S : Set _) | y - v u ∈ convexHull ℝ (S : Set _)} =
        facet (convexHull ℝ (S : Set _)) u := fun u hu => by
    dsimp only [v]; rw [dif_pos hu]; exact (hex u hu).choose_spec.2.2
  have hv_shift : ∀ u ∈ facetNormals S, ∀ x,
      x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u) :=
    fun u hu => facet_shift_eq_neg_facet hS_symm h0 b hexp hu (hv_lat u hu) (hv_ne u hu) (hv_fac u hu)
  have hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2 := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := relintFacet_nonempty hd hu
    have h2 := ((hv_shift u hu x₀).mp ⟨hx₀.1, hx₀.2.1⟩).2
    rw [inner_neg_left, inner_sub_right, hx₀.2.1] at h2; linarith
  have hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u := by
    intro u hu x hx
    have h1 := (hv_shift u hu x).mp hx
    refine ⟨?_, by rw [inner_sub_right, hv_inn u hu, hx.2]; ring⟩
    have h2 := hP_symm (x - v u) h1.1; rwa [neg_sub] at h2
  have hv_neg : ∀ u ∈ facetNormals S, v (-u) = -v u := by
    intro u hu
    have hnu : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
    obtain ⟨x₀, hx₀⟩ := relintFacet_nonempty hd hu
    have hwalk : ∀ m : ℕ, x₀ + (m : ℝ) • (-(v u + v (-u))) ∈ convexHull ℝ (S : Set _) := by
      intro m
      have hmf : x₀ + (m : ℝ) • (-(v u + v (-u))) ∈ facet (convexHull ℝ (S : Set _)) u := by
        induction m with
        | zero => rw [Nat.cast_zero, zero_smul, add_zero]; exact ⟨hx₀.1, hx₀.2.1⟩
        | succ m ih =>
          have h1 := (hv_shift u hu _).mp ih
          have h2 := (hv_shift (-u) hnu _).mp h1
          rw [neg_neg] at h2
          have hrew : x₀ + ((m + 1 : ℕ) : ℝ) • (-(v u + v (-u))) =
              ((x₀ + (m : ℝ) • (-(v u + v (-u)))) - v u) - v (-u) := by
            rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
          rw [hrew]; exact h2
      exact hmf.1
    exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp (eq_zero_of_add_nsmul_mem_bounded hP_bd hwalk))
  have hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u) := by
    have fwd : ∀ (u₁ : EuclideanSpace ℝ (Fin (k + 2))) (hu₁ : u₁ ∈ facetNormals S) (y : EuclideanSpace ℝ (Fin (k + 2))),
        y ∈ relintFacet S u₁ → y - v u₁ ∈ relintFacet S (-u₁) := by
      intro u₁ hu₁ y hy
      have hnu₁ : -u₁ ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu₁
      have hfac := (hv_shift u₁ hu₁ y).mp ⟨hy.1, hy.2.1⟩
      refine ⟨hfac.1, hfac.2, fun u' hu' hu'_ne => ?_⟩
      by_contra hge; push Not at hge
      have heq1 : ⟪u', y - v u₁⟫ = 1 :=
        le_antisymm ((mem_convexHull_iff_facetNormals h0 _).mp hfac.1 u' hu') hge
      have hu'_ne_u₁ : u' ≠ u₁ := by
        intro h; subst h; have h2 := hfac.2; rw [inner_neg_left] at h2; linarith
      have hnot_col : ¬ ∃ c : ℝ, u' = c • u₁ := by
        rintro ⟨c, rfl⟩
        rcases lt_or_gt_of_ne (show c ≠ 0 from fun hc => facetNormal_ne_zero hd hu' (by simp [hc])) with hc | hc
        · exact hu'_ne.symm (facetNormal_not_pos_smul hd h0 hnu₁ hu' (-c) (by linarith) (by rw [smul_neg, neg_smul, neg_neg]))
        · exact hu'_ne_u₁.symm (facetNormal_not_pos_smul hd h0 hu₁ hu' c hc rfl)
      let w := u' - (⟪u₁, u'⟫ / ‖u₁‖ ^ 2) • u₁
      have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero hd hu₁
      have hw_orth : ⟪u₁, w⟫ = 0 := by
        dsimp only [w]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hu₁_ne]; ring
      have hw_ne : w ≠ 0 := fun hw0 => hnot_col ⟨⟪u₁, u'⟫ / ‖u₁‖ ^ 2, sub_eq_zero.mp hw0⟩
      have hu'w_pos : 0 < ⟪u', w⟫ := by
        have hww : ⟪w, w⟫ = ⟪u', w⟫ := by
          dsimp only [w]; rw [inner_sub_left, inner_smul_left, hw_orth, mul_zero, sub_zero]
        rw [← hww, real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hw_ne) 2
      obtain ⟨δ, hδ, hp, _⟩ := relintFacet_add_smul_mem hd h0 hu₁ hy hw_orth
      have hshift_mem := ((hv_shift u₁ hu₁ _).mp hp).1
      have hle := (mem_convexHull_iff_facetNormals h0 _).mp hshift_mem u' hu'
      rw [show y + δ • w - v u₁ = (y - v u₁) + δ • w by abel, inner_add_right, inner_smul_right, heq1] at hle
      nlinarith [mul_pos hδ hu'w_pos]
    intro u hu x
    have hnu : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
    refine ⟨fwd u hu x, fun h => ?_⟩
    have hback := fwd (-u) hnu (x - v u) h
    rwa [neg_neg, hv_neg u hu, sub_neg_eq_add, sub_add_cancel] at hback
  let c : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun u => (2⁻¹ : ℝ) • v u
  have hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := relintFacet_nonempty hd hu
    have hx₀_neg : x₀ - v u ∈ relintFacet S (-u) := (hrelint_shift u hu x₀).mp hx₀
    have hx₁ : v u - x₀ ∈ relintFacet S u := by
      refine ⟨?_, by rw [inner_sub_right, hv_inn u hu, hx₀.2.1]; ring, fun u' hu' hu'_ne => ?_⟩
      · have h1 := hP_symm _ hx₀_neg.1; rwa [neg_sub] at h1
      · have hnu' : -u' ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu'
        have hlt := hx₀_neg.2.2 (-u') hnu' (fun h => hu'_ne (neg_inj.mp h))
        rwa [inner_neg_left, show -⟪u', x₀ - v u⟫ = ⟪u', v u - x₀⟫ by rw [inner_sub_right, inner_sub_right]; ring] at hlt
    have hmid : c u = (2⁻¹ : ℝ) • x₀ + (2⁻¹ : ℝ) • (v u - x₀) := by dsimp only [c]; module
    rw [hmid]
    refine ⟨convex_convexHull ℝ _ hx₀.1 hx₁.1 (by norm_num) (by norm_num) (by norm_num), ?_, fun u' hu' hu'_ne => ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hx₀.2.1, hx₁.2.1]; norm_num
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      linarith [hx₀.2.2 u' hu' hu'_ne, hx₁.2.2 u' hu' hu'_ne]
  have hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u := fun u _ => by
    dsimp only [c]; rw [two_smul]; module
  exact ⟨c, v, fun u hu => ⟨hv_lat u hu, hv_ne u hu⟩, hc_rel, hv_eq, hv_symm, hv_neg, hv_inn,
    hv_shift, hrelint_shift⟩

/- ### Part 2: Spectral Theorem Conversion from Primal/Dual Metric to Voronoi Equivalence `L` -/

/-- Spectral Cholesky factorization: any symmetric strictly positive definite operator `G`
on `ℝ^d` factors as `⟪L x, L y⟫ = ⟪x, G y⟫` for a linear equivalence `L : ℝ^d ≃ₗ[ℝ] ℝ^d`. -/
lemma exists_linearEquiv_of_symm_posDef {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hG_sym : G.IsSymmetric)
    (hG_pd : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < ⟪x, G x⟫) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (M_inv : ℝ),
      0 < M_inv ∧ (∀ y, ‖L.symm y‖ ≤ M_inv * ‖y‖) ∧ Continuous (fun y => L y) ∧
      (∀ x y : EuclideanSpace ℝ (Fin d), ⟪L x, L y⟫ = ⟪x, G y⟫) := by
  classical
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let B : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := hG_sym.eigenvectorBasis hfin
  let lam : Fin d → ℝ := hG_sym.eigenvalues hfin
  have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i => by
    have hBi_ne : B i ≠ 0 := by
      intro h0'; have h1 := B.orthonormal.1 i; rw [h0', norm_zero] at h1; norm_num at h1
    have hpos := hG_pd (B i) hBi_ne
    have heig : G (B i) = lam i • B i := hG_sym.apply_eigenvectorBasis hfin i
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, B.orthonormal.1 i, one_pow, mul_one] at hpos
    exact hpos
  let L_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    B.toBasis.constr ℝ (fun i => Real.sqrt (lam i) • B i)
  have hL_apply : ∀ i : Fin d, L_lin (B i) = Real.sqrt (lam i) • B i := fun i => by
    dsimp only [L_lin]; exact B.toBasis.constr_basis ℝ _ i
  have hL_basis : ∀ i j : Fin d, ⟪L_lin (B i), L_lin (B j)⟫ = ⟪B i, G (B j)⟫ := fun i j => by
    rw [hL_apply i, hL_apply j, hG_sym.apply_eigenvectorBasis hfin j,
      inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial,
      orthonormal_iff_ite.mp B.orthonormal i j]
    split_ifs with hij
    · subst hij; rw [mul_one, mul_one, Real.mul_self_sqrt (hlam_pos i).le]; rfl
    · simp only [mul_zero]
  have hL_inner : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪L_lin x, L_lin y⟫ = ⟪x, G y⟫ := by
    intro x y
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL_basis i j]
  have hL_inj : Function.Injective L_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx; by_contra hx0
    have h0' : ⟪L_lin x, L_lin x⟫ = 0 := by rw [hx, inner_zero_left]
    rw [hL_inner] at h0'; linarith [hG_pd x hx0]
  let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofInjectiveEndo L_lin hL_inj
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨L, 1, zero_lt_one, fun y => ?_, continuous_of_discreteTopology, hL_inner⟩
    have hy0 : L.symm y = 0 := Subsingleton.elim _ _
    rw [hy0, norm_zero]; positivity
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
    let lmin : ℝ := Finset.univ.inf' hne lam
    have hlmin_pos : 0 < lmin := by
      rw [Finset.lt_inf'_iff]; intro i _; exact hlam_pos i
    have hnorm_sq_L : ∀ x : EuclideanSpace ℝ (Fin d), ‖L x‖ ^ 2 = ∑ i : Fin d, lam i * (B.repr x i) ^ 2 := by
      intro x
      have hLx : L x = ∑ i : Fin d, (B.repr x i * Real.sqrt (lam i)) • B i := by
        change L_lin x = _
        conv_lhs => rw [← B.sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hL_apply i, smul_smul]
      have hrepr_L : ∀ i : Fin d, B.repr (L x) i = B.repr x i * Real.sqrt (lam i) := fun i => by
        rw [B.repr_apply_apply, hLx, inner_sum]
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, B.orthonormal.1 i, one_pow, mul_one]
        · intro j _ hji; rw [inner_smul_right, B.orthonormal.2 hji.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have := B.repr.norm_map (L x)
      rw [← this, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, hrepr_L i, mul_pow, Real.sq_sqrt (hlam_pos i).le, mul_comm]
    have hnorm_sq_x : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ i : Fin d, (B.repr x i) ^ 2 := by
      intro x
      have := B.repr.norm_map x
      rw [← this, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hnorm_lb : ∀ x : EuclideanSpace ℝ (Fin d), lmin * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2 := by
      intro x; rw [hnorm_sq_L x, hnorm_sq_x x, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
    let lmax : ℝ := Finset.univ.sup' hne lam
    have hlmax_pos : 0 < lmax :=
      lt_of_lt_of_le (hlam_pos ⟨0, Nat.pos_of_ne_zero hd0⟩) (Finset.le_sup' lam (Finset.mem_univ _))
    have hnorm_ub : ∀ x : EuclideanSpace ℝ (Fin d), ‖L x‖ ≤ Real.sqrt lmax * ‖x‖ := by
      intro x
      have hsq : ‖L x‖ ^ 2 ≤ (Real.sqrt lmax * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlmax_pos.le, hnorm_sq_L x, hnorm_sq_x x, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hL_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => L y) := by
      rw [Metric.continuous_iff]
      intro x ε hε
      have hspos : 0 < Real.sqrt lmax := Real.sqrt_pos.mpr hlmax_pos
      refine ⟨ε / Real.sqrt lmax, div_pos hε hspos, fun y hy => ?_⟩
      rw [dist_eq_norm] at hy ⊢
      rw [← map_sub]
      calc ‖L (y - x)‖ ≤ Real.sqrt lmax * ‖y - x‖ := hnorm_ub (y - x)
        _ < Real.sqrt lmax * (ε / Real.sqrt lmax) := mul_lt_mul_of_pos_left hy hspos
        _ = ε := mul_div_cancel₀ ε hspos.ne'
    let M_inv : ℝ := (Real.sqrt lmin)⁻¹
    have hM_inv_pos : 0 < M_inv := inv_pos.mpr (Real.sqrt_pos.mpr hlmin_pos)
    refine ⟨L, M_inv, hM_inv_pos, fun y => ?_, hL_cont, hL_inner⟩
    have hlb := hnorm_lb (L.symm y)
    rw [L.apply_symm_apply] at hlb
    have hsq : ‖L.symm y‖ ^ 2 ≤ (M_inv * ‖y‖) ^ 2 := by
      rw [mul_pow, show M_inv ^ 2 = lmin⁻¹ by dsimp only [M_inv]; rw [inv_pow, Real.sq_sqrt hlmin_pos.le]]
      rw [inv_mul_eq_div, le_div_iff₀ hlmin_pos]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_inv_pos.le (norm_nonneg _))).mp hsq

lemma convexHull_subset_closure_interior {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _))) :
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      closure (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := max (1 / 2) (1 - ε / (2 * (‖x‖ + 1)))
  have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by norm_num) (by have hpos : 0 < ε / (2 * (‖x‖ + 1)) := div_pos hε (by positivity); linarith)
  have h1mt : 0 < 1 - t := by linarith
  have hsub : Metric.ball (t • x) ((1 - t) * r) ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let y : EuclideanSpace ℝ (Fin d) := (1 - t)⁻¹ • (z - t • x)
    have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1mt),
        inv_mul_lt_iff₀ h1mt]
      linarith
    have hzy : z = t • x + (1 - t) • y := by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ h1mt.ne', one_smul, add_sub_cancel]
    rw [hzy]
    exact convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) hx (hball hy) ht0 h1mt.le (by ring)
  refine ⟨t • x, interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (mul_pos h1mt hr)), ?_⟩
  rw [dist_eq_norm, show x - t • x = (1 - t) • x by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, abs_of_pos h1mt]
  have h1mt_le : 1 - t ≤ ε / (2 * (‖x‖ + 1)) := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * (‖x‖ + 1)))]
  have hprod : ε / (2 * (‖x‖ + 1)) * ‖x‖ < ε := by
    have hden : 0 < 2 * (‖x‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg x]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1mt_le (norm_nonneg x)) hprod

lemma voronoi_of_bisector_polytope {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hdisj : ∀ t ∈ lattice b, t ≠ 0 →
      Disjoint ((fun x => t + x) '' interior (convexHull ℝ (S : Set _)))
               (interior (convexHull ℝ (S : Set _))))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_lat : ∀ u ∈ facetNormals S, v u ∈ lattice b)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (M_inv : ℝ) (hM_inv_pos : 0 < M_inv) (hM_inv : ∀ y, ‖L.symm y‖ ≤ M_inv * ‖y‖)
    (hL_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => L y))
    (hbisector_iff : ∀ x : EuclideanSpace ℝ (Fin d),
      (∀ u ∈ facetNormals S, ‖L x‖ ≤ ‖L (x - v u)‖) ↔ x ∈ convexHull ℝ (S : Set _)) :
    ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ lattice b, ‖L x‖ ≤ ‖L (x - t)‖ := by
  classical
  have hclos := convexHull_subset_closure_interior h0
  have hint_vor : ∀ x ∈ interior (convexHull ℝ (S : Set _)), ∀ t ∈ lattice b, ‖L x‖ ≤ ‖L (x - t)‖ := by
    intro x hx_int t ht
    have hfin_cand : {w : EuclideanSpace ℝ (Fin d) | w ∈ lattice b ∧ ‖L (x - w)‖ ≤ ‖L x‖}.Finite := by
      apply (finite_lattice_inter_closedBall b (‖x‖ + M_inv * ‖L x‖)).subset
      rintro w ⟨hw_lat, hw_le⟩
      refine ⟨hw_lat, ?_⟩
      have h1 : ‖x - w‖ ≤ M_inv * ‖L x‖ := by
        calc ‖x - w‖ = ‖L.symm (L (x - w))‖ := by rw [L.symm_apply_apply]
          _ ≤ M_inv * ‖L (x - w)‖ := hM_inv (L (x - w))
          _ ≤ M_inv * ‖L x‖ := mul_le_mul_of_nonneg_left hw_le hM_inv_pos.le
      calc ‖w‖ = ‖x - (x - w)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - w‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + M_inv * ‖L x‖ := by linarith
    have h0C : (0 : EuclideanSpace ℝ (Fin d)) ∈ hfin_cand.toFinset := by
      rw [hfin_cand.mem_toFinset]
      refine ⟨(Submodule.span ℤ (Set.range b)).zero_mem, ?_⟩
      rw [sub_zero]
    obtain ⟨w₀, hw₀C, hw₀_min⟩ := hfin_cand.toFinset.exists_min_image (fun w => ‖L (x - w)‖) ⟨0, h0C⟩
    have hw₀_lat : w₀ ∈ lattice b := (hfin_cand.mem_toFinset.mp hw₀C).1
    have hw₀_glob : ∀ w ∈ lattice b, ‖L (x - w₀)‖ ≤ ‖L (x - w)‖ := by
      intro w hw_lat
      by_cases hle : ‖L (x - w)‖ ≤ ‖L x‖
      · exact hw₀_min w (hfin_cand.mem_toFinset.mpr ⟨hw_lat, hle⟩)
      · push Not at hle
        have h0le := hw₀_min 0 h0C
        rw [sub_zero] at h0le
        exact le_trans h0le hle.le
    have hxw₀_P : x - w₀ ∈ convexHull ℝ (S : Set _) := (hbisector_iff (x - w₀)).mp fun u hu => by
      have hsum_lat : w₀ + v u ∈ lattice b :=
        (Submodule.span ℤ (Set.range b)).add_mem hw₀_lat (hv_lat u hu)
      have hstep := hw₀_glob (w₀ + v u) hsum_lat
      rwa [← sub_sub] at hstep
    have hw₀_zero : w₀ = 0 := by
      by_contra hne
      have hmem_clos : x - w₀ ∈ closure (interior (convexHull ℝ (S : Set _))) := hclos hxw₀_P
      have hopen_pre : IsOpen ((fun y => w₀ + y) ⁻¹' interior (convexHull ℝ (S : Set _))) :=
        isOpen_interior.preimage (continuous_const.add continuous_id)
      have hmem_pre : x - w₀ ∈ (fun y => w₀ + y) ⁻¹' interior (convexHull ℝ (S : Set _)) := by
        change w₀ + (x - w₀) ∈ interior (convexHull ℝ (S : Set _))
        rwa [add_sub_cancel]
      obtain ⟨y, hy_pre, hy_int⟩ := mem_closure_iff.mp hmem_clos _ hopen_pre hmem_pre
      exact Set.disjoint_left.mp (hdisj w₀ hw₀_lat hne) ⟨y, hy_int, rfl⟩ hy_pre
    rw [hw₀_zero, sub_zero] at hw₀_glob
    exact hw₀_glob t ht
  intro x hxP t ht
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin d) | ‖L y‖ ≤ ‖L (y - t)‖} :=
    isClosed_le hL_cont.norm (hL_cont.comp (continuous_id.sub continuous_const)).norm
  exact (hcl.closure_subset_iff.mpr fun y hy => hint_vor y hy t ht) (hclos hxP)

lemma voronoi_of_primal_metric {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hdisj : ∀ t ∈ lattice b, t ≠ 0 →
      Disjoint ((fun x => t + x) '' interior (convexHull ℝ (S : Set _)))
               (interior (convexHull ℝ (S : Set _))))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_lat : ∀ u ∈ facetNormals S, v u ∈ lattice b)
    (hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2)
    (G : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hG_sym : G.IsSymmetric)
    (hG_pd : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < ⟪x, G x⟫)
    (hG_facet : ∀ u ∈ facetNormals S, ∃ α : ℝ, 0 < α ∧ G (v u) = α • u) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        ∀ t ∈ lattice b, ‖L x‖ ≤ ‖L (x - t)‖ := by
  obtain ⟨L, M_inv, hM_inv_pos, hM_inv, hL_cont, hL_inner'⟩ := exists_linearEquiv_of_symm_posDef G hG_sym hG_pd
  refine ⟨L, voronoi_of_bisector_polytope h0 b hdisj v hv_lat L M_inv hM_inv_pos hM_inv hL_cont fun x => ?_⟩
  rw [mem_convexHull_iff_facetNormals h0]
  refine forall₂_congr fun u hu => ?_
  obtain ⟨α, hα, hGv⟩ := hG_facet u hu
  have hsq : ‖L x‖ ≤ ‖L (x - v u)‖ ↔ ‖L x‖ ^ 2 ≤ ‖L (x - v u)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have h1 : ⟪L x, L (v u)⟫ = α * ⟪u, x⟫ := by
    rw [hL_inner' x (v u), hGv, inner_smul_right, real_inner_comm]
  have h2 : ‖L (v u)‖ ^ 2 = 2 * α := by
    rw [← real_inner_self_eq_norm_sq, hL_inner' (v u) (v u), hGv, inner_smul_right,
      real_inner_comm, hv_inn u hu]; ring
  rw [hsq, map_sub, norm_sub_sq_real, h1, h2]
  constructor <;> intro h
  · have : 0 ≤ 2 * α * (1 - ⟪u, x⟫) := by linarith
    have : 0 ≤ 1 - ⟪u, x⟫ := nonneg_of_mul_nonneg_right this (by linarith)
    linarith
  · have : 0 ≤ 2 * α * (1 - ⟪u, x⟫) := mul_nonneg (by linarith) (by linarith)
    linarith

lemma voronoi_of_dual_metric {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hdisj : ∀ t ∈ lattice b, t ≠ 0 →
      Disjoint ((fun x => t + x) '' interior (convexHull ℝ (S : Set _)))
               (interior (convexHull ℝ (S : Set _))))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_lat : ∀ u ∈ facetNormals S, v u ∈ lattice b)
    (hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2)
    (Ginv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hGinv_sym : Ginv.IsSymmetric)
    (hGinv_pd : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < ⟪x, Ginv x⟫)
    (hGinv_facet : ∀ u ∈ facetNormals S, ∃ β : ℝ, 0 < β ∧ Ginv u = β • v u) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        ∀ t ∈ lattice b, ‖L x‖ ≤ ‖L (x - t)‖ := by
  have hGinv_inj : Function.Injective Ginv := by
    rw [injective_iff_map_eq_zero]
    intro x hx; by_contra hx0
    have h0' : ⟪x, Ginv x⟫ = 0 := by rw [hx, inner_zero_right]
    linarith [hGinv_pd x hx0]
  let eG : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofInjectiveEndo Ginv hGinv_inj
  let G : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := eG.symm.toLinearMap
  have hG_inv_l : ∀ x, Ginv (G x) = x := fun x => eG.apply_symm_apply x
  have hG_sym : G.IsSymmetric := fun x y => by
    have hx := (hG_inv_l x).symm
    have hy := (hG_inv_l y).symm
    calc ⟪G x, y⟫ = ⟪G x, Ginv (G y)⟫ := by rw [← hy]
      _ = ⟪Ginv (G x), G y⟫ := (hGinv_sym (G x) (G y)).symm
      _ = ⟪x, G y⟫ := by rw [← hx]
  have hG_pd : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < ⟪x, G x⟫ := fun x hx => by
    have hGx_ne : G x ≠ 0 := fun h0' => hx (by rw [← hG_inv_l x, h0', map_zero])
    calc 0 < ⟪G x, Ginv (G x)⟫ := hGinv_pd (G x) hGx_ne
      _ = ⟪G x, x⟫ := by rw [hG_inv_l x]
      _ = ⟪x, G x⟫ := real_inner_comm _ _
  have hG_facet : ∀ u ∈ facetNormals S, ∃ α : ℝ, 0 < α ∧ G (v u) = α • u := fun u hu => by
    obtain ⟨β, hβ, hGu⟩ := hGinv_facet u hu
    refine ⟨β⁻¹, inv_pos.mpr hβ, ?_⟩
    apply hGinv_inj
    rw [hG_inv_l, map_smul, hGu, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
  exact voronoi_of_primal_metric h0 b hdisj v hv_lat hv_inn G hG_sym hG_pd hG_facet

/- ### Part 3: Complete Proof of Voronoi's Theorem in Dimension `d = 2` -/

lemma primal_metric_dim2_six_belt
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    {c v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_neg : ∀ u ∈ facetNormals S, v (-u) = -v u)
    (hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2)
    {u₁ u₂ u₃ x₀ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hu₃ : u₃ ∈ facetNormals S)
    (hu₂_ne : u₂ ≠ u₁) (hu₂_ne_nu₁ : u₂ ≠ -u₁) (h31 : u₃ ≠ u₁) (h32 : u₃ ≠ u₂)
    (h3n1 : u₃ ≠ -u₁) (h3n2 : u₃ ≠ -u₂)
    (hu₁₂_li : LinearIndependent ℝ ![u₁, u₂])
    (hW_top : Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤)
    (hH_eq : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔
      w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hv_rel : v u₁ - v u₂ + v u₃ = 0)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    (hs1 : x₀ - v u₁ ∈ relintRidge S u₃ (-u₁))
    (hs2 : x₀ - v u₂ ∈ relintRidge S (-u₂) (-u₃)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      G.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < ⟪x, G x⟫) ∧
      (∀ u ∈ facetNormals S, ∃ α : ℝ, 0 < α ∧ G (v u) = α • u) := by
  classical
  let u₂' : EuclideanSpace ℝ (Fin 2) := -u₂
  have hu₂' : u₂' ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu₂
  have hv_sum0 : v u₁ + v u₂' + v u₃ = 0 := by
    dsimp only [u₂']; rw [hv_neg u₂ hu₂]; simpa [sub_eq_add_neg] using hv_rel
  have hu₁₂'_li : LinearIndependent ℝ ![u₁, u₂'] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • u₁ + (-g 1) • u₂ = 0 := by
      simpa [Fin.sum_univ_two, u₂', smul_neg, neg_smul] using hg
    have hli := (Fintype.linearIndependent_iff.mp hu₁₂_li) ![g 0, -g 1]
      (by simpa [Fin.sum_univ_two] using hsum)
    intro i; fin_cases i
    · exact hli 0
    · have h1 : -g 1 = 0 := by simpa [Matrix.cons_val_one] using hli 1
      change g 1 = 0; linarith
  have hu₁₂'_span : Submodule.span ℝ (Set.range ![u₁, u₂']) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hu₁₂'_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  obtain ⟨c₁, c₂, hrel_u⟩ : ∃ c₁ c₂ : ℝ, c₁ • u₁ + c₂ • u₂' + u₃ = 0 := by
    let Bu := Module.Basis.mk hu₁₂'_li hu₁₂'_span.ge
    refine ⟨-(Bu.repr u₃ 0), -(Bu.repr u₃ 1), ?_⟩
    have hexp : u₃ = Bu.repr u₃ 0 • u₁ + Bu.repr u₃ 1 • u₂' := by
      have := (Bu.sum_repr u₃).symm; simpa [Fin.sum_univ_two, Bu] using this
    conv_lhs => rhs; rw [hexp]
    simp only [neg_smul]; abel
  let x₁ := x₀ - v u₁
  let x₂ := x₀ - v u₂
  have hx₁_u₁ : ⟪u₁, x₁⟫ = -1 := by have := hs1.2.2.1; rw [inner_neg_left] at this; linarith
  have hx₁_u₃ : ⟪u₃, x₁⟫ = 1 := hs1.2.1
  have hx₁_u₂'_lt : ⟪u₂', x₁⟫ < 1 := hs1.2.2.2 u₂' hu₂'
    (fun h => h3n2 h.symm) (fun h => hu₂_ne (neg_inj.mp h))
  have hx₁_nu₂'_lt : ⟪-u₂', x₁⟫ < 1 := hs1.2.2.2 (-u₂') (by dsimp only [u₂']; rwa [neg_neg])
    (by dsimp only [u₂']; rw [neg_neg]; exact h32.symm)
    (by dsimp only [u₂']; rw [neg_neg]; exact hu₂_ne_nu₁)
  have hx₂_u₂' : ⟪u₂', x₂⟫ = 1 := hs2.2.1
  have hx₂_u₃ : ⟪u₃, x₂⟫ = -1 := by have := hs2.2.2.1; rw [inner_neg_left] at this; linarith
  have hu₁_ne_nu₂ : u₁ ≠ -u₂ := fun h => hu₂_ne_nu₁ (neg_eq_iff_eq_neg.mp h.symm)
  have hu₁_ne_nu₃ : u₁ ≠ -u₃ := fun h => h3n1 (neg_eq_iff_eq_neg.mp h.symm)
  have hx₂_u₁_lt : ⟪u₁, x₂⟫ < 1 := hs2.2.2.2 u₁ hu₁ hu₁_ne_nu₂ hu₁_ne_nu₃
  have hx₂_nu₁_lt : ⟪-u₁, x₂⟫ < 1 := hs2.2.2.2 (-u₁) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁)
    (fun h => hu₂_ne (neg_inj.mp h).symm) (fun h => h31 (neg_inj.mp h).symm)
  have hev₁ : -c₁ + c₂ * ⟪u₂', x₁⟫ + 1 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, x₁⟫) hrel_u
    rw [inner_zero_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, hx₁_u₁, hx₁_u₃] at this; linarith
  have hev₂ : c₁ * ⟪u₁, x₂⟫ + c₂ - 1 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, x₂⟫) hrel_u
    rw [inner_zero_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, hx₂_u₂', hx₂_u₃] at this; linarith
  have h_abs1 : |⟪u₂', x₁⟫| < 1 := abs_lt.mpr ⟨by rw [inner_neg_left] at hx₁_nu₂'_lt; linarith, hx₁_u₂'_lt⟩
  have h_abs2 : |⟪u₁, x₂⟫| < 1 := abs_lt.mpr ⟨by rw [inner_neg_left] at hx₂_nu₁_lt; linarith, hx₂_u₁_lt⟩
  have hden_pos : 0 < 1 + ⟪u₁, x₂⟫ * ⟪u₂', x₁⟫ := by
    have hprod : |⟪u₁, x₂⟫ * ⟪u₂', x₁⟫| < 1 := by
      rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) h_abs2 h_abs1.le
    linarith [(abs_lt.mp hprod).1]
  have hc₁_pos : 0 < c₁ := by
    have hnum : c₁ * (1 + ⟪u₁, x₂⟫ * ⟪u₂', x₁⟫) = 1 + ⟪u₂', x₁⟫ := by
      linear_combination -hev₁ + ⟪u₂', x₁⟫ * hev₂
    have hpos_num : 0 < 1 + ⟪u₂', x₁⟫ := by linarith [(abs_lt.mp h_abs1).1]
    exact pos_of_mul_pos_left (hnum.symm ▸ hpos_num) hden_pos.le
  have hc₂_pos : 0 < c₂ := by
    have hnum : c₂ * (1 + ⟪u₁, x₂⟫ * ⟪u₂', x₁⟫) = 1 - ⟪u₁, x₂⟫ := by
      linear_combination hev₂ + ⟪u₁, x₂⟫ * hev₁
    have hpos_num : 0 < 1 - ⟪u₁, x₂⟫ := by linarith [(abs_lt.mp h_abs2).2]
    exact pos_of_mul_pos_left (hnum.symm ▸ hpos_num) hden_pos.le
  have hsym_val₁ : c₁ * ⟪u₁, v u₂'⟫ = 1 - c₁ - c₂ := by
    have hx₂_eq : x₂ = x₀ + v u₂' := by dsimp only [x₂, u₂']; rw [hv_neg u₂ hu₂]; abel
    rw [hx₂_eq, inner_add_right, hx₀.2.1] at hev₂; linarith
  have hsym_val₂ : c₂ * ⟪u₂', v u₁⟫ = 1 - c₁ - c₂ := by
    have hx₀_u₂' : ⟪u₂', x₀⟫ = -1 := by dsimp only [u₂']; rw [inner_neg_left, hx₀.2.2.1]
    dsimp only [x₁] at hev₁; rw [inner_sub_right, hx₀_u₂'] at hev₁; linarith
  have habs_uv12 : |⟪u₁, v u₂'⟫| < 2 := by
    rw [hv_eq u₂' hu₂', two_smul, inner_add_right]
    have hlt1 : ⟪u₁, c u₂'⟫ < 1 := (hc_rel u₂' hu₂').2.2 u₁ hu₁ hu₁_ne_nu₂
    have hlt2 : ⟪-u₁, c u₂'⟫ < 1 := (hc_rel u₂' hu₂').2.2 (-u₁) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁)
      (fun h => hu₂_ne (neg_inj.mp h).symm)
    rw [inner_neg_left] at hlt2; rw [abs_lt]; constructor <;> linarith
  have habs_uv21 : |⟪u₂', v u₁⟫| < 2 := by
    rw [hv_eq u₁ hu₁, two_smul, inner_add_right]
    have hlt1 : ⟪u₂', c u₁⟫ < 1 := (hc_rel u₁ hu₁).2.2 u₂' hu₂' hu₁_ne_nu₂.symm
    have hlt2 : ⟪-u₂', c u₁⟫ < 1 := (hc_rel u₁ hu₁).2.2 (-u₂') (by dsimp only [u₂']; rwa [neg_neg])
      (by dsimp only [u₂']; rw [neg_neg]; exact hu₂_ne)
    rw [inner_neg_left] at hlt2; rw [abs_lt]; constructor <;> linarith
  have hdet_pos : (1 - c₁ - c₂) ^ 2 < 4 * c₁ * c₂ := by
    have hsq : (1 - c₁ - c₂) ^ 2 = (c₁ * ⟪u₁, v u₂'⟫) * (c₂ * ⟪u₂', v u₁⟫) := by
      rw [hsym_val₁, hsym_val₂]; ring
    rw [hsq]
    have hle1 : |c₁ * ⟪u₁, v u₂'⟫| < 2 * c₁ := by
      rw [abs_mul, abs_of_pos hc₁_pos, mul_comm 2 c₁]; exact mul_lt_mul_of_pos_left habs_uv12 hc₁_pos
    have hle2 : |c₂ * ⟪u₂', v u₁⟫| < 2 * c₂ := by
      rw [abs_mul, abs_of_pos hc₂_pos, mul_comm 2 c₂]; exact mul_lt_mul_of_pos_left habs_uv21 hc₂_pos
    have hprod : |(c₁ * ⟪u₁, v u₂'⟫) * (c₂ * ⟪u₂', v u₁⟫)| < (2 * c₁) * (2 * c₂) := by
      rw [abs_mul]; exact mul_lt_mul'' hle1 hle2 (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_lt.mp hprod).2]
  have hv₁₂'_li : LinearIndependent ℝ ![v u₁, v u₂'] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • v u₁ + g 1 • v u₂' = 0 := by simpa [Fin.sum_univ_two] using hg
    have he1 : 2 * c₁ * g 0 + (1 - c₁ - c₂) * g 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => c₁ * ⟪u₁, z⟫) hsum
      rw [inner_zero_right, mul_zero, inner_add_right, inner_smul_right, inner_smul_right,
        hv_inn u₁ hu₁] at this
      linear_combination this - g 1 * hsym_val₁
    have he2 : (1 - c₁ - c₂) * g 0 + 2 * c₂ * g 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => c₂ * ⟪u₂', z⟫) hsum
      rw [inner_zero_right, mul_zero, inner_add_right, inner_smul_right, inner_smul_right,
        hv_inn u₂' hu₂'] at this
      linear_combination this - g 0 * hsym_val₂
    have hg0 : g 0 = 0 := by
      have hdet : (4 * c₁ * c₂ - (1 - c₁ - c₂) ^ 2) * g 0 = 0 := by
        linear_combination 2 * c₂ * he1 - (1 - c₁ - c₂) * he2
      exact (mul_eq_zero.mp hdet).resolve_left (by linarith)
    have hg1 : g 1 = 0 := by
      rw [hg0, mul_zero, zero_add] at he2
      exact (mul_eq_zero.mp he2).resolve_left (by linarith)
    intro i; fin_cases i <;> assumption
  have hv_span : Submodule.span ℝ (Set.range ![v u₁, v u₂']) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv₁₂'_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  let Bv := Module.Basis.mk hv₁₂'_li hv_span.ge
  let G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := Bv.constr ℝ ![c₁ • u₁, c₂ • u₂']
  have hGv1 : G (v u₁) = c₁ • u₁ := by simpa [G, Bv] using Bv.constr_basis ℝ ![c₁ • u₁, c₂ • u₂'] (0 : Fin 2)
  have hGv2 : G (v u₂') = c₂ • u₂' := by simpa [G, Bv] using Bv.constr_basis ℝ ![c₁ • u₁, c₂ • u₂'] (1 : Fin 2)
  have hGv3 : G (v u₃) = u₃ := by
    have hv3 : v u₃ = -(v u₁ + v u₂') := eq_neg_of_add_eq_zero_right hv_sum0
    rw [hv3, map_neg, map_add, hGv1, hGv2]
    exact (eq_neg_of_add_eq_zero_right hrel_u).symm
  have hv₁_u₁ : ⟪v u₁, u₁⟫ = 2 := by rw [real_inner_comm]; exact hv_inn u₁ hu₁
  have hv₂_u₂ : ⟪v u₂', u₂'⟫ = 2 := by rw [real_inner_comm]; exact hv_inn u₂' hu₂'
  have hsym₁' : c₁ * ⟪v u₂', u₁⟫ = 1 - c₁ - c₂ := by rw [real_inner_comm]; exact hsym_val₁
  have hsym₂' : c₂ * ⟪v u₁, u₂'⟫ = 1 - c₁ - c₂ := by rw [real_inner_comm]; exact hsym_val₂
  have hpair : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪x, G y⟫ = 2 * c₁ * Bv.repr x 0 * Bv.repr y 0 +
        (1 - c₁ - c₂) * (Bv.repr x 0 * Bv.repr y 1 + Bv.repr x 1 * Bv.repr y 0) +
        2 * c₂ * Bv.repr x 1 * Bv.repr y 1 := by
    intro x y
    have hx_eq : x = Bv.repr x 0 • v u₁ + Bv.repr x 1 • v u₂' := by
      have := (Bv.sum_repr x).symm; simpa [Fin.sum_univ_two, Bv] using this
    have hy_eq : y = Bv.repr y 0 • v u₁ + Bv.repr y 1 • v u₂' := by
      have := (Bv.sum_repr y).symm; simpa [Fin.sum_univ_two, Bv] using this
    conv_lhs => rw [hx_eq, hy_eq]
    simp only [map_add, map_smul, hGv1, hGv2, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, conj_trivial, hv₁_u₁, hv₂_u₂]
    linear_combination (Bv.repr x 0 * Bv.repr y 1) * hsym₂' + (Bv.repr x 1 * Bv.repr y 0) * hsym₁'
  refine ⟨G, fun x y => ?_, fun x hx => ?_, fun u hu => ?_⟩
  · rw [real_inner_comm, hpair y x, hpair x y]; ring
  · rw [hpair x x]
    set a := Bv.repr x 0
    set b' := Bv.repr x 1
    have hne : a ≠ 0 ∨ b' ≠ 0 := by
      by_contra h; push Not at h; apply hx
      rw [← Bv.sum_repr x, Fin.sum_univ_two]; simp [a, b', h.1, h.2]
    set m := 1 - c₁ - c₂
    have hcsq : 2 * c₁ * (2 * c₁ * a * a + m * (a * b' + b' * a) + 2 * c₂ * b' * b') =
        (2 * c₁ * a + m * b') ^ 2 + (4 * c₁ * c₂ - m ^ 2) * b' ^ 2 := by ring
    have hpos_prod : 0 < 2 * c₁ * (2 * c₁ * a * a + m * (a * b' + b' * a) + 2 * c₂ * b' * b') := by
      rw [hcsq]
      by_cases hb0 : b' = 0
      · rw [hb0, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        have ha0 : a ≠ 0 := hne.resolve_right (not_not.mpr hb0)
        exact sq_pos_of_ne_zero (mul_ne_zero (by linarith : 2 * c₁ ≠ 0) ha0)
      · linarith [mul_pos (by linarith : 0 < 4 * c₁ * c₂ - m ^ 2) (sq_pos_of_ne_zero hb0),
          sq_nonneg (2 * c₁ * a + m * b')]
    exact pos_of_mul_pos_right hpos_prod (by linarith)
  · have hGv2_pos : G (v u₂) = c₂ • u₂ := by
      have : v u₂ = -v u₂' := by dsimp only [u₂']; rw [hv_neg u₂ hu₂, neg_neg]
      rw [this, map_neg, hGv2]; dsimp only [u₂']; rw [smul_neg, neg_neg]
    have hmem : u ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      (hH_eq u).mp ⟨hu, hW_top ▸ Submodule.mem_top⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨c₁, hc₁_pos, hGv1⟩
    · exact ⟨c₂, hc₂_pos, hGv2_pos⟩
    · exact ⟨1, zero_lt_one, by rw [one_smul, hGv3]⟩
    · exact ⟨c₁, hc₁_pos, by rw [hv_neg u₁ hu₁, map_neg, hGv1, smul_neg]⟩
    · exact ⟨c₂, hc₂_pos, hGv2⟩
    · exact ⟨1, zero_lt_one, by rw [one_smul, hv_neg u₃ hu₃, map_neg, hGv3]⟩

lemma primal_metric_dim2
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set _)))
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hcov : ∀ x, ∃ t ∈ lattice b, x - t ∈ convexHull ℝ (S : Set _))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set _)))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set _))))
    {c v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hv_neg : ∀ u ∈ facetNormals S, v (-u) = -v u)
    (hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      G.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < ⟪x, G x⟫) ∧
      (∀ u ∈ facetNormals S, ∃ α : ℝ, 0 < α ∧ G (v u) = α • u) := by
  classical
  have hd : 0 < (2 : ℕ) := by omega
  have hH_ne : (facetNormals S).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ convexHull ℝ (S : Set _) := fun x =>
      (mem_convexHull_iff_facetNormals h0 x).mpr (by simp [hemp])
    obtain ⟨R, hR⟩ := (S.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin 2))
    have hmem := hR (hall ((max R 0 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [le_max_right R 0]), PiLp.norm_single, Real.norm_eq_abs,
      abs_one, mul_one] at hmem
    linarith [le_max_left R 0]
  obtain ⟨u₁, hu₁⟩ := hH_ne
  have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero hd hu₁
  have hex_orth : ∃ d₀ : EuclideanSpace ℝ (Fin 2), d₀ ≠ 0 ∧ ⟪u₁, d₀⟫ = 0 := by
    let d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(u₁.ofLp 1), u₁.ofLp 0]
    refine ⟨d₀, ?_, ?_⟩
    · intro h0'; apply hu₁_ne; ext i; fin_cases i
      · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) h0'; simpa [d₀] using this
      · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) h0'; simpa [d₀] using this
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [d₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  obtain ⟨d₀, hd₀_ne, hd₀_orth⟩ := hex_orth
  have hex_ray_hit : ∃ u₂ ∈ facetNormals S, u₂ ≠ u₁ ∧ ∃ x₀, x₀ ∈ relintRidge S u₁ u₂ := by
    let T_set : Set ℝ := {t : ℝ | 0 ≤ t ∧ c u₁ + t • d₀ ∈ convexHull ℝ (S : Set _)}
    have hT_comp : IsCompact T_set := by
      have hcl : IsClosed T_set :=
        isClosed_Ici.inter ((S.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
          (continuous_const.add (continuous_id.smul continuous_const)))
      obtain ⟨R, hR⟩ := (S.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall
        (0 : EuclideanSpace ℝ (Fin 2))
      have hsub : T_set ⊆ Set.Icc 0 ((max R 0 + ‖c u₁‖) / ‖d₀‖) := by
        intro t ⟨ht0, htP⟩
        refine ⟨ht0, (le_div_iff₀ (norm_pos_iff.mpr hd₀_ne)).mpr ?_⟩
        have hmem := hR htP; rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have h1 := norm_sub_le (c u₁ + t • d₀) (c u₁)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h1
        linarith [le_max_left R 0]
      exact isCompact_Icc.of_isClosed_subset hcl hsub
    have h0T : (0 : ℝ) ∈ T_set := ⟨le_rfl, by simpa using (hc_rel u₁ hu₁).1⟩
    obtain ⟨t₀, ht₀T, ht₀_max⟩ := hT_comp.exists_isMaxOn ⟨0, h0T⟩ continuousOn_id
    let x₀ := c u₁ + t₀ • d₀
    have hx₀_P : x₀ ∈ convexHull ℝ (S : Set _) := ht₀T.2
    have hx₀_u₁ : ⟪u₁, x₀⟫ = 1 := by
      dsimp only [x₀]; rw [inner_add_right, inner_smul_right, (hc_rel u₁ hu₁).2.1, hd₀_orth, mul_zero, add_zero]
    have hex_u₂ : ∃ u₂ ∈ facetNormals S, u₂ ≠ u₁ ∧ ⟪u₂, x₀⟫ = 1 := by
      by_contra hall; push Not at hall
      have hrel : x₀ ∈ relintFacet S u₁ :=
        ⟨hx₀_P, hx₀_u₁, fun u' hu' hne => lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 x₀).mp hx₀_P u' hu') (hall u' hu' hne)⟩
      obtain ⟨δ, hδ, hp, _⟩ := relintFacet_add_smul_mem hd h0 hu₁ hrel hd₀_orth
      have hT_mem : t₀ + δ ∈ T_set := ⟨by linarith [ht₀T.1], by
        have hrew : c u₁ + (t₀ + δ) • d₀ = x₀ + δ • d₀ := by dsimp only [x₀]; module
        rw [hrew]; exact hp.1⟩
      have hle : t₀ + δ ≤ t₀ := ht₀_max hT_mem
      linarith
    obtain ⟨u₂, hu₂, hu₂_ne, hx₀_u₂⟩ := hex_u₂
    refine ⟨u₂, hu₂, hu₂_ne, x₀, hx₀_P, hx₀_u₁, hx₀_u₂, fun u' hu' h1 h2 => ?_⟩
    by_contra hge; push Not at hge
    have hu'_eq1 : ⟪u', x₀⟫ = 1 :=
      le_antisymm ((mem_convexHull_iff_facetNormals h0 x₀).mp hx₀_P u' hu') hge
    have hu₁₂_li : LinearIndependent ℝ ![u₁, u₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      have h0_eq : g 0 = 0 := by
        by_contra hg0
        have hg1 : g 1 ≠ 0 := by
          intro h1'; rw [h1', zero_smul, add_zero] at hsum
          exact hg0 ((smul_eq_zero.mp hsum).resolve_right hu₁_ne)
        have hu₂_smul : u₂ = (-(g 0 / g 1)) • u₁ := by
          have : g 1 • u₂ = (-g 0) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          calc u₂ = (g 1)⁻¹ • (g 1 • u₂) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
            _ = (g 1)⁻¹ • ((-g 0) • u₁) := by rw [this]
            _ = (-(g 0 / g 1)) • u₁ := by rw [smul_smul]; congr 1; ring
        have hc1 : -(g 0 / g 1) = 1 := by
          have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, x₀⟫) hu₂_smul
          rw [hx₀_u₂, inner_smul_left, conj_trivial, hx₀_u₁, mul_one] at this; exact this.symm
        rw [hc1, one_smul] at hu₂_smul; exact hu₂_ne hu₂_smul
      have h1_eq : g 1 = 0 := by
        rw [h0_eq, zero_smul, zero_add] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (facetNormal_ne_zero hd hu₂)
      intro i; fin_cases i <;> assumption
    have hspan_top : Submodule.span ℝ (Set.range ![u₁, u₂]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hu₁₂_li, Fintype.card_fin, finrank_euclideanSpace_fin]
    let B₁₂ := Module.Basis.mk hu₁₂_li hspan_top.ge
    set a := B₁₂.repr u' 0
    set b' := B₁₂.repr u' 1
    have hu'_exp : u' = a • u₁ + b' • u₂ := by
      have := (B₁₂.sum_repr u').symm
      simpa [Fin.sum_univ_two, B₁₂, a, b'] using this
    have hab1 : a + b' = 1 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, x₀⟫) hu'_exp
      rw [hu'_eq1, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        hx₀_u₁, hx₀_u₂, mul_one, mul_one] at this
      exact this.symm
    by_cases ha0 : 0 ≤ a
    · by_cases hb0 : 0 ≤ b'
      · have hcu' := hc_rel u' hu'
        have h1lt := hcu'.2.2 u₁ hu₁ (Ne.symm h1)
        have h2lt := hcu'.2.2 u₂ hu₂ (Ne.symm h2)
        have heval := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, c u'⟫) hu'_exp
        rw [hcu'.2.1, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial] at heval
        have h1' : a * ⟪u₁, c u'⟫ ≤ a := by nlinarith
        have h2' : b' * ⟪u₂, c u'⟫ ≤ b' := by nlinarith
        rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
        · have hb_pos : 0 < b' := by linarith
          have hlt2 : b' * ⟪u₂, c u'⟫ < b' * 1 := mul_lt_mul_of_pos_left h2lt hb_pos
          rw [← ha_eq, zero_mul, zero_add] at heval; linarith
        · have hlt1 : a * ⟪u₁, c u'⟫ < a * 1 := mul_lt_mul_of_pos_left h1lt ha_pos
          linarith
      · push Not at hb0
        have hcu₁ := hc_rel u₁ hu₁
        have h1lt := hcu₁.2.2 u' hu' h1
        have h2lt := hcu₁.2.2 u₂ hu₂ hu₂_ne
        have heval := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, c u₁⟫) hu'_exp
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hcu₁.2.1, mul_one] at heval
        have hprod : 0 < (-b') * (1 - ⟪u₂, c u₁⟫) := mul_pos (by linarith) (by linarith)
        have heq_c : ⟪u', c u₁⟫ = 1 + (-b') * (1 - ⟪u₂, c u₁⟫) := by linear_combination heval + hab1
        linarith
    · push Not at ha0
      have hcu₂ := hc_rel u₂ hu₂
      have h1lt := hcu₂.2.2 u' hu' h2
      have h2lt := hcu₂.2.2 u₁ hu₁ hu₂_ne.symm
      have heval := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, c u₂⟫) hu'_exp
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hcu₂.2.1, mul_one] at heval
      have hprod : 0 < (-a) * (1 - ⟪u₁, c u₂⟫) := mul_pos (by linarith) (by linarith)
      have heq_c : ⟪u', c u₂⟫ = 1 + (-a) * (1 - ⟪u₁, c u₂⟫) := by linear_combination heval + hab1
      linarith
  obtain ⟨u₂, hu₂, hu₂_ne, x₀, hx₀⟩ := hex_ray_hit
  have hu₂_ne_nu₁ : u₂ ≠ -u₁ := by
    intro h; have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, x₀⟫) h
    rw [inner_neg_left, hx₀.2.1, hx₀.2.2.1] at this; linarith
  have hu₁₂_li : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have h0_eq : g 0 = 0 := by
      by_contra hg0
      have hg1 : g 1 ≠ 0 := by
        intro h1'; rw [h1', zero_smul, add_zero] at hsum
        exact hg0 ((smul_eq_zero.mp hsum).resolve_right hu₁_ne)
      have hu₂_smul : u₂ = (-(g 0 / g 1)) • u₁ := by
        have : g 1 • u₂ = (-g 0) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
        calc u₂ = (g 1)⁻¹ • (g 1 • u₂) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
          _ = (g 1)⁻¹ • ((-g 0) • u₁) := by rw [this]
          _ = (-(g 0 / g 1)) • u₁ := by rw [smul_smul]; congr 1; ring
      have hc1 : -(g 0 / g 1) = 1 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪z, x₀⟫) hu₂_smul
        rw [hx₀.2.2.1, inner_smul_left, conj_trivial, hx₀.2.1, mul_one] at this; exact this.symm
      rw [hc1, one_smul] at hu₂_smul; exact hu₂_ne hu₂_smul
    have h1_eq : g 1 = 0 := by
      rw [h0_eq, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (facetNormal_ne_zero hd hu₂)
    intro i; fin_cases i <;> assumption
  have hW_top : Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    have hrange : Set.range ![u₁, u₂] = ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [← hrange]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hu₁₂_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hbelt := parallelohedron_belt_four_or_six (k := 0) hS_symm h0 b hcov hdisj
    hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hu₂_ne.symm hx₀
  rcases hbelt with ⟨hH_eq, hshifts⟩ | ⟨u₃, hu₃, _, h31, h32, h3n1, h3n2, hH_eq, hv_rel, hshifts⟩
  · -- Subcase 2A: 4-belt
    obtain ⟨hs1, hs2, _⟩ := hshifts x₀ hx₀
    have hu₂_v₁ : ⟪u₂, v u₁⟫ = 0 := by have h1 := hs1.2.1; rw [inner_sub_right, hx₀.2.2.1] at h1; linarith
    have hu₁_v₂ : ⟪u₁, v u₂⟫ = 0 := by have h1 := hs2.2.2.1; rw [inner_sub_right, hx₀.2.1] at h1; linarith
    have hv₁_u₁ : ⟪v u₁, u₁⟫ = 2 := by rw [real_inner_comm]; exact hv_inn u₁ hu₁
    have hv₂_u₂ : ⟪v u₂, u₂⟫ = 2 := by rw [real_inner_comm]; exact hv_inn u₂ hu₂
    have hv₁_u₂ : ⟪v u₁, u₂⟫ = 0 := by rw [real_inner_comm]; exact hu₂_v₁
    have hv₂_u₁ : ⟪v u₂, u₁⟫ = 0 := by rw [real_inner_comm]; exact hu₁_v₂
    have hv₁₂_li : LinearIndependent ℝ ![v u₁, v u₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • v u₁ + g 1 • v u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg0 : g 0 = 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪u₁, z⟫) hsum
        rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
          hv_inn u₁ hu₁, hu₁_v₂] at this; linarith
      have hg1 : g 1 = 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => ⟪u₂, z⟫) hsum
        rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
          hu₂_v₁, hv_inn u₂ hu₂] at this; linarith
      intro i; fin_cases i <;> assumption
    have hv_span : Submodule.span ℝ (Set.range ![v u₁, v u₂]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hv₁₂_li, Fintype.card_fin, finrank_euclideanSpace_fin]
    let Bv := Module.Basis.mk hv₁₂_li hv_span.ge
    let G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := Bv.constr ℝ ![u₁, u₂]
    have hGv1 : G (v u₁) = u₁ := by simpa [G, Bv] using Bv.constr_basis ℝ ![u₁, u₂] (0 : Fin 2)
    have hGv2 : G (v u₂) = u₂ := by simpa [G, Bv] using Bv.constr_basis ℝ ![u₁, u₂] (1 : Fin 2)
    have hpair : ∀ x y : EuclideanSpace ℝ (Fin 2),
        ⟪x, G y⟫ = 2 * Bv.repr x 0 * Bv.repr y 0 + 2 * Bv.repr x 1 * Bv.repr y 1 := by
      intro x y
      have hx_eq : x = Bv.repr x 0 • v u₁ + Bv.repr x 1 • v u₂ := by
        have := (Bv.sum_repr x).symm; simpa [Fin.sum_univ_two, Bv] using this
      have hy_eq : y = Bv.repr y 0 • v u₁ + Bv.repr y 1 • v u₂ := by
        have := (Bv.sum_repr y).symm; simpa [Fin.sum_univ_two, Bv] using this
      conv_lhs => rw [hx_eq, hy_eq]
      simp only [map_add, map_smul, hGv1, hGv2, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, conj_trivial, hv₁_u₁, hv₁_u₂, hv₂_u₁, hv₂_u₂]
      ring
    refine ⟨G, fun x y => ?_, fun x hx => ?_, fun u hu => ?_⟩
    · rw [real_inner_comm, hpair y x, hpair x y]; ring
    · rw [hpair x x]
      have hne : Bv.repr x 0 ≠ 0 ∨ Bv.repr x 1 ≠ 0 := by
        by_contra h; push Not at h; apply hx
        rw [← Bv.sum_repr x, Fin.sum_univ_two]; simp [h.1, h.2]
      rcases hne with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (Bv.repr x 1)]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (Bv.repr x 0)]
    · have hmem : u ∈ ({u₁, u₂, -u₁, -u₂} : Finset (EuclideanSpace ℝ (Fin 2))) :=
        (hH_eq u).mp ⟨hu, hW_top ▸ Submodule.mem_top⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨1, zero_lt_one, by rw [one_smul, hGv1]⟩
      · exact ⟨1, zero_lt_one, by rw [one_smul, hGv2]⟩
      · exact ⟨1, zero_lt_one, by rw [one_smul, hv_neg u₁ hu₁, map_neg, hGv1]⟩
      · exact ⟨1, zero_lt_one, by rw [one_smul, hv_neg u₂ hu₂, map_neg, hGv2]⟩
  · obtain ⟨hs1, hs2⟩ := hshifts x₀ hx₀
    exact primal_metric_dim2_six_belt hS_symm hc_rel hv_eq hv_neg hv_inn
      hu₁ hu₂ hu₃ hu₂_ne hu₂_ne_nu₁ h31 h32 h3n1 h3n2 hu₁₂_li hW_top hH_eq hv_rel hx₀ hs1 hs2

/- ### Part 4: Pure 3D Linear Algebra — The 3-Line Condition and Unimodular Dual Metric -/

/-- Two nonzero vectors in `ℝ³` that are not scalar multiples of each other are linearly independent. -/
lemma li_pair_of_not_smul {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hns : ∀ c : ℝ, y ≠ c • x) : LinearIndependent ℝ ![x, y] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have : y = (-(g 0 / g 1)) • x := by
      have h' : g 1 • y = (-g 0) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
      calc y = (g 1)⁻¹ • (g 1 • y) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (g 1)⁻¹ • ((-g 0) • x) := by rw [h']
        _ = (-(g 0 / g 1)) • x := by rw [smul_smul]; congr 1; ring
    exact hns (-(g 0 / g 1)) this
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hx
  intro i; fin_cases i
  · exact hg0
  · exact hg1

/-- Unimodularity of any subset of the `A₃` root system `{b₁, b₂, b₃, b₁ - b₂, b₁ - b₃, b₂ - b₃}`. -/
lemma unimodular_of_A3_subset
    (b₁ b₂ b₃ : EuclideanSpace ℝ (Fin 3))
    (hli : LinearIndependent ℝ ![b₁, b₂, b₃])
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_sub : ∀ z ∈ Z, ∃ (e : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      e ∈ ({b₁, b₂, b₃, b₁ - b₂, b₁ - b₃, b₂ - b₃} : Finset (EuclideanSpace ℝ (Fin 3))) ∧
      c ≠ 0 ∧ z = c • e) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (t : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ z ∈ Z, 0 < t z ∧ (z = t z • e z ∨ z = -(t z • e z))) ∧
      (∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
        (∃ z₁ ∈ Z, ∃ z₂ ∈ Z, z₁ ≠ z₂ ∧ ⟪u, z₁⟫ = 0 ∧ ⟪u, z₂⟫ = 0 ∧ ∀ c : ℝ, z₂ ≠ c • z₁) →
        ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ Z,
          ⟪lam • u, e z⟫ = -1 ∨ ⟪lam • u, e z⟫ = 0 ∨ ⟪lam • u, e z⟫ = 1) := by
  classical
  let e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    if h : z ∈ Z then (hZ_sub z h).choose else 0
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
    if h : z ∈ Z then (hZ_sub z h).choose_spec.choose else 1
  let t : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => |c z|
  have he_mem : ∀ z ∈ Z, e z ∈ ({b₁, b₂, b₃, b₁ - b₂, b₁ - b₃, b₂ - b₃} : Finset _) := fun z hz => by
    dsimp only [e]; rw [dif_pos hz]; exact (hZ_sub z hz).choose_spec.choose_spec.1
  have hc_ne : ∀ z ∈ Z, c z ≠ 0 := fun z hz => by
    dsimp only [c]; rw [dif_pos hz]; exact (hZ_sub z hz).choose_spec.choose_spec.2.1
  have hz_eq : ∀ z ∈ Z, z = c z • e z := fun z hz => by
    dsimp only [c, e]; rw [dif_pos hz, dif_pos hz]; exact (hZ_sub z hz).choose_spec.choose_spec.2.2
  refine ⟨e, t, fun z hz => ?_, fun u hu ⟨z₁, hz₁, z₂, hz₂, _, hu1, hu2, hns⟩ => ?_⟩
  · refine ⟨abs_pos.mpr (hc_ne z hz), ?_⟩
    rcases lt_or_gt_of_ne (hc_ne z hz) with hlt | hgt
    · right; dsimp only [t]; rw [abs_of_neg hlt, neg_smul, neg_neg]; exact hz_eq z hz
    · left; dsimp only [t]; rw [abs_of_pos hgt]; exact hz_eq z hz
  · have ha_nz : ⟪u, b₁⟫ ≠ 0 ∨ ⟪u, b₂⟫ ≠ 0 ∨ ⟪u, b₃⟫ ≠ 0 := by
      by_contra h; push Not at h
      have hspan : Submodule.span ℝ (Set.range ![b₁, b₂, b₃]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
      let B := Module.Basis.mk hli hspan.ge
      have hu_exp : u = B.repr u 0 • b₁ + B.repr u 1 • b₂ + B.repr u 2 • b₃ := by
        have := (B.sum_repr u).symm
        simpa [Fin.sum_univ_three, B, add_assoc] using this
      have hu0 : ⟪u, u⟫ = 0 := by
        conv_lhs => rhs; rw [hu_exp]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          h.1, h.2.1, h.2.2]
        ring
      exact hu (inner_self_eq_zero.mp hu0)
    have hue1 : ⟪u, e z₁⟫ = 0 := by
      rw [hz_eq z₁ hz₁, inner_smul_right] at hu1
      exact (mul_eq_zero.mp hu1).resolve_left (hc_ne z₁ hz₁)
    have hue2 : ⟪u, e z₂⟫ = 0 := by
      rw [hz_eq z₂ hz₂, inner_smul_right] at hu2
      exact (mul_eq_zero.mp hu2).resolve_left (hc_ne z₂ hz₂)
    have he12_ne : e z₁ ≠ e z₂ := by
      intro h; apply hns (c z₂ / c z₁)
      calc z₂ = c z₂ • e z₂ := hz_eq z₂ hz₂
        _ = (c z₂ / c z₁) • (c z₁ • e z₁) := by rw [h, smul_smul, div_mul_cancel₀ _ (hc_ne z₁ hz₁)]
        _ = (c z₂ / c z₁) • z₁ := by rw [← hz_eq z₁ hz₁]
    have hall_eq : ∃ s : ℝ, s ≠ 0 ∧
        (⟪u, b₁⟫ = 0 ∨ ⟪u, b₁⟫ = s) ∧ (⟪u, b₂⟫ = 0 ∨ ⟪u, b₂⟫ = s) ∧ (⟪u, b₃⟫ = 0 ∨ ⟪u, b₃⟫ = s) := by
      have hm1 := he_mem z₁ hz₁
      have hm2 := he_mem z₂ hz₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hsub1 : ⟪u, b₁ - b₂⟫ = ⟪u, b₁⟫ - ⟪u, b₂⟫ := inner_sub_right u b₁ b₂
      have hsub2 : ⟪u, b₁ - b₃⟫ = ⟪u, b₁⟫ - ⟪u, b₃⟫ := inner_sub_right u b₁ b₃
      have hsub3 : ⟪u, b₂ - b₃⟫ = ⟪u, b₂⟫ - ⟪u, b₃⟫ := inner_sub_right u b₂ b₃
      rcases hm1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases hm2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try exact (he12_ne (h1.trans h2.symm)).elim) <;>
        rw [h1] at hue1 <;> rw [h2] at hue2 <;>
        (try rw [hsub1] at hue1) <;> (try rw [hsub2] at hue1) <;> (try rw [hsub3] at hue1) <;>
        (try rw [hsub1] at hue2) <;> (try rw [hsub2] at hue2) <;> (try rw [hsub3] at hue2)
      all_goals
        rcases ha_nz with hnz | hnz | hnz
        · first | exact (hnz (by linarith)).elim | (refine ⟨⟪u, b₁⟫, hnz, Or.inr rfl, ?_, ?_⟩; all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
        · first | exact (hnz (by linarith)).elim | (refine ⟨⟪u, b₂⟫, hnz, ?_, Or.inr rfl, ?_⟩; all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
        · first | exact (hnz (by linarith)).elim | (refine ⟨⟪u, b₃⟫, hnz, ?_, ?_, Or.inr rfl⟩; all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
    obtain ⟨s, hs_ne, ha1, ha2, ha3⟩ := hall_eq
    refine ⟨|s|⁻¹, inv_pos.mpr (abs_pos.mpr hs_ne), fun z hz => ?_⟩
    have hmz := he_mem z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmz
    have hs_div : |s|⁻¹ * s = 1 ∨ |s|⁻¹ * s = -1 := by
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · right; rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hs_ne]
      · left; rw [abs_of_pos hgt, inv_mul_cancel₀ hs_ne]
    rw [inner_smul_left, conj_trivial]
    rcases hmz with h | h | h | h | h | h
    · rw [h]; rcases ha1 with h0 | hs'
      · right; left; rw [h0, mul_zero]
      · rw [hs']; rcases hs_div with h1 | hm1
        · right; right; exact h1
        · left; exact hm1
    · rw [h]; rcases ha2 with h0 | hs'
      · right; left; rw [h0, mul_zero]
      · rw [hs']; rcases hs_div with h1 | hm1
        · right; right; exact h1
        · left; exact hm1
    · rw [h]; rcases ha3 with h0 | hs'
      · right; left; rw [h0, mul_zero]
      · rw [hs']; rcases hs_div with h1 | hm1
        · right; right; exact h1
        · left; exact hm1
    · rw [h, inner_sub_right]
      rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> rw [h1, h2]
      · right; left; ring
      · rw [zero_sub, mul_neg]; rcases hs_div with h1' | hm1
        · left; linarith
        · right; right; linarith
      · rw [sub_zero]; rcases hs_div with h1' | hm1
        · right; right; exact h1'
        · left; exact hm1
      · right; left; ring
    · rw [h, inner_sub_right]
      rcases ha1 with h1 | h1 <;> rcases ha3 with h3 | h3 <;> rw [h1, h3]
      · right; left; ring
      · rw [zero_sub, mul_neg]; rcases hs_div with h1' | hm1
        · left; linarith
        · right; right; linarith
      · rw [sub_zero]; rcases hs_div with h1' | hm1
        · right; right; exact h1'
        · left; exact hm1
      · right; left; ring
    · rw [h, inner_sub_right]
      rcases ha2 with h2 | h2 <;> rcases ha3 with h3 | h3 <;> rw [h2, h3]
      · right; left; ring
      · rw [zero_sub, mul_neg]; rcases hs_div with h1' | hm1
        · left; linarith
        · right; right; linarith
      · rw [sub_zero]; rcases hs_div with h1' | hm1
        · right; right; exact h1'
        · left; exact hm1
      · right; left; ring

/-- Unimodularity of a general-position 4-tuple (Rhombic Dodecahedron zone vectors). -/
lemma unimodular_of_four_general
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (z₁ z₂ z₃ z₄ : EuclideanSpace ℝ (Fin 3))
    (hZ_eq : Z = {z₁, z₂, z₃, z₄})
    (hli : LinearIndependent ℝ ![z₁, z₂, z₃])
    (h4_gen : ∀ a₁ a₂ a₃ : ℝ, z₄ = a₁ • z₁ + a₂ • z₂ + a₃ • z₃ → a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (t : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ z ∈ Z, 0 < t z ∧ (z = t z • e z ∨ z = -(t z • e z))) ∧
      (∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
        (∃ w₁ ∈ Z, ∃ w₂ ∈ Z, w₁ ≠ w₂ ∧ ⟪u, w₁⟫ = 0 ∧ ⟪u, w₂⟫ = 0 ∧ ∀ c : ℝ, w₂ ≠ c • w₁) →
        ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ Z,
          ⟪lam • u, e z⟫ = -1 ∨ ⟪lam • u, e z⟫ = 0 ∨ ⟪lam • u, e z⟫ = 1) := by
  classical
  have hspan : Submodule.span ℝ (Set.range ![z₁, z₂, z₃]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  obtain ⟨a₁, a₂, a₃, hz₄_eq⟩ : ∃ a₁ a₂ a₃ : ℝ, z₄ = a₁ • z₁ + a₂ • z₂ + a₃ • z₃ := by
    let B := Module.Basis.mk hli hspan.ge
    refine ⟨B.repr z₄ 0, B.repr z₄ 1, B.repr z₄ 2, ?_⟩
    have := (B.sum_repr z₄).symm
    simpa [Fin.sum_univ_three, B, add_assoc] using this
  obtain ⟨ha₁, ha₂, ha₃⟩ := h4_gen a₁ a₂ a₃ hz₄_eq
  have hz_ne12 : z₁ ≠ z₂ := fun h => by
    have := (Fintype.linearIndependent_iff.mp hli) ![1, -1, 0] (by simp [Fin.sum_univ_three, h])
    have h0 := this 0; simp at h0
  have hz_ne13 : z₁ ≠ z₃ := fun h => by
    have := (Fintype.linearIndependent_iff.mp hli) ![1, 0, -1] (by simp [Fin.sum_univ_three, h])
    have h0 := this 0; simp at h0
  have hz_ne23 : z₂ ≠ z₃ := fun h => by
    have := (Fintype.linearIndependent_iff.mp hli) ![0, 1, -1] (by simp [Fin.sum_univ_three, h])
    have h1 := this 1; simp at h1
  have hz_ne14 : z₁ ≠ z₄ := fun h => by
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![a₁ - 1, a₂, a₃] (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_smul, one_smul]
      have h' : a₁ • z₁ + a₂ • z₂ + a₃ • z₃ = z₁ := hz₄_eq.symm.trans h.symm
      rw [show a₁ • z₁ - z₁ + a₂ • z₂ + a₃ • z₃ = (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) - z₁ by abel, h', sub_self])
    have h2 := h0 2; simp at h2; exact ha₃ h2
  have hz_ne24 : z₂ ≠ z₄ := fun h => by
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![a₁, a₂ - 1, a₃] (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_smul, one_smul]
      have h' : a₁ • z₁ + a₂ • z₂ + a₃ • z₃ = z₂ := hz₄_eq.symm.trans h.symm
      rw [show a₁ • z₁ + (a₂ • z₂ - z₂) + a₃ • z₃ = (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) - z₂ by abel, h', sub_self])
    have h2 := h0 2; simp at h2; exact ha₃ h2
  have hz_ne34 : z₃ ≠ z₄ := fun h => by
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![a₁, a₂, a₃ - 1] (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_smul, one_smul]
      have h' : a₁ • z₁ + a₂ • z₂ + a₃ • z₃ = z₃ := hz₄_eq.symm.trans h.symm
      rw [show a₁ • z₁ + a₂ • z₂ + (a₃ • z₃ - z₃) = (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) - z₃ by abel, h', sub_self])
    have h1 := h0 0; simp at h1; exact ha₁ h1
  let e₁ := a₁ • z₁
  let e₂ := a₂ • z₂
  let e₃ := a₃ • z₃
  let e₄ := -z₄
  have he_sum : e₁ + e₂ + e₃ + e₄ = 0 := by dsimp only [e₁, e₂, e₃, e₄]; rw [hz₄_eq]; abel
  let e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    if z = z₁ then e₁ else if z = z₂ then e₂ else if z = z₃ then e₃ else e₄
  let t : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
    if z = z₁ then |a₁|⁻¹ else if z = z₂ then |a₂|⁻¹ else if z = z₃ then |a₃|⁻¹ else 1
  have he1 : e z₁ = e₁ := by simp [e]
  have he2 : e z₂ = e₂ := by simp [e, hz_ne12.symm]
  have he3 : e z₃ = e₃ := by simp [e, hz_ne13.symm, hz_ne23.symm]
  have he4 : e z₄ = e₄ := by simp [e, hz_ne14.symm, hz_ne24.symm, hz_ne34.symm]
  have ht1 : t z₁ = |a₁|⁻¹ := by simp [t]
  have ht2 : t z₂ = |a₂|⁻¹ := by simp [t, hz_ne12.symm]
  have ht3 : t z₃ = |a₃|⁻¹ := by simp [t, hz_ne13.symm, hz_ne23.symm]
  have ht4 : t z₄ = 1 := by simp [t, hz_ne14.symm, hz_ne24.symm, hz_ne34.symm]
  refine ⟨e, t, fun z hz => ?_, fun u hu ⟨w₁, hw₁, w₂, hw₂, hw12, hu1, hu2, _⟩ => ?_⟩
  · rw [hZ_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [ht1, he1]; refine ⟨inv_pos.mpr (abs_pos.mpr ha₁), ?_⟩
      rcases lt_or_gt_of_ne ha₁ with hlt | hgt
      · right; rw [abs_of_neg hlt, inv_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
      · left; rw [abs_of_pos hgt, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
    · rw [ht2, he2]; refine ⟨inv_pos.mpr (abs_pos.mpr ha₂), ?_⟩
      rcases lt_or_gt_of_ne ha₂ with hlt | hgt
      · right; rw [abs_of_neg hlt, inv_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ha₂, one_smul]
      · left; rw [abs_of_pos hgt, smul_smul, inv_mul_cancel₀ ha₂, one_smul]
    · rw [ht3, he3]; refine ⟨inv_pos.mpr (abs_pos.mpr ha₃), ?_⟩
      rcases lt_or_gt_of_ne ha₃ with hlt | hgt
      · right; rw [abs_of_neg hlt, inv_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ha₃, one_smul]
      · left; rw [abs_of_pos hgt, smul_smul, inv_mul_cancel₀ ha₃, one_smul]
    · rw [ht4, he4]; refine ⟨zero_lt_one, Or.inr ?_⟩; dsimp only [e₄]; rw [one_smul, neg_neg]
  · have hp_sum : ⟪u, e₁⟫ + ⟪u, e₂⟫ + ⟪u, e₃⟫ + ⟪u, e₄⟫ = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ⟪u, x⟫) he_sum
      rw [inner_zero_right, inner_add_right, inner_add_right, inner_add_right] at this
      exact this
    have hp_nz : ⟪u, e₁⟫ ≠ 0 ∨ ⟪u, e₂⟫ ≠ 0 ∨ ⟪u, e₃⟫ ≠ 0 := by
      by_contra h; push Not at h
      have h10 : ⟪u, z₁⟫ = 0 := (mul_eq_zero.mp (by simpa [e₁, inner_smul_right] using h.1)).resolve_left ha₁
      have h20 : ⟪u, z₂⟫ = 0 := (mul_eq_zero.mp (by simpa [e₂, inner_smul_right] using h.2.1)).resolve_left ha₂
      have h30 : ⟪u, z₃⟫ = 0 := (mul_eq_zero.mp (by simpa [e₃, inner_smul_right] using h.2.2)).resolve_left ha₃
      let B := Module.Basis.mk hli hspan.ge
      have hu_exp : u = B.repr u 0 • z₁ + B.repr u 1 • z₂ + B.repr u 2 • z₃ := by
        have := (B.sum_repr u).symm
        simpa [Fin.sum_univ_three, B, add_assoc] using this
      have hu0 : ⟪u, u⟫ = 0 := by
        conv_lhs => rhs; rw [hu_exp]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          h10, h20, h30]; ring
      exact hu (inner_self_eq_zero.mp hu0)
    have hpe : ∀ w ∈ Z, ⟪u, w⟫ = 0 → ⟪u, e w⟫ = 0 := fun w hw huw => by
      rw [hZ_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [he1]; simp [e₁, inner_smul_right, huw]
      · rw [he2]; simp [e₂, inner_smul_right, huw]
      · rw [he3]; simp [e₃, inner_smul_right, huw]
      · rw [he4]; simp [e₄, inner_neg_right, huw]
    have hpe1 := hpe w₁ hw₁ hu1
    have hpe2 := hpe w₂ hw₂ hu2
    have hs_ex : ∃ s : ℝ, s ≠ 0 ∧
        (⟪u, e₁⟫ = 0 ∨ ⟪u, e₁⟫ = s ∨ ⟪u, e₁⟫ = -s) ∧ (⟪u, e₂⟫ = 0 ∨ ⟪u, e₂⟫ = s ∨ ⟪u, e₂⟫ = -s) ∧
        (⟪u, e₃⟫ = 0 ∨ ⟪u, e₃⟫ = s ∨ ⟪u, e₃⟫ = -s) ∧ (⟪u, e₄⟫ = 0 ∨ ⟪u, e₄⟫ = s ∨ ⟪u, e₄⟫ = -s) := by
      rw [hZ_eq] at hw₁ hw₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl | rfl <;>
        (try exact (hw12 rfl).elim) <;>
        (try rw [he1] at hpe1) <;> (try rw [he2] at hpe1) <;> (try rw [he3] at hpe1) <;> (try rw [he4] at hpe1) <;>
        (try rw [he1] at hpe2) <;> (try rw [he2] at hpe2) <;> (try rw [he3] at hpe2) <;> (try rw [he4] at hpe2)
      all_goals
        rcases hp_nz with hnz | hnz | hnz
        · first | exact (hnz (by linarith)).elim | (refine ⟨⟪u, e₁⟫, hnz, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩; all_goals first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith)))
        · first | exact (hnz (by linarith)).elim | (refine ⟨⟪u, e₂⟫, hnz, ?_, Or.inr (Or.inl rfl), ?_, ?_⟩; all_goals first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith)))
        · first | exact (hnz (by linarith)).elim | (refine ⟨⟪u, e₃⟫, hnz, ?_, ?_, Or.inr (Or.inl rfl), ?_⟩; all_goals first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith)))
    obtain ⟨s, hs_ne, hp1, hp2, hp3, hp4⟩ := hs_ex
    refine ⟨|s|⁻¹, inv_pos.mpr (abs_pos.mpr hs_ne), fun z hz => ?_⟩
    have hs_div : |s|⁻¹ * s = 1 ∨ |s|⁻¹ * s = -1 := by
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · right; rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hs_ne]
      · left; rw [abs_of_pos hgt, inv_mul_cancel₀ hs_ne]
    have hcase : ∀ p : ℝ, (p = 0 ∨ p = s ∨ p = -s) →
        |s|⁻¹ * p = -1 ∨ |s|⁻¹ * p = 0 ∨ |s|⁻¹ * p = 1 := fun p hp => by
      rcases hp with rfl | rfl | rfl
      · right; left; ring
      · rcases hs_div with h1 | hm1
        · right; right; exact h1
        · left; exact hm1
      · rw [mul_neg]; rcases hs_div with h1 | hm1
        · left; linarith
        · right; right; linarith
    rw [inner_smul_left, conj_trivial]
    rw [hZ_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [he1]; exact hcase ⟪u, e₁⟫ hp1
    · rw [he2]; exact hcase ⟪u, e₂⟫ hp2
    · rw [he3]; exact hcase ⟪u, e₃⟫ hp3
    · rw [he4]; exact hcase ⟪u, e₄⟫ hp4

/-- Helper: under the 3-Line Condition, if 3 planes through `z ∈ Z` are realized by `w₁, w₂, w₃ ∈ Z.erase z`
and are pairwise distinct, every `w ∈ Z.erase z` lies in their union. -/
lemma three_planes_cover_of_3line
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (h3line : ∀ z ∈ Z, ((Z.erase z).image (fun w =>
      Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))))).card ≤ 3)
    {z w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Z) (hw₁ : w₁ ∈ Z.erase z) (hw₂ : w₂ ∈ Z.erase z) (hw₃ : w₃ ∈ Z.erase z)
    (h12 : Submodule.span ℝ ({z, w₁} : Set (EuclideanSpace ℝ (Fin 3))) ≠
      Submodule.span ℝ ({z, w₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (h13 : Submodule.span ℝ ({z, w₁} : Set (EuclideanSpace ℝ (Fin 3))) ≠
      Submodule.span ℝ ({z, w₃} : Set (EuclideanSpace ℝ (Fin 3))))
    (h23 : Submodule.span ℝ ({z, w₂} : Set (EuclideanSpace ℝ (Fin 3))) ≠
      Submodule.span ℝ ({z, w₃} : Set (EuclideanSpace ℝ (Fin 3))))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ Z.erase z) :
    w ∈ Submodule.span ℝ ({z, w₁} : Set (EuclideanSpace ℝ (Fin 3))) ∨
    w ∈ Submodule.span ℝ ({z, w₂} : Set (EuclideanSpace ℝ (Fin 3))) ∨
    w ∈ Submodule.span ℝ ({z, w₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  let P1 := Submodule.span ℝ ({z, w₁} : Set (EuclideanSpace ℝ (Fin 3)))
  let P2 := Submodule.span ℝ ({z, w₂} : Set (EuclideanSpace ℝ (Fin 3)))
  let P3 := Submodule.span ℝ ({z, w₃} : Set (EuclideanSpace ℝ (Fin 3)))
  let img := (Z.erase z).image (fun x => Submodule.span ℝ ({z, x} : Set (EuclideanSpace ℝ (Fin 3))))
  let T : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := {P1, P2, P3}
  have hT_sub : T ⊆ img := by
    intro Q hQ; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨w₁, hw₁, rfl⟩
    · exact Finset.mem_image.mpr ⟨w₂, hw₂, rfl⟩
    · exact Finset.mem_image.mpr ⟨w₃, hw₃, rfl⟩
  have hT_card : T.card = 3 := by
    dsimp only [T, P1, P2, P3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have himg_eq : T = img := Finset.eq_of_subset_of_card_le hT_sub (by linarith [h3line z hz])
  have hw_in : Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))) ∈ T :=
    himg_eq ▸ Finset.mem_image.mpr ⟨w, hw, rfl⟩
  simp only [T, P1, P2, P3, Finset.mem_insert, Finset.mem_singleton] at hw_in
  have hw_self : w ∈ Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases hw_in with h | h | h
  · left; rwa [← h]
  · right; left; rwa [← h]
  · right; right; rwa [← h]

/-- Helper: if a linear functional `φ` vanishes on `x` and `y`, it vanishes on `span ℝ {x, y}`. -/
lemma map_eq_zero_of_mem_span_pair {x y w : EuclideanSpace ℝ (Fin 3)}
    (φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hx : φ x = 0) (hy : φ y = 0)
    (hw : w ∈ Submodule.span ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3)))) : φ w = 0 := by
  have hle : Submodule.span ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]; rintro v (rfl | rfl) <;> exact LinearMap.mem_ker.mpr (by assumption)
  exact LinearMap.mem_ker.mp (hle hw)

/-- Coordinate rib structure when `Z` contains a coplanar triple `{z₁, z₂, z₃}` and `z₄ ∉ span {z₁, z₂}`. -/
lemma three_line_coplanar_ribs
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_ns : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ c : ℝ, z₂ ≠ c • z₁)
    (h3line : ∀ z ∈ Z, ((Z.erase z).image (fun w =>
      Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))))).card ≤ 3)
    {z₁ z₂ z₃ z₄ : EuclideanSpace ℝ (Fin 3)}
    (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz₃ : z₃ ∈ Z) (hz₄ : z₄ ∈ Z)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃)
    (hz₃_mem : z₃ ∈ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (hz₄_nmem : z₄ ∉ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))))
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb₃_eq : z₃ = α • z₁ - (-β) • z₂)
    (B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hB_0 : B 0 = α • z₁) (hB_1 : B 1 = (-β) • z₂) (hB_2 : B 2 = z₄) :
    (∀ w ∈ Z, B.repr w 1 = 0 ∨ B.repr w 0 = 0 ∨ B.repr w 0 + B.repr w 1 = 0) ∧
    (∀ w w' : EuclideanSpace ℝ (Fin 3), w ∈ Z → w' ∈ Z →
      B.repr w 1 = 0 → B.repr w 0 ≠ 0 → B.repr w 2 ≠ 0 →
      B.repr w' 1 = 0 → B.repr w' 0 ≠ 0 → B.repr w' 2 ≠ 0 → w = w') ∧
    (∀ w w' : EuclideanSpace ℝ (Fin 3), w ∈ Z → w' ∈ Z →
      B.repr w 0 = 0 → B.repr w 1 ≠ 0 → B.repr w 2 ≠ 0 →
      B.repr w' 0 = 0 → B.repr w' 1 ≠ 0 → B.repr w' 2 ≠ 0 → w = w') ∧
    (∀ w w' : EuclideanSpace ℝ (Fin 3), w ∈ Z → w' ∈ Z →
      B.repr w 0 + B.repr w 1 = 0 → B.repr w 0 ≠ 0 → B.repr w 2 ≠ 0 →
      B.repr w' 0 + B.repr w' 1 = 0 → B.repr w' 0 ≠ 0 → B.repr w' 2 ≠ 0 → w = w') ∧
    (∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), w₁ ∈ Z → w₂ ∈ Z →
      B.repr w₁ 1 = 0 → B.repr w₁ 0 ≠ 0 → B.repr w₁ 2 ≠ 0 →
      B.repr w₂ 0 = 0 → B.repr w₂ 1 ≠ 0 → B.repr w₂ 2 ≠ 0 →
      B.repr w₁ 2 / B.repr w₁ 0 = B.repr w₂ 2 / B.repr w₂ 1) ∧
    (∀ w₁ w₃ : EuclideanSpace ℝ (Fin 3), w₁ ∈ Z → w₃ ∈ Z →
      B.repr w₁ 1 = 0 → B.repr w₁ 0 ≠ 0 → B.repr w₁ 2 ≠ 0 →
      B.repr w₃ 0 + B.repr w₃ 1 = 0 → B.repr w₃ 0 ≠ 0 → B.repr w₃ 2 ≠ 0 →
      B.repr w₁ 2 / B.repr w₁ 0 = B.repr w₃ 2 / B.repr w₃ 0) ∧
    (∀ w₂ w₃ : EuclideanSpace ℝ (Fin 3), w₂ ∈ Z → w₃ ∈ Z →
      B.repr w₂ 0 = 0 → B.repr w₂ 1 ≠ 0 → B.repr w₂ 2 ≠ 0 →
      B.repr w₃ 0 + B.repr w₃ 1 = 0 → B.repr w₃ 0 ≠ 0 → B.repr w₃ 2 ≠ 0 →
      B.repr w₂ 2 / B.repr w₂ 1 = B.repr w₃ 2 / B.repr w₃ 1) := by
  classical
  have hB0r : B.repr (α • z₁) = Finsupp.single 0 1 := by rw [← hB_0, B.repr_self]
  have hB1r : B.repr ((-β) • z₂) = Finsupp.single 1 1 := by rw [← hB_1, B.repr_self]
  have hB2r : B.repr z₄ = Finsupp.single 2 1 := by rw [← hB_2, B.repr_self]
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 3),
      w = B.repr w 0 • B 0 + B.repr w 1 • B 1 + B.repr w 2 • B 2 := fun w => by
    have hsum := (B.sum_repr w).symm
    rw [Fin.sum_univ_three] at hsum
    exact hsum
  have hz1_r : B.repr z₁ 0 = α⁻¹ ∧ B.repr z₁ 1 = 0 ∧ B.repr z₁ 2 = 0 := by
    have h1 : z₁ = α⁻¹ • (α • z₁) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    rw [h1, map_smul, hB0r]
    exact ⟨by simp, by simp, by simp⟩
  have hz2_r : B.repr z₂ 0 = 0 ∧ B.repr z₂ 1 = (-β)⁻¹ ∧ B.repr z₂ 2 = 0 := by
    have h2 : z₂ = (-β)⁻¹ • ((-β) • z₂) := by rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hβ), one_smul]
    rw [h2, map_smul, hB1r]
    exact ⟨by simp, by simp, by simp⟩
  have hz3_r : B.repr z₃ 0 = 1 ∧ B.repr z₃ 1 = -1 ∧ B.repr z₃ 2 = 0 := by
    rw [hb₃_eq, map_sub, hB0r, hB1r]
    exact ⟨by simp, by simp, by simp⟩
  have hz4_r : B.repr z₄ 0 = 0 ∧ B.repr z₄ 1 = 0 ∧ B.repr z₄ 2 = 1 := by
    rw [hB2r]
    exact ⟨by simp, by simp, by simp⟩
  let φ0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 3)).comp (Finsupp.lcoeFun.comp B.repr.toLinearMap)
  let φ1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (LinearMap.proj (1 : Fin 3)).comp (Finsupp.lcoeFun.comp B.repr.toLinearMap)
  let φ2 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (LinearMap.proj (2 : Fin 3)).comp (Finsupp.lcoeFun.comp B.repr.toLinearMap)
  let φ01 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := φ0 + φ1
  have hφ0 : ∀ w, φ0 w = B.repr w 0 := fun _ => rfl
  have hφ1 : ∀ w, φ1 w = B.repr w 1 := fun _ => rfl
  have hφ2 : ∀ w, φ2 w = B.repr w 2 := fun _ => rfl
  have hφ01 : ∀ w, φ01 w = B.repr w 0 + B.repr w 1 := fun _ => rfl
  have h41 : z₁ ≠ z₄ := fun h => hz₄_nmem (h ▸ Submodule.subset_span (Set.mem_insert _ _))
  have h42 : z₂ ≠ z₄ := fun h => hz₄_nmem (h ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h43 : z₃ ≠ z₄ := fun h => hz₄_nmem (h ▸ hz₃_mem)
  have h_z2_3 : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin 3)}, w₁ ∈ Z → w₂ ∈ Z →
      B.repr w₁ 0 ≠ 0 → B.repr w₁ 2 ≠ 0 → B.repr w₂ 0 ≠ 0 → B.repr w₂ 2 ≠ 0 →
      B.repr w₁ 2 * B.repr w₂ 0 - B.repr w₁ 0 * B.repr w₂ 2 = 0 := by
    intro w₁ w₂ hw₁ hw₂ h10 h12' h20 h22
    have hw1_2 : w₁ ∈ Z.erase z₂ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at h12'; exact h12' hz2_r.2.2, hw₁⟩
    have hw2_2 : w₂ ∈ Z.erase z₂ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at h22; exact h22 hz2_r.2.2, hw₂⟩
    let φw : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (B.repr w₁ 2) • φ0 - (B.repr w₁ 0) • φ2
    have hP12 : Submodule.span ℝ ({z₂, z₁} : Set _) ≠ Submodule.span ℝ ({z₂, z₄} : Set _) := fun heq => by
      have hm : z₄ ∈ Submodule.span ℝ ({z₂, z₁} : Set _) :=
        heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have := map_eq_zero_of_mem_span_pair φ2 hz2_r.2.2 hz1_r.2.2 hm
      rw [hφ2, hz4_r.2.2] at this; linarith
    have hP13 : Submodule.span ℝ ({z₂, z₁} : Set _) ≠ Submodule.span ℝ ({z₂, w₁} : Set _) := fun heq =>
      h12' (map_eq_zero_of_mem_span_pair φ2 hz2_r.2.2 hz1_r.2.2
        (heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hP23 : Submodule.span ℝ ({z₂, z₄} : Set _) ≠ Submodule.span ℝ ({z₂, w₁} : Set _) := fun heq =>
      h10 (map_eq_zero_of_mem_span_pair φ0 hz2_r.1 hz4_r.1
        (heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rcases three_planes_cover_of_3line h3line hz₂ (Finset.mem_erase.mpr ⟨h12, hz₁⟩)
      (Finset.mem_erase.mpr ⟨h42.symm, hz₄⟩) hw1_2 hP12 hP13 hP23 hw2_2 with h | h | h
    · exact (h22 (map_eq_zero_of_mem_span_pair φ2 hz2_r.2.2 hz1_r.2.2 h)).elim
    · exact (h20 (map_eq_zero_of_mem_span_pair φ0 hz2_r.1 hz4_r.1 h)).elim
    · exact map_eq_zero_of_mem_span_pair φw
        (by simp [φw, hφ0, hφ2, hz2_r.1, hz2_r.2.2]) (by simp [φw, hφ0, hφ2]; ring) h
  have h_z1_3 : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin 3)}, w₁ ∈ Z → w₂ ∈ Z →
      B.repr w₁ 1 ≠ 0 → B.repr w₁ 2 ≠ 0 → B.repr w₂ 1 ≠ 0 → B.repr w₂ 2 ≠ 0 →
      B.repr w₁ 2 * B.repr w₂ 1 - B.repr w₁ 1 * B.repr w₂ 2 = 0 := by
    intro w₁ w₂ hw₁ hw₂ h11 h12' h21 h22
    have hw1_1 : w₁ ∈ Z.erase z₁ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at h12'; exact h12' hz1_r.2.2, hw₁⟩
    have hw2_1 : w₂ ∈ Z.erase z₁ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at h22; exact h22 hz1_r.2.2, hw₂⟩
    let φw : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (B.repr w₁ 2) • φ1 - (B.repr w₁ 1) • φ2
    have hP12 : Submodule.span ℝ ({z₁, z₂} : Set _) ≠ Submodule.span ℝ ({z₁, z₄} : Set _) := fun heq => by
      have hm : z₄ ∈ Submodule.span ℝ ({z₁, z₂} : Set _) :=
        heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have := map_eq_zero_of_mem_span_pair φ2 hz1_r.2.2 hz2_r.2.2 hm
      rw [hφ2, hz4_r.2.2] at this; linarith
    have hP13 : Submodule.span ℝ ({z₁, z₂} : Set _) ≠ Submodule.span ℝ ({z₁, w₁} : Set _) := fun heq =>
      h12' (map_eq_zero_of_mem_span_pair φ2 hz1_r.2.2 hz2_r.2.2
        (heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hP23 : Submodule.span ℝ ({z₁, z₄} : Set _) ≠ Submodule.span ℝ ({z₁, w₁} : Set _) := fun heq =>
      h11 (map_eq_zero_of_mem_span_pair φ1 hz1_r.2.1 hz4_r.2.1
        (heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rcases three_planes_cover_of_3line h3line hz₁ (Finset.mem_erase.mpr ⟨h12.symm, hz₂⟩)
      (Finset.mem_erase.mpr ⟨h41.symm, hz₄⟩) hw1_1 hP12 hP13 hP23 hw2_1 with h | h | h
    · exact (h22 (map_eq_zero_of_mem_span_pair φ2 hz1_r.2.2 hz2_r.2.2 h)).elim
    · exact (h21 (map_eq_zero_of_mem_span_pair φ1 hz1_r.2.1 hz4_r.2.1 h)).elim
    · exact map_eq_zero_of_mem_span_pair φw
        (by simp [φw, hφ1, hφ2, hz1_r.2.1, hz1_r.2.2]) (by simp [φw, hφ1, hφ2]; ring) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hZ_in_3planes`
    intro w hw
    by_cases hw4 : w = z₄
    · subst hw4; left; exact hz4_r.2.1
    · have hP12 : Submodule.span ℝ ({z₄, z₁} : Set _) ≠ Submodule.span ℝ ({z₄, z₂} : Set _) := fun heq => by
        have hm : z₂ ∈ Submodule.span ℝ ({z₄, z₁} : Set _) :=
          heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have := map_eq_zero_of_mem_span_pair φ1 hz4_r.2.1 hz1_r.2.1 hm
        rw [hφ1, hz2_r.2.1] at this; exact inv_ne_zero (neg_ne_zero.mpr hβ) this
      have hP13 : Submodule.span ℝ ({z₄, z₁} : Set _) ≠ Submodule.span ℝ ({z₄, z₃} : Set _) := fun heq => by
        have hm : z₃ ∈ Submodule.span ℝ ({z₄, z₁} : Set _) :=
          heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have := map_eq_zero_of_mem_span_pair φ1 hz4_r.2.1 hz1_r.2.1 hm
        rw [hφ1, hz3_r.2.1] at this; linarith
      have hP23 : Submodule.span ℝ ({z₄, z₂} : Set _) ≠ Submodule.span ℝ ({z₄, z₃} : Set _) := fun heq => by
        have hm : z₃ ∈ Submodule.span ℝ ({z₄, z₂} : Set _) :=
          heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have := map_eq_zero_of_mem_span_pair φ0 hz4_r.1 hz2_r.1 hm
        rw [hφ0, hz3_r.1] at this; linarith
      rcases three_planes_cover_of_3line h3line hz₄ (Finset.mem_erase.mpr ⟨h41, hz₁⟩)
        (Finset.mem_erase.mpr ⟨h42, hz₂⟩) (Finset.mem_erase.mpr ⟨h43, hz₃⟩) hP12 hP13 hP23
        (Finset.mem_erase.mpr ⟨hw4, hw⟩) with h | h | h
      · left; exact map_eq_zero_of_mem_span_pair φ1 hz4_r.2.1 hz1_r.2.1 h
      · right; left; exact map_eq_zero_of_mem_span_pair φ0 hz4_r.1 hz2_r.1 h
      · right; right
        exact map_eq_zero_of_mem_span_pair φ01 (by rw [hφ01, hz4_r.1, hz4_r.2.1]; ring)
          (by rw [hφ01, hz3_r.1, hz3_r.2.1]; ring) h
  · -- `hS1_sub`
    intro w w' hw hw' hw1 hw0 hw2 hw'1 hw'0 hw'2
    by_contra hne
    have hdet := h_z2_3 hw hw' hw0 hw2 hw'0 hw'2
    apply hZ_ns w hw w' hw' hne (B.repr w' 0 / B.repr w 0)
    have h1 : w' = B.repr w' 0 • B 0 + B.repr w' 2 • B 2 := by conv_lhs => rw [hcoord w']; rw [hw'1, zero_smul, add_zero]
    have h2 : w = B.repr w 0 • B 0 + B.repr w 2 • B 2 := by conv_lhs => rw [hcoord w]; rw [hw1, zero_smul, add_zero]
    calc w' = B.repr w' 0 • B 0 + B.repr w' 2 • B 2 := h1
      _ = (B.repr w' 0 / B.repr w 0) • (B.repr w 0 • B 0 + B.repr w 2 • B 2) := by
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hw0]; congr 2; field_simp [hw0]; linarith
      _ = (B.repr w' 0 / B.repr w 0) • w := by rw [← h2]
  · -- `hS2_sub`
    intro w w' hw hw' hw0 hw1 hw2 hw'0 hw'1 hw'2
    by_contra hne
    have hdet := h_z1_3 hw hw' hw1 hw2 hw'1 hw'2
    apply hZ_ns w hw w' hw' hne (B.repr w' 1 / B.repr w 1)
    have h1 : w' = B.repr w' 1 • B 1 + B.repr w' 2 • B 2 := by conv_lhs => rw [hcoord w']; rw [hw'0, zero_smul, zero_add]
    have h2 : w = B.repr w 1 • B 1 + B.repr w 2 • B 2 := by conv_lhs => rw [hcoord w]; rw [hw0, zero_smul, zero_add]
    calc w' = B.repr w' 1 • B 1 + B.repr w' 2 • B 2 := h1
      _ = (B.repr w' 1 / B.repr w 1) • (B.repr w 1 • B 1 + B.repr w 2 • B 2) := by
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hw1]; congr 2; field_simp [hw1]; linarith
      _ = (B.repr w' 1 / B.repr w 1) • w := by rw [← h2]
  · -- `hS3_sub`
    intro w w' hw hw' hw01 hw0 hw2 hw'01 hw'0 hw'2
    by_contra hne
    have hdet := h_z2_3 hw hw' hw0 hw2 hw'0 hw'2
    apply hZ_ns w hw w' hw' hne (B.repr w' 0 / B.repr w 0)
    have h1 : w' = B.repr w' 0 • B 0 + (-B.repr w' 0) • B 1 + B.repr w' 2 • B 2 := by
      conv_lhs => rw [hcoord w']; rw [show B.repr w' 1 = -B.repr w' 0 by linarith]
    have h2 : w = B.repr w 0 • B 0 + (-B.repr w 0) • B 1 + B.repr w 2 • B 2 := by
      conv_lhs => rw [hcoord w]; rw [show B.repr w 1 = -B.repr w 0 by linarith]
    calc w' = B.repr w' 0 • B 0 + (-B.repr w' 0) • B 1 + B.repr w' 2 • B 2 := h1
      _ = (B.repr w' 0 / B.repr w 0) • (B.repr w 0 • B 0 + (-B.repr w 0) • B 1 + B.repr w 2 • B 2) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hw0]
        congr 1
        · congr 1; congr 1; field_simp [hw0]
        · congr 1; field_simp [hw0]; linarith
      _ = (B.repr w' 0 / B.repr w 0) • w := by rw [← h2]
  · -- `hpair12`
    intro w₁ w₂ hw₁ hw₂ h1_1 h1_0 h1_2 h2_0 h2_1 h2_2
    have hw₁_3 : w₁ ∈ Z.erase z₃ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at h1_2; exact h1_2 hz3_r.2.2, hw₁⟩
    have hw₂_3 : w₂ ∈ Z.erase z₃ := Finset.mem_erase.mpr ⟨fun h => by rw [h] at h2_2; exact h2_2 hz3_r.2.2, hw₂⟩
    let φw : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (B.repr w₁ 2) • φ01 - (B.repr w₁ 0) • φ2
    have hP12 : Submodule.span ℝ ({z₃, z₁} : Set _) ≠ Submodule.span ℝ ({z₃, z₄} : Set _) := fun heq => by
      have hm : z₄ ∈ Submodule.span ℝ ({z₃, z₁} : Set _) :=
        heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have := map_eq_zero_of_mem_span_pair φ2 hz3_r.2.2 hz1_r.2.2 hm
      rw [hφ2, hz4_r.2.2] at this; linarith
    have hP13 : Submodule.span ℝ ({z₃, z₁} : Set _) ≠ Submodule.span ℝ ({z₃, w₁} : Set _) := fun heq =>
      h1_2 (map_eq_zero_of_mem_span_pair φ2 hz3_r.2.2 hz1_r.2.2
        (heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hP23 : Submodule.span ℝ ({z₃, z₄} : Set _) ≠ Submodule.span ℝ ({z₃, w₁} : Set _) := fun heq => by
      have hm : w₁ ∈ Submodule.span ℝ ({z₃, z₄} : Set _) :=
        heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have h0 := map_eq_zero_of_mem_span_pair φ01 (by rw [hφ01, hz3_r.1, hz3_r.2.1]; ring)
        (by rw [hφ01, hz4_r.1, hz4_r.2.1]; ring) hm
      rw [hφ01, h1_1, add_zero] at h0; exact h1_0 h0
    rcases three_planes_cover_of_3line h3line hz₃ (Finset.mem_erase.mpr ⟨h13, hz₁⟩)
      (Finset.mem_erase.mpr ⟨h43.symm, hz₄⟩) hw₁_3 hP12 hP13 hP23 hw₂_3 with h | h | h
    · exact (h2_2 (map_eq_zero_of_mem_span_pair φ2 hz3_r.2.2 hz1_r.2.2 h)).elim
    · exfalso
      have h0 := map_eq_zero_of_mem_span_pair φ01 (by rw [hφ01, hz3_r.1, hz3_r.2.1]; ring)
        (by rw [hφ01, hz4_r.1, hz4_r.2.1]; ring) h
      rw [hφ01, h2_0, zero_add] at h0; exact h2_1 h0
    · have h0 := map_eq_zero_of_mem_span_pair φw
        (by simp [φw, hφ01, hφ2, hz3_r.1, hz3_r.2.1, hz3_r.2.2])
        (by simp [φw, hφ01, hφ2, h1_1]; ring) h
      simp only [φw, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hφ01, hφ2, h2_0, zero_add] at h0
      rw [div_eq_div_iff h1_0 h2_1]; linarith
  · -- `hpair13`
    intro w₁ w₃ hw₁ hw₃ _ h1_0 h1_2 _ h3_0 h3_2
    have hdet := h_z2_3 hw₁ hw₃ h1_0 h1_2 h3_0 h3_2
    rw [div_eq_div_iff h1_0 h3_0]; linarith
  · -- `hpair23`
    intro w₂ w₃ hw₂ hw₃ _ h2_1 h2_2 h3_01 h3_0 h3_2
    have h3_1 : B.repr w₃ 1 ≠ 0 := fun h => h3_0 (by linarith)
    have hdet := h_z1_3 hw₂ hw₃ h2_1 h2_2 h3_1 h3_2
    rw [div_eq_div_iff h2_1 h3_1]; linarith

/-- Coplanar branch of the 3-Line Condition classification: yields an `A₃` unimodular rescaling. -/
lemma unimodular_of_three_line_coplanar
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_nz : ∀ z ∈ Z, z ≠ 0)
    (hZ_ns : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ c : ℝ, z₂ ≠ c • z₁)
    (h3line : ∀ z ∈ Z, ((Z.erase z).image (fun w =>
      Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))))).card ≤ 3)
    {z₁ z₂ z₃ z₄ : EuclideanSpace ℝ (Fin 3)}
    (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz₃ : z₃ ∈ Z) (hz₄ : z₄ ∈ Z)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hz₃_mem : z₃ ∈ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (hz₄_nmem : z₄ ∉ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (t : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ z ∈ Z, 0 < t z ∧ (z = t z • e z ∨ z = -(t z • e z))) ∧
      (∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
        (∃ w₁ ∈ Z, ∃ w₂ ∈ Z, w₁ ≠ w₂ ∧ ⟪u, w₁⟫ = 0 ∧ ⟪u, w₂⟫ = 0 ∧ ∀ c : ℝ, w₂ ≠ c • w₁) →
        ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ Z,
          ⟪lam • u, e z⟫ = -1 ∨ ⟪lam • u, e z⟫ = 0 ∨ ⟪lam • u, e z⟫ = 1) := by
  classical
  have hli12 := li_pair_of_not_smul (hZ_nz z₁ hz₁) (hZ_ns z₁ hz₁ z₂ hz₂ h12)
  obtain ⟨α, β, hz₃_comb⟩ := Submodule.mem_span_pair.mp hz₃_mem
  have hα : α ≠ 0 := fun h0 => by
    rw [h0, zero_smul, zero_add] at hz₃_comb
    exact hZ_ns z₂ hz₂ z₃ hz₃ h23 β hz₃_comb.symm
  have hβ : β ≠ 0 := fun h0 => by
    rw [h0, zero_smul, add_zero] at hz₃_comb
    exact hZ_ns z₁ hz₁ z₃ hz₃ h13 α hz₃_comb.symm
  let b₁ := α • z₁
  let b₂ := (-β) • z₂
  let b₃ := z₄
  have hb₃_eq : z₃ = b₁ - b₂ := by dsimp only [b₁, b₂]; rw [neg_smul, sub_neg_eq_add]; exact hz₃_comb.symm
  have hb_li : LinearIndependent ℝ ![b₁, b₂, b₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : (g 0 * α) • z₁ + (g 1 * -β) • z₂ + g 2 • z₄ = 0 := by
      simpa [Fin.sum_univ_three, b₁, b₂, b₃, smul_smul, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have hz₄_in : z₄ ∈ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
        have : z₄ = (-(g 0 * α / g 2)) • z₁ + (-(g 1 * -β / g 2)) • z₂ := by
          have h' : g 2 • z₄ = -((g 0 * α) • z₁ + (g 1 * -β) • z₂) := eq_neg_of_add_eq_zero_right hsum
          calc z₄ = (g 2)⁻¹ • (g 2 • z₄) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
            _ = (g 2)⁻¹ • (-((g 0 * α) • z₁ + (g 1 * -β) • z₂)) := by rw [h']
            _ = (-(g 0 * α / g 2)) • z₁ + (-(g 1 * -β / g 2)) • z₂ := by
              rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, ← neg_smul, ← neg_smul]
              congr 2 <;> ring
        rw [this]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      exact hz₄_nmem hz₄_in
    rw [hg2, zero_smul, add_zero] at hsum
    have hli0 := (Fintype.linearIndependent_iff.mp hli12) ![g 0 * α, g 1 * -β] (by simpa [Fin.sum_univ_two] using hsum)
    intro i; fin_cases i
    · have h0 : g 0 * α = 0 := by simpa using hli0 0
      exact (mul_eq_zero.mp h0).resolve_right hα
    · have h1 : g 1 * -β = 0 := by simpa [Matrix.cons_val_one] using hli0 1
      exact (mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr hβ)
    · exact hg2
  have hb_span : Submodule.span ℝ (Set.range ![b₁, b₂, b₃]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  let B := Module.Basis.mk hb_li hb_span.ge
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 3),
      w = B.repr w 0 • b₁ + B.repr w 1 • b₂ + B.repr w 2 • b₃ := fun w => by
    have hsum := (B.sum_repr w).symm
    rw [Fin.sum_univ_three] at hsum
    simpa [B] using hsum
  obtain ⟨hZ_in_3planes, hS1_sub, hS2_sub, hS3_sub, hpair12, hpair13, hpair23⟩ :=
    three_line_coplanar_ribs hZ_ns h3line hz₁ hz₂ hz₃ hz₄ h12 h13 hz₃_mem hz₄_nmem hα hβ hb₃_eq B
      (by simp [B, b₁]) (by simp [B, b₂]) (by simp [B, b₃])
  by_cases h3_ex : ∃ w₃ ∈ Z, B.repr w₃ 0 + B.repr w₃ 1 = 0 ∧ B.repr w₃ 0 ≠ 0 ∧ B.repr w₃ 2 ≠ 0
  · obtain ⟨w₃, hw₃, h3_01, h3_0, h3_2⟩ := h3_ex
    by_cases h2_ex : ∃ w₂ ∈ Z, B.repr w₂ 0 = 0 ∧ B.repr w₂ 1 ≠ 0 ∧ B.repr w₂ 2 ≠ 0
    · obtain ⟨w₂, hw₂, h2_0, h2_1, h2_2⟩ := h2_ex
      have h1_empty : ∀ w₁ ∈ Z, B.repr w₁ 1 = 0 → B.repr w₁ 0 ≠ 0 → B.repr w₁ 2 = 0 := by
        intro w₁ hw₁ h1_1 h1_0
        by_contra h1_2
        have e1 := hpair12 w₁ w₂ hw₁ hw₂ h1_1 h1_0 h1_2 h2_0 h2_1 h2_2
        have e2 := hpair13 w₁ w₃ hw₁ hw₃ h1_1 h1_0 h1_2 h3_01 h3_0 h3_2
        have e3 := hpair23 w₂ w₃ hw₂ hw₃ h2_0 h2_1 h2_2 h3_01 h3_0 h3_2
        have h3_1_eq : B.repr w₃ 1 = -B.repr w₃ 0 := by linarith
        have heq_neg : B.repr w₃ 2 / B.repr w₃ 0 = -(B.repr w₃ 2 / B.repr w₃ 0) := by
          calc B.repr w₃ 2 / B.repr w₃ 0 = B.repr w₁ 2 / B.repr w₁ 0 := e2.symm
            _ = B.repr w₂ 2 / B.repr w₂ 1 := e1
            _ = B.repr w₃ 2 / B.repr w₃ 1 := e3
            _ = B.repr w₃ 2 / (-B.repr w₃ 0) := by rw [h3_1_eq]
            _ = -(B.repr w₃ 2 / B.repr w₃ 0) := div_neg (B.repr w₃ 2)
        have hdiv0 : B.repr w₃ 2 / B.repr w₃ 0 = 0 := by linarith
        exact h3_2 ((div_eq_zero_iff.mp hdiv0).resolve_right h3_0)
      let ρ := B.repr w₂ 2 / B.repr w₂ 1
      have hρ : ρ ≠ 0 := div_ne_zero h2_2 h2_1
      have hρ3 : B.repr w₃ 2 / B.repr w₃ 1 = ρ := (hpair23 w₂ w₃ hw₂ hw₃ h2_0 h2_1 h2_2 h3_01 h3_0 h3_2).symm
      let b₁' := b₂
      let b₂' := b₂ - b₁
      let b₃' := (-ρ) • b₃
      have hb'_li : LinearIndependent ℝ ![b₁', b₂', b₃'] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum : (-g 1) • b₁ + (g 0 + g 1) • b₂ + (g 2 * -ρ) • b₃ = 0 := by
          have hg' : g 0 • b₂ + g 1 • (b₂ - b₁) + g 2 • ((-ρ) • b₃) = 0 := by
            simpa [Fin.sum_univ_three, b₁', b₂', b₃', add_assoc] using hg
          rw [← hg']; module
        have hli0 := (Fintype.linearIndependent_iff.mp hb_li) ![-g 1, g 0 + g 1, g 2 * -ρ]
          (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
        have h0 : -g 1 = 0 := by simpa using hli0 0
        have h1 : g 0 + g 1 = 0 := by simpa [Matrix.cons_val_one] using hli0 1
        have h2 : g 2 * -ρ = 0 := by simpa [Matrix.cons_val_two] using hli0 2
        intro i; fin_cases i
        · change g 0 = 0; linarith
        · change g 1 = 0; linarith
        · change g 2 = 0; exact (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hρ)
      refine unimodular_of_A3_subset b₁' b₂' b₃' hb'_li fun w hw => ?_
      rcases hZ_in_3planes w hw with h1 | h0 | h01
      · by_cases hw0 : B.repr w 0 = 0
        · have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, hw0, h1, h2]; simp)
          refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
          conv_lhs => rw [hcoord w]
          rw [hw0, h1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
          congr 1; field_simp [hρ]
        · have hw2 : B.repr w 2 = 0 := h1_empty w hw h1 hw0
          refine ⟨b₁' - b₂', B.repr w 0, by simp, hw0, ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h1, hw2]; dsimp only [b₁', b₂']; simp only [zero_smul, add_zero, sub_sub_cancel]
      · by_cases hw1 : B.repr w 1 = 0
        · have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, h0, hw1, h2]; simp)
          refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h0, hw1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
          congr 1; field_simp [hρ]
        · by_cases hw2 : B.repr w 2 = 0
          · refine ⟨b₁', B.repr w 1, by simp, hw1, ?_⟩
            conv_lhs => rw [hcoord w]
            rw [h0, hw2]; dsimp only [b₁']; simp only [zero_smul, zero_add, add_zero]
          · have heq := hS2_sub w w₂ hw hw₂ h0 hw1 hw2 h2_0 h2_1 h2_2; subst heq
            refine ⟨b₁' - b₃', B.repr w 1, by simp, hw1, ?_⟩
            have h2eq : B.repr w 2 = B.repr w 1 * ρ := (mul_div_cancel₀ _ h2_1).symm
            conv_lhs => rw [hcoord w]
            rw [h0, h2eq]; dsimp only [b₁', b₃']
            simp only [zero_smul, zero_add]; module
      · by_cases hw0 : B.repr w 0 = 0
        · have hw1 : B.repr w 1 = 0 := by linarith
          have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, hw0, hw1, h2]; simp)
          refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
          conv_lhs => rw [hcoord w]
          rw [hw0, hw1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
          congr 1; field_simp [hρ]
        · by_cases hw2 : B.repr w 2 = 0
          · refine ⟨b₂', -B.repr w 0, by simp, neg_ne_zero.mpr hw0, ?_⟩
            conv_lhs => rw [hcoord w]
            rw [hw2, show B.repr w 1 = -B.repr w 0 by linarith]
            dsimp only [b₂']; simp only [zero_smul, add_zero]; module
          · have heq := hS3_sub w w₃ hw hw₃ h01 hw0 hw2 h3_01 h3_0 h3_2; subst heq
            have hw1 : B.repr w 1 ≠ 0 := fun h => h3_0 (by linarith)
            refine ⟨b₂' - b₃', B.repr w 1, by simp, hw1, ?_⟩
            conv_lhs => rw [hcoord w]
            rw [show B.repr w 0 = -B.repr w 1 by linarith]
            dsimp only [b₂', b₃']
            rw [show B.repr w 2 = B.repr w 1 * ρ by rw [← hρ3]; exact (mul_div_cancel₀ _ hw1).symm]
            module
    · push Not at h2_ex
      let ρ := B.repr w₃ 2 / B.repr w₃ 0
      have hρ : ρ ≠ 0 := div_ne_zero h3_2 h3_0
      let b₁' := b₁
      let b₂' := b₁ - b₂
      let b₃' := (-ρ) • b₃
      have hb'_li : LinearIndependent ℝ ![b₁', b₂', b₃'] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum : (g 0 + g 1) • b₁ + (-g 1) • b₂ + (g 2 * -ρ) • b₃ = 0 := by
          have hg' : g 0 • b₁ + g 1 • (b₁ - b₂) + g 2 • ((-ρ) • b₃) = 0 := by
            simpa [Fin.sum_univ_three, b₁', b₂', b₃', add_assoc] using hg
          rw [← hg']; module
        have hli0 := (Fintype.linearIndependent_iff.mp hb_li) ![g 0 + g 1, -g 1, g 2 * -ρ]
          (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
        have h0 : g 0 + g 1 = 0 := by simpa using hli0 0
        have h1 : -g 1 = 0 := by simpa [Matrix.cons_val_one] using hli0 1
        have h2 : g 2 * -ρ = 0 := by simpa [Matrix.cons_val_two] using hli0 2
        intro i; fin_cases i
        · change g 0 = 0; linarith
        · change g 1 = 0; linarith
        · change g 2 = 0; exact (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hρ)
      refine unimodular_of_A3_subset b₁' b₂' b₃' hb'_li fun w hw => ?_
      rcases hZ_in_3planes w hw with h1 | h0 | h01
      · by_cases hw0 : B.repr w 0 = 0
        · have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, hw0, h1, h2]; simp)
          refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
          conv_lhs => rw [hcoord w]
          rw [hw0, h1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
          congr 1; field_simp [hρ]
        · by_cases hw2 : B.repr w 2 = 0
          · refine ⟨b₁', B.repr w 0, by simp, hw0, ?_⟩
            conv_lhs => rw [hcoord w]
            rw [h1, hw2]; dsimp only [b₁']; simp only [zero_smul, add_zero]
          · have hρ1 : B.repr w 2 / B.repr w 0 = ρ := hpair13 w w₃ hw hw₃ h1 hw0 hw2 h3_01 h3_0 h3_2
            refine ⟨b₁' - b₃', B.repr w 0, by simp, hw0, ?_⟩
            conv_lhs => rw [hcoord w]
            rw [h1]; dsimp only [b₁', b₃']
            rw [show B.repr w 2 = B.repr w 0 * ρ by rw [← hρ1]; exact (mul_div_cancel₀ _ hw0).symm]
            simp only [zero_smul, add_zero]; module
      · by_cases hw1 : B.repr w 1 = 0
        · have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, h0, hw1, h2]; simp)
          refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h0, hw1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
          congr 1; field_simp [hρ]
        · have hw2 : B.repr w 2 = 0 := h2_ex w hw h0 hw1
          refine ⟨b₁' - b₂', B.repr w 1, by simp, hw1, ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h0, hw2]; dsimp only [b₁', b₂']; simp only [zero_smul, zero_add, add_zero, sub_sub_cancel]
      · by_cases hw0 : B.repr w 0 = 0
        · have hw1 : B.repr w 1 = 0 := by linarith
          have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, hw0, hw1, h2]; simp)
          refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
          conv_lhs => rw [hcoord w]
          rw [hw0, hw1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
          congr 1; field_simp [hρ]
        · by_cases hw2 : B.repr w 2 = 0
          · refine ⟨b₂', B.repr w 0, by simp, hw0, ?_⟩
            conv_lhs => rw [hcoord w]
            rw [hw2, show B.repr w 1 = -B.repr w 0 by linarith]
            dsimp only [b₂']; simp only [zero_smul, add_zero]; module
          · have heq := hS3_sub w w₃ hw hw₃ h01 hw0 hw2 h3_01 h3_0 h3_2; subst heq
            refine ⟨b₂' - b₃', B.repr w 0, by simp, hw0, ?_⟩
            have h2eq : B.repr w 2 = B.repr w 0 * ρ := (mul_div_cancel₀ _ h3_0).symm
            conv_lhs => rw [hcoord w]
            rw [show B.repr w 1 = -B.repr w 0 by linarith, h2eq]
            dsimp only [b₂', b₃']; module
  · push Not at h3_ex
    have hex_ρ : ∃ ρ : ℝ, ρ ≠ 0 ∧
        (∀ w ∈ Z, B.repr w 1 = 0 → B.repr w 0 ≠ 0 → B.repr w 2 ≠ 0 → B.repr w 2 = B.repr w 0 * ρ) ∧
        (∀ w ∈ Z, B.repr w 0 = 0 → B.repr w 1 ≠ 0 → B.repr w 2 ≠ 0 → B.repr w 2 = B.repr w 1 * ρ) := by
      by_cases h1_ex : ∃ w₁ ∈ Z, B.repr w₁ 1 = 0 ∧ B.repr w₁ 0 ≠ 0 ∧ B.repr w₁ 2 ≠ 0
      · obtain ⟨w₁, hw₁, h1_1, h1_0, h1_2⟩ := h1_ex
        refine ⟨B.repr w₁ 2 / B.repr w₁ 0, div_ne_zero h1_2 h1_0, fun w hw h1 h0 h2 => ?_, fun w hw h0 h1 h2 => ?_⟩
        · have heq := hS1_sub w w₁ hw hw₁ h1 h0 h2 h1_1 h1_0 h1_2; subst heq
          exact (mul_div_cancel₀ _ h1_0).symm
        · have he := hpair12 w₁ w hw₁ hw h1_1 h1_0 h1_2 h0 h1 h2
          rw [he]; exact (mul_div_cancel₀ _ h1).symm
      · push Not at h1_ex
        by_cases h2_ex : ∃ w₂ ∈ Z, B.repr w₂ 0 = 0 ∧ B.repr w₂ 1 ≠ 0 ∧ B.repr w₂ 2 ≠ 0
        · obtain ⟨w₂, hw₂, h2_0, h2_1, h2_2⟩ := h2_ex
          refine ⟨B.repr w₂ 2 / B.repr w₂ 1, div_ne_zero h2_2 h2_1,
            fun w hw h1 h0 h2 => (h2 (h1_ex w hw h1 h0)).elim, fun w hw h0 h1 h2 => ?_⟩
          have heq := hS2_sub w w₂ hw hw₂ h0 h1 h2 h2_0 h2_1 h2_2; subst heq
          exact (mul_div_cancel₀ _ h2_1).symm
        · push Not at h2_ex
          exact ⟨1, one_ne_zero, fun w hw h1 h0 h2 => (h2 (h1_ex w hw h1 h0)).elim,
            fun w hw h0 h1 h2 => (h2 (h2_ex w hw h0 h1)).elim⟩
    obtain ⟨ρ, hρ, hρ1, hρ2⟩ := hex_ρ
    let b₃' := (-ρ) • b₃
    have hb'_li : LinearIndependent ℝ ![b₁, b₂, b₃'] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • b₁ + g 1 • b₂ + (g 2 * -ρ) • b₃ = 0 := by
        simpa [Fin.sum_univ_three, b₃', smul_smul, add_assoc] using hg
      have hli0 := (Fintype.linearIndependent_iff.mp hb_li) ![g 0, g 1, g 2 * -ρ]
        (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
      intro i; fin_cases i
      · exact hli0 0
      · have h1 := hli0 1; simpa [Matrix.cons_val_one] using h1
      · have h2 : g 2 * -ρ = 0 := by simpa [Matrix.cons_val_two] using hli0 2
        exact (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hρ)
    refine unimodular_of_A3_subset b₁ b₂ b₃' hb'_li fun w hw => ?_
    rcases hZ_in_3planes w hw with h1 | h0 | h01
    · by_cases hw0 : B.repr w 0 = 0
      · have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, hw0, h1, h2]; simp)
        refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
        conv_lhs => rw [hcoord w]
        rw [hw0, h1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
        congr 1; field_simp [hρ]
      · by_cases hw2 : B.repr w 2 = 0
        · refine ⟨b₁, B.repr w 0, by simp, hw0, ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h1, hw2]; simp only [zero_smul, add_zero]
        · refine ⟨b₁ - b₃', B.repr w 0, by simp, hw0, ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h1, hρ1 w hw h1 hw0 hw2]; dsimp only [b₃']; simp only [zero_smul, add_zero]; module
    · by_cases hw1 : B.repr w 1 = 0
      · have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, h0, hw1, h2]; simp)
        refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
        conv_lhs => rw [hcoord w]
        rw [h0, hw1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
        congr 1; field_simp [hρ]
      · by_cases hw2 : B.repr w 2 = 0
        · refine ⟨b₂, B.repr w 1, by simp, hw1, ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h0, hw2]; simp only [zero_smul, zero_add, add_zero]
        · refine ⟨b₂ - b₃', B.repr w 1, by simp, hw1, ?_⟩
          conv_lhs => rw [hcoord w]
          rw [h0, hρ2 w hw h0 hw1 hw2]; dsimp only [b₃']; simp only [zero_smul, zero_add]; module
    · by_cases hw0 : B.repr w 0 = 0
      · have hw1 : B.repr w 1 = 0 := by linarith
        have hw2 : B.repr w 2 ≠ 0 := fun h2 => hZ_nz w hw (by rw [hcoord w, hw0, hw1, h2]; simp)
        refine ⟨b₃', -(B.repr w 2 / ρ), by simp, neg_ne_zero.mpr (div_ne_zero hw2 hρ), ?_⟩
        conv_lhs => rw [hcoord w]
        rw [hw0, hw1]; simp only [zero_smul, zero_add]; dsimp only [b₃']; rw [smul_smul]
        congr 1; field_simp [hρ]
      · have hw2 : B.repr w 2 = 0 := h3_ex w hw h01 hw0
        refine ⟨b₁ - b₂, B.repr w 0, by simp, hw0, ?_⟩
        conv_lhs => rw [hcoord w]
        rw [hw2, show B.repr w 1 = -B.repr w 0 by linarith]; simp only [zero_smul, add_zero]; module

/-- Core classification: any finite set `Z ⊆ ℝ³` of nonzero pairwise non-collinear vectors spanning
`ℝ³` and satisfying the 3-Line Condition admits a unimodular rescaling `(e, t)`. -/
theorem unimodular_of_three_line_condition
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_nz : ∀ z ∈ Z, z ≠ 0)
    (hZ_ns : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ c : ℝ, z₂ ≠ c • z₁)
    (hZ_span : Submodule.span ℝ (Z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤)
    (h3line : ∀ z ∈ Z, ((Z.erase z).image (fun w =>
      Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))))).card ≤ 3) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (t : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ z ∈ Z, 0 < t z ∧ (z = t z • e z ∨ z = -(t z • e z))) ∧
      (∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
        (∃ z₁ ∈ Z, ∃ z₂ ∈ Z, z₁ ≠ z₂ ∧ ⟪u, z₁⟫ = 0 ∧ ⟪u, z₂⟫ = 0 ∧ ∀ c : ℝ, z₂ ≠ c • z₁) →
        ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ Z,
          ⟪lam • u, e z⟫ = -1 ∨ ⟪lam • u, e z⟫ = 0 ∨ ⟪lam • u, e z⟫ = 1) := by
  classical
  by_cases hcopl : ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, ∃ z₃ ∈ Z,
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      z₃ ∈ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3)))
  · obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h13, h23, hz₃_mem⟩ := hcopl
    have hex_z₄ : ∃ z₄ ∈ Z, z₄ ∉ Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
      by_contra hall; push Not at hall
      have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
          Submodule.span ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
        hZ_span ▸ Submodule.span_le.mpr fun w hw => hall w (Finset.mem_coe.mp hw)
      have hfr_top := Submodule.finrank_mono htop
      have hli12 := li_pair_of_not_smul (hZ_nz z₁ hz₁) (hZ_ns z₁ hz₁ z₂ hz₂ h12)
      have hrg : Set.range ![z₁, z₂] = ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
        ext w; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
      rw [finrank_top, finrank_euclideanSpace_fin, ← hrg, finrank_span_eq_card hli12, Fintype.card_fin] at hfr_top
      omega
    obtain ⟨z₄, hz₄, hz₄_nmem⟩ := hex_z₄
    exact unimodular_of_three_line_coplanar hZ_nz hZ_ns h3line hz₁ hz₂ hz₃ hz₄ h12 h13 h23 hz₃_mem hz₄_nmem
  · push Not at hcopl
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℝ (Z : Set (EuclideanSpace ℝ (Fin 3)))
    have hs_fin : s.Finite := Z.finite_toSet.subset hs_sub
    let _ : Fintype s := hs_fin.fintype
    let b0 : Module.Basis s ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hZ_span])
    have hcard_s : Fintype.card s = 3 := by
      rw [← Module.finrank_eq_card_basis b0, finrank_euclideanSpace_fin]
    let e_idx : Fin 3 ≃ s := (Fintype.equivOfCardEq hcard_s).symm
    let z₁ : EuclideanSpace ℝ (Fin 3) := (e_idx 0).1
    let z₂ : EuclideanSpace ℝ (Fin 3) := (e_idx 1).1
    let z₃ : EuclideanSpace ℝ (Fin 3) := (e_idx 2).1
    have hz₁ : z₁ ∈ Z := Finset.mem_coe.mp (hs_sub (e_idx 0).2)
    have hz₂ : z₂ ∈ Z := Finset.mem_coe.mp (hs_sub (e_idx 1).2)
    have hz₃ : z₃ ∈ Z := Finset.mem_coe.mp (hs_sub (e_idx 2).2)
    have hli : LinearIndependent ℝ ![z₁, z₂, z₃] := by
      have h1 : (fun i : Fin 3 => (e_idx i).1) = ![z₁, z₂, z₃] := by ext i j; fin_cases i <;> rfl
      rw [← h1]; exact hs_ind.comp e_idx e_idx.injective
    have hinj : Set.InjOn (fun w => Submodule.span ℝ ({z₁, w} : Set (EuclideanSpace ℝ (Fin 3)))) (Z.erase z₁ : Set _) := by
      intro w hw w' hw' heq; by_contra hne
      dsimp only at heq
      exact hcopl z₁ hz₁ w (Finset.mem_erase.mp hw).2 w' (Finset.mem_erase.mp hw').2
        (Finset.mem_erase.mp hw).1.symm (Finset.mem_erase.mp hw').1.symm hne
        (heq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hcard_le : (Z.erase z₁).card ≤ 3 := by
      rw [← Finset.card_image_of_injOn hinj]; exact h3line z₁ hz₁
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun h => by
      have := (Fintype.linearIndependent_iff.mp hli) ![1, -1, 0] (by simp [Fin.sum_univ_three, h])
      have h0 := this 0; simp at h0
    have hz₁_ne_z₃ : z₁ ≠ z₃ := fun h => by
      have := (Fintype.linearIndependent_iff.mp hli) ![1, 0, -1] (by simp [Fin.sum_univ_three, h])
      have h0 := this 0; simp at h0
    have hz₂_ne_z₃ : z₂ ≠ z₃ := fun h => by
      have := (Fintype.linearIndependent_iff.mp hli) ![0, 1, -1] (by simp [Fin.sum_univ_three, h])
      have h1 := this 1; simp at h1
    have hsub3 : ({z₁, z₂, z₃} : Finset (EuclideanSpace ℝ (Fin 3))) ⊆ Z := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard_Z : Z.card ≤ 4 := by have := Finset.card_erase_add_one hz₁; omega
    have hcard3 : ({z₁, z₂, z₃} : Finset (EuclideanSpace ℝ (Fin 3))).card = 3 := by
      simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        hz₁_ne_z₂, hz₁_ne_z₃, hz₂_ne_z₃, or_self, not_false_eq_true, Finset.card_singleton]
    by_cases h3 : Z.card = 3
    · have hZ_eq : Z = {z₁, z₂, z₃} := (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
      refine unimodular_of_A3_subset z₁ z₂ z₃ hli fun w hw => ?_
      rw [hZ_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨z₁, 1, by simp, one_ne_zero, (one_smul _ _).symm⟩
      · exact ⟨z₂, 1, by simp, one_ne_zero, (one_smul _ _).symm⟩
      · exact ⟨z₃, 1, by simp, one_ne_zero, (one_smul _ _).symm⟩
    · have hcard_Z4 : Z.card = 4 := by have := Finset.card_le_card hsub3; omega
      have hdiff_ne : (Z \ {z₁, z₂, z₃}).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub; have := Finset.card_le_card hsub; omega
      obtain ⟨z₄, hz₄_sdiff⟩ := hdiff_ne
      have hz₄ : z₄ ∈ Z := (Finset.mem_sdiff.mp hz₄_sdiff).1
      have hz₄_n3 : z₄ ∉ ({z₁, z₂, z₃} : Finset (EuclideanSpace ℝ (Fin 3))) := (Finset.mem_sdiff.mp hz₄_sdiff).2
      have hZ_eq : Z = {z₁, z₂, z₃, z₄} := by
        have hsub4 : ({z₁, z₂, z₃, z₄} : Finset (EuclideanSpace ℝ (Fin 3))) ⊆ Z := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({z₁, z₂, z₃, z₄} : Finset (EuclideanSpace ℝ (Fin 3))).card = 4 := by
          have : ({z₁, z₂, z₃, z₄} : Finset _) = insert z₄ {z₁, z₂, z₃} := by
            ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [this, Finset.card_insert_of_notMem hz₄_n3, hcard3]
        exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
      refine unimodular_of_four_general z₁ z₂ z₃ z₄ hZ_eq hli fun a₁ a₂ a₃ heq => ?_
      have h41 : z₄ ≠ z₁ := fun h => hz₄_n3 (by simp [h])
      have h42 : z₄ ≠ z₂ := fun h => hz₄_n3 (by simp [h])
      have h43 : z₄ ≠ z₃ := fun h => hz₄_n3 (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · intro h0; rw [h0, zero_smul, zero_add] at heq
        exact hcopl z₂ hz₂ z₃ hz₃ z₄ hz₄ hz₂_ne_z₃ h42.symm h43.symm
          (heq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      · intro h0; rw [h0, zero_smul, add_zero] at heq
        exact hcopl z₁ hz₁ z₃ hz₃ z₄ hz₄ hz₁_ne_z₃ h41.symm h43.symm
          (heq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      · intro h0; rw [h0, zero_smul, add_zero] at heq
        exact hcopl z₁ hz₁ z₂ hz₂ z₄ hz₄ hz₁_ne_z₂ h41.symm h42.symm
          (heq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

/-- Given a 3D zonotope-like facet presentation with zone vectors `Z` satisfying the 3-Line Condition,
construct a symmetric strictly positive definite dual Voronoi operator `Ginv`! -/
theorem dual_metric_of_zonotope_three_line
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_nz : ∀ z ∈ Z, z ≠ 0)
    (hZ_ns : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ c : ℝ, z₂ ≠ c • z₁)
    (hZ_span : Submodule.span ℝ (Z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤)
    (h3line : ∀ z ∈ Z, ((Z.erase z).image (fun w =>
      Submodule.span ℝ ({z, w} : Set (EuclideanSpace ℝ (Fin 3))))).card ≤ 3)
    (hu_nz : ∀ u ∈ facetNormals S, u ≠ 0)
    (hu_orth : ∀ u ∈ facetNormals S,
      ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, z₁ ≠ z₂ ∧ ⟪u, z₁⟫ = 0 ∧ ⟪u, z₂⟫ = 0)
    (hv_zono : ∀ u ∈ facetNormals S,
      v u = (2 : ℝ) • ∑ z ∈ Z, (if 0 < ⟪u, z⟫ then (1 : ℝ) else if ⟪u, z⟫ < 0 then -1 else 0) • z) :
    ∃ Ginv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      Ginv.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < ⟪x, Ginv x⟫) ∧
      (∀ u ∈ facetNormals S, ∃ β : ℝ, 0 < β ∧ Ginv u = β • v u) := by
  classical
  obtain ⟨e, t, het, hunimod⟩ := unimodular_of_three_line_condition hZ_nz hZ_ns hZ_span h3line
  let Ginv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => ∑ z ∈ Z, (t z * ⟪e z, x⟫) • e z
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun r x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [RingHom.id_apply, inner_smul_right, smul_smul]; congr 1; ring }
  refine ⟨Ginv, ?_, ?_, ?_⟩
  · intro x y
    change ⟪∑ z ∈ Z, (t z * ⟪e z, x⟫) • e z, y⟫ = ⟪x, ∑ z ∈ Z, (t z * ⟪e z, y⟫) • e z⟫
    rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm x (e z)]; ring
  · intro x hx
    change 0 < ⟪x, ∑ z ∈ Z, (t z * ⟪e z, x⟫) • e z⟫
    rw [inner_sum]
    have hterm : ∀ z ∈ Z, ⟪x, (t z * ⟪e z, x⟫) • e z⟫ = t z * ⟪e z, x⟫ ^ 2 := fun z _ => by
      rw [inner_smul_right, real_inner_comm x (e z)]; ring
    rw [Finset.sum_congr rfl hterm]
    have hnn : ∀ z ∈ Z, 0 ≤ t z * ⟪e z, x⟫ ^ 2 := fun z hz =>
      mul_nonneg (het z hz).1.le (sq_nonneg _)
    have hex_pos : ∃ z ∈ Z, 0 < t z * ⟪e z, x⟫ ^ 2 := by
      by_contra hall; push Not at hall
      have hall0 : ∀ z ∈ Z, ⟪e z, x⟫ = 0 := fun z hz => by
        have h0 : t z * ⟪e z, x⟫ ^ 2 = 0 := le_antisymm (hall z hz) (hnn z hz)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (het z hz).1.ne')
      have hallZ0 : ∀ z ∈ Z, ⟪z, x⟫ = 0 := fun z hz => by
        rcases (het z hz).2 with heq | heq
        · rw [heq, inner_smul_left, conj_trivial, hall0 z hz, mul_zero]
        · rw [heq, inner_neg_left, inner_smul_left, conj_trivial, hall0 z hz, mul_zero, neg_zero]
      have horth : ∀ y : EuclideanSpace ℝ (Fin 3), ⟪y, x⟫ = 0 := by
        intro y
        have hy : y ∈ Submodule.span ℝ (Z : Set (EuclideanSpace ℝ (Fin 3))) := hZ_span ▸ Submodule.mem_top
        refine Submodule.span_induction (fun z hz => hallZ0 z (Finset.mem_coe.mp hz))
          (inner_zero_left x)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha => by rw [inner_smul_left, conj_trivial, ha, mul_zero]) hy
      exact hx (inner_self_eq_zero.mp (horth x))
    obtain ⟨z₀, hz₀, hpos₀⟩ := hex_pos
    exact Finset.sum_pos' hnn ⟨z₀, hz₀, hpos₀⟩
  · intro u hu
    obtain ⟨z₁, hz₁, z₂, hz₂, h12, ho1, ho2⟩ := hu_orth u hu
    obtain ⟨lam, hlam, hval⟩ := hunimod u (hu_nz u hu) ⟨z₁, hz₁, z₂, hz₂, h12, ho1, ho2, hZ_ns z₁ hz₁ z₂ hz₂ h12⟩
    refine ⟨(2 * lam)⁻¹, inv_pos.mpr (by positivity), ?_⟩
    have hGlam : Ginv (lam • u) = ∑ z ∈ Z, (if 0 < ⟪u, z⟫ then (1 : ℝ) else if ⟪u, z⟫ < 0 then -1 else 0) • z := by
      change ∑ z ∈ Z, (t z * ⟪e z, lam • u⟫) • e z = _
      refine Finset.sum_congr rfl fun z hz => ?_
      have htz := (het z hz).1
      rw [real_inner_comm (lam • u) (e z)]
      rcases (het z hz).2 with heq | heq
      · have hsign : ⟪lam • u, e z⟫ = (lam / t z) * ⟪u, z⟫ := by
          conv_rhs => rhs; rw [heq]
          rw [inner_smul_right, inner_smul_left, conj_trivial]; field_simp [htz.ne']
        rcases hval z hz with hm | h0 | hp
        · have hlt : ⟪u, z⟫ < 0 := by
            have : (lam / t z) * ⟪u, z⟫ = -1 := hsign.symm.trans hm
            nlinarith [div_pos hlam htz]
          rw [hm, if_neg hlt.not_gt, if_pos hlt]; conv_rhs => rw [heq]
          rw [neg_one_smul, mul_neg_one, neg_smul]
        · have hzero : ⟪u, z⟫ = 0 := by
            have : (lam / t z) * ⟪u, z⟫ = 0 := hsign.symm.trans h0
            exact (mul_eq_zero.mp this).resolve_left (div_ne_zero hlam.ne' htz.ne')
          rw [h0, hzero, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]; simp
        · have hgt : 0 < ⟪u, z⟫ := by
            have : (lam / t z) * ⟪u, z⟫ = 1 := hsign.symm.trans hp
            nlinarith [div_pos hlam htz]
          rw [hp, if_pos hgt]; conv_rhs => rw [heq]
          rw [one_smul, mul_one]
      · have hsign : ⟪lam • u, e z⟫ = -(lam / t z) * ⟪u, z⟫ := by
          conv_rhs => rhs; rw [heq]
          rw [inner_neg_right, inner_smul_right, inner_smul_left, conj_trivial]; field_simp [htz.ne']
        rcases hval z hz with hm | h0 | hp
        · have hgt : 0 < ⟪u, z⟫ := by
            have : -(lam / t z) * ⟪u, z⟫ = -1 := hsign.symm.trans hm
            nlinarith [div_pos hlam htz]
          rw [hm, if_pos hgt]; conv_rhs => rw [heq]
          rw [one_smul, mul_neg_one, neg_smul]
        · have hzero : ⟪u, z⟫ = 0 := by
            have : -(lam / t z) * ⟪u, z⟫ = 0 := hsign.symm.trans h0
            exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (div_ne_zero hlam.ne' htz.ne'))
          rw [h0, hzero, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]; simp
        · have hlt : ⟪u, z⟫ < 0 := by
            have : -(lam / t z) * ⟪u, z⟫ = 1 := hsign.symm.trans hp
            nlinarith [div_pos hlam htz]
          rw [hp, if_neg hlt.not_gt, if_pos hlt]; conv_rhs => rw [heq]
          rw [neg_one_smul, mul_one, neg_neg]
    rw [hv_zono u hu, ← hGlam, map_smul, smul_smul, smul_smul]
    have h1 : (2 * lam)⁻¹ * 2 * lam = 1 := by field_simp [hlam.ne']
    rw [h1, one_smul]

/- ### Part 5A: 3D Cross Product, Hyperplane Avoidance, Ridges, and Belt Cones -/

/-- Explicit 3D cross product in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_eq_sum3 (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]; ring

lemma cross3_apply_0 (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

lemma cross3_apply_1 (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

lemma cross3_apply_2 (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma inner_left_cross3 (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, cross3 a b⟫ = 0 := by
  rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma inner_right_cross3 (a b : EuclideanSpace ℝ (Fin 3)) : ⟪b, cross3 a b⟫ = 0 := by
  rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma cross3_norm_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_sum3, inner_eq_sum3, inner_eq_sum3, inner_eq_sum3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

lemma cross3_ne_zero_of_not_smul {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : a ≠ 0) (hns : ∀ c : ℝ, b ≠ c • a) : cross3 a b ≠ 0 := by
  intro h0
  have hsq : ‖cross3 a b‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [cross3_norm_sq] at hsq
  have ha_sq : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  let c : ℝ := ⟪a, b⟫ / ‖a‖ ^ 2
  have hdiff : ‖b - c • a‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm a b, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    dsimp only [c]
    field_simp [ha_sq.ne']
    linarith
  have hzero : b - c • a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  exact hns c (sub_eq_zero.mp hzero)

lemma orth_eq_smul_cross3 {a b y : EuclideanSpace ℝ (Fin 3)}
    (hc : cross3 a b ≠ 0) (ha : ⟪a, y⟫ = 0) (hb : ⟪b, y⟫ = 0) :
    y = (⟪cross3 a b, y⟫ / ‖cross3 a b‖ ^ 2) • cross3 a b := by
  have hcsq : 0 < ‖cross3 a b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  have hcoord : ∀ i : Fin 3,
      ‖cross3 a b‖ ^ 2 * y i = ⟪cross3 a b, y⟫ * cross3 a b i := by
    have h0' : a 0 * y 0 + a 1 * y 1 + a 2 * y 2 = 0 := by rw [← inner_eq_sum3]; exact ha
    have h1' : b 0 * y 0 + b 1 * y 1 + b 2 * y 2 = 0 := by rw [← inner_eq_sum3]; exact hb
    have hnorm : ‖cross3 a b‖ ^ 2 =
        (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 + (a 0 * b 1 - a 1 * b 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring
    have hinn : ⟪cross3 a b, y⟫ =
        (a 1 * b 2 - a 2 * b 1) * y 0 + (a 2 * b 0 - a 0 * b 2) * y 1 + (a 0 * b 1 - a 1 * b 0) * y 2 := by
      rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]
    intro i; fin_cases i
    · change ‖cross3 a b‖ ^ 2 * y 0 = ⟪cross3 a b, y⟫ * cross3 a b 0
      rw [hnorm, hinn, cross3_apply_0]
      linear_combination ((b 1 ^ 2 + b 2 ^ 2) * a 0 - (a 1 * b 1 + a 2 * b 2) * b 0) * h0' +
        ((a 1 ^ 2 + a 2 ^ 2) * b 0 - (a 1 * b 1 + a 2 * b 2) * a 0) * h1'
    · change ‖cross3 a b‖ ^ 2 * y 1 = ⟪cross3 a b, y⟫ * cross3 a b 1
      rw [hnorm, hinn, cross3_apply_1]
      linear_combination ((b 0 ^ 2 + b 2 ^ 2) * a 1 - (a 0 * b 0 + a 2 * b 2) * b 1) * h0' +
        ((a 0 ^ 2 + a 2 ^ 2) * b 1 - (a 0 * b 0 + a 2 * b 2) * a 1) * h1'
    · change ‖cross3 a b‖ ^ 2 * y 2 = ⟪cross3 a b, y⟫ * cross3 a b 2
      rw [hnorm, hinn, cross3_apply_2]
      linear_combination ((b 0 ^ 2 + b 1 ^ 2) * a 2 - (a 0 * b 0 + a 1 * b 1) * b 2) * h0' +
        ((a 0 ^ 2 + a 1 ^ 2) * b 2 - (a 0 * b 0 + a 1 * b 1) * a 2) * h1'
  ext i
  change y i = (⟪cross3 a b, y⟫ / ‖cross3 a b‖ ^ 2) * cross3 a b i
  rw [div_mul_eq_mul_div, eq_div_iff hcsq.ne', mul_comm]
  exact hcoord i

lemma mem_span_pair_iff_inner_cross3_eq_zero {a b w : EuclideanSpace ℝ (Fin 3)}
    (ha : a ≠ 0) (hns : ∀ c : ℝ, b ≠ c • a) :
    w ∈ Submodule.span ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))) ↔ ⟪cross3 a b, w⟫ = 0 := by
  have hc : cross3 a b ≠ 0 := cross3_ne_zero_of_not_smul ha hns
  constructor
  · intro hw
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨r, s, rfl⟩ := hw
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm a (cross3 a b),
      real_inner_comm b (cross3 a b), inner_left_cross3, inner_right_cross3]
    ring
  · intro hw
    have hli : LinearIndependent ℝ ![a, b, cross3 a b] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • a + g 1 • b + g 2 • cross3 a b = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      have hg2 : g 2 = 0 := by
        have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ⟪cross3 a b, x⟫) hsum
        rw [inner_zero_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_comm a (cross3 a b), real_inner_comm b (cross3 a b),
          inner_left_cross3, inner_right_cross3, real_inner_self_eq_norm_sq] at h
        have hcsq : 0 < ‖cross3 a b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
        nlinarith
      rw [hg2, zero_smul, add_zero] at hsum
      have hli12 := li_pair_of_not_smul ha hns
      have h01 := (Fintype.linearIndependent_iff.mp hli12) ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hsum)
      intro i; fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hg2
    have hspan : Submodule.span ℝ (Set.range ![a, b, cross3 a b]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
    let B := Module.Basis.mk hli hspan.ge
    have hw_exp : w = B.repr w 0 • a + B.repr w 1 • b + B.repr w 2 • cross3 a b := by
      have hsum := (B.sum_repr w).symm; rw [Fin.sum_univ_three] at hsum; simpa [B] using hsum
    have h2 : B.repr w 2 = 0 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ⟪cross3 a b, x⟫) hw_exp
      rw [hw, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm a (cross3 a b), real_inner_comm b (cross3 a b), inner_left_cross3,
        inner_right_cross3, real_inner_self_eq_norm_sq] at h
      have hcsq : 0 < ‖cross3 a b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
      nlinarith
    rw [h2, zero_smul, add_zero] at hw_exp
    rw [Submodule.mem_span_pair]
    exact ⟨B.repr w 0, B.repr w 1, hw_exp.symm⟩

/-- Avoidance of any finite family of proper hyperplanes inside any open ball. -/
lemma exists_not_orth_finset {d : ℕ} (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN : ∀ n ∈ N, n ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.ball x₀ r, ∀ n ∈ N, ⟪n, w⟫ ≠ 0 := by
  have hcl : ∀ n ∈ N, IsClosed {w : EuclideanSpace ℝ (Fin d) | ⟪n, w⟫ = 0} := fun n _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hent : ∀ n ∈ N, interior {w : EuclideanSpace ℝ (Fin d) | ⟪n, w⟫ = 0} = ∅ := by
    intro n hn
    ext w; simp only [mem_empty_iff_false, iff_false]
    intro hw
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr (hN n hn)
    let y : EuclideanSpace ℝ (Fin d) := w + (ε / (2 * ‖n‖)) • n
    have hy_ball : y ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - w = (ε / (2 * ‖n‖)) • n by dsimp only [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (by positivity)),
        show ε / (2 * ‖n‖) * ‖n‖ = ε / 2 by field_simp [hn_pos.ne']]
      linarith
    have hw0 : ⟪n, w⟫ = 0 := show w ∈ {w | ⟪n, w⟫ = 0} from interior_subset hw
    have hy0 : ⟪n, y⟫ = 0 := hball hy_ball
    dsimp only [y] at hy0
    rw [inner_add_right, hw0, zero_add, inner_smul_right, real_inner_self_eq_norm_sq] at hy0
    have hpos : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := mul_pos (div_pos hε (by positivity)) (pow_pos hn_pos 2)
    linarith
  obtain ⟨w, hw_ball, hw_not⟩ := exists_mem_open_not_mem_finset_closed_empty_interior
    Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hr⟩ N (fun n => {w | ⟪n, w⟫ = 0}) hcl hent
  exact ⟨w, hw_ball, fun n hn h0 => hw_not n hn h0⟩

/-- In `ℝ³`, every ridge `facet P₀ u₁ ∩ facet P₀ u₂` with nonempty `relintRidge S u₁ u₂` is a compact
non-degenerate 1D segment `{m + s • z | s ∈ [-1, 1]}` parallel to `cross3 u₁ u₂`. -/
lemma ridge_segment_dim3
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : u₁ ∈ facetNormals S) (_hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    ∃ (m z : EuclideanSpace ℝ (Fin 3)),
      z ≠ 0 ∧ ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z) := by
  classical
  have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero (by omega) hu₁
  have hns : ∀ c : ℝ, u₂ ≠ c • u₁ := by
    intro c hc
    have h1 := hx₀.2.1; have h2 := hx₀.2.2.1
    rw [hc, inner_smul_left, conj_trivial, h1, mul_one] at h2
    rw [h2, one_smul] at hc; exact hne hc.symm
  let dvec := cross3 u₁ u₂
  have hd_ne : dvec ≠ 0 := cross3_ne_zero_of_not_smul hu₁_ne hns
  have hd_u1 : ⟪u₁, dvec⟫ = 0 := inner_left_cross3 u₁ u₂
  have hd_u2 : ⟪u₂, dvec⟫ = 0 := inner_right_cross3 u₁ u₂
  have honline : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪u₁, x⟫ = 1 → ⟪u₂, x⟫ = 1 → ∃ t : ℝ, x = x₀ + t • dvec := by
    intro x h1 h2
    have hdiff := orth_eq_smul_cross3 (y := x - x₀) hd_ne
      (by rw [inner_sub_right, h1, hx₀.2.1, sub_self])
      (by rw [inner_sub_right, h2, hx₀.2.2.1, sub_self])
    exact ⟨⟪dvec, x - x₀⟫ / ‖dvec‖ ^ 2, eq_add_of_sub_eq' hdiff⟩
  have hpos_ne : ((facetNormals S).filter (fun u => 0 < ⟪u, dvec⟫)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ u ∈ facetNormals S, ⟪u, dvec⟫ ≤ 0 := by
      intro u hu; by_contra hgt; push Not at hgt
      have : u ∈ (facetNormals S).filter (fun u => 0 < ⟪u, dvec⟫) := Finset.mem_filter.mpr ⟨hu, hgt⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hP_bd : Bornology.IsBounded (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isBounded
    obtain ⟨R, hR⟩ := hP_bd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    let t : ℝ := (|R| + ‖x₀‖ + 1) / ‖dvec‖
    have ht_pos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hd_ne)
    have hmem : x₀ + t • dvec ∈ convexHull ℝ (S : Set _) := by
      rw [mem_convexHull_iff_facetNormals h0]
      intro u hu; rw [inner_add_right, inner_smul_right]
      have h1 : ⟪u, x₀⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx₀.1 u hu
      nlinarith [hall u hu]
    have hleR : ‖x₀ + t • dvec‖ ≤ R := by
      have := hR hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have htn : ‖t • dvec‖ = |R| + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp only [t]; exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd_ne)
    have htri : ‖t • dvec‖ - ‖x₀‖ ≤ ‖x₀ + t • dvec‖ := by
      have := norm_add_le (x₀ + t • dvec) (-x₀)
      rw [add_neg_cancel_comm, norm_neg] at this; linarith
    linarith [le_abs_self R]
  have hneg_ne : ((facetNormals S).filter (fun u => ⟪u, dvec⟫ < 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ u ∈ facetNormals S, 0 ≤ ⟪u, dvec⟫ := by
      intro u hu; by_contra hlt; push Not at hlt
      have : u ∈ (facetNormals S).filter (fun u => ⟪u, dvec⟫ < 0) := Finset.mem_filter.mpr ⟨hu, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hP_bd : Bornology.IsBounded (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isBounded
    obtain ⟨R, hR⟩ := hP_bd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    let t : ℝ := (|R| + ‖x₀‖ + 1) / ‖dvec‖
    have ht_pos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hd_ne)
    have hmem : x₀ + (-t) • dvec ∈ convexHull ℝ (S : Set _) := by
      rw [mem_convexHull_iff_facetNormals h0]
      intro u hu; rw [inner_add_right, inner_smul_right]
      have h1 : ⟪u, x₀⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx₀.1 u hu
      nlinarith [hall u hu]
    have hleR : ‖x₀ + (-t) • dvec‖ ≤ R := by
      have := hR hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have htn : ‖(-t) • dvec‖ = |R| + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      dsimp only [t]; exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd_ne)
    have htri : ‖(-t) • dvec‖ - ‖x₀‖ ≤ ‖x₀ + (-t) • dvec‖ := by
      have := norm_add_le (x₀ + (-t) • dvec) (-x₀)
      rw [add_neg_cancel_comm, norm_neg] at this; linarith
    linarith [le_abs_self R]
  let Hpos := (facetNormals S).filter (fun u => 0 < ⟪u, dvec⟫)
  let Hneg := (facetNormals S).filter (fun u => ⟪u, dvec⟫ < 0)
  let b : ℝ := Hpos.inf' hpos_ne (fun u => (1 - ⟪u, x₀⟫) / ⟪u, dvec⟫)
  let a : ℝ := Hneg.sup' hneg_ne (fun u => (1 - ⟪u, x₀⟫) / ⟪u, dvec⟫)
  have hb_pos : 0 < b := by
    rw [Finset.lt_inf'_iff]; intro u hu
    have huH := (Finset.mem_filter.mp hu).1
    have hu_gt := (Finset.mem_filter.mp hu).2
    have hne1 : u ≠ u₁ := fun h => by rw [h, hd_u1] at hu_gt; linarith
    have hne2 : u ≠ u₂ := fun h => by rw [h, hd_u2] at hu_gt; linarith
    exact div_pos (by linarith [hx₀.2.2.2 u huH hne1 hne2]) hu_gt
  have ha_neg : a < 0 := by
    rw [Finset.sup'_lt_iff]; intro u hu
    have huH := (Finset.mem_filter.mp hu).1
    have hu_lt := (Finset.mem_filter.mp hu).2
    have hne1 : u ≠ u₁ := fun h => by rw [h, hd_u1] at hu_lt; linarith
    have hne2 : u ≠ u₂ := fun h => by rw [h, hd_u2] at hu_lt; linarith
    exact div_neg_of_pos_of_neg (by linarith [hx₀.2.2.2 u huH hne1 hne2]) hu_lt
  have hline_iff : ∀ t : ℝ, x₀ + t • dvec ∈ convexHull ℝ (S : Set _) ↔ t ∈ Icc a b := by
    intro t
    rw [mem_convexHull_iff_facetNormals h0, mem_Icc]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [Finset.sup'_le_iff]; intro u hu
        have huH := (Finset.mem_filter.mp hu).1
        have hu_lt := (Finset.mem_filter.mp hu).2
        have ht_le := h u huH; rw [inner_add_right, inner_smul_right] at ht_le
        rw [div_le_iff_of_neg hu_lt]; linarith
      · rw [Finset.le_inf'_iff]; intro u hu
        have huH := (Finset.mem_filter.mp hu).1
        have hu_gt := (Finset.mem_filter.mp hu).2
        have ht_le := h u huH; rw [inner_add_right, inner_smul_right] at ht_le
        rw [le_div_iff₀ hu_gt]; linarith
    · rintro ⟨hat, htb⟩ u hu
      rw [inner_add_right, inner_smul_right]
      rcases lt_trichotomy ⟪u, dvec⟫ 0 with hlt | h0' | hgt
      · have hu_mem : u ∈ Hneg := Finset.mem_filter.mpr ⟨hu, hlt⟩
        have hle := le_trans (Finset.le_sup' (f := fun u => (1 - ⟪u, x₀⟫) / ⟪u, dvec⟫) hu_mem) hat
        rw [div_le_iff_of_neg hlt] at hle; linarith
      · rw [h0', mul_zero, add_zero]
        exact (mem_convexHull_iff_facetNormals h0 _).mp hx₀.1 u hu
      · have hu_mem : u ∈ Hpos := Finset.mem_filter.mpr ⟨hu, hgt⟩
        have hle := le_trans htb (Finset.inf'_le (f := fun u => (1 - ⟪u, x₀⟫) / ⟪u, dvec⟫) hu_mem)
        rw [le_div_iff₀ hgt] at hle; linarith
  have hba_pos : 0 < (b - a) / 2 := by linarith
  let m : EuclideanSpace ℝ (Fin 3) := x₀ + ((a + b) / 2) • dvec
  let z : EuclideanSpace ℝ (Fin 3) := ((b - a) / 2) • dvec
  refine ⟨m, z, smul_ne_zero hba_pos.ne' hd_ne,
    by dsimp only [z]; rw [inner_smul_right, hd_u1, mul_zero],
    by dsimp only [z]; rw [inner_smul_right, hd_u2, mul_zero], fun x => ?_⟩
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨t, rfl⟩ := honline x hx1.2 hx2.2
    have ht_ab := (hline_iff t).mp hx1.1
    refine ⟨(t - (a + b) / 2) / ((b - a) / 2), ?_, ?_⟩
    · rw [mem_Icc] at ht_ab ⊢
      constructor
      · rw [le_div_iff₀ hba_pos]; linarith
      · rw [div_le_iff₀ hba_pos]; linarith
    · dsimp only [m, z]
      rw [smul_smul, div_mul_cancel₀ _ hba_pos.ne', add_assoc, ← add_smul]
      congr 2; ring
  · rintro ⟨s, hs, rfl⟩
    have ht_eq : m + s • z = x₀ + ((a + b) / 2 + s * ((b - a) / 2)) • dvec := by
      dsimp only [m, z]; rw [smul_smul, add_assoc, ← add_smul]
    rw [ht_eq]
    have ht_mem : (a + b) / 2 + s * ((b - a) / 2) ∈ Icc a b := by
      rw [mem_Icc] at hs ⊢; constructor <;> nlinarith
    have hP : x₀ + ((a + b) / 2 + s * ((b - a) / 2)) • dvec ∈ convexHull ℝ (S : Set _) :=
      (hline_iff _).mpr ht_mem
    refine ⟨⟨hP, ?_⟩, ⟨hP, ?_⟩⟩
    · rw [inner_add_right, inner_smul_right, hx₀.2.1, hd_u1, mul_zero, add_zero]
    · rw [inner_add_right, inner_smul_right, hx₀.2.2.1, hd_u2, mul_zero, add_zero]

/-- In `ℝ³`, ALL ridges of a centered parallelohedron lying in the same belt plane `W = span {u₁, u₂}`
have the EXACT SAME half-edge vector `z`! -/
lemma belt_ridges_equal_half_edge
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))))
    {c v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hv_shift : ∀ u ∈ facetNormals S, ∀ x,
      x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u))
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    {m z : EuclideanSpace ℝ (Fin 3)}
    (hz_ne : z ≠ 0) (hz_u1 : ⟪u₁, z⟫ = 0) (hz_u2 : ⟪u₂, z⟫ = 0)
    (hseg : ∀ x : EuclideanSpace ℝ (Fin 3),
      (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
      ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z)
    {u₁' u₂' x₀' : EuclideanSpace ℝ (Fin 3)}
    (hu₁' : u₁' ∈ facetNormals S) (hu₂' : u₂' ∈ facetNormals S) (hne' : u₁' ≠ u₂')
    (hx₀' : x₀' ∈ relintRidge S u₁' u₂')
    (hW1 : u₁' ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (hW2 : u₂' ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ m' : EuclideanSpace ℝ (Fin 3),
      ∀ x : EuclideanSpace ℝ (Fin 3),
        (x ∈ facet (convexHull ℝ (S : Set _)) u₁' ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂') ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m' + s • z := by
  classical
  have hP_symm : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))),
      -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx; rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u hu; rw [inner_neg_right, ← inner_neg_left]
    exact hx (-u) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu)
  have hseg_symm : ∀ {a₁ a₂ m₀ : EuclideanSpace ℝ (Fin 3)},
      (∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) a₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) a₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m₀ + s • z) →
      ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) a₂ ∧ x ∈ facet (convexHull ℝ (S : Set _)) a₁) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m₀ + s • z := fun h x => (and_comm).trans (h x)
  have hseg_neg : ∀ {a₁ a₂ m₀ : EuclideanSpace ℝ (Fin 3)},
      (∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) a₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) a₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m₀ + s • z) →
      ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) (-a₁) ∧ x ∈ facet (convexHull ℝ (S : Set _)) (-a₂)) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = (-m₀) + s • z := by
    intro a₁ a₂ m₀ h x
    constructor
    · rintro ⟨h1, h2⟩
      have hneg : -x ∈ facet (convexHull ℝ (S : Set _)) a₁ ∧ -x ∈ facet (convexHull ℝ (S : Set _)) a₂ :=
        ⟨⟨hP_symm x h1.1, by have := h1.2; rw [inner_neg_left] at this; rw [inner_neg_right]; linarith⟩,
         ⟨hP_symm x h2.1, by have := h2.2; rw [inner_neg_left] at this; rw [inner_neg_right]; linarith⟩⟩
      obtain ⟨s, hs, hx_eq⟩ := (h (-x)).mp hneg
      refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      calc x = -(-x) := (neg_neg x).symm
        _ = -(m₀ + s • z) := by rw [hx_eq]
        _ = -m₀ + (-s) • z := by module
    · rintro ⟨s, hs, rfl⟩
      have hmem : m₀ + (-s) • z ∈ facet (convexHull ℝ (S : Set _)) a₁ ∧
          m₀ + (-s) • z ∈ facet (convexHull ℝ (S : Set _)) a₂ :=
        (h _).mpr ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
      have heq : -m₀ + s • z = -(m₀ + (-s) • z) := by module
      rw [heq]
      exact ⟨⟨hP_symm _ hmem.1.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hmem.1.2⟩,
             ⟨hP_symm _ hmem.2.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hmem.2.2⟩⟩
  have hseg_shift : ∀ {a₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)} (ha₁ : a₁ ∈ facetNormals S)
      (hb₂ : b₂ ∈ facetNormals S) (hb2_ne : b₂ ≠ -a₁)
      (hxb : x₀ - v a₁ ∈ relintRidge S b₂ (-a₁))
      (hx0_a : x₀ ∈ relintRidge S a₁ a₂)
      (hza1 : ⟪a₁, z⟫ = 0) (hza2 : ⟪a₂, z⟫ = 0) (hzb2 : ⟪b₂, z⟫ = 0)
      {m₀ : EuclideanSpace ℝ (Fin 3)}
      (h : ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) a₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) a₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m₀ + s • z),
      ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) b₂ ∧ x ∈ facet (convexHull ℝ (S : Set _)) (-a₁)) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = (m₀ - v a₁) + s • z := by
    intro a₁ a₂ b₂ ha₁ hb₂ hb2_ne hxb hx0_a hza1 hza2 hzb2 m₀ h x
    obtain ⟨s₀, _, hx0_eq⟩ := (h x₀).mp ⟨⟨hx0_a.1, hx0_a.2.1⟩, ⟨hx0_a.1, hx0_a.2.2.1⟩⟩
    have hm_b2 : ⟪b₂, m₀ - v a₁⟫ = 1 := by
      have h1 := hxb.2.1
      rw [hx0_eq, show m₀ + s₀ • z - v a₁ = (m₀ - v a₁) + s₀ • z by abel,
        inner_add_right, inner_smul_right, hzb2, mul_zero, add_zero] at h1
      exact h1
    have hb2_ne0 : b₂ ≠ 0 := facetNormal_ne_zero (by omega) hb₂
    have hns_ba : ∀ c : ℝ, -a₁ ≠ c • b₂ := by
      intro c hc
      have h1 := hxb.2.1; have h2 := hxb.2.2.1
      rw [hc, inner_smul_left, conj_trivial, h1, mul_one] at h2
      rw [h2, one_smul] at hc; exact hb2_ne hc.symm
    have hcr_ne : cross3 b₂ (-a₁) ≠ 0 := cross3_ne_zero_of_not_smul hb2_ne0 hns_ba
    have hz_cr : z = (⟪cross3 b₂ (-a₁), z⟫ / ‖cross3 b₂ (-a₁)‖ ^ 2) • cross3 b₂ (-a₁) :=
      orth_eq_smul_cross3 hcr_ne hzb2 (by rw [inner_neg_left, hza1, neg_zero])
    have hcr_z_ne : ⟪cross3 b₂ (-a₁), z⟫ ≠ 0 := fun h0' => by
      rw [h0', zero_div, zero_smul] at hz_cr; exact hz_ne hz_cr
    constructor
    · rintro ⟨h1, h2⟩
      have hshift_back : x + v a₁ ∈ facet (convexHull ℝ (S : Set _)) a₁ :=
        (hv_shift a₁ ha₁ (x + v a₁)).mpr (by rwa [add_sub_cancel_right])
      have hdiff_cr := orth_eq_smul_cross3 (y := x - (x₀ - v a₁)) hcr_ne
        (by rw [inner_sub_right, h1.2, hxb.2.1, sub_self])
        (by rw [inner_sub_right, h2.2, hxb.2.2.1, sub_self])
      let t : ℝ := ⟪cross3 b₂ (-a₁), x - (x₀ - v a₁)⟫ / ⟪cross3 b₂ (-a₁), z⟫
      have hdiff_z : x - (x₀ - v a₁) = t • z := by
        rw [hdiff_cr]; conv_rhs => rw [hz_cr]
        rw [smul_smul]; congr 1; dsimp only [t]
        have hcsq : ‖cross3 b₂ (-a₁)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hcr_ne)
        field_simp [hcr_z_ne, hcsq]
      have ha2_eq : ⟪a₂, x + v a₁⟫ = 1 := by
        have hrew : x + v a₁ = x₀ + t • z := by rw [← hdiff_z]; abel
        rw [hrew, inner_add_right, inner_smul_right, hx0_a.2.2.1, hza2, mul_zero, add_zero]
      obtain ⟨s, hs, hx_eq⟩ := (h (x + v a₁)).mp ⟨hshift_back, ⟨hshift_back.1, ha2_eq⟩⟩
      refine ⟨s, hs, ?_⟩
      calc x = (x + v a₁) - v a₁ := (add_sub_cancel_right x (v a₁)).symm
        _ = (m₀ + s • z) - v a₁ := by rw [hx_eq]
        _ = (m₀ - v a₁) + s • z := by abel
    · rintro ⟨s, hs, rfl⟩
      have hmem := (h (m₀ + s • z)).mpr ⟨s, hs, rfl⟩
      have h2 := (hv_shift a₁ ha₁ (m₀ + s • z)).mp hmem.1
      have hrew : m₀ + s • z - v a₁ = (m₀ - v a₁) + s • z := by abel
      rw [hrew] at h2
      exact ⟨⟨h2.1, by rw [inner_add_right, inner_smul_right, hm_b2, hzb2, mul_zero, add_zero]⟩, h2⟩
  have hne_neg' : u₁' ≠ -u₂' := fun heq => by
    have h1 := hx₀'.2.1; have h2 := hx₀'.2.2.1; rw [heq, inner_neg_left] at h1; linarith
  have hbelt := parallelohedron_belt_four_or_six (k := 1) hS_symm h0 b hcov hdisj
    hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne hx₀
  rcases hbelt with ⟨hH_eq, hshifts⟩ | ⟨u₃, hu₃, hu₃W, h31, h32, h3n1, h3n2, hH_eq, _, hshifts⟩
  · -- 4-belt `{u₁, u₂, -u₁, -u₂}`
    obtain ⟨hs1, hs2, _⟩ := hshifts x₀ hx₀
    have hne_2n1 : u₂ ≠ -u₁ := fun h => by
      have h1 := hx₀.2.1; have h2 := hx₀.2.2.1; rw [h, inner_neg_left] at h2; linarith
    have h12 : ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z := hseg
    have h2n1 := hseg_shift hu₁ hu₂ hne_2n1 hs1 hx₀ hz_u1 hz_u2 hz_u2 h12
    have h1n2 : ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) (-u₂)) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = (m - v u₂) + s • z := by
      have hs2' : x₀ - v u₂ ∈ relintRidge S u₁ (-u₂) := by
        refine ⟨hs2.1, hs2.2.2.1, hs2.2.1, fun u' hu' h1 h2 => hs2.2.2.2 u' hu' h2 h1⟩
      exact hseg_shift hu₂ hu₁ (fun h => hne_2n1 (by rw [h, neg_neg])) hs2'
        ⟨hx₀.1, hx₀.2.2.1, hx₀.2.1, fun u' hu' h1 h2 => hx₀.2.2.2 u' hu' h2 h1⟩
        hz_u2 hz_u1 hz_u1 (hseg_symm h12)
    have hn1n2 := hseg_neg h12
    have hm1 : u₁' ∈ ({u₁, u₂, -u₁, -u₂} : Finset _) := (hH_eq u₁').mp ⟨hu₁', hW1⟩
    have hm2 : u₂' ∈ ({u₁, u₂, -u₁, -u₂} : Finset _) := (hH_eq u₂').mp ⟨hu₂', hW2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl | rfl
    · exact (hne' rfl).elim
    · exact ⟨m, h12⟩
    · exact (hne_neg' (neg_neg _).symm).elim
    · exact ⟨m - v u₂, h1n2⟩
    · exact ⟨m, hseg_symm h12⟩
    · exact (hne' rfl).elim
    · exact ⟨m - v u₁, h2n1⟩
    · exact (hne_neg' (neg_neg _).symm).elim
    · exact (hne_neg' rfl).elim
    · exact ⟨m - v u₁, hseg_symm h2n1⟩
    · exact (hne' rfl).elim
    · exact ⟨-m, hn1n2⟩
    · exact ⟨m - v u₂, hseg_symm h1n2⟩
    · exact (hne_neg' rfl).elim
    · exact ⟨-m, hseg_symm hn1n2⟩
    · exact (hne' rfl).elim
  · -- 6-belt `{u₁, u₂, u₃, -u₁, -u₂, -u₃}`
    obtain ⟨hs1, hs2⟩ := hshifts x₀ hx₀
    have hz_u3 : ⟪u₃, z⟫ = 0 := by
      rw [Submodule.mem_span_pair] at hu₃W; obtain ⟨p, q, rfl⟩ := hu₃W
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hz_u1, hz_u2]; ring
    have h12 := hseg
    have h3n1_seg := hseg_shift hu₁ hu₃ h3n1 hs1 hx₀ hz_u1 hz_u2 hz_u3 h12
    have hn3n2 : ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) (-u₃) ∧ x ∈ facet (convexHull ℝ (S : Set _)) (-u₂)) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = (m - v u₂) + s • z := by
      have hs2' : x₀ - v u₂ ∈ relintRidge S (-u₃) (-u₂) :=
        ⟨hs2.1, hs2.2.2.1, hs2.2.1, fun u' hu' h1 h2 => hs2.2.2.2 u' hu' h2 h1⟩
      exact hseg_shift hu₂ ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₃)
        (fun h => h32 (neg_inj.mp h)) hs2'
        ⟨hx₀.1, hx₀.2.2.1, hx₀.2.1, fun u' hu' h1 h2 => hx₀.2.2.2 u' hu' h2 h1⟩
        hz_u2 hz_u1 (by rw [inner_neg_left, hz_u3, neg_zero]) (hseg_symm h12)
    have hn1n2 := hseg_neg h12
    have hn3_1 : ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) (-u₃) ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₁) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = -(m - v u₁) + s • z := by
      simpa only [neg_neg] using hseg_neg h3n1_seg
    have h32_seg : ∀ x, (x ∈ facet (convexHull ℝ (S : Set _)) u₃ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = -(m - v u₂) + s • z := by
      simpa only [neg_neg] using hseg_neg hn3n2
    have hcoeff : ∃ a b : ℝ, u₂ = a • u₁ + b • u₃ ∧ 0 < a ∧ 0 < b ∧ 1 < a + b ∧ a - b < 1 ∧ b - a < 1 := by
      rw [Submodule.mem_span_pair] at hu₃W
      obtain ⟨p, q, hpq⟩ := hu₃W
      have hq : q ≠ 0 := fun h0' => by
        rw [h0', zero_smul, add_zero] at hpq
        rcases lt_or_gt_of_ne (show p ≠ 0 from fun hp0 => facetNormal_ne_zero (by omega) hu₃ (by rw [← hpq, hp0, zero_smul])) with hp | hp
        · exact h3n1 (facetNormal_not_pos_smul (by omega) h0 ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁) hu₃ (-p) (by linarith) (by rw [← hpq, smul_neg, neg_smul, neg_neg])).symm
        · exact h31 (facetNormal_not_pos_smul (by omega) h0 hu₁ hu₃ p hp hpq.symm).symm
      let a : ℝ := -p / q
      let b : ℝ := 1 / q
      have hu2_eq : u₂ = a • u₁ + b • u₃ := by
        dsimp only [a, b]; rw [← hpq, smul_add, smul_smul, smul_smul]
        have h1 : -p / q + 1 / q * p = 0 := by field_simp [hq]; ring
        have h2 : 1 / q * q = 1 := by field_simp [hq]
        calc u₂ = (0 : ℝ) • u₁ + (1 : ℝ) • u₂ := by simp
          _ = (-p / q + 1 / q * p) • u₁ + (1 / q * q) • u₂ := by rw [h1, h2]
          _ = (-p / q) • u₁ + ((1 / q * p) • u₁ + (1 / q * q) • u₂) := by rw [add_smul]; abel
      have h1 : 1 = a + b * ⟪u₃, x₀⟫ := by
        have := hx₀.2.2.1; rw [hu2_eq, inner_add_left, inner_smul_left, inner_smul_left,
          conj_trivial, conj_trivial, hx₀.2.1, mul_one] at this; exact this.symm
      have hs_lt : ⟪u₃, x₀⟫ < 1 := hx₀.2.2.2 u₃ hu₃ h31 h32
      have hs_gt : -1 < ⟪u₃, x₀⟫ := by
        have := hx₀.2.2.2 (-u₃) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₃)
          (fun h => h3n1 (neg_eq_iff_eq_neg.mp h)) (fun h => h3n2 (neg_eq_iff_eq_neg.mp h))
        rw [inner_neg_left] at this; linarith
      have hba_lt : b - a < 1 := by
        have hlt := hs1.2.2.2 u₂ hu₂ h32.symm (fun h => by
          have := hx₀.2.1; have := hx₀.2.2.1; rw [h, inner_neg_left] at *; linarith)
        have h1' : ⟪a • u₁ + b • u₃, x₀ - v u₁⟫ < 1 := by rwa [← hu2_eq]
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hs1.2.1, show ⟪u₁, x₀ - v u₁⟫ = -1 by have := hs1.2.2.1; rw [inner_neg_left] at this; linarith] at h1'
        linarith
      have hba_gt : -1 < b - a := by
        have hnu2 : -u₂ ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu₂
        have hlt := hs1.2.2.2 (-u₂) hnu2 (fun h => h3n2 h.symm) (fun h => hne (neg_inj.mp h).symm)
        have h1' : -⟪a • u₁ + b • u₃, x₀ - v u₁⟫ < 1 := by rw [← hu2_eq, ← inner_neg_left]; exact hlt
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hs1.2.1, show ⟪u₁, x₀ - v u₁⟫ = -1 by have := hs1.2.2.1; rw [inner_neg_left] at this; linarith] at h1'
        linarith
      have h3 : 1 = b - a * ⟪u₁, x₀ - v u₂⟫ := by
        have h2 : ⟪a • u₁ + b • u₃, x₀ - v u₂⟫ = -1 := by
          rw [← hu2_eq]; have := hs2.2.1; rw [inner_neg_left] at this; linarith
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          show ⟪u₃, x₀ - v u₂⟫ = -1 by have := hs2.2.2.1; rw [inner_neg_left] at this; linarith] at h2
        linarith
      have hr_lt : ⟪u₁, x₀ - v u₂⟫ < 1 :=
        hs2.2.2.2 u₁ hu₁ (fun h => by have := hx₀.2.1; have := hx₀.2.2.1; rw [h, inner_neg_left] at *; linarith)
          (fun h => h3n1 (by rw [h, neg_neg]))
      have hr_gt : -1 < ⟪u₁, x₀ - v u₂⟫ := by
        have := hs2.2.2.2 (-u₁) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁)
          (fun h => hne (neg_inj.mp h)) (fun h => h31 (neg_inj.mp h).symm)
        rw [inner_neg_left] at this; linarith
      have hb_pos : 0 < b := by
        by_contra hle; push Not at hle
        have hne0 : b ≠ 0 := by dsimp only [b]; exact one_div_ne_zero hq
        have hlt : b < 0 := lt_of_le_of_ne hle hne0
        nlinarith
      have ha_pos : 0 < a := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with ha0 | halt
        · rw [ha0, zero_smul, zero_add] at hu2_eq
          exact h32 (facetNormal_not_pos_smul (by omega) h0 hu₃ hu₂ b hb_pos hu2_eq)
        · nlinarith
      exact ⟨a, b, hu2_eq, ha_pos, hb_pos, by nlinarith, by linarith, hba_lt⟩
    obtain ⟨a, b, hu2_eq, ha_pos, hb_pos, hab_gt, hab_lt, hba_lt⟩ := hcoeff
    have hno13 : ∀ y ∈ convexHull ℝ (S : Set _), ⟪u₁, y⟫ = 1 → ⟪u₃, y⟫ = 1 → False := fun y hy h1 h3 => by
      have h2 := (mem_convexHull_iff_facetNormals h0 _).mp hy u₂ hu₂
      rw [hu2_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, h1, h3] at h2
      linarith
    have hno2n1 : ∀ y ∈ convexHull ℝ (S : Set _), ⟪u₂, y⟫ = 1 → ⟪-u₁, y⟫ = 1 → False := fun y hy h2 h1 => by
      have h3 := (mem_convexHull_iff_facetNormals h0 _).mp hy u₃ hu₃
      rw [hu2_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial] at h2
      rw [inner_neg_left] at h1; nlinarith
    have hno3n2 : ∀ y ∈ convexHull ℝ (S : Set _), ⟪u₃, y⟫ = 1 → ⟪-u₂, y⟫ = 1 → False := fun y hy h3 h2 => by
      have h1 := (mem_convexHull_iff_facetNormals h0 _).mp hy (-u₁) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁)
      rw [inner_neg_left, hu2_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, h3] at h2
      rw [inner_neg_left] at h1; nlinarith
    have hm1 : u₁' ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _) := (hH_eq u₁').mp ⟨hu₁', hW1⟩
    have hm2 : u₂' ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _) := (hH_eq u₂').mp ⟨hu₂', hW2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hne' rfl).elim
    · exact ⟨m, h12⟩
    · exact (hno13 x₀' hx₀'.1 hx₀'.2.1 hx₀'.2.2.1).elim
    · exact (hne_neg' (neg_neg _).symm).elim
    · exact (hno2n1 (-x₀') (hP_symm _ hx₀'.1) (by rw [inner_neg_right]; have := hx₀'.2.2.1; rw [inner_neg_left] at this; linarith)
        (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hx₀'.2.1)).elim
    · exact ⟨-(m - v _), hseg_symm hn3_1⟩
    · exact ⟨m, hseg_symm h12⟩
    · exact (hne' rfl).elim
    · exact ⟨-(m - v _), hseg_symm h32_seg⟩
    · exact (hno2n1 x₀' hx₀'.1 hx₀'.2.1 hx₀'.2.2.1).elim
    · exact (hne_neg' (neg_neg _).symm).elim
    · exact (hno3n2 (-x₀') (hP_symm _ hx₀'.1) (by rw [inner_neg_right]; have := hx₀'.2.2.1; rw [inner_neg_left] at this; linarith)
        (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hx₀'.2.1)).elim
    · exact (hno13 x₀' hx₀'.1 hx₀'.2.2.1 hx₀'.2.1).elim
    · exact ⟨-(m - v _), h32_seg⟩
    · exact (hne' rfl).elim
    · exact ⟨m - v _, h3n1_seg⟩
    · exact (hno3n2 x₀' hx₀'.1 hx₀'.2.1 hx₀'.2.2.1).elim
    · exact (hne_neg' (neg_neg _).symm).elim
    · exact (hne_neg' rfl).elim
    · exact (hno2n1 x₀' hx₀'.1 hx₀'.2.2.1 hx₀'.2.1).elim
    · exact ⟨m - v _, hseg_symm h3n1_seg⟩
    · exact (hne' rfl).elim
    · exact ⟨-m, hn1n2⟩
    · exact (hno13 (-x₀') (hP_symm _ hx₀'.1) (by rw [inner_neg_right]; have := hx₀'.2.1; rw [inner_neg_left] at this; linarith)
        (by rw [inner_neg_right]; have := hx₀'.2.2.1; rw [inner_neg_left] at this; linarith)).elim
    · exact (hno2n1 (-x₀') (hP_symm _ hx₀'.1) (by rw [inner_neg_right]; have := hx₀'.2.1; rw [inner_neg_left] at this; linarith)
        (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hx₀'.2.2.1)).elim
    · exact (hne_neg' rfl).elim
    · exact (hno3n2 x₀' hx₀'.1 hx₀'.2.2.1 hx₀'.2.1).elim
    · exact ⟨-m, hseg_symm hn1n2⟩
    · exact (hne' rfl).elim
    · exact ⟨m - v _, hseg_symm hn3n2⟩
    · exact ⟨-(m - v _), hn3_1⟩
    · exact (hno3n2 (-x₀') (hP_symm _ hx₀'.1) (by rw [inner_neg_right]; have := hx₀'.2.1; rw [inner_neg_left] at this; linarith)
        (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hx₀'.2.2.1)).elim
    · exact (hne_neg' rfl).elim
    · exact (hno13 (-x₀') (hP_symm _ hx₀'.1) (by rw [inner_neg_right]; have := hx₀'.2.2.1; rw [inner_neg_left] at this; linarith)
        (by rw [inner_neg_right]; have := hx₀'.2.1; rw [inner_neg_left] at this; linarith)).elim
    · exact ⟨m - v _, hn3n2⟩
    · exact (hne' rfl).elim

/-- Any nonzero vector `w` in a belt plane `W = span {u₁, u₂}` not collinear with any facet normal
lies in the open positive cone of two consecutive belt normals `u_a, u_b` sharing a nonempty ridge. -/
lemma cone_pos_comb_of_belt
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    {c v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    {w : EuclideanSpace ℝ (Fin 3)} (hw_ne : w ≠ 0)
    (hw_W : w ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (hw_ncoll : ∀ u ∈ facetNormals S, ∀ r : ℝ, w ≠ r • u) :
    ∃ (ua ub : EuclideanSpace ℝ (Fin 3)) (a b : ℝ),
      ua ∈ facetNormals S ∧ ub ∈ facetNormals S ∧ ua ≠ ub ∧
      ua ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ub ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (relintRidge S ua ub).Nonempty ∧
      0 < a ∧ 0 < b ∧ w = a • ua + b • ub := by
  classical
  obtain ⟨e₁, e₂, m, hm_ge2, u, θ, he₁, he₂, he₁₂, he₁W, he₂W, hW_span, hu_inj, hu_surj,
    _, _, _, hθ_eq, hθ_strict, hθ0, hθ_high, hconsec⟩ :=
    belt_cyclic_structure (k := 1) hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne hx₀
  let φ : ℝ := planeAng e₁ e₂ w
  have hφ_mem : φ ∈ Ico 0 (2 * Real.pi) := planeAng_mem_Ico e₁ e₂ w
  have hcs_eq : ∀ y ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))), y ≠ 0 →
      y = (‖y‖ * Real.cos (planeAng e₁ e₂ y)) • e₁ + (‖y‖ * Real.sin (planeAng e₁ e₂ y)) • e₂ := by
    intro y hy hy_ne
    have hcs := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span y hy) hy_ne
    have h1 : ⟪e₁, y⟫ = ‖y‖ * Real.cos (planeAng e₁ e₂ y) := by
      rw [hcs.1, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hy_ne)]
    have h2 : ⟪e₂, y⟫ = ‖y‖ * Real.sin (planeAng e₁ e₂ y) := by
      rw [hcs.2, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hy_ne)]
    rw [← h1, ← h2]; exact hW_span y hy
  have hφ_ne : ∀ j : Fin (2 * m), φ ≠ θ j := fun j heq => by
    have hujH : u j ∈ facetNormals S := ((hu_surj (u j)).mpr ⟨j, rfl⟩).1
    have hujW : u j ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := ((hu_surj (u j)).mpr ⟨j, rfl⟩).2
    have huj_ne : u j ≠ 0 := facetNormal_ne_zero (by omega) hujH
    have hEq : w = (‖w‖ / ‖u j‖) • u j := by
      conv_lhs => rw [hcs_eq w hw_W hw_ne]
      conv_rhs => rhs; rw [hcs_eq (u j) hujW huj_ne]
      change (‖w‖ * Real.cos φ) • e₁ + (‖w‖ * Real.sin φ) • e₂ =
        (‖w‖ / ‖u j‖) • ((‖u j‖ * Real.cos (planeAng e₁ e₂ (u j))) • e₁ +
          (‖u j‖ * Real.sin (planeAng e₁ e₂ (u j))) • e₂)
      rw [← hθ_eq j, ← heq, smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp [norm_ne_zero_iff.mpr huj_ne]
    exact hw_ncoll (u j) hujH (‖w‖ / ‖u j‖) hEq
  have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_mem.1 (by have := hφ_ne ⟨0, by omega⟩; rw [hθ0] at this; exact this.symm)
  let J : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => θ j < φ)
  have hJ_ne : J.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hθ0]; exact hφ_pos⟩⟩
  let j₀ : Fin (2 * m) := J.max' hJ_ne
  have hj₀_lt : θ j₀ < φ := (Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)).2
  let j₁ : Fin (2 * m) := ⟨(j₀.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let α : ℝ := θ j₀
  let β : ℝ := if j₀.1 + 1 < 2 * m then θ j₁ else 2 * Real.pi
  have hα_lt_φ : α < φ := hj₀_lt
  have hφ_lt_β : φ < β := by
    dsimp only [β]
    split_ifs with hlt
    · have hj₁_not : j₁ ∉ J := fun hm => by
        have hle : j₁ ≤ j₀ := Finset.le_max' J j₁ hm
        have : j₁.1 ≤ j₀.1 := hle
        dsimp only [j₁] at this; rw [Nat.mod_eq_of_lt hlt] at this; omega
      have hge : φ ≤ θ j₁ := by
        by_contra hlt'; push Not at hlt'
        exact hj₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
      exact lt_of_le_of_ne hge (hφ_ne j₁)
    · exact hφ_mem.2
  have hΔ_lt_pi : β - α < Real.pi := by
    dsimp only [α, β]
    split_ifs with hlt
    · by_cases hjm : j₀.1 < m
      · have h1 : j₁ < ⟨j₀.1 + m, by omega⟩ := by
          change (j₀.1 + 1) % (2 * m) < j₀.1 + m; rw [Nat.mod_eq_of_lt hlt]; omega
        have h2 := hθ_strict h1
        rw [hθ_high ⟨j₀.1, hjm⟩] at h2; linarith
      · have hj₀_m : j₀.1 - m < m := by omega
        have hj₁_m : j₁.1 - m < m := by dsimp only [j₁]; rw [Nat.mod_eq_of_lt hlt]; omega
        have h1 : θ j₀ = θ ⟨j₀.1 - m, by omega⟩ + Real.pi := by
          have := hθ_high ⟨j₀.1 - m, hj₀_m⟩
          have hidx : (⟨j₀.1 - m + m, by omega⟩ : Fin (2 * m)) = j₀ := Fin.ext (by dsimp; omega)
          rwa [hidx] at this
        have h3 : θ j₁ = θ ⟨j₁.1 - m, by omega⟩ + Real.pi := by
          have := hθ_high ⟨j₁.1 - m, hj₁_m⟩
          have hidx : (⟨j₁.1 - m + m, by omega⟩ : Fin (2 * m)) = j₁ :=
            Fin.ext (by dsimp only [j₁]; rw [Nat.mod_eq_of_lt hlt]; omega)
          rwa [hidx] at this
        have hge0 : 0 ≤ θ ⟨j₀.1 - m, by omega⟩ := by
          rw [hθ_eq]; exact (planeAng_mem_Ico e₁ e₂ _).1
        have hlt_m : (⟨j₁.1 - m, by omega⟩ : Fin (2 * m)) < ⟨m, by omega⟩ := by
          change j₁.1 - m < m; exact hj₁_m
        have h4 := hθ_strict hlt_m
        have hm_eq : θ ⟨m, by omega⟩ = Real.pi := by
          have := hθ_high ⟨0, by omega⟩; simp only [zero_add, hθ0] at this; exact this
        linarith
    · have hj₀_eq : j₀.1 = 2 * m - 1 := by omega
      have hj₀_m : m - 1 < m := by omega
      have h1 : θ j₀ = θ ⟨m - 1, by omega⟩ + Real.pi := by
        have := hθ_high ⟨m - 1, hj₀_m⟩
        have hidx : (⟨m - 1 + m, by omega⟩ : Fin (2 * m)) = j₀ := Fin.ext (by dsimp; omega)
        rwa [hidx] at this
      have hlt0 : (⟨0, by omega⟩ : Fin (2 * m)) < ⟨m - 1, by omega⟩ := by change 0 < m - 1; omega
      have hpos0 : 0 < θ ⟨m - 1, by omega⟩ := by rw [← hθ0]; exact hθ_strict hlt0
      linarith
  have hβ_trig : Real.cos β = Real.cos (θ j₁) ∧ Real.sin β = Real.sin (θ j₁) := by
    dsimp only [β]
    split_ifs with hlt
    · exact ⟨rfl, rfl⟩
    · have hj₁_0 : j₁ = ⟨0, by omega⟩ := Fin.ext (by
        dsimp only [j₁]; have h2m : j₀.1 + 1 = 2 * m := by omega
        rw [h2m, Nat.mod_self])
      exact ⟨by rw [hj₁_0, hθ0, Real.cos_two_pi, Real.cos_zero],
             by rw [hj₁_0, hθ0, Real.sin_two_pi, Real.sin_zero]⟩
  have hsin_Δ : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hΔ_lt_pi
  have hsin_a : 0 < Real.sin (β - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_b : 0 < Real.sin (φ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have huaH : u j₀ ∈ facetNormals S := ((hu_surj (u j₀)).mpr ⟨j₀, rfl⟩).1
  have huaW : u j₀ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := ((hu_surj (u j₀)).mpr ⟨j₀, rfl⟩).2
  have hubH : u j₁ ∈ facetNormals S := ((hu_surj (u j₁)).mpr ⟨j₁, rfl⟩).1
  have hubW : u j₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := ((hu_surj (u j₁)).mpr ⟨j₁, rfl⟩).2
  have hua_ne : u j₀ ≠ 0 := facetNormal_ne_zero (by omega) huaH
  have hub_ne : u j₁ ≠ 0 := facetNormal_ne_zero (by omega) hubH
  have hj01_ne : j₀ ≠ j₁ := fun h => by
    have h1 := congrArg Fin.val h; dsimp only [j₁] at h1
    by_cases hlt : j₀.1 + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : j₀.1 + 1 = 2 * m := by omega
      rw [this, Nat.mod_self] at h1; omega
  let a : ℝ := ‖w‖ * Real.sin (β - φ) / (‖u j₀‖ * Real.sin (β - α))
  let b : ℝ := ‖w‖ * Real.sin (φ - α) / (‖u j₁‖ * Real.sin (β - α))
  have ha_pos : 0 < a := div_pos (mul_pos (norm_pos_iff.mpr hw_ne) hsin_a)
    (mul_pos (norm_pos_iff.mpr hua_ne) hsin_Δ)
  have hb_pos : 0 < b := div_pos (mul_pos (norm_pos_iff.mpr hw_ne) hsin_b)
    (mul_pos (norm_pos_iff.mpr hub_ne) hsin_Δ)
  obtain ⟨xr, hxr, _⟩ := hconsec j₀
  refine ⟨u j₀, u j₁, a, b, huaH, hubH, fun h => hj01_ne (hu_inj h), huaW, hubW, ⟨xr, hxr⟩,
    ha_pos, hb_pos, ?_⟩
  conv_lhs => rw [hcs_eq w hw_W hw_ne]
  conv_rhs => lhs; rhs; rw [hcs_eq (u j₀) huaW hua_ne]
  conv_rhs => rhs; rhs; rw [hcs_eq (u j₁) hubW hub_ne]
  rw [← hθ_eq j₀, ← hθ_eq j₁, ← hβ_trig.1, ← hβ_trig.2]
  change (‖w‖ * Real.cos φ) • e₁ + (‖w‖ * Real.sin φ) • e₂ =
    a • ((‖u j₀‖ * Real.cos α) • e₁ + (‖u j₀‖ * Real.sin α) • e₂) +
    b • ((‖u j₁‖ * Real.cos β) • e₁ + (‖u j₁‖ * Real.sin β) • e₂)
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : ‖w‖ * Real.cos φ = a * (‖u j₀‖ * Real.cos α) + b * (‖u j₁‖ * Real.cos β) := by
    dsimp only [a, b]
    have hu0 : ‖u j₀‖ ≠ 0 := norm_ne_zero_iff.mpr hua_ne
    have hu1 : ‖u j₁‖ ≠ 0 := norm_ne_zero_iff.mpr hub_ne
    have htrig : Real.cos φ * Real.sin (β - α) = Real.sin (β - φ) * Real.cos α + Real.sin (φ - α) * Real.cos β := by
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    field_simp [hu0, hu1, hsin_Δ.ne']
    nlinarith
  have h2 : ‖w‖ * Real.sin φ = a * (‖u j₀‖ * Real.sin α) + b * (‖u j₁‖ * Real.sin β) := by
    dsimp only [a, b]
    have hu0 : ‖u j₀‖ ≠ 0 := norm_ne_zero_iff.mpr hua_ne
    have hu1 : ‖u j₁‖ ≠ 0 := norm_ne_zero_iff.mpr hub_ne
    have htrig : Real.sin φ * Real.sin (β - α) = Real.sin (β - φ) * Real.sin α + Real.sin (φ - α) * Real.sin β := by
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    field_simp [hu0, hu1, hsin_Δ.ne']
    nlinarith
  rw [h1, h2, add_smul, add_smul]; abel

/-- Exposed face classification in `ℝ³`: for any nonzero `w` not collinear with any facet normal,
either `⟪w, ·⟫` has a unique maximizer on `S`, OR `w` lies in the 2D belt plane `span {u₁, u₂}`
of some nonempty ridge `relintRidge S u₁ u₂`. -/
lemma exposed_face_dim3_classify
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    {w : EuclideanSpace ℝ (Fin 3)} (hw_ne : w ≠ 0)
    (hw_ncoll : ∀ u ∈ facetNormals S, ∀ r : ℝ, w ≠ r • u) :
    (∃ s₀ ∈ S, ∀ s ∈ S, s ≠ s₀ → ⟪w, s⟫ < ⟪w, s₀⟫) ∨
    (∃ u₁ ∈ facetNormals S, ∃ u₂ ∈ facetNormals S, u₁ ≠ u₂ ∧
      (relintRidge S u₁ u₂).Nonempty ∧
      w ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (S : Set _) := interior_subset h0
    rw [hemp, Finset.coe_empty, convexHull_empty] at hmem; exact hmem
  obtain ⟨s_max, hs_max, hmax_ge⟩ := S.exists_max_image (fun s => ⟪w, s⟫) hS_ne
  let M : ℝ := ⟪w, s_max⟫
  let St : Finset (EuclideanSpace ℝ (Fin 3)) := S.filter (fun s => ⟪w, s⟫ = M)
  have hSt_ne : St.Nonempty := ⟨s_max, Finset.mem_filter.mpr ⟨hs_max, rfl⟩⟩
  have hSt_card : (0 : ℝ) < (St.card : ℝ) := Nat.cast_pos.mpr hSt_ne.card_pos
  let xm : EuclideanSpace ℝ (Fin 3) := ((St.card : ℝ)⁻¹) • ∑ s ∈ St, s
  have hxm_P : xm ∈ convexHull ℝ (S : Set _) := by
    dsimp only [xm]; rw [Finset.smul_sum]
    refine (convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))).sum_mem (fun _ _ => inv_nonneg.mpr hSt_card.le) ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSt_card.ne']
    · intro s hs; exact subset_convexHull ℝ (s := (S : Set (EuclideanSpace ℝ (Fin 3)))) (Finset.mem_coe.mpr (Finset.mem_filter.mp hs).1)
  have hxm_M : ⟪w, xm⟫ = M := by
    dsimp only [xm]; rw [inner_smul_right, inner_sum]
    have hsum : ∑ s ∈ St, ⟪w, s⟫ = (St.card : ℝ) * M := by
      rw [Finset.sum_congr rfl (fun s hs => (Finset.mem_filter.mp hs).2), Finset.sum_const, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ hSt_card.ne']
  have hmax_P : ∀ x ∈ convexHull ℝ (S : Set _), ⟪w, x⟫ ≤ M := by
    intro x hx
    have hsub : convexHull ℝ (S : Set _) ⊆ {y : EuclideanSpace ℝ (Fin 3) | ⟪w, y⟫ ≤ M} := by
      apply convexHull_min
      · intro s hs; exact hmax_ge s (Finset.mem_coe.mp hs)
      · exact convex_halfSpace_le (innerSL ℝ w).isLinear M
    exact hsub hx
  let A : Finset (EuclideanSpace ℝ (Fin 3)) := activeNormals S xm
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (A : Set (EuclideanSpace ℝ (Fin 3)))
  have hw_orth_perp : ∀ y : EuclideanSpace ℝ (Fin 3), (∀ u ∈ A, ⟪u, y⟫ = 0) → ⟪w, y⟫ = 0 := by
    intro y hy
    let Hother := (facetNormals S) \ A
    have hgap : ∃ δ > 0, ∀ u ∈ Hother, ⟪u, xm⟫ ≤ 1 - δ := by
      by_cases hemp : Hother.Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := Hother.exists_min_image (fun u => 1 - ⟪u, xm⟫) hemp
        have hu₀H := (Finset.mem_sdiff.mp hu₀).1
        have hu₀nA := (Finset.mem_sdiff.mp hu₀).2
        have hlt : ⟪u₀, xm⟫ < 1 := lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hxm_P u₀ hu₀H)
          (fun heq => hu₀nA (mem_activeNormals.mpr ⟨hu₀H, heq⟩))
        exact ⟨1 - ⟪u₀, xm⟫, by linarith, fun u hu => by linarith [hmin u hu]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, zero_lt_one, fun u hu => by rw [hemp] at hu; exact (Finset.notMem_empty _ hu).elim⟩
    obtain ⟨δ, hδ, hgap⟩ := hgap
    set K : ℝ := (∑ u ∈ facetNormals S, ‖u‖) * ‖y‖ + 1
    have hK : 0 < K := by
      have : 0 ≤ ∑ u ∈ facetNormals S, ‖u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have := mul_nonneg this (norm_nonneg y); linarith
    let ε : ℝ := δ / (2 * K)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hmem_pm : ∀ sgn : ℝ, |sgn| = 1 → xm + (sgn * ε) • y ∈ convexHull ℝ (S : Set _) := by
      intro sgn hsgn
      rw [mem_convexHull_iff_facetNormals h0]; intro u hu
      rw [inner_add_right, inner_smul_right u y]
      by_cases huA : u ∈ A
      · rw [hy u huA, mul_zero, add_zero]; exact ((mem_activeNormals.mp huA).2).le
      · have huO : u ∈ Hother := Finset.mem_sdiff.mpr ⟨hu, huA⟩
        have h1 : |sgn * ε * ⟪u, y⟫| ≤ δ / 2 := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
          have hle1 : |⟪u, y⟫| ≤ ‖u‖ * ‖y‖ := abs_real_inner_le_norm u y
          have hle2 : ‖u‖ ≤ ∑ u' ∈ facetNormals S, ‖u'‖ :=
            Finset.single_le_sum (f := fun u' => ‖u'‖) (fun _ _ => norm_nonneg _) hu
          have hle3 : ‖u‖ * ‖y‖ ≤ K := by nlinarith [norm_nonneg y]
          calc ε * |⟪u, y⟫| ≤ ε * K := mul_le_mul_of_nonneg_left (le_trans hle1 hle3) hε.le
            _ = δ / 2 := by dsimp only [ε]; field_simp [hK.ne']
        have h2 : sgn * ε * ⟪u, y⟫ ≤ δ / 2 := le_trans (le_abs_self _) h1
        linarith [hgap u huO]
    have hp := hmax_P (xm + (1 * ε) • y) (hmem_pm 1 (by norm_num))
    have hm := hmax_P (xm + ((-1) * ε) • y) (hmem_pm (-1) (by norm_num))
    rw [inner_add_right, inner_smul_right w y, hxm_M] at hp hm
    nlinarith
  have hw_U : w ∈ U := by
    have hmem_oo : w ∈ Uᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm]
      exact hw_orth_perp y fun u hu => hy u (Submodule.subset_span (Finset.mem_coe.mpr hu))
    rwa [Submodule.orthogonal_orthogonal] at hmem_oo
  have hfr_le : Module.finrank ℝ U ≤ 3 := by
    calc Module.finrank ℝ U ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.finrank_le U
      _ = 3 := finrank_euclideanSpace_fin
  by_cases hfr3 : Module.finrank ℝ U = 3
  · left
    have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hfr3, finrank_euclideanSpace_fin])
    have hSt_sub : ∀ s ∈ St, s = xm := by
      intro s hs
      have hu_eq : ∀ u ∈ A, ⟪u, s⟫ = 1 := by
        intro u hu
        have huH := (mem_activeNormals.mp hu).1
        have h1 : ⟪u, xm⟫ = 1 := (mem_activeNormals.mp hu).2
        have hall_le : ∀ s' ∈ St, ⟪u, s'⟫ ≤ 1 := fun s' hs' =>
          (mem_facetNormals.mp huH).1 s' (Finset.mem_filter.mp hs').1
        by_contra hne1
        have hlt : ⟪u, s⟫ < 1 := lt_of_le_of_ne (hall_le s hs) hne1
        have hsum_lt : ∑ s' ∈ St, ⟪u, s'⟫ < ∑ _s' ∈ St, (1 : ℝ) :=
          Finset.sum_lt_sum hall_le ⟨s, hs, hlt⟩
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
        have hxm_eq : ⟪u, xm⟫ = (St.card : ℝ)⁻¹ * ∑ s' ∈ St, ⟪u, s'⟫ := by
          dsimp only [xm]; rw [inner_smul_right, inner_sum]
        rw [hxm_eq] at h1
        have hsum_eq : ∑ s' ∈ St, ⟪u, s'⟫ = (St.card : ℝ) := by
          field_simp [hSt_card.ne'] at h1; linarith
        linarith
      have horth : ∀ v ∈ U, ⟪v, s - xm⟫ = 0 := by
        intro v hv
        refine Submodule.span_induction (fun u hu => ?_) (inner_zero_left _)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha => by rw [inner_smul_left, conj_trivial, ha, mul_zero]) hv
        rw [inner_sub_right, hu_eq u (Finset.mem_coe.mp hu), (mem_activeNormals.mp (Finset.mem_coe.mp hu)).2, sub_self]
      have hself : ⟪s - xm, s - xm⟫ = 0 := horth (s - xm) (hU_top ▸ Submodule.mem_top)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    refine ⟨s_max, hs_max, fun s hs hne => ?_⟩
    have hle := hmax_ge s hs
    exact lt_of_le_of_ne hle fun heq => hne <|
      (hSt_sub s (Finset.mem_filter.mpr ⟨hs, heq⟩)).trans (hSt_sub s_max (Finset.mem_filter.mpr ⟨hs_max, rfl⟩)).symm
  · right
    have hfr0 : Module.finrank ℝ U ≠ 0 := by
      intro h0'
      have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp h0'
      rw [hUbot, Submodule.mem_bot] at hw_U; exact hw_ne hw_U
    have hfr1 : Module.finrank ℝ U ≠ 1 := by
      intro h1'
      have hA_ne : A.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hUbot : U = ⊥ := by dsimp only [U]; rw [hemp, Finset.coe_empty, Submodule.span_empty]
        rw [hUbot, finrank_bot] at h1'; omega
      obtain ⟨u₁, hu₁A⟩ := hA_ne
      have hu₁H := (mem_activeNormals.mp hu₁A).1
      have hle : Submodule.span ℝ ({u₁} : Set _) ≤ U :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hu₁A))
      have hfr_u1 : Module.finrank ℝ (Submodule.span ℝ ({u₁} : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
        finrank_span_singleton (facetNormal_ne_zero (by omega) hu₁H)
      have heq_U : Submodule.span ℝ ({u₁} : Set _) = U :=
        Submodule.eq_of_le_of_finrank_eq hle (by omega)
      rw [← heq_U, Submodule.mem_span_singleton] at hw_U
      obtain ⟨r, hr⟩ := hw_U
      exact hw_ncoll u₁ hu₁H r hr.symm
    have hfr2 : Module.finrank ℝ U = 2 := by omega
    obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℝ (A : Set (EuclideanSpace ℝ (Fin 3)))
    have hB_fin : B.Finite := A.finite_toSet.subset hB_sub
    let _ : Fintype B := hB_fin.fintype
    have hB_card : Fintype.card B = 2 := by
      have hfr_B : Module.finrank ℝ (Submodule.span ℝ B) = Fintype.card B := by
        have := finrank_span_eq_card hB_li
        rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at this
      rw [← hfr_B, hB_span]; exact hfr2
    let eB : Fin 2 ≃ B := (Fintype.equivOfCardEq hB_card).symm
    let u₁ : EuclideanSpace ℝ (Fin 3) := (eB 0).1
    let u₂ : EuclideanSpace ℝ (Fin 3) := (eB 1).1
    have hu₁A : u₁ ∈ A := Finset.mem_coe.mp (hB_sub (eB 0).2)
    have hu₂A : u₂ ∈ A := Finset.mem_coe.mp (hB_sub (eB 1).2)
    have hu₁H := (mem_activeNormals.mp hu₁A).1
    have hu₂H := (mem_activeNormals.mp hu₂A).1
    have h12 : u₁ ≠ u₂ := fun h => by
      have h01 : eB 0 = eB 1 := Subtype.ext h
      have := eB.injective h01; exact (by decide : (0 : Fin 2) ≠ 1) this
    have hB_eq : B = {u₁, u₂} := by
      ext x; constructor
      · intro hx
        obtain ⟨i, hi⟩ := eB.surjective ⟨x, hx⟩
        fin_cases i
        · left; exact (congrArg Subtype.val hi).symm
        · right; exact (congrArg Subtype.val hi).symm
      · rintro (rfl | rfl)
        · exact (eB 0).2
        · exact (eB 1).2
    have hU_eq : Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) = U := by
      rw [← hB_eq, hB_span]
    have hpair := active_eq_pair_of_finrank_two (by omega) hu₁A hu₂A h12 fun u hu => by
      rw [hU_eq]; exact Submodule.subset_span (Finset.mem_coe.mpr hu)
    have hxm_ridge : xm ∈ relintRidge S u₁ u₂ := by
      refine ⟨hxm_P, (mem_activeNormals.mp hu₁A).2, (mem_activeNormals.mp hu₂A).2, fun u' hu' hne1 hne2 => ?_⟩
      refine lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hxm_P u' hu') fun heq => ?_
      rcases hpair u' (mem_activeNormals.mpr ⟨hu', heq⟩) with rfl | rfl
      · exact hne1 rfl
      · exact hne2 rfl
    exact ⟨u₁, hu₁H, u₂, hu₂H, h12, ⟨xm, hxm_ridge⟩, hU_eq.symm ▸ hw_U⟩

/- ### Part 5B: Linear Pencil Zonotope Theorem, 3D Voronoi Metric, and Main Close -/

/-- Extract the finite set `Z` of pairwise non-collinear half-edge (zone) vectors of a centered
3D face-to-face parallelohedron, one per distinct ridge belt plane. -/
lemma exists_zone_vectors_dim3
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))))
    {c v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hv_shift : ∀ u ∈ facetNormals S, ∀ x,
      x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u))
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u)) :
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ z ∈ Z, z ≠ 0) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ r : ℝ, z₂ ≠ r • z₁) ∧
      (∀ z ∈ Z, ∃ u₁ ∈ facetNormals S, ∃ u₂ ∈ facetNormals S, u₁ ≠ u₂ ∧
        (relintRidge S u₁ u₂).Nonempty ∧ ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0) ∧
      (∀ u₁ ∈ facetNormals S, ∀ u₂ ∈ facetNormals S, u₁ ≠ u₂ → (relintRidge S u₁ u₂).Nonempty →
        ∃ z ∈ Z, ∃ m : EuclideanSpace ℝ (Fin 3),
          ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0 ∧
          ∀ x : EuclideanSpace ℝ (Fin 3),
            (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
            ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z) := by
  classical
  let R : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    ((facetNormals S) ×ˢ (facetNormals S)).filter (fun p => p.1 ≠ p.2 ∧ (relintRidge S p.1 p.2).Nonempty)
  let planeOf : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun p => Submodule.span ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 3)))
  let Planes : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := R.image planeOf
  have hrep : ∀ W ∈ Planes, ∃ (u₁ u₂ x₀ m z : EuclideanSpace ℝ (Fin 3)),
      u₁ ∈ facetNormals S ∧ u₂ ∈ facetNormals S ∧ u₁ ≠ u₂ ∧
      x₀ ∈ relintRidge S u₁ u₂ ∧
      Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) = W ∧
      z ≠ 0 ∧ ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
        ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z) := by
    intro W hW
    obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp hW
    have hp1 : p.1 ∈ facetNormals S := (Finset.mem_product.mp (Finset.mem_filter.mp hpR).1).1
    have hp2 : p.2 ∈ facetNormals S := (Finset.mem_product.mp (Finset.mem_filter.mp hpR).1).2
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpR).2.1
    obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hpR).2.2
    obtain ⟨m, z, hz_ne, hz1, hz2, hseg⟩ := ridge_segment_dim3 h0 hp1 hp2 hne hx₀
    exact ⟨p.1, p.2, x₀, m, z, hp1, hp2, hne, hx₀, rfl, hz_ne, hz1, hz2, hseg⟩
  let zOf : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) := fun W =>
    if h : W ∈ Planes then (hrep W h).choose_spec.choose_spec.choose_spec.choose_spec.choose else 0
  let Z : Finset (EuclideanSpace ℝ (Fin 3)) := Planes.image zOf
  have hW_orth : ∀ W ∈ Planes, ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ W ↔ ⟪w, zOf W⟫ = 0 := by
    intro W hW w
    set u₁ := (hrep W hW).choose
    set u₂ := (hrep W hW).choose_spec.choose
    set x₀ := (hrep W hW).choose_spec.choose_spec.choose
    set m := (hrep W hW).choose_spec.choose_spec.choose_spec.choose
    set z := (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hsp := (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hz_eq : zOf W = z := dif_pos hW
    rw [hz_eq, ← hsp.2.2.2.2.1]
    have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero (by omega) hsp.1
    have hns : ∀ r : ℝ, u₂ ≠ r • u₁ := by
      intro r hr
      have h1 : ⟪u₁, x₀⟫ = 1 := hsp.2.2.2.1.2.1
      have h2 : ⟪u₂, x₀⟫ = 1 := hsp.2.2.2.1.2.2.1
      rw [hr, inner_smul_left, conj_trivial, h1, mul_one] at h2
      rw [h2, one_smul] at hr; exact hsp.2.2.1 hr.symm
    have hcr_ne : cross3 u₁ u₂ ≠ 0 := cross3_ne_zero_of_not_smul hu₁_ne hns
    have hz_cr : z = (⟪cross3 u₁ u₂, z⟫ / ‖cross3 u₁ u₂‖ ^ 2) • cross3 u₁ u₂ :=
      orth_eq_smul_cross3 hcr_ne hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1
    have hsc_ne : ⟪cross3 u₁ u₂, z⟫ / ‖cross3 u₁ u₂‖ ^ 2 ≠ 0 := fun h0' => by
      rw [h0', zero_smul] at hz_cr; exact hsp.2.2.2.2.2.1 hz_cr
    rw [mem_span_pair_iff_inner_cross3_eq_zero hu₁_ne hns, hz_cr, inner_smul_right,
      real_inner_comm (cross3 u₁ u₂) w]
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hsc_ne⟩
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hz
    rw [show zOf W = _ from dif_pos hW]
    exact (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  · intro z₁ hz₁ z₂ hz₂ hne r hr
    obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hz₂
    have hr0 : r ≠ 0 := fun h0' => by
      rw [h0', zero_smul] at hr
      have hnz : zOf W₂ ≠ 0 := by
        rw [show zOf W₂ = _ from dif_pos hW₂]
        exact (hrep W₂ hW₂).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      exact hnz hr
    have hWeq : W₁ = W₂ := by
      ext w
      rw [hW_orth W₁ hW₁ w, hW_orth W₂ hW₂ w, hr, inner_smul_right]
      exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hr0⟩
    exact hne (congrArg zOf hWeq)
  · intro z hz
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hz
    have hz_eq : zOf W = (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose := dif_pos hW
    have hsp := (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    rw [hz_eq]
    exact ⟨_, hsp.1, _, hsp.2.1, hsp.2.2.1, ⟨_, hsp.2.2.2.1⟩, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩
  · intro u₁ hu₁ u₂ hu₂ hne ⟨x₀', hx₀'⟩
    have hpR : (u₁, u₂) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hne, ⟨x₀', hx₀'⟩⟩
    let W := planeOf (u₁, u₂)
    have hW : W ∈ Planes := Finset.mem_image.mpr ⟨(u₁, u₂), hpR, rfl⟩
    have hzZ : zOf W ∈ Z := Finset.mem_image.mpr ⟨W, hW, rfl⟩
    have hz_eq : zOf W = (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose := dif_pos hW
    have hsp := (hrep W hW).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hu₁W : u₁ ∈ Submodule.span ℝ ({(hrep W hW).choose, (hrep W hW).choose_spec.choose} : Set _) := by
      rw [hsp.2.2.2.2.1]; exact Submodule.subset_span (Set.mem_insert _ _)
    have hu₂W : u₂ ∈ Submodule.span ℝ ({(hrep W hW).choose, (hrep W hW).choose_spec.choose} : Set _) := by
      rw [hsp.2.2.2.2.1]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨m', hm'⟩ := belt_ridges_equal_half_edge hS_symm h0 b hcov hdisj hc_rel hv_eq hv_symm
      hv_shift hrelint_shift hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.2.1
      hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2 hu₁ hu₂ hne hx₀' hu₁W hu₂W
    refine ⟨zOf W, hzZ, m', (hW_orth W hW u₁).mp (Submodule.subset_span (Set.mem_insert _ _)),
      (hW_orth W hW u₂).mp (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), ?_⟩
    rw [hz_eq]; exact hm'

/-- Constancy of the unique maximizing vertex along a continuous linear-functional path `w(t)`
on any compact interval `[a, b]` where every `t` has a unique maximizer in `S`. -/
lemma pencil_vertex_const_on_Icc
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hw_cont : Continuous w)
    {a b : ℝ} (hab : a ≤ b)
    (huniq : ∀ t ∈ Icc a b, ∃ s₀ ∈ S, ∀ s ∈ S, s ≠ s₀ → ⟪w t, s⟫ < ⟪w t, s₀⟫)
    {sₐ s_b : EuclideanSpace ℝ (Fin 3)} (hsₐ : sₐ ∈ S) (hs_b : s_b ∈ S)
    (hmax_a : ∀ s ∈ S, ⟪w a, s⟫ ≤ ⟪w a, sₐ⟫)
    (hmax_b : ∀ s ∈ S, ⟪w b, s⟫ ≤ ⟪w b, s_b⟫) : sₐ = s_b := by
  classical
  let C₁ : Set ℝ := Icc a b ∩ ⋂ s ∈ S, {t : ℝ | ⟪w t, s⟫ ≤ ⟪w t, sₐ⟫}
  let C₂ : Set ℝ := ⋃ s ∈ S.erase sₐ, (Icc a b ∩ ⋂ s' ∈ S, {t : ℝ | ⟪w t, s'⟫ ≤ ⟪w t, s⟫})
  have hC₁_cl : IsClosed C₁ :=
    isClosed_Icc.inter (isClosed_biInter fun s _ =>
      isClosed_le (hw_cont.inner continuous_const) (hw_cont.inner continuous_const))
  have hC₂_cl : IsClosed C₂ :=
    (S.erase sₐ).finite_toSet.isClosed_biUnion fun s _ =>
      isClosed_Icc.inter (isClosed_biInter fun s' _ =>
        isClosed_le (hw_cont.inner continuous_const) (hw_cont.inner continuous_const))
  have hC₁_mem : ∀ t, t ∈ C₁ ↔ t ∈ Icc a b ∧ ∀ s ∈ S, ⟪w t, s⟫ ≤ ⟪w t, sₐ⟫ := fun t => by
    simp only [C₁, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hcov : Icc a b ⊆ C₁ ∪ C₂ := by
    intro t ht
    obtain ⟨s₀, hs₀, hs₀_max⟩ := huniq t ht
    by_cases heq : s₀ = sₐ
    · left; subst heq
      rw [hC₁_mem]; refine ⟨ht, fun s hs => ?_⟩
      by_cases hss : s = s₀
      · rw [hss]
      · exact (hs₀_max s hs hss).le
    · right
      refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨heq, hs₀⟩) ?_
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨ht, fun s' hs' => ?_⟩
      by_cases hss : s' = s₀
      · rw [hss]
      · exact (hs₀_max s' hs' hss).le
  have hdisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rw [hC₁_mem] at ht₁
    obtain ⟨s₁, hs₁_er, ht_ab, hs₁_max⟩ := Set.mem_iUnion₂.mp ht₂
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hs₁_max
    obtain ⟨s₀, hs₀, hs₀_max⟩ := huniq t ht_ab
    have hsₐ_eq : sₐ = s₀ := by
      by_contra hne; linarith [hs₀_max sₐ hsₐ hne, ht₁.2 s₀ hs₀]
    have hs₁_eq : s₁ = s₀ := by
      by_contra hne; linarith [hs₀_max s₁ (Finset.mem_erase.mp hs₁_er).2 hne, hs₁_max s₀ hs₀]
    exact (Finset.mem_erase.mp hs₁_er).1 (hs₁_eq.trans hsₐ_eq.symm)
  have ha_C₁ : a ∈ C₁ := (hC₁_mem a).mpr ⟨⟨le_rfl, hab⟩, hmax_a⟩
  have hsub_C₁ : Icc a b ⊆ C₁ := by
    have hdisj' : Icc a b ∩ (C₁ ∩ C₂) = ∅ := Set.subset_empty_iff.mp fun t ⟨_, h1, h2⟩ =>
      Set.disjoint_left.mp hdisj h1 h2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_Icc (a := a) (b := b))
      C₁ C₂ hC₁_cl hC₂_cl hcov hdisj' with h | h
    · exact h
    · exact (Set.disjoint_left.mp hdisj ha_C₁ (h ⟨le_rfl, hab⟩)).elim
  have hb_C₁ : b ∈ C₁ := hsub_C₁ ⟨hab, le_rfl⟩
  obtain ⟨s₀, hs₀, hs₀_max⟩ := huniq b ⟨hab, le_rfl⟩
  have hsₐ_eq : sₐ = s₀ := by
    by_contra hne; linarith [hs₀_max sₐ hsₐ hne, ((hC₁_mem b).mp hb_C₁).2 s₀ hs₀]
  have hs_b_eq : s_b = s₀ := by
    by_contra hne; linarith [hs₀_max s_b hs_b hne, hmax_b s₀ hs₀]
  exact hsₐ_eq.trans hs_b_eq.symm

/-- Across a root `t₀` where `w(t₀) = w₁ + t₀ • w₂` exposes the 1D segment `{m + s • z | s ∈ [-1, 1]}`,
for all sufficiently small `ε > 0`, the unique maximizer of `w(t₀ ± ε)` on `S` is `m ± sgn(⟪w₂, z⟫) • z`. -/
lemma pencil_jump_across_root
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_ne : S.Nonempty)
    {w₁ w₂ m z : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hz_orth : ⟪w₁ + t₀ • w₂, z⟫ = 0) (hw₂z : ⟪w₂, z⟫ ≠ 0)
    (hseg_sub : ∀ s ∈ Icc (-1 : ℝ) 1, m + s • z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hmax_t0 : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))),
      ⟪w₁ + t₀ • w₂, x⟫ ≤ ⟪w₁ + t₀ • w₂, m⟫)
    (heq_t0 : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))),
      ⟪w₁ + t₀ • w₂, x⟫ = ⟪w₁ + t₀ • w₂, m⟫ ↔ ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z) :
    let sgn : ℝ := if 0 < ⟪w₂, z⟫ then 1 else -1
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (m + sgn • z ∈ S ∧ ∀ s ∈ S, s ≠ m + sgn • z →
        ⟪w₁ + (t₀ + ε) • w₂, s⟫ < ⟪w₁ + (t₀ + ε) • w₂, m + sgn • z⟫) ∧
      (m - sgn • z ∈ S ∧ ∀ s ∈ S, s ≠ m - sgn • z →
        ⟪w₁ + (t₀ - ε) • w₂, s⟫ < ⟪w₁ + (t₀ - ε) • w₂, m - sgn • z⟫) := by
  classical
  let w0 := w₁ + t₀ • w₂
  let M₀ := ⟪w0, m⟫
  let sgn : ℝ := if 0 < ⟪w₂, z⟫ then 1 else -1
  have hsgn_mul : sgn * ⟪w₂, z⟫ = |⟪w₂, z⟫| := by
    dsimp only [sgn]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : ⟪w₂, z⟫ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw₂z
      rw [neg_one_mul, abs_of_neg hneg]
  have hsgn_mem : sgn ∈ Icc (-1 : ℝ) 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hnsgn_mem : -sgn ∈ Icc (-1 : ℝ) 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hp_P : m + sgn • z ∈ convexHull ℝ (S : Set _) := hseg_sub sgn hsgn_mem
  have hm_P : m - sgn • z ∈ convexHull ℝ (S : Set _) := by
    rw [sub_eq_add_neg, ← neg_smul]; exact hseg_sub (-sgn) hnsgn_mem
  let Sout := S.filter (fun s => ⟪w0, s⟫ < M₀)
  have hgap : ∃ γ > 0, ∀ s ∈ Sout, ⟪w0, s⟫ ≤ M₀ - γ := by
    by_cases hemp : Sout.Nonempty
    · obtain ⟨s₀, hs₀, hmin⟩ := Sout.exists_min_image (fun s => M₀ - ⟪w0, s⟫) hemp
      exact ⟨M₀ - ⟪w0, s₀⟫, by linarith [(Finset.mem_filter.mp hs₀).2],
        fun s hs => by linarith [hmin s hs]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, zero_lt_one, fun s hs => by rw [hemp] at hs; exact (Finset.notMem_empty _ hs).elim⟩
  obtain ⟨γ, hγ, hgap⟩ := hgap
  let K : ℝ := (∑ s ∈ S, |⟪w₂, s - m⟫|) + |⟪w₂, z⟫| + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ s ∈ S, |⟪w₂, s - m⟫| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := abs_nonneg ⟪w₂, z⟫; linarith
  refine ⟨γ / (2 * K), div_pos hγ (by positivity), fun ε hε hε_lt => ?_⟩
  have hside : ∀ (δ : ℝ) (c₀ : ℝ), δ * c₀ * ⟪w₂, z⟫ = |δ| * |⟪w₂, z⟫| → |δ| = ε →
      c₀ ∈ Icc (-1 : ℝ) 1 → m + c₀ • z ∈ convexHull ℝ (S : Set _) →
      m + c₀ • z ∈ S ∧ ∀ s ∈ S, s ≠ m + c₀ • z →
        ⟪w₁ + (t₀ + δ) • w₂, s⟫ < ⟪w₁ + (t₀ + δ) • w₂, m + c₀ • z⟫ := by
    intro δ c₀ hdc hδ_abs hc₀_mem htarget_P
    have hstrict : ∀ s ∈ S, s ≠ m + c₀ • z →
        ⟪w₁ + (t₀ + δ) • w₂, s⟫ < ⟪w₁ + (t₀ + δ) • w₂, m + c₀ • z⟫ := by
      intro s hs hne
      have hw_split : w₁ + (t₀ + δ) • w₂ = w0 + δ • w₂ := by dsimp only [w0]; module
      have hLHS : ⟪w₁ + (t₀ + δ) • w₂, s⟫ = ⟪w0, s⟫ + δ * ⟪w₂, s⟫ := by
        rw [hw_split, inner_add_left, inner_smul_left, conj_trivial]
      have hRHS : ⟪w₁ + (t₀ + δ) • w₂, m + c₀ • z⟫ = ⟪w0, m⟫ + δ * (⟪w₂, m⟫ + c₀ * ⟪w₂, z⟫) := by
        rw [hw_split, inner_add_left, inner_smul_left, conj_trivial,
          inner_add_right, inner_smul_right, hz_orth, mul_zero, add_zero,
          inner_add_right, inner_smul_right]
      rw [hLHS, hRHS]
      by_cases hlt : ⟪w0, s⟫ < M₀
      · have hsO : s ∈ Sout := Finset.mem_filter.mpr ⟨hs, hlt⟩
        have hle1 : |⟪w₂, s - m⟫| ≤ K := by
          have : |⟪w₂, s - m⟫| ≤ ∑ s' ∈ S, |⟪w₂, s' - m⟫| :=
            Finset.single_le_sum (f := fun s' => |⟪w₂, s' - m⟫|) (fun _ _ => abs_nonneg _) hs
          linarith [abs_nonneg ⟪w₂, z⟫]
        have hbound : δ * (⟪w₂, s⟫ - ⟪w₂, m⟫) < γ / 2 := by
          calc δ * (⟪w₂, s⟫ - ⟪w₂, m⟫) = δ * ⟪w₂, s - m⟫ := by rw [inner_sub_right]
            _ ≤ |δ * ⟪w₂, s - m⟫| := le_abs_self _
            _ = ε * |⟪w₂, s - m⟫| := by rw [abs_mul, hδ_abs]
            _ ≤ ε * K := mul_le_mul_of_nonneg_left hle1 hε.le
            _ < (γ / (2 * K)) * K := mul_lt_mul_of_pos_right hε_lt hK_pos
            _ = γ / 2 := by field_simp [hK_pos.ne']
        have hpos_z : 0 < δ * (c₀ * ⟪w₂, z⟫) := by
          rw [← mul_assoc, hdc, hδ_abs]; exact mul_pos hε (abs_pos.mpr hw₂z)
        have hgap_s := hgap s hsO
        dsimp only [M₀] at hgap_s
        nlinarith
      · have hs_P : s ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) :=
          subset_convexHull ℝ (s := (S : Set (EuclideanSpace ℝ (Fin 3)))) (Finset.mem_coe.mpr hs)
        have heqM : ⟪w0, s⟫ = M₀ := le_antisymm (hmax_t0 s hs_P) (not_lt.mp hlt)
        obtain ⟨c, hc_mem, rfl⟩ := (heq_t0 s hs_P).mp heqM
        have hc_ne : c ≠ c₀ := fun h => hne (by rw [h])
        rw [inner_add_right, inner_smul_right, hz_orth, mul_zero, add_zero,
          inner_add_right, inner_smul_right]
        have hlt_prod : δ * (c * ⟪w₂, z⟫) < δ * (c₀ * ⟪w₂, z⟫) := by
          rw [← mul_assoc, ← mul_assoc, hdc, hδ_abs]
          have hle_abs : δ * c * ⟪w₂, z⟫ ≤ |δ * c * ⟪w₂, z⟫| := le_abs_self _
          have habs_c : |c| ≤ 1 := abs_le.mpr hc_mem
          by_cases hcc : |c| < 1
          · calc δ * c * ⟪w₂, z⟫ ≤ |δ * c * ⟪w₂, z⟫| := hle_abs
              _ = ε * |c| * |⟪w₂, z⟫| := by rw [abs_mul, abs_mul, hδ_abs]
              _ < ε * 1 * |⟪w₂, z⟫| := by
                have := mul_lt_mul_of_pos_left hcc hε
                exact mul_lt_mul_of_pos_right this (abs_pos.mpr hw₂z)
              _ = ε * |⟪w₂, z⟫| := by ring
          · have habs1 : |c| = 1 := le_antisymm habs_c (not_lt.mp hcc)
            have hc0_abs : |c₀| = 1 := by
              have h1 : |δ * c₀ * ⟪w₂, z⟫| = |δ| * |⟪w₂, z⟫| := by
                rw [hdc, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
              rw [abs_mul, abs_mul] at h1
              have hpos : 0 < |δ| * |⟪w₂, z⟫| := mul_pos (by rw [hδ_abs]; exact hε) (abs_pos.mpr hw₂z)
              nlinarith
            have hneg : c = -c₀ := by
              rcases abs_eq (zero_le_one' ℝ) |>.mp habs1 with rfl | rfl <;>
                rcases abs_eq (zero_le_one' ℝ) |>.mp hc0_abs with rfl | rfl <;> first | exact (hc_ne rfl).elim | norm_num
            rw [hneg, mul_neg, neg_mul, hdc, hδ_abs]
            have hpos := mul_pos hε (abs_pos.mpr hw₂z); linarith
        linarith
    obtain ⟨s₀, hs₀, hmax_s₀⟩ := S.exists_max_image (fun s => ⟪w₁ + (t₀ + δ) • w₂, s⟫) hS_ne
    have hle_P : ∀ x ∈ convexHull ℝ (S : Set _), ⟪w₁ + (t₀ + δ) • w₂, x⟫ ≤ ⟪w₁ + (t₀ + δ) • w₂, s₀⟫ := by
      intro x hx
      have hsub : convexHull ℝ (S : Set _) ⊆ {y | ⟪w₁ + (t₀ + δ) • w₂, y⟫ ≤ ⟪w₁ + (t₀ + δ) • w₂, s₀⟫} :=
        convexHull_min (fun s hs => hmax_s₀ s (Finset.mem_coe.mp hs))
          (convex_halfSpace_le (innerSL ℝ (w₁ + (t₀ + δ) • w₂)).isLinear _)
      exact hsub hx
    have hs₀_eq : s₀ = m + c₀ • z := by
      by_contra hne
      linarith [hstrict s₀ hs₀ hne, hle_P (m + c₀ • z) htarget_P]
    exact ⟨hs₀_eq ▸ hs₀, hstrict⟩
  refine ⟨hside ε sgn (by rw [mul_assoc, hsgn_mul, abs_of_pos hε]) (abs_of_pos hε) hsgn_mem hp_P, ?_⟩
  have h2 := hside (-ε) (-sgn) (by
    rw [show (-ε) * (-sgn) * ⟪w₂, z⟫ = ε * (sgn * ⟪w₂, z⟫) by ring, hsgn_mul, abs_neg, abs_of_pos hε])
    (by rw [abs_neg, abs_of_pos hε]) hnsgn_mem (by rwa [neg_smul, ← sub_eq_add_neg])
  simpa only [← sub_eq_add_neg, neg_smul] using h2

/-- Finite-set telescoping on a real interval `[A, B]` over distinct roots `root : E → ℝ`. -/
lemma telescoping_on_roots
    {E : Type*} [AddCommGroup E]
    (Z : Finset (EuclideanSpace ℝ (Fin 3)))
    (root : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hroot_inj : Set.InjOn root (Z : Set (EuclideanSpace ℝ (Fin 3))))
    (v : ℝ → E) (jump : EuclideanSpace ℝ (Fin 3) → E)
    (hconst : ∀ a b : ℝ, a ≤ b → (∀ z ∈ Z, root z ∉ Icc a b) → v a = v b)
    (hjump : ∀ z ∈ Z, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      v (root z + ε) - v (root z - ε) = jump z) :
    ∀ A B : ℝ, A < B → (∀ z ∈ Z, root z ∈ Ioo A B) →
      v B - v A = ∑ z ∈ Z, jump z := by
  classical
  have hrec : ∀ (n : ℕ) (W : Finset (EuclideanSpace ℝ (Fin 3))), W.card = n →
      W ⊆ Z → ∀ A B : ℝ, A < B →
      (∀ z ∈ W, root z ∈ Ioo A B) → (∀ z ∈ Z, root z ∈ Icc A B → z ∈ W) →
      v B - v A = ∑ z ∈ W, jump z := by
    intro n
    induction n with
    | zero =>
      intro W hcard _ A B hAB _ hclosed
      have hW : W = ∅ := Finset.card_eq_zero.mp hcard
      subst hW
      have hno : ∀ z ∈ Z, root z ∉ Icc A B := fun z hz hmem =>
        Finset.notMem_empty z (hclosed z hz hmem)
      rw [hconst A B hAB.le hno, sub_self, Finset.sum_empty]
    | succ n ih =>
      intro W hcard hWZ A B hAB hW_in hclosed
      have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z₀, hz₀W, hmax_z₀⟩ := W.exists_max_image root hW_ne
      let W' := W.erase z₀
      have hW'_card : W'.card = n := by rw [Finset.card_erase_of_mem hz₀W, hcard]; omega
      have hW'_sub : W' ⊆ Z := (Finset.erase_subset z₀ W).trans hWZ
      have hz₀_in := hW_in z₀ hz₀W
      obtain ⟨ε₀, hε₀, hstep⟩ := hjump z₀ (hWZ hz₀W)
      by_cases hW'_ne : W'.Nonempty
      · obtain ⟨z₁, hz₁W', hmax_z₁⟩ := W'.exists_max_image root hW'_ne
        have hz₁_lt : root z₁ < root z₀ := lt_of_le_of_ne
          (hmax_z₀ z₁ (Finset.mem_erase.mp hz₁W').2)
          (fun heq => (Finset.mem_erase.mp hz₁W').1 (hroot_inj (hWZ (Finset.mem_erase.mp hz₁W').2) (hWZ hz₀W) heq))
        let M : ℝ := (root z₁ + root z₀) / 2
        have hA_M : A < M := by have := (hW_in z₁ (Finset.mem_erase.mp hz₁W').2).1; dsimp only [M]; linarith
        have hM_z0 : M < root z₀ := by dsimp only [M]; linarith
        have hz1_M : root z₁ < M := by dsimp only [M]; linarith
        let ε : ℝ := min (ε₀ / 2) (min ((B - root z₀) / 2) ((root z₀ - M) / 2))
        have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hz₀_in.2]) (by linarith))
        have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left (ε₀ / 2) _) (by linarith)
        have hε_B : root z₀ + ε ≤ B := by
          have h1 : ε ≤ (B - root z₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith [hz₀_in.2]
        have hε_M : M ≤ root z₀ - ε := by
          have h1 : ε ≤ (root z₀ - M) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
        have hR : v (root z₀ + ε) = v B := hconst (root z₀ + ε) B hε_B fun z hz hmem => by
          have h1 := hmem.1; have h2 := hmem.2
          have hzW : z ∈ W := hclosed z hz ⟨by linarith [hz₀_in.1], h2⟩
          linarith [hmax_z₀ z hzW]
        have hL : v M = v (root z₀ - ε) := hconst M (root z₀ - ε) hε_M fun z hz hmem => by
          have h1 := hmem.1; have h2 := hmem.2
          have hzW : z ∈ W := hclosed z hz ⟨by linarith, by linarith [hz₀_in.2]⟩
          by_cases hzz : z = z₀
          · rw [hzz] at h2; linarith
          · have hzW' : z ∈ W' := Finset.mem_erase.mpr ⟨hzz, hzW⟩
            linarith [hmax_z₁ z hzW']
        have hhi : v B - v M = jump z₀ := by rw [← hR, hL]; exact hstep ε hε_pos hε_lt
        have hlo : v M - v A = ∑ z ∈ W', jump z := ih W' hW'_card hW'_sub A M hA_M
          (fun z hz => ⟨(hW_in z (Finset.mem_erase.mp hz).2).1, lt_of_le_of_lt (hmax_z₁ z hz) hz1_M⟩)
          (fun z hz hmem => by
            have h1 := hmem.1; have h2 := hmem.2
            have hzW : z ∈ W := hclosed z hz ⟨h1, by linarith [hz₀_in.2]⟩
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at h2; linarith, hzW⟩)
        rw [← Finset.add_sum_erase W jump hz₀W, ← hhi, ← hlo]; abel
      · rw [Finset.not_nonempty_iff_eq_empty] at hW'_ne
        have hW_eq : W = {z₀} := by
          ext z; constructor
          · intro hz; rw [Finset.mem_singleton]; by_contra hne
            have : z ∈ W' := Finset.mem_erase.mpr ⟨hne, hz⟩
            rw [hW'_ne] at this; exact Finset.notMem_empty _ this
          · intro hz; rw [Finset.mem_singleton] at hz; rwa [hz]
        let ε : ℝ := min (ε₀ / 2) (min ((B - root z₀) / 2) ((root z₀ - A) / 2))
        have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hz₀_in.2]) (by linarith [hz₀_in.1]))
        have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left (ε₀ / 2) _) (by linarith)
        have hε_B : root z₀ + ε ≤ B := by
          have h1 : ε ≤ (B - root z₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith [hz₀_in.2]
        have hε_A : A ≤ root z₀ - ε := by
          have h1 : ε ≤ (root z₀ - A) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [hz₀_in.1]
        have hR : v (root z₀ + ε) = v B := hconst (root z₀ + ε) B hε_B fun z hz hmem => by
          have h1 := hmem.1; have h2 := hmem.2
          have hzW : z ∈ W := hclosed z hz ⟨by linarith [hz₀_in.1], h2⟩
          rw [hW_eq, Finset.mem_singleton] at hzW; rw [hzW] at h1; linarith
        have hL : v A = v (root z₀ - ε) := hconst A (root z₀ - ε) hε_A fun z hz hmem => by
          have h1 := hmem.1; have h2 := hmem.2
          have hzW : z ∈ W := hclosed z hz ⟨h1, by linarith [hz₀_in.2]⟩
          rw [hW_eq, Finset.mem_singleton] at hzW; rw [hzW] at h2; linarith
        rw [hW_eq, Finset.sum_singleton, ← hR, hL]
        exact hstep ε hε_pos hε_lt
  intro A B hAB hZ_in
  exact hrec Z.card Z rfl Subset.rfl A B hAB hZ_in (fun _ hz _ => hz)

/-- Generic-direction 3D Zonotope Support Function Theorem via the Linear Pencil `w(t) = w₁ + t • w₂`. -/
lemma support_eq_zonotope_generic_dim3
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    {c v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_nz : ∀ z ∈ Z, z ≠ 0)
    (hZ_ns : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ r : ℝ, z₂ ≠ r • z₁)
    (hZ_belt : ∀ z ∈ Z, ∃ u₁ ∈ facetNormals S, ∃ u₂ ∈ facetNormals S, u₁ ≠ u₂ ∧
      (relintRidge S u₁ u₂).Nonempty ∧ ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0)
    (hZ_ridge : ∀ u₁ ∈ facetNormals S, ∀ u₂ ∈ facetNormals S, u₁ ≠ u₂ → (relintRidge S u₁ u₂).Nonempty →
      ∃ z ∈ Z, ∃ m : EuclideanSpace ℝ (Fin 3),
        ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
          ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z)
    {w₂ : EuclideanSpace ℝ (Fin 3)}
    (hw₂_z : ∀ z ∈ Z, ⟪w₂, z⟫ ≠ 0)
    (hw₂_S : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ⟪w₂, s₁ - s₂⟫ ≠ 0) :
    (∀ s ∈ S, ⟪w₂, s⟫ ≤ ∑ z ∈ Z, |⟪w₂, z⟫|) ∧
    (∃ s ∈ S, ⟪w₂, s⟫ = ∑ z ∈ Z, |⟪w₂, z⟫|) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (S : Set _) := interior_subset h0
    rw [hemp, Finset.coe_empty, convexHull_empty] at hmem; exact hmem
  have hw₂_ncoll : ∀ u ∈ facetNormals S, ∀ r : ℝ, w₂ ≠ r • u := by
      intro u hu r hr
      have hspan := (mem_facetNormals.mp hu).2
      have hex2 : ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ⟪u, s₁⟫ = 1 ∧ ⟪u, s₂⟫ = 1 := by
        let T := S.filter (fun s => ⟪u, s⟫ = 1)
        have hT_card : 2 ≤ T.card := by
          by_contra hlt; push Not at hlt
          have hT_eq : (T : Set (EuclideanSpace ℝ (Fin 3))) = {s | s ∈ S ∧ ⟪u, s⟫ = 1} := by
            ext s; simp [T]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : T.card ≤ 1) with hc0 | hc1
          · have hTe : T = ∅ := Finset.card_eq_zero.mp hc0
            rw [hTe, Finset.coe_empty] at hT_eq
            rw [← hT_eq, Submodule.span_empty] at hspan
            have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 0 := by
              rw [← finrank_top ℝ, ← hspan, finrank_bot]
            rw [finrank_euclideanSpace_fin] at hdim; omega
          · obtain ⟨s₁, hs₁_eq⟩ := Finset.card_eq_one.mp hc1
            rw [hs₁_eq, Finset.coe_singleton] at hT_eq
            rw [← hT_eq] at hspan
            by_cases hs10 : s₁ = 0
            · rw [hs10, Submodule.span_zero_singleton] at hspan
              have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 0 := by
                rw [← finrank_top ℝ, ← hspan, finrank_bot]
              rw [finrank_euclideanSpace_fin] at hdim; omega
            · have hfr : Module.finrank ℝ (Submodule.span ℝ ({s₁} : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
                finrank_span_singleton hs10
              rw [hspan, finrank_top, finrank_euclideanSpace_fin] at hfr; omega
        obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        exact ⟨s₁, (Finset.mem_filter.mp hs₁).1, s₂, (Finset.mem_filter.mp hs₂).1, hne,
          (Finset.mem_filter.mp hs₁).2, (Finset.mem_filter.mp hs₂).2⟩
      obtain ⟨s₁, hs₁, s₂, hs₂, hne, h1, h2⟩ := hex2
      apply hw₂_S s₁ hs₁ s₂ hs₂ hne
      rw [hr, inner_smul_left, conj_trivial, inner_sub_right, h1, h2, sub_self, mul_zero]
  let N_roots : Finset (EuclideanSpace ℝ (Fin 3)) :=
    ((Z ×ˢ Z).filter (fun p => p.1 ≠ p.2)).image (fun p => ⟪w₂, p.2⟫ • p.1 - ⟪w₂, p.1⟫ • p.2)
  let N_facets : Finset (EuclideanSpace ℝ (Fin 3)) :=
    (facetNormals S).image (fun u => cross3 u w₂)
  let N₁ : Finset (EuclideanSpace ℝ (Fin 3)) := N_roots ∪ N_facets
  have hN₁_nz : ∀ n ∈ N₁, n ≠ 0 := by
    intro n hn
    rcases Finset.mem_union.mp hn with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hne := (Finset.mem_filter.mp hp).2
      intro h0'
      have heq : ⟪w₂, p.2⟫ • p.1 = ⟪w₂, p.1⟫ • p.2 := sub_eq_zero.mp h0'
      have h2ne : ⟪w₂, p.1⟫ ≠ 0 := hw₂_z p.1 hp1
      apply hZ_ns p.1 hp1 p.2 hp2 hne (⟪w₂, p.2⟫ / ⟪w₂, p.1⟫)
      calc p.2 = (⟪w₂, p.1⟫)⁻¹ • (⟪w₂, p.1⟫ • p.2) := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
        _ = (⟪w₂, p.1⟫)⁻¹ • (⟪w₂, p.2⟫ • p.1) := by rw [← heq]
        _ = (⟪w₂, p.2⟫ / ⟪w₂, p.1⟫) • p.1 := by rw [smul_smul]; congr 1; ring
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
      exact cross3_ne_zero_of_not_smul (facetNormal_ne_zero (by omega) hu) (hw₂_ncoll u hu)
  obtain ⟨w₁, _, hw₁_avoid⟩ := exists_not_orth_finset N₁ hN₁_nz 0 zero_lt_one
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => w₁ + t • w₂
  let root : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => -⟪w₁, z⟫ / ⟪w₂, z⟫
  have hroot_orth : ∀ z ∈ Z, ⟪w (root z), z⟫ = 0 := fun z hz => by
    dsimp only [w, root]
    rw [inner_add_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ (hw₂_z z hz)]; ring
  have hroot_iff : ∀ z ∈ Z, ∀ t : ℝ, ⟪w t, z⟫ = 0 ↔ t = root z := fun z hz t => by
    dsimp only [w, root]; rw [inner_add_left, inner_smul_left, conj_trivial]
    constructor
    · intro h; field_simp [hw₂_z z hz]; linarith
    · intro h; rw [h, div_mul_cancel₀ _ (hw₂_z z hz)]; ring
  have hroot_inj : Set.InjOn root (Z : Set _) := by
    intro z₁ hz₁ z₂ hz₂ heq; by_contra hne
    have hmem : ⟪w₂, z₂⟫ • z₁ - ⟪w₂, z₁⟫ • z₂ ∈ N₁ :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(z₁, z₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩, rfl⟩)
    apply hw₁_avoid _ hmem
    rw [real_inner_comm, inner_sub_right, inner_smul_right, inner_smul_right]
    dsimp only [root] at heq
    rw [div_eq_div_iff (hw₂_z z₁ hz₁) (hw₂_z z₂ hz₂)] at heq
    linarith
  have hw_ncoll : ∀ t : ℝ, ∀ u ∈ facetNormals S, ∀ r : ℝ, w t ≠ r • u := by
    intro t u hu r hEq
    have hmem : cross3 u w₂ ∈ N₁ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    apply hw₁_avoid (cross3 u w₂) hmem
    have h0' : ⟪cross3 u w₂, w t⟫ = 0 := by
      rw [hEq, inner_smul_right, real_inner_comm u (cross3 u w₂), inner_left_cross3, mul_zero]
    dsimp only [w] at h0'
    rw [inner_add_right, inner_smul_right, real_inner_comm w₂ (cross3 u w₂), inner_right_cross3,
      mul_zero, add_zero] at h0'
    exact h0'
  have hw_ne : ∀ t : ℝ, w t ≠ 0 := by
    intro t h0'
    have hH_ne : (facetNormals S).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hP_bd := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isBounded
      obtain ⟨R, hR⟩ := hP_bd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      let x : EuclideanSpace ℝ (Fin 3) := (|R| + 1) • EuclideanSpace.single 0 (1 : ℝ)
      have hxP : x ∈ convexHull ℝ (S : Set _) := by
        rw [mem_convexHull_iff_facetNormals h0]; intro u hu; rw [hemp] at hu; exact (Finset.notMem_empty _ hu).elim
      have hle := hR hxP; rw [Metric.mem_closedBall, dist_zero_right] at hle
      have hnx : ‖x‖ = |R| + 1 := by
        dsimp only [x]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      linarith [le_abs_self R]
    obtain ⟨u, hu⟩ := hH_ne
    exact hw_ncoll t u hu 0 (by rw [zero_smul]; exact h0')
  have huniq_away : ∀ t : ℝ, (∀ z ∈ Z, root z ≠ t) →
      ∃ s₀ ∈ S, ∀ s ∈ S, s ≠ s₀ → ⟪w t, s⟫ < ⟪w t, s₀⟫ := by
    intro t ht
    rcases exposed_face_dim3_classify h0 (hw_ne t) (hw_ncoll t) with huniq | ⟨u₁, hu₁, u₂, hu₂, hne, hridge, hw_W⟩
    · exact huniq
    · exfalso
      obtain ⟨z, hzZ, _, hzu1, hzu2, _⟩ := hZ_ridge u₁ hu₁ u₂ hu₂ hne hridge
      rw [Submodule.mem_span_pair] at hw_W
      obtain ⟨p, q, hpq⟩ := hw_W
      have horth : ⟪w t, z⟫ = 0 := by
        rw [← hpq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hzu1, hzu2]; ring
      exact ht z hzZ ((hroot_iff z hzZ t).mp horth).symm
  let vert : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    (S.exists_max_image (fun s => ⟪w t, s⟫) hS_ne).choose
  have hvert_mem : ∀ t : ℝ, vert t ∈ S := fun t =>
    (S.exists_max_image (fun s => ⟪w t, s⟫) hS_ne).choose_spec.1
  have hvert_max : ∀ t : ℝ, ∀ s ∈ S, ⟪w t, s⟫ ≤ ⟪w t, vert t⟫ := fun t =>
    (S.exists_max_image (fun s => ⟪w t, s⟫) hS_ne).choose_spec.2
  have hvert_eq_of_strict : ∀ {t : ℝ} {s₀ : EuclideanSpace ℝ (Fin 3)},
      s₀ ∈ S → (∀ s ∈ S, s ≠ s₀ → ⟪w t, s⟫ < ⟪w t, s₀⟫) → vert t = s₀ := by
    intro t s₀ hs₀ hstr
    by_contra hne
    linarith [hstr (vert t) (hvert_mem t) hne, hvert_max t s₀ hs₀]
  have hw_cont : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hconst : ∀ a b : ℝ, a ≤ b → (∀ z ∈ Z, root z ∉ Icc a b) → vert a = vert b := fun a b hab hno =>
    pencil_vertex_const_on_Icc hw_cont hab
      (fun t ht => huniq_away t fun z hz heq => hno z hz (heq ▸ ht))
      (hvert_mem a) (hvert_mem b) (hvert_max a) (hvert_max b)
  let jump : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z => (2 : ℝ) • ((if 0 < ⟪w₂, z⟫ then (1 : ℝ) else -1) • z)
  have hjump : ∀ z ∈ Z, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      vert (root z + ε) - vert (root z - ε) = jump z := by
    intro z hzZ
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12, ⟨xr, hxr⟩, hzu1, hzu2⟩ := hZ_belt z hzZ
    have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero (by omega) hu₁
    have hns12 : ∀ r : ℝ, u₂ ≠ r • u₁ := by
      intro r hr; have h1 := hxr.2.1; have h2 := hxr.2.2.1
      rw [hr, inner_smul_left, conj_trivial, h1, mul_one] at h2
      rw [h2, one_smul] at hr; exact hne12 hr.symm
    have hcr_ne : cross3 u₁ u₂ ≠ 0 := cross3_ne_zero_of_not_smul hu₁_ne hns12
    have hz_cr := orth_eq_smul_cross3 hcr_ne hzu1 hzu2
    have hsc_ne : ⟪cross3 u₁ u₂, z⟫ / ‖cross3 u₁ u₂‖ ^ 2 ≠ 0 := fun h0' => by
      rw [h0', zero_smul] at hz_cr; exact hZ_nz z hzZ hz_cr
    have hwt_W : w (root z) ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [mem_span_pair_iff_inner_cross3_eq_zero hu₁_ne hns12]
      have horth := hroot_orth z hzZ
      conv_lhs at horth => rhs; rw [hz_cr]
      rw [inner_smul_right, real_inner_comm (cross3 u₁ u₂) (w (root z))] at horth
      exact (mul_eq_zero.mp horth).resolve_left hsc_ne
    obtain ⟨ua, ub, a, b, hua, hub, hab_ne, huaW, hubW, hridge_ab, ha_pos, hb_pos, hwt_eq⟩ :=
      cone_pos_comb_of_belt hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift
        hu₁ hu₂ hne12 hxr (hw_ne (root z)) hwt_W (hw_ncoll (root z))
    obtain ⟨z', hz'Z, m, hz'a, hz'b, hseg_ab⟩ := hZ_ridge ua hua ub hub hab_ne hridge_ab
    have hz'_eq : z' = z := by
      by_contra hne'
      have hz'12 : ⟪u₁, z'⟫ = 0 ∧ ⟪u₂, z'⟫ = 0 := by
        have hua_ne : ua ≠ 0 := facetNormal_ne_zero (by omega) hua
        obtain ⟨xab, hxab⟩ := hridge_ab
        have hns_ab : ∀ r : ℝ, ub ≠ r • ua := by
          intro r hr; have h1 := hxab.2.1; have h2 := hxab.2.2.1
          rw [hr, inner_smul_left, conj_trivial, h1, mul_one] at h2
          rw [h2, one_smul] at hr; exact hab_ne hr.symm
        have hli_ab := li_pair_of_not_smul hua_ne hns_ab
        have hle_W : Submodule.span ℝ ({ua, ub} : Set _) ≤ Submodule.span ℝ ({u₁, u₂} : Set _) := by
          rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
        have hrg_ab : Set.range ![ua, ub] = ({ua, ub} : Set _) := by
          ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
        have hrg_12 : Set.range ![u₁, u₂] = ({u₁, u₂} : Set _) := by
          ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
        have hfr_eq : Module.finrank ℝ (Submodule.span ℝ ({ua, ub} : Set _)) =
            Module.finrank ℝ (Submodule.span ℝ ({u₁, u₂} : Set _)) := by
          rw [← hrg_ab, ← hrg_12, finrank_span_eq_card hli_ab,
            finrank_span_eq_card (li_pair_of_not_smul hu₁_ne hns12)]
        have hW_eq := Submodule.eq_of_le_of_finrank_eq hle_W hfr_eq
        have horth_W : ∀ u ∈ Submodule.span ℝ ({ua, ub} : Set _), ⟪u, z'⟫ = 0 := by
          intro u hu; rw [Submodule.mem_span_pair] at hu; obtain ⟨p, q, rfl⟩ := hu
          rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hz'a, hz'b]; ring
        exact ⟨horth_W u₁ (hW_eq ▸ Submodule.subset_span (Set.mem_insert _ _)),
          horth_W u₂ (hW_eq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
      have hz'_cr := orth_eq_smul_cross3 hcr_ne hz'12.1 hz'12.2
      apply hZ_ns z hzZ z' hz'Z (Ne.symm hne') (⟪cross3 u₁ u₂, z'⟫ / ⟪cross3 u₁ u₂, z⟫)
      conv_lhs => rw [hz'_cr]
      conv_rhs => rhs; rw [hz_cr]
      rw [smul_smul]; congr 1
      have hcz_ne : ⟪cross3 u₁ u₂, z⟫ ≠ 0 := fun h => hsc_ne (by rw [h, zero_div])
      have hcsq : ‖cross3 u₁ u₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hcr_ne)
      field_simp [hcz_ne, hcsq]
    rw [hz'_eq] at hz'a hz'b hseg_ab
    have hm_ab : m ∈ facet (convexHull ℝ (S : Set _)) ua ∧ m ∈ facet (convexHull ℝ (S : Set _)) ub :=
      (hseg_ab m).mpr ⟨0, by norm_num, by simp⟩
    have hm_val : ⟪w (root z), m⟫ = a + b := by
      rw [hwt_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        hm_ab.1.2, hm_ab.2.2]; ring
    have hmax_t0 : ∀ x ∈ convexHull ℝ (S : Set _), ⟪w (root z), x⟫ ≤ ⟪w (root z), m⟫ := by
      intro x hx
      have h1 : ⟪ua, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx ua hua
      have h2 : ⟪ub, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx ub hub
      rw [hm_val, hwt_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      nlinarith
    have heq_t0 : ∀ x ∈ convexHull ℝ (S : Set _),
        ⟪w (root z), x⟫ = ⟪w (root z), m⟫ ↔ ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z := by
      intro x hx
      rw [← hseg_ab x]; constructor
      · intro heq
        have h1 : ⟪ua, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx ua hua
        have h2 : ⟪ub, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx ub hub
        rw [hm_val, hwt_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial] at heq
        exact ⟨⟨hx, by nlinarith⟩, ⟨hx, by nlinarith⟩⟩
      · rintro ⟨h1, h2⟩
        rw [hm_val, hwt_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          h1.2, h2.2]; ring
    have hseg_sub : ∀ s ∈ Icc (-1 : ℝ) 1, m + s • z ∈ convexHull ℝ (S : Set _) := fun s hs =>
      ((hseg_ab (m + s • z)).mpr ⟨s, hs, rfl⟩).1.1
    obtain ⟨ε₀, hε₀, hstep⟩ := pencil_jump_across_root hS_ne (hroot_orth z hzZ) (hw₂_z z hzZ)
      hseg_sub hmax_t0 heq_t0
    refine ⟨ε₀, hε₀, fun ε hε hε_lt => ?_⟩
    obtain ⟨⟨hpS, hp_str⟩, ⟨hmS, hm_str⟩⟩ := hstep ε hε hε_lt
    rw [hvert_eq_of_strict hpS hp_str, hvert_eq_of_strict hmS hm_str]
    dsimp only [jump]; module
  obtain ⟨s_pos, hs_pos, hs_pos_max⟩ := S.exists_max_image (fun s => ⟪w₂, s⟫) hS_ne
  have hs_pos_str : ∀ s ∈ S, s ≠ s_pos → ⟪w₂, s⟫ < ⟪w₂, s_pos⟫ := fun s hs hne =>
    lt_of_le_of_ne (hs_pos_max s hs) fun heq => hw₂_S s hs s_pos hs_pos hne (by rw [inner_sub_right, heq, sub_self])
  have hns_pos_mem : -s_pos ∈ S := hS_symm s_pos hs_pos
  let gap_p : ℝ := if h : (S.erase s_pos).Nonempty then
    (S.erase s_pos).inf' h (fun s => ⟪w₂, s_pos⟫ - ⟪w₂, s⟫) else 1
  have hgap_p : 0 < gap_p := by
    dsimp only [gap_p]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; intro s hs
      linarith [hs_pos_str s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1]
    · exact zero_lt_one
  let M₁ : ℝ := (∑ s ∈ S, |⟪w₁, s⟫|) + 1
  let Rmax : ℝ := (∑ z ∈ Z, |root z|) + 1
  let T : ℝ := max (Rmax + 1) (2 * M₁ / gap_p + 1)
  have hT_pos : 0 < T := by
    have : 0 ≤ ∑ z ∈ Z, |root z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact lt_of_lt_of_le (by dsimp only [Rmax]; linarith) (le_max_left _ _)
  have hroots_in : ∀ z ∈ Z, root z ∈ Ioo (-T) T := fun z hz => by
    have hle : |root z| ≤ ∑ z' ∈ Z, |root z'| :=
      Finset.single_le_sum (f := fun z' => |root z'|) (fun _ _ => abs_nonneg _) hz
    have hT1 : Rmax + 1 ≤ T := le_max_left _ _
    have hbound : |root z| < T := by dsimp only [Rmax] at hT1; linarith
    exact abs_lt.mp hbound
  have hM₁_le : ∀ s ∈ S, |⟪w₁, s⟫| ≤ M₁ := fun s hs => by
    have : |⟪w₁, s⟫| ≤ ∑ s' ∈ S, |⟪w₁, s'⟫| :=
      Finset.single_le_sum (f := fun s' => |⟪w₁, s'⟫|) (fun _ _ => abs_nonneg _) hs
    dsimp only [M₁]; linarith
  have hM₁_pos : 0 < M₁ := by
    have : 0 ≤ ∑ s ∈ S, |⟪w₁, s⟫| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M₁]; linarith
  have hT_gap : 2 * M₁ < T * gap_p := by
    have h1 : 2 * M₁ / gap_p + 1 ≤ T := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hgap_p.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hgap_p.ne'] at h2; linarith
  have hvert_T : vert T = s_pos := hvert_eq_of_strict hs_pos fun s hs hne => by
    dsimp only [w]; rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hse : s ∈ S.erase s_pos := Finset.mem_erase.mpr ⟨hne, hs⟩
    have hdiff : gap_p ≤ ⟪w₂, s_pos⟫ - ⟪w₂, s⟫ := by
      dsimp only [gap_p]; rw [dif_pos ⟨s, hse⟩]
      exact Finset.inf'_le (fun s' => ⟪w₂, s_pos⟫ - ⟪w₂, s'⟫) hse
    have h1 := (abs_le.mp (hM₁_le s hs)).2
    have h2 := (abs_le.mp (hM₁_le s_pos hs_pos)).1
    nlinarith
  have hvert_nT : vert (-T) = -s_pos := hvert_eq_of_strict hns_pos_mem fun s hs hne => by
    dsimp only [w]; rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hne' : -s ≠ s_pos := fun h => hne (by rw [← h, neg_neg])
    have hse : -s ∈ S.erase s_pos := Finset.mem_erase.mpr ⟨hne', hS_symm s hs⟩
    have hdiff : gap_p ≤ ⟪w₂, s_pos⟫ - ⟪w₂, -s⟫ := by
      dsimp only [gap_p]; rw [dif_pos ⟨-s, hse⟩]
      exact Finset.inf'_le (fun s' => ⟪w₂, s_pos⟫ - ⟪w₂, s'⟫) hse
    rw [inner_neg_right] at hdiff
    have h1 := (abs_le.mp (hM₁_le s hs)).2
    have h2 := (abs_le.mp (hM₁_le (-s_pos) hns_pos_mem)).1
    rw [inner_neg_right] at h2
    rw [inner_neg_right, inner_neg_right]; nlinarith
  have htele := telescoping_on_roots Z root hroot_inj vert jump hconst hjump (-T) T (by linarith) hroots_in
  rw [hvert_T, hvert_nT, sub_neg_eq_add] at htele
  have hval_s_pos : ⟪w₂, s_pos⟫ = ∑ z ∈ Z, |⟪w₂, z⟫| := by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ⟪w₂, x⟫) htele
    rw [inner_add_right, inner_sum] at h2
    have hrhs : ∑ z ∈ Z, ⟪w₂, jump z⟫ = 2 * ∑ z ∈ Z, |⟪w₂, z⟫| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
      dsimp only [jump]; rw [inner_smul_right, inner_smul_right]
      split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (hw₂_z z hz))]
    rw [hrhs] at h2; linarith
  exact ⟨fun s hs => hval_s_pos ▸ hs_pos_max s hs, ⟨s_pos, hs_pos, hval_s_pos⟩⟩

/-- Core 3D Zonotope Support Function Theorem: for every `w ∈ ℝ³`, `max_{x ∈ P₀} ⟪w, x⟫ = ∑ z ∈ Z, |⟪w, z⟫|`. -/
lemma support_eq_zonotope_dim3
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    {c v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {Z : Finset (EuclideanSpace ℝ (Fin 3))}
    (hZ_nz : ∀ z ∈ Z, z ≠ 0)
    (hZ_ns : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ∀ r : ℝ, z₂ ≠ r • z₁)
    (hZ_belt : ∀ z ∈ Z, ∃ u₁ ∈ facetNormals S, ∃ u₂ ∈ facetNormals S, u₁ ≠ u₂ ∧
      (relintRidge S u₁ u₂).Nonempty ∧ ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0)
    (hZ_ridge : ∀ u₁ ∈ facetNormals S, ∀ u₂ ∈ facetNormals S, u₁ ≠ u₂ → (relintRidge S u₁ u₂).Nonempty →
      ∃ z ∈ Z, ∃ m : EuclideanSpace ℝ (Fin 3),
        ⟪u₁, z⟫ = 0 ∧ ⟪u₂, z⟫ = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          (x ∈ facet (convexHull ℝ (S : Set _)) u₁ ∧ x ∈ facet (convexHull ℝ (S : Set _)) u₂) ↔
          ∃ s ∈ Icc (-1 : ℝ) 1, x = m + s • z) :
    ∀ w : EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))), ⟪w, x⟫ ≤ ∑ z ∈ Z, |⟪w, z⟫|) ∧
      (∃ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))), ⟪w, x⟫ = ∑ z ∈ Z, |⟪w, z⟫|) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (S : Set _) := interior_subset h0
    rw [hemp, Finset.coe_empty, convexHull_empty] at hmem; exact hmem
  intro w
  obtain ⟨s₀, hs₀, hmax_s₀⟩ := S.exists_max_image (fun s => ⟪w, s⟫) hS_ne
  have hmax_eq : ⟪w, s₀⟫ = ∑ z ∈ Z, |⟪w, z⟫| := by
    by_contra hne
    let ε : ℝ := |⟪w, s₀⟫ - (∑ z ∈ Z, |⟪w, z⟫|)|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    let M : ℝ := (∑ s ∈ S, ‖s‖) + (∑ z ∈ Z, ‖z‖) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have : 0 ≤ ∑ z ∈ Z, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    let N_S : Finset (EuclideanSpace ℝ (Fin 3)) :=
      ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
    let N : Finset (EuclideanSpace ℝ (Fin 3)) := Z ∪ N_S
    have hN_nz : ∀ n ∈ N, n ≠ 0 := by
      intro n hn
      rcases Finset.mem_union.mp hn with hz | hs
      · exact hZ_nz n hz
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    obtain ⟨w', hw'_ball, hw'_avoid⟩ :=
      exists_not_orth_finset N hN_nz w (div_pos hε (show 0 < 3 * M by positivity))
    have hdist : ‖w' - w‖ < ε / (3 * M) := by rwa [Metric.mem_ball, dist_eq_norm] at hw'_ball
    have hw'_z : ∀ z ∈ Z, ⟪w', z⟫ ≠ 0 := fun z hz => by
      rw [real_inner_comm]; exact hw'_avoid z (Finset.mem_union_left _ hz)
    have hw'_S : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ⟪w', s₁ - s₂⟫ ≠ 0 := fun s₁ hs₁ s₂ hs₂ hne' => by
      rw [real_inner_comm]
      exact hw'_avoid (s₁ - s₂) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne'⟩, rfl⟩))
    obtain ⟨hgen_le, s', hs'S, hgen_eq⟩ := support_eq_zonotope_generic_dim3 hS_symm h0 hc_rel
      hv_eq hv_symm hrelint_shift hZ_nz hZ_ns hZ_belt hZ_ridge hw'_z hw'_S
    have hS_norm : ∀ s ∈ S, ‖s‖ ≤ M := fun s hs => by
      have : ‖s‖ ≤ ∑ s' ∈ S, ‖s'‖ := Finset.single_le_sum (f := fun s' => ‖s'‖) (fun _ _ => norm_nonneg _) hs
      have : 0 ≤ ∑ z ∈ Z, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hdiff_max : |⟪w', s'⟫ - ⟪w, s₀⟫| < ε / 3 := by
      have h1 : ⟪w', s'⟫ - ⟪w, s₀⟫ ≤ ‖w' - w‖ * ‖s'‖ := by
        calc ⟪w', s'⟫ - ⟪w, s₀⟫ ≤ ⟪w', s'⟫ - ⟪w, s'⟫ := by linarith [hmax_s₀ s' hs'S]
          _ = ⟪w' - w, s'⟫ := (inner_sub_left w' w s').symm
          _ ≤ ‖w' - w‖ * ‖s'‖ := real_inner_le_norm _ _
      have h2 : ⟪w, s₀⟫ - ⟪w', s'⟫ ≤ ‖w' - w‖ * ‖s₀‖ := by
        calc ⟪w, s₀⟫ - ⟪w', s'⟫ ≤ ⟪w, s₀⟫ - ⟪w', s₀⟫ := by linarith [hgen_le s₀ hs₀, hgen_eq]
          _ = ⟪w - w', s₀⟫ := (inner_sub_left w w' s₀).symm
          _ ≤ ‖w - w'‖ * ‖s₀‖ := real_inner_le_norm _ _
          _ = ‖w' - w‖ * ‖s₀‖ := by rw [norm_sub_rev]
      have hM1 : ‖w' - w‖ * ‖s'‖ < ε / 3 := by
        calc ‖w' - w‖ * ‖s'‖ ≤ ‖w' - w‖ * M := mul_le_mul_of_nonneg_left (hS_norm s' hs'S) (norm_nonneg _)
          _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_right hdist hM_pos
          _ = ε / 3 := by field_simp [hM_pos.ne']
      have hM2 : ‖w' - w‖ * ‖s₀‖ < ε / 3 := by
        calc ‖w' - w‖ * ‖s₀‖ ≤ ‖w' - w‖ * M := mul_le_mul_of_nonneg_left (hS_norm s₀ hs₀) (norm_nonneg _)
          _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_right hdist hM_pos
          _ = ε / 3 := by field_simp [hM_pos.ne']
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_sum : |(∑ z ∈ Z, |⟪w', z⟫|) - (∑ z ∈ Z, |⟪w, z⟫|)| < ε / 3 := by
      calc |(∑ z ∈ Z, |⟪w', z⟫|) - (∑ z ∈ Z, |⟪w, z⟫|)|
          = |∑ z ∈ Z, (|⟪w', z⟫| - |⟪w, z⟫|)| := by rw [Finset.sum_sub_distrib]
        _ ≤ ∑ z ∈ Z, |(|⟪w', z⟫| - |⟪w, z⟫|)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ Z, |⟪w' - w, z⟫| := Finset.sum_le_sum fun z _ => by
            rw [inner_sub_left]; exact abs_abs_sub_abs_le_abs_sub _ _
        _ ≤ ∑ z ∈ Z, ‖w' - w‖ * ‖z‖ := Finset.sum_le_sum fun z _ => abs_real_inner_le_norm _ _
        _ = ‖w' - w‖ * ∑ z ∈ Z, ‖z‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖w' - w‖ * M := mul_le_mul_of_nonneg_left (by
            have : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
            dsimp only [M]; linarith) (norm_nonneg _)
        _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_right hdist hM_pos
        _ = ε / 3 := by field_simp [hM_pos.ne']
    rw [hgen_eq] at hdiff_max
    have htri : ε ≤ |(∑ z ∈ Z, |⟪w', z⟫|) - ⟪w, s₀⟫| + |(∑ z ∈ Z, |⟪w', z⟫|) - (∑ z ∈ Z, |⟪w, z⟫|)| := by
      dsimp only [ε]
      have h1 := abs_sub_le (⟪w, s₀⟫) (∑ z ∈ Z, |⟪w', z⟫|) (∑ z ∈ Z, |⟪w, z⟫|)
      have h2 := abs_sub_comm (⟪w, s₀⟫) (∑ z ∈ Z, |⟪w', z⟫|)
      linarith
    linarith
  refine ⟨fun x hx => ?_,
    ⟨s₀, subset_convexHull ℝ (s := (S : Set (EuclideanSpace ℝ (Fin 3)))) (Finset.mem_coe.mpr hs₀), hmax_eq⟩⟩
  have hsub : convexHull ℝ (S : Set _) ⊆ {y : EuclideanSpace ℝ (Fin 3) | ⟪w, y⟫ ≤ ∑ z ∈ Z, |⟪w, z⟫|} :=
    convexHull_min (fun s hs => hmax_eq ▸ hmax_s₀ s (Finset.mem_coe.mp hs))
      (convex_halfSpace_le (innerSL ℝ w).isLinear _)
  exact hsub hx

/-- Complete construction of the symmetric strictly positive definite dual Voronoi metric `Ginv`
in dimension `d = 3`, uniting `support_eq_zonotope_dim3`, `parallelohedron_belt_four_or_six`,
and `dual_metric_of_zonotope_three_line`. -/
theorem dual_metric_dim3
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))))
    {c v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hv_shift : ∀ u ∈ facetNormals S, ∀ x,
      x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u))
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u)) :
    ∃ Ginv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      Ginv.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < ⟪x, Ginv x⟫) ∧
      (∀ u ∈ facetNormals S, ∃ β : ℝ, 0 < β ∧ Ginv u = β • v u) := by
  classical
  obtain ⟨Z, hZ_nz, hZ_ns, hZ_belt, hZ_ridge⟩ :=
    exists_zone_vectors_dim3 hS_symm h0 b hcov hdisj hc_rel hv_eq hv_symm hv_shift hrelint_shift
  have hsupp := support_eq_zonotope_dim3 hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift
    hZ_nz hZ_ns hZ_belt hZ_ridge
  have hzon_sub : ∀ (t : EuclideanSpace ℝ (Fin 3) → ℝ), (∀ z ∈ Z, |t z| ≤ 1) →
      (∑ z ∈ Z, t z • z) ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro t ht
    rw [mem_convexHull_iff_facetNormals h0]; intro u hu
    rw [inner_sum]
    have h1 : ∑ z ∈ Z, |⟪u, z⟫| = 1 := by
      obtain ⟨x, hx, hx_eq⟩ := (hsupp u).2
      have hle : ∑ z ∈ Z, |⟪u, z⟫| ≤ 1 := hx_eq ▸ (mem_convexHull_iff_facetNormals h0 _).mp hx u hu
      have hge : 1 ≤ ∑ z ∈ Z, |⟪u, z⟫| := (hc_rel u hu).2.1 ▸ (hsupp u).1 (c u) (hc_rel u hu).1
      exact le_antisymm hle hge
    calc ∑ z ∈ Z, ⟪u, t z • z⟫ = ∑ z ∈ Z, t z * ⟪u, z⟫ :=
          Finset.sum_congr rfl fun z _ => inner_smul_right u z (t z)
      _ ≤ ∑ z ∈ Z, |t z * ⟪u, z⟫| := Finset.sum_le_sum fun z _ => le_abs_self _
      _ = ∑ z ∈ Z, |t z| * |⟪u, z⟫| := Finset.sum_congr rfl fun z _ => abs_mul _ _
      _ ≤ ∑ z ∈ Z, 1 * |⟪u, z⟫| := Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_right (ht z hz) (abs_nonneg _)
      _ = 1 := by simp only [one_mul]; exact h1
  have hZ_span : Submodule.span ℝ (Z : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    have hperp : (Submodule.span ℝ (Z : Set (EuclideanSpace ℝ (Fin 3))))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      by_contra hw0
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      have hx_mem : (r / (2 * ‖w‖)) • w ∈ convexHull ℝ (S : Set _) := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (by positivity)),
          show r / (2 * ‖w‖) * ‖w‖ = r / 2 by field_simp [norm_ne_zero_iff.mpr hw0]]
        linarith
      have hle := (hsupp w).1 _ hx_mem
      have hsum0 : ∑ z ∈ Z, |⟪w, z⟫| = 0 := Finset.sum_eq_zero fun z hz => by
        rw [real_inner_comm, hw z (Submodule.subset_span (Finset.mem_coe.mpr hz)), abs_zero]
      rw [hsum0, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < r / (2 * ‖w‖) * ‖w‖ ^ 2 := mul_pos (div_pos hr (by positivity)) (pow_pos (norm_pos_iff.mpr hw0) 2)
      linarith
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ (Z : Set (EuclideanSpace ℝ (Fin 3)))),
      hperp, Submodule.bot_orthogonal_eq_top]
  let sgnOf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun u z => if 0 < ⟪u, z⟫ then 1 else if ⟪u, z⟫ < 0 then -1 else 0
  have hfacet_supp : ∀ u ∈ facetNormals S, ∀ w : EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
        ⟪w, x⟫ ≤ ⟪w, ∑ z ∈ Z, sgnOf u z • z⟫ + ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), |⟪w, z⟫|) ∧
      (∃ x ∈ facet (convexHull ℝ (S : Set _)) u,
        ⟪w, x⟫ = ⟪w, ∑ z ∈ Z, sgnOf u z • z⟫ + ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), |⟪w, z⟫|) := by
    intro u hu w
    let cu : EuclideanSpace ℝ (Fin 3) := ∑ z ∈ Z, sgnOf u z • z
    let Zu : Finset (EuclideanSpace ℝ (Fin 3)) := Z.filter (fun z => ⟪u, z⟫ = 0)
    have hu_sum1 : ∑ z ∈ Z, |⟪u, z⟫| = 1 := by
      obtain ⟨x, hx, hx_eq⟩ := (hsupp u).2
      have hle : ∑ z ∈ Z, |⟪u, z⟫| ≤ 1 := hx_eq ▸ (mem_convexHull_iff_facetNormals h0 _).mp hx u hu
      have hge : 1 ≤ ∑ z ∈ Z, |⟪u, z⟫| := (hc_rel u hu).2.1 ▸ (hsupp u).1 (c u) (hc_rel u hu).1
      exact le_antisymm hle hge
    let t_att : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
      if 0 < ⟪u, z⟫ then 1 else if ⟪u, z⟫ < 0 then -1 else if 0 ≤ ⟪w, z⟫ then 1 else -1
    have ht_att : ∀ z ∈ Z, |t_att z| ≤ 1 := fun z _ => by
      dsimp only [t_att]; split_ifs <;> norm_num
    let x_att : EuclideanSpace ℝ (Fin 3) := ∑ z ∈ Z, t_att z • z
    have hx_att_fac : x_att ∈ facet (convexHull ℝ (S : Set _)) u := by
      refine ⟨hzon_sub t_att ht_att, ?_⟩
      dsimp only [x_att]; rw [inner_sum, ← hu_sum1]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [inner_smul_right]; dsimp only [t_att]
      split_ifs with hgt hlt
      · rw [one_mul, abs_of_pos hgt]
      · rw [neg_one_mul, abs_of_neg hlt]
      · have h0' : ⟪u, z⟫ = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [h0', mul_zero, abs_zero]
      · have h0' : ⟪u, z⟫ = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [h0', mul_zero, abs_zero]
    have hx_att_val : ⟪w, x_att⟫ = ⟪w, cu⟫ + ∑ z ∈ Zu, |⟪w, z⟫| := by
      dsimp only [x_att, cu, Zu]
      rw [inner_sum, inner_sum, ← Finset.sum_filter_add_sum_filter_not Z (fun z => ⟪u, z⟫ = 0)]
      have h1 : ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), ⟪w, t_att z • z⟫ =
          ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), |⟪w, z⟫| := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have h0' : ⟪u, z⟫ = 0 := (Finset.mem_filter.mp hz).2
        rw [inner_smul_right]; dsimp only [t_att]
        rw [if_neg (by linarith), if_neg (by linarith)]
        split_ifs with hnn
        · rw [one_mul, abs_of_nonneg hnn]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hnn)]
      have h2 : ∑ z ∈ Z.filter (fun z => ¬⟪u, z⟫ = 0), ⟪w, t_att z • z⟫ =
          ∑ z ∈ Z, ⟪w, sgnOf u z • z⟫ := by
        rw [← Finset.sum_filter_add_sum_filter_not Z (fun z => ⟪u, z⟫ = 0) (fun z => ⟪w, sgnOf u z • z⟫)]
        have hz0 : ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), ⟪w, sgnOf u z • z⟫ = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have h0' := (Finset.mem_filter.mp hz).2
            dsimp only [sgnOf]; rw [if_neg (by linarith), if_neg (by linarith), zero_smul, inner_zero_right]
        rw [hz0, zero_add]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne0 : ⟪u, z⟫ ≠ 0 := (Finset.mem_filter.mp hz).2
        dsimp only [t_att, sgnOf]
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · rw [if_neg hlt.not_gt, if_pos hlt, if_neg hlt.not_gt, if_pos hlt]
        · rw [if_pos hgt, if_pos hgt]
      rw [h1, h2, add_comm]
    refine ⟨fun x hx => ?_, ⟨x_att, hx_att_fac, hx_att_val⟩⟩
    let Znz := Z.filter (fun z => ⟪u, z⟫ ≠ 0)
    have hex_ε : ∃ ε > 0, ∀ z ∈ Znz, ε * |⟪w, z⟫| < |⟪u, z⟫| := by
      by_cases hemp : Znz.Nonempty
      · obtain ⟨z₀, hz₀, hmin⟩ := Znz.exists_min_image (fun z => |⟪u, z⟫| / (|⟪w, z⟫| + 1)) hemp
        have hpos : 0 < |⟪u, z₀⟫| / (|⟪w, z₀⟫| + 1) :=
          div_pos (abs_pos.mpr (Finset.mem_filter.mp hz₀).2) (by positivity)
        refine ⟨(|⟪u, z₀⟫| / (|⟪w, z₀⟫| + 1)) / 2, by linarith, fun z hz => ?_⟩
        have hle := hmin z hz
        have hden : 0 < |⟪w, z⟫| + 1 := by positivity
        have hlt1 : (|⟪u, z₀⟫| / (|⟪w, z₀⟫| + 1)) / 2 < |⟪u, z⟫| / (|⟪w, z⟫| + 1) := by linarith
        calc (|⟪u, z₀⟫| / (|⟪w, z₀⟫| + 1)) / 2 * |⟪w, z⟫|
            < (|⟪u, z⟫| / (|⟪w, z⟫| + 1)) * (|⟪w, z⟫| + 1) := by
              have h2 := mul_lt_mul_of_pos_left (lt_add_one |⟪w, z⟫|) (div_pos (abs_pos.mpr (Finset.mem_filter.mp hz).2) hden)
              by_cases hw0 : |⟪w, z⟫| = 0
              · rw [hw0, mul_zero]; exact mul_pos (div_pos (abs_pos.mpr (Finset.mem_filter.mp hz).2) (by norm_num)) (by norm_num)
              · exact lt_trans (mul_lt_mul_of_pos_right hlt1 (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hw0))) h2
          _ = |⟪u, z⟫| := div_mul_cancel₀ _ hden.ne'
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, zero_lt_one, fun z hz => by rw [hemp] at hz; exact (Finset.notMem_empty _ hz).elim⟩
    obtain ⟨ε, hε, hε_lt⟩ := hex_ε
    have hle_sum := (hsupp (u + ε • w)).1 x hx.1
    rw [inner_add_left, inner_smul_left, conj_trivial, hx.2] at hle_sum
    have hsum_eq : ∑ z ∈ Z, |⟪u + ε • w, z⟫| =
        1 + ε * (⟪w, cu⟫ + ∑ z ∈ Zu, |⟪w, z⟫|) := by
      have hterm : ∀ z ∈ Z, |⟪u + ε • w, z⟫| =
          |⟪u, z⟫| + ε * (sgnOf u z * ⟪w, z⟫ + if ⟪u, z⟫ = 0 then |⟪w, z⟫| else 0) := by
        intro z hz
        rw [inner_add_left, inner_smul_left, conj_trivial]
        rcases lt_trichotomy ⟪u, z⟫ 0 with hlt | h0' | hgt
        · have hz_nz : z ∈ Znz := Finset.mem_filter.mpr ⟨hz, hlt.ne⟩
          have hbound := hε_lt z hz_nz
          rw [abs_of_neg hlt] at hbound
          have hneg : ⟪u, z⟫ + ε * ⟪w, z⟫ < 0 := by
            have := (abs_le.mp (le_refl |⟪w, z⟫|)).2
            have : ε * ⟪w, z⟫ ≤ ε * |⟪w, z⟫| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
            linarith
          rw [abs_of_neg hneg, abs_of_neg hlt, if_neg hlt.ne]
          dsimp only [sgnOf]; rw [if_neg hlt.not_gt, if_pos hlt]; ring
        · rw [h0', zero_add, abs_zero, zero_add, abs_mul, abs_of_pos hε, if_pos rfl]
          dsimp only [sgnOf]; rw [if_neg (by linarith), if_neg (by linarith)]; ring
        · have hz_nz : z ∈ Znz := Finset.mem_filter.mpr ⟨hz, hgt.ne'⟩
          have hbound := hε_lt z hz_nz
          rw [abs_of_pos hgt] at hbound
          have hpos : 0 < ⟪u, z⟫ + ε * ⟪w, z⟫ := by
            have : -ε * |⟪w, z⟫| ≤ ε * ⟪w, z⟫ := by
              have := neg_abs_le ⟪w, z⟫; nlinarith
            linarith
          rw [abs_of_pos hpos, abs_of_pos hgt, if_neg hgt.ne']
          dsimp only [sgnOf]; rw [if_pos hgt]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hu_sum1, ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.sum_filter]
      have hcu_inn : ∑ z ∈ Z, sgnOf u z * ⟪w, z⟫ = ⟪w, cu⟫ := by
        dsimp only [cu]; rw [inner_sum]
        exact Finset.sum_congr rfl fun z _ => (inner_smul_right w z _).symm
      rw [hcu_inn]
    rw [hsum_eq] at hle_sum
    have hmul : ε * ⟪w, x⟫ ≤ ε * (⟪w, cu⟫ + ∑ z ∈ Zu, |⟪w, z⟫|) := by linarith
    exact le_of_mul_le_mul_left hmul hε
  have hv_zono : ∀ u ∈ facetNormals S,
      v u = (2 : ℝ) • ∑ z ∈ Z, sgnOf u z • z := by
    intro u hu
    let cu := ∑ z ∈ Z, sgnOf u z • z
    have horth : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, v u - (2 : ℝ) • cu⟫ = 0 := by
      intro w
      obtain ⟨hle_p, xp, hxp_fac, hxp_eq⟩ := hfacet_supp u hu w
      obtain ⟨hle_m, xm, hxm_fac, hxm_eq⟩ := hfacet_supp u hu (-w)
      have hsym_p := hle_m (v u - xp) (hv_symm u hu xp hxp_fac)
      have hsym_m := hle_p (v u - xm) (hv_symm u hu xm hxm_fac)
      rw [inner_neg_left, inner_sub_right, hxp_eq] at hsym_p
      rw [inner_sub_right] at hsym_m
      rw [inner_neg_left] at hxm_eq
      have hsum_neg : ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), |⟪-w, z⟫| =
          ∑ z ∈ Z.filter (fun z => ⟪u, z⟫ = 0), |⟪w, z⟫| :=
        Finset.sum_congr rfl fun z _ => by rw [inner_neg_left, abs_neg]
      rw [hsum_neg, inner_neg_left] at hsym_p hxm_eq
      rw [inner_sub_right, inner_smul_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (v u - (2 : ℝ) • cu)))
  have hu_orth : ∀ u ∈ facetNormals S,
      ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, z₁ ≠ z₂ ∧ ⟪u, z₁⟫ = 0 ∧ ⟪u, z₂⟫ = 0 := by
    intro u hu
    let Zu := Z.filter (fun z => ⟪u, z⟫ = 0)
    have hcard : 2 ≤ Zu.card := by
      by_contra hlt; push Not at hlt
      let Usub : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
        Submodule.span ℝ (insert u (Zu : Set (EuclideanSpace ℝ (Fin 3))))
      have hfr : Module.finrank ℝ Usub < 3 := by
        have hle1 : Module.finrank ℝ Usub ≤ (insert u Zu).card := by
          simpa [Usub, Finset.coe_insert] using finrank_span_le_card (insert u Zu : Set _)
        have hle2 : (insert u Zu).card ≤ Zu.card + 1 := Finset.card_insert_le u Zu
        omega
      have hne_top : Usub ≠ ⊤ := fun htop => by rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr; omega
      have hperp_ne : Usubᗮ ≠ ⊥ := fun hbot => hne_top (by
        rw [← Submodule.orthogonal_orthogonal Usub, hbot, Submodule.bot_orthogonal_eq_top])
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
      have hwu : ⟪u, w⟫ = 0 := hw_mem u (Submodule.subset_span (Set.mem_insert u _))
      have hwZ : ∀ z ∈ Zu, ⟪w, z⟫ = 0 := fun z hz => by
        rw [real_inner_comm]; exact hw_mem z (Submodule.subset_span (Set.mem_insert_of_mem u (Finset.mem_coe.mpr hz)))
      obtain ⟨δ, hδ, hp_fac, _⟩ := relintFacet_add_smul_mem (by omega) h0 hu (hc_rel u hu) hwu
      have hle := (hfacet_supp u hu w).1 (c u + δ • w) hp_fac
      have hcu_eq : c u = ∑ z ∈ Z, sgnOf u z • z := by
        have h1 : (2 : ℝ) • c u = (2 : ℝ) • ∑ z ∈ Z, sgnOf u z • z := by
          have h2nat : (2 : ℝ) • c u = (2 : ℕ) • c u := by rw [two_smul, two_smul]
          exact h2nat.trans ((hv_eq u hu).symm.trans (hv_zono u hu))
        exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (by norm_num : (2 : ℝ) ≠ 0) h1
      have hsum0 : ∑ z ∈ Zu, |⟪w, z⟫| = 0 := Finset.sum_eq_zero fun z hz => by rw [hwZ z hz, abs_zero]
      rw [hsum0, add_zero, ← hcu_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < δ * ‖w‖ ^ 2 := mul_pos hδ (pow_pos (norm_pos_iff.mpr hw_ne) 2)
      linarith
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Zu.card)
    exact ⟨z₁, (Finset.mem_filter.mp hz₁).1, z₂, (Finset.mem_filter.mp hz₂).1, hne,
      (Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2⟩
  have h3line : ∀ z₀ ∈ Z, ((Z.erase z₀).image (fun w =>
      Submodule.span ℝ ({z₀, w} : Set (EuclideanSpace ℝ (Fin 3))))).card ≤ 3 := by
    intro z₀ hz₀
    have hplane_normal : ∀ z₁ ∈ Z.erase z₀, ∃ u ∈ facetNormals S,
        ⟪u, z₀⟫ = 0 ∧ ⟪u, z₁⟫ = 0 := by
      intro z₁ hz₁_er
      have hz₁ := (Finset.mem_erase.mp hz₁_er).2
      have hne01 : z₀ ≠ z₁ := (Finset.mem_erase.mp hz₁_er).1.symm
      let n := cross3 z₀ z₁
      have hn_ne : n ≠ 0 := cross3_ne_zero_of_not_smul (hZ_nz z₀ hz₀) (hZ_ns z₀ hz₀ z₁ hz₁ hne01)
      have hn_pos : 0 < ∑ z ∈ Z, |⟪n, z⟫| := by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
        have hx_mem : (r / (2 * ‖n‖)) • n ∈ convexHull ℝ (S : Set _) := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hr (by positivity)),
            show r / (2 * ‖n‖) * ‖n‖ = r / 2 by field_simp [norm_ne_zero_iff.mpr hn_ne]]
          linarith
        have hle := (hsupp n).1 _ hx_mem
        rw [inner_smul_right, real_inner_self_eq_norm_sq] at hle
        exact lt_of_lt_of_le (mul_pos (div_pos hr (by positivity)) (pow_pos (norm_pos_iff.mpr hn_ne) 2)) hle
      let u : EuclideanSpace ℝ (Fin 3) := (∑ z ∈ Z, |⟪n, z⟫|)⁻¹ • n
      have hu_z0 : ⟪u, z₀⟫ = 0 := by
        dsimp only [u, n]; rw [inner_smul_left, conj_trivial, real_inner_comm z₀ (cross3 z₀ z₁),
          inner_left_cross3, mul_zero]
      have hu_z1 : ⟪u, z₁⟫ = 0 := by
        dsimp only [u, n]; rw [inner_smul_left, conj_trivial, real_inner_comm z₁ (cross3 z₀ z₁),
          inner_right_cross3, mul_zero]
      have hu_sum1 : ∑ z ∈ Z, |⟪u, z⟫| = 1 := by
        dsimp only [u]
        calc ∑ z ∈ Z, |⟪(∑ z' ∈ Z, |⟪n, z'⟫|)⁻¹ • n, z⟫|
            = ∑ z ∈ Z, (∑ z' ∈ Z, |⟪n, z'⟫|)⁻¹ * |⟪n, z⟫| := Finset.sum_congr rfl fun z _ => by
                rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          _ = (∑ z' ∈ Z, |⟪n, z'⟫|)⁻¹ * ∑ z ∈ Z, |⟪n, z⟫| := (Finset.mul_sum _ _ _).symm
          _ = 1 := inv_mul_cancel₀ hn_pos.ne'
      have hu_le1 : ∀ s ∈ S, ⟪u, s⟫ ≤ 1 := fun s hs => by
        rw [← hu_sum1]
        exact (hsupp u).1 s (subset_convexHull ℝ (s := (S : Set (EuclideanSpace ℝ (Fin 3)))) (Finset.mem_coe.mpr hs))
      let cu : EuclideanSpace ℝ (Fin 3) := ∑ z ∈ Z, sgnOf u z • z
      have hcu_u : ⟪u, cu⟫ = 1 := by
        dsimp only [cu]; rw [inner_sum, ← hu_sum1]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [inner_smul_right]; dsimp only [sgnOf]
        split_ifs with hgt hlt
        · rw [one_mul, abs_of_pos hgt]
        · rw [neg_one_mul, abs_of_neg hlt]
        · have h0' : ⟪u, z⟫ = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          rw [h0', zero_mul, abs_zero]
      have hcu_P : cu ∈ convexHull ℝ (S : Set _) :=
        hzon_sub (sgnOf u) fun z _ => by dsimp only [sgnOf]; split_ifs <;> norm_num
      have hcu0_P : cu + z₀ ∈ convexHull ℝ (S : Set _) := by
        let t0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => if z = z₀ then 1 else sgnOf u z
        have heq : cu + z₀ = ∑ z ∈ Z, t0 z • z := by
          dsimp only [cu, t0]
          rw [← Finset.add_sum_erase Z (fun z => sgnOf u z • z) hz₀,
            ← Finset.add_sum_erase Z (fun z => (if z = z₀ then 1 else sgnOf u z) • z) hz₀]
          have h0s : sgnOf u z₀ = 0 := by dsimp only [sgnOf]; rw [if_neg (by linarith), if_neg (by linarith)]
          rw [h0s, zero_smul, zero_add, if_pos rfl, one_smul]
          have hsum_eq : ∑ z ∈ Z.erase z₀, sgnOf u z • z =
              ∑ z ∈ Z.erase z₀, (if z = z₀ then 1 else sgnOf u z) • z :=
            Finset.sum_congr rfl fun z hz => by rw [if_neg (Finset.mem_erase.mp hz).1]
          rw [hsum_eq, add_comm]
        rw [heq]; exact hzon_sub t0 fun z _ => by dsimp only [t0, sgnOf]; split_ifs <;> norm_num
      have hcu1_P : cu + z₁ ∈ convexHull ℝ (S : Set _) := by
        let t1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => if z = z₁ then 1 else sgnOf u z
        have heq : cu + z₁ = ∑ z ∈ Z, t1 z • z := by
          dsimp only [cu, t1]
          rw [← Finset.add_sum_erase Z (fun z => sgnOf u z • z) hz₁,
            ← Finset.add_sum_erase Z (fun z => (if z = z₁ then 1 else sgnOf u z) • z) hz₁]
          have h0s : sgnOf u z₁ = 0 := by dsimp only [sgnOf]; rw [if_neg (by linarith), if_neg (by linarith)]
          rw [h0s, zero_smul, zero_add, if_pos rfl, one_smul]
          have hsum_eq : ∑ z ∈ Z.erase z₁, sgnOf u z • z =
              ∑ z ∈ Z.erase z₁, (if z = z₁ then 1 else sgnOf u z) • z :=
            Finset.sum_congr rfl fun z hz => by rw [if_neg (Finset.mem_erase.mp hz).1]
          rw [hsum_eq, add_comm]
        rw [heq]; exact hzon_sub t1 fun z _ => by dsimp only [t1, sgnOf]; split_ifs <;> norm_num
      have hfac_sub : facet (convexHull ℝ (S : Set _)) u ⊆
          Submodule.span ℝ {s : EuclideanSpace ℝ (Fin 3) | s ∈ S ∧ ⟪u, s⟫ = 1} := by
        rw [facet_eq_convexHull_tight hu_le1]
        exact convexHull_min (fun x hx => Submodule.subset_span (by simpa [Finset.mem_coe, Finset.mem_filter] using hx))
          (Submodule.convex _)
      have hmem_sp : cu ∈ Submodule.span ℝ {s | s ∈ S ∧ ⟪u, s⟫ = 1} ∧
          cu + z₀ ∈ Submodule.span ℝ {s | s ∈ S ∧ ⟪u, s⟫ = 1} ∧
          cu + z₁ ∈ Submodule.span ℝ {s | s ∈ S ∧ ⟪u, s⟫ = 1} :=
        ⟨hfac_sub ⟨hcu_P, hcu_u⟩,
         hfac_sub ⟨hcu0_P, by rw [inner_add_right, hcu_u, hu_z0, add_zero]⟩,
         hfac_sub ⟨hcu1_P, by rw [inner_add_right, hcu_u, hu_z1, add_zero]⟩⟩
      have hli3 : LinearIndependent ℝ ![cu, z₀, z₁] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum : g 0 • cu + g 1 • z₀ + g 2 • z₁ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hg
        have hg0 : g 0 = 0 := by
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ⟪u, x⟫) hsum
          rw [inner_zero_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, hcu_u, hu_z0, hu_z1] at h; linarith
        rw [hg0, zero_smul, zero_add] at hsum
        have hli01 := li_pair_of_not_smul (hZ_nz z₀ hz₀) (hZ_ns z₀ hz₀ z₁ hz₁ hne01)
        have h12 := (Fintype.linearIndependent_iff.mp hli01) ![g 1, g 2] (by simpa [Fin.sum_univ_two] using hsum)
        intro i; fin_cases i
        · exact hg0
        · exact h12 0
        · exact h12 1
      have htop : Submodule.span ℝ {s : EuclideanSpace ℝ (Fin 3) | s ∈ S ∧ ⟪u, s⟫ = 1} = ⊤ := by
        have hle : Submodule.span ℝ (Set.range ![cu, z₀, z₁]) ≤
            Submodule.span ℝ {s : EuclideanSpace ℝ (Fin 3) | s ∈ S ∧ ⟪u, s⟫ = 1} := by
          rw [Submodule.span_le]; rintro x ⟨i, rfl⟩; fin_cases i
          · exact hmem_sp.1
          · simpa using Submodule.sub_mem _ hmem_sp.2.1 hmem_sp.1
          · simpa using Submodule.sub_mem _ hmem_sp.2.2 hmem_sp.1
        have htop0 : Submodule.span ℝ (Set.range ![cu, z₀, z₁]) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli3, Fintype.card_fin, finrank_euclideanSpace_fin])
        exact top_le_iff.mp (htop0 ▸ hle)
      exact ⟨u, mem_facetNormals.mpr ⟨hu_le1, htop⟩, hu_z0, hu_z1⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12, ⟨xr, hxr⟩, hzu1, hzu2⟩ := hZ_belt z₀ hz₀
    have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero (by omega) hu₁
    have hns12 : ∀ r : ℝ, u₂ ≠ r • u₁ := by
      intro r hr; have h1 := hxr.2.1; have h2 := hxr.2.2.1
      rw [hr, inner_smul_left, conj_trivial, h1, mul_one] at h2
      rw [h2, one_smul] at hr; exact hne12 hr.symm
    have hcr_ne : cross3 u₁ u₂ ≠ 0 := cross3_ne_zero_of_not_smul hu₁_ne hns12
    have hz₀_cr := orth_eq_smul_cross3 hcr_ne hzu1 hzu2
    have hsc_ne : ⟪cross3 u₁ u₂, z₀⟫ / ‖cross3 u₁ u₂‖ ^ 2 ≠ 0 := fun h0' => by
      rw [h0', zero_smul] at hz₀_cr; exact hZ_nz z₀ hz₀ hz₀_cr
    have horth_W : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪u, z₀⟫ = 0 →
        u ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := fun u hu0 => by
      rw [mem_span_pair_iff_inner_cross3_eq_zero hu₁_ne hns12]
      rw [hz₀_cr, inner_smul_right, real_inner_comm (cross3 u₁ u₂) u] at hu0
      exact (mul_eq_zero.mp hu0).resolve_left hsc_ne
    have hbelt := parallelohedron_belt_four_or_six (k := 1) hS_symm h0 b hcov hdisj
      hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne12 hxr
    have hplane_eq : ∀ {z₁ u : EuclideanSpace ℝ (Fin 3)}, z₁ ∈ Z.erase z₀ →
        u ≠ 0 → ⟪u, z₀⟫ = 0 → ⟪u, z₁⟫ = 0 →
        Submodule.span ℝ ({z₀, z₁} : Set (EuclideanSpace ℝ (Fin 3))) = (Submodule.span ℝ ({u} : Set _))ᗮ := by
      intro z₁ u hz₁_er hu_ne hu0 hu1
      have hle : Submodule.span ℝ ({z₀, z₁} : Set _) ≤ (Submodule.span ℝ ({u} : Set _))ᗮ := by
        rw [Submodule.span_le]; rintro x (rfl | rfl)
        · intro y hy; rw [Submodule.mem_span_singleton] at hy; obtain ⟨r, rfl⟩ := hy
          rw [inner_smul_left, conj_trivial, hu0, mul_zero]
        · intro y hy; rw [Submodule.mem_span_singleton] at hy; obtain ⟨r, rfl⟩ := hy
          rw [inner_smul_left, conj_trivial, hu1, mul_zero]
      have hfr1 : Module.finrank ℝ (Submodule.span ℝ ({z₀, z₁} : Set _)) = 2 := by
        have hrg : Set.range ![z₀, z₁] = ({z₀, z₁} : Set _) := by
          ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
        rw [← hrg, finrank_span_eq_card (li_pair_of_not_smul (hZ_nz z₀ hz₀)
          (hZ_ns z₀ hz₀ z₁ (Finset.mem_erase.mp hz₁_er).2 (Finset.mem_erase.mp hz₁_er).1.symm)), Fintype.card_fin]
      have hfr2 : Module.finrank ℝ ((Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ) = 2 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3))))
        rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hadd; omega
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hneg_perp : ∀ u : EuclideanSpace ℝ (Fin 3),
        (Submodule.span ℝ ({-u} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ =
        (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ := fun u => by
      congr 1; ext x; simp only [Submodule.mem_span_singleton]
      exact ⟨fun ⟨r, hr⟩ => ⟨-r, by rw [neg_smul, ← smul_neg]; exact hr⟩,
             fun ⟨r, hr⟩ => ⟨-r, by rw [smul_neg, neg_smul, neg_neg]; exact hr⟩⟩
    rcases hbelt with ⟨hH_eq, _⟩ | ⟨u₃, _, _, _, _, _, _, hH_eq, _, _⟩
    · let T : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
        {(Submodule.span ℝ ({u₁} : Set _))ᗮ, (Submodule.span ℝ ({u₂} : Set _))ᗮ}
      have hsub : (Z.erase z₀).image (fun w => Submodule.span ℝ ({z₀, w} : Set _)) ⊆ T := by
        intro P hP; obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨u, huH, hu0, hu1⟩ := hplane_normal z₁ hz₁
        rw [hplane_eq hz₁ (facetNormal_ne_zero (by omega) huH) hu0 hu1]
        have hu_mem : u ∈ ({u₁, u₂, -u₁, -u₂} : Finset _) := (hH_eq u).mp ⟨huH, horth_W u hu0⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl | rfl | rfl
        · simp [T]
        · simp [T]
        · rw [hneg_perp]; simp [T]
        · rw [hneg_perp]; simp [T]
      have hle2 : T.card ≤ 2 := by
        calc T.card ≤ 1 + 1 := Finset.card_insert_le _ _
          _ = 2 := rfl
      exact le_trans (Finset.card_le_card hsub) (by omega)
    · let T : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
        {(Submodule.span ℝ ({u₁} : Set _))ᗮ, (Submodule.span ℝ ({u₂} : Set _))ᗮ,
         (Submodule.span ℝ ({u₃} : Set _))ᗮ}
      have hsub : (Z.erase z₀).image (fun w => Submodule.span ℝ ({z₀, w} : Set _)) ⊆ T := by
        intro P hP; obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨u, huH, hu0, hu1⟩ := hplane_normal z₁ hz₁
        rw [hplane_eq hz₁ (facetNormal_ne_zero (by omega) huH) hu0 hu1]
        have hu_mem : u ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _) := (hH_eq u).mp ⟨huH, horth_W u hu0⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [T]
        · simp [T]
        · simp [T]
        · rw [hneg_perp]; simp [T]
        · rw [hneg_perp]; simp [T]
        · rw [hneg_perp]; simp [T]
      have hle3 : T.card ≤ 3 := by
        calc T.card ≤ ({(Submodule.span ℝ ({u₂} : Set _))ᗮ, (Submodule.span ℝ ({u₃} : Set _))ᗮ} : Finset _).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (1 + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := rfl
      exact le_trans (Finset.card_le_card hsub) hle3
  exact dual_metric_of_zonotope_three_line hZ_nz hZ_ns hZ_span h3line
    (fun u hu => facetNormal_ne_zero (by omega) hu) hu_orth hv_zono

/-- Helper: translation of an exposed subset of a set `P` by `-c` remains exposed. -/
lemma isExposed_translate_neg {d : ℕ} {P A : Set (EuclideanSpace ℝ (Fin d))}
    (c : EuclideanSpace ℝ (Fin d)) (h : IsExposed ℝ P A) :
    IsExposed ℝ ((fun x => x - c) '' P) ((fun x => x - c) '' A) := by
  intro ⟨y, hy⟩
  obtain ⟨x, hxA, rfl⟩ := hy
  obtain ⟨l, hl⟩ := h ⟨x, hxA⟩
  refine ⟨l, ?_⟩
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, haA, rfl⟩
    have ha' : a ∈ P ∧ ∀ y ∈ P, l y ≤ l a := by rwa [hl] at haA
    refine ⟨⟨a, ha'.1, rfl⟩, ?_⟩
    rintro w ⟨p, hpP, rfl⟩
    have hle := ha'.2 p hpP
    rw [map_sub, map_sub]; linarith
  · rintro ⟨⟨p, hpP, rfl⟩, hmax⟩
    refine ⟨p, ?_, rfl⟩
    rw [hl]; refine ⟨hpP, fun q hqP => ?_⟩
    have hle := hmax (q - c) ⟨q, hqP, rfl⟩
    rw [map_sub, map_sub] at hle; linarith

/-- Complete Voronoi theorem in dimensions `d = 2` and `d = 3`: any centrally symmetric
face-to-face parallelohedron admits a linear equivalence `L` realizing its centered body `P - c`
as the Voronoi cell of the lattice `L (lattice b)`. -/
theorem voronoi_centered_dim2_or_3 {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsParallelohedron P)
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d))
    (hc_int : c ∈ interior P)
    (hc_symm : ∀ x, c + x ∈ P ↔ c - x ∈ P)
    (hcov : ∀ x, ∃ t ∈ lattice b, x - t ∈ P)
    (hdisj0 : ∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P))
    (hexp : ∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y - t ∈ P}) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x ∈ (fun y => y - c) '' P, ∀ t ∈ lattice b, ‖L x‖ ≤ ‖L (x - t)‖ := by
  classical
  obtain ⟨S, hP_eq⟩ := hP.1
  let P₀ : Set (EuclideanSpace ℝ (Fin d)) := (fun y => y - c) '' P
  have hP₀_iff : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ P₀ ↔ z + c ∈ P := fun z => by
    dsimp only [P₀]; simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hyz⟩ => by rw [← hyz, sub_add_cancel]; exact hy,
           fun hz => ⟨z + c, hz, add_sub_cancel_right z c⟩⟩
  have hP₀_symm : ∀ z ∈ P₀, -z ∈ P₀ := fun z hz => by
    rw [hP₀_iff] at hz ⊢
    have h1 : c + z ∈ P := by rwa [add_comm]
    have h2 : c - z ∈ P := (hc_symm z).mp h1
    rwa [show -z + c = c - z by abel]
  let S₀ : Finset (EuclideanSpace ℝ (Fin d)) :=
    S.image (fun x => x - c) ∪ S.image (fun x => c - x)
  have hS₀_symm : ∀ s ∈ S₀, -s ∈ S₀ := fun s hs => by
    rcases Finset.mem_union.mp hs with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, by abel⟩)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, by abel⟩)
  have hP₀_eq : P₀ = convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    have hsub1 : P₀ ⊆ convexHull ℝ (S₀ : Set _) := by
      rintro _ ⟨y, hyP, rfl⟩
      rw [hP_eq] at hyP
      let aff : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        AffineMap.id ℝ _ - AffineMap.const ℝ _ c
      have himg : aff '' convexHull ℝ (S : Set _) = convexHull ℝ (aff '' (S : Set _)) :=
        aff.image_convexHull (S : Set _)
      have hmem1 : y - c ∈ convexHull ℝ (aff '' (S : Set _)) := by
        rw [← himg]; exact ⟨y, hyP, rfl⟩
      refine convexHull_mono (fun z hz => ?_) hmem1
      obtain ⟨s, hs, rfl⟩ := hz
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_coe.mp hs, rfl⟩))
    have hsub2 : convexHull ℝ (S₀ : Set _) ⊆ P₀ := by
      have hP₀_conv : Convex ℝ P₀ := by
        have hPc : Convex ℝ P := hP_eq ▸ convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
        intro x hx y hy a b ha hb hab
        rw [hP₀_iff] at hx hy ⊢
        have heq : a • x + b • y + c = a • (x + c) + b • (y + c) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [heq]; exact hPc hx hy ha hb hab
      refine convexHull_min (fun z hz => ?_) hP₀_conv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h1 | h2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨s, hP_eq ▸ subset_convexHull ℝ (s := (S : Set (EuclideanSpace ℝ (Fin d)))) (Finset.mem_coe.mpr hs), rfl⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
        have hmem : s - c ∈ P₀ := ⟨s, hP_eq ▸ subset_convexHull ℝ (s := (S : Set (EuclideanSpace ℝ (Fin d)))) (Finset.mem_coe.mpr hs), rfl⟩
        simpa [neg_sub] using hP₀_symm (s - c) hmem
    exact Set.Subset.antisymm hsub1 hsub2
  have hint_P₀ : interior P₀ = (fun y => y - c) '' interior P := by
    let e := Homeomorph.subRight c
    change interior (e '' P) = e '' interior P
    exact (e.image_interior P).symm
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S₀ : Set _)) := by
    rw [← hP₀_eq, hint_P₀]; exact ⟨c, hc_int, sub_self c⟩
  have hcov₀ : ∀ x, ∃ t ∈ lattice b, x - t ∈ convexHull ℝ (S₀ : Set _) := fun x => by
    obtain ⟨t, ht, hmem⟩ := hcov (x + c)
    refine ⟨t, ht, ?_⟩
    rw [← hP₀_eq, hP₀_iff]
    rwa [show x - t + c = x + c - t by abel]
  have hdisj₀_0 : ∀ t ∈ lattice b, t ≠ 0 →
      Disjoint ((fun x => t + x) '' interior (convexHull ℝ (S₀ : Set _)))
               (interior (convexHull ℝ (S₀ : Set _))) := by
    intro t ht hne
    rw [← hP₀_eq, hint_P₀, Set.disjoint_left]
    rintro z ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, hzq⟩
    dsimp only at hzq
    have heq : t + p = q := by
      have h1 : t + (p - c) + c = (q - c) + c := by rw [hzq]
      rwa [show t + (p - c) + c = t + p by abel, sub_add_cancel] at h1
    exact Set.disjoint_left.mp (hdisj0 t ht hne) ⟨p, hp, heq⟩ hq
  have hdisj₀_pair : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S₀ : Set _)))
               ((fun x => w + x) '' interior (convexHull ℝ (S₀ : Set _))) := by
    intro v hv w hw hne
    rw [Set.disjoint_left]
    rintro z ⟨p, hp, rfl⟩ ⟨q, hq, hzq⟩
    dsimp only at hzq
    have hv_w : v - w ∈ lattice b := (Submodule.span ℤ (Set.range b)).sub_mem hv hw
    have hne0 : v - w ≠ 0 := sub_ne_zero.mpr hne
    exact Set.disjoint_left.mp (hdisj₀_0 (v - w) hv_w hne0)
      ⟨p, hp, by dsimp only; rw [show v - w + p = (v + p) - w by abel, ← hzq, add_sub_cancel_left]⟩ hq
  have hexp₀ : ∀ t ∈ lattice b, t ≠ 0 →
      IsExposed ℝ (convexHull ℝ (S₀ : Set _))
        {y ∈ convexHull ℝ (S₀ : Set _) | y - t ∈ convexHull ℝ (S₀ : Set _)} := by
    intro t ht hne
    rw [← hP₀_eq]
    have hA_eq : {y ∈ P₀ | y - t ∈ P₀} = (fun x => x - c) '' {y ∈ P | y - t ∈ P} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, hP₀_iff]
      constructor
      · rintro ⟨hz, hzt⟩; refine ⟨z + c, ⟨hz, ?_⟩, add_sub_cancel_right z c⟩
        rwa [show z + c - t = z - t + c by abel]
      · rintro ⟨y, ⟨hy, hyt⟩, rfl⟩
        exact ⟨by rwa [sub_add_cancel], by rwa [show y - c - t + c = y - t by abel]⟩
    rw [hA_eq]
    exact isExposed_translate_neg c (hexp t ht hne)
  have hd_cases : d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl
  · obtain ⟨c_f, v_f, hv_lat, hc_rel, hv_eq, hv_symm, hv_neg, hv_inn, _, hrelint_shift⟩ :=
      facet_vectors_of_exposed_tiling (k := 0) hS₀_symm h0_int b hcov₀ hexp₀
    obtain ⟨G, hG_sym, hG_pd, hG_fac⟩ :=
      primal_metric_dim2 hS₀_symm h0_int b hcov₀ hdisj₀_pair hc_rel hv_eq hv_symm hv_neg hv_inn hrelint_shift
    obtain ⟨L, hL⟩ := voronoi_of_primal_metric h0_int b hdisj₀_0 v_f (fun u hu => (hv_lat u hu).1)
      hv_inn G hG_sym hG_pd hG_fac
    exact ⟨L, fun x hx t ht => hL x (hP₀_eq ▸ hx) t ht⟩
  · obtain ⟨c_f, v_f, hv_lat, hc_rel, hv_eq, hv_symm, _, hv_inn, hv_shift, hrelint_shift⟩ :=
      facet_vectors_of_exposed_tiling (k := 1) hS₀_symm h0_int b hcov₀ hexp₀
    obtain ⟨Ginv, hG_sym, hG_pd, hG_fac⟩ :=
      dual_metric_dim3 hS₀_symm h0_int b hcov₀ hdisj₀_pair hc_rel hv_eq hv_symm hv_shift hrelint_shift
    obtain ⟨L, hL⟩ := voronoi_of_dual_metric h0_int b hdisj₀_0 v_f (fun u hu => (hv_lat u hu).1)
      hv_inn Ginv hG_sym hG_pd hG_fac
    exact ⟨L, fun x hx t ht => hL x (hP₀_eq ▸ hx) t ht⟩

end Voronoi23

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro d hd2 _ hd3 P hP _ _ b c hc_int hc_symm hcov hdisj hexp k _ y t hyt
  obtain ⟨L, hL⟩ := Voronoi23.voronoi_centered_dim2_or_3 hd2 hd3 hP b c hc_int hc_symm hcov hdisj hexp
  refine ⟨L, fun i => ?_⟩
  obtain ⟨hti_lat, _, hyi_P, hyti_P⟩ := hyt i
  have h1 : ‖L (y i - c)‖ ≤ ‖L (y i - c - t i)‖ :=
    hL (y i - c) ⟨y i, hyi_P, rfl⟩ (t i) hti_lat
  have hneg_mem : -(y i - c - t i) ∈ (fun x => x - c) '' P := by
    have h1' : c + (y i - t i - c) ∈ P := by rwa [add_sub_cancel]
    have h2' : c - (y i - t i - c) ∈ P := (hc_symm _).mp h1'
    refine ⟨c - (y i - t i - c), h2', ?_⟩
    module
  have h2 := hL (-(y i - c - t i)) hneg_mem (t i) hti_lat
  have hrew1 : -(y i - c - t i) - t i = -(y i - c) := by abel
  rw [hrew1, map_neg, map_neg, norm_neg, norm_neg] at h2
  exact le_antisymm h1 h2

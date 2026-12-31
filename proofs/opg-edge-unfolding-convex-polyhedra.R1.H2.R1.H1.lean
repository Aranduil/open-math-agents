import OMAReductions.R_opg_edge_unfolding_convex_polyhedra_R1_H2_R1
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Rat.Cast.Order

/-
Rational approximation of three-dimensional convex polyhedra with fixed vertex-facet incidences
and edge graph (`opg-edge-unfolding-convex-polyhedra.R1.H2.R1.H1`).

Proof strategy (Maxwell–Cremona equilibrium stress + 1D sweep-line exactness + polar duality):
1. Elementary 3D vector algebra, rational-coordinate predicates, exposed faces, combinatorial
   characterization of edges (`F ∩ G = {x, y}`), and perturbation stability of the face lattice.
2. 3D Minkowski–Weyl H-representation and rational polar duality around a rational interior point.
3. Perspective projective maps preserving convex polyhedra, facets, edges, and rationality.
4. Schlegel-lift projection from a point just outside a facet `F₀` onto a 2D convex polygon, and
   the 1D sweep-line tiling engine, which simultaneously yields:
   (a) Euler's formula `V - E + F = 2` (hence either `P` or `P*` has a triangular facet), and
   (b) exactness of the Maxwell–Cremona dual lift for any equilibrium stress on a triangular base.
5. Perturbing the strictly positive equilibrium stresses to `ℚ_{>0}`, solving the rational Tutte
   Laplacian system, reconstructing exact rational upper facet planes via the sweep-line lift,
   and mapping back via a rational perspective approximation yields a rational 3-polytope within
   `ε` of `P` with identical vertices, facets, and edges.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.P_opg_edge_unfolding_convex_polyhedra_R1_H2_R1_H1

open OMA.S_opg_edge_unfolding_convex_polyhedra
open scoped Classical

/- ============================================================================
   SECTION 1: 3D Vector Algebra, Rationality, Exposed Faces, Edges, Stability
   ============================================================================ -/

private def IsRat (x : ℝ) : Prop := ∃ r : ℚ, x = r

private def IsRat3 (x : Point3) : Prop := ∀ i : Fin 3, IsRat (x i)

private lemma isRat_zero : IsRat 0 := ⟨0, by simp⟩
private lemma isRat_one : IsRat 1 := ⟨1, by simp⟩

private lemma isRat_add {a b : ℝ} (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb; exact ⟨r + s, by push_cast; rfl⟩

private lemma isRat_sub {a b : ℝ} (ha : IsRat a) (hb : IsRat b) : IsRat (a - b) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb; exact ⟨r - s, by push_cast; rfl⟩

private lemma isRat_neg {a : ℝ} (ha : IsRat a) : IsRat (-a) := by
  obtain ⟨r, rfl⟩ := ha; exact ⟨-r, by push_cast; rfl⟩

private lemma isRat_mul {a b : ℝ} (ha : IsRat a) (hb : IsRat b) : IsRat (a * b) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb; exact ⟨r * s, by push_cast; rfl⟩

private lemma isRat_inv {a : ℝ} (ha : IsRat a) : IsRat a⁻¹ := by
  obtain ⟨r, rfl⟩ := ha; exact ⟨r⁻¹, by push_cast; rfl⟩

private lemma isRat_div {a b : ℝ} (ha : IsRat a) (hb : IsRat b) : IsRat (a / b) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb; exact ⟨r / s, by push_cast; rfl⟩

private lemma isRat_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact isRat_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isRat_add (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isRat_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact isRat_one
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact isRat_mul (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isRat_near (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ y : ℝ, IsRat y ∧ |y - x| < ε := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, ⟨q, rfl⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma isRat3_near (x : Point3) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Point3, IsRat3 q ∧ dist q x < ε := by
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  have hcoord : ∀ i : Fin 3, ∃ y : ℝ, IsRat y ∧ |y - x i| < ε / 3 :=
    fun i => isRat_near (x i) hε3
  choose y hy hdist using hcoord
  refine ⟨WithLp.toLp 2 y, fun i => hy i, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 y - x‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 3, ‖(WithLp.toLp 2 y - x) i‖ ^ 2 < 3 * (ε / 3) ^ 2 := by
      have hterm : ∀ i : Fin 3, ‖(WithLp.toLp 2 y - x) i‖ ^ 2 < (ε / 3) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, sq_lt_sq₀ (abs_nonneg _) (le_of_lt hε3)]
        exact hdist i
      calc ∑ i : Fin 3, ‖(WithLp.toLp 2 y - x) i‖ ^ 2
          < ∑ _i : Fin 3, (ε / 3) ^ 2 := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty) (fun i _ => hterm i)
        _ = 3 * (ε / 3) ^ 2 := by simp
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 y - x)]

private lemma isRat3_add {a b : Point3} (ha : IsRat3 a) (hb : IsRat3 b) : IsRat3 (a + b) :=
  fun i => isRat_add (ha i) (hb i)

private lemma isRat3_sub {a b : Point3} (ha : IsRat3 a) (hb : IsRat3 b) : IsRat3 (a - b) :=
  fun i => isRat_sub (ha i) (hb i)

private lemma isRat3_neg {a : Point3} (ha : IsRat3 a) : IsRat3 (-a) :=
  fun i => isRat_neg (ha i)

private lemma isRat3_smul {r : ℝ} {a : Point3} (hr : IsRat r) (ha : IsRat3 a) :
    IsRat3 (r • a) :=
  fun i => isRat_mul hr (ha i)

private lemma isRat_inner3 {a b : Point3} (ha : IsRat3 a) (hb : IsRat3 b) :
    IsRat (inner ℝ a b) := by
  rw [PiLp.inner_apply]
  exact isRat_sum Finset.univ (fun i _ => isRat_mul (hb i) (ha i))

private lemma inner3_expand (a b : Point3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma riesz3 (f : Point3 →L[ℝ] ℝ) :
    ∃ v : Point3, ∀ x : Point3, f x = inner ℝ v x := by
  let v : Point3 := WithLp.toLp 2 (fun i : Fin 3 => f (EuclideanSpace.single i 1))
  refine ⟨v, fun x => ?_⟩
  have hx : x = ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hx]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial]

private def mk3 (x y z : ℝ) : Point3 := WithLp.toLp 2 ![x, y, z]

@[simp] private lemma mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] private lemma mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] private lemma mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

private def cross3 (u v : Point3) : Point3 :=
  mk3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

private noncomputable def det3 (u v w : Point3) : ℝ := inner ℝ (cross3 u v) w

private lemma det3_expand (u v w : Point3) :
    det3 u v w = (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
      (u 0 * v 1 - u 1 * v 0) * w 2 := by
  unfold det3
  rw [inner3_expand]
  simp [cross3]

private lemma inner_cross3_left (u v : Point3) : inner ℝ (cross3 u v) u = 0 := by
  rw [inner3_expand]; simp [cross3]; ring

private lemma inner_cross3_right (u v : Point3) : inner ℝ (cross3 u v) v = 0 := by
  rw [inner3_expand]; simp [cross3]; ring

private lemma cross3_antisymm (u v : Point3) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp [cross3, mk3] <;> ring

private lemma cross3_isRat3 {u v : Point3} (hu : IsRat3 u) (hv : IsRat3 v) :
    IsRat3 (cross3 u v) := by
  intro i; fin_cases i
  · exact isRat_sub (isRat_mul (hu 1) (hv 2)) (isRat_mul (hu 2) (hv 1))
  · exact isRat_sub (isRat_mul (hu 2) (hv 0)) (isRat_mul (hu 0) (hv 2))
  · exact isRat_sub (isRat_mul (hu 0) (hv 1)) (isRat_mul (hu 1) (hv 0))

private lemma det3_isRat {u v w : Point3} (hu : IsRat3 u) (hv : IsRat3 v) (hw : IsRat3 w) :
    IsRat (det3 u v w) :=
  isRat_inner3 (cross3_isRat3 hu hv) hw

private lemma det3_cyclic (u v w : Point3) : det3 u v w = det3 v w u := by
  rw [det3_expand, det3_expand]; ring

private lemma det3_swap12 (u v w : Point3) : det3 u v w = -det3 v u w := by
  rw [det3_expand, det3_expand]; ring

/-- Cramer's rule in `ℝ³`: unique solution of `⟨nᵢ, x⟩ = cᵢ` when `det3 n₀ n₁ n₂ ≠ 0`. -/
private noncomputable def cramer3 (n₀ n₁ n₂ : Point3) (r₀ r₁ r₂ : ℝ) : Point3 :=
  (det3 n₀ n₁ n₂)⁻¹ • (r₀ • cross3 n₁ n₂ + r₁ • cross3 n₂ n₀ + r₂ • cross3 n₀ n₁)

private lemma inner_cramer3 (n₀ n₁ n₂ : Point3) (r₀ r₁ r₂ : ℝ) (hdet : det3 n₀ n₁ n₂ ≠ 0) :
    inner ℝ n₀ (cramer3 n₀ n₁ n₂ r₀ r₁ r₂) = r₀ ∧
    inner ℝ n₁ (cramer3 n₀ n₁ n₂ r₀ r₁ r₂) = r₁ ∧
    inner ℝ n₂ (cramer3 n₀ n₁ n₂ r₀ r₁ r₂) = r₂ := by
  have h10 : inner ℝ n₀ (cross3 n₁ n₂) = det3 n₀ n₁ n₂ := by
    rw [real_inner_comm]; exact (det3_cyclic n₀ n₁ n₂).symm
  have h20 : inner ℝ n₀ (cross3 n₂ n₀) = 0 := by rw [real_inner_comm]; exact inner_cross3_right n₂ n₀
  have h30 : inner ℝ n₀ (cross3 n₀ n₁) = 0 := by rw [real_inner_comm]; exact inner_cross3_left n₀ n₁
  have h11 : inner ℝ n₁ (cross3 n₁ n₂) = 0 := by rw [real_inner_comm]; exact inner_cross3_left n₁ n₂
  have h21 : inner ℝ n₁ (cross3 n₂ n₀) = det3 n₀ n₁ n₂ := by
    rw [real_inner_comm]; exact ((det3_cyclic n₀ n₁ n₂).trans (det3_cyclic n₁ n₂ n₀)).symm
  have h31 : inner ℝ n₁ (cross3 n₀ n₁) = 0 := by rw [real_inner_comm]; exact inner_cross3_right n₀ n₁
  have h12 : inner ℝ n₂ (cross3 n₁ n₂) = 0 := by rw [real_inner_comm]; exact inner_cross3_right n₁ n₂
  have h22 : inner ℝ n₂ (cross3 n₂ n₀) = 0 := by rw [real_inner_comm]; exact inner_cross3_left n₂ n₀
  have h32 : inner ℝ n₂ (cross3 n₀ n₁) = det3 n₀ n₁ n₂ := by rw [real_inner_comm]; rfl
  unfold cramer3
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, h10, h20, h30]
    field_simp [hdet]; ring
  · rw [real_inner_smul_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, h11, h21, h31]
    field_simp [hdet]; ring
  · rw [real_inner_smul_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, h12, h22, h32]
    field_simp [hdet]; ring

private lemma eq_cramer3_of_inner {n₀ n₁ n₂ x : Point3} {r₀ r₁ r₂ : ℝ}
    (hdet : det3 n₀ n₁ n₂ ≠ 0)
    (h0 : inner ℝ n₀ x = r₀) (h1 : inner ℝ n₁ x = r₁) (h2 : inner ℝ n₂ x = r₂) :
    x = cramer3 n₀ n₁ n₂ r₀ r₁ r₂ := by
  have ⟨g0, g1, g2⟩ := inner_cramer3 n₀ n₁ n₂ r₀ r₁ r₂ hdet
  set y := x - cramer3 n₀ n₁ n₂ r₀ r₁ r₂
  have hy0 : inner ℝ n₀ y = 0 := by rw [inner_sub_right, h0, g0, sub_self]
  have hy1 : inner ℝ n₁ y = 0 := by rw [inner_sub_right, h1, g1, sub_self]
  have hy2 : inner ℝ n₂ y = 0 := by rw [inner_sub_right, h2, g2, sub_self]
  rw [inner3_expand] at hy0 hy1 hy2
  rw [det3_expand] at hdet
  have hzero : ∀ i : Fin 3, y i = 0 := by
    intro i; fin_cases i
    · have hcomb : ((n₀ 1 * n₁ 2 - n₀ 2 * n₁ 1) * n₂ 0 + (n₀ 2 * n₁ 0 - n₀ 0 * n₁ 2) * n₂ 1 +
          (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) * n₂ 2) * y 0 = 0 := by
        linear_combination (n₁ 1 * n₂ 2 - n₁ 2 * n₂ 1) * hy0 +
          (n₂ 1 * n₀ 2 - n₂ 2 * n₀ 1) * hy1 + (n₀ 1 * n₁ 2 - n₀ 2 * n₁ 1) * hy2
      exact (mul_eq_zero.mp hcomb).resolve_left hdet
    · have hcomb : ((n₀ 1 * n₁ 2 - n₀ 2 * n₁ 1) * n₂ 0 + (n₀ 2 * n₁ 0 - n₀ 0 * n₁ 2) * n₂ 1 +
          (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) * n₂ 2) * y 1 = 0 := by
        linear_combination (n₁ 2 * n₂ 0 - n₁ 0 * n₂ 2) * hy0 +
          (n₂ 2 * n₀ 0 - n₂ 0 * n₀ 2) * hy1 + (n₀ 2 * n₁ 0 - n₀ 0 * n₁ 2) * hy2
      exact (mul_eq_zero.mp hcomb).resolve_left hdet
    · have hcomb : ((n₀ 1 * n₁ 2 - n₀ 2 * n₁ 1) * n₂ 0 + (n₀ 2 * n₁ 0 - n₀ 0 * n₁ 2) * n₂ 1 +
          (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) * n₂ 2) * y 2 = 0 := by
        linear_combination (n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0) * hy0 +
          (n₂ 0 * n₀ 1 - n₂ 1 * n₀ 0) * hy1 + (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) * hy2
      exact (mul_eq_zero.mp hcomb).resolve_left hdet
  exact sub_eq_zero.mp (by ext i; exact hzero i)

private lemma cramer3_isRat3 {n₀ n₁ n₂ : Point3} {r₀ r₁ r₂ : ℝ}
    (hn0 : IsRat3 n₀) (hn1 : IsRat3 n₁) (hn2 : IsRat3 n₂)
    (hr0 : IsRat r₀) (hr1 : IsRat r₁) (hr2 : IsRat r₂) :
    IsRat3 (cramer3 n₀ n₁ n₂ r₀ r₁ r₂) :=
  isRat3_smul (isRat_inv (det3_isRat hn0 hn1 hn2))
    (isRat3_add
      (isRat3_add (isRat3_smul hr0 (cross3_isRat3 hn1 hn2))
        (isRat3_smul hr1 (cross3_isRat3 hn2 hn0)))
      (isRat3_smul hr2 (cross3_isRat3 hn0 hn1)))

private lemma cross3_ne_zero_of_not_collinear {a b c : Point3}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Point3)) : cross3 (b - a) (c - a) ≠ 0 := by
  intro hz
  apply h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hab : b = a
  · refine ⟨a, c - a, ?_⟩
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hab]⟩
    · exact ⟨1, by simp⟩
  · have hcoord : ∃ i : Fin 3, (b - a) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hab (sub_eq_zero.mp (by ext i; exact hall i))
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨a, b - a, ?_⟩
    rintro x (hx | hx | hx)
    · rw [hx]; exact ⟨0, by simp⟩
    · rw [hx]; exact ⟨1, by simp⟩
    · rw [hx]
      refine ⟨(c - a) i / (b - a) i, ?_⟩
      have h0 : (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) = 0 := congrArg (· 0) hz
      have h1 : (b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2) = 0 := congrArg (· 1) hz
      have h2 : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := congrArg (· 2) hz
      ext j
      symm
      fin_cases i <;> fin_cases j
      · have hi' : b 0 - a 0 ≠ 0 := hi
        change (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = c 0
        field_simp [hi']; ring
      · have hi' : b 0 - a 0 ≠ 0 := hi
        change (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = c 1
        field_simp [hi']; linear_combination -h2
      · have hi' : b 0 - a 0 ≠ 0 := hi
        change (c 0 - a 0) / (b 0 - a 0) * (b 2 - a 2) + a 2 = c 2
        field_simp [hi']; linear_combination h1
      · have hi' : b 1 - a 1 ≠ 0 := hi
        change (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0 = c 0
        field_simp [hi']; linear_combination h2
      · have hi' : b 1 - a 1 ≠ 0 := hi
        change (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1 = c 1
        field_simp [hi']; ring
      · have hi' : b 1 - a 1 ≠ 0 := hi
        change (c 1 - a 1) / (b 1 - a 1) * (b 2 - a 2) + a 2 = c 2
        field_simp [hi']; linear_combination -h0
      · have hi' : b 2 - a 2 ≠ 0 := hi
        change (c 2 - a 2) / (b 2 - a 2) * (b 0 - a 0) + a 0 = c 0
        field_simp [hi']; linear_combination -h1
      · have hi' : b 2 - a 2 ≠ 0 := hi
        change (c 2 - a 2) / (b 2 - a 2) * (b 1 - a 1) + a 1 = c 1
        field_simp [hi']; linear_combination h0
      · have hi' : b 2 - a 2 ≠ 0 := hi
        change (c 2 - a 2) / (b 2 - a 2) * (b 2 - a 2) + a 2 = c 2
        field_simp [hi']; ring

private lemma not_collinear_of_cross3_ne_zero {a b c : Point3}
    (h : cross3 (b - a) (c - a) ≠ 0) : ¬ Collinear ℝ ({a, b, c} : Set Point3) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, v, hv⟩ := hcol
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  apply h
  ext i
  have hba : b - a = (rb - ra) • v := by
    rw [hrb, hra, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
  have hca : c - a = (rc - ra) • v := by
    rw [hrc, hra, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
  rw [hba, hca]
  fin_cases i <;> simp [cross3, mk3] <;> ring

private lemma exists_triple_not_collinear {S : Finset Point3}
    (h : ¬ Collinear ℝ (S : Set Point3)) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ¬ Collinear ℝ ({a, b, c} : Set Point3) := by
  by_contra hall
  push Not at hall
  apply h
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases h2 : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := h2
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun c hc => ?_⟩
      have hcol := hall a ha b hb c hc
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      obtain ⟨p, v, hv⟩ := hcol
      obtain ⟨ra, hra⟩ := hv a (by simp)
      obtain ⟨rb, hrb⟩ := hv b (by simp)
      obtain ⟨rc, hrc⟩ := hv c (by simp)
      have hne_r : rb - ra ≠ 0 := by
        intro heq
        apply hba
        rw [hrb, hra, sub_eq_zero.mp heq]
      refine ⟨(rc - ra) / (rb - ra), ?_⟩
      have hba_eq : b - a = (rb - ra) • v := by
        rw [hrb, hra, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
      have hca_eq : c - a = (rc - ra) • v := by
        rw [hrc, hra, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
      rw [vadd_eq_add, hba_eq, smul_smul, div_mul_cancel₀ _ hne_r, ← hca_eq, sub_add_cancel]
    · push Not at h2
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      exact ⟨a, 0, fun x hx => ⟨0, by rw [h2 x hx]; simp⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty]
    exact collinear_empty ℝ Point3

/-- Every point of `convexHull ℝ (S : Set Point3)` is a convex combination of `S`. -/
private lemma mem_convexHull_finset_iff {S : Finset Point3} {z : Point3} :
    z ∈ convexHull ℝ (S : Set Point3) ↔
      ∃ w : Point3 → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ (∑ x ∈ S, w x = 1) ∧
        (∑ x ∈ S, w x • x = z) := by
  constructor
  · intro hz
    rw [convexHull_eq] at hz
    obtain ⟨ι, t, w, f, hw0, hw1, hfS, hcm⟩ := hz
    refine ⟨fun x => ∑ i ∈ t.filter (fun i => f i = x), w i, ?_, ?_, ?_⟩
    · intro x _
      exact Finset.sum_nonneg (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
    · rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => hfS i hi) w] at hw1
      exact hw1
    · rw [Finset.centerMass_eq_of_sum_1 t f hw1] at hcm
      rw [← hcm]
      have hfib := Finset.sum_fiberwise_of_maps_to (g := f) (s := t) (t := S)
        (fun i hi => hfS i hi) (fun i => w i • f i)
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
  · rintro ⟨w, hw0, hw1, hsum⟩
    have hcm : S.centerMass w id = z := by
      rw [Finset.centerMass_eq_of_sum_1 S id hw1]
      exact hsum
    rw [← hcm]
    exact S.centerMass_mem_convexHull hw0 (by linarith) (fun x hx => hx)

/-- Exposed face of a finite convex hull: `{z ∈ conv(S) | ⟨v, z⟩ = c} = conv(S.filter (⟨v, ·⟩ = c))`. -/
private lemma exposed_face_eq_convexHull {S : Finset Point3} (v : Point3) (c : ℝ)
    (hle : ∀ x ∈ S, inner ℝ v x ≤ c) :
    {z ∈ convexHull ℝ (S : Set Point3) | inner ℝ v z = c} =
      convexHull ℝ ((S.filter (fun x => inner ℝ v x = c) : Finset Point3) : Set Point3) := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_convexHull_finset_iff]
  constructor
  · rintro ⟨⟨w, hw0, hw1, rfl⟩, heq⟩
    have hzero : ∀ x ∈ S, inner ℝ v x < c → w x = 0 := by
      intro x hx hlt
      by_contra hne
      have hpos : 0 < w x := lt_of_le_of_ne (hw0 x hx) (Ne.symm hne)
      have hstrict : ∑ y ∈ S, w y * inner ℝ v y < ∑ y ∈ S, w y * c := by
        apply Finset.sum_lt_sum
        · intro y hy
          exact mul_le_mul_of_nonneg_left (hle y hy) (hw0 y hy)
        · exact ⟨x, hx, mul_lt_mul_of_pos_left hlt hpos⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hstrict
      rw [inner_sum] at heq
      simp_rw [real_inner_smul_right] at heq
      linarith
    let F := S.filter (fun x => inner ℝ v x = c)
    refine ⟨w, fun x hx => hw0 x (Finset.mem_filter.mp hx).1, ?_, ?_⟩
    · rw [← hw1]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxF
      have hlt : inner ℝ v x < c := lt_of_le_of_ne (hle x hx) (fun e => hxF (Finset.mem_filter.mpr ⟨hx, e⟩))
      exact hzero x hx hlt
    · apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxF
      have hlt : inner ℝ v x < c := lt_of_le_of_ne (hle x hx) (fun e => hxF (Finset.mem_filter.mpr ⟨hx, e⟩))
      rw [hzero x hx hlt, zero_smul]
  · rintro ⟨w, hw0, hw1, rfl⟩
    let F := S.filter (fun x => inner ℝ v x = c)
    have hFsub : F ⊆ S := Finset.filter_subset _ _
    refine ⟨?_, ?_⟩
    · refine ⟨fun x => if x ∈ F then w x else 0, ?_, ?_, ?_⟩
      · intro x _
        dsimp only
        split_ifs with hx
        · exact hw0 x hx
        · exact le_refl 0
      · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hFsub]
        exact hw1
      · simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hFsub]
        rfl
    · rw [inner_sum]
      calc ∑ x ∈ F, inner ℝ v (w x • x)
          = ∑ x ∈ F, w x * c := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [real_inner_smul_right, (Finset.mem_filter.mp hx).2]
        _ = (∑ x ∈ F, w x) * c := (Finset.sum_mul F w c).symm
        _ = c := by rw [hw1, one_mul]

private lemma mem_facets_iff (P : ConvexPolyhedron) (F : Finset Point3) :
    F ∈ facets P ↔ IsFacet P F := by
  unfold facets
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Every pair of distinct facets intersects in the convex hull of their common vertices. -/
private lemma facet_inter_convexHull (P : ConvexPolyhedron) {F G : Finset Point3}
    (hF : IsFacet P F) (hG : IsFacet P G) :
    convexHull ℝ (F : Set Point3) ∩ convexHull ℝ (G : Set Point3) =
      convexHull ℝ ((F ∩ G : Finset Point3) : Set Point3) := by
  obtain ⟨_, vF, _, cF, hleF, hEqF, _, _⟩ := hF
  obtain ⟨_, vG, _, cG, hleG, hEqG, _, _⟩ := hG
  have hleFG : ∀ x ∈ P.vertices, inner ℝ (vF + vG) x ≤ cF + cG := by
    intro x hx
    rw [inner_add_left]
    exact add_le_add (hleF x hx) (hleG x hx)
  have hfilt : P.vertices.filter (fun x => inner ℝ (vF + vG) x = cF + cG) = F ∩ G := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, hEqF, hEqG, inner_add_left]
    constructor
    · rintro ⟨hx, heq⟩
      have h1 := hleF x hx
      have h2 := hleG x hx
      exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩
    · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hx, by linarith⟩
  rw [← hfilt, ← exposed_face_eq_convexHull (vF + vG) (cF + cG) hleFG]
  rw [hEqF, hEqG, ← exposed_face_eq_convexHull vF cF hleF, ← exposed_face_eq_convexHull vG cG hleG]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_add_left]
  constructor
  · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hz, by linarith⟩
  · rintro ⟨hz, heq⟩
    have hle1 : inner ℝ vF z ≤ cF := by
      obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hz
      rw [inner_sum]
      calc ∑ x ∈ P.vertices, inner ℝ vF (w x • x)
          ≤ ∑ x ∈ P.vertices, w x * cF := Finset.sum_le_sum fun x hx => by
            rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hleF x hx) (hw0 x hx)
        _ = cF := by rw [← Finset.sum_mul, hw1, one_mul]
    have hle2 : inner ℝ vG z ≤ cG := by
      obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hz
      rw [inner_sum]
      calc ∑ x ∈ P.vertices, inner ℝ vG (w x • x)
          ≤ ∑ x ∈ P.vertices, w x * cG := Finset.sum_le_sum fun x hx => by
            rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hleG x hx) (hw0 x hx)
        _ = cG := by rw [← Finset.sum_mul, hw1, one_mul]
    exact ⟨⟨hz, by linarith⟩, ⟨hz, by linarith⟩⟩

/-- Purely combinatorial characterization of `IsEdge P x y`: `F ∩ G = {x, y}` for two distinct facets. -/
private lemma isEdge_iff_facets_inter (P : ConvexPolyhedron) {x y : Point3} :
    IsEdge P x y ↔ x ∈ P.vertices ∧ y ∈ P.vertices ∧ x ≠ y ∧
      ∃ F G : Finset Point3, IsFacet P F ∧ IsFacet P G ∧ F ≠ G ∧ F ∩ G = {x, y} := by
  constructor
  · rintro ⟨hx, hy, hxy, F, G, hF, hG, hFG, hxF, hyF, hxG, hyG, hseg⟩
    refine ⟨hx, hy, hxy, F, G, hF, hG, hFG, ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hz_sub : z ∈ convexHull ℝ ((F ∩ G : Finset Point3) : Set Point3) :=
        subset_convexHull ℝ _ hz
      rw [← facet_inter_convexHull P hF hG, hseg] at hz_sub
      by_contra hne
      push Not at hne
      have hzV : z ∈ P.vertices := hF.1 (Finset.mem_inter.mp hz).1
      have hseg_sub : segment ℝ x y ⊆ convexHull ℝ ((P.vertices.erase z : Finset Point3) : Set Point3) := by
        rw [← convexHull_pair]
        apply convexHull_mono
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rw [Finset.mem_coe, Finset.mem_erase]
        rcases hu with rfl | rfl
        · exact ⟨hne.1.symm, hx⟩
        · exact ⟨hne.2.symm, hy⟩
      exact P.vertices_extreme z hzV (hseg_sub hz_sub)
    · rintro (rfl | rfl)
      · exact Finset.mem_inter.mpr ⟨hxF, hxG⟩
      · exact Finset.mem_inter.mpr ⟨hyF, hyG⟩
  · rintro ⟨hx, hy, hxy, F, G, hF, hG, hFG, hinter⟩
    have hxFG : x ∈ F ∩ G := by rw [hinter]; simp
    have hyFG : y ∈ F ∩ G := by rw [hinter]; simp
    refine ⟨hx, hy, hxy, F, G, hF, hG, hFG,
      (Finset.mem_inter.mp hxFG).1, (Finset.mem_inter.mp hyFG).1,
      (Finset.mem_inter.mp hxFG).2, (Finset.mem_inter.mp hyFG).2, ?_⟩
    rw [facet_inter_convexHull P hF hG, hinter, Finset.coe_insert, Finset.coe_singleton]
    exact convexHull_pair x y

/-- Every vertex of a `ConvexPolyhedron` is strictly separated from the remaining vertices. -/
private lemma exists_strict_sep_vertex (P : ConvexPolyhedron) {x : Point3} (hx : x ∈ P.vertices) :
    ∃ v : Point3, ∀ y ∈ P.vertices, y ≠ x → inner ℝ v y < inner ℝ v x := by
  have hcomp : IsCompact (convexHull ℝ ((P.vertices.erase x : Finset Point3) : Set Point3)) :=
    (P.vertices.erase x).finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ (convexHull ℝ ((P.vertices.erase x : Finset Point3) : Set Point3)) :=
    convex_convexHull ℝ _
  obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed
    (P.vertices_extreme x hx)
  obtain ⟨v, hv⟩ := riesz3 f
  refine ⟨-v, fun y hy hyx => ?_⟩
  have hmem : y ∈ convexHull ℝ ((P.vertices.erase x : Finset Point3) : Set Point3) :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  have h1 := hfb y hmem
  rw [hv] at hfx h1
  rw [inner_neg_left, inner_neg_left]
  linarith

private lemma ne_of_not_collinear_triple {a b c : Point3}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Point3)) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply h
    rw [Set.insert_eq_of_mem (by simp)]; exact collinear_pair ℝ a c
  · rintro rfl; apply h
    have hset : ({a, b, a} : Set Point3) = {a, b} := by ext x; simp; tauto
    rw [hset]; exact collinear_pair ℝ a b
  · rintro rfl; apply h
    have hset : ({a, b, b} : Set Point3) = {a, b} := by ext x; simp
    rw [hset]; exact collinear_pair ℝ a b

/-- If three non-collinear vertices of `P` do not lie in a common facet of `P`, then the plane
    through them strictly separates two vertices of `P`. -/
private lemma exists_opposite_sides_of_not_coplanar_facet (P : ConvexPolyhedron)
    {a b c : Point3} (ha : a ∈ P.vertices) (hb : b ∈ P.vertices) (hc : c ∈ P.vertices)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Point3))
    (hnoF : ∀ F ∈ facets P, ¬ (a ∈ F ∧ b ∈ F ∧ c ∈ F)) :
    (∃ x ∈ P.vertices, 0 < det3 (b - a) (c - a) (x - a)) ∧
    (∃ y ∈ P.vertices, det3 (b - a) (c - a) (y - a) < 0) := by
  set n := cross3 (b - a) (c - a)
  have hn : n ≠ 0 := cross3_ne_zero_of_not_collinear hnc
  have ⟨hne_ab, hne_ac, hne_bc⟩ := ne_of_not_collinear_triple hnc
  have hnb : inner ℝ n b = inner ℝ n a := by
    have h := inner_cross3_left (b - a) (c - a)
    rw [inner_sub_right] at h; linarith
  have hnc_eq : inner ℝ n c = inner ℝ n a := by
    have h := inner_cross3_right (b - a) (c - a)
    rw [inner_sub_right] at h; linarith
  have hdet_eq : ∀ x : Point3, det3 (b - a) (c - a) (x - a) = inner ℝ n x - inner ℝ n a := by
    intro x; unfold det3; rw [inner_sub_right]
  have hcard3 : ∀ F : Finset Point3, a ∈ F → b ∈ F → c ∈ F → 3 ≤ F.card := by
    intro F haF hbF hcF
    have h3 : ({a, b, c} : Finset Point3) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, c} : Finset Point3).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_bc]
      · simp [hne_ab, hne_ac]
    exact hc3 ▸ Finset.card_le_card h3
  constructor
  · by_contra hall
    push Not at hall
    have hle : ∀ x ∈ P.vertices, inner ℝ n x ≤ inner ℝ n a := fun x hx => by
      have := hall x hx; rw [hdet_eq] at this; linarith
    let F := P.vertices.filter (fun x => inner ℝ n x = inner ℝ n a)
    have haF : a ∈ F := Finset.mem_filter.mpr ⟨ha, rfl⟩
    have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hb, hnb⟩
    have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hc, hnc_eq⟩
    have hsub3 : ({a, b, c} : Set Point3) ⊆ (F : Set Point3) := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have hF_nc : ¬ Collinear ℝ (F : Set Point3) := fun hc' => hnc (hc'.subset hsub3)
    have hIsF : IsFacet P F :=
      ⟨Finset.filter_subset _ _, n, hn, inner ℝ n a, hle, rfl, hcard3 F haF hbF hcF, hF_nc⟩
    exact hnoF F ((mem_facets_iff P F).mpr hIsF) ⟨haF, hbF, hcF⟩
  · by_contra hall
    push Not at hall
    have hle : ∀ x ∈ P.vertices, inner ℝ (-n) x ≤ inner ℝ (-n) a := fun x hx => by
      have := hall x hx; rw [hdet_eq] at this; rw [inner_neg_left, inner_neg_left]; linarith
    let F := P.vertices.filter (fun x => inner ℝ (-n) x = inner ℝ (-n) a)
    have haF : a ∈ F := Finset.mem_filter.mpr ⟨ha, rfl⟩
    have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hb, by rw [inner_neg_left, inner_neg_left, hnb]⟩
    have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hc, by rw [inner_neg_left, inner_neg_left, hnc_eq]⟩
    have hsub3 : ({a, b, c} : Set Point3) ⊆ (F : Set Point3) := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have hF_nc : ¬ Collinear ℝ (F : Set Point3) := fun hc' => hnc (hc'.subset hsub3)
    have hIsF : IsFacet P F :=
      ⟨Finset.filter_subset _ _, -n, neg_ne_zero.mpr hn, inner ℝ (-n) a, hle, rfl,
        hcard3 F haF hbF hcF, hF_nc⟩
    exact hnoF F ((mem_facets_iff P F).mpr hIsF) ⟨haF, hbF, hcF⟩

/-- Any 4 affinely independent points `p₀, p₁, p₂, p₃` (`det3 (p₁-p₀) (p₂-p₀) (p₃-p₀) ≠ 0`) have
    barycenter in the interior of their convex hull. -/
private lemma barycenter_mem_interior_simplex {p₀ p₁ p₂ p₃ : Point3}
    (hdet : det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0) :
    ((1 / 4 : ℝ) • p₀ + (1 / 4 : ℝ) • p₁ + (1 / 4 : ℝ) • p₂ + (1 / 4 : ℝ) • p₃) ∈
      interior (convexHull ℝ ({p₀, p₁, p₂, p₃} : Set Point3)) := by
  let u₁ := p₁ - p₀
  let u₂ := p₂ - p₀
  let u₃ := p₃ - p₀
  let m := (1 / 4 : ℝ) • p₀ + (1 / 4 : ℝ) • p₁ + (1 / 4 : ℝ) • p₂ + (1 / 4 : ℝ) • p₃
  -- Solve a₁ u₁ + a₂ u₂ + a₃ u₃ = y via explicit Cramer's rule with cross products
  let c₁ := cross3 u₂ u₃
  let c₂ := cross3 u₃ u₁
  let c₃ := cross3 u₁ u₂
  let D := det3 u₁ u₂ u₃
  have hD : D ≠ 0 := hdet
  let M : ℝ := (‖c₁‖ + ‖c₂‖ + ‖c₃‖ + 1) / |D|
  have hMpos : 0 < M := div_pos (by linarith [norm_nonneg c₁, norm_nonneg c₂, norm_nonneg c₃])
    (abs_pos.mpr hD)
  have hr : 0 < 1 / (16 * M) := div_pos one_pos (mul_pos (by norm_num) hMpos)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / (16 * M), hr, fun z hz => ?_⟩
  let y := z - m
  have hy_norm : ‖y‖ < 1 / (16 * M) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact hz
  let a₁ : ℝ := inner ℝ c₁ y / D
  let a₂ : ℝ := inner ℝ c₂ y / D
  let a₃ : ℝ := inner ℝ c₃ y / D
  have hbound : ∀ (c : Point3), ‖c‖ ≤ ‖c₁‖ + ‖c₂‖ + ‖c₃‖ + 1 → |inner ℝ c y / D| < 1 / 16 := by
    intro c hc
    rw [abs_div]
    have hcs : |inner ℝ c y| ≤ ‖c‖ * ‖y‖ := abs_real_inner_le_norm c y
    have h1 : |inner ℝ c y| / |D| ≤ (‖c‖ / |D|) * ‖y‖ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcs (abs_nonneg D)
    have h2 : ‖c‖ / |D| ≤ M := div_le_div_of_nonneg_right hc (abs_nonneg D)
    have h3 : (‖c‖ / |D|) * ‖y‖ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
    have h4 : M * ‖y‖ < M * (1 / (16 * M)) := mul_lt_mul_of_pos_left hy_norm hMpos
    have h5 : M * (1 / (16 * M)) = 1 / 16 := by field_simp [ne_of_gt hMpos]
    linarith
  have ha1 : |a₁| < 1 / 16 := hbound c₁ (by linarith [norm_nonneg c₂, norm_nonneg c₃])
  have ha2 : |a₂| < 1 / 16 := hbound c₂ (by linarith [norm_nonneg c₁, norm_nonneg c₃])
  have ha3 : |a₃| < 1 / 16 := hbound c₃ (by linarith [norm_nonneg c₁, norm_nonneg c₂])
  have hy_eq : a₁ • u₁ + a₂ • u₂ + a₃ • u₃ = y := by
    have hdet_c : det3 c₁ c₂ c₃ ≠ 0 := by
      have hid : det3 c₁ c₂ c₃ = D ^ 2 := by
        rw [det3_expand]
        simp only [c₁, c₂, c₃, cross3, mk3_0, mk3_1, mk3_2, D]
        rw [det3_expand]; ring
      rw [hid]; exact pow_ne_zero 2 hD
    have heq_y : ∀ k : Point3, k = a₁ • u₁ + a₂ • u₂ + a₃ • u₃ →
        inner ℝ c₁ k = inner ℝ c₁ y ∧ inner ℝ c₂ k = inner ℝ c₂ y ∧ inner ℝ c₃ k = inner ℝ c₃ y := by
      rintro _ rfl
      have h11 : inner ℝ c₁ u₁ = D := (det3_cyclic u₁ u₂ u₃).symm
      have h12 : inner ℝ c₁ u₂ = 0 := inner_cross3_left u₂ u₃
      have h13 : inner ℝ c₁ u₃ = 0 := inner_cross3_right u₂ u₃
      have h21 : inner ℝ c₂ u₁ = 0 := inner_cross3_right u₃ u₁
      have h22 : inner ℝ c₂ u₂ = D := ((det3_cyclic u₁ u₂ u₃).trans (det3_cyclic u₂ u₃ u₁)).symm
      have h23 : inner ℝ c₂ u₃ = 0 := inner_cross3_left u₃ u₁
      have h31 : inner ℝ c₃ u₁ = 0 := inner_cross3_left u₁ u₂
      have h32 : inner ℝ c₃ u₂ = 0 := inner_cross3_right u₁ u₂
      have h33 : inner ℝ c₃ u₃ = D := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, h11, h12, h13]; dsimp [a₁]; field_simp [hD]; ring
      · rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, h21, h22, h23]; dsimp [a₂]; field_simp [hD]; ring
      · rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, h31, h32, h33]; dsimp [a₃]; field_simp [hD]; ring
    have ⟨g1, g2, g3⟩ := heq_y _ rfl
    have e1 := eq_cramer3_of_inner hdet_c g1 g2 g3
    have e2 := eq_cramer3_of_inner hdet_c (rfl : inner ℝ c₁ y = inner ℝ c₁ y) rfl rfl
    exact e1.trans e2.symm
  have hw0 : 0 ≤ 1 / 4 - a₁ - a₂ - a₃ := by
    have h1 := (abs_lt.mp ha1).2; have h2 := (abs_lt.mp ha2).2; have h3 := (abs_lt.mp ha3).2
    linarith
  have hw1 : 0 ≤ 1 / 4 + a₁ := by have h1 := (abs_lt.mp ha1).1; linarith
  have hw2 : 0 ≤ 1 / 4 + a₂ := by have h2 := (abs_lt.mp ha2).1; linarith
  have hw3 : 0 ≤ 1 / 4 + a₃ := by have h3 := (abs_lt.mp ha3).1; linarith
  have hsum_w : (1 / 4 - a₁ - a₂ - a₃) + (1 / 4 + a₁) + (1 / 4 + a₂) + (1 / 4 + a₃) = 1 := by ring
  have hz_comb : (1 / 4 - a₁ - a₂ - a₃) • p₀ + (1 / 4 + a₁) • p₁ + (1 / 4 + a₂) • p₂ +
      (1 / 4 + a₃) • p₃ = z := by
    have hzm : z = m + y := by dsimp [y]; abel
    rw [hzm, ← hy_eq]
    ext i
    simp only [m, u₁, u₂, u₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [← hz_comb]
  have hsum_fin4 : ∑ i : Fin 4, (![1 / 4 - a₁ - a₂ - a₃, 1 / 4 + a₁, 1 / 4 + a₂, 1 / 4 + a₃] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]
    exact hsum_w
  have hmem := Finset.centerMass_mem_convexHull (R := ℝ) (s := ({p₀, p₁, p₂, p₃} : Set Point3))
    (t := (Finset.univ : Finset (Fin 4)))
    (w := ![1 / 4 - a₁ - a₂ - a₃, 1 / 4 + a₁, 1 / 4 + a₂, 1 / 4 + a₃])
    (z := ![p₀, p₁, p₂, p₃])
    (fun i _ => by fin_cases i <;> assumption)
    (by rw [hsum_fin4]; exact one_pos)
    (fun i _ => by fin_cases i <;> simp)
  have hcm : (Finset.univ : Finset (Fin 4)).centerMass
      ![1 / 4 - a₁ - a₂ - a₃, 1 / 4 + a₁, 1 / 4 + a₂, 1 / 4 + a₃] ![p₀, p₁, p₂, p₃] =
      (1 / 4 - a₁ - a₂ - a₃) • p₀ + (1 / 4 + a₁) • p₁ + (1 / 4 + a₂) • p₂ + (1 / 4 + a₃) • p₃ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_fin4, Fin.sum_univ_four]
    rfl
  rwa [hcm] at hmem

/-- Every `ConvexPolyhedron` contains 4 affinely independent vertices (`det3 ≠ 0`). -/
private lemma exists_simplex_vertices (P : ConvexPolyhedron) :
    ∃ p₀ ∈ P.vertices, ∃ p₁ ∈ P.vertices, ∃ p₂ ∈ P.vertices, ∃ p₃ ∈ P.vertices,
      det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨c, hc⟩ := P.full_dimensional
  have hc_hull : c ∈ convexHull ℝ (P.vertices : Set Point3) := interior_subset hc
  have hne : P.vertices.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hc_hull
    exact hc_hull
  obtain ⟨p₀, hp₀⟩ := hne
  -- Check whether all vertices lie in a proper affine subspace
  by_cases hcol : Collinear ℝ (P.vertices : Set Point3)
  · rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨a, v, hv⟩ := hcol
    -- Pick a nonzero vector w orthogonal to v
    obtain ⟨w, hw0, hwv⟩ : ∃ w : Point3, w ≠ 0 ∧ inner ℝ w v = 0 := by
      by_cases hv0 : v = 0
      · exact ⟨mk3 1 0 0, by intro h; have := congrArg (· 0) h; simp [mk3] at this, by rw [hv0, inner_zero_right]⟩
      · by_cases h1 : cross3 v (mk3 1 0 0) ≠ 0
        · exact ⟨cross3 v (mk3 1 0 0), h1, inner_cross3_left v (mk3 1 0 0)⟩
        · push Not at h1
          have h2 : cross3 v (mk3 0 1 0) ≠ 0 := by
            intro h2
            apply hv0
            ext i; fin_cases i
            · have := congrArg (· 2) h2; simp [cross3, mk3] at this; exact this
            · have := congrArg (· 2) h1; simp [cross3, mk3] at this; exact this
            · have := congrArg (· 1) h1; simp [cross3, mk3] at this; exact this
          exact ⟨cross3 v (mk3 0 1 0), h2, inner_cross3_left v (mk3 0 1 0)⟩
    have hconst : ∀ z ∈ convexHull ℝ (P.vertices : Set Point3), inner ℝ w z = inner ℝ w a := by
      intro z hz
      obtain ⟨wt, _, hwt1, rfl⟩ := mem_convexHull_finset_iff.mp hz
      rw [inner_sum]
      calc ∑ x ∈ P.vertices, inner ℝ w (wt x • x)
          = ∑ x ∈ P.vertices, wt x * inner ℝ w a := by
            refine Finset.sum_congr rfl fun x hx => ?_
            obtain ⟨r, hr⟩ := hv x hx
            rw [real_inner_smul_right, hr, vadd_eq_add, inner_add_right, real_inner_smul_right,
              hwv, mul_zero, zero_add]
        _ = inner ℝ w a := by rw [← Finset.sum_mul, hwt1, one_mul]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    let t := r / (2 * ‖w‖)
    have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hw0))
    have hmem : c + t • w ∈ convexHull ℝ (P.vertices : Set Point3) := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      dsimp [t]; field_simp [ne_of_gt (norm_pos_iff.mpr hw0)]; linarith)
    have h1 := hconst c hc_hull
    have h2 := hconst (c + t • w) hmem
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1] at h2
    have hpos : 0 < t * ‖w‖ ^ 2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hw0))
    linarith
  · obtain ⟨a, ha, b, hb, d, hd, hnc⟩ := exists_triple_not_collinear hcol
    set n := cross3 (b - a) (d - a)
    have hn : n ≠ 0 := cross3_ne_zero_of_not_collinear hnc
    have hconst : ∀ z ∈ convexHull ℝ (P.vertices : Set Point3), inner ℝ n z = inner ℝ n a := by
      intro z hz
      obtain ⟨wt, _, hwt1, rfl⟩ := mem_convexHull_finset_iff.mp hz
      rw [inner_sum]
      calc ∑ x ∈ P.vertices, inner ℝ n (wt x • x)
          = ∑ x ∈ P.vertices, wt x * inner ℝ n a := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have h0 := hall a ha b hb d hd x hx
            unfold det3 at h0
            rw [inner_sub_right] at h0
            rw [real_inner_smul_right, show inner ℝ n x = inner ℝ n a from sub_eq_zero.mp h0]
        _ = inner ℝ n a := by rw [← Finset.sum_mul, hwt1, one_mul]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    let t := r / (2 * ‖n‖)
    have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hn))
    have hmem : c + t • n ∈ convexHull ℝ (P.vertices : Set Point3) := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      dsimp [t]; field_simp [ne_of_gt (norm_pos_iff.mpr hn)]; linarith)
    have h1 := hconst c hc_hull
    have h2 := hconst (c + t • n) hmem
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1] at h2
    have hpos : 0 < t * ‖n‖ ^ 2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith

/-- A nonzero vector orthogonal to two non-collinear difference vectors is a nonzero scalar
    multiple of their cross product. -/
private lemma eq_smul_cross3_of_orth {u w v : Point3} (hn : cross3 u w ≠ 0) (hv : v ≠ 0)
    (ho1 : inner ℝ v u = 0) (ho2 : inner ℝ v w = 0) :
    ∃ s : ℝ, s ≠ 0 ∧ v = s • cross3 u w := by
  set n3 := cross3 u w
  have hdet : det3 u w n3 ≠ 0 := by
    unfold det3
    rw [real_inner_self_eq_norm_sq]
    exact ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hn))
  let s := inner ℝ n3 v / ‖n3‖ ^ 2
  have hnorm2 : ‖n3‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hv_eq : v = s • n3 := by
    have g1 : inner ℝ u (s • n3) = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
    have g2 : inner ℝ w (s • n3) = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_cross3_right, mul_zero]
    have g3 : inner ℝ n3 (s • n3) = inner ℝ n3 v := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [s]; exact div_mul_cancel₀ _ hnorm2
    have h1 : inner ℝ u v = 0 := by rw [real_inner_comm]; exact ho1
    have h2 : inner ℝ w v = 0 := by rw [real_inner_comm]; exact ho2
    have e1 := eq_cramer3_of_inner hdet h1 h2 (rfl : inner ℝ n3 v = inner ℝ n3 v)
    have e2 := eq_cramer3_of_inner hdet g1 g2 g3
    exact e1.trans e2.symm
  exact ⟨s, fun hs => hv (by rw [hv_eq, hs, zero_smul]), hv_eq⟩

private lemma not_collinear_three_distinct_vertices (P : ConvexPolyhedron) {a b c : Point3}
    (haV : a ∈ P.vertices) (hbV : b ∈ P.vertices) (hcV : c ∈ P.vertices)
    (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_bc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set Point3) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, v, hv⟩ := hcol
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  have hrab : ra ≠ rb := fun e => hne_ab (by rw [hra, hrb, e])
  have hrac : ra ≠ rc := fun e => hne_ac (by rw [hra, hrc, e])
  have hrbc : rb ≠ rc := fun e => hne_bc (by rw [hrb, hrc, e])
  have hmid : ∀ (x y z : Point3) (rx ry rz : ℝ),
      x ∈ P.vertices → y ∈ P.vertices → z ∈ P.vertices →
      x ≠ y → y ≠ z →
      x = rx • v +ᵥ p → y = ry • v +ᵥ p → z = rz • v +ᵥ p →
      rx < ry → ry < rz → False := by
    intro x y z rx ry rz hxV hyV hzV hxy hyz hx' hy' hz' h1 h2
    let t := (ry - rx) / (rz - rx)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hy_seg : y = (1 - t) • x + t • z := by
      rw [hx', hy', hz', vadd_eq_add, vadd_eq_add, vadd_eq_add]
      have hne : rz - rx ≠ 0 := by linarith
      have hcoeff : (1 - t) * rx + t * rz = ry := by dsimp [t]; field_simp [hne]; ring
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -v i * hcoeff
    have hmem : y ∈ convexHull ℝ ((P.vertices.erase y : Finset Point3) : Set Point3) := by
      have hseg : y ∈ segment ℝ x z := ⟨1 - t, t, by linarith, ht0, by ring, hy_seg.symm⟩
      have hsub : ({x, z} : Set Point3) ⊆ ((P.vertices.erase y : Finset Point3) : Set Point3) := by
        rintro u (rfl | rfl)
        · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy, hxV⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyz.symm, hzV⟩)
      exact convexHull_mono hsub (by rwa [convexHull_pair])
    exact P.vertices_extreme y hyV hmem
  rcases lt_or_gt_of_ne hrab with hab | hba
  · rcases lt_or_gt_of_ne hrac with hac | hca
    · rcases lt_or_gt_of_ne hrbc with hbc | hcb
      · exact hmid a b c ra rb rc haV hbV hcV hne_ab hne_bc hra hrb hrc hab hbc
      · exact hmid a c b ra rc rb haV hcV hbV hne_ac hne_bc.symm hra hrc hrb hac hcb
    · exact hmid c a b rc ra rb hcV haV hbV hne_ac.symm hne_ab hrc hra hrb hca hab
  · rcases lt_or_gt_of_ne hrbc with hbc | hcb
    · rcases lt_or_gt_of_ne hrac with hac | hca
      · exact hmid b a c rb ra rc hbV haV hcV hne_ab.symm hne_ac hrb hra hrc hba hac
      · exact hmid b c a rb rc ra hbV hcV haV hne_bc hne_ac.symm hrb hrc hra hbc hca
    · exact hmid c b a rc rb ra hcV hbV haV hne_bc.symm hne_ab.symm hrc hrb hra hcb hba

private lemma continuous_det3_fin4 : Continuous (fun p : Fin 4 → Point3 =>
    det3 (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)) := by
  have hc : ∀ (j : Fin 4) (k : Fin 3), Continuous (fun p : Fin 4 → Point3 => p j k - p 0 k) :=
    fun j k => ((EuclideanSpace.proj k).continuous.comp (continuous_apply j)).sub
      ((EuclideanSpace.proj k).continuous.comp (continuous_apply 0))
  have hfun : (fun p : Fin 4 → Point3 => det3 (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)) =
      fun p => ((p 1 1 - p 0 1) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 1 - p 0 1)) * (p 3 0 - p 0 0) +
        ((p 1 2 - p 0 2) * (p 2 0 - p 0 0) - (p 1 0 - p 0 0) * (p 2 2 - p 0 2)) * (p 3 1 - p 0 1) +
        ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) * (p 3 2 - p 0 2) := by
    ext p; rw [det3_expand]; rfl
  rw [hfun]
  exact (((((hc 1 1).mul (hc 2 2)).sub ((hc 1 2).mul (hc 2 1))).mul (hc 3 0)).add
    ((((hc 1 2).mul (hc 2 0)).sub ((hc 1 0).mul (hc 2 2))).mul (hc 3 1))).add
    ((((hc 1 0).mul (hc 2 1)).sub ((hc 1 1).mul (hc 2 0))).mul (hc 3 2))

private lemma open_det3_pos (a b c d : Point3) (hpos : 0 < det3 (b - a) (c - a) (d - a)) :
    ∃ δ > 0, ∀ a' b' c' d', dist a' a < δ → dist b' b < δ → dist c' c < δ → dist d' d < δ →
      0 < det3 (b' - a') (c' - a') (d' - a') := by
  let f : (Fin 4 → Point3) → ℝ := fun p => det3 (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)
  let p0 : Fin 4 → Point3 := ![a, b, c, d]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp continuous_det3_fin4 p0 (f p0) hpos
  refine ⟨δ, hδ, fun a' b' c' d' ha hb hc hd => ?_⟩
  let p' : Fin 4 → Point3 := ![a', b', c', d']
  have hdist : dist p' p0 < δ := (dist_pi_lt_iff hδ).mpr (fun i => by fin_cases i <;> assumption)
  have hval := hball p' hdist
  rw [Real.dist_eq] at hval
  have := (abs_lt.mp hval).1
  change 0 < f p'
  linarith

private lemma open_det3_neg (a b c d : Point3) (hneg : det3 (b - a) (c - a) (d - a) < 0) :
    ∃ δ > 0, ∀ a' b' c' d', dist a' a < δ → dist b' b < δ → dist c' c < δ → dist d' d < δ →
      det3 (b' - a') (c' - a') (d' - a') < 0 := by
  let f : (Fin 4 → Point3) → ℝ := fun p => det3 (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)
  let p0 : Fin 4 → Point3 := ![a, b, c, d]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp continuous_det3_fin4 p0 (-f p0) (neg_pos.mpr hneg)
  refine ⟨δ, hδ, fun a' b' c' d' ha hb hc hd => ?_⟩
  let p' : Fin 4 → Point3 := ![a', b', c', d']
  have hdist : dist p' p0 < δ := (dist_pi_lt_iff hδ).mpr (fun i => by fin_cases i <;> assumption)
  have hval := hball p' hdist
  rw [Real.dist_eq] at hval
  have := (abs_lt.mp hval).2
  change f p' < 0
  linarith

private lemma open_not_collinear (a b c : Point3) (hnc : ¬ Collinear ℝ ({a, b, c} : Set Point3)) :
    ∃ δ > 0, ∀ a' b' c', dist a' a < δ → dist b' b < δ → dist c' c < δ →
      ¬ Collinear ℝ ({a', b', c'} : Set Point3) := by
  have hc : ∀ (j : Fin 3) (k : Fin 3), Continuous (fun p : Fin 3 → Point3 => p j k - p 0 k) :=
    fun j k => ((EuclideanSpace.proj k).continuous.comp (continuous_apply j)).sub
      ((EuclideanSpace.proj k).continuous.comp (continuous_apply 0))
  let f : (Fin 3 → Point3) → ℝ := fun p => ‖cross3 (p 1 - p 0) (p 2 - p 0)‖ ^ 2
  have hcont : Continuous f := by
    have hfun : f = fun p =>
        ((p 1 1 - p 0 1) * (p 2 2 - p 0 2) - (p 1 2 - p 0 2) * (p 2 1 - p 0 1)) ^ 2 +
        ((p 1 2 - p 0 2) * (p 2 0 - p 0 0) - (p 1 0 - p 0 0) * (p 2 2 - p 0 2)) ^ 2 +
        ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) ^ 2 := by
      ext p
      dsimp [f]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [cross3, mk3]
    rw [hfun]
    exact (((((hc 1 1).mul (hc 2 2)).sub ((hc 1 2).mul (hc 2 1))).pow 2).add
      ((((hc 1 2).mul (hc 2 0)).sub ((hc 1 0).mul (hc 2 2))).pow 2)).add
      ((((hc 1 0).mul (hc 2 1)).sub ((hc 1 1).mul (hc 2 0))).pow 2)
  let p0 : Fin 3 → Point3 := ![a, b, c]
  have hpos : 0 < f p0 := sq_pos_of_pos (norm_pos_iff.mpr (cross3_ne_zero_of_not_collinear hnc))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont p0 (f p0) hpos
  refine ⟨δ, hδ, fun a' b' c' ha hb hc' => ?_⟩
  let p' : Fin 3 → Point3 := ![a', b', c']
  have hdist : dist p' p0 < δ := (dist_pi_lt_iff hδ).mpr (fun i => by fin_cases i <;> assumption)
  have hval := hball p' hdist
  rw [Real.dist_eq] at hval
  have hp : 0 < f p' := by linarith [(abs_lt.mp hval).1]
  apply not_collinear_of_cross3_ne_zero
  intro hz
  change 0 < ‖cross3 (b' - a') (c' - a')‖ ^ 2 at hp
  rw [hz, norm_zero, zero_pow (by norm_num)] at hp
  exact lt_irrefl 0 hp

private lemma exists_sep_delta (P : ConvexPolyhedron) {x : Point3} (hx : x ∈ P.vertices) :
    ∃ δ > 0, ∃ v : Point3,
      ∀ q : Point3 → Point3, (∀ z ∈ P.vertices, dist (q z) z < δ) →
        ∀ y ∈ P.vertices, y ≠ x → inner ℝ v (q y) < inner ℝ v (q x) := by
  obtain ⟨v, hv⟩ := exists_strict_sep_vertex P hx
  have hpair : ∀ y ∈ P.vertices.erase x, ∃ δ > 0,
      ∀ qx qy : Point3, dist qx x < δ → dist qy y < δ → inner ℝ v qy < inner ℝ v qx := by
    intro y hy
    have hyx := Finset.mem_erase.mp hy
    have hgap : 0 < inner ℝ v x - inner ℝ v y := sub_pos.mpr (hv y hyx.2 hyx.1)
    let δ := (inner ℝ v x - inner ℝ v y) / (2 * (‖v‖ + 1))
    have hden : 0 < 2 * (‖v‖ + 1) := mul_pos (by norm_num) (by linarith [norm_nonneg v])
    refine ⟨δ, div_pos hgap hden, fun qx qy hqx hqy => ?_⟩
    have h1 : |inner ℝ v (qx - x)| ≤ ‖v‖ * dist qx x := by
      rw [dist_eq_norm]; exact abs_real_inner_le_norm v (qx - x)
    have h2 : |inner ℝ v (qy - y)| ≤ ‖v‖ * dist qy y := by
      rw [dist_eq_norm]; exact abs_real_inner_le_norm v (qy - y)
    rw [inner_sub_right] at h1 h2
    have h1' : inner ℝ v x - inner ℝ v qx ≤ ‖v‖ * δ := by
      have := (abs_le.mp h1).1
      have := mul_le_mul_of_nonneg_left (le_of_lt hqx) (norm_nonneg v)
      linarith
    have h2' : inner ℝ v qy - inner ℝ v y ≤ ‖v‖ * δ := by
      have := (abs_le.mp h2).2
      have := mul_le_mul_of_nonneg_left (le_of_lt hqy) (norm_nonneg v)
      linarith
    have h3 : 2 * (‖v‖ * δ) < inner ℝ v x - inner ℝ v y := by
      dsimp [δ]
      have hne1 : ‖v‖ + 1 ≠ 0 := by linarith [norm_nonneg v]
      have hmul : 2 * (‖v‖ * ((inner ℝ v x - inner ℝ v y) / (2 * (‖v‖ + 1)))) =
          (inner ℝ v x - inner ℝ v y) * (‖v‖ / (‖v‖ + 1)) := by field_simp [hne1]
      rw [hmul]
      have hlt1 : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one (by linarith [norm_nonneg v])).mpr (by linarith)
      nlinarith
    linarith
  choose δy hδy hprop using hpair
  let S := (P.vertices.erase x).attach
  let δ := if h : S.Nonempty then S.inf' h (fun y => δy y.1 y.2) else 1
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun y _ => hδy y.1 y.2)
    · exact one_pos
  refine ⟨δ, hδ, v, fun q hq y hy hyx => ?_⟩
  have hy' : y ∈ P.vertices.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  have hle : δ ≤ δy y hy' := by
    dsimp [δ]
    have hne : S.Nonempty := ⟨⟨y, hy'⟩, Finset.mem_attach _ _⟩
    rw [dif_pos hne]
    exact Finset.inf'_le (fun z => δy z.1 z.2) (Finset.mem_attach _ ⟨y, hy'⟩)
  exact hprop y hy' (q x) (q y) (lt_of_lt_of_le (hq x hx) hle) (lt_of_lt_of_le (hq y hy) hle)

/-- Perturbation stability of `ConvexPolyhedron`: if `q` is sufficiently close to `id` on
    `P.vertices` and preserves exact vertex-facet incidences with strict off-facet inequalities,
    then `q` induces a combinatorially isomorphic `ConvexPolyhedron` `Q` with identical facets
    and edges. -/
private theorem polyhedron_of_perturbed_incidences (P : ConvexPolyhedron) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : Point3 → Point3) (n' : Finset Point3 → Point3) (r' : Finset Point3 → ℝ),
        (∀ x ∈ P.vertices, dist (q x) x < δ) →
        (∀ F ∈ facets P, n' F ≠ 0 ∧
          (∀ x ∈ F, inner ℝ (n' F) (q x) = r' F) ∧
          (∀ x ∈ P.vertices, x ∉ F → inner ℝ (n' F) (q x) < r' F)) →
        Set.InjOn q (P.vertices : Set Point3) ∧
        ∃ Q : ConvexPolyhedron, Q.vertices = P.vertices.image q ∧
          facets Q = (facets P).image (fun F => F.image q) ∧
          ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, IsEdge Q (q x) (q y) ↔ IsEdge P x y := by
  choose δv hδv vv hvv using fun x (hx : x ∈ P.vertices) => exists_sep_delta P hx
  obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, hdet_s⟩ := exists_simplex_vertices P
  obtain ⟨δs, hδs, hsimp_det⟩ : ∃ δ > 0, ∀ q : Point3 → Point3, (∀ z ∈ P.vertices, dist (q z) z < δ) →
      det3 (q p₁ - q p₀) (q p₂ - q p₀) (q p₃ - q p₀) ≠ 0 := by
    rcases lt_or_gt_of_ne hdet_s with hlt | hgt
    · obtain ⟨δ, hδ, hp⟩ := open_det3_neg p₀ p₁ p₂ p₃ hlt
      exact ⟨δ, hδ, fun q hq => ne_of_lt (hp _ _ _ _ (hq p₀ hp₀) (hq p₁ hp₁) (hq p₂ hp₂) (hq p₃ hp₃))⟩
    · obtain ⟨δ, hδ, hp⟩ := open_det3_pos p₀ p₁ p₂ p₃ hgt
      exact ⟨δ, hδ, fun q hq => ne_of_gt (hp _ _ _ _ (hq p₀ hp₀) (hq p₁ hp₁) (hq p₂ hp₂) (hq p₃ hp₃))⟩
  have hfac_nc : ∀ F ∈ facets P, ∃ δ > 0, ∀ q : Point3 → Point3,
      (∀ z ∈ P.vertices, dist (q z) z < δ) → ¬ Collinear ℝ ((F.image q : Finset Point3) : Set Point3) := by
    intro F hF
    have hIsF := (mem_facets_iff P F).mp hF
    obtain ⟨hFsub, _, _, _, _, _, _, hncF⟩ := hIsF
    obtain ⟨a, ha, b, hb, c, hc, hnc3⟩ := exists_triple_not_collinear hncF
    obtain ⟨δ, hδ, hprop⟩ := open_not_collinear a b c hnc3
    refine ⟨δ, hδ, fun q hq hcol => ?_⟩
    apply hprop (q a) (q b) (q c) (hq a (hFsub ha)) (hq b (hFsub hb)) (hq c (hFsub hc))
    apply hcol.subset
    rintro _ (rfl | rfl | rfl) <;> exact Finset.mem_coe.mpr (Finset.mem_image_of_mem q ‹_›)
  choose δf hδf hfac_ok using hfac_nc
  let Triples := (P.vertices ×ˢ P.vertices ×ˢ P.vertices).filter fun t =>
    ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set Point3) ∧
    ∀ F ∈ facets P, ¬ (t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F)
  have htrip : ∀ t ∈ Triples, ∃ δ > 0, ∀ q : Point3 → Point3,
      (∀ z ∈ P.vertices, dist (q z) z < δ) →
      (∃ x ∈ P.vertices, 0 < det3 (q t.2.1 - q t.1) (q t.2.2 - q t.1) (q x - q t.1)) ∧
      (∃ y ∈ P.vertices, det3 (q t.2.1 - q t.1) (q t.2.2 - q t.1) (q y - q t.1) < 0) := by
    intro t ht
    obtain ⟨htV, hnc, hnoF⟩ := Finset.mem_filter.mp ht
    have ⟨ha, hbc⟩ := Finset.mem_product.mp htV
    have ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    obtain ⟨⟨x, hx, hpos⟩, ⟨y, hy, hneg⟩⟩ :=
      exists_opposite_sides_of_not_coplanar_facet P ha hb hc hnc hnoF
    obtain ⟨δ1, hδ1, h1⟩ := open_det3_pos t.1 t.2.1 t.2.2 x hpos
    obtain ⟨δ2, hδ2, h2⟩ := open_det3_neg t.1 t.2.1 t.2.2 y hneg
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun q hq => ⟨?_, ?_⟩⟩
    · exact ⟨x, hx, h1 _ _ _ _ (lt_of_lt_of_le (hq _ ha) (min_le_left _ _))
        (lt_of_lt_of_le (hq _ hb) (min_le_left _ _))
        (lt_of_lt_of_le (hq _ hc) (min_le_left _ _))
        (lt_of_lt_of_le (hq _ hx) (min_le_left _ _))⟩
    · exact ⟨y, hy, h2 _ _ _ _ (lt_of_lt_of_le (hq _ ha) (min_le_right _ _))
        (lt_of_lt_of_le (hq _ hb) (min_le_right _ _))
        (lt_of_lt_of_le (hq _ hc) (min_le_right _ _))
        (lt_of_lt_of_le (hq _ hy) (min_le_right _ _))⟩
  choose δt hδt htrip_ok using htrip
  let δV : ℝ := if h : P.vertices.attach.Nonempty then
    P.vertices.attach.inf' h (fun x => δv x.1 x.2) else 1
  let δF : ℝ := if h : (facets P).attach.Nonempty then
    (facets P).attach.inf' h (fun F => δf F.1 F.2) else 1
  let δT : ℝ := if h : Triples.attach.Nonempty then
    Triples.attach.inf' h (fun t => δt t.1 t.2) else 1
  have hδV : 0 < δV := by
    dsimp [δV]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun x _ => hδv x.1 x.2)
    · exact one_pos
  have hδF : 0 < δF := by
    dsimp [δF]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun F _ => hδf F.1 F.2)
    · exact one_pos
  have hδT : 0 < δT := by
    dsimp [δT]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun t _ => hδt t.1 t.2)
    · exact one_pos
  let δ := min (min δV δs) (min δF δT)
  have hδ : 0 < δ := lt_min (lt_min hδV hδs) (lt_min hδF hδT)
  refine ⟨δ, hδ, fun q n' r' hq hinc => ?_⟩
  have hqV : ∀ (x : Point3) (hx : x ∈ P.vertices), ∀ z ∈ P.vertices, dist (q z) z < δv x hx := by
    intro x hx z hz
    have hle : δV ≤ δv x hx := by
      dsimp [δV]
      have hne : P.vertices.attach.Nonempty := ⟨⟨x, hx⟩, Finset.mem_attach _ _⟩
      rw [dif_pos hne]
      exact Finset.inf'_le (fun u => δv u.1 u.2) (Finset.mem_attach _ ⟨x, hx⟩)
    exact lt_of_lt_of_le (hq z hz) ((min_le_left _ _).trans ((min_le_left _ _).trans hle))
  have hinj : Set.InjOn q (P.vertices : Set Point3) := by
    intro x hx y hy heq
    by_contra hne
    have hlt := hvv x hx q (hqV x hx) y hy (Ne.symm hne)
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  let Q : ConvexPolyhedron := {
    vertices := P.vertices.image q
    vertices_extreme := by
      intro qx hqx
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqx
      intro hmem
      obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hmem
      have hlt : ∀ u ∈ (P.vertices.image q).erase (q x), inner ℝ (vv x hx) u < inner ℝ (vv x hx) (q x) := by
        intro u hu
        obtain ⟨hne, huimg⟩ := Finset.mem_erase.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp huimg
        exact hvv x hx q (hqV x hx) y hy (fun e => hne (congrArg q e))
      have hstrict : ∑ u ∈ (P.vertices.image q).erase (q x), w u * inner ℝ (vv x hx) u <
          ∑ u ∈ (P.vertices.image q).erase (q x), w u * inner ℝ (vv x hx) (q x) := by
        obtain ⟨u₀, hu₀, hwpos⟩ : ∃ u₀ ∈ (P.vertices.image q).erase (q x), 0 < w u₀ := by
          by_contra hnone
          push Not at hnone
          have hsum0 : ∑ u ∈ (P.vertices.image q).erase (q x), w u = 0 :=
            Finset.sum_eq_zero (fun u hu => le_antisymm (hnone u hu) (hw0 u hu))
          linarith
        apply Finset.sum_lt_sum
        · intro u hu; exact mul_le_mul_of_nonneg_left (le_of_lt (hlt u hu)) (hw0 u hu)
        · exact ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hlt u₀ hu₀) hwpos⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hstrict
      have heq_in : inner ℝ (vv x hx) (q x) = ∑ u ∈ (P.vertices.image q).erase (q x),
          w u * inner ℝ (vv x hx) u := by
        calc inner ℝ (vv x hx) (q x)
            = inner ℝ (vv x hx) (∑ u ∈ (P.vertices.image q).erase (q x), w u • u) :=
              congrArg (inner ℝ (vv x hx)) hsum.symm
          _ = ∑ u ∈ (P.vertices.image q).erase (q x), w u * inner ℝ (vv x hx) u := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun u _ => real_inner_smul_right _ _ _
      linarith
    full_dimensional := by
      have hdet' := hsimp_det q (fun z hz => lt_of_lt_of_le (hq z hz)
        ((min_le_left _ _).trans (min_le_right _ _)))
      have hmem := barycenter_mem_interior_simplex hdet'
      have hsub : ({q p₀, q p₁, q p₂, q p₃} : Set Point3) ⊆ ((P.vertices.image q : Finset Point3) : Set Point3) := by
        rintro _ (rfl | rfl | rfl | rfl) <;> exact Finset.mem_coe.mpr (Finset.mem_image_of_mem q ‹_›)
      exact ⟨_, interior_mono (convexHull_mono hsub) hmem⟩
  }
  have hfac_fwd : ∀ F ∈ facets P, IsFacet Q (F.image q) := by
    intro F hF
    have hIsF := (mem_facets_iff P F).mp hF
    obtain ⟨hn'ne, heqF, hltF⟩ := hinc F hF
    have hsubQ : F.image q ⊆ Q.vertices := Finset.image_subset_image hIsF.1
    have hleQ : ∀ u ∈ Q.vertices, inner ℝ (n' F) u ≤ r' F := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      by_cases hxF : x ∈ F
      · exact le_of_eq (heqF x hxF)
      · exact le_of_lt (hltF x hx hxF)
    have hfiltQ : F.image q = Q.vertices.filter (fun u => inner ℝ (n' F) u = r' F) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Q]
      constructor
      · rintro ⟨x, hxF, rfl⟩
        exact ⟨⟨x, hIsF.1 hxF, rfl⟩, heqF x hxF⟩
      · rintro ⟨⟨x, hxV, rfl⟩, heq⟩
        by_contra hnot
        have hxF : x ∉ F := fun h => hnot ⟨x, h, rfl⟩
        exact ne_of_lt (hltF x hxV hxF) heq
    have hcardQ : 3 ≤ (F.image q).card := by
      rw [Finset.card_image_of_injOn (hinj.mono hIsF.1)]
      obtain ⟨_, _, _, _, _, _, hc, _⟩ := hIsF
      exact hc
    have hle_δF : δF ≤ δf F hF := by
      dsimp [δF]
      have hne : (facets P).attach.Nonempty := ⟨⟨F, hF⟩, Finset.mem_attach _ _⟩
      rw [dif_pos hne]
      exact Finset.inf'_le (fun G => δf G.1 G.2) (Finset.mem_attach _ ⟨F, hF⟩)
    have hncQ := hfac_ok F hF q (fun z hz =>
      lt_of_lt_of_le (hq z hz) ((min_le_right _ _).trans ((min_le_left _ _).trans hle_δF)))
    exact ⟨hsubQ, n' F, hn'ne, r' F, hleQ, hfiltQ, hcardQ, hncQ⟩
  have hfac_eq : facets Q = (facets P).image (fun F => F.image q) := by
    ext G
    rw [mem_facets_iff, Finset.mem_image]
    constructor
    · intro hG
      obtain ⟨hGsub, vG, hvG, cG, hleG, hEqG, _, hncG⟩ := hG
      obtain ⟨qa, hqa, qb, hqb, qc, hqc, hnc3⟩ := exists_triple_not_collinear hncG
      obtain ⟨a, haV, rfl⟩ := Finset.mem_image.mp (hGsub hqa)
      obtain ⟨b, hbV, rfl⟩ := Finset.mem_image.mp (hGsub hqb)
      obtain ⟨c, hcV, rfl⟩ := Finset.mem_image.mp (hGsub hqc)
      have ⟨hne_qab, hne_qac, hne_qbc⟩ := ne_of_not_collinear_triple hnc3
      have hne_ab : a ≠ b := fun e => hne_qab (congrArg q e)
      have hne_ac : a ≠ c := fun e => hne_qac (congrArg q e)
      have hne_bc : b ≠ c := fun e => hne_qbc (congrArg q e)
      have hv_eq_a : inner ℝ vG (q a) = cG := by
        have h := hqa; rw [hEqG] at h; exact (Finset.mem_filter.mp h).2
      have hv_eq_b : inner ℝ vG (q b) = cG := by
        have h := hqb; rw [hEqG] at h; exact (Finset.mem_filter.mp h).2
      have hv_eq_c : inner ℝ vG (q c) = cG := by
        have h := hqc; rw [hEqG] at h; exact (Finset.mem_filter.mp h).2
      have hcopl : ∃ F ∈ facets P, a ∈ F ∧ b ∈ F ∧ c ∈ F := by
        by_contra hnoF
        push Not at hnoF
        have hnc_abc := not_collinear_three_distinct_vertices P haV hbV hcV hne_ab hne_ac hne_bc
        have htmem : (a, b, c) ∈ Triples :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haV, Finset.mem_product.mpr ⟨hbV, hcV⟩⟩,
            hnc_abc, fun F hF ⟨h1, h2, h3⟩ => hnoF F hF h1 h2 h3⟩
        have hle_δT : δT ≤ δt (a, b, c) htmem := by
          dsimp [δT]
          have hne : Triples.attach.Nonempty := ⟨⟨(a, b, c), htmem⟩, Finset.mem_attach _ _⟩
          rw [dif_pos hne]
          exact Finset.inf'_le (fun u => δt u.1 u.2) (Finset.mem_attach _ ⟨(a, b, c), htmem⟩)
        obtain ⟨⟨x, hx, hpos⟩, ⟨y, hy, hneg⟩⟩ := htrip_ok (a, b, c) htmem q (fun z hz =>
          lt_of_lt_of_le (hq z hz) ((min_le_right _ _).trans ((min_le_right _ _).trans hle_δT)))
        obtain ⟨s, hs0, hvG_eq⟩ := eq_smul_cross3_of_orth
          (cross3_ne_zero_of_not_collinear hnc3) hvG
          (by rw [inner_sub_right, hv_eq_b, hv_eq_a, sub_self])
          (by rw [inner_sub_right, hv_eq_c, hv_eq_a, sub_self])
        have hxle : inner ℝ vG (q x - q a) ≤ 0 := by
          rw [inner_sub_right, hv_eq_a]
          linarith [hleG (q x) (Finset.mem_image_of_mem q hx)]
        have hyle : inner ℝ vG (q y - q a) ≤ 0 := by
          rw [inner_sub_right, hv_eq_a]
          linarith [hleG (q y) (Finset.mem_image_of_mem q hy)]
        rw [hvG_eq, real_inner_smul_left] at hxle hyle
        change s * det3 (q b - q a) (q c - q a) (q x - q a) ≤ 0 at hxle
        change s * det3 (q b - q a) (q c - q a) (q y - q a) ≤ 0 at hyle
        rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos <;> nlinarith
      obtain ⟨F, hF, haF, hbF, hcF⟩ := hcopl
      refine ⟨F, hF, ?_⟩
      obtain ⟨_, vF', hvF', cF', _, hEqF', _, _⟩ := hfac_fwd F hF
      have hqaF : q a ∈ F.image q := Finset.mem_image_of_mem q haF
      have hqbF : q b ∈ F.image q := Finset.mem_image_of_mem q hbF
      have hqcF : q c ∈ F.image q := Finset.mem_image_of_mem q hcF
      have hfa : inner ℝ vF' (q a) = cF' := by
        have h := hqaF; rw [hEqF'] at h; exact (Finset.mem_filter.mp h).2
      have hfb : inner ℝ vF' (q b) = cF' := by
        have h := hqbF; rw [hEqF'] at h; exact (Finset.mem_filter.mp h).2
      have hfc : inner ℝ vF' (q c) = cF' := by
        have h := hqcF; rw [hEqF'] at h; exact (Finset.mem_filter.mp h).2
      obtain ⟨s1, hs1, hv1⟩ := eq_smul_cross3_of_orth
        (cross3_ne_zero_of_not_collinear hnc3) hvG
        (by rw [inner_sub_right, hv_eq_b, hv_eq_a, sub_self])
        (by rw [inner_sub_right, hv_eq_c, hv_eq_a, sub_self])
      obtain ⟨s2, hs2, hv2⟩ := eq_smul_cross3_of_orth
        (cross3_ne_zero_of_not_collinear hnc3) hvF'
        (by rw [inner_sub_right, hfb, hfa, sub_self])
        (by rw [inner_sub_right, hfc, hfa, sub_self])
      rw [hEqG, hEqF']
      ext u
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hv_rel : vG = (s1 / s2) • vF' := by rw [hv1, hv2, smul_smul, div_mul_cancel₀ _ hs2]
      have hc_rel : cG = (s1 / s2) * cF' := by
        rw [← hv_eq_a, hv_rel, real_inner_smul_left, hfa]
      rw [hv_rel, hc_rel, real_inner_smul_left]
      exact (mul_right_inj' (div_ne_zero hs1 hs2)).symm
    · rintro ⟨F, hF, rfl⟩
      exact hfac_fwd F hF
  -- 4. Edge equivalence follows immediately from `isEdge_iff_facets_inter` + `hinj` + `hfac_eq`!
  refine ⟨hinj, Q, rfl, hfac_eq, fun x hx y hy => ?_⟩
  rw [isEdge_iff_facets_inter Q, isEdge_iff_facets_inter P]
  constructor
  · rintro ⟨_, _, hne, FQ, GQ, hFQ, hGQ, hFGQ, hinterQ⟩
    have hFQ' : FQ ∈ facets Q := (mem_facets_iff Q FQ).mpr hFQ
    have hGQ' : GQ ∈ facets Q := (mem_facets_iff Q GQ).mpr hGQ
    rw [hfac_eq, Finset.mem_image] at hFQ' hGQ'
    obtain ⟨F, hF, rfl⟩ := hFQ'
    obtain ⟨G, hG, rfl⟩ := hGQ'
    refine ⟨hx, hy, fun e => hne (congrArg q e), F, G,
      (mem_facets_iff P F).mp hF, (mem_facets_iff P G).mp hG,
      fun e => hFGQ (by rw [e]), ?_⟩
    have hFsub := ((mem_facets_iff P F).mp hF).1
    have hGsub := ((mem_facets_iff P G).mp hG).1
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzF, hzG⟩
      have hqz : q z ∈ F.image q ∩ G.image q :=
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem q hzF, Finset.mem_image_of_mem q hzG⟩
      rw [hinterQ, Finset.mem_insert, Finset.mem_singleton] at hqz
      rcases hqz with heq | heq
      · exact Or.inl (hinj (hFsub hzF) hx heq)
      · exact Or.inr (hinj (hFsub hzF) hy heq)
    · rintro (hz | hz)
      · rw [hz]
        have hqx : q x ∈ F.image q ∩ G.image q := by rw [hinterQ]; simp
        obtain ⟨u, huF, huq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hqx).1
        obtain ⟨v, hvG, hvq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hqx).2
        have hux : u = x := hinj (hFsub huF) hx huq
        have hvx : v = x := hinj (hGsub hvG) hx hvq
        exact ⟨hux ▸ huF, hvx ▸ hvG⟩
      · rw [hz]
        have hqy : q y ∈ F.image q ∩ G.image q := by rw [hinterQ]; simp
        obtain ⟨u, huF, huq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hqy).1
        obtain ⟨v, hvG, hvq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hqy).2
        have huy : u = y := hinj (hFsub huF) hy huq
        have hvy : v = y := hinj (hGsub hvG) hy hvq
        exact ⟨huy ▸ huF, hvy ▸ hvG⟩
  · rintro ⟨_, _, hne, F, G, hF, hG, hFG, hinter⟩
    have hF' : F ∈ facets P := (mem_facets_iff P F).mpr hF
    have hG' : G ∈ facets P := (mem_facets_iff P G).mpr hG
    refine ⟨Finset.mem_image_of_mem q hx, Finset.mem_image_of_mem q hy,
      fun e => hne (hinj hx hy e), F.image q, G.image q,
      hfac_fwd F hF', hfac_fwd G hG', ?_, ?_⟩
    · intro heq
      apply hFG
      ext z
      constructor
      · intro hzF
        have : q z ∈ G.image q := heq ▸ Finset.mem_image_of_mem q hzF
        obtain ⟨u, huG, huq⟩ := Finset.mem_image.mp this
        rwa [← hinj (hG.1 huG) (hF.1 hzF) huq]
      · intro hzG
        have : q z ∈ F.image q := heq.symm ▸ Finset.mem_image_of_mem q hzG
        obtain ⟨u, huF, huq⟩ := Finset.mem_image.mp this
        rwa [← hinj (hF.1 huF) (hG.1 hzG) huq]
    · ext u
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, haF, haq⟩, ⟨b, hbG, hba⟩⟩
        have hab : b = a := hinj (hG.1 hbG) (hF.1 haF) (hba.trans haq.symm)
        subst hab
        have haFG : b ∈ F ∩ G := Finset.mem_inter.mpr ⟨haF, hbG⟩
        rw [hinter, Finset.mem_insert, Finset.mem_singleton] at haFG
        rcases haFG with rfl | rfl
        · exact Or.inl haq.symm
        · exact Or.inr haq.symm
      · rintro (rfl | rfl)
        · have hxFG : x ∈ F ∩ G := by rw [hinter]; simp
          exact ⟨⟨x, (Finset.mem_inter.mp hxFG).1, rfl⟩, ⟨x, (Finset.mem_inter.mp hxFG).2, rfl⟩⟩
        · have hyFG : y ∈ F ∩ G := by rw [hinter]; simp
          exact ⟨⟨y, (Finset.mem_inter.mp hyFG).1, rfl⟩, ⟨y, (Finset.mem_inter.mp hyFG).2, rfl⟩⟩

/- ============================================================================
   SECTION 2: Translation, 3D Minkowski–Weyl H-Representation, Polar Duality
   ============================================================================ -/

private def HasRatApprox (P : ConvexPolyhedron) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Point3 → Point3,
    (∀ x ∈ P.vertices, IsRat3 (q x)) ∧
    Set.InjOn q (P.vertices : Set Point3) ∧
    (∃ Q : ConvexPolyhedron, Q.vertices = P.vertices.image q ∧
      facets Q = (facets P).image (fun F => F.image q) ∧
      ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, IsEdge Q (q x) (q y) ↔ IsEdge P x y) ∧
    ∀ x ∈ P.vertices, dist (q x) x < ε

private lemma exists_rat_mem_interior (P : ConvexPolyhedron) :
    ∃ c₀ : Point3, IsRat3 c₀ ∧ c₀ ∈ interior (convexHull ℝ (P.vertices : Set Point3)) := by
  obtain ⟨c, hc⟩ := P.full_dimensional
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨c₀, hrat, hdist⟩ := isRat3_near c (half_pos hr)
  refine ⟨c₀, hrat, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r / 2, half_pos hr, fun z hz => hball ?_⟩
  rw [Metric.mem_ball] at hz ⊢
  calc dist z c ≤ dist z c₀ + dist c₀ c := dist_triangle z c₀ c
    _ < r / 2 + r / 2 := add_lt_add hz hdist
    _ = r := add_halves r

private noncomputable def translatePolyhedron (P : ConvexPolyhedron) (t : Point3) :
    ConvexPolyhedron where
  vertices := P.vertices.image (· + t)
  vertices_extreme := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    intro hmem
    obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hmem
    apply P.vertices_extreme x hx
    rw [mem_convexHull_finset_iff]
    refine ⟨fun u => w (u + t), fun u hu => hw0 (u + t) ?_, ?_, ?_⟩
    · obtain ⟨hux, huV⟩ := Finset.mem_erase.mp hu
      exact Finset.mem_erase.mpr ⟨fun e => hux (add_right_cancel e), Finset.mem_image_of_mem _ huV⟩
    · rw [← hw1]
      symm
      refine Finset.sum_nbij (· - t) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hne, huimg⟩ := Finset.mem_erase.mp hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huimg
        rw [add_sub_cancel_right]
        exact Finset.mem_erase.mpr ⟨fun e => hne (by rw [e]), hv⟩
      · intro a _ b _ h; exact sub_left_inj.mp h
      · intro v hv
        obtain ⟨hvx, hvV⟩ := Finset.mem_erase.mp hv
        exact ⟨v + t, Finset.mem_erase.mpr ⟨fun e => hvx (add_right_cancel e),
          Finset.mem_image_of_mem _ hvV⟩, add_sub_cancel_right v t⟩
      · intro u _; rw [sub_add_cancel]
    · have hsum_sub : ∑ u ∈ P.vertices.erase x, w (u + t) • (u + t) = x + t := by
        rw [← hsum]
        refine Finset.sum_nbij (· + t) ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvx, hvV⟩ := Finset.mem_erase.mp hv
          exact Finset.mem_erase.mpr ⟨fun e => hvx (add_right_cancel e),
            Finset.mem_image_of_mem _ hvV⟩
        · intro a _ b _ h; exact add_right_cancel h
        · intro u hu
          obtain ⟨hne, huimg⟩ := Finset.mem_erase.mp hu
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huimg
          exact ⟨v, Finset.mem_erase.mpr ⟨fun e => hne (by rw [e]), hv⟩, rfl⟩
        · intro v _; rfl
      have hsum_w : ∑ u ∈ P.vertices.erase x, w (u + t) = 1 := by
        rw [← hw1]
        refine Finset.sum_nbij (· + t) ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvx, hvV⟩ := Finset.mem_erase.mp hv
          exact Finset.mem_erase.mpr ⟨fun e => hvx (add_right_cancel e),
            Finset.mem_image_of_mem _ hvV⟩
        · intro a _ b _ h; exact add_right_cancel h
        · intro u hu
          obtain ⟨hne, huimg⟩ := Finset.mem_erase.mp hu
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huimg
          exact ⟨v, Finset.mem_erase.mpr ⟨fun e => hne (by rw [e]), hv⟩, rfl⟩
        · intro v _; rfl
      have hexp : ∑ u ∈ P.vertices.erase x, w (u + t) • (u + t) =
          (∑ u ∈ P.vertices.erase x, w (u + t) • u) + (∑ u ∈ P.vertices.erase x, w (u + t)) • t := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => smul_add _ _ _
      rw [hexp, hsum_w, one_smul] at hsum_sub
      exact add_right_cancel hsum_sub
  full_dimensional := by
    obtain ⟨c, hc⟩ := P.full_dimensional
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    refine ⟨c + t, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz => ?_⟩)⟩
    have hz' : z - t ∈ convexHull ℝ (P.vertices : Set Point3) := hball (by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : z - t - c = z - (c + t) := by abel
      rw [heq]; exact hz)
    obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hz'
    rw [mem_convexHull_finset_iff]
    refine ⟨fun u => w (u - t), fun u hu => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      dsimp only; rw [add_sub_cancel_right]; exact hw0 v hv
    · rw [← hw1]
      refine Finset.sum_nbij (· - t) ?_ ?_ ?_ ?_
      · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu; rw [add_sub_cancel_right]; exact hv
      · intro a _ b _ h; exact sub_left_inj.mp h
      · intro v hv; exact ⟨v + t, Finset.mem_image_of_mem _ hv, add_sub_cancel_right v t⟩
      · intro u _; rfl
    · have h1 : ∑ u ∈ P.vertices.image (· + t), w (u - t) • u =
          ∑ v ∈ P.vertices, w v • (v + t) := by
        refine Finset.sum_nbij (· - t) ?_ ?_ ?_ ?_
        · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu; rw [add_sub_cancel_right]; exact hv
        · intro a _ b _ h; exact sub_left_inj.mp h
        · intro v hv; exact ⟨v + t, Finset.mem_image_of_mem _ hv, add_sub_cancel_right v t⟩
        · intro u _; rw [sub_add_cancel]
      rw [h1]
      have hexp : ∑ v ∈ P.vertices, w v • (v + t) = (∑ v ∈ P.vertices, w v • v) +
          (∑ v ∈ P.vertices, w v) • t := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => smul_add _ _ _
      rw [hexp, hsum, hw1, one_smul, sub_add_cancel]

private lemma facets_translatePolyhedron (P : ConvexPolyhedron) (t : Point3) :
    facets (translatePolyhedron P t) = (facets P).image (fun F => F.image (· + t)) := by
  have hcol_iff : ∀ S : Finset Point3,
      Collinear ℝ ((S.image (· + t) : Finset Point3) : Set Point3) ↔ Collinear ℝ (S : Set Point3) := by
    intro S
    simp only [collinear_iff_exists_forall_eq_smul_vadd, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨p, v, hv⟩
      refine ⟨p - t, v, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := hv (x + t) ⟨x, hx, rfl⟩
      refine ⟨r, ?_⟩
      rw [vadd_eq_add] at hr ⊢
      have := congrArg (· - t) hr
      simpa [add_sub_assoc] using this
    · rintro ⟨p, v, hv⟩
      refine ⟨p + t, v, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr⟩ := hv x hx
      refine ⟨r, ?_⟩
      rw [vadd_eq_add] at hr ⊢
      rw [hr]; abel
  ext G
  rw [mem_facets_iff, Finset.mem_image]
  constructor
  · rintro ⟨hGsub, v, hv, c, hle, hEq, hcard, hnc⟩
    let F := P.vertices.filter (fun x => inner ℝ v x = c - inner ℝ v t)
    have hGF : G = F.image (· + t) := by
      ext y
      rw [hEq, Finset.mem_filter, Finset.mem_image]
      simp only [translatePolyhedron, Finset.mem_image, F, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, heq⟩
        rw [inner_add_right] at heq
        exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
      · rintro ⟨x, ⟨hx, heq⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right]; linarith⟩
    refine ⟨F, (mem_facets_iff P F).mpr ⟨Finset.filter_subset _ _, v, hv, c - inner ℝ v t,
      fun x hx => by have := hle (x + t) (Finset.mem_image_of_mem _ hx); rw [inner_add_right] at this; linarith,
      rfl, ?_, ?_⟩, hGF.symm⟩
    · rw [hGF, Finset.card_image_of_injective _ (add_left_injective t)] at hcard; exact hcard
    · rw [hGF, hcol_iff] at hnc; exact hnc
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨hFsub, v, hv, c, hle, hEq, hcard, hnc⟩ := (mem_facets_iff P F).mp hF
    refine ⟨Finset.image_subset_image hFsub, v, hv, c + inner ℝ v t, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [inner_add_right]; linarith [hle x hx]
    · ext y
      simp only [translatePolyhedron, Finset.mem_image, Finset.mem_filter, hEq]
      constructor
      · rintro ⟨x, ⟨hx, heq⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, heq]⟩
      · rintro ⟨⟨x, hx, rfl⟩, heq⟩
        rw [inner_add_right] at heq
        exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
    · rw [Finset.card_image_of_injective _ (add_left_injective t)]; exact hcard
    · rw [hcol_iff]; exact hnc

private lemma hasRatApprox_of_translate_rat (P : ConvexPolyhedron) {t : Point3} (ht : IsRat3 t)
    (h : HasRatApprox (translatePolyhedron P t)) : HasRatApprox P := by
  intro ε hε
  obtain ⟨q', hrat', hinj', ⟨Q', hQ'V, hQ'F, hQ'E⟩, hdist'⟩ := h ε hε
  let q : Point3 → Point3 := fun x => q' (x + t) - t
  refine ⟨q, fun x hx => isRat3_sub (hrat' (x + t) (Finset.mem_image_of_mem _ hx)) ht, ?_, ?_, ?_⟩
  · intro x hx y hy heq
    have h1 : q' (x + t) = q' (y + t) := sub_left_inj.mp heq
    have h2 : x + t = y + t := hinj' (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) h1
    exact add_right_cancel h2
  · refine ⟨translatePolyhedron Q' (-t), ?_, ?_, ?_⟩
    · ext z
      simp only [translatePolyhedron, hQ'V, Finset.mem_image, q]
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by abel⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨q' (x + t), ⟨x + t, ⟨x, hx, rfl⟩, rfl⟩, by abel⟩
    · rw [facets_translatePolyhedron, hQ'F, facets_translatePolyhedron]
      ext G
      simp only [Finset.mem_image, q]
      constructor
      · rintro ⟨_, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩
        refine ⟨F, hF, ?_⟩
        ext z; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨q' (x + t), ⟨x + t, ⟨x, hx, rfl⟩, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
      · rintro ⟨F, hF, rfl⟩
        refine ⟨(F.image (· + t)).image q', ⟨F.image (· + t), ⟨F, hF, rfl⟩, rfl⟩, ?_⟩
        ext z; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨q' (x + t), ⟨x + t, ⟨x, hx, rfl⟩, rfl⟩, by abel⟩
    · intro x hx y hy
      have hEdge_tr : ∀ (R : ConvexPolyhedron) (s : Point3) (a b : Point3),
          a ∈ R.vertices → b ∈ R.vertices →
          (IsEdge (translatePolyhedron R s) (a + s) (b + s) ↔ IsEdge R a b) := by
        intro R s a b ha hb
        rw [isEdge_iff_facets_inter, isEdge_iff_facets_inter]
        simp only [translatePolyhedron, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hne, F', G', hF', hG', hFG', hinter⟩
          have hF'm : F' ∈ facets (translatePolyhedron R s) := (mem_facets_iff _ _).mpr hF'
          have hG'm : G' ∈ facets (translatePolyhedron R s) := (mem_facets_iff _ _).mpr hG'
          rw [facets_translatePolyhedron, Finset.mem_image] at hF'm hG'm
          obtain ⟨F, hF, rfl⟩ := hF'm
          obtain ⟨G, hG, rfl⟩ := hG'm
          refine ⟨ha, hb, fun e => hne (by rw [e]), F, G, (mem_facets_iff _ _).mp hF,
            (mem_facets_iff _ _).mp hG, fun e => hFG' (by rw [e]), ?_⟩
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          have hzs : z + s ∈ F.image (· + s) ∩ G.image (· + s) ↔ z ∈ F ∧ z ∈ G := by
            simp only [Finset.mem_inter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, he1⟩, ⟨v, hv, he2⟩⟩
              have huz : u = z := add_right_cancel he1
              have hvz : v = z := add_right_cancel he2
              exact ⟨huz ▸ hu, hvz ▸ hv⟩
            · rintro ⟨hzF, hzG⟩; exact ⟨⟨z, hzF, rfl⟩, ⟨z, hzG, rfl⟩⟩
          rw [← hzs, hinter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (e | e) <;> [exact Or.inl (add_right_cancel e); exact Or.inr (add_right_cancel e)]
          · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro ⟨_, _, hne, F, G, hF, hG, hFG, hinter⟩
          have hFm : F.image (· + s) ∈ facets (translatePolyhedron R s) := by
            rw [facets_translatePolyhedron]; exact Finset.mem_image_of_mem _ ((mem_facets_iff _ _).mpr hF)
          have hGm : G.image (· + s) ∈ facets (translatePolyhedron R s) := by
            rw [facets_translatePolyhedron]; exact Finset.mem_image_of_mem _ ((mem_facets_iff _ _).mpr hG)
          refine ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun e => hne (add_right_cancel e),
            F.image (· + s), G.image (· + s), (mem_facets_iff _ _).mp hFm, (mem_facets_iff _ _).mp hGm,
            fun e => hFG (Finset.image_injective (add_left_injective s) e), ?_⟩
          rw [← Finset.image_inter _ _ (add_left_injective s), hinter]
          simp
      have h1 := hEdge_tr Q' (-t) (q' (x + t)) (q' (y + t))
        (by rw [hQ'V]; exact Finset.mem_image_of_mem q' (Finset.mem_image_of_mem _ hx))
        (by rw [hQ'V]; exact Finset.mem_image_of_mem q' (Finset.mem_image_of_mem _ hy))
      have h2 := hQ'E (x + t) (Finset.mem_image_of_mem _ hx) (y + t) (Finset.mem_image_of_mem _ hy)
      have h3 := hEdge_tr P t x y hx hy
      have hqx : q x = q' (x + t) + (-t) := by dsimp [q]; abel
      have hqy : q y = q' (y + t) + (-t) := by dsimp [q]; abel
      rw [hqx, hqy, h1, h2, h3]
  · intro x hx
    have hd := hdist' (x + t) (Finset.mem_image_of_mem _ hx)
    rw [dist_eq_norm] at hd ⊢
    have heq : q x - x = q' (x + t) - (x + t) := by dsimp [q]; abel
    rw [heq]; exact hd

/-- When `0 ∈ interior (convexHull ℝ P.vertices)`, any supporting functional `(v, c)` with `v ≠ 0`
    and `∀ x ∈ P.vertices, inner ℝ v x ≤ c` satisfies `0 < c`. -/
private lemma support_const_pos_of_zero_mem_interior (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {v : Point3} (hv : v ≠ 0) {c : ℝ} (hle : ∀ x ∈ P.vertices, inner ℝ v x ≤ c) : 0 < c := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let t := r / (2 * ‖v‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hv))
  have hmem : t • v ∈ convexHull ℝ (P.vertices : Set Point3) := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    dsimp [t]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]; linarith)
  obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hmem
  have hle_t : inner ℝ v (t • v) ≤ c := by
    rw [← hsum, inner_sum]
    calc ∑ x ∈ P.vertices, inner ℝ v (w x • x)
        ≤ ∑ x ∈ P.vertices, w x * c := Finset.sum_le_sum fun x hx => by
          rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hle x hx) (hw0 x hx)
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle_t
  have hpos : 0 < t * ‖v‖ ^ 2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hv))
  linarith

private lemma isFacet_card_ge_three {P : ConvexPolyhedron} {F : Finset Point3}
    (hF : IsFacet P F) : 3 ≤ F.card := by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := hF; exact hc

private lemma isFacet_not_collinear {P : ConvexPolyhedron} {F : Finset Point3}
    (hF : IsFacet P F) : ¬ Collinear ℝ (F : Set Point3) := by
  obtain ⟨_, _, _, _, _, _, _, hnc⟩ := hF; exact hnc

private lemma exists_orth_to_two (a d : Point3) :
    ∃ w : Point3, w ≠ 0 ∧ inner ℝ w a = 0 ∧ inner ℝ w d = 0 := by
  by_cases hcr : cross3 a d ≠ 0
  · exact ⟨cross3 a d, hcr, inner_cross3_left a d, inner_cross3_right a d⟩
  · push Not at hcr
    by_cases ha0 : a = 0
    · by_cases hd0 : d = 0
      · exact ⟨mk3 1 0 0, by intro h; have := congrArg (· 0) h; simp [mk3] at this,
          by rw [ha0, inner_zero_right], by rw [hd0, inner_zero_right]⟩
      · by_cases h1 : cross3 d (mk3 1 0 0) ≠ 0
        · exact ⟨cross3 d (mk3 1 0 0), h1, by rw [ha0, inner_zero_right], inner_cross3_left d _⟩
        · push Not at h1
          have h2 : cross3 d (mk3 0 1 0) ≠ 0 := by
            intro h2; apply hd0; ext i; fin_cases i
            · have := congrArg (· 2) h2; simp [cross3, mk3] at this; exact this
            · have := congrArg (· 2) h1; simp [cross3, mk3] at this; exact this
            · have := congrArg (· 1) h1; simp [cross3, mk3] at this; exact this
          exact ⟨cross3 d (mk3 0 1 0), h2, by rw [ha0, inner_zero_right], inner_cross3_left d _⟩
    · have hd_mult : ∃ t : ℝ, d = t • a := by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, a i ≠ 0 := by
          by_contra hall; push Not at hall; exact ha0 (by ext i; exact hall i)
        refine ⟨d i / a i, ?_⟩
        have h0' : a 1 * d 2 - a 2 * d 1 = 0 := congrArg (· 0) hcr
        have h1' : a 2 * d 0 - a 0 * d 2 = 0 := congrArg (· 1) hcr
        have h2' : a 0 * d 1 - a 1 * d 0 = 0 := congrArg (· 2) hcr
        ext j; fin_cases i <;> fin_cases j
        · have hi' : a 0 ≠ 0 := hi; change d 0 = d 0 / a 0 * a 0; field_simp [hi']
        · have hi' : a 0 ≠ 0 := hi; change d 1 = d 0 / a 0 * a 1; field_simp [hi']; linear_combination h2'
        · have hi' : a 0 ≠ 0 := hi; change d 2 = d 0 / a 0 * a 2; field_simp [hi']; linear_combination -h1'
        · have hi' : a 1 ≠ 0 := hi; change d 0 = d 1 / a 1 * a 0; field_simp [hi']; linear_combination -h2'
        · have hi' : a 1 ≠ 0 := hi; change d 1 = d 1 / a 1 * a 1; field_simp [hi']
        · have hi' : a 1 ≠ 0 := hi; change d 2 = d 1 / a 1 * a 2; field_simp [hi']; linear_combination h0'
        · have hi' : a 2 ≠ 0 := hi; change d 0 = d 2 / a 2 * a 0; field_simp [hi']; linear_combination h1'
        · have hi' : a 2 ≠ 0 := hi; change d 1 = d 2 / a 2 * a 1; field_simp [hi']; linear_combination -h0'
        · have hi' : a 2 ≠ 0 := hi; change d 2 = d 2 / a 2 * a 2; field_simp [hi']
      obtain ⟨t, rfl⟩ := hd_mult
      by_cases h1 : cross3 a (mk3 1 0 0) ≠ 0
      · exact ⟨cross3 a (mk3 1 0 0), h1, inner_cross3_left a _,
          by rw [real_inner_smul_right, inner_cross3_left, mul_zero]⟩
      · push Not at h1
        have h2 : cross3 a (mk3 0 1 0) ≠ 0 := by
          intro h2; apply ha0; ext i; fin_cases i
          · have := congrArg (· 2) h2; simp [cross3, mk3] at this; exact this
          · have := congrArg (· 2) h1; simp [cross3, mk3] at this; exact this
          · have := congrArg (· 1) h1; simp [cross3, mk3] at this; exact this
        exact ⟨cross3 a (mk3 0 1 0), h2, inner_cross3_left a _,
          by rw [real_inner_smul_right, inner_cross3_left, mul_zero]⟩

/-- Normalized outward normal `n_F` of a facet `F` when `0 ∈ interior P`: `⟨n_F, x⟩ ≤ 1` on `P`
    and `F = {x ∈ P.vertices | ⟨n_F, x⟩ = 1}`. -/
private noncomputable def facetNormal (P : ConvexPolyhedron)
    (_h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (F : Finset Point3) : Point3 :=
  if hF : F ∈ facets P then
    let h := (mem_facets_iff P F).mp hF
    let v := h.2.choose
    let c := h.2.choose_spec.2.choose
    c⁻¹ • v
  else 0

private lemma facetNormal_spec (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F : Finset Point3} (hF : F ∈ facets P) :
    facetNormal P h0 F ≠ 0 ∧
    (∀ x ∈ P.vertices, inner ℝ (facetNormal P h0 F) x ≤ 1) ∧
    F = P.vertices.filter (fun x => inner ℝ (facetNormal P h0 F) x = 1) := by
  have h := (mem_facets_iff P F).mp hF
  set v := h.2.choose
  have hv_spec := h.2.choose_spec
  set c := hv_spec.2.choose
  have hc_spec := hv_spec.2.choose_spec
  have hv : v ≠ 0 := hv_spec.1
  have hle : ∀ x ∈ P.vertices, inner ℝ v x ≤ c := hc_spec.1
  have hEq : F = P.vertices.filter (fun x => inner ℝ v x = c) := hc_spec.2.1
  have hcpos : 0 < c := support_const_pos_of_zero_mem_interior P h0 hv hle
  have hne : c ≠ 0 := ne_of_gt hcpos
  have hnf : facetNormal P h0 F = c⁻¹ • v := dif_pos hF
  rw [hnf]
  refine ⟨smul_ne_zero (inv_ne_zero hne) hv, ?_, ?_⟩
  · intro x hx
    rw [real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hle x hx) (inv_nonneg.mpr (le_of_lt hcpos))
    rwa [inv_mul_cancel₀ hne] at h1
  · rw [hEq]
    ext x
    simp only [Finset.mem_filter, real_inner_smul_left]
    refine and_congr_right fun _ => ?_
    constructor
    · intro e; rw [e, inv_mul_cancel₀ hne]
    · intro e
      have := congrArg (c * ·) e
      rwa [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at this

private lemma det3_ne_zero_of_noncollinear_on_plane {a b c n : Point3}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Point3))
    (ha : inner ℝ n a = 1) (hb : inner ℝ n b = 1) (hc : inner ℝ n c = 1) :
    det3 a b c ≠ 0 := by
  have hn0 : n ≠ 0 := fun e => by rw [e, inner_zero_left] at ha; linarith
  have ho1 : inner ℝ n (b - a) = 0 := by rw [inner_sub_right, hb, ha, sub_self]
  have ho2 : inner ℝ n (c - a) = 0 := by rw [inner_sub_right, hc, ha, sub_self]
  obtain ⟨s, hs, hns⟩ := eq_smul_cross3_of_orth (cross3_ne_zero_of_not_collinear hnc) hn0 ho1 ho2
  have hid : det3 a b c = inner ℝ (cross3 (b - a) (c - a)) a := by
    rw [det3_expand, inner3_expand]
    simp [cross3, mk3]
    ring
  rw [hid]
  intro hz
  have h1 : inner ℝ n a = 0 := by rw [hns, real_inner_smul_left, hz, mul_zero]
  linarith

private lemma facetNormal_unique (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F : Finset Point3} (hF : F ∈ facets P) {n : Point3}
    (hn : ∀ x ∈ F, inner ℝ n x = 1) : n = facetNormal P h0 F := by
  have ⟨_, _, hEq⟩ := facetNormal_spec P h0 hF
  have hnc := isFacet_not_collinear ((mem_facets_iff P F).mp hF)
  obtain ⟨a, ha, b, hb, c, hc, hnc3⟩ := exists_triple_not_collinear hnc
  have hfa : inner ℝ (facetNormal P h0 F) a = 1 := by
    have h := ha; rw [hEq] at h; exact (Finset.mem_filter.mp h).2
  have hfb : inner ℝ (facetNormal P h0 F) b = 1 := by
    have h := hb; rw [hEq] at h; exact (Finset.mem_filter.mp h).2
  have hfc : inner ℝ (facetNormal P h0 F) c = 1 := by
    have h := hc; rw [hEq] at h; exact (Finset.mem_filter.mp h).2
  have hdet := det3_ne_zero_of_noncollinear_on_plane hnc3 hfa hfb hfc
  have ha' : inner ℝ a n = 1 := by rw [real_inner_comm]; exact hn a ha
  have hb' : inner ℝ b n = 1 := by rw [real_inner_comm]; exact hn b hb
  have hc' : inner ℝ c n = 1 := by rw [real_inner_comm]; exact hn c hc
  have hfa' : inner ℝ a (facetNormal P h0 F) = 1 := by rw [real_inner_comm]; exact hfa
  have hfb' : inner ℝ b (facetNormal P h0 F) = 1 := by rw [real_inner_comm]; exact hfb
  have hfc' : inner ℝ c (facetNormal P h0 F) = 1 := by rw [real_inner_comm]; exact hfc
  exact (eq_cramer3_of_inner hdet ha' hb' hc').trans (eq_cramer3_of_inner hdet hfa' hfb' hfc').symm

private lemma facetNormal_injOn (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    Set.InjOn (facetNormal P h0) (facets P : Set (Finset Point3)) := by
  intro F hF G hG heq
  have ⟨_, _, hEqF⟩ := facetNormal_spec P h0 hF
  have ⟨_, _, hEqG⟩ := facetNormal_spec P h0 hG
  rw [hEqF, hEqG, heq]

/-- Tilting lemma: any nonempty collinear exposed face `{x ∈ P.vertices | ⟨u, x⟩ = 1}`
    can be tilted to a strictly larger exposed face preserving `⟨u', z⟩ = 1`. -/
private lemma tilt_exposed_face (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {u z : Point3} (hle : ∀ x ∈ P.vertices, inner ℝ u x ≤ 1)
    (hz : z ∈ convexHull ℝ ((P.vertices.filter (fun x => inner ℝ u x = 1) : Finset Point3) : Set Point3))
    (hcol : Collinear ℝ ((P.vertices.filter (fun x => inner ℝ u x = 1) : Finset Point3) : Set Point3)) :
    ∃ u' : Point3, (∀ x ∈ P.vertices, inner ℝ u' x ≤ 1) ∧
      inner ℝ u' z = 1 ∧
      P.vertices.filter (fun x => inner ℝ u x = 1) ⊂
        P.vertices.filter (fun x => inner ℝ u' x = 1) := by
  let E := P.vertices.filter (fun x => inner ℝ u x = 1)
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨a, d, had⟩ := hcol
  obtain ⟨w, hw0, hwa, hwd⟩ := exists_orth_to_two a d
  have hwE : ∀ x ∈ E, inner ℝ w x = 0 := by
    intro x hx
    obtain ⟨r, hr⟩ := had x hx
    rw [hr, vadd_eq_add, inner_add_right, real_inner_smul_right, hwd, hwa, mul_zero, zero_add]
  have hwz : inner ℝ w z = 0 := by
    obtain ⟨wt, _, _, rfl⟩ := mem_convexHull_finset_iff.mp hz
    rw [inner_sum]
    exact Finset.sum_eq_zero fun x hx => by rw [real_inner_smul_right, hwE x hx, mul_zero]
  have huz : inner ℝ u z = 1 := by
    obtain ⟨wt, _, hwt1, rfl⟩ := mem_convexHull_finset_iff.mp hz
    rw [inner_sum]
    calc ∑ x ∈ E, inner ℝ u (wt x • x)
        = ∑ x ∈ E, wt x * 1 := Finset.sum_congr rfl fun x hx => by
          rw [real_inner_smul_right, (Finset.mem_filter.mp hx).2]
      _ = 1 := by simp only [mul_one]; exact hwt1
  -- Pick a vertex with inner ℝ w x > 0 (exists because 0 ∈ interior conv(P.vertices) and w ≠ 0)
  let Spos := P.vertices.filter (fun x => 0 < inner ℝ w x)
  have hSpos : Spos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∀ x ∈ P.vertices, inner ℝ w x ≤ 0 := by
      intro x hx
      by_contra hgt
      push Not at hgt
      have : x ∈ Spos := Finset.mem_filter.mpr ⟨hx, hgt⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    exact lt_irrefl 0 (support_const_pos_of_zero_mem_interior P h0 hw0 hle0)
  let sStar := Spos.inf' hSpos (fun x => (1 - inner ℝ u x) / inner ℝ w x)
  obtain ⟨xStar, hxStar, hsStar_eq⟩ := Finset.exists_mem_eq_inf' hSpos
    (fun x => (1 - inner ℝ u x) / inner ℝ w x)
  have hsStar_pos : 0 < sStar := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    obtain ⟨hxV, hwx⟩ := Finset.mem_filter.mp hx
    have hxnotE : x ∉ E := fun h => ne_of_gt hwx (hwE x h)
    have hlt1 : inner ℝ u x < 1 := lt_of_le_of_ne (hle x hxV) (fun e => hxnotE (Finset.mem_filter.mpr ⟨hxV, e⟩))
    exact div_pos (sub_pos.mpr hlt1) hwx
  let u' := u + sStar • w
  refine ⟨u', ?_, ?_, ?_⟩
  · intro x hx
    rw [inner_add_left, real_inner_smul_left]
    by_cases hwx : 0 < inner ℝ w x
    · have hmem : x ∈ Spos := Finset.mem_filter.mpr ⟨hx, hwx⟩
      have hle_s : sStar ≤ (1 - inner ℝ u x) / inner ℝ w x :=
        Finset.inf'_le (fun y => (1 - inner ℝ u y) / inner ℝ w y) hmem
      have hmul := (le_div_iff₀ hwx).mp hle_s
      linarith
    · push Not at hwx
      have hneg : sStar * inner ℝ w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hsStar_pos) hwx
      linarith [hle x hx]
  · rw [inner_add_left, real_inner_smul_left, huz, hwz, mul_zero, add_zero]
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxV, hux⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxV, by rw [inner_add_left, real_inner_smul_left, hux, hwE x hx, mul_zero, add_zero]⟩
    · intro heq
      obtain ⟨hxV, hwx⟩ := Finset.mem_filter.mp hxStar
      have hx_in : xStar ∈ P.vertices.filter (fun x => inner ℝ u' x = 1) := by
        refine Finset.mem_filter.mpr ⟨hxV, ?_⟩
        dsimp only [u', sStar]
        rw [inner_add_left, real_inner_smul_left, hsStar_eq, div_mul_cancel₀ _ (ne_of_gt hwx)]
        ring
      rw [← heq] at hx_in
      exact ne_of_gt hwx (hwE xStar hx_in)

/-- 3D Minkowski–Weyl H-representation: when `0 ∈ interior P`, `conv(P.vertices)` is exactly the
    intersection of the facet half-spaces `{z | ∀ F ∈ facets P, ⟨n_F, z⟩ ≤ 1}`. -/
private theorem mem_convexHull_iff_forall_facetNormal_le_one (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) (y : Point3) :
    y ∈ convexHull ℝ (P.vertices : Set Point3) ↔
      ∀ F ∈ facets P, inner ℝ (facetNormal P h0 F) y ≤ 1 := by
  constructor
  · intro hy F hF
    obtain ⟨_, hle, _⟩ := facetNormal_spec P h0 hF
    obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hy
    rw [inner_sum]
    calc ∑ x ∈ P.vertices, inner ℝ (facetNormal P h0 F) (w x • x)
        ≤ ∑ x ∈ P.vertices, w x * 1 := Finset.sum_le_sum fun x hx => by
          rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hle x hx) (hw0 x hx)
      _ = 1 := by simp [hw1]
  · intro hle_all
    by_contra hnot
    -- Find tStar = sup {t ∈ [0, 1] | t • y ∈ conv(V)} ∈ (0, 1)
    let K : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ t • y ∈ convexHull ℝ (P.vertices : Set Point3)}
    have hcompV : IsCompact (convexHull ℝ (P.vertices : Set Point3)) :=
      P.vertices.finite_toSet.isCompact_convexHull ℝ
    have hclosedK : IsClosed K := by
      have h1 : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
      have h2 : IsClosed {t : ℝ | t • y ∈ convexHull ℝ (P.vertices : Set Point3)} :=
        hcompV.isClosed.preimage (continuous_id.smul continuous_const)
      have hKeq : K = Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | t • y ∈ convexHull ℝ (P.vertices : Set Point3)} := by
        ext t; simp [K, Set.mem_Icc, and_assoc]
      rw [hKeq]
      exact h1.inter h2
    have hneK : K.Nonempty := ⟨0, le_refl 0, zero_le_one, by rw [zero_smul]; exact interior_subset h0⟩
    have hbddK : BddAbove K := ⟨1, fun _ ht => ht.2.1⟩
    let tStar := sSup K
    have htStar_mem : tStar ∈ K := hclosedK.csSup_mem hneK hbddK
    have htStar_pos : 0 < tStar := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      have hy0 : y ≠ 0 := fun e => hnot (e ▸ interior_subset h0)
      let t0 := min (1 / 2) (r / (2 * ‖y‖))
      have ht0_pos : 0 < t0 := lt_min (by norm_num) (div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hy0)))
      have ht0_mem : t0 ∈ K := by
        refine ⟨le_of_lt ht0_pos, (min_le_left _ _).trans (by norm_num), hball ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht0_pos)]
        have hle1 : t0 ≤ r / (2 * ‖y‖) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle1 (norm_nonneg y)
        have h2 : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [ne_of_gt (norm_pos_iff.mpr hy0)]
        linarith
      exact lt_of_lt_of_le ht0_pos (le_csSup hbddK ht0_mem)
    have htStar_lt1 : tStar < 1 := by
      refine lt_of_le_of_ne htStar_mem.2.1 fun heq => hnot ?_
      have := htStar_mem.2.2
      rwa [heq, one_smul] at this
    set z := tStar • y
    have hz_not_int : z ∉ interior (convexHull ℝ (P.vertices : Set Point3)) := by
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hy0 : y ≠ 0 := fun e => hnot (e ▸ interior_subset h0)
      let δ := min ((1 - tStar) / 2) (r / (2 * ‖y‖))
      have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr htStar_lt1))
        (div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hy0)))
      have hmem : (tStar + δ) ∈ K := by
        refine ⟨by linarith, by linarith [min_le_left ((1 - tStar) / 2) (r / (2 * ‖y‖))], hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hle1 : δ ≤ r / (2 * ‖y‖) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle1 (norm_nonneg y)
        have h2 : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [ne_of_gt (norm_pos_iff.mpr hy0)]
        linarith
      linarith [le_csSup hbddK hmem]
    -- Separate z from interior (conv V)
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ _).interior isOpen_interior hz_not_int
    obtain ⟨v, hv_eq⟩ := riesz3 f
    -- Note: f z < f b for all b ∈ interior (conv V), so negate to get ⟨-v, b⟩ < ⟨-v, z⟩
    have hlt_int : ∀ b ∈ interior (convexHull ℝ (P.vertices : Set Point3)),
        inner ℝ (-v) b < inner ℝ (-v) z := by
      intro b hb
      rw [inner_neg_left, inner_neg_left]
      have h1 := hf b hb
      rw [hv_eq, hv_eq] at h1
      linarith
    have hle_hull : ∀ x ∈ convexHull ℝ (P.vertices : Set Point3),
        inner ℝ (-v) x ≤ inner ℝ (-v) z := by
      intro x hx
      -- For every t ∈ (0, 1), t • x ∈ interior (conv V)!
      have hscale : ∀ t : ℝ, 0 < t → t < 1 →
          t • x ∈ interior (convexHull ℝ (P.vertices : Set Point3)) := by
        intro t ht0 ht1
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨(1 - t) * r, mul_pos (sub_pos.mpr ht1) hr, fun q hq => ?_⟩
        let a := (1 - t)⁻¹ • (q - t • x)
        have ha : a ∈ convexHull ℝ (P.vertices : Set Point3) := hball (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (sub_pos.mpr ht1)))]
          rw [Metric.mem_ball, dist_eq_norm] at hq
          have h1 := mul_lt_mul_of_pos_left hq (inv_pos.mpr (sub_pos.mpr ht1))
          rwa [inv_mul_cancel_left₀ (ne_of_gt (sub_pos.mpr ht1))] at h1)
        have hq_eq : q = (1 - t) • a + t • x := by
          dsimp [a]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr ht1)), one_smul, sub_add_cancel]
        rw [hq_eq]
        exact (convex_convexHull ℝ _) ha hx (le_of_lt (sub_pos.mpr ht1)) (le_of_lt ht0) (by ring)
      by_contra hgt
      push Not at hgt
      let gap := inner ℝ (-v) x - inner ℝ (-v) z
      have hgap : 0 < gap := sub_pos.mpr hgt
      -- Pick t close to 1 so t * ⟨-v, x⟩ > ⟨-v, z⟩
      have h0_lt : 0 < inner ℝ (-v) z := by
        have := hlt_int 0 h0; rw [inner_zero_right] at this; exact this
      let t := (inner ℝ (-v) z + inner ℝ (-v) x) / (2 * inner ℝ (-v) x)
      have hpos_x : 0 < inner ℝ (-v) x := by linarith
      have ht0 : 0 < t := div_pos (by linarith) (mul_pos (by norm_num) hpos_x)
      have ht1 : t < 1 := (div_lt_one (mul_pos (by norm_num) hpos_x)).mpr (by linarith)
      have hlt := hlt_int (t • x) (hscale t ht0 ht1)
      rw [real_inner_smul_right] at hlt
      have hmul : t * inner ℝ (-v) x = (inner ℝ (-v) z + inner ℝ (-v) x) / 2 := by
        dsimp [t]; field_simp [ne_of_gt hpos_x]
      linarith
    have hcz_pos : 0 < inner ℝ (-v) z := by
      have := hlt_int 0 h0; rw [inner_zero_right] at this; exact this
    let u0 := (inner ℝ (-v) z)⁻¹ • (-v)
    have hu0_le : ∀ x ∈ P.vertices, inner ℝ u0 x ≤ 1 := by
      intro x hx
      rw [real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (hle_hull x (subset_convexHull ℝ _ hx))
        (inv_nonneg.mpr (le_of_lt hcz_pos))
      rwa [inv_mul_cancel₀ (ne_of_gt hcz_pos)] at h1
    have hu0_z : inner ℝ u0 z = 1 := by
      rw [real_inner_smul_left, inv_mul_cancel₀ (ne_of_gt hcz_pos)]
    -- Strong induction on P.vertices.card - (P.vertices.filter (⟨u, ·⟩ = 1)).card
    have hreach : ∀ k : ℕ, ∀ u : Point3,
        (∀ x ∈ P.vertices, inner ℝ u x ≤ 1) →
        inner ℝ u z = 1 →
        P.vertices.card - (P.vertices.filter (fun x => inner ℝ u x = 1)).card ≤ k →
        ∃ F ∈ facets P, inner ℝ (facetNormal P h0 F) z = 1 := by
      intro k
      induction k with
      | zero =>
        intro u hle huz hk
        let E := P.vertices.filter (fun x => inner ℝ u x = 1)
        have hle_card : E.card ≤ P.vertices.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hEqV : E = P.vertices := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          have hEdef : E.card = (P.vertices.filter (fun x => inner ℝ u x = 1)).card := rfl
          omega)
        exfalso
        have hmem0 : (0 : Point3) ∈ convexHull ℝ (P.vertices : Set Point3) := interior_subset h0
        obtain ⟨w, _, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hmem0
        have h0_eq : inner ℝ u 0 = 1 := by
          rw [← hsum, inner_sum]
          calc ∑ x ∈ P.vertices, inner ℝ u (w x • x)
              = ∑ x ∈ P.vertices, w x * 1 := Finset.sum_congr rfl fun x hx => by
                have hxE : x ∈ E := hEqV ▸ hx
                rw [real_inner_smul_right, (Finset.mem_filter.mp hxE).2]
            _ = 1 := by simp only [mul_one]; exact hw1
        rw [inner_zero_right] at h0_eq; linarith
      | succ k ih =>
        intro u hle huz hk
        let E := P.vertices.filter (fun x => inner ℝ u x = 1)
        by_cases hcol : Collinear ℝ (E : Set Point3)
        · have hzE : z ∈ convexHull ℝ (E : Set Point3) := by
            rw [← exposed_face_eq_convexHull u 1 hle]
            exact ⟨htStar_mem.2.2, huz⟩
          obtain ⟨u', hle', huz', hssub⟩ := tilt_exposed_face P h0 hle hzE hcol
          have hcard_lt : E.card < (P.vertices.filter (fun x => inner ℝ u' x = 1)).card :=
            Finset.card_lt_card hssub
          have hcard_le : (P.vertices.filter (fun x => inner ℝ u' x = 1)).card ≤ P.vertices.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hEdef : E.card = (P.vertices.filter (fun x => inner ℝ u x = 1)).card := rfl
          exact ih u' hle' huz' (by omega)
        · -- E is non-collinear, hence a facet of P!
          have hu_ne : u ≠ 0 := fun e => by rw [e, inner_zero_left] at huz; linarith
          obtain ⟨a, ha, b, hb, c, hc, hnc3⟩ := exists_triple_not_collinear hcol
          have ⟨hne_ab, hne_ac, hne_bc⟩ := ne_of_not_collinear_triple hnc3
          have hcard3 : 3 ≤ E.card := by
            have h3 : ({a, b, c} : Finset Point3) ⊆ E := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hc3 : ({a, b, c} : Finset Point3).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hne_bc]
              · simp [hne_ab, hne_ac]
            exact hc3 ▸ Finset.card_le_card h3
          have hIsF : IsFacet P E := ⟨Finset.filter_subset _ _, u, hu_ne, 1, hle, rfl, hcard3, hcol⟩
          have hEF : E ∈ facets P := (mem_facets_iff P E).mpr hIsF
          have hu_eq : u = facetNormal P h0 E :=
            facetNormal_unique P h0 hEF (fun x hx => (Finset.mem_filter.mp hx).2)
          exact ⟨E, hEF, hu_eq ▸ huz⟩
    obtain ⟨F, hF, hFz⟩ := hreach P.vertices.card u0 hu0_le hu0_z (Nat.sub_le _ _)
    have hFy : inner ℝ (facetNormal P h0 F) y ≤ 1 := hle_all F hF
    dsimp [z] at hFz
    rw [real_inner_smul_right] at hFz
    nlinarith

private lemma zero_mem_interior_polar_hull (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    (0 : Point3) ∈ interior (convexHull ℝ (((facets P).image (facetNormal P h0) : Finset Point3) : Set Point3)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point3)).mp
    P.vertices.finite_toSet.isBounded
  let R0 := max R 0 + 1
  have hR0 : 0 < R0 := by dsimp [R0]; linarith [le_max_right R 0]
  have hbd : ∀ x ∈ P.vertices, ‖x‖ ≤ R0 := fun x hx => by
    have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hx)
    dsimp [R0]; linarith [le_max_left R 0]
  have hnorm_hull : ∀ z ∈ convexHull ℝ (P.vertices : Set Point3), ‖z‖ ≤ R0 := by
    intro z hz
    obtain ⟨wt, hwt0, hwt1, rfl⟩ := mem_convexHull_finset_iff.mp hz
    calc ‖∑ x ∈ P.vertices, wt x • x‖
        ≤ ∑ x ∈ P.vertices, ‖wt x • x‖ := norm_sum_le _ _
      _ = ∑ x ∈ P.vertices, wt x * ‖x‖ := Finset.sum_congr rfl fun x hx => by
          rw [norm_smul, Real.norm_of_nonneg (hwt0 x hx)]
      _ ≤ ∑ x ∈ P.vertices, wt x * R0 := Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hbd x hx) (hwt0 x hx)
      _ = R0 := by rw [← Finset.sum_mul, hwt1, one_mul]
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / R0, div_pos one_pos hR0, fun u hu => ?_⟩
  have hu_norm : ‖u‖ < 1 / R0 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  by_contra hnot
  let Vstar := (facets P).image (facetNormal P h0)
  have hcomp : IsCompact (convexHull ℝ (Vstar : Set Point3)) :=
    Vstar.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f, cut, hfu, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    hcomp.isClosed hnot
  obtain ⟨w, hw_eq⟩ := riesz3 f
  have hF_lt : ∀ F ∈ facets P, inner ℝ (-w) (facetNormal P h0 F) < -cut := by
    intro F hF
    have h1 := hfb (facetNormal P h0 F) (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hF))
    rw [hw_eq] at h1; rw [inner_neg_left]; linarith
  have hu_gt : -cut < inner ℝ (-w) u := by
    rw [hw_eq] at hfu; rw [inner_neg_left]; linarith
  by_cases hcut : 0 < -cut
  · let z := (-cut)⁻¹ • (-w)
    have hz_in : z ∈ convexHull ℝ (P.vertices : Set Point3) := by
      rw [mem_convexHull_iff_forall_facetNormal_le_one P h0]
      intro F hF
      rw [real_inner_comm, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt (hF_lt F hF)) (inv_nonneg.mpr (le_of_lt hcut))
      rwa [inv_mul_cancel₀ (ne_of_gt hcut)] at h1
    have hz_norm : ‖z‖ ≤ R0 := hnorm_hull z hz_in
    have hzu : 1 < inner ℝ z u := by
      rw [real_inner_smul_left]
      have h1 := mul_lt_mul_of_pos_left hu_gt (inv_pos.mpr hcut)
      rwa [inv_mul_cancel₀ (ne_of_gt hcut)] at h1
    have hcs : inner ℝ z u ≤ ‖z‖ * ‖u‖ := real_inner_le_norm z u
    have hlt1 : ‖z‖ * ‖u‖ < 1 := by
      have h1 : ‖z‖ * ‖u‖ ≤ R0 * ‖u‖ := mul_le_mul_of_nonneg_right hz_norm (norm_nonneg u)
      have h2 : R0 * ‖u‖ < R0 * (1 / R0) := mul_lt_mul_of_pos_left hu_norm hR0
      have h3 : R0 * (1 / R0) = 1 := by field_simp [ne_of_gt hR0]
      linarith
    linarith
  · push Not at hcut
    have hexF : (facets P).Nonempty := by
      by_contra hempF; rw [Finset.not_nonempty_iff_eq_empty] at hempF
      have hall_in : (2 * R0) • mk3 1 0 0 ∈ convexHull ℝ (P.vertices : Set Point3) := by
        rw [mem_convexHull_iff_forall_facetNormal_le_one P h0]
        intro F hF; rw [hempF] at hF; exact (Finset.notMem_empty F hF).elim
      have hnorm_le := hnorm_hull _ hall_in
      have hmk1 : ‖mk3 1 0 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [mk3]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hmk1, mul_one] at hnorm_le
      linarith
    have hw_ne : -w ≠ 0 := by
      intro hz; obtain ⟨F, hF⟩ := hexF
      have h1 := hF_lt F hF; rw [hz, inner_zero_left] at h1
      have h2 := hu_gt; rw [hz, inner_zero_left] at h2; linarith
    let big := ((2 * R0) / ‖-w‖) • (-w)
    have hbig_in : big ∈ convexHull ℝ (P.vertices : Set Point3) := by
      rw [mem_convexHull_iff_forall_facetNormal_le_one P h0]
      intro F hF; rw [real_inner_comm, real_inner_smul_left]
      have hpos_t : 0 < (2 * R0) / ‖-w‖ := div_pos (by linarith) (norm_pos_iff.mpr hw_ne)
      linarith [mul_neg_of_pos_of_neg hpos_t (lt_of_lt_of_le (hF_lt F hF) hcut)]
    have hnorm_le := hnorm_hull big hbig_in
    have hbig_norm : ‖big‖ = 2 * R0 := by
      dsimp [big]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
        div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hw_ne))]
    linarith

/-- Polar dual of a `ConvexPolyhedron` containing `0` in its interior. -/
private noncomputable def dualPolyhedron (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    ConvexPolyhedron where
  vertices := (facets P).image (facetNormal P h0)
  vertices_extreme := by
    intro u hu
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hu
    intro hmem
    have hIsF := (mem_facets_iff P F).mp hF
    have hFne : F.Nonempty := Finset.card_pos.mp (by have := isFacet_card_ge_three hIsF; omega)
    let cF : Point3 := (F.card : ℝ)⁻¹ • ∑ x ∈ F, x
    have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
    have hcF_F : inner ℝ (facetNormal P h0 F) cF = 1 := by
      have ⟨_, _, hEqF⟩ := facetNormal_spec P h0 hF
      rw [real_inner_smul_right, inner_sum]
      have hsum : ∑ x ∈ F, inner ℝ (facetNormal P h0 F) x = F.card := by
        calc ∑ x ∈ F, inner ℝ (facetNormal P h0 F) x
            = ∑ _x ∈ F, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
              have h := hx; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2
          _ = F.card := by simp
      rw [hsum, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
    have hcF_lt : ∀ G ∈ facets P, G ≠ F → inner ℝ (facetNormal P h0 G) cF < 1 := by
      intro G hG hGF
      have ⟨_, hleG, hEqG⟩ := facetNormal_spec P h0 hG
      have hex : ∃ x ∈ F, x ∉ G := by
        by_contra hall
        push Not at hall
        apply hGF
        have hEq_n : facetNormal P h0 F = facetNormal P h0 G :=
          (facetNormal_unique P h0 hF (fun x hx => by
            have hxG := hall x hx; rw [hEqG] at hxG; exact (Finset.mem_filter.mp hxG).2)).symm
        exact (facetNormal_injOn P h0 hF hG hEq_n).symm
      obtain ⟨x₀, hx₀F, hx₀G⟩ := hex
      have hx₀_lt : inner ℝ (facetNormal P h0 G) x₀ < 1 :=
        lt_of_le_of_ne (hleG x₀ (hIsF.1 hx₀F)) (fun e => hx₀G (by rw [hEqG]; exact Finset.mem_filter.mpr ⟨hIsF.1 hx₀F, e⟩))
      rw [real_inner_smul_right, inner_sum]
      have hsum_lt : ∑ x ∈ F, inner ℝ (facetNormal P h0 G) x < ∑ _x ∈ F, (1 : ℝ) :=
        Finset.sum_lt_sum (fun x hx => hleG x (hIsF.1 hx)) ⟨x₀, hx₀F, hx₀_lt⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
      have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
      rwa [inv_mul_cancel₀ (ne_of_gt hcard_pos)] at hmul
    obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hmem
    obtain ⟨u₀, hu₀, hwpos⟩ : ∃ u₀ ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F),
        0 < w u₀ := by
      by_contra hnone; push Not at hnone
      have : ∑ u ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F), w u = 0 :=
        Finset.sum_eq_zero fun u hu => le_antisymm (hnone u hu) (hw0 u hu)
      linarith
    have hlt_u : ∀ v ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F),
        inner ℝ v cF < 1 := by
      intro v hv
      obtain ⟨hne, hvimg⟩ := Finset.mem_erase.mp hv
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hvimg
      exact hcF_lt G hG (fun e => hne (by rw [e]))
    have hstrict : ∑ v ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F),
        w v * inner ℝ v cF <
        ∑ v ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F), w v * 1 :=
      Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (le_of_lt (hlt_u v hv)) (hw0 v hv))
        ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hlt_u u₀ hu₀) hwpos⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hstrict
    have heq : inner ℝ (facetNormal P h0 F) cF =
        ∑ v ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F),
          w v * inner ℝ v cF := by
      calc inner ℝ (facetNormal P h0 F) cF
          = inner ℝ (∑ v ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F),
              w v • v) cF := congrArg (fun a => inner ℝ a cF) hsum.symm
        _ = ∑ v ∈ ((facets P).image (facetNormal P h0)).erase (facetNormal P h0 F),
              w v * inner ℝ v cF := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun v _ => real_inner_smul_left _ _ _
    linarith
  full_dimensional := ⟨0, zero_mem_interior_polar_hull P h0⟩

private lemma zero_mem_interior_dualPolyhedron (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    (0 : Point3) ∈ interior (convexHull ℝ ((dualPolyhedron P h0).vertices : Set Point3)) :=
  zero_mem_interior_polar_hull P h0

/-- The facets of `dualPolyhedron P h0` are precisely the dual vertex stars `x* = {n_F | x ∈ F}`. -/
private theorem facets_dualPolyhedron (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    facets (dualPolyhedron P h0) =
      P.vertices.image (fun x => ((facets P).filter (fun F => x ∈ F)).image (facetNormal P h0)) := by
  have h0star := zero_mem_interior_dualPolyhedron P h0
  ext K
  rw [mem_facets_iff, Finset.mem_image]
  constructor
  · intro hK
    have hKm : K ∈ facets (dualPolyhedron P h0) := (mem_facets_iff _ _).mpr hK
    set x := facetNormal (dualPolyhedron P h0) h0star K
    have ⟨hx0, hxle, hxEq⟩ := facetNormal_spec (dualPolyhedron P h0) h0star hKm
    -- Show x ∈ conv(P.vertices) via Minkowski-Weyl
    have hx_in : x ∈ convexHull ℝ (P.vertices : Set Point3) := by
      rw [mem_convexHull_iff_forall_facetNormal_le_one P h0]
      intro F hF
      rw [real_inner_comm]
      exact hxle (facetNormal P h0 F) (Finset.mem_image_of_mem _ hF)
    -- Show x is actually in P.vertices (since K contains 3 non-collinear normals with ⟨x, n_F⟩ = 1!)
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hnc3⟩ := exists_triple_not_collinear (isFacet_not_collinear hK)
    have hdet : det3 u₁ u₂ u₃ ≠ 0 := by
      have h1 : inner ℝ x u₁ = 1 := by have h := hu₁; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      have h2 : inner ℝ x u₂ = 1 := by have h := hu₂; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      have h3 : inner ℝ x u₃ = 1 := by have h := hu₃; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      exact det3_ne_zero_of_noncollinear_on_plane hnc3 h1 h2 h3
    obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hx_in
    obtain ⟨y₀, hy₀, hwpos⟩ : ∃ y₀ ∈ P.vertices, 0 < w y₀ := by
      by_contra hnone; push Not at hnone
      have : ∑ y ∈ P.vertices, w y = 0 := Finset.sum_eq_zero fun y hy => le_antisymm (hnone y hy) (hw0 y hy)
      linarith
    -- Every y with w y > 0 must satisfy ⟨uᵢ, y⟩ = 1 for i = 1, 2, 3, hence y = x!
    have hu_eq : ∀ u ∈ K, inner ℝ u y₀ = 1 := by
      intro u hu
      have huV : u ∈ (dualPolyhedron P h0).vertices := hK.1 hu
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp huV
      have ⟨_, hleF, _⟩ := facetNormal_spec P h0 hF
      have hxu : inner ℝ (facetNormal P h0 F) x = 1 := by
        rw [real_inner_comm]; have h := hu; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      by_contra hne
      have hlt : inner ℝ (facetNormal P h0 F) y₀ < 1 := lt_of_le_of_ne (hleF y₀ hy₀) hne
      have hstrict : ∑ y ∈ P.vertices, w y * inner ℝ (facetNormal P h0 F) y <
          ∑ y ∈ P.vertices, w y * 1 :=
        Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (hleF y hy) (hw0 y hy))
          ⟨y₀, hy₀, mul_lt_mul_of_pos_left hlt hwpos⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hstrict
      have heq : inner ℝ (facetNormal P h0 F) x = ∑ y ∈ P.vertices, w y * inner ℝ (facetNormal P h0 F) y := by
        calc inner ℝ (facetNormal P h0 F) x
            = inner ℝ (facetNormal P h0 F) (∑ y ∈ P.vertices, w y • y) := congrArg _ hsum.symm
          _ = ∑ y ∈ P.vertices, w y * inner ℝ (facetNormal P h0 F) y := by
              rw [inner_sum]; exact Finset.sum_congr rfl fun y _ => real_inner_smul_right _ _ _
      linarith
    have hxy0 : y₀ = x := by
      have e1 := eq_cramer3_of_inner hdet (hu_eq u₁ hu₁) (hu_eq u₂ hu₂) (hu_eq u₃ hu₃)
      have h1 : inner ℝ u₁ x = 1 := by rw [real_inner_comm]; have h := hu₁; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      have h2 : inner ℝ u₂ x = 1 := by rw [real_inner_comm]; have h := hu₂; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      have h3 : inner ℝ u₃ x = 1 := by rw [real_inner_comm]; have h := hu₃; rw [hxEq] at h; exact (Finset.mem_filter.mp h).2
      have e2 := eq_cramer3_of_inner hdet h1 h2 h3
      exact e1.trans e2.symm
    have hxV : x ∈ P.vertices := hxy0 ▸ hy₀
    refine ⟨x, hxV, ?_⟩
    rw [hxEq]
    ext u
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨hFm, hxF⟩ := Finset.mem_filter.mp hF
      have ⟨_, _, hEqF⟩ := facetNormal_spec P h0 hFm
      refine ⟨Finset.mem_image_of_mem _ hFm, ?_⟩
      rw [real_inner_comm]; have h := hxF; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2
    · rintro ⟨huV, heq⟩
      obtain ⟨F, hFm, rfl⟩ := Finset.mem_image.mp huV
      have ⟨_, _, hEqF⟩ := facetNormal_spec P h0 hFm
      refine ⟨F, Finset.mem_filter.mpr ⟨hFm, ?_⟩, rfl⟩
      rw [hEqF]; exact Finset.mem_filter.mpr ⟨hxV, by rw [real_inner_comm]; exact heq⟩
  · rintro ⟨x, hxV, rfl⟩
    let Kx := ((facets P).filter (fun F => x ∈ F)).image (facetNormal P h0)
    have hx0 : x ≠ 0 := fun e => by
      obtain ⟨v, hv⟩ := exists_strict_sep_vertex P hxV
      have hv0 : v ≠ 0 := by
        intro hvz
        obtain ⟨p₀, hp₀, p₁, hp₁, _, _, _, _, hdet⟩ := exists_simplex_vertices P
        have hne : p₀ ≠ p₁ := fun e' => hdet (by rw [e', sub_self, det3_expand]; simp)
        by_cases h1 : p₀ ≠ x
        · have := hv p₀ hp₀ h1; rw [hvz, inner_zero_left, inner_zero_left] at this; exact lt_irrefl 0 this
        · push Not at h1
          have := hv p₁ hp₁ (fun e' => hne (h1.trans e'.symm))
          rw [hvz, inner_zero_left, inner_zero_left] at this; exact lt_irrefl 0 this
      have hle0 : ∀ y ∈ P.vertices, inner ℝ v y ≤ 0 := fun y hy => by
        by_cases hyx : y = x
        · rw [hyx, e, inner_zero_right]
        · have := hv y hy hyx; rw [e, inner_zero_right] at this; exact le_of_lt this
      exact lt_irrefl 0 (support_const_pos_of_zero_mem_interior P h0 hv0 hle0)
    have hleKx : ∀ u ∈ (dualPolyhedron P h0).vertices, inner ℝ x u ≤ 1 := by
      intro u hu
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hu
      rw [real_inner_comm]; exact (facetNormal_spec P h0 hF).2.1 x hxV
    have hEqKx : Kx = (dualPolyhedron P h0).vertices.filter (fun u => inner ℝ x u = 1) := by
      ext u
      simp only [Kx, dualPolyhedron, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨F, ⟨hF, hxF⟩, rfl⟩
        have ⟨_, _, hEqF⟩ := facetNormal_spec P h0 hF
        refine ⟨⟨F, hF, rfl⟩, ?_⟩
        rw [real_inner_comm]; have h := hxF; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2
      · rintro ⟨⟨F, hF, rfl⟩, heq⟩
        have ⟨_, _, hEqF⟩ := facetNormal_spec P h0 hF
        refine ⟨F, ⟨hF, ?_⟩, rfl⟩
        rw [hEqF]; exact Finset.mem_filter.mpr ⟨hxV, by rw [real_inner_comm]; exact heq⟩
    have hncKx : ¬ Collinear ℝ (Kx : Set Point3) := by
      intro hcol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      obtain ⟨a, d, had⟩ := hcol
      obtain ⟨w, hw0, hwa, hwd⟩ := exists_orth_to_two a d
      have hwKx : ∀ F ∈ facets P, x ∈ F → inner ℝ (facetNormal P h0 F) w = 0 := by
        intro F hF hxF
        have hu : facetNormal P h0 F ∈ Kx :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hF, hxF⟩)
        obtain ⟨r, hr⟩ := had _ hu
        rw [real_inner_comm, hr, vadd_eq_add, inner_add_right, real_inner_smul_right,
          hwd, hwa, mul_zero, zero_add]
      let Fout := (facets P).filter (fun F => x ∉ F)
      let t_eps : ℝ := if h : Fout.Nonempty then
        Fout.inf' h (fun F => (1 - inner ℝ (facetNormal P h0 F) x) / (‖facetNormal P h0 F‖ * ‖w‖ + 1))
        else 1
      have ht_pos : 0 < t_eps := by
        dsimp [t_eps]; split_ifs with h
        · rw [Finset.lt_inf'_iff]
          intro F hF
          obtain ⟨hFm, hxF⟩ := Finset.mem_filter.mp hF
          have ⟨_, hleF, hEqF⟩ := facetNormal_spec P h0 hFm
          have hlt1 : inner ℝ (facetNormal P h0 F) x < 1 := lt_of_le_of_ne (hleF x hxV)
            (fun e => hxF (by rw [hEqF]; exact Finset.mem_filter.mpr ⟨hxV, e⟩))
          exact div_pos (sub_pos.mpr hlt1)
            (by linarith [mul_nonneg (norm_nonneg (facetNormal P h0 F)) (norm_nonneg w)])
        · exact one_pos
      have hpm_in : ∀ s : ℝ, |s| ≤ t_eps → x + s • w ∈ convexHull ℝ (P.vertices : Set Point3) := by
        intro s hs
        rw [mem_convexHull_iff_forall_facetNormal_le_one P h0]
        intro F hF
        rw [inner_add_right, real_inner_smul_right]
        by_cases hxF : x ∈ F
        · rw [hwKx F hF hxF, mul_zero, add_zero]
          exact (facetNormal_spec P h0 hF).2.1 x hxV
        · have hFm : F ∈ Fout := Finset.mem_filter.mpr ⟨hF, hxF⟩
          have hle_t : t_eps ≤ (1 - inner ℝ (facetNormal P h0 F) x) / (‖facetNormal P h0 F‖ * ‖w‖ + 1) := by
            dsimp [t_eps]; rw [dif_pos ⟨F, hFm⟩]
            exact Finset.inf'_le _ hFm
          have hden : 0 < ‖facetNormal P h0 F‖ * ‖w‖ + 1 := by
            linarith [mul_nonneg (norm_nonneg (facetNormal P h0 F)) (norm_nonneg w)]
          have h1 : |s| * (‖facetNormal P h0 F‖ * ‖w‖ + 1) ≤ 1 - inner ℝ (facetNormal P h0 F) x :=
            (le_div_iff₀ hden).mp (hs.trans hle_t)
          have hcs : s * inner ℝ (facetNormal P h0 F) w ≤ |s| * (‖facetNormal P h0 F‖ * ‖w‖) := by
            calc s * inner ℝ (facetNormal P h0 F) w
                ≤ |s * inner ℝ (facetNormal P h0 F) w| := le_abs_self _
              _ = |s| * |inner ℝ (facetNormal P h0 F) w| := abs_mul _ _
              _ ≤ |s| * (‖facetNormal P h0 F‖ * ‖w‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg s)
          linarith [abs_nonneg s]
      have hp_in := hpm_in t_eps (le_of_eq (abs_of_pos ht_pos))
      have hm_in := hpm_in (-t_eps) (le_of_eq (by rw [abs_neg, abs_of_pos ht_pos]))
      -- Both x + t_eps • w and x - t_eps • w are in conv(V), and their midpoint is x!
      obtain ⟨vsep, hvsep⟩ := exists_strict_sep_vertex P hxV
      have hmax : ∀ z ∈ convexHull ℝ (P.vertices : Set Point3), inner ℝ vsep z ≤ inner ℝ vsep x := by
        intro z hz
        obtain ⟨wt, hwt0, hwt1, rfl⟩ := mem_convexHull_finset_iff.mp hz
        rw [inner_sum]
        calc ∑ y ∈ P.vertices, inner ℝ vsep (wt y • y)
            ≤ ∑ y ∈ P.vertices, wt y * inner ℝ vsep x := Finset.sum_le_sum fun y hy => by
              rw [real_inner_smul_right]
              by_cases hyx : y = x
              · rw [hyx]
              · exact mul_le_mul_of_nonneg_left (le_of_lt (hvsep y hy hyx)) (hwt0 y hy)
          _ = inner ℝ vsep x := by rw [← Finset.sum_mul, hwt1, one_mul]
      have h1 := hmax _ hp_in
      have h2 := hmax _ hm_in
      rw [inner_add_right, real_inner_smul_right] at h1 h2
      -- Therefore ⟨vsep, w⟩ = 0, so ⟨vsep, x + t_eps • w⟩ = ⟨vsep, x⟩, forcing x + t_eps • w = x!
      have hvw : inner ℝ vsep w = 0 := by nlinarith
      have hp_eq : inner ℝ vsep (x + t_eps • w) = inner ℝ vsep x := by
        rw [inner_add_right, real_inner_smul_right, hvw, mul_zero, add_zero]
      have hmem_exp : x + t_eps • w ∈ convexHull ℝ ((P.vertices.filter (fun y => inner ℝ vsep y = inner ℝ vsep x) : Finset Point3) : Set Point3) := by
        rw [← exposed_face_eq_convexHull vsep (inner ℝ vsep x) (fun y hy => by
          by_cases hyx : y = x; · rw [hyx]
          · exact le_of_lt (hvsep y hy hyx))]
        exact ⟨hp_in, hp_eq⟩
      have hfilt_x : P.vertices.filter (fun y => inner ℝ vsep y = inner ℝ vsep x) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, heq⟩; by_contra hne; exact ne_of_lt (hvsep y hy hne) heq
        · rintro rfl; exact ⟨hxV, rfl⟩
      rw [hfilt_x, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem_exp
      have : t_eps • w = 0 := by
        have := congrArg (· - x) hmem_exp; simpa using this
      exact hw0 ((smul_eq_zero.mp this).resolve_left (ne_of_gt ht_pos))
    obtain ⟨a, ha, b, hb, c, hc, hnc3⟩ := exists_triple_not_collinear hncKx
    have ⟨hne_ab, hne_ac, hne_bc⟩ := ne_of_not_collinear_triple hnc3
    have hcard3 : 3 ≤ Kx.card := by
      have h3 : ({a, b, c} : Finset Point3) ⊆ Kx := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hc3 : ({a, b, c} : Finset Point3).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_bc]
        · simp [hne_ab, hne_ac]
      exact hc3 ▸ Finset.card_le_card h3
    exact ⟨Finset.image_subset_image (Finset.filter_subset _ _), x, hx0, 1, hleKx, hEqKx, hcard3, hncKx⟩

private lemma dist_point3_le_sum_coords (a b : Point3) :
    dist a b ≤ |a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have h0 : 0 ≤ |a 0 - b 0| := abs_nonneg _
  have h1 : 0 ≤ |a 1 - b 1| := abs_nonneg _
  have h2 : 0 ≤ |a 2 - b 2| := abs_nonneg _
  have hsq : ∑ i : Fin 3, ‖(a - b) i‖ ^ 2 ≤ (|a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2|) ^ 2 := by
    rw [Fin.sum_univ_three]
    have e0 : ‖(a - b) 0‖ = |a 0 - b 0| := rfl
    have e1 : ‖(a - b) 1‖ = |a 1 - b 1| := rfl
    have e2 : ‖(a - b) 2‖ = |a 2 - b 2| := rfl
    rw [e0, e1, e2]
    nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩

private lemma cramer3_ones_continuous_at (n₀ n₁ n₂ : Point3) (hdet : det3 n₀ n₁ n₂ ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ n₀' n₁' n₂' : Point3,
      dist n₀' n₀ < δ → dist n₁' n₁ < δ → dist n₂' n₂ < δ →
      det3 n₀' n₁' n₂' ≠ 0 ∧ dist (cramer3 n₀' n₁' n₂' 1 1 1) (cramer3 n₀ n₁ n₂ 1 1 1) < η := by
  have hc : ∀ (j : Fin 3) (k : Fin 3), Continuous (fun p : Fin 3 → Point3 => p j k) :=
    fun j k => (EuclideanSpace.proj k).continuous.comp (continuous_apply j)
  let fdet : (Fin 3 → Point3) → ℝ := fun p => det3 (p 0) (p 1) (p 2)
  have hcdet : Continuous fdet := by
    have hf : fdet = fun p =>
        (p 0 1 * p 1 2 - p 0 2 * p 1 1) * p 2 0 +
        (p 0 2 * p 1 0 - p 0 0 * p 1 2) * p 2 1 +
        (p 0 0 * p 1 1 - p 0 1 * p 1 0) * p 2 2 := by
      ext p; dsimp [fdet]; rw [det3_expand]
    rw [hf]
    exact (((((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))).mul (hc 2 0)).add
      ((((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))).mul (hc 2 1))).add
      ((((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).mul (hc 2 2))
  have hcr_coord : ∀ k : Fin 3,
      ContinuousAt (fun p : Fin 3 → Point3 => cramer3 (p 0) (p 1) (p 2) 1 1 1 k) ![n₀, n₁, n₂] := by
    intro k
    have hcross_k : ∀ (i j : Fin 3), Continuous (fun p : Fin 3 → Point3 => cross3 (p i) (p j) k) := by
      intro i j; fin_cases k
      · exact ((hc i 1).mul (hc j 2)).sub ((hc i 2).mul (hc j 1))
      · exact ((hc i 2).mul (hc j 0)).sub ((hc i 0).mul (hc j 2))
      · exact ((hc i 0).mul (hc j 1)).sub ((hc i 1).mul (hc j 0))
    have heq : (fun p : Fin 3 → Point3 => cramer3 (p 0) (p 1) (p 2) 1 1 1 k) =
        fun p => (fdet p)⁻¹ * (cross3 (p 1) (p 2) k + cross3 (p 2) (p 0) k + cross3 (p 0) (p 1) k) := by
      ext p; dsimp [cramer3, fdet]; simp [one_mul]
    rw [heq]
    have hdet' : fdet ![n₀, n₁, n₂] ≠ 0 := by simpa [fdet] using hdet
    exact (hcdet.continuousAt.inv₀ hdet').mul
      (((hcross_k 1 2).add (hcross_k 2 0)).add (hcross_k 0 1)).continuousAt
  obtain ⟨δd, hδd, hbd⟩ := Metric.continuous_iff.mp hcdet ![n₀, n₁, n₂] |det3 n₀ n₁ n₂| (abs_pos.mpr hdet)
  obtain ⟨δ0, hδ0, hb0⟩ := Metric.continuousAt_iff.mp (hcr_coord 0) (η / 3) (by linarith)
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.continuousAt_iff.mp (hcr_coord 1) (η / 3) (by linarith)
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.mp (hcr_coord 2) (η / 3) (by linarith)
  let δ := min δd (min δ0 (min δ1 δ2))
  have hδ : 0 < δ := lt_min hδd (lt_min hδ0 (lt_min hδ1 hδ2))
  refine ⟨δ, hδ, fun n₀' n₁' n₂' h0' h1' h2' => ?_⟩
  let p' : Fin 3 → Point3 := ![n₀', n₁', n₂']
  let p0 : Fin 3 → Point3 := ![n₀, n₁, n₂]
  have hp_lt : ∀ r > 0, δ ≤ r → dist p' p0 < r := fun r hr hle =>
    (dist_pi_lt_iff hr).mpr (fun i => by
      fin_cases i
      · exact lt_of_lt_of_le h0' hle
      · exact lt_of_lt_of_le h1' hle
      · exact lt_of_lt_of_le h2' hle)
  refine ⟨?_, ?_⟩
  · intro hz
    have hval := hbd p' (hp_lt δd hδd (min_le_left _ _))
    rw [Real.dist_eq] at hval
    change |det3 n₀' n₁' n₂' - det3 n₀ n₁ n₂| < |det3 n₀ n₁ n₂| at hval
    rw [hz, zero_sub, abs_neg] at hval
    exact lt_irrefl _ hval
  · have e0 := hb0 (hp_lt δ0 hδ0 ((min_le_right _ _).trans (min_le_left _ _)))
    have e1 := hb1 (hp_lt δ1 hδ1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have e2 := hb2 (hp_lt δ2 hδ2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Real.dist_eq] at e0 e1 e2
    have hle := dist_point3_le_sum_coords (cramer3 n₀' n₁' n₂' 1 1 1) (cramer3 n₀ n₁ n₂ 1 1 1)
    change |cramer3 n₀' n₁' n₂' 1 1 1 0 - cramer3 n₀ n₁ n₂ 1 1 1 0| < η / 3 at e0
    change |cramer3 n₀' n₁' n₂' 1 1 1 1 - cramer3 n₀ n₁ n₂ 1 1 1 1| < η / 3 at e1
    change |cramer3 n₀' n₁' n₂' 1 1 1 2 - cramer3 n₀ n₁ n₂ 1 1 1 2| < η / 3 at e2
    linarith

private lemma dual_vertex_perturbation_bound (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {x : Point3} (hx : x ∈ P.vertices)
    {F1 F2 F3 : Finset Point3} (hF1 : F1 ∈ facets P) (hF2 : F2 ∈ facets P) (hF3 : F3 ∈ facets P)
    (hx1 : x ∈ F1) (hx2 : x ∈ F2) (hx3 : x ∈ F3)
    (hdet : det3 (facetNormal P h0 F1) (facetNormal P h0 F2) (facetNormal P h0 F3) ≠ 0)
    {target : ℝ} (htarget : 0 < target) :
    ∃ δ > 0, ∀ qstar : Point3 → Point3,
      (∀ F ∈ facets P, dist (qstar (facetNormal P h0 F)) (facetNormal P h0 F) < δ) →
        det3 (qstar (facetNormal P h0 F1)) (qstar (facetNormal P h0 F2))
          (qstar (facetNormal P h0 F3)) ≠ 0 ∧
        dist (cramer3 (qstar (facetNormal P h0 F1)) (qstar (facetNormal P h0 F2))
          (qstar (facetNormal P h0 F3)) 1 1 1) x < target ∧
        (∀ F ∈ facets P, x ∉ F →
          inner ℝ (qstar (facetNormal P h0 F))
            (cramer3 (qstar (facetNormal P h0 F1)) (qstar (facetNormal P h0 F2))
              (qstar (facetNormal P h0 F3)) 1 1 1) < 1) := by
  have hx_eq : x = cramer3 (facetNormal P h0 F1) (facetNormal P h0 F2)
      (facetNormal P h0 F3) 1 1 1 := by
    have h1 : inner ℝ (facetNormal P h0 F1) x = 1 := by
      have h := hx1; rw [(facetNormal_spec P h0 hF1).2.2] at h; exact (Finset.mem_filter.mp h).2
    have h2 : inner ℝ (facetNormal P h0 F2) x = 1 := by
      have h := hx2; rw [(facetNormal_spec P h0 hF2).2.2] at h; exact (Finset.mem_filter.mp h).2
    have h3 : inner ℝ (facetNormal P h0 F3) x = 1 := by
      have h := hx3; rw [(facetNormal_spec P h0 hF3).2.2] at h; exact (Finset.mem_filter.mp h).2
    exact eq_cramer3_of_inner hdet h1 h2 h3
  let Fout := (facets P).filter (fun F => x ∉ F)
  have hgap_ex : ∀ F ∈ Fout, ∃ η > 0,
      ∀ n' x' : Point3, dist n' (facetNormal P h0 F) < η → dist x' x < η →
        inner ℝ n' x' < 1 := by
    intro F hF
    obtain ⟨hFm, hxF⟩ := Finset.mem_filter.mp hF
    have ⟨_, hleF, hEqF⟩ := facetNormal_spec P h0 hFm
    have hlt1 : inner ℝ (facetNormal P h0 F) x < 1 := lt_of_le_of_ne (hleF x hx)
      (fun e => hxF (by rw [hEqF]; exact Finset.mem_filter.mpr ⟨hx, e⟩))
    let g := 1 - inner ℝ (facetNormal P h0 F) x
    have hg : 0 < g := sub_pos.mpr hlt1
    let η := min 1 (g / (2 * (‖facetNormal P h0 F‖ + ‖x‖ + 1)))
    have hden : 0 < 2 * (‖facetNormal P h0 F‖ + ‖x‖ + 1) :=
      mul_pos (by norm_num) (by linarith [norm_nonneg (facetNormal P h0 F), norm_nonneg x])
    refine ⟨η, lt_min one_pos (div_pos hg hden), fun n' x' hn' hx' => ?_⟩
    have hdiff : inner ℝ n' x' - inner ℝ (facetNormal P h0 F) x =
        inner ℝ (n' - facetNormal P h0 F) x + inner ℝ (facetNormal P h0 F) (x' - x) +
        inner ℝ (n' - facetNormal P h0 F) (x' - x) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have hb1 : |inner ℝ (n' - facetNormal P h0 F) x| ≤ η * ‖x‖ := by
      calc |inner ℝ (n' - facetNormal P h0 F) x|
          ≤ ‖n' - facetNormal P h0 F‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ ≤ η * ‖x‖ := mul_le_mul_of_nonneg_right (le_of_lt (by rwa [← dist_eq_norm])) (norm_nonneg x)
    have hb2 : |inner ℝ (facetNormal P h0 F) (x' - x)| ≤ ‖facetNormal P h0 F‖ * η := by
      calc |inner ℝ (facetNormal P h0 F) (x' - x)|
          ≤ ‖facetNormal P h0 F‖ * ‖x' - x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖facetNormal P h0 F‖ * η := mul_le_mul_of_nonneg_left (le_of_lt (by rwa [← dist_eq_norm])) (norm_nonneg _)
    have hb3 : |inner ℝ (n' - facetNormal P h0 F) (x' - x)| ≤ η * 1 := by
      have hle1 : η ≤ 1 := min_le_left _ _
      calc |inner ℝ (n' - facetNormal P h0 F) (x' - x)|
          ≤ ‖n' - facetNormal P h0 F‖ * ‖x' - x‖ := abs_real_inner_le_norm _ _
        _ ≤ η * η := mul_le_mul (le_of_lt (by rwa [← dist_eq_norm])) (le_of_lt (by rwa [← dist_eq_norm])) (norm_nonneg _) (le_of_lt (lt_min one_pos (div_pos hg hden)))
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hle1 (le_of_lt (lt_min one_pos (div_pos hg hden)))
    have hη_le : η * (‖facetNormal P h0 F‖ + ‖x‖ + 1) ≤ g / 2 := by
      have hle2 : η ≤ g / (2 * (‖facetNormal P h0 F‖ + ‖x‖ + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hle2 (by linarith [norm_nonneg (facetNormal P h0 F), norm_nonneg x] : 0 ≤ ‖facetNormal P h0 F‖ + ‖x‖ + 1)
      have hsimpl : g / (2 * (‖facetNormal P h0 F‖ + ‖x‖ + 1)) * (‖facetNormal P h0 F‖ + ‖x‖ + 1) = g / 2 := by
        field_simp [ne_of_gt (show 0 < ‖facetNormal P h0 F‖ + ‖x‖ + 1 by linarith [norm_nonneg (facetNormal P h0 F), norm_nonneg x])]
      linarith
    linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2, (abs_le.mp hb3).2]
  choose ηF hηF hηF_ok using hgap_ex
  let ηmin : ℝ := min target (if h : Fout.attach.Nonempty then Fout.attach.inf' h (fun F => ηF F.1 F.2) else 1)
  have hηmin : 0 < ηmin := lt_min htarget (by
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun F _ => hηF F.1 F.2)
    · exact one_pos)
  obtain ⟨δc, hδc, hcprop⟩ := cramer3_ones_continuous_at _ _ _ hdet hηmin
  refine ⟨min δc ηmin, lt_min hδc hηmin, fun qstar hqs => ?_⟩
  have ⟨hd_ne, hd_dist⟩ := hcprop _ _ _
    (lt_of_lt_of_le (hqs _ hF1) (min_le_left _ _))
    (lt_of_lt_of_le (hqs _ hF2) (min_le_left _ _))
    (lt_of_lt_of_le (hqs _ hF3) (min_le_left _ _))
  rw [← hx_eq] at hd_dist
  refine ⟨hd_ne, lt_of_lt_of_le hd_dist (min_le_left _ _), fun F hF hxF => ?_⟩
  have hFm : F ∈ Fout := Finset.mem_filter.mpr ⟨hF, hxF⟩
  have hηle : ηmin ≤ ηF F hFm := (min_le_right _ _).trans (by
    rw [dif_pos ⟨⟨F, hFm⟩, Finset.mem_attach _ _⟩]
    exact Finset.inf'_le (fun G => ηF G.1 G.2) (Finset.mem_attach _ ⟨F, hFm⟩))
  exact hηF_ok F hFm _ _
    (lt_of_lt_of_le (hqs F hF) ((min_le_right _ _).trans hηle))
    (lt_of_lt_of_le hd_dist hηle)

private lemma exists_pos_le_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ δ > 0, ∀ a ∈ s, δ ≤ f a := by
  by_cases hs : s.Nonempty
  · exact ⟨s.inf' hs f, (Finset.lt_inf'_iff hs).mpr hf, fun a ha => Finset.inf'_le f ha⟩
  · exact ⟨1, one_pos, fun a ha => (hs ⟨a, ha⟩).elim⟩

private lemma exists_pos_le_finset_dep {α : Type*} (s : Finset α)
    (f : ∀ a, a ∈ s → ℝ) (hf : ∀ a (ha : a ∈ s), 0 < f a ha) :
    ∃ δ > 0, ∀ a (ha : a ∈ s), δ ≤ f a ha := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_finset s.attach (fun x => f x.1 x.2) (fun x _ => hf x.1 x.2)
  exact ⟨δ, hδ, fun a ha => hle ⟨a, ha⟩ (Finset.mem_attach _ ⟨a, ha⟩)⟩

/-- Polar duality reduction: rational approximation of `dualPolyhedron P h0` implies rational
    approximation of `P`. -/
private theorem hasRatApprox_of_dual (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hdual : HasRatApprox (dualPolyhedron P h0)) : HasRatApprox P := by
  obtain ⟨δ_stab, hδ_stab, hstab⟩ := polyhedron_of_perturbed_incidences P
  intro ε hε
  have htri : ∀ x ∈ P.vertices, ∃ F₁ ∈ facets P, ∃ F₂ ∈ facets P, ∃ F₃ ∈ facets P,
      x ∈ F₁ ∧ x ∈ F₂ ∧ x ∈ F₃ ∧
      det3 (facetNormal P h0 F₁) (facetNormal P h0 F₂) (facetNormal P h0 F₃) ≠ 0 := by
    intro x hx
    have hKx_mem : ((facets P).filter (fun F => x ∈ F)).image (facetNormal P h0) ∈
        facets (dualPolyhedron P h0) := by
      rw [facets_dualPolyhedron P h0]
      exact Finset.mem_image_of_mem _ hx
    have hIsKx := (mem_facets_iff _ _).mp hKx_mem
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hnc3⟩ := exists_triple_not_collinear (isFacet_not_collinear hIsKx)
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hu₂
    obtain ⟨F₃, hF₃, rfl⟩ := Finset.mem_image.mp hu₃
    obtain ⟨hF₁m, hxF₁⟩ := Finset.mem_filter.mp hF₁
    obtain ⟨hF₂m, hxF₂⟩ := Finset.mem_filter.mp hF₂
    obtain ⟨hF₃m, hxF₃⟩ := Finset.mem_filter.mp hF₃
    have h1 : inner ℝ x (facetNormal P h0 F₁) = 1 := by
      rw [real_inner_comm]; have h := hxF₁; rw [(facetNormal_spec P h0 hF₁m).2.2] at h; exact (Finset.mem_filter.mp h).2
    have h2 : inner ℝ x (facetNormal P h0 F₂) = 1 := by
      rw [real_inner_comm]; have h := hxF₂; rw [(facetNormal_spec P h0 hF₂m).2.2] at h; exact (Finset.mem_filter.mp h).2
    have h3 : inner ℝ x (facetNormal P h0 F₃) = 1 := by
      rw [real_inner_comm]; have h := hxF₃; rw [(facetNormal_spec P h0 hF₃m).2.2] at h; exact (Finset.mem_filter.mp h).2
    exact ⟨F₁, hF₁m, F₂, hF₂m, F₃, hF₃m, hxF₁, hxF₂, hxF₃,
      det3_ne_zero_of_noncollinear_on_plane hnc3 h1 h2 h3⟩
  let target := min ε δ_stab
  have htarget : 0 < target := lt_min hε hδ_stab
  choose F1 hF1 F2 hF2 F3 hF3 hx1 hx2 hx3 hdetx using htri
  have hδx_ex : ∀ x (hx : x ∈ P.vertices), ∃ δ > 0,
      ∀ qstar : Point3 → Point3, (∀ F ∈ facets P, dist (qstar (facetNormal P h0 F)) (facetNormal P h0 F) < δ) →
        det3 (qstar (facetNormal P h0 (F1 x hx))) (qstar (facetNormal P h0 (F2 x hx)))
          (qstar (facetNormal P h0 (F3 x hx))) ≠ 0 ∧
        dist (cramer3 (qstar (facetNormal P h0 (F1 x hx))) (qstar (facetNormal P h0 (F2 x hx)))
          (qstar (facetNormal P h0 (F3 x hx))) 1 1 1) x < target ∧
        (∀ F ∈ facets P, x ∉ F →
          inner ℝ (qstar (facetNormal P h0 F))
            (cramer3 (qstar (facetNormal P h0 (F1 x hx))) (qstar (facetNormal P h0 (F2 x hx)))
              (qstar (facetNormal P h0 (F3 x hx))) 1 1 1) < 1) :=
    fun x hx => dual_vertex_perturbation_bound P h0 hx (hF1 x hx) (hF2 x hx) (hF3 x hx)
      (hx1 x hx) (hx2 x hx) (hx3 x hx) (hdetx x hx) htarget
  choose δx hδx hδx_ok using hδx_ex
  obtain ⟨δn, hδn, hδn_le⟩ := exists_pos_le_finset (facets P) (fun F => ‖facetNormal P h0 F‖)
    (fun F hF => norm_pos_iff.mpr (facetNormal_spec P h0 hF).1)
  obtain ⟨δV, hδV, hδV_le⟩ := exists_pos_le_finset_dep P.vertices δx hδx
  let δ_dual := min δV δn
  have hδ_dual : 0 < δ_dual := lt_min hδV hδn
  obtain ⟨qstar, hrat_s, hinj_s, ⟨Qstar, hQstarV, hQstarF, _⟩, hdist_s⟩ := hdual δ_dual hδ_dual
  -- Define q(x) := cramer3 (qstar n_F1) (qstar n_F2) (qstar n_F3) 1 1 1 for x ∈ P.vertices!
  let q : Point3 → Point3 := fun x =>
    if hx : x ∈ P.vertices then
      cramer3 (qstar (facetNormal P h0 (F1 x hx))) (qstar (facetNormal P h0 (F2 x hx)))
        (qstar (facetNormal P h0 (F3 x hx))) 1 1 1
    else 0
  have hdualV : (dualPolyhedron P h0).vertices = (facets P).image (facetNormal P h0) := rfl
  have hδ_le_V : δ_dual ≤ δV := min_le_left δV δn
  have hδ_le_n : δ_dual ≤ δn := min_le_right δV δn
  have hqs_le : ∀ x (hx : x ∈ P.vertices), ∀ F ∈ facets P,
      dist (qstar (facetNormal P h0 F)) (facetNormal P h0 F) < δx x hx := by
    intro x hx F hF
    have hmem : facetNormal P h0 F ∈ (dualPolyhedron P h0).vertices := by
      rw [hdualV]; exact Finset.mem_image_of_mem _ hF
    exact lt_of_lt_of_le (hdist_s (facetNormal P h0 F) hmem) (hδ_le_V.trans (hδV_le x hx))
  -- Verify q(x) satisfies exact incidence ⟨qstar n_F, q x⟩ = 1 for ALL x ∈ F ∈ facets P!
  have hinc_exact : ∀ F ∈ facets P, qstar (facetNormal P h0 F) ≠ 0 ∧
      (∀ x ∈ F, inner ℝ (qstar (facetNormal P h0 F)) (q x) = 1) ∧
      (∀ x ∈ P.vertices, x ∉ F → inner ℝ (qstar (facetNormal P h0 F)) (q x) < 1) := by
    intro F hF
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      have hmem : facetNormal P h0 F ∈ (dualPolyhedron P h0).vertices := by
        rw [hdualV]; exact Finset.mem_image_of_mem _ hF
      have hd : dist (qstar (facetNormal P h0 F)) (facetNormal P h0 F) < ‖facetNormal P h0 F‖ :=
        lt_of_lt_of_le (hdist_s (facetNormal P h0 F) hmem) (hδ_le_n.trans (hδn_le F hF))
      rw [hz, dist_zero_left] at hd
      exact lt_irrefl _ hd
    · intro x hxF
      have hxV : x ∈ P.vertices := ((mem_facets_iff P F).mp hF).1 hxF
      have hq_eq : q x = cramer3 (qstar (facetNormal P h0 (F1 x hxV)))
          (qstar (facetNormal P h0 (F2 x hxV))) (qstar (facetNormal P h0 (F3 x hxV))) 1 1 1 := dif_pos hxV
      rw [hq_eq]
      have ⟨hdet', _, _⟩ := hδx_ok x hxV qstar (hqs_le x hxV)
      -- Use that `x*` is a facet of `P*`, so `x*.image qstar` is a facet of `Qstar`!
      let Kx := ((facets P).filter (fun G => x ∈ G)).image (facetNormal P h0)
      have hKx_mem : Kx ∈ facets (dualPolyhedron P h0) := by
        rw [facets_dualPolyhedron P h0]; exact Finset.mem_image_of_mem _ hxV
      have hKx'_mem : Kx.image qstar ∈ facets Qstar := by
        rw [hQstarF]; exact Finset.mem_image_of_mem _ hKx_mem
      obtain ⟨_, vK, hvK, cK, _, hEqK, _, _⟩ := (mem_facets_iff Qstar _).mp hKx'_mem
      have hmemK : ∀ G ∈ facets P, x ∈ G → inner ℝ vK (qstar (facetNormal P h0 G)) = cK := by
        intro G hG hxG
        have hu : qstar (facetNormal P h0 G) ∈ Kx.image qstar :=
          Finset.mem_image_of_mem qstar (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hG, hxG⟩))
        rw [hEqK] at hu; exact (Finset.mem_filter.mp hu).2
      have h1 := hmemK (F1 x hxV) (hF1 x hxV) (hx1 x hxV)
      have h2 := hmemK (F2 x hxV) (hF2 x hxV) (hx2 x hxV)
      have h3 := hmemK (F3 x hxV) (hF3 x hxV) (hx3 x hxV)
      have hcK0 : cK ≠ 0 := by
        intro hz
        have hzero : vK = 0 := by
          have e1 := eq_cramer3_of_inner hdet' (by rw [real_inner_comm, h1, hz])
            (by rw [real_inner_comm, h2, hz]) (by rw [real_inner_comm, h3, hz])
          have e2 := eq_cramer3_of_inner hdet' (inner_zero_right _) (inner_zero_right _) (inner_zero_right _)
          exact e1.trans e2.symm
        exact hvK hzero
      have hcr_eq : cramer3 (qstar (facetNormal P h0 (F1 x hxV)))
          (qstar (facetNormal P h0 (F2 x hxV))) (qstar (facetNormal P h0 (F3 x hxV))) 1 1 1 =
          cK⁻¹ • vK := by
        have g1 : inner ℝ (qstar (facetNormal P h0 (F1 x hxV))) (cK⁻¹ • vK) = 1 := by
          rw [real_inner_smul_right, real_inner_comm, h1, inv_mul_cancel₀ hcK0]
        have g2 : inner ℝ (qstar (facetNormal P h0 (F2 x hxV))) (cK⁻¹ • vK) = 1 := by
          rw [real_inner_smul_right, real_inner_comm, h2, inv_mul_cancel₀ hcK0]
        have g3 : inner ℝ (qstar (facetNormal P h0 (F3 x hxV))) (cK⁻¹ • vK) = 1 := by
          rw [real_inner_smul_right, real_inner_comm, h3, inv_mul_cancel₀ hcK0]
        exact (eq_cramer3_of_inner hdet' g1 g2 g3).symm
      rw [hcr_eq, real_inner_smul_right, real_inner_comm, hmemK F hF hxF, inv_mul_cancel₀ hcK0]
    · intro x hxV hxF
      have hq_eq : q x = cramer3 (qstar (facetNormal P h0 (F1 x hxV)))
          (qstar (facetNormal P h0 (F2 x hxV))) (qstar (facetNormal P h0 (F3 x hxV))) 1 1 1 := dif_pos hxV
      rw [hq_eq]
      exact (hδx_ok x hxV qstar (hqs_le x hxV)).2.2 F hF hxF
  have hq_near : ∀ x ∈ P.vertices, dist (q x) x < target := by
    intro x hxV
    have hq_eq : q x = cramer3 (qstar (facetNormal P h0 (F1 x hxV)))
        (qstar (facetNormal P h0 (F2 x hxV))) (qstar (facetNormal P h0 (F3 x hxV))) 1 1 1 := dif_pos hxV
    rw [hq_eq]
    exact (hδx_ok x hxV qstar (hqs_le x hxV)).2.1
  obtain ⟨hinj, Q, hQV, hQF, hQE⟩ := hstab q (fun F => qstar (facetNormal P h0 F)) (fun _ => 1)
    (fun x hx => lt_of_lt_of_le (hq_near x hx) (min_le_right _ _)) hinc_exact
  refine ⟨q, ?_, hinj, ⟨Q, hQV, hQF, hQE⟩, fun x hx => lt_of_lt_of_le (hq_near x hx) (min_le_left _ _)⟩
  intro x hxV
  have hq_eq : q x = cramer3 (qstar (facetNormal P h0 (F1 x hxV)))
      (qstar (facetNormal P h0 (F2 x hxV))) (qstar (facetNormal P h0 (F3 x hxV))) 1 1 1 := dif_pos hxV
  rw [hq_eq]
  have hm1 : facetNormal P h0 (F1 x hxV) ∈ (dualPolyhedron P h0).vertices := by
    rw [hdualV]; exact Finset.mem_image_of_mem _ (hF1 x hxV)
  have hm2 : facetNormal P h0 (F2 x hxV) ∈ (dualPolyhedron P h0).vertices := by
    rw [hdualV]; exact Finset.mem_image_of_mem _ (hF2 x hxV)
  have hm3 : facetNormal P h0 (F3 x hxV) ∈ (dualPolyhedron P h0).vertices := by
    rw [hdualV]; exact Finset.mem_image_of_mem _ (hF3 x hxV)
  exact cramer3_isRat3 (hrat_s _ hm1) (hrat_s _ hm2) (hrat_s _ hm3)
    isRat_one isRat_one isRat_one

/-- Every edge of a 3D convex polyhedron containing `0` in its interior is contained in
    EXACTLY TWO facets of `P`. -/
private lemma edge_unique_two_facets (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {x y : Point3} (hxy : x ≠ y) {F G H : Finset Point3}
    (hF : F ∈ facets P) (hG : G ∈ facets P) (hH : H ∈ facets P)
    (hFG : F ≠ G) (hxF : x ∈ F) (hyF : y ∈ F) (hxG : x ∈ G) (hyG : y ∈ G)
    (hxH : x ∈ H) (hyH : y ∈ H) :
    H = F ∨ H = G := by
  by_contra hnot
  push Not at hnot
  have h1 := facetNormal_spec P h0 hF
  have h2 := facetNormal_spec P h0 hG
  have h3 := facetNormal_spec P h0 hH
  have hFx : inner ℝ (facetNormal P h0 F) x = 1 := by
    have h := hxF; rw [h1.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hFy : inner ℝ (facetNormal P h0 F) y = 1 := by
    have h := hyF; rw [h1.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hGx : inner ℝ (facetNormal P h0 G) x = 1 := by
    have h := hxG; rw [h2.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hGy : inner ℝ (facetNormal P h0 G) y = 1 := by
    have h := hyG; rw [h2.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hHx : inner ℝ (facetNormal P h0 H) x = 1 := by
    have h := hxH; rw [h3.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hHy : inner ℝ (facetNormal P h0 H) y = 1 := by
    have h := hyH; rw [h3.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hcr : cross3 x y ≠ 0 := by
    intro hz
    -- If cross3 x y = 0 and x ≠ y, then x and y are linearly dependent, contradicting ⟨n_F, x⟩ = ⟨n_F, y⟩ = 1!
    have hnc : ¬ Collinear ℝ ({0, x, y} : Set Point3) := by
      intro hcol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      obtain ⟨p, v, hv⟩ := hcol
      obtain ⟨r0, hr0⟩ := hv 0 (by simp)
      obtain ⟨rx, hrx⟩ := hv x (by simp)
      obtain ⟨ry, hry⟩ := hv y (by simp)
      have hp : p = -(r0 • v) := by
        rw [vadd_eq_add] at hr0
        exact eq_neg_of_add_eq_zero_right hr0.symm
      have hx_eq : x = (rx - r0) • v := by
        rw [hrx, vadd_eq_add, hp, sub_smul, sub_eq_add_neg]
      have hy_eq : y = (ry - r0) • v := by
        rw [hry, vadd_eq_add, hp, sub_smul, sub_eq_add_neg]
      rw [hx_eq, real_inner_smul_right] at hFx
      rw [hy_eq, real_inner_smul_right] at hFy
      have hvn : inner ℝ (facetNormal P h0 F) v ≠ 0 := fun e => by rw [e, mul_zero] at hFx; linarith
      have hr_eq : rx - r0 = ry - r0 := mul_right_cancel₀ hvn (hFx.trans hFy.symm)
      exact hxy (by rw [hx_eq, hy_eq, hr_eq])
    exact cross3_ne_zero_of_not_collinear hnc (by simpa using hz)
  have hne_FG : facetNormal P h0 F ≠ facetNormal P h0 G := fun e => hFG (facetNormal_injOn P h0 hF hG e)
  have hne_FH : facetNormal P h0 F ≠ facetNormal P h0 H := fun e => hnot.1 (facetNormal_injOn P h0 hF hH e).symm
  have hne_GH : facetNormal P h0 G ≠ facetNormal P h0 H := fun e => hnot.2 (facetNormal_injOn P h0 hG hH e).symm
  obtain ⟨sG, _, hsG⟩ := eq_smul_cross3_of_orth hcr (sub_ne_zero.mpr hne_FG.symm)
    (by rw [inner_sub_left, hGx, hFx, sub_self]) (by rw [inner_sub_left, hGy, hFy, sub_self])
  obtain ⟨sH, _, hsH⟩ := eq_smul_cross3_of_orth hcr (sub_ne_zero.mpr hne_FH.symm)
    (by rw [inner_sub_left, hHx, hFx, sub_self]) (by rw [inner_sub_left, hHy, hFy, sub_self])
  apply not_collinear_three_distinct_vertices (dualPolyhedron P h0)
    (Finset.mem_image_of_mem _ hF) (Finset.mem_image_of_mem _ hG) (Finset.mem_image_of_mem _ hH)
    hne_FG hne_FH hne_GH
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨facetNormal P h0 F, cross3 x y, ?_⟩
  rintro u (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨sG, by rw [vadd_eq_add, ← hsG, sub_add_cancel]⟩
  · exact ⟨sH, by rw [vadd_eq_add, ← hsH, sub_add_cancel]⟩

/- ============================================================================
   Section 3: Perspective Projective Maps & Schlegel-Lift Normal Form
   ============================================================================ -/

/-- A 3D perspective frame `(p₀, e₀, e₁, e₂)` with `det(e₀, e₁, e₂) ≠ 0`. -/
private structure PerspFrame where
  p0 : Point3
  e0 : Point3
  e1 : Point3
  e2 : Point3
  hdet : det3 e0 e1 e2 ≠ 0

private noncomputable def PerspFrame.r0 (fr : PerspFrame) : Point3 :=
  (det3 fr.e0 fr.e1 fr.e2)⁻¹ • cross3 fr.e1 fr.e2

private noncomputable def PerspFrame.r1 (fr : PerspFrame) : Point3 :=
  (det3 fr.e0 fr.e1 fr.e2)⁻¹ • cross3 fr.e2 fr.e0

private noncomputable def PerspFrame.r2 (fr : PerspFrame) : Point3 :=
  (det3 fr.e0 fr.e1 fr.e2)⁻¹ • cross3 fr.e0 fr.e1

private lemma point3_sum_apply {α : Type*} (S : Finset α) (f : α → Point3) (i : Fin 3) :
    (∑ x ∈ S, f x) i = ∑ x ∈ S, f x i := by
  simp [WithLp.ofLp_sum, Finset.sum_apply]

private lemma det3_cyc1 (a b c : Point3) : inner ℝ (cross3 b c) a = det3 a b c :=
  (det3_cyclic a b c).symm

private lemma det3_cyc2 (a b c : Point3) : inner ℝ (cross3 c a) b = det3 a b c :=
  (det3_cyclic b c a).symm.trans (det3_cyclic a b c).symm

private lemma inner_cross3_left_self (a b : Point3) : inner ℝ (cross3 a b) a = 0 :=
  inner_cross3_left a b

private lemma inner_cross3_right_self (a b : Point3) : inner ℝ (cross3 a b) b = 0 :=
  inner_cross3_right a b

private lemma PerspFrame.inner_r0_e0 (fr : PerspFrame) : inner ℝ fr.r0 fr.e0 = 1 := by
  dsimp [PerspFrame.r0]; rw [real_inner_smul_left, det3_cyc1, inv_mul_cancel₀ fr.hdet]
private lemma PerspFrame.inner_r0_e1 (fr : PerspFrame) : inner ℝ fr.r0 fr.e1 = 0 := by
  dsimp [PerspFrame.r0]; rw [real_inner_smul_left, inner_cross3_left_self, mul_zero]
private lemma PerspFrame.inner_r0_e2 (fr : PerspFrame) : inner ℝ fr.r0 fr.e2 = 0 := by
  dsimp [PerspFrame.r0]; rw [real_inner_smul_left, inner_cross3_right_self, mul_zero]

private lemma PerspFrame.inner_r1_e0 (fr : PerspFrame) : inner ℝ fr.r1 fr.e0 = 0 := by
  dsimp [PerspFrame.r1]; rw [real_inner_smul_left, inner_cross3_right_self, mul_zero]
private lemma PerspFrame.inner_r1_e1 (fr : PerspFrame) : inner ℝ fr.r1 fr.e1 = 1 := by
  dsimp [PerspFrame.r1]; rw [real_inner_smul_left, det3_cyc2, inv_mul_cancel₀ fr.hdet]
private lemma PerspFrame.inner_r1_e2 (fr : PerspFrame) : inner ℝ fr.r1 fr.e2 = 0 := by
  dsimp [PerspFrame.r1]; rw [real_inner_smul_left, inner_cross3_left_self, mul_zero]

private lemma PerspFrame.inner_r2_e0 (fr : PerspFrame) : inner ℝ fr.r2 fr.e0 = 0 := by
  dsimp [PerspFrame.r2]; rw [real_inner_smul_left, inner_cross3_left_self, mul_zero]
private lemma PerspFrame.inner_r2_e1 (fr : PerspFrame) : inner ℝ fr.r2 fr.e1 = 0 := by
  dsimp [PerspFrame.r2]; rw [real_inner_smul_left, inner_cross3_right_self, mul_zero]
private lemma PerspFrame.inner_r2_e2 (fr : PerspFrame) : inner ℝ fr.r2 fr.e2 = 1 := by
  dsimp [PerspFrame.r2]; rw [real_inner_smul_left]; change (det3 fr.e0 fr.e1 fr.e2)⁻¹ * det3 fr.e0 fr.e1 fr.e2 = 1
  exact inv_mul_cancel₀ fr.hdet

private lemma PerspFrame.basis_expand (fr : PerspFrame) (v : Point3) :
    v = inner ℝ fr.r0 v • fr.e0 + inner ℝ fr.r1 v • fr.e1 + inner ℝ fr.r2 v • fr.e2 := by
  have hcheck : ∀ w : Point3, inner ℝ fr.r0 w = 0 → inner ℝ fr.r1 w = 0 → inner ℝ fr.r2 w = 0 → w = 0 := by
    intro w h0 h1 h2
    have hd : det3 fr.e0 fr.e1 fr.e2 ≠ 0 := fr.hdet
    have hcr0 : inner ℝ (cross3 fr.e1 fr.e2) w = 0 := by
      dsimp [PerspFrame.r0] at h0; rw [real_inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hd)
    have hcr1 : inner ℝ (cross3 fr.e2 fr.e0) w = 0 := by
      dsimp [PerspFrame.r1] at h1; rw [real_inner_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hd)
    have hcr2 : inner ℝ (cross3 fr.e0 fr.e1) w = 0 := by
      dsimp [PerspFrame.r2] at h2; rw [real_inner_smul_left] at h2
      exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hd)
    -- det3 (cross3 e1 e2) (cross3 e2 e0) (cross3 e0 e1) = (det3 e0 e1 e2)^2 ≠ 0
    have hdet_dual : det3 (cross3 fr.e1 fr.e2) (cross3 fr.e2 fr.e0) (cross3 fr.e0 fr.e1) ≠ 0 := by
      have hid : det3 (cross3 fr.e1 fr.e2) (cross3 fr.e2 fr.e0) (cross3 fr.e0 fr.e1) =
          (det3 fr.e0 fr.e1 fr.e2) ^ 2 := by
        rw [det3_expand, det3_expand]
        simp only [cross3, mk3_0, mk3_1, mk3_2]
        ring
      rw [hid]; exact pow_ne_zero 2 hd
    have e1 := eq_cramer3_of_inner hdet_dual hcr0 hcr1 hcr2
    have e2 := eq_cramer3_of_inner hdet_dual (inner_zero_right _) (inner_zero_right _) (inner_zero_right _)
    exact e1.trans e2.symm
  let diff := v - (inner ℝ fr.r0 v • fr.e0 + inner ℝ fr.r1 v • fr.e1 + inner ℝ fr.r2 v • fr.e2)
  have hzero : diff = 0 := hcheck diff
    (by dsimp [diff]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
          fr.inner_r0_e0, fr.inner_r0_e1, fr.inner_r0_e2]; ring)
    (by dsimp [diff]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
          fr.inner_r1_e0, fr.inner_r1_e1, fr.inner_r1_e2]; ring)
    (by dsimp [diff]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
          fr.inner_r2_e0, fr.inner_r2_e1, fr.inner_r2_e2]; ring)
  exact sub_eq_zero.mp hzero

private lemma PerspFrame.dual_expand (fr : PerspFrame) (v : Point3) :
    v = inner ℝ v fr.e0 • fr.r0 + inner ℝ v fr.e1 • fr.r1 + inner ℝ v fr.e2 • fr.r2 := by
  have heq : ∀ w : Point3, inner ℝ v w =
      inner ℝ (inner ℝ v fr.e0 • fr.r0 + inner ℝ v fr.e1 • fr.r1 + inner ℝ v fr.e2 • fr.r2) w := by
    intro w
    conv_lhs => rw [fr.basis_expand w]
    simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left]
    ring
  have hdiff : inner ℝ (v - (inner ℝ v fr.e0 • fr.r0 + inner ℝ v fr.e1 • fr.r1 + inner ℝ v fr.e2 • fr.r2))
      (v - (inner ℝ v fr.e0 • fr.r0 + inner ℝ v fr.e1 • fr.r1 + inner ℝ v fr.e2 • fr.r2)) = 0 := by
    rw [inner_sub_left, heq, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

/-- Forward perspective map `x ↦ (X/Z, Y/Z, 1 - 1/Z)` in frame `fr`. -/
private noncomputable def perspMap (fr : PerspFrame) (x : Point3) : Point3 :=
  let d := x - fr.p0
  let Z := inner ℝ fr.r2 d
  mk3 (inner ℝ fr.r0 d / Z) (inner ℝ fr.r1 d / Z) (1 - 1 / Z)

private lemma perspMap_0 (fr : PerspFrame) (x : Point3) :
    perspMap fr x 0 = inner ℝ fr.r0 (x - fr.p0) / inner ℝ fr.r2 (x - fr.p0) := rfl

private lemma perspMap_1 (fr : PerspFrame) (x : Point3) :
    perspMap fr x 1 = inner ℝ fr.r1 (x - fr.p0) / inner ℝ fr.r2 (x - fr.p0) := rfl

private lemma perspMap_2 (fr : PerspFrame) (x : Point3) :
    perspMap fr x 2 = 1 - 1 / inner ℝ fr.r2 (x - fr.p0) := rfl

/-- Inverse perspective map `u ↦ p₀ + (u₀/w) e₀ + (u₁/w) e₁ + (1/w) e₂` (`w = 1 - u₂`). -/
private noncomputable def invPerspMap (fr : PerspFrame) (u : Point3) : Point3 :=
  let w := 1 - u 2
  fr.p0 + (u 0 / w) • fr.e0 + (u 1 / w) • fr.e1 + (1 / w) • fr.e2

private lemma perspMap_coord2 (fr : PerspFrame) (x : Point3) :
    1 - perspMap fr x 2 = (inner ℝ fr.r2 (x - fr.p0))⁻¹ := by
  rw [perspMap_2]; ring

private lemma invPerspMap_Z (fr : PerspFrame) (u : Point3) :
    inner ℝ fr.r2 (invPerspMap fr u - fr.p0) = (1 - u 2)⁻¹ := by
  have hd : invPerspMap fr u - fr.p0 =
      (u 0 / (1 - u 2)) • fr.e0 + (u 1 / (1 - u 2)) • fr.e1 + (1 / (1 - u 2)) • fr.e2 := by
    dsimp [invPerspMap]; abel
  rw [hd]
  simp only [inner_add_right, real_inner_smul_right, fr.inner_r2_e0, fr.inner_r2_e1, fr.inner_r2_e2]
  ring

private lemma invPerspMap_perspMap (fr : PerspFrame) {x : Point3}
    (hZ : inner ℝ fr.r2 (x - fr.p0) ≠ 0) :
    invPerspMap fr (perspMap fr x) = x := by
  have hw : 1 - perspMap fr x 2 = (inner ℝ fr.r2 (x - fr.p0))⁻¹ := perspMap_coord2 fr x
  have h0 : perspMap fr x 0 / (1 - perspMap fr x 2) = inner ℝ fr.r0 (x - fr.p0) := by
    rw [hw, perspMap_0]; field_simp [hZ]
  have h1 : perspMap fr x 1 / (1 - perspMap fr x 2) = inner ℝ fr.r1 (x - fr.p0) := by
    rw [hw, perspMap_1]; field_simp [hZ]
  have h2 : 1 / (1 - perspMap fr x 2) = inner ℝ fr.r2 (x - fr.p0) := by
    rw [hw]; field_simp [hZ]
  dsimp [invPerspMap]
  rw [h0, h1, h2]
  have hexp := fr.basis_expand (x - fr.p0)
  calc fr.p0 + inner ℝ fr.r0 (x - fr.p0) • fr.e0 + inner ℝ fr.r1 (x - fr.p0) • fr.e1 +
        inner ℝ fr.r2 (x - fr.p0) • fr.e2
      = fr.p0 + (inner ℝ fr.r0 (x - fr.p0) • fr.e0 + inner ℝ fr.r1 (x - fr.p0) • fr.e1 +
          inner ℝ fr.r2 (x - fr.p0) • fr.e2) := by abel
    _ = fr.p0 + (x - fr.p0) := by rw [← hexp]
    _ = x := add_sub_cancel _ _

private lemma perspMap_invPerspMap (fr : PerspFrame) {u : Point3} (hW : 1 - u 2 ≠ 0) :
    perspMap fr (invPerspMap fr u) = u := by
  have hd : invPerspMap fr u - fr.p0 =
      (u 0 / (1 - u 2)) • fr.e0 + (u 1 / (1 - u 2)) • fr.e1 + (1 / (1 - u 2)) • fr.e2 := by
    dsimp [invPerspMap]; abel
  have hX : inner ℝ fr.r0 (invPerspMap fr u - fr.p0) = u 0 / (1 - u 2) := by
    rw [hd]; simp only [inner_add_right, real_inner_smul_right, fr.inner_r0_e0, fr.inner_r0_e1, fr.inner_r0_e2]; ring
  have hY : inner ℝ fr.r1 (invPerspMap fr u - fr.p0) = u 1 / (1 - u 2) := by
    rw [hd]; simp only [inner_add_right, real_inner_smul_right, fr.inner_r1_e0, fr.inner_r1_e1, fr.inner_r1_e2]; ring
  have hZ : inner ℝ fr.r2 (invPerspMap fr u - fr.p0) = (1 - u 2)⁻¹ := invPerspMap_Z fr u
  ext i
  fin_cases i
  · change perspMap fr (invPerspMap fr u) 0 = u 0; rw [perspMap_0, hX, hZ]; field_simp [hW]
  · change perspMap fr (invPerspMap fr u) 1 = u 1; rw [perspMap_1, hY, hZ]; field_simp [hW]
  · change perspMap fr (invPerspMap fr u) 2 = u 2; rw [perspMap_2, hZ]; field_simp [hW]; ring

/-- Hyperplane pullback under `perspMap`: for `Z > 0`, `⟨v, x⟩ - c = Z * (⟨v', perspMap fr x⟩ - c')`. -/
private lemma perspMap_hyperplane (fr : PerspFrame) (v : Point3) (c : ℝ) (x : Point3)
    (hZ : inner ℝ fr.r2 (x - fr.p0) ≠ 0) :
    let α := inner ℝ v fr.e0
    let β := inner ℝ v fr.e1
    let γ := inner ℝ v fr.e2
    let d := c - inner ℝ v fr.p0
    inner ℝ v x - c =
      inner ℝ fr.r2 (x - fr.p0) * (inner ℝ (mk3 α β d) (perspMap fr x) - (d - γ)) := by
  dsimp only
  have hvx : inner ℝ v x - c = inner ℝ v (x - fr.p0) - (c - inner ℝ v fr.p0) := by
    rw [inner_sub_right]; ring
  have hve : inner ℝ v (x - fr.p0) =
      inner ℝ v fr.e0 * inner ℝ fr.r0 (x - fr.p0) +
      inner ℝ v fr.e1 * inner ℝ fr.r1 (x - fr.p0) +
      inner ℝ v fr.e2 * inner ℝ fr.r2 (x - fr.p0) := by
    conv_lhs => rw [fr.dual_expand v]
    simp only [inner_add_left, real_inner_smul_left]
  rw [hvx, hve]
  have hmk : inner ℝ (mk3 (inner ℝ v fr.e0) (inner ℝ v fr.e1) (c - inner ℝ v fr.p0)) (perspMap fr x) =
      inner ℝ v fr.e0 * (inner ℝ fr.r0 (x - fr.p0) / inner ℝ fr.r2 (x - fr.p0)) +
      inner ℝ v fr.e1 * (inner ℝ fr.r1 (x - fr.p0) / inner ℝ fr.r2 (x - fr.p0)) +
      (c - inner ℝ v fr.p0) * (1 - 1 / inner ℝ fr.r2 (x - fr.p0)) := by
    rw [inner3_expand, mk3_0, mk3_1, mk3_2, perspMap_0, perspMap_1, perspMap_2]
  rw [hmk]
  field_simp [hZ]
  ring

/-- Hyperplane pullback under `invPerspMap`: for `w = 1 - u 2 ≠ 0`,
    `⟨v', u⟩ - c' = w * (⟨v, invPerspMap fr u⟩ - c)`. -/
private lemma invPerspMap_hyperplane (fr : PerspFrame) (v' : Point3) (c' : ℝ) (u : Point3)
    (hW : 1 - u 2 ≠ 0) :
    let v := v' 0 • fr.r0 + v' 1 • fr.r1 + (v' 2 - c') • fr.r2
    let c := inner ℝ v fr.p0 + v' 2
    inner ℝ v' u - c' = (1 - u 2) * (inner ℝ v (invPerspMap fr u) - c) := by
  dsimp only
  have hd : invPerspMap fr u - fr.p0 =
      (u 0 / (1 - u 2)) • fr.e0 + (u 1 / (1 - u 2)) • fr.e1 + (1 / (1 - u 2)) • fr.e2 := by
    dsimp [invPerspMap]; abel
  have hsub : inner ℝ (v' 0 • fr.r0 + v' 1 • fr.r1 + (v' 2 - c') • fr.r2) (invPerspMap fr u) -
      (inner ℝ (v' 0 • fr.r0 + v' 1 • fr.r1 + (v' 2 - c') • fr.r2) fr.p0 + v' 2) =
      inner ℝ (v' 0 • fr.r0 + v' 1 • fr.r1 + (v' 2 - c') • fr.r2) (invPerspMap fr u - fr.p0) - v' 2 := by
    rw [inner_sub_right]; ring
  rw [hsub, hd]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    fr.inner_r0_e0, fr.inner_r0_e1, fr.inner_r0_e2,
    fr.inner_r1_e0, fr.inner_r1_e1, fr.inner_r1_e2,
    fr.inner_r2_e0, fr.inner_r2_e1, fr.inner_r2_e2]
  rw [inner3_expand]
  field_simp [hW]
  ring

/-- `perspMap` maps convex combinations in `{Z > 0}` to convex combinations. -/
private lemma perspMap_mem_convexHull (fr : PerspFrame) {S : Finset Point3}
    (hZ : ∀ x ∈ S, 0 < inner ℝ fr.r2 (x - fr.p0)) {y : Point3}
    (hy : y ∈ convexHull ℝ (S : Set Point3)) :
    0 < inner ℝ fr.r2 (y - fr.p0) ∧
    perspMap fr y ∈ convexHull ℝ ((S.image (perspMap fr) : Finset Point3) : Set Point3) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hy
  have hsub : (∑ x ∈ S, w x • x) - fr.p0 = ∑ x ∈ S, w x • (x - fr.p0) := by
    calc (∑ x ∈ S, w x • x) - fr.p0
        = (∑ x ∈ S, w x • x) - (∑ x ∈ S, w x) • fr.p0 := by rw [hw1, one_smul]
      _ = (∑ x ∈ S, w x • x) - ∑ x ∈ S, w x • fr.p0 := by rw [Finset.sum_smul]
      _ = ∑ x ∈ S, w x • (x - fr.p0) := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => (smul_sub _ _ _).symm
  have hZy : inner ℝ fr.r2 ((∑ x ∈ S, w x • x) - fr.p0) =
      ∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0) := by
    rw [hsub, inner_sum]; exact Finset.sum_congr rfl fun x _ => real_inner_smul_right _ _ _
  have hZy_pos : 0 < inner ℝ fr.r2 ((∑ x ∈ S, w x • x) - fr.p0) := by
    rw [hZy]
    obtain ⟨x₀, hx₀, hw₀⟩ : ∃ x₀ ∈ S, 0 < w x₀ := by
      by_contra hno; push Not at hno
      have hzero : ∑ x ∈ S, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (hno x hx) (hw0 x hx)
      linarith
    exact Finset.sum_pos' (fun x hx => mul_nonneg (hw0 x hx) (le_of_lt (hZ x hx)))
      ⟨x₀, hx₀, mul_pos hw₀ (hZ x₀ hx₀)⟩
  refine ⟨hZy_pos, ?_⟩
  let Z := inner ℝ fr.r2 ((∑ x ∈ S, w x • x) - fr.p0)
  have hZne : Z ≠ 0 := ne_of_gt hZy_pos
  have hinj : Set.InjOn (perspMap fr) (S : Set Point3) := fun a ha b hb hab => by
    have := congrArg (invPerspMap fr) hab
    rwa [invPerspMap_perspMap fr (ne_of_gt (hZ a ha)), invPerspMap_perspMap fr (ne_of_gt (hZ b hb))] at this
  have hmem : perspMap fr (∑ x ∈ S, w x • x) ∈
      convexHull ℝ ((S.image (perspMap fr) : Finset Point3) : Set Point3) := by
    rw [mem_convexHull_finset_iff]
    let w' : Point3 → ℝ := fun u => w (invPerspMap fr u) * inner ℝ fr.r2 (invPerspMap fr u - fr.p0) / Z
    refine ⟨w', ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      dsimp [w']; rw [invPerspMap_perspMap fr (ne_of_gt (hZ x hx))]
      exact div_nonneg (mul_nonneg (hw0 x hx) (le_of_lt (hZ x hx))) (le_of_lt hZy_pos)
    · rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      calc ∑ x ∈ S, w' (perspMap fr x)
          = ∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0) / Z := Finset.sum_congr rfl fun x hx => by
            dsimp [w']; rw [invPerspMap_perspMap fr (ne_of_gt (hZ x hx))]
        _ = (∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0)) / Z := (Finset.sum_div _ _ _).symm
        _ = Z / Z := by rw [← hZy]
        _ = 1 := div_self hZne
    · rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      ext i
      rw [point3_sum_apply]
      have hcoord : ∀ x ∈ S, (w' (perspMap fr x) • perspMap fr x) i =
          (w x * inner ℝ fr.r2 (x - fr.p0) / Z) * perspMap fr x i := fun x hx => by
        change w' (perspMap fr x) * perspMap fr x i = _
        dsimp only [w']; rw [invPerspMap_perspMap fr (ne_of_gt (hZ x hx))]
      rw [Finset.sum_congr rfl hcoord]
      have hXi : ∀ r : Point3, inner ℝ r ((∑ x ∈ S, w x • x) - fr.p0) =
          ∑ x ∈ S, w x * inner ℝ r (x - fr.p0) := fun r => by
        rw [hsub, inner_sum]; exact Finset.sum_congr rfl fun x _ => real_inner_smul_right _ _ _
      fin_cases i
      · change ∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0) / Z * perspMap fr x 0 =
            perspMap fr (∑ x ∈ S, w x • x) 0
        simp only [perspMap_0]
        rw [hXi fr.r0, Finset.sum_div]
        exact Finset.sum_congr rfl fun x hx => by
          have hzx : inner ℝ fr.r2 (x - fr.p0) ≠ 0 := ne_of_gt (hZ x hx)
          dsimp only [Z]; field_simp [hZne, hzx]
      · change ∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0) / Z * perspMap fr x 1 =
            perspMap fr (∑ x ∈ S, w x • x) 1
        simp only [perspMap_1]
        rw [hXi fr.r1, Finset.sum_div]
        exact Finset.sum_congr rfl fun x hx => by
          have hzx : inner ℝ fr.r2 (x - fr.p0) ≠ 0 := ne_of_gt (hZ x hx)
          dsimp only [Z]; field_simp [hZne, hzx]
      · change ∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0) / Z * perspMap fr x 2 =
            perspMap fr (∑ x ∈ S, w x • x) 2
        simp only [perspMap_2]
        calc ∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0) / Z * (1 - 1 / inner ℝ fr.r2 (x - fr.p0))
            = ∑ x ∈ S, (w x * inner ℝ fr.r2 (x - fr.p0) - w x) / Z := Finset.sum_congr rfl fun x hx => by
              have hzx : inner ℝ fr.r2 (x - fr.p0) ≠ 0 := ne_of_gt (hZ x hx)
              field_simp [hZne, hzx]
          _ = (∑ x ∈ S, (w x * inner ℝ fr.r2 (x - fr.p0) - w x)) / Z := (Finset.sum_div _ _ _).symm
          _ = ((∑ x ∈ S, w x * inner ℝ fr.r2 (x - fr.p0)) - ∑ x ∈ S, w x) / Z := by rw [Finset.sum_sub_distrib]
          _ = (Z - 1) / Z := by rw [← hZy, hw1]
          _ = 1 - 1 / Z := by field_simp [hZne]
  exact hmem

/-- `invPerspMap` maps convex combinations in `{u 2 < 1}` to convex combinations. -/
private lemma invPerspMap_mem_convexHull (fr : PerspFrame) {S : Finset Point3}
    (hW : ∀ u ∈ S, 0 < 1 - u 2) {y : Point3}
    (hy : y ∈ convexHull ℝ (S : Set Point3)) :
    0 < 1 - y 2 ∧
    invPerspMap fr y ∈ convexHull ℝ ((S.image (invPerspMap fr) : Finset Point3) : Set Point3) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hy
  have hWy : 1 - (∑ u ∈ S, w u • u) 2 = ∑ u ∈ S, w u * (1 - u 2) := by
    rw [point3_sum_apply]
    calc 1 - ∑ u ∈ S, (w u • u) 2
        = (∑ u ∈ S, w u) - ∑ u ∈ S, w u * u 2 := by rw [hw1]; rfl
      _ = ∑ u ∈ S, (w u - w u * u 2) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ u ∈ S, w u * (1 - u 2) := Finset.sum_congr rfl fun u _ => by ring
  have hWy_pos : 0 < 1 - (∑ u ∈ S, w u • u) 2 := by
    rw [hWy]
    obtain ⟨u₀, hu₀, hw₀⟩ : ∃ u₀ ∈ S, 0 < w u₀ := by
      by_contra hno; push Not at hno
      have hzero : ∑ u ∈ S, w u = 0 := Finset.sum_eq_zero fun u hu => le_antisymm (hno u hu) (hw0 u hu)
      linarith
    exact Finset.sum_pos' (fun u hu => mul_nonneg (hw0 u hu) (le_of_lt (hW u hu)))
      ⟨u₀, hu₀, mul_pos hw₀ (hW u₀ hu₀)⟩
  refine ⟨hWy_pos, ?_⟩
  let W := 1 - (∑ u ∈ S, w u • u) 2
  have hWne : W ≠ 0 := ne_of_gt hWy_pos
  have hinj : Set.InjOn (invPerspMap fr) (S : Set Point3) := fun a ha b hb hab => by
    have := congrArg (perspMap fr) hab
    rwa [perspMap_invPerspMap fr (ne_of_gt (hW a ha)), perspMap_invPerspMap fr (ne_of_gt (hW b hb))] at this
  rw [mem_convexHull_finset_iff]
  let w' : Point3 → ℝ := fun x => w (perspMap fr x) * (1 - perspMap fr x 2) / W
  refine ⟨w', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    dsimp [w']; rw [perspMap_invPerspMap fr (ne_of_gt (hW u hu))]
    exact div_nonneg (mul_nonneg (hw0 u hu) (le_of_lt (hW u hu))) (le_of_lt hWy_pos)
  · rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    calc ∑ u ∈ S, w' (invPerspMap fr u)
        = ∑ u ∈ S, w u * (1 - u 2) / W := Finset.sum_congr rfl fun u hu => by
          dsimp [w']; rw [perspMap_invPerspMap fr (ne_of_gt (hW u hu))]
      _ = (∑ u ∈ S, w u * (1 - u 2)) / W := (Finset.sum_div _ _ _).symm
      _ = W / W := by rw [← hWy]
      _ = 1 := div_self hWne
  · rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    have hsum_w' : ∑ u ∈ S, w u * (1 - u 2) / W = 1 := by
      rw [← Finset.sum_div, ← hWy, div_self hWne]
    calc ∑ u ∈ S, w' (invPerspMap fr u) • invPerspMap fr u
        = ∑ u ∈ S, (w u * (1 - u 2) / W) • invPerspMap fr u := Finset.sum_congr rfl fun u hu => by
          dsimp [w']; rw [perspMap_invPerspMap fr (ne_of_gt (hW u hu))]
      _ = ∑ u ∈ S, ((w u * (1 - u 2) / W) • fr.p0 + (w u * u 0 / W) • fr.e0 +
            (w u * u 1 / W) • fr.e1 + (w u / W) • fr.e2) := Finset.sum_congr rfl fun u hu => by
          have hwu : 1 - u 2 ≠ 0 := ne_of_gt (hW u hu)
          dsimp [invPerspMap]
          simp only [smul_add, smul_smul]
          congr 1
          · congr 1
            · congr 1; congr 1; field_simp [hWne, hwu]
            · congr 1; field_simp [hWne, hwu]
          · congr 1; field_simp [hWne, hwu]
      _ = (∑ u ∈ S, w u * (1 - u 2) / W) • fr.p0 +
          (∑ u ∈ S, w u * u 0 / W) • fr.e0 +
          (∑ u ∈ S, w u * u 1 / W) • fr.e1 +
          (∑ u ∈ S, w u / W) • fr.e2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = invPerspMap fr (∑ u ∈ S, w u • u) := by
          dsimp [invPerspMap]
          rw [hsum_w', one_smul, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, hw1]
          have h0 : (∑ u ∈ S, w u • u) 0 = ∑ u ∈ S, w u * u 0 := by rw [point3_sum_apply]; rfl
          have h1 : (∑ u ∈ S, w u • u) 1 = ∑ u ∈ S, w u * u 1 := by rw [point3_sum_apply]; rfl
          rw [h0, h1]

private lemma perspMap_continuousOn (fr : PerspFrame) :
    ContinuousOn (perspMap fr) {x : Point3 | 0 < inner ℝ fr.r2 (x - fr.p0)} := by
  have hlin : ∀ r : Point3, Continuous (fun x : Point3 => inner ℝ r (x - fr.p0)) := fun r =>
    continuous_const.inner (continuous_id.sub continuous_const)
  have hZne : ∀ x ∈ {x : Point3 | 0 < inner ℝ fr.r2 (x - fr.p0)}, inner ℝ fr.r2 (x - fr.p0) ≠ 0 :=
    fun _ hx => ne_of_gt hx
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
  rw [continuousOn_pi]
  intro i; fin_cases i
  · exact ((hlin fr.r0).continuousOn).div ((hlin fr.r2).continuousOn) hZne
  · exact ((hlin fr.r1).continuousOn).div ((hlin fr.r2).continuousOn) hZne
  · exact continuousOn_const.sub (continuousOn_const.div ((hlin fr.r2).continuousOn) hZne)

private lemma invPerspMap_continuousOn (fr : PerspFrame) :
    ContinuousOn (invPerspMap fr) {u : Point3 | 0 < 1 - u 2} := by
  have hc : ∀ k : Fin 3, Continuous (fun u : Point3 => u k) := fun k => (EuclideanSpace.proj k).continuous
  have hw : Continuous (fun u : Point3 => 1 - u 2) := continuous_const.sub (hc 2)
  have hWne : ∀ u ∈ {u : Point3 | 0 < 1 - u 2}, 1 - u 2 ≠ 0 := fun _ hu => ne_of_gt hu
  exact ((continuousOn_const.add (((hc 0).continuousOn.div hw.continuousOn hWne).smul continuousOn_const)).add
    (((hc 1).continuousOn.div hw.continuousOn hWne).smul continuousOn_const)).add
    ((continuousOn_const.div hw.continuousOn hWne).smul continuousOn_const)

/-- Perspective image of a 3D convex polyhedron lying strictly in `{Z > 0}`. -/
private noncomputable def perspPolyhedron (fr : PerspFrame) (P : ConvexPolyhedron)
    (hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0)) : ConvexPolyhedron where
  vertices := P.vertices.image (perspMap fr)
  vertices_extreme := by
    intro u hu hu_in
    obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hu
    have hZ_er : ∀ y ∈ P.vertices.erase x, 0 < inner ℝ fr.r2 (y - fr.p0) :=
      fun y hy => hZ y (Finset.mem_of_mem_erase hy)
    have hinj : Set.InjOn (perspMap fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
      have := congrArg (invPerspMap fr) hab
      rwa [invPerspMap_perspMap fr (ne_of_gt (hZ a ha)), invPerspMap_perspMap fr (ne_of_gt (hZ b hb))] at this
    have hsub : (P.vertices.image (perspMap fr)).erase (perspMap fr x) =
        (P.vertices.erase x).image (perspMap fr) := by
      ext w; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hyV, rfl⟩; exact ⟨y, ⟨fun e => hne (by rw [e]), hyV⟩, rfl⟩
      · rintro ⟨y, ⟨hne, hyV⟩, rfl⟩; exact ⟨fun e => hne (hinj hyV hxV e), y, hyV, rfl⟩
    rw [hsub] at hu_in
    have hW_img : ∀ v ∈ (P.vertices.erase x).image (perspMap fr), 0 < 1 - v 2 := by
      intro v hv; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      rw [perspMap_coord2]; exact inv_pos.mpr (hZ_er y hy)
    have ⟨_, hinv⟩ := invPerspMap_mem_convexHull fr hW_img hu_in
    rw [invPerspMap_perspMap fr (ne_of_gt (hZ x hxV))] at hinv
    have himg_eq : ((P.vertices.erase x).image (perspMap fr)).image (invPerspMap fr) = P.vertices.erase x := by
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [invPerspMap_perspMap fr (ne_of_gt (hZ_er z hz))]
      · intro hy; exact ⟨perspMap fr y, ⟨y, hy, rfl⟩, invPerspMap_perspMap fr (ne_of_gt (hZ_er y hy))⟩
    rw [himg_eq] at hinv
    exact P.vertices_extreme x hxV hinv
  full_dimensional := by
    obtain ⟨y₀, hy₀⟩ := P.full_dimensional
    have ⟨hZy₀, hy₀_mem⟩ := perspMap_mem_convexHull fr hZ (interior_subset hy₀)
    have hopenW : IsOpen {u : Point3 | 0 < 1 - u 2} :=
      isOpen_lt continuous_const (continuous_const.sub (EuclideanSpace.proj 2).continuous)
    have hopen_pre : IsOpen ({u : Point3 | 0 < 1 - u 2} ∩ invPerspMap fr ⁻¹' interior (convexHull ℝ (P.vertices : Set Point3))) :=
      (invPerspMap_continuousOn fr).isOpen_inter_preimage hopenW isOpen_interior
    refine ⟨perspMap fr y₀, mem_interior.mpr ⟨_, ?_, hopen_pre, ?_⟩⟩
    · intro u hu
      have hWu : 0 < 1 - u 2 := hu.1
      have hinv_mem : invPerspMap fr u ∈ convexHull ℝ (P.vertices : Set Point3) := interior_subset hu.2
      have hpm := (perspMap_mem_convexHull fr hZ hinv_mem).2
      rwa [perspMap_invPerspMap fr (ne_of_gt hWu)] at hpm
    · refine ⟨?_, ?_⟩
      · change 0 < 1 - perspMap fr y₀ 2; rw [perspMap_coord2]; exact inv_pos.mpr hZy₀
      · change invPerspMap fr (perspMap fr y₀) ∈ interior (convexHull ℝ (P.vertices : Set Point3))
        rwa [invPerspMap_perspMap fr (ne_of_gt hZy₀)]

/-- Inverse perspective image of a 3D convex polyhedron lying strictly in `{u 2 < 1}`. -/
private noncomputable def invPerspPolyhedron (fr : PerspFrame) (Q : ConvexPolyhedron)
    (hW : ∀ u ∈ Q.vertices, 0 < 1 - u 2) : ConvexPolyhedron where
  vertices := Q.vertices.image (invPerspMap fr)
  vertices_extreme := by
    intro x hx hx_in
    obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp hx
    have hW_er : ∀ v ∈ Q.vertices.erase u, 0 < 1 - v 2 := fun v hv => hW v (Finset.mem_of_mem_erase hv)
    have hinj : Set.InjOn (invPerspMap fr) (Q.vertices : Set Point3) := fun a ha b hb hab => by
      have := congrArg (perspMap fr) hab
      rwa [perspMap_invPerspMap fr (ne_of_gt (hW a ha)), perspMap_invPerspMap fr (ne_of_gt (hW b hb))] at this
    have hsub : (Q.vertices.image (invPerspMap fr)).erase (invPerspMap fr u) =
        (Q.vertices.erase u).image (invPerspMap fr) := by
      ext w; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, v, hvV, rfl⟩; exact ⟨v, ⟨fun e => hne (by rw [e]), hvV⟩, rfl⟩
      · rintro ⟨v, ⟨hne, hvV⟩, rfl⟩; exact ⟨fun e => hne (hinj hvV huV e), v, hvV, rfl⟩
    rw [hsub] at hx_in
    have hZ_img : ∀ y ∈ (Q.vertices.erase u).image (invPerspMap fr), 0 < inner ℝ fr.r2 (y - fr.p0) := by
      intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [invPerspMap_Z]; exact inv_pos.mpr (hW_er v hv)
    have ⟨_, hpm⟩ := perspMap_mem_convexHull fr hZ_img hx_in
    rw [perspMap_invPerspMap fr (ne_of_gt (hW u huV))] at hpm
    have himg_eq : ((Q.vertices.erase u).image (invPerspMap fr)).image (perspMap fr) = Q.vertices.erase u := by
      ext v; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [perspMap_invPerspMap fr (ne_of_gt (hW_er w hw))]
      · intro hv; exact ⟨invPerspMap fr v, ⟨v, hv, rfl⟩, perspMap_invPerspMap fr (ne_of_gt (hW_er v hv))⟩
    rw [himg_eq] at hpm
    exact Q.vertices_extreme u huV hpm
  full_dimensional := by
    obtain ⟨u₀, hu₀⟩ := Q.full_dimensional
    have ⟨hWu₀, hu₀_mem⟩ := invPerspMap_mem_convexHull fr hW (interior_subset hu₀)
    have hopenZ : IsOpen {x : Point3 | 0 < inner ℝ fr.r2 (x - fr.p0)} :=
      isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
    have hopen_pre : IsOpen ({x : Point3 | 0 < inner ℝ fr.r2 (x - fr.p0)} ∩
        perspMap fr ⁻¹' interior (convexHull ℝ (Q.vertices : Set Point3))) :=
      (perspMap_continuousOn fr).isOpen_inter_preimage hopenZ isOpen_interior
    refine ⟨invPerspMap fr u₀, mem_interior.mpr ⟨_, ?_, hopen_pre, ?_⟩⟩
    · intro x hx
      have hZx : 0 < inner ℝ fr.r2 (x - fr.p0) := hx.1
      have hpm_mem : perspMap fr x ∈ convexHull ℝ (Q.vertices : Set Point3) := interior_subset hx.2
      have hinv := (invPerspMap_mem_convexHull fr hW hpm_mem).2
      rwa [invPerspMap_perspMap fr (ne_of_gt hZx)] at hinv
    · refine ⟨?_, ?_⟩
      · change 0 < inner ℝ fr.r2 (invPerspMap fr u₀ - fr.p0); rw [invPerspMap_Z]; exact inv_pos.mpr hWu₀
      · change perspMap fr (invPerspMap fr u₀) ∈ interior (convexHull ℝ (Q.vertices : Set Point3))
        rwa [perspMap_invPerspMap fr (ne_of_gt hWu₀)]

private lemma perspMap_preserves_not_collinear (fr : PerspFrame) {a b c : Point3}
    (ha : 0 < inner ℝ fr.r2 (a - fr.p0)) (hb : 0 < inner ℝ fr.r2 (b - fr.p0))
    (hc : 0 < inner ℝ fr.r2 (c - fr.p0))
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Point3)) :
    ¬ Collinear ℝ ({perspMap fr a, perspMap fr b, perspMap fr c} : Set Point3) := by
  intro hcol
  -- Pick a nonzero vector w' orthogonal to persp b - persp a and persp c - persp a
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, dir, hdir⟩ := hcol
  obtain ⟨ra, hra⟩ := hdir (perspMap fr a) (by simp)
  obtain ⟨rb, hrb⟩ := hdir (perspMap fr b) (by simp)
  obtain ⟨rc, hrc⟩ := hdir (perspMap fr c) (by simp)
  have hba : perspMap fr b - perspMap fr a = (rb - ra) • dir := by
    rw [hrb, hra, vadd_eq_add, vadd_eq_add, sub_smul]; abel
  have hca : perspMap fr c - perspMap fr a = (rc - ra) • dir := by
    rw [hrc, hra, vadd_eq_add, vadd_eq_add, sub_smul]; abel
  -- If ra = rb or ra = rc then two of a,b,c are equal, contradiction
  have ⟨hne_ab, hne_ac, hne_bc⟩ := ne_of_not_collinear_triple hnc
  have hdir0 : dir ≠ 0 := by
    intro hz; rw [hz, smul_zero, sub_eq_zero] at hba
    have := congrArg (invPerspMap fr) hba
    rw [invPerspMap_perspMap fr (ne_of_gt hb), invPerspMap_perspMap fr (ne_of_gt ha)] at this
    exact hne_ab this.symm
  have hra_ne_rb : rb - ra ≠ 0 := fun e => by
    rw [e, zero_smul, sub_eq_zero] at hba
    have := congrArg (invPerspMap fr) hba
    rw [invPerspMap_perspMap fr (ne_of_gt hb), invPerspMap_perspMap fr (ne_of_gt ha)] at this
    exact hne_ab this.symm
  -- Express (b - p0) / Z_b, (a - p0) / Z_a, (c - p0) / Z_c: their differences are collinear in ℝ³!
  -- Specifically, perspMap fr x = (X/Z, Y/Z, 1 - 1/Z), so multiplying by Z gives affine combination:
  -- Let t := (rc - ra) / (rb - ra). Then persp c - persp a = t • (persp b - persp a).
  let t := (rc - ra) / (rb - ra)
  have haff : perspMap fr c = (1 - t) • perspMap fr a + t • perspMap fr b := by
    have ht : rc - ra = t * (rb - ra) := (div_mul_cancel₀ _ hra_ne_rb).symm
    have h1 : perspMap fr c - perspMap fr a = t • (perspMap fr b - perspMap fr a) := by
      rw [hca, hba, ht, mul_smul]
    calc perspMap fr c = perspMap fr a + (perspMap fr c - perspMap fr a) := by abel
      _ = perspMap fr a + t • (perspMap fr b - perspMap fr a) := by rw [h1]
      _ = (1 - t) • perspMap fr a + t • perspMap fr b := by rw [smul_sub, sub_smul, one_smul]; abel
  -- Check coordinate 2: 1/Zc = (1 - t)/Za + t/Zb
  let Za := inner ℝ fr.r2 (a - fr.p0)
  let Zb := inner ℝ fr.r2 (b - fr.p0)
  let Zc := inner ℝ fr.r2 (c - fr.p0)
  have h2 : 1 / Zc = (1 - t) / Za + t / Zb := by
    have e2 := congrArg (fun u : Point3 => 1 - u 2) haff
    have eL : 1 - perspMap fr c 2 = 1 / Zc := by rw [perspMap_coord2]; exact one_div _ |>.symm
    have eR : 1 - ((1 - t) • perspMap fr a + t • perspMap fr b) 2 =
        (1 - t) * (1 - perspMap fr a 2) + t * (1 - perspMap fr b 2) := by
      change 1 - ((1 - t) * perspMap fr a 2 + t * perspMap fr b 2) = _; ring
    rw [eL, eR, perspMap_coord2, perspMap_coord2] at e2
    convert e2 using 1; ring
  -- Hence c = ((1 - t) * Zc / Za) • a + (t * Zc / Zb) • b with weights summing to 1!
  let s := t * Zc / Zb
  have h1ms : 1 - s = (1 - t) * Zc / Za := by
    have hZcn : Zc ≠ 0 := ne_of_gt hc
    have hZan : Za ≠ 0 := ne_of_gt ha
    have hZbn : Zb ≠ 0 := ne_of_gt hb
    have hm := congrArg (· * Zc) h2
    dsimp [s]; field_simp [hZcn, hZan, hZbn] at hm ⊢; linarith
  have hc_comb : c = (1 - s) • a + s • b := by
    have hZcn : Zc ≠ 0 := ne_of_gt hc
    have hZan : Za ≠ 0 := ne_of_gt ha
    have hZbn : Zb ≠ 0 := ne_of_gt hb
    have hsub : c - fr.p0 = (1 - s) • (a - fr.p0) + s • (b - fr.p0) := by
      have h0 : inner ℝ fr.r0 (c - fr.p0) = (1 - s) * inner ℝ fr.r0 (a - fr.p0) + s * inner ℝ fr.r0 (b - fr.p0) := by
        have e0 := congrArg (fun u : Point3 => u 0) haff
        change perspMap fr c 0 = (1 - t) * perspMap fr a 0 + t * perspMap fr b 0 at e0
        simp only [perspMap_0] at e0
        rw [h1ms]; dsimp [s, Za, Zb, Zc] at e0 ⊢
        field_simp [hZcn, hZan, hZbn] at e0 ⊢; linarith
      have h1 : inner ℝ fr.r1 (c - fr.p0) = (1 - s) * inner ℝ fr.r1 (a - fr.p0) + s * inner ℝ fr.r1 (b - fr.p0) := by
        have e1 := congrArg (fun u : Point3 => u 1) haff
        change perspMap fr c 1 = (1 - t) * perspMap fr a 1 + t * perspMap fr b 1 at e1
        simp only [perspMap_1] at e1
        rw [h1ms]; dsimp [s, Za, Zb, Zc] at e1 ⊢
        field_simp [hZcn, hZan, hZbn] at e1 ⊢; linarith
      have h2' : inner ℝ fr.r2 (c - fr.p0) = (1 - s) * inner ℝ fr.r2 (a - fr.p0) + s * inner ℝ fr.r2 (b - fr.p0) := by
        rw [h1ms]; dsimp [s, Za, Zb, Zc] at h2 ⊢; field_simp [hZcn, hZan, hZbn] at h2 ⊢; linarith
      rw [fr.basis_expand (c - fr.p0), fr.basis_expand (a - fr.p0), fr.basis_expand (b - fr.p0), h0, h1, h2']
      simp only [smul_add, add_smul, smul_smul]; abel
    calc c = fr.p0 + (c - fr.p0) := by abel
      _ = ((1 - s) + s) • fr.p0 + ((1 - s) • (a - fr.p0) + s • (b - fr.p0)) := by rw [sub_add_cancel, one_smul, hsub]
      _ = (1 - s) • a + s • b := by simp only [add_smul, smul_sub]; abel
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  rintro x (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨s, by rw [hc_comb, vadd_eq_add, smul_sub, sub_smul, one_smul]; abel⟩

private lemma invPerspMap_preserves_not_collinear (fr : PerspFrame) {a b c : Point3}
    (ha : 0 < 1 - a 2) (hb : 0 < 1 - b 2) (hc : 0 < 1 - c 2)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Point3)) :
    ¬ Collinear ℝ ({invPerspMap fr a, invPerspMap fr b, invPerspMap fr c} : Set Point3) := by
  intro hcol
  -- Express (invPersp c - invPersp a) = s • (invPersp b - invPersp a)
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, dir, hdir⟩ := hcol
  obtain ⟨ra, hra⟩ := hdir (invPerspMap fr a) (by simp)
  obtain ⟨rb, hrb⟩ := hdir (invPerspMap fr b) (by simp)
  obtain ⟨rc, hrc⟩ := hdir (invPerspMap fr c) (by simp)
  have hba : invPerspMap fr b - invPerspMap fr a = (rb - ra) • dir := by
    rw [hrb, hra, vadd_eq_add, vadd_eq_add, sub_smul]; abel
  have hca : invPerspMap fr c - invPerspMap fr a = (rc - ra) • dir := by
    rw [hrc, hra, vadd_eq_add, vadd_eq_add, sub_smul]; abel
  have ⟨hne_ab, _, _⟩ := ne_of_not_collinear_triple hnc
  have hra_ne_rb : rb - ra ≠ 0 := fun e => by
    rw [e, zero_smul, sub_eq_zero] at hba
    have := congrArg (perspMap fr) hba
    rw [perspMap_invPerspMap fr (ne_of_gt hb), perspMap_invPerspMap fr (ne_of_gt ha)] at this
    exact hne_ab this.symm
  let s := (rc - ra) / (rb - ra)
  have hc_aff : invPerspMap fr c = (1 - s) • invPerspMap fr a + s • invPerspMap fr b := by
    have hs : rc - ra = s * (rb - ra) := (div_mul_cancel₀ _ hra_ne_rb).symm
    have h1 : invPerspMap fr c - invPerspMap fr a = s • (invPerspMap fr b - invPerspMap fr a) := by
      rw [hca, hba, hs, mul_smul]
    calc invPerspMap fr c = invPerspMap fr a + (invPerspMap fr c - invPerspMap fr a) := by abel
      _ = invPerspMap fr a + s • (invPerspMap fr b - invPerspMap fr a) := by rw [h1]
      _ = (1 - s) • invPerspMap fr a + s • invPerspMap fr b := by rw [smul_sub, sub_smul, one_smul]; abel
  have hsub : invPerspMap fr c - fr.p0 = (1 - s) • (invPerspMap fr a - fr.p0) + s • (invPerspMap fr b - fr.p0) := by
    rw [hc_aff]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hWa : 1 - a 2 ≠ 0 := ne_of_gt ha
  have hWb : 1 - b 2 ≠ 0 := ne_of_gt hb
  have hWc : 1 - c 2 ≠ 0 := ne_of_gt hc
  have hZ := congrArg (inner ℝ fr.r2) hsub
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    invPerspMap_Z, invPerspMap_Z, invPerspMap_Z] at hZ
  let t := s * (1 - c 2) / (1 - b 2)
  have h1mt : 1 - t = (1 - s) * (1 - c 2) / (1 - a 2) := by
    dsimp [t]; field_simp [hWa, hWb, hWc] at hZ ⊢; linarith
  have hcoord : ∀ k : Fin 3, c k = (1 - t) * a k + t * b k := by
    intro k
    fin_cases k
    · have hX := congrArg (inner ℝ fr.r0) hsub
      have hXeq : ∀ u : Point3, inner ℝ fr.r0 (invPerspMap fr u - fr.p0) = u 0 / (1 - u 2) := fun u => by
        have hd : invPerspMap fr u - fr.p0 =
            (u 0 / (1 - u 2)) • fr.e0 + (u 1 / (1 - u 2)) • fr.e1 + (1 / (1 - u 2)) • fr.e2 := by
          dsimp [invPerspMap]; abel
        rw [hd]; simp only [inner_add_right, real_inner_smul_right, fr.inner_r0_e0, fr.inner_r0_e1, fr.inner_r0_e2]; ring
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hXeq, hXeq, hXeq] at hX
      rw [h1mt]; dsimp [t]; field_simp [hWa, hWb, hWc] at hX ⊢; linarith
    · have hY := congrArg (inner ℝ fr.r1) hsub
      have hYeq : ∀ u : Point3, inner ℝ fr.r1 (invPerspMap fr u - fr.p0) = u 1 / (1 - u 2) := fun u => by
        have hd : invPerspMap fr u - fr.p0 =
            (u 0 / (1 - u 2)) • fr.e0 + (u 1 / (1 - u 2)) • fr.e1 + (1 / (1 - u 2)) • fr.e2 := by
          dsimp [invPerspMap]; abel
        rw [hd]; simp only [inner_add_right, real_inner_smul_right, fr.inner_r1_e0, fr.inner_r1_e1, fr.inner_r1_e2]; ring
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hYeq, hYeq, hYeq] at hY
      rw [h1mt]; dsimp [t]; field_simp [hWa, hWb, hWc] at hY ⊢; linarith
    · change c 2 = (1 - t) * a 2 + t * b 2
      have h1mc : 1 - c 2 = (1 - t) * (1 - a 2) + t * (1 - b 2) := by
        rw [h1mt]; dsimp [t]; field_simp [hWa, hWb, hWc]; ring
      have hlin : (1 - t) * (1 - a 2) + t * (1 - b 2) = 1 - ((1 - t) * a 2 + t * b 2) := by ring
      linarith
  have hc_eq : c = (1 - t) • a + t • b := by ext k; exact hcoord k
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  rintro x (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t, by rw [hc_eq, vadd_eq_add, smul_sub, sub_smul, one_smul]; abel⟩

private lemma facets_perspPolyhedron (fr : PerspFrame) (P : ConvexPolyhedron)
    (hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0)) :
    facets (perspPolyhedron fr P hZ) = (facets P).image (fun F => F.image (perspMap fr)) := by
  have hinj : Set.InjOn (perspMap fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
    have := congrArg (invPerspMap fr) hab
    rwa [invPerspMap_perspMap fr (ne_of_gt (hZ a ha)), invPerspMap_perspMap fr (ne_of_gt (hZ b hb))] at this
  have hPV : (perspPolyhedron fr P hZ).vertices = P.vertices.image (perspMap fr) := rfl
  ext G
  rw [mem_facets_iff, Finset.mem_image]
  constructor
  · rintro ⟨hGsub, v', hv', c', hle', hEq', hcard3', hnc'⟩
    rw [hPV] at hGsub hle' hEq'
    let v := v' 0 • fr.r0 + v' 1 • fr.r1 + (v' 2 - c') • fr.r2
    let c := inner ℝ v fr.p0 + v' 2
    let F := P.vertices.filter (fun x => inner ℝ v x = c)
    have hpull : ∀ x ∈ P.vertices,
        inner ℝ v' (perspMap fr x) - c' = (inner ℝ fr.r2 (x - fr.p0))⁻¹ * (inner ℝ v x - c) := by
      intro x hx
      have hW : 1 - perspMap fr x 2 ≠ 0 := by rw [perspMap_coord2]; exact inv_ne_zero (ne_of_gt (hZ x hx))
      have h := invPerspMap_hyperplane fr v' c' (perspMap fr x) hW
      rw [invPerspMap_perspMap fr (ne_of_gt (hZ x hx)), perspMap_coord2] at h
      exact h
    have hle : ∀ x ∈ P.vertices, inner ℝ v x ≤ c := by
      intro x hx
      have h1 : inner ℝ v' (perspMap fr x) - c' ≤ 0 := sub_nonpos.mpr (hle' _ (Finset.mem_image_of_mem _ hx))
      rw [hpull x hx] at h1
      have hpos : 0 < (inner ℝ fr.r2 (x - fr.p0))⁻¹ := inv_pos.mpr (hZ x hx)
      have h2 : inner ℝ v x - c ≤ 0 := nonpos_of_mul_nonpos_right h1 hpos
      linarith
    have hG_eq : G = F.image (perspMap fr) := by
      rw [hEq']; ext u; simp only [Finset.mem_filter, Finset.mem_image, F]
      constructor
      · rintro ⟨⟨x, hxV, rfl⟩, heq⟩
        have h0 := hpull x hxV
        rw [heq, sub_self] at h0
        have hpos : (inner ℝ fr.r2 (x - fr.p0))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hZ x hxV))
        have hvx : inner ℝ v x - c = 0 := (mul_eq_zero.mp h0.symm).resolve_left hpos
        exact ⟨x, ⟨hxV, sub_eq_zero.mp hvx⟩, rfl⟩
      · rintro ⟨x, ⟨hxV, hvx⟩, rfl⟩
        refine ⟨⟨x, hxV, rfl⟩, ?_⟩
        have h0 := hpull x hxV
        rw [hvx, sub_self, mul_zero] at h0
        exact sub_eq_zero.mp h0
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hnc3'⟩ := exists_triple_not_collinear hnc'
    rw [hG_eq] at hu₁ hu₂ hu₃
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
    obtain ⟨x₃, hx₃, rfl⟩ := Finset.mem_image.mp hu₃
    have hx₁V : x₁ ∈ P.vertices := (Finset.mem_filter.mp hx₁).1
    have hx₂V : x₂ ∈ P.vertices := (Finset.mem_filter.mp hx₂).1
    have hx₃V : x₃ ∈ P.vertices := (Finset.mem_filter.mp hx₃).1
    have hnc3 : ¬ Collinear ℝ ({x₁, x₂, x₃} : Set Point3) := by
      intro hcol
      have hW1 : 0 < 1 - perspMap fr x₁ 2 := by rw [perspMap_coord2]; exact inv_pos.mpr (hZ x₁ hx₁V)
      have hW2 : 0 < 1 - perspMap fr x₂ 2 := by rw [perspMap_coord2]; exact inv_pos.mpr (hZ x₂ hx₂V)
      have hW3 : 0 < 1 - perspMap fr x₃ 2 := by rw [perspMap_coord2]; exact inv_pos.mpr (hZ x₃ hx₃V)
      have hinv := invPerspMap_preserves_not_collinear fr hW1 hW2 hW3 hnc3'
      rw [invPerspMap_perspMap fr (ne_of_gt (hZ x₁ hx₁V)),
          invPerspMap_perspMap fr (ne_of_gt (hZ x₂ hx₂V)),
          invPerspMap_perspMap fr (ne_of_gt (hZ x₃ hx₃V))] at hinv
      exact hinv hcol
    have hncF : ¬ Collinear ℝ (F : Set Point3) := fun hcol => hnc3 (hcol.subset (by
      rintro w (rfl | rfl | rfl)
      · exact Finset.mem_coe.mpr hx₁
      · exact Finset.mem_coe.mpr hx₂
      · exact Finset.mem_coe.mpr hx₃))
    have hcard3 : 3 ≤ F.card := by
      have hcard_eq : G.card = F.card := by
        rw [hG_eq]; exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))
      omega
    have hv_ne : v ≠ 0 := by
      intro hv0
      -- Since G is a facet of P̃, some vertex of P̃ is strictly below c'
      have ⟨u_out, hu_out, hlt_out⟩ : ∃ u ∈ P.vertices.image (perspMap fr), inner ℝ v' u < c' := by
        by_contra hall; push Not at hall
        have hall_eq : G = P.vertices.image (perspMap fr) := by
          rw [hEq']; ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hu; exact le_antisymm (hle' u hu) (hall u hu)
        obtain ⟨y₀, hy₀⟩ := (perspPolyhedron fr P hZ).full_dimensional
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
        let y1 := y₀ + ((r / 2) / ‖v'‖) • v'
        have hy1_in : y1 ∈ convexHull ℝ ((perspPolyhedron fr P hZ).vertices : Set Point3) := by
          apply interior_subset; apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y1 - y₀ = ((r / 2) / ‖v'‖) • v' := by dsimp [y1]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv')]
          linarith
        have hval_const : ∀ z ∈ convexHull ℝ ((P.vertices.image (perspMap fr) : Finset Point3) : Set Point3),
            inner ℝ v' z = c' := by
          intro z hz; obtain ⟨w, _, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hz
          rw [inner_sum]
          calc ∑ u ∈ P.vertices.image (perspMap fr), inner ℝ v' (w u • u)
              = ∑ u ∈ P.vertices.image (perspMap fr), w u * c' := Finset.sum_congr rfl fun u hu => by
                rw [real_inner_smul_right, le_antisymm (hle' u hu) (hall u hu)]
            _ = c' := by rw [← Finset.sum_mul, hw1, one_mul]
        have h0 := hval_const y₀ (interior_subset hy₀)
        have h1 := hval_const y1 hy1_in
        dsimp [y1] at h1
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h0] at h1
        have hpos : 0 < (r / 2) / ‖v'‖ * ‖v'‖ ^ 2 :=
          mul_pos (div_pos (by linarith) (norm_pos_iff.mpr hv')) (sq_pos_of_pos (norm_pos_iff.mpr hv'))
        linarith
      obtain ⟨x_out, hx_out, rfl⟩ := Finset.mem_image.mp hu_out
      have h1 := hpull x_out hx_out
      have h2 := hpull x₁ hx₁V
      have hx1_eq : inner ℝ v x₁ = c := (Finset.mem_filter.mp hx₁).2
      rw [hv0, inner_zero_left] at hx1_eq
      rw [hv0, inner_zero_left, ← hx1_eq, sub_self, mul_zero] at h1
      linarith
    exact ⟨F, (mem_facets_iff P F).mpr ⟨Finset.filter_subset _ _, v, hv_ne, c, hle, rfl, hcard3, hncF⟩, hG_eq.symm⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨hFsub, v, hv, c, hle, hEq, hcard3, hnc⟩ := (mem_facets_iff P F).mp hF
    let α := inner ℝ v fr.e0
    let β := inner ℝ v fr.e1
    let γ := inner ℝ v fr.e2
    let d := c - inner ℝ v fr.p0
    let v' := mk3 α β d
    let c' := d - γ
    have hpull : ∀ x ∈ P.vertices,
        inner ℝ v x - c = inner ℝ fr.r2 (x - fr.p0) * (inner ℝ v' (perspMap fr x) - c') :=
      fun x hx => perspMap_hyperplane fr v c x (ne_of_gt (hZ x hx))
    have hle' : ∀ u ∈ (perspPolyhedron fr P hZ).vertices, inner ℝ v' u ≤ c' := by
      intro u hu; rw [hPV] at hu; obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hu
      have h1 : inner ℝ v x - c ≤ 0 := sub_nonpos.mpr (hle x hxV)
      rw [hpull x hxV] at h1
      have h2 : inner ℝ v' (perspMap fr x) - c' ≤ 0 := nonpos_of_mul_nonpos_right h1 (hZ x hxV)
      linarith
    have hEq' : F.image (perspMap fr) = (perspPolyhedron fr P hZ).vertices.filter (fun u => inner ℝ v' u = c') := by
      rw [hPV]; ext u; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨x, hxF, rfl⟩
        have hxV : x ∈ P.vertices := hFsub hxF
        have hvx : inner ℝ v x = c := by rw [hEq] at hxF; exact (Finset.mem_filter.mp hxF).2
        refine ⟨⟨x, hxV, rfl⟩, ?_⟩
        have h1 := hpull x hxV; rw [hvx, sub_self] at h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt (hZ x hxV)))
      · rintro ⟨⟨x, hxV, rfl⟩, heq⟩
        have h1 := hpull x hxV; rw [heq, sub_self, mul_zero] at h1
        exact ⟨x, by rw [hEq]; exact Finset.mem_filter.mpr ⟨hxV, sub_eq_zero.mp h1⟩, rfl⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hnc3⟩ := exists_triple_not_collinear hnc
    have hnc3' := perspMap_preserves_not_collinear fr (hZ x₁ (hFsub hx₁)) (hZ x₂ (hFsub hx₂)) (hZ x₃ (hFsub hx₃)) hnc3
    have hnc' : ¬ Collinear ℝ ((F.image (perspMap fr) : Finset Point3) : Set Point3) := fun hcol =>
      hnc3' (hcol.subset (by rintro w (rfl | rfl | rfl) <;> exact Finset.mem_image_of_mem _ (by assumption)))
    have hcard3' : 3 ≤ (F.image (perspMap fr)).card := by
      rw [Finset.card_image_of_injOn (hinj.mono hFsub)]; exact hcard3
    have hv' : v' ≠ 0 := by
      intro hv0
      obtain ⟨x_out, hx_out, hlt_out⟩ : ∃ x ∈ P.vertices, inner ℝ v x < c := by
        by_contra hall; push Not at hall
        obtain ⟨y₀, hy₀⟩ := P.full_dimensional
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
        let y1 := y₀ + ((r / 2) / ‖v‖) • v
        have hy1_in : y1 ∈ convexHull ℝ (P.vertices : Set Point3) := by
          apply interior_subset; apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y1 - y₀ = ((r / 2) / ‖v‖) • v := by dsimp [y1]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
          linarith
        have hconst : ∀ z ∈ convexHull ℝ (P.vertices : Set Point3), inner ℝ v z = c := by
          intro z hz; obtain ⟨w, _, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hz
          rw [inner_sum]
          calc ∑ x ∈ P.vertices, inner ℝ v (w x • x)
              = ∑ x ∈ P.vertices, w x * c := Finset.sum_congr rfl fun x hx => by
                rw [real_inner_smul_right, le_antisymm (hle x hx) (hall x hx)]
            _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
        have h0 := hconst y₀ (interior_subset hy₀)
        have h1 := hconst y1 hy1_in
        dsimp [y1] at h1
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h0] at h1
        have hpos : 0 < (r / 2) / ‖v‖ * ‖v‖ ^ 2 :=
          mul_pos (div_pos (by linarith) (norm_pos_iff.mpr hv)) (sq_pos_of_pos (norm_pos_iff.mpr hv))
        linarith
      have h1 := hpull x_out hx_out
      have h2 := hpull x₁ (hFsub hx₁)
      have hx1_eq : inner ℝ v x₁ = c := by rw [hEq] at hx₁; exact (Finset.mem_filter.mp hx₁).2
      rw [hx1_eq, sub_self, hv0, inner_zero_left] at h2
      have hc0 : c' = 0 := by
        have := (mul_eq_zero.mp h2.symm).resolve_left (ne_of_gt (hZ x₁ (hFsub hx₁)))
        linarith
      rw [hv0, inner_zero_left, hc0, sub_self, mul_zero] at h1
      linarith
    exact ⟨Finset.image_subset_image hFsub, v', hv', c', hle', hEq', hcard3', hnc'⟩

private lemma facets_invPerspPolyhedron (fr : PerspFrame) (Q : ConvexPolyhedron)
    (hW : ∀ u ∈ Q.vertices, 0 < 1 - u 2) :
    facets (invPerspPolyhedron fr Q hW) = (facets Q).image (fun F => F.image (invPerspMap fr)) := by
  let P := invPerspPolyhedron fr Q hW
  have hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0) := by
    intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [invPerspMap_Z]; exact inv_pos.mpr (hW u hu)
  have hPQ : perspPolyhedron fr P hZ = Q := by
    cases Q with
    | mk verts ext fd =>
      have hV : (perspPolyhedron fr P hZ).vertices = verts := by
        change (verts.image (invPerspMap fr)).image (perspMap fr) = verts
        ext u; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [perspMap_invPerspMap fr (ne_of_gt (hW v hv))]
        · intro hu; exact ⟨invPerspMap fr u, ⟨u, hu, rfl⟩, perspMap_invPerspMap fr (ne_of_gt (hW u hu))⟩
      cases h1 : perspPolyhedron fr P hZ with
      | mk verts' ext' fd' =>
        simp only [h1] at hV; subst hV; rfl
  have hfac := facets_perspPolyhedron fr P hZ
  rw [hPQ] at hfac
  -- Now apply (fun G => G.image (invPerspMap fr)) to both sides!
  have hinv_img : ∀ F ∈ facets P, (F.image (perspMap fr)).image (invPerspMap fr) = F := by
    intro F hF
    have hFsub : F ⊆ P.vertices := ((mem_facets_iff P F).mp hF).1
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [invPerspMap_perspMap fr (ne_of_gt (hZ y (hFsub hy)))]
    · intro hx; exact ⟨perspMap fr x, ⟨x, hx, rfl⟩, invPerspMap_perspMap fr (ne_of_gt (hZ x (hFsub hx)))⟩
  rw [hfac, Finset.image_image]
  ext F; simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · intro hF; exact ⟨F, hF, hinv_img F hF⟩
  · rintro ⟨G, hG, rfl⟩; rw [hinv_img G hG]; exact hG

private lemma isEdge_perspPolyhedron (fr : PerspFrame) (P : ConvexPolyhedron)
    (hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0))
    {x y : Point3} (hx : x ∈ P.vertices) (hy : y ∈ P.vertices) :
    IsEdge (perspPolyhedron fr P hZ) (perspMap fr x) (perspMap fr y) ↔ IsEdge P x y := by
  have hinj : Set.InjOn (perspMap fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
    have := congrArg (invPerspMap fr) hab
    rwa [invPerspMap_perspMap fr (ne_of_gt (hZ a ha)), invPerspMap_perspMap fr (ne_of_gt (hZ b hb))] at this
  have hPV : (perspPolyhedron fr P hZ).vertices = P.vertices.image (perspMap fr) := rfl
  rw [isEdge_iff_facets_inter (perspPolyhedron fr P hZ), isEdge_iff_facets_inter P]
  constructor
  · rintro ⟨_, _, hne, F', G', hF'Is, hG'Is, hFG', hinter'⟩
    have hF' : F' ∈ facets (perspPolyhedron fr P hZ) := (mem_facets_iff _ _).mpr hF'Is
    have hG' : G' ∈ facets (perspPolyhedron fr P hZ) := (mem_facets_iff _ _).mpr hG'Is
    rw [facets_perspPolyhedron fr P hZ] at hF' hG'
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG'
    refine ⟨hx, hy, fun e => hne (by rw [e]), F, G, (mem_facets_iff P F).mp hF,
      (mem_facets_iff P G).mp hG, fun e => hFG' (by rw [e]), ?_⟩
    have hFsub : F ⊆ P.vertices := ((mem_facets_iff P F).mp hF).1
    have hGsub : G ⊆ P.vertices := ((mem_facets_iff P G).mp hG).1
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzF, hzG⟩
      have hmz : perspMap fr z ∈ F.image (perspMap fr) ∩ G.image (perspMap fr) :=
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hzF, Finset.mem_image_of_mem _ hzG⟩
      rw [hinter'] at hmz; simp only [Finset.mem_insert, Finset.mem_singleton] at hmz
      rcases hmz with h1 | h2
      · exact Or.inl (hinj (hFsub hzF) hx h1)
      · exact Or.inr (hinj (hFsub hzF) hy h2)
    · rintro (rfl | rfl)
      · have hmx : perspMap fr z ∈ F.image (perspMap fr) ∩ G.image (perspMap fr) := by
          rw [hinter']; simp
        obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hmx
        obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm1
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hm2
        exact ⟨hinj (hFsub ha) hx hae ▸ ha, hinj (hGsub hb) hx hbe ▸ hb⟩
      · have hmy : perspMap fr z ∈ F.image (perspMap fr) ∩ G.image (perspMap fr) := by
          rw [hinter']; simp
        obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hmy
        obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm1
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hm2
        exact ⟨hinj (hFsub ha) hy hae ▸ ha, hinj (hGsub hb) hy hbe ▸ hb⟩
  · rintro ⟨_, _, hne, F, G, hFIs, hGIs, hFG, hinter⟩
    have hF : F ∈ facets P := (mem_facets_iff P F).mpr hFIs
    have hG : G ∈ facets P := (mem_facets_iff P G).mpr hGIs
    have hFsub : F ⊆ P.vertices := hFIs.1
    have hGsub : G ⊆ P.vertices := hGIs.1
    have hF' : F.image (perspMap fr) ∈ facets (perspPolyhedron fr P hZ) := by
      rw [facets_perspPolyhedron fr P hZ]; exact Finset.mem_image_of_mem _ hF
    have hG' : G.image (perspMap fr) ∈ facets (perspPolyhedron fr P hZ) := by
      rw [facets_perspPolyhedron fr P hZ]; exact Finset.mem_image_of_mem _ hG
    refine ⟨by rw [hPV]; exact Finset.mem_image_of_mem _ hx,
      by rw [hPV]; exact Finset.mem_image_of_mem _ hy,
      fun e => hne (hinj hx hy e), F.image (perspMap fr), G.image (perspMap fr),
      (mem_facets_iff _ _).mp hF', (mem_facets_iff _ _).mp hG', ?_, ?_⟩
    · intro heq; apply hFG; ext z
      constructor
      · intro hz
        have : perspMap fr z ∈ G.image (perspMap fr) := heq ▸ Finset.mem_image_of_mem _ hz
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp this
        exact hinj (hGsub hw) (hFsub hz) hwe ▸ hw
      · intro hz
        have : perspMap fr z ∈ F.image (perspMap fr) := heq.symm ▸ Finset.mem_image_of_mem _ hz
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp this
        exact hinj (hFsub hw) (hGsub hz) hwe ▸ hw
    · ext u; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        have hab : b = a := hinj (hGsub hb) (hFsub ha) hba
        have ha_in : a ∈ F ∩ G := Finset.mem_inter.mpr ⟨ha, hab ▸ hb⟩
        rw [hinter] at ha_in; simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · have hx_in : x ∈ F ∩ G := by rw [hinter]; simp
          exact ⟨⟨x, (Finset.mem_inter.mp hx_in).1, rfl⟩, ⟨x, (Finset.mem_inter.mp hx_in).2, rfl⟩⟩
        · have hy_in : y ∈ F ∩ G := by rw [hinter]; simp
          exact ⟨⟨y, (Finset.mem_inter.mp hy_in).1, rfl⟩, ⟨y, (Finset.mem_inter.mp hy_in).2, rfl⟩⟩

private lemma isEdge_invPerspPolyhedron (fr : PerspFrame) (Q : ConvexPolyhedron)
    (hW : ∀ u ∈ Q.vertices, 0 < 1 - u 2)
    {u v : Point3} (hu : u ∈ Q.vertices) (hv : v ∈ Q.vertices) :
    IsEdge (invPerspPolyhedron fr Q hW) (invPerspMap fr u) (invPerspMap fr v) ↔ IsEdge Q u v := by
  let P := invPerspPolyhedron fr Q hW
  have hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0) := by
    intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [invPerspMap_Z]; exact inv_pos.mpr (hW w hw)
  have hPQ : perspPolyhedron fr P hZ = Q := by
    cases Q with
    | mk verts ext fd =>
      have hV : (perspPolyhedron fr P hZ).vertices = verts := by
        change (verts.image (invPerspMap fr)).image (perspMap fr) = verts
        ext w; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [perspMap_invPerspMap fr (ne_of_gt (hW z hz))]
        · intro hw; exact ⟨invPerspMap fr w, ⟨w, hw, rfl⟩, perspMap_invPerspMap fr (ne_of_gt (hW w hw))⟩
      cases h1 : perspPolyhedron fr P hZ with
      | mk verts' ext' fd' =>
        simp only [h1] at hV; subst hV; rfl
  have h := isEdge_perspPolyhedron fr P hZ (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
  rw [hPQ, perspMap_invPerspMap fr (ne_of_gt (hW u hu)), perspMap_invPerspMap fr (ne_of_gt (hW v hv))] at h
  exact h.symm

private lemma invPerspMap_isRat3 (fr : PerspFrame)
    (hp0 : IsRat3 fr.p0) (he0 : IsRat3 fr.e0) (he1 : IsRat3 fr.e1) (he2 : IsRat3 fr.e2)
    {u : Point3} (hu : IsRat3 u) : IsRat3 (invPerspMap fr u) := by
  have hw : IsRat (1 - u 2) := isRat_sub isRat_one (hu 2)
  exact isRat3_add (isRat3_add (isRat3_add hp0
    (isRat3_smul (isRat_div (hu 0) hw) he0))
    (isRat3_smul (isRat_div (hu 1) hw) he1))
    (isRat3_smul (isRat_div isRat_one hw) he2)

private lemma invPerspMap_joint_continuous_at (fr : PerspFrame) (u : Point3) (hW : 0 < 1 - u 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ p0' e0' e1' e2' u' : Point3,
      dist p0' fr.p0 < δ → dist e0' fr.e0 < δ → dist e1' fr.e1 < δ → dist e2' fr.e2 < δ →
      dist u' u < δ →
      0 < 1 - u' 2 ∧
      dist (p0' + (u' 0 / (1 - u' 2)) • e0' + (u' 1 / (1 - u' 2)) • e1' + (1 / (1 - u' 2)) • e2')
        (invPerspMap fr u) < η := by
  have hc : ∀ (j : Fin 5) (k : Fin 3), Continuous (fun p : Fin 5 → Point3 => p j k) :=
    fun j k => (EuclideanSpace.proj k).continuous.comp (continuous_apply j)
  let p0vec : Fin 5 → Point3 := ![fr.p0, fr.e0, fr.e1, fr.e2, u]
  have hw_cont : Continuous (fun p : Fin 5 → Point3 => 1 - p 4 2) := continuous_const.sub (hc 4 2)
  have hWne : (1 : ℝ) - p0vec 4 2 ≠ 0 := by simpa [p0vec] using ne_of_gt hW
  have hcoord_cont : ∀ k : Fin 3, ContinuousAt (fun p : Fin 5 → Point3 =>
      p 0 k + (p 4 0 / (1 - p 4 2)) * p 1 k + (p 4 1 / (1 - p 4 2)) * p 2 k +
        (1 / (1 - p 4 2)) * p 3 k) p0vec := by
    intro k
    exact (((hc 0 k).continuousAt.add (((hc 4 0).continuousAt.div hw_cont.continuousAt hWne).mul (hc 1 k).continuousAt)).add
      (((hc 4 1).continuousAt.div hw_cont.continuousAt hWne).mul (hc 2 k).continuousAt)).add
      ((continuousAt_const.div hw_cont.continuousAt hWne).mul (hc 3 k).continuousAt)
  obtain ⟨δw, hδw, hbw⟩ := Metric.continuous_iff.mp hw_cont p0vec (1 - u 2) hW
  obtain ⟨δ0, hδ0, hb0⟩ := Metric.continuousAt_iff.mp (hcoord_cont 0) (η / 3) (by linarith)
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.continuousAt_iff.mp (hcoord_cont 1) (η / 3) (by linarith)
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.mp (hcoord_cont 2) (η / 3) (by linarith)
  let δ := min δw (min δ0 (min δ1 δ2))
  have hδ : 0 < δ := lt_min hδw (lt_min hδ0 (lt_min hδ1 hδ2))
  refine ⟨δ, hδ, fun p0' e0' e1' e2' u' hp0 he0 he1 he2 hu' => ?_⟩
  let p' : Fin 5 → Point3 := ![p0', e0', e1', e2', u']
  have hp_lt : ∀ r > 0, δ ≤ r → dist p' p0vec < r := fun r hr hle =>
    (dist_pi_lt_iff hr).mpr (fun i => by
      fin_cases i
      · exact lt_of_lt_of_le hp0 hle
      · exact lt_of_lt_of_le he0 hle
      · exact lt_of_lt_of_le he1 hle
      · exact lt_of_lt_of_le he2 hle
      · exact lt_of_lt_of_le hu' hle)
  refine ⟨?_, ?_⟩
  · have hwv := hbw p' (hp_lt δw hδw (min_le_left _ _))
    rw [Real.dist_eq] at hwv
    change |(1 - u' 2) - (1 - u 2)| < 1 - u 2 at hwv
    linarith [(abs_lt.mp hwv).1]
  · have e0 := hb0 (hp_lt δ0 hδ0 ((min_le_right _ _).trans (min_le_left _ _)))
    have e1 := hb1 (hp_lt δ1 hδ1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have e2 := hb2 (hp_lt δ2 hδ2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Real.dist_eq] at e0 e1 e2
    let lhs := p0' + (u' 0 / (1 - u' 2)) • e0' + (u' 1 / (1 - u' 2)) • e1' + (1 / (1 - u' 2)) • e2'
    have hle := dist_point3_le_sum_coords lhs (invPerspMap fr u)
    change |lhs 0 - invPerspMap fr u 0| < η / 3 at e0
    change |lhs 1 - invPerspMap fr u 1| < η / 3 at e1
    change |lhs 2 - invPerspMap fr u 2| < η / 3 at e2
    linarith

/-- Perspective reduction: `HasRatApprox` of `perspPolyhedron fr P hZ` implies `HasRatApprox P`! -/
private theorem hasRatApprox_of_persp (fr : PerspFrame) (P : ConvexPolyhedron)
    (hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0))
    (hpersp : HasRatApprox (perspPolyhedron fr P hZ)) : HasRatApprox P := by
  intro ε hε
  obtain ⟨δdet, hδdet, hdet_near⟩ := cramer3_ones_continuous_at fr.e0 fr.e1 fr.e2 fr.hdet one_pos
  have hδx_ex : ∀ x ∈ P.vertices, ∃ δ > 0, ∀ p0' e0' e1' e2' u' : Point3,
      dist p0' fr.p0 < δ → dist e0' fr.e0 < δ → dist e1' fr.e1 < δ → dist e2' fr.e2 < δ →
      dist u' (perspMap fr x) < δ →
      0 < 1 - u' 2 ∧
      dist (p0' + (u' 0 / (1 - u' 2)) • e0' + (u' 1 / (1 - u' 2)) • e1' + (1 / (1 - u' 2)) • e2') x < ε := by
    intro x hx
    have hW : 0 < 1 - perspMap fr x 2 := by rw [perspMap_coord2]; exact inv_pos.mpr (hZ x hx)
    obtain ⟨δ, hδ, hprop⟩ := invPerspMap_joint_continuous_at fr (perspMap fr x) hW hε
    refine ⟨δ, hδ, fun p0' e0' e1' e2' u' h1 h2 h3 h4 h5 => ?_⟩
    have h := hprop p0' e0' e1' e2' u' h1 h2 h3 h4 h5
    rwa [invPerspMap_perspMap fr (ne_of_gt (hZ x hx))] at h
  choose δx hδx hδx_ok using hδx_ex
  obtain ⟨δV, hδV, hδV_le⟩ := exists_pos_le_finset_dep P.vertices δx hδx
  let δ := min δdet δV
  have hδ : 0 < δ := lt_min hδdet hδV
  obtain ⟨p0', hp0_rat, hp0_d⟩ := isRat3_near fr.p0 hδ
  obtain ⟨e0', he0_rat, he0_d⟩ := isRat3_near fr.e0 hδ
  obtain ⟨e1', he1_rat, he1_d⟩ := isRat3_near fr.e1 hδ
  obtain ⟨e2', he2_rat, he2_d⟩ := isRat3_near fr.e2 hδ
  have hdet' : det3 e0' e1' e2' ≠ 0 :=
    (hdet_near e0' e1' e2' (lt_of_lt_of_le he0_d (min_le_left _ _))
      (lt_of_lt_of_le he1_d (min_le_left _ _)) (lt_of_lt_of_le he2_d (min_le_left _ _))).1
  let fr' : PerspFrame := ⟨p0', e0', e1', e2', hdet'⟩
  obtain ⟨qtilde, hqt_rat, hqt_inj, ⟨Qtilde, hQtV, hQtF, hQtE⟩, hqt_dist⟩ := hpersp δ hδ
  have hPV : (perspPolyhedron fr P hZ).vertices = P.vertices.image (perspMap fr) := rfl
  have hW_Qt : ∀ u ∈ Qtilde.vertices, 0 < 1 - u 2 := by
    intro u hu
    rw [hQtV, hPV] at hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hw
    have hδle : δ ≤ δx x hxV := (min_le_right _ _).trans (hδV_le x hxV)
    exact (hδx_ok x hxV p0' e0' e1' e2' (qtilde (perspMap fr x))
      (lt_of_lt_of_le hp0_d hδle) (lt_of_lt_of_le he0_d hδle)
      (lt_of_lt_of_le he1_d hδle) (lt_of_lt_of_le he2_d hδle)
      (lt_of_lt_of_le (hqt_dist (perspMap fr x) (by rw [hPV]; exact Finset.mem_image_of_mem _ hxV)) hδle)).1
  let Q := invPerspPolyhedron fr' Qtilde hW_Qt
  let q : Point3 → Point3 := fun x => invPerspMap fr' (qtilde (perspMap fr x))
  have hinj_p : Set.InjOn (perspMap fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
    have := congrArg (invPerspMap fr) hab
    rwa [invPerspMap_perspMap fr (ne_of_gt (hZ a ha)), invPerspMap_perspMap fr (ne_of_gt (hZ b hb))] at this
  have hinj_inv : Set.InjOn (invPerspMap fr') (Qtilde.vertices : Set Point3) := fun a ha b hb hab => by
    have := congrArg (perspMap fr') hab
    rwa [perspMap_invPerspMap fr' (ne_of_gt (hW_Qt a ha)), perspMap_invPerspMap fr' (ne_of_gt (hW_Qt b hb))] at this
  refine ⟨q, ?_, ?_, ⟨Q, ?_, ?_, ?_⟩, ?_⟩
  · intro x hxV
    exact invPerspMap_isRat3 fr' hp0_rat he0_rat he1_rat he2_rat
      (hqt_rat _ (by rw [hPV]; exact Finset.mem_image_of_mem _ hxV))
  · intro a ha b hb hab
    have hqa : qtilde (perspMap fr a) ∈ Qtilde.vertices := by
      rw [hQtV, hPV]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
    have hqb : qtilde (perspMap fr b) ∈ Qtilde.vertices := by
      rw [hQtV, hPV]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb)
    have h1 := hinj_inv hqa hqb hab
    have h2 := hqt_inj (by rw [hPV]; exact Finset.mem_image_of_mem _ ha)
      (by rw [hPV]; exact Finset.mem_image_of_mem _ hb) h1
    exact hinj_p ha hb h2
  · change Qtilde.vertices.image (invPerspMap fr') = P.vertices.image q
    rw [hQtV, hPV, Finset.image_image, Finset.image_image]; rfl
  · rw [facets_invPerspPolyhedron fr' Qtilde hW_Qt, hQtF, facets_perspPolyhedron fr P hZ,
      Finset.image_image, Finset.image_image]
    ext G; simp only [Finset.mem_image, Function.comp_apply, Finset.image_image]; rfl
  · intro x hx y hy
    have hqx : qtilde (perspMap fr x) ∈ Qtilde.vertices := by
      rw [hQtV, hPV]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
    have hqy : qtilde (perspMap fr y) ∈ Qtilde.vertices := by
      rw [hQtV, hPV]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)
    rw [isEdge_invPerspPolyhedron fr' Qtilde hW_Qt hqx hqy,
      hQtE _ (by rw [hPV]; exact Finset.mem_image_of_mem _ hx)
           _ (by rw [hPV]; exact Finset.mem_image_of_mem _ hy),
      isEdge_perspPolyhedron fr P hZ hx hy]
  · intro x hxV
    have hδle : δ ≤ δx x hxV := (min_le_right _ _).trans (hδV_le x hxV)
    exact (hδx_ok x hxV p0' e0' e1' e2' (qtilde (perspMap fr x))
      (lt_of_lt_of_le hp0_d hδle) (lt_of_lt_of_le he0_d hδle)
      (lt_of_lt_of_le he1_d hδle) (lt_of_lt_of_le he2_d hδle)
      (lt_of_lt_of_le (hqt_dist (perspMap fr x) (by rw [hPV]; exact Finset.mem_image_of_mem _ hxV)) hδle)).2

/-- Normalized Schlegel-lift package of a 3D convex polyhedron `P` relative to a base facet `F₀`. -/
private structure SchlegelLift (P : ConvexPolyhedron) (F₀ : Finset Point3) where
  fr : PerspFrame
  hZ : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0)
  b0 : Point3
  b1 : Point3
  b2 : Point3
  hb0 : b0 ∈ F₀
  hb1 : b1 ∈ F₀
  hb2 : b2 ∈ F₀
  hmap_b0 : perspMap fr b0 = mk3 0 0 0
  hmap_b1 : perspMap fr b1 = mk3 1 0 0
  hmap_b2 : perspMap fr b2 = mk3 0 1 0
  hz_base : ∀ x ∈ F₀, perspMap fr x 2 = 0
  hz_int : ∀ x ∈ P.vertices, x ∉ F₀ → 0 < perspMap fr x 2
  hz_lt_one : ∀ x ∈ P.vertices, perspMap fr x 2 < 1
  aF : Finset Point3 → ℝ
  bF : Finset Point3 → ℝ
  cF : Finset Point3 → ℝ
  hup_le : ∀ F ∈ (facets P).erase F₀, ∀ x ∈ P.vertices,
    perspMap fr x 2 ≤ aF F * perspMap fr x 0 + bF F * perspMap fr x 1 + cF F
  hup_eq : ∀ F ∈ (facets P).erase F₀, ∀ x ∈ P.vertices,
    perspMap fr x 2 = aF F * perspMap fr x 0 + bF F * perspMap fr x 1 + cF F ↔ x ∈ F
  hHull_iff : ∀ u : Point3, u ∈ convexHull ℝ ((perspPolyhedron fr P hZ).vertices : Set Point3) ↔
    0 ≤ u 2 ∧ ∀ F ∈ (facets P).erase F₀, u 2 ≤ aF F * u 0 + bF F * u 1 + cF F

private lemma exists_schlegelLift (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F₀ : Finset Point3} (hF₀ : F₀ ∈ facets P) : Nonempty (SchlegelLift P F₀) := by
  have hIsF₀ := (mem_facets_iff P F₀).mp hF₀
  have hF₀sub : F₀ ⊆ P.vertices := hIsF₀.1
  have hF₀ne : F₀.Nonempty := Finset.card_pos.mp (by have := isFacet_card_ge_three hIsF₀; omega)
  obtain ⟨b0, hb0, b1, hb1, b2, hb2, hnc_b⟩ := exists_triple_not_collinear (isFacet_not_collinear hIsF₀)
  have ⟨hn0_ne, hn0_le, hn0_eq⟩ := facetNormal_spec P h0 hF₀
  -- Centroid q0 of F₀ satisfies ⟨n_{F₀}, q0⟩ = 1 and ⟨n_F, q0⟩ < 1 for all F ≠ F₀!
  let q0 : Point3 := ((F₀.card : ℝ)⁻¹) • ∑ x ∈ F₀, x
  have hcard_pos : (0 : ℝ) < F₀.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF₀ne)
  have hq0_F0 : inner ℝ (facetNormal P h0 F₀) q0 = 1 := by
    dsimp [q0]; rw [real_inner_smul_right, inner_sum]
    calc (F₀.card : ℝ)⁻¹ * ∑ x ∈ F₀, inner ℝ (facetNormal P h0 F₀) x
        = (F₀.card : ℝ)⁻¹ * ∑ _x ∈ F₀, (1 : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun x hx => by
            have h := hx; rw [hn0_eq] at h; exact (Finset.mem_filter.mp h).2
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
  have hq0_up : ∀ F ∈ (facets P).erase F₀, inner ℝ (facetNormal P h0 F) q0 < 1 := by
    intro F hF
    obtain ⟨hFne, hFm⟩ := Finset.mem_erase.mp hF
    have ⟨_, hleF, hEqF⟩ := facetNormal_spec P h0 hFm
    -- Some vertex of F₀ is not in F!
    have hex : ∃ x ∈ F₀, inner ℝ (facetNormal P h0 F) x < 1 := by
      by_contra hall; push Not at hall
      have hsub : F₀ ⊆ F := fun x hx => by
        rw [hEqF]; exact Finset.mem_filter.mpr ⟨hF₀sub hx, le_antisymm (hleF x (hF₀sub hx)) (hall x hx)⟩
      have h1 : inner ℝ (facetNormal P h0 F) b0 = 1 := by
        have h := hsub hb0; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2
      have h2 : inner ℝ (facetNormal P h0 F) b1 = 1 := by
        have h := hsub hb1; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2
      have h3 : inner ℝ (facetNormal P h0 F) b2 = 1 := by
        have h := hsub hb2; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2
      have hneq_n := facetNormal_unique P h0 hF₀ (fun x hx => by
        have h := hsub hx; rw [hEqF] at h; exact (Finset.mem_filter.mp h).2)
      exact hFne (facetNormal_injOn P h0 hFm hF₀ hneq_n)
    obtain ⟨x₀, hx₀, hx₀_lt⟩ := hex
    dsimp [q0]; rw [real_inner_smul_right, inner_sum]
    have hsum_lt : ∑ x ∈ F₀, inner ℝ (facetNormal P h0 F) x < ∑ _x ∈ F₀, (1 : ℝ) :=
      Finset.sum_lt_sum (fun x hx => hleF x (hF₀sub hx)) ⟨x₀, hx₀, hx₀_lt⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
    calc (F₀.card : ℝ)⁻¹ * ∑ x ∈ F₀, inner ℝ (facetNormal P h0 F) x
        < (F₀.card : ℝ)⁻¹ * (F₀.card : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hcard_pos)
  -- Choose t > 0 so p_out := q0 + t • n_{F₀} satisfies ⟨n_F, p_out⟩ < 1 for all F ∈ (facets P).erase F₀!
  let n0 := facetNormal P h0 F₀
  obtain ⟨t_gap, ht_gap, ht_le⟩ := exists_pos_le_finset ((facets P).erase F₀)
    (fun F => (1 - inner ℝ (facetNormal P h0 F) q0) / (|inner ℝ (facetNormal P h0 F) n0| + 1))
    (fun F hF => div_pos (sub_pos.mpr (hq0_up F hF)) (by linarith [abs_nonneg (inner ℝ (facetNormal P h0 F) n0)]))
  let t : ℝ := t_gap / 2
  have ht : 0 < t := div_pos ht_gap (by norm_num)
  let p_out : Point3 := q0 + t • n0
  let s0 : ℝ := t * ‖n0‖ ^ 2
  have hs0 : 0 < s0 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn0_ne))
  have hp_F0 : inner ℝ n0 p_out = 1 + s0 := by
    dsimp only [p_out, s0]
    rw [inner_add_right, real_inner_smul_right n0 n0 t, real_inner_self_eq_norm_sq, show inner ℝ n0 q0 = 1 from hq0_F0]
  have hp_up : ∀ F ∈ (facets P).erase F₀, inner ℝ (facetNormal P h0 F) p_out < 1 := by
    intro F hF
    dsimp only [p_out]
    rw [inner_add_right, real_inner_smul_right (facetNormal P h0 F) n0 t]
    have hgap := ht_le F hF
    have hden : 0 < |inner ℝ (facetNormal P h0 F) n0| + 1 := by linarith [abs_nonneg (inner ℝ (facetNormal P h0 F) n0)]
    have h1 : t * inner ℝ (facetNormal P h0 F) n0 ≤ t * (|inner ℝ (facetNormal P h0 F) n0| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (inner ℝ (facetNormal P h0 F) n0)]) (le_of_lt ht)
    have h2 : t_gap * (|inner ℝ (facetNormal P h0 F) n0| + 1) ≤ 1 - inner ℝ (facetNormal P h0 F) q0 := by
      have := mul_le_mul_of_nonneg_right hgap (le_of_lt hden)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
    have ht_lt : t < t_gap := by dsimp [t]; linarith
    have h3 : t * (|inner ℝ (facetNormal P h0 F) n0| + 1) < t_gap * (|inner ℝ (facetNormal P h0 F) n0| + 1) :=
      mul_lt_mul_of_pos_right ht_lt hden
    linarith
  -- Construct basis e0 = b1 - b0, e1 = b2 - b0, e2 = b0 - p_out
  let e0 : Point3 := b1 - b0
  let e1 : Point3 := b2 - b0
  let e2 : Point3 := b0 - p_out
  have hb0_eq : inner ℝ n0 b0 = 1 := by dsimp [n0]; have h := hb0; rw [hn0_eq] at h; exact (Finset.mem_filter.mp h).2
  have hb1_eq : inner ℝ n0 b1 = 1 := by dsimp [n0]; have h := hb1; rw [hn0_eq] at h; exact (Finset.mem_filter.mp h).2
  have hb2_eq : inner ℝ n0 b2 = 1 := by dsimp [n0]; have h := hb2; rw [hn0_eq] at h; exact (Finset.mem_filter.mp h).2
  have he0_orth : inner ℝ n0 e0 = 0 := by dsimp [e0]; rw [inner_sub_right, hb1_eq, hb0_eq, sub_self]
  have he1_orth : inner ℝ n0 e1 = 0 := by dsimp [e1]; rw [inner_sub_right, hb2_eq, hb0_eq, sub_self]
  have he2_val : inner ℝ n0 e2 = -s0 := by dsimp [e2]; rw [inner_sub_right, hb0_eq, hp_F0]; ring
  have hcr_ne : cross3 e0 e1 ≠ 0 := cross3_ne_zero_of_not_collinear hnc_b
  obtain ⟨lam, hlam_ne, hlam_eq⟩ := eq_smul_cross3_of_orth hcr_ne hn0_ne
    (by exact he0_orth) (by exact he1_orth)
  have hdet_e : det3 e0 e1 e2 ≠ 0 := by
    intro hz
    have h0' : inner ℝ n0 e2 = 0 := by
      change inner ℝ (facetNormal P h0 F₀) e2 = 0
      rw [hlam_eq, real_inner_smul_left]
      change lam * det3 e0 e1 e2 = 0
      rw [hz, mul_zero]
    linarith [he2_val, hs0]
  let fr : PerspFrame := ⟨p_out, e0, e1, e2, hdet_e⟩
  have hr2_eq : fr.r2 = (-s0⁻¹) • n0 := by
    have hr2_0 : inner ℝ ((-s0⁻¹) • n0) e0 = 0 := by rw [real_inner_smul_left, he0_orth, mul_zero]
    have hr2_1 : inner ℝ ((-s0⁻¹) • n0) e1 = 0 := by rw [real_inner_smul_left, he1_orth, mul_zero]
    have hr2_2 : inner ℝ ((-s0⁻¹) • n0) e2 = 1 := by
      rw [real_inner_smul_left, he2_val]; field_simp [ne_of_gt hs0]
    have h := fr.dual_expand ((-s0⁻¹) • n0)
    change (-s0⁻¹) • n0 = inner ℝ ((-s0⁻¹) • n0) e0 • fr.r0 + inner ℝ ((-s0⁻¹) • n0) e1 • fr.r1 +
      inner ℝ ((-s0⁻¹) • n0) e2 • fr.r2 at h
    rw [hr2_0, hr2_1, hr2_2, zero_smul, zero_smul, one_smul, zero_add, zero_add] at h
    exact h.symm
  have hZ_formula : ∀ x : Point3, inner ℝ fr.r2 (x - fr.p0) = 1 + s0⁻¹ * (1 - inner ℝ n0 x) := by
    intro x; rw [hr2_eq, real_inner_smul_left, inner_sub_right]; change (-s0⁻¹) * (inner ℝ n0 x - inner ℝ n0 p_out) = _
    rw [hp_F0]; field_simp [ne_of_gt hs0]; ring
  have hZ_pos : ∀ x ∈ P.vertices, 0 < inner ℝ fr.r2 (x - fr.p0) := by
    intro x hx; rw [hZ_formula]; have := hn0_le x hx
    have hnn : 0 ≤ s0⁻¹ * (1 - inner ℝ n0 x) := mul_nonneg (inv_nonneg.mpr (le_of_lt hs0)) (sub_nonneg.mpr this)
    linarith
  have hmap_b0 : perspMap fr b0 = mk3 0 0 0 := by
    have hd : b0 - fr.p0 = fr.e2 := rfl
    dsimp [perspMap]; rw [hd, fr.inner_r0_e2, fr.inner_r1_e2, fr.inner_r2_e2]; ext i; fin_cases i <;> simp [mk3]
  have hmap_b1 : perspMap fr b1 = mk3 1 0 0 := by
    have hd : b1 - fr.p0 = fr.e0 + fr.e2 := by dsimp [fr, e0, e2]; abel
    dsimp [perspMap]
    rw [hd, inner_add_right, inner_add_right, inner_add_right,
      fr.inner_r0_e0, fr.inner_r0_e2, fr.inner_r1_e0, fr.inner_r1_e2, fr.inner_r2_e0, fr.inner_r2_e2]
    ext i; fin_cases i <;> simp [mk3]
  have hmap_b2 : perspMap fr b2 = mk3 0 1 0 := by
    have hd : b2 - fr.p0 = fr.e1 + fr.e2 := by dsimp [fr, e1, e2]; abel
    dsimp [perspMap]
    rw [hd, inner_add_right, inner_add_right, inner_add_right,
      fr.inner_r0_e1, fr.inner_r0_e2, fr.inner_r1_e1, fr.inner_r1_e2, fr.inner_r2_e1, fr.inner_r2_e2]
    ext i; fin_cases i <;> simp [mk3]
  have hz_base : ∀ x ∈ F₀, perspMap fr x 2 = 0 := by
    intro x hx
    have hnx : inner ℝ n0 x = 1 := by rw [hn0_eq] at hx; exact (Finset.mem_filter.mp hx).2
    have h1 := perspMap_coord2 fr x; rw [hZ_formula, hnx, sub_self, mul_zero, add_zero, inv_one] at h1
    linarith
  have hz_int : ∀ x ∈ P.vertices, x ∉ F₀ → 0 < perspMap fr x 2 := by
    intro x hx hxF0
    have hlt : inner ℝ n0 x < 1 := lt_of_le_of_ne (hn0_le x hx)
      (fun e => hxF0 (by rw [hn0_eq]; exact Finset.mem_filter.mpr ⟨hx, e⟩))
    have hZgt : 1 < inner ℝ fr.r2 (x - fr.p0) := by
      rw [hZ_formula]; linarith [mul_pos (inv_pos.mpr hs0) (sub_pos.mpr hlt)]
    have h1 := perspMap_coord2 fr x
    have hinv_lt : (inner ℝ fr.r2 (x - fr.p0))⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hZgt
    linarith
  have hz_lt_one : ∀ x ∈ P.vertices, perspMap fr x 2 < 1 := by
    intro x hx; have h1 := perspMap_coord2 fr x; have h2 := inv_pos.mpr (hZ_pos x hx); linarith
  -- Upper facet affine functions ℓ_F(x, y) = aF F * x + bF F * y + cF F
  let dF : Finset Point3 → ℝ := fun F => 1 - inner ℝ (facetNormal P h0 F) fr.p0
  let aF : Finset Point3 → ℝ := fun F => -(inner ℝ (facetNormal P h0 F) fr.e0) / dF F
  let bF : Finset Point3 → ℝ := fun F => -(inner ℝ (facetNormal P h0 F) fr.e1) / dF F
  let cF : Finset Point3 → ℝ := fun F => (dF F - inner ℝ (facetNormal P h0 F) fr.e2) / dF F
  have hup_rel : ∀ F ∈ (facets P).erase F₀, ∀ x : Point3, inner ℝ fr.r2 (x - fr.p0) ≠ 0 →
      inner ℝ (facetNormal P h0 F) x - 1 =
        inner ℝ fr.r2 (x - fr.p0) * dF F *
          (perspMap fr x 2 - (aF F * perspMap fr x 0 + bF F * perspMap fr x 1 + cF F)) := by
    intro F hF x hZx
    have hd_pos : 0 < dF F := sub_pos.mpr (hp_up F hF)
    have hd_ne : dF F ≠ 0 := ne_of_gt hd_pos
    have h := perspMap_hyperplane fr (facetNormal P h0 F) 1 x hZx
    have hmk : inner ℝ (mk3 (inner ℝ (facetNormal P h0 F) fr.e0) (inner ℝ (facetNormal P h0 F) fr.e1)
        (1 - inner ℝ (facetNormal P h0 F) fr.p0)) (perspMap fr x) =
        inner ℝ (facetNormal P h0 F) fr.e0 * perspMap fr x 0 +
        inner ℝ (facetNormal P h0 F) fr.e1 * perspMap fr x 1 +
        (1 - inner ℝ (facetNormal P h0 F) fr.p0) * perspMap fr x 2 := by
      rw [inner3_expand, mk3_0, mk3_1, mk3_2]
    rw [h, hmk]
    dsimp only [aF, bF, cF]
    change inner ℝ fr.r2 (x - fr.p0) *
      (inner ℝ (facetNormal P h0 F) fr.e0 * perspMap fr x 0 +
        inner ℝ (facetNormal P h0 F) fr.e1 * perspMap fr x 1 +
        dF F * perspMap fr x 2 - (dF F - inner ℝ (facetNormal P h0 F) fr.e2)) = _
    field_simp [hd_ne]
    ring
  have hup_le : ∀ F ∈ (facets P).erase F₀, ∀ x ∈ P.vertices,
      perspMap fr x 2 ≤ aF F * perspMap fr x 0 + bF F * perspMap fr x 1 + cF F := by
    intro F hF x hx
    have hFm := (Finset.mem_erase.mp hF).2
    have h1 := hup_rel F hF x (ne_of_gt (hZ_pos x hx))
    have hle := (facetNormal_spec P h0 hFm).2.1 x hx
    have hpos : 0 < inner ℝ fr.r2 (x - fr.p0) * dF F := mul_pos (hZ_pos x hx) (sub_pos.mpr (hp_up F hF))
    have hnp : perspMap fr x 2 - (aF F * perspMap fr x 0 + bF F * perspMap fr x 1 + cF F) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hpos
    linarith
  have hup_eq : ∀ F ∈ (facets P).erase F₀, ∀ x ∈ P.vertices,
      perspMap fr x 2 = aF F * perspMap fr x 0 + bF F * perspMap fr x 1 + cF F ↔ x ∈ F := by
    intro F hF x hx
    have hFm := (Finset.mem_erase.mp hF).2
    have h1 := hup_rel F hF x (ne_of_gt (hZ_pos x hx))
    have hpos : inner ℝ fr.r2 (x - fr.p0) * dF F ≠ 0 :=
      ne_of_gt (mul_pos (hZ_pos x hx) (sub_pos.mpr (hp_up F hF)))
    constructor
    · intro heq
      rw [heq, sub_self, mul_zero] at h1
      rw [(facetNormal_spec P h0 hFm).2.2, Finset.mem_filter]
      exact ⟨hx, by linarith⟩
    · intro hxF
      rw [(facetNormal_spec P h0 hFm).2.2, Finset.mem_filter] at hxF
      rw [hxF.2, sub_self] at h1
      have := (mul_eq_zero.mp h1.symm).resolve_left hpos
      linarith
  -- Key H-representation of the Schlegel-lift polyhedron!
  have hHull_iff : ∀ u : Point3, u ∈ convexHull ℝ ((perspPolyhedron fr P hZ_pos).vertices : Set Point3) ↔
      0 ≤ u 2 ∧ ∀ F ∈ (facets P).erase F₀, u 2 ≤ aF F * u 0 + bF F * u 1 + cF F := by
    intro u
    constructor
    · intro hu
      obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_finset_iff.mp hu
      have hPV : (perspPolyhedron fr P hZ_pos).vertices = P.vertices.image (perspMap fr) := rfl
      refine ⟨?_, ?_⟩
      · rw [point3_sum_apply]
        exact Finset.sum_nonneg fun v hv => by
          rw [hPV] at hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          have hz0 : 0 ≤ perspMap fr x 2 := by
            by_cases hxF : x ∈ F₀
            · rw [hz_base x hxF]
            · exact le_of_lt (hz_int x hx hxF)
          exact mul_nonneg (hw0 _ (by rw [hPV]; exact Finset.mem_image_of_mem _ hx)) hz0
      · intro F hF
        rw [point3_sum_apply, point3_sum_apply, point3_sum_apply]
        calc ∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, (w v • v) 2
            ≤ ∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, w v * (aF F * v 0 + bF F * v 1 + cF F) :=
              Finset.sum_le_sum fun v hv => by
                rw [hPV] at hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
                exact mul_le_mul_of_nonneg_left (hup_le F hF x hx)
                  (hw0 _ (by rw [hPV]; exact Finset.mem_image_of_mem _ hx))
          _ = aF F * (∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, (w v • v) 0) +
              bF F * (∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, (w v • v) 1) +
              cF F * (∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, w v) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ => by
                change w v * (aF F * v 0 + bF F * v 1 + cF F) = aF F * (w v * v 0) + bF F * (w v * v 1) + cF F * w v
                ring
          _ = aF F * (∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, (w v • v) 0) +
              bF F * (∑ v ∈ (perspPolyhedron fr P hZ_pos).vertices, (w v • v) 1) + cF F := by rw [hw1, mul_one]
    · rintro ⟨hu0, hule⟩
      -- First prove u 2 < 1 using boundedness of P + Minkowski–Weyl!
      have hu_lt1 : u 2 < 1 := by
        let w : Point3 := u 0 • fr.e0 + u 1 • fr.e1 + fr.e2
        have hw_ne : w ≠ 0 := fun hw0 => by
          have := congrArg (inner ℝ fr.r2) hw0
          dsimp [w] at this
          simp only [inner_add_right, real_inner_smul_right, fr.inner_r2_e0, fr.inner_r2_e1, fr.inner_r2_e2,
            inner_zero_right] at this
          linarith
        -- P is bounded, so some positive multiple R • w ∉ conv(P.vertices)
        obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ P.vertices, ‖x‖ ≤ M := by
          refine ⟨(∑ x ∈ P.vertices, ‖x‖) + 1, by linarith [Finset.sum_nonneg (fun x (_ : x ∈ P.vertices) => norm_nonneg x)], ?_⟩
          intro x hx
          have hle := Finset.single_le_sum (fun y (_ : y ∈ P.vertices) => norm_nonneg y) hx
          linarith
        let big := ((M + 1) / ‖w‖) • w
        have hbig_out : big ∉ convexHull ℝ (P.vertices : Set Point3) := by
          intro hmem
          obtain ⟨wt, hwt0, hwt1, heq⟩ := mem_convexHull_finset_iff.mp hmem
          have hnorm_le : ‖big‖ ≤ M := by
            rw [← heq]
            calc ‖∑ x ∈ P.vertices, wt x • x‖
                ≤ ∑ x ∈ P.vertices, ‖wt x • x‖ := norm_sum_le _ _
              _ ≤ ∑ x ∈ P.vertices, wt x * M := Finset.sum_le_sum fun x hx => by
                  rw [norm_smul, Real.norm_of_nonneg (hwt0 x hx)]
                  exact mul_le_mul_of_nonneg_left (hM.2 x hx) (hwt0 x hx)
              _ = M := by rw [← Finset.sum_mul, hwt1, one_mul]
          have hnorm_eq : ‖big‖ = M + 1 := by
            dsimp [big]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hM.1]) (norm_nonneg _)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
          linarith
        rw [mem_convexHull_iff_forall_facetNormal_le_one P h0] at hbig_out
        push Not at hbig_out
        obtain ⟨F, hFm, hgt⟩ := hbig_out
        have hnw_pos : 0 < inner ℝ (facetNormal P h0 F) w := by
          dsimp [big] at hgt; rw [real_inner_smul_right] at hgt
          have hfac : 0 < (M + 1) / ‖w‖ := div_pos (by linarith [hM.1]) (norm_pos_iff.mpr hw_ne)
          by_contra hle; push Not at hle
          have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) hle
          linarith
        have hFne : F ≠ F₀ := by
          intro hFeq; subst hFeq
          have : inner ℝ n0 w = -s0 := by
            dsimp [w]; rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
            change u 0 * inner ℝ n0 e0 + u 1 * inner ℝ n0 e1 + inner ℝ n0 e2 = -s0
            rw [he0_orth, he1_orth, he2_val]; ring
          linarith
        have hFer : F ∈ (facets P).erase F₀ := Finset.mem_erase.mpr ⟨hFne, hFm⟩
        have hlt1 : aF F * u 0 + bF F * u 1 + cF F < 1 := by
          have hd_pos : 0 < dF F := sub_pos.mpr (hp_up F hFer)
          have hnw_eq : inner ℝ (facetNormal P h0 F) w =
              u 0 * inner ℝ (facetNormal P h0 F) fr.e0 + u 1 * inner ℝ (facetNormal P h0 F) fr.e1 +
              inner ℝ (facetNormal P h0 F) fr.e2 := by
            dsimp [w]; simp only [inner_add_right, real_inner_smul_right]
          have hdiff : 1 - (aF F * u 0 + bF F * u 1 + cF F) = inner ℝ (facetNormal P h0 F) w / dF F := by
            rw [hnw_eq]; dsimp only [aF, bF, cF]; field_simp [ne_of_gt hd_pos]; ring
          have := div_pos hnw_pos hd_pos
          linarith
        exact lt_of_le_of_lt (hule F hFer) hlt1
      -- Now 0 < 1 - u 2, so x := invPerspMap fr u is well-defined and satisfies ⟨n_F, x⟩ ≤ 1 for all F!
      have hWu : 0 < 1 - u 2 := sub_pos.mpr hu_lt1
      let x := invPerspMap fr u
      have hZx : 0 < inner ℝ fr.r2 (x - fr.p0) := by rw [invPerspMap_Z]; exact inv_pos.mpr hWu
      have hpx : perspMap fr x = u := perspMap_invPerspMap fr (ne_of_gt hWu)
      have hx_in : x ∈ convexHull ℝ (P.vertices : Set Point3) := by
        rw [mem_convexHull_iff_forall_facetNormal_le_one P h0]
        intro F hFm
        by_cases hFeq : F = F₀
        · subst hFeq
          have h1 := perspMap_coord2 fr x
          rw [hpx, hZ_formula] at h1
          have hinv_le : (1 + s0⁻¹ * (1 - inner ℝ n0 x))⁻¹ ≤ 1 := by linarith
          have ha_pos : 0 < 1 + s0⁻¹ * (1 - inner ℝ n0 x) := by rw [← hZ_formula]; exact hZx
          have hge1 : 1 ≤ 1 + s0⁻¹ * (1 - inner ℝ n0 x) := by
            have hm := mul_le_mul_of_nonneg_right hinv_le (le_of_lt ha_pos)
            rwa [inv_mul_cancel₀ (ne_of_gt ha_pos), one_mul] at hm
          have hnn : 0 ≤ s0⁻¹ * (1 - inner ℝ n0 x) := by linarith
          have h1mn : 0 ≤ 1 - inner ℝ n0 x := nonneg_of_mul_nonneg_right hnn (inv_pos.mpr hs0)
          linarith
        · have hFer : F ∈ (facets P).erase F₀ := Finset.mem_erase.mpr ⟨hFeq, hFm⟩
          have hrel := hup_rel F hFer x (ne_of_gt hZx)
          rw [hpx] at hrel
          have hpos : 0 < inner ℝ fr.r2 (x - fr.p0) * dF F := mul_pos hZx (sub_pos.mpr (hp_up F hFer))
          have hnp : inner ℝ (facetNormal P h0 F) x - 1 ≤ 0 := by
            rw [hrel]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (sub_nonpos.mpr (hule F hFer))
          linarith
      have hpm := (perspMap_mem_convexHull fr hZ_pos hx_in).2
      rwa [hpx] at hpm
  exact ⟨⟨fr, hZ_pos, b0, b1, b2, hb0, hb1, hb2, hmap_b0, hmap_b1, hmap_b2,
    hz_base, hz_int, hz_lt_one, aF, bF, cF, hup_le, hup_eq, hHull_iff⟩⟩

/- ============================================================================
   Section 4: 1D Sweep-Line Engine (Euler's Formula & Maxwell–Cremona Exactness)
   ============================================================================ -/

/- --- Section 4A: 2D Schlegel Subdivision Geometry --- -/

private lemma vertex_in_three_facets (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {x : Point3} (hx : x ∈ P.vertices) :
    3 ≤ ((facets P).filter (fun F => x ∈ F)).card := by
  have hKx_mem : ((facets P).filter (fun F => x ∈ F)).image (facetNormal P h0) ∈
      facets (dualPolyhedron P h0) := by
    rw [facets_dualPolyhedron P h0]; exact Finset.mem_image_of_mem _ hx
  have h3 := isFacet_card_ge_three ((mem_facets_iff _ _).mp hKx_mem)
  exact h3.trans Finset.card_image_le

private lemma facet_inter_card_le_two (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F G : Finset Point3} (hF : F ∈ facets P) (hG : G ∈ facets P) (hFG : F ≠ G) :
    (F ∩ G).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  have hFsub := ((mem_facets_iff P F).mp hF).1
  have hnc := not_collinear_three_distinct_vertices P
    (hFsub (Finset.mem_inter.mp ha).1) (hFsub (Finset.mem_inter.mp hb).1)
    (hFsub (Finset.mem_inter.mp hc).1) hab hac hbc
  have hspecF := facetNormal_spec P h0 hF
  have hspecG := facetNormal_spec P h0 hG
  have hFa : inner ℝ (facetNormal P h0 F) a = 1 := by
    have h := (Finset.mem_inter.mp ha).1; rw [hspecF.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hFb : inner ℝ (facetNormal P h0 F) b = 1 := by
    have h := (Finset.mem_inter.mp hb).1; rw [hspecF.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hFc : inner ℝ (facetNormal P h0 F) c = 1 := by
    have h := (Finset.mem_inter.mp hc).1; rw [hspecF.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hGa : inner ℝ (facetNormal P h0 G) a = 1 := by
    have h := (Finset.mem_inter.mp ha).2; rw [hspecG.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hGb : inner ℝ (facetNormal P h0 G) b = 1 := by
    have h := (Finset.mem_inter.mp hb).2; rw [hspecG.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hGc : inner ℝ (facetNormal P h0 G) c = 1 := by
    have h := (Finset.mem_inter.mp hc).2; rw [hspecG.2.2] at h; exact (Finset.mem_filter.mp h).2
  have hdet : det3 a b c ≠ 0 := det3_ne_zero_of_noncollinear_on_plane hnc hFa hFb hFc
  have hF_eq : facetNormal P h0 F = cramer3 a b c 1 1 1 :=
    eq_cramer3_of_inner hdet (by rw [real_inner_comm]; exact hFa)
      (by rw [real_inner_comm]; exact hFb) (by rw [real_inner_comm]; exact hFc)
  have hG_eq : facetNormal P h0 G = cramer3 a b c 1 1 1 :=
    eq_cramer3_of_inner hdet (by rw [real_inner_comm]; exact hGa)
      (by rw [real_inner_comm]; exact hGb) (by rw [real_inner_comm]; exact hGc)
  exact hFG (facetNormal_injOn P h0 hF hG (hF_eq.trans hG_eq.symm))

private lemma facet_inter_eq_pair_of_mem (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F G : Finset Point3} (hF : F ∈ facets P) (hG : G ∈ facets P) (hFG : F ≠ G)
    {x y : Point3} (hxy : x ≠ y) (hx : x ∈ F ∩ G) (hy : y ∈ F ∩ G) :
    F ∩ G = {x, y} ∧ IsEdge P x y := by
  have hsub : ({x, y} : Finset Point3) ⊆ F ∩ G := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard : ({x, y} : Finset Point3).card = 2 := Finset.card_pair hxy
  have hle : (F ∩ G).card ≤ ({x, y} : Finset Point3).card := hcard ▸ facet_inter_card_le_two P h0 hF hG hFG
  have heq : F ∩ G = {x, y} := (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hFsub := ((mem_facets_iff P F).mp hF).1
  refine ⟨heq, (isEdge_iff_facets_inter P).mpr ⟨hFsub (Finset.mem_inter.mp hx).1,
    hFsub (Finset.mem_inter.mp hy).1, hxy, F, G, (mem_facets_iff P F).mp hF,
    (mem_facets_iff P G).mp hG, hFG, heq⟩⟩

private lemma upper_facets_nonempty (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (F₀ : Finset Point3) : ((facets P).erase F₀).Nonempty := by
  obtain ⟨x, hx, _, _, _, _, _, _, _⟩ := exists_simplex_vertices P
  have h3 := vertex_in_three_facets P h0 hx
  have hgt : 1 < ((facets P).filter (fun F => x ∈ F)).card := by omega
  obtain ⟨F, hF, G, hG, hFG⟩ := Finset.one_lt_card.mp hgt
  by_cases h1 : F = F₀
  · exact ⟨G, Finset.mem_erase.mpr ⟨fun e => hFG (h1.trans e.symm), (Finset.mem_filter.mp hG).1⟩⟩
  · exact ⟨F, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hF).1⟩⟩

private noncomputable def SchlegelLift.proj {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (L : SchlegelLift P F₀) (x : Point3) : ℝ × ℝ :=
  (perspMap L.fr x 0, perspMap L.fr x 1)

private noncomputable def SchlegelLift.ell {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (L : SchlegelLift P F₀) (F : Finset Point3) (q : ℝ × ℝ) : ℝ :=
  L.aF F * q.1 + L.bF F * q.2 + L.cF F

private noncomputable def SchlegelLift.env {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) (q : ℝ × ℝ) : ℝ :=
  ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀) (fun F => L.ell F q)

private lemma SchlegelLift.z_eq_env {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) {x : Point3} (hx : x ∈ P.vertices) :
    perspMap L.fr x 2 = L.env h0 (L.proj x) := by
  have h3 := vertex_in_three_facets P h0 hx
  have hgt : 1 < ((facets P).filter (fun F => x ∈ F)).card := by omega
  obtain ⟨F₁, hF₁, F₂, hF₂, hne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨F, hFer, hxF⟩ : ∃ F ∈ (facets P).erase F₀, x ∈ F := by
    by_cases h1 : F₁ = F₀
    · exact ⟨F₂, Finset.mem_erase.mpr ⟨fun e => hne (h1.trans e.symm), (Finset.mem_filter.mp hF₂).1⟩,
        (Finset.mem_filter.mp hF₂).2⟩
    · exact ⟨F₁, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hF₁).1⟩,
        (Finset.mem_filter.mp hF₁).2⟩
  apply le_antisymm
  · exact (Finset.le_inf'_iff _ _).mpr (fun G hG => L.hup_le G hG x hx)
  · calc L.env h0 (L.proj x) ≤ L.ell F (L.proj x) := Finset.inf'_le (fun G => L.ell G (L.proj x)) hFer
      _ = perspMap L.fr x 2 := ((L.hup_eq F hFer x hx).mpr hxF).symm

private lemma SchlegelLift.proj_injOn {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) : Set.InjOn L.proj (P.vertices : Set Point3) := by
  intro x hx y hy hxy
  have h0' : perspMap L.fr x 0 = perspMap L.fr y 0 := congrArg Prod.fst hxy
  have h1' : perspMap L.fr x 1 = perspMap L.fr y 1 := congrArg Prod.snd hxy
  have h2' : perspMap L.fr x 2 = perspMap L.fr y 2 := by
    rw [L.z_eq_env h0 hx, L.z_eq_env h0 hy, hxy]
  have hpeq : perspMap L.fr x = perspMap L.fr y := by
    ext i; fin_cases i
    · exact h0'
    · exact h1'
    · exact h2'
  have := congrArg (invPerspMap L.fr) hpeq
  rwa [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ x hx)),
       invPerspMap_perspMap L.fr (ne_of_gt (L.hZ y hy))] at this

private lemma SchlegelLift.mem_face_inter_proj {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) {F G : Finset Point3}
    (hF : F ∈ (facets P).erase F₀) (hG : G ∈ (facets P).erase F₀) (q : ℝ × ℝ) :
    (0 ≤ L.env h0 q ∧ L.ell F q = L.env h0 q ∧ L.ell G q = L.env h0 q) ↔
      ∃ w : Point3 → ℝ, (∀ x ∈ F ∩ G, 0 ≤ w x) ∧ (∑ x ∈ F ∩ G, w x = 1) ∧
        (∑ x ∈ F ∩ G, w x * (L.proj x).1 = q.1) ∧ (∑ x ∈ F ∩ G, w x * (L.proj x).2 = q.2) := by
  let Ptilde := perspPolyhedron L.fr P L.hZ
  have hPV : Ptilde.vertices = P.vertices.image (perspMap L.fr) := rfl
  let v := mk3 (-L.aF F - L.aF G) (-L.bF F - L.bF G) 2
  let c := L.cF F + L.cF G
  have hle : ∀ u ∈ Ptilde.vertices, inner ℝ v u ≤ c := by
    intro u hu; rw [hPV] at hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have h1 := L.hup_le F hF x hx
    have h2 := L.hup_le G hG x hx
    rw [inner3_expand]; dsimp only [v]; rw [mk3_0, mk3_1, mk3_2]; linarith
  have hfilt : Ptilde.vertices.filter (fun u => inner ℝ v u = c) = (F ∩ G).image (perspMap L.fr) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨hu, heq⟩
      rw [hPV] at hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have h1 := L.hup_le F hF x hx
      have h2 := L.hup_le G hG x hx
      rw [inner3_expand] at heq; dsimp only [v] at heq; rw [mk3_0, mk3_1, mk3_2] at heq
      have he1 : perspMap L.fr x 2 = L.aF F * perspMap L.fr x 0 + L.bF F * perspMap L.fr x 1 + L.cF F := by linarith
      have he2 : perspMap L.fr x 2 = L.aF G * perspMap L.fr x 0 + L.bF G * perspMap L.fr x 1 + L.cF G := by linarith
      exact ⟨x, ⟨(L.hup_eq F hF x hx).mp he1, (L.hup_eq G hG x hx).mp he2⟩, rfl⟩
    · rintro ⟨x, ⟨hxF, hxG⟩, rfl⟩
      have hxV : x ∈ P.vertices := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1 hxF
      refine ⟨by rw [hPV]; exact Finset.mem_image_of_mem _ hxV, ?_⟩
      have he1 := (L.hup_eq F hF x hxV).mpr hxF
      have he2 := (L.hup_eq G hG x hxV).mpr hxG
      rw [inner3_expand]; dsimp only [v]; rw [mk3_0, mk3_1, mk3_2]; linarith
  have hinj : Set.InjOn (perspMap L.fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
    have := congrArg (invPerspMap L.fr) hab
    rwa [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ a ha)), invPerspMap_perspMap L.fr (ne_of_gt (L.hZ b hb))] at this
  have hFGsub : F ∩ G ⊆ P.vertices :=
    Finset.inter_subset_left.trans ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
  constructor
  · rintro ⟨hg0, hFeq, hGeq⟩
    let u := mk3 q.1 q.2 (L.env h0 q)
    have hu_in : u ∈ convexHull ℝ (Ptilde.vertices : Set Point3) := by
      rw [L.hHull_iff]; refine ⟨by dsimp only [u]; rw [mk3_2]; exact hg0, fun H hH => ?_⟩
      dsimp only [u]; rw [mk3_0, mk3_1, mk3_2]
      exact Finset.inf'_le (fun K => L.ell K q) hH
    have huv : inner ℝ v u = c := by
      rw [inner3_expand]; dsimp only [v, u, c]; rw [mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2]
      dsimp only [SchlegelLift.ell] at hFeq hGeq; linarith
    have hu_face : u ∈ convexHull ℝ (((F ∩ G).image (perspMap L.fr) : Finset Point3) : Set Point3) := by
      rw [← hfilt, ← exposed_face_eq_convexHull v c hle]
      exact ⟨hu_in, huv⟩
    obtain ⟨wu, hwu0, hwu1, hwu_sum⟩ := mem_convexHull_finset_iff.mp hu_face
    refine ⟨fun x => wu (perspMap L.fr x), fun x hx => hwu0 _ (Finset.mem_image_of_mem _ hx), ?_, ?_, ?_⟩
    · rwa [Finset.sum_image (fun a ha b hb hab => hinj (hFGsub ha) (hFGsub hb) hab)] at hwu1
    · have h0' := congrArg (fun z : Point3 => z 0) hwu_sum
      rw [point3_sum_apply, Finset.sum_image (fun a ha b hb hab => hinj (hFGsub ha) (hFGsub hb) hab)] at h0'
      exact h0'
    · have h1' := congrArg (fun z : Point3 => z 1) hwu_sum
      rw [point3_sum_apply, Finset.sum_image (fun a ha b hb hab => hinj (hFGsub ha) (hFGsub hb) hab)] at h1'
      exact h1'
  · rintro ⟨w, hw0, hw1, hq1, hq2⟩
    let u : Point3 := ∑ x ∈ F ∩ G, w x • perspMap L.fr x
    have hu0 : u 0 = q.1 := by rw [point3_sum_apply]; exact hq1
    have hu1 : u 1 = q.2 := by rw [point3_sum_apply]; exact hq2
    have hu_in : u ∈ convexHull ℝ (Ptilde.vertices : Set Point3) := by
      rw [mem_convexHull_finset_iff]
      refine ⟨fun z => if hz : z ∈ (F ∩ G).image (perspMap L.fr) then w (invPerspMap L.fr z) else 0,
        fun z _ => by
          dsimp only
          split_ifs with hz
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            rw [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ x (hFGsub hx)))]
            exact hw0 x hx
          · exact le_refl 0,
        ?_, ?_⟩
      · have hsub_img : (F ∩ G).image (perspMap L.fr) ⊆ Ptilde.vertices := by
          rw [hPV]; exact Finset.image_subset_image hFGsub
        rw [← Finset.sum_subset hsub_img (fun z _ hz => dif_neg hz)]
        rw [Finset.sum_image (fun a ha b hb hab => hinj (hFGsub ha) (hFGsub hb) hab)]
        calc ∑ x ∈ F ∩ G, (if hx : perspMap L.fr x ∈ (F ∩ G).image (perspMap L.fr) then w (invPerspMap L.fr (perspMap L.fr x)) else 0)
            = ∑ x ∈ F ∩ G, w x := Finset.sum_congr rfl fun x hx => by
              rw [dif_pos (Finset.mem_image_of_mem _ hx), invPerspMap_perspMap L.fr (ne_of_gt (L.hZ x (hFGsub hx)))]
          _ = 1 := hw1
      · have hsub_img : (F ∩ G).image (perspMap L.fr) ⊆ Ptilde.vertices := by
          rw [hPV]; exact Finset.image_subset_image hFGsub
        rw [← Finset.sum_subset hsub_img (fun z _ hz => by dsimp only; rw [dif_neg hz, zero_smul])]
        rw [Finset.sum_image (fun a ha b hb hab => hinj (hFGsub ha) (hFGsub hb) hab)]
        exact Finset.sum_congr rfl fun x hx => by
          dsimp only; rw [dif_pos (Finset.mem_image_of_mem _ hx), invPerspMap_perspMap L.fr (ne_of_gt (L.hZ x (hFGsub hx)))]
    have hu_h := (L.hHull_iff u).mp hu_in
    have hu2F : u 2 = L.ell F q := by
      dsimp only [u]; rw [point3_sum_apply]
      calc ∑ x ∈ F ∩ G, (w x • perspMap L.fr x) 2
          = ∑ x ∈ F ∩ G, w x * (L.aF F * (L.proj x).1 + L.bF F * (L.proj x).2 + L.cF F) :=
            Finset.sum_congr rfl fun x hx => by
              change w x * perspMap L.fr x 2 = _
              rw [(L.hup_eq F hF x (hFGsub hx)).mpr (Finset.mem_inter.mp hx).1]; rfl
        _ = L.aF F * (∑ x ∈ F ∩ G, w x * (L.proj x).1) + L.bF F * (∑ x ∈ F ∩ G, w x * (L.proj x).2) +
            L.cF F * (∑ x ∈ F ∩ G, w x) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = L.ell F q := by rw [hq1, hq2, hw1, mul_one]; rfl
    have hu2G : u 2 = L.ell G q := by
      dsimp only [u]; rw [point3_sum_apply]
      calc ∑ x ∈ F ∩ G, (w x • perspMap L.fr x) 2
          = ∑ x ∈ F ∩ G, w x * (L.aF G * (L.proj x).1 + L.bF G * (L.proj x).2 + L.cF G) :=
            Finset.sum_congr rfl fun x hx => by
              change w x * perspMap L.fr x 2 = _
              rw [(L.hup_eq G hG x (hFGsub hx)).mpr (Finset.mem_inter.mp hx).2]; rfl
        _ = L.aF G * (∑ x ∈ F ∩ G, w x * (L.proj x).1) + L.bF G * (∑ x ∈ F ∩ G, w x * (L.proj x).2) +
            L.cF G * (∑ x ∈ F ∩ G, w x) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = L.ell G q := by rw [hq1, hq2, hw1, mul_one]; rfl
    have hu2_eq_env : u 2 = L.env h0 q := by
      apply le_antisymm
      · exact (Finset.le_inf'_iff _ _).mpr (fun H hH => by
          have := hu_h.2 H hH; rw [hu0, hu1] at this; exact this)
      · rw [hu2F]; exact Finset.inf'_le (fun H => L.ell H q) hF
    exact ⟨hu2_eq_env ▸ hu_h.1, hu2F.symm.trans hu2_eq_env, hu2G.symm.trans hu2_eq_env⟩

private lemma SchlegelLift.mem_base_inter_proj {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) {F : Finset Point3} (hF : F ∈ (facets P).erase F₀) (q : ℝ × ℝ) :
    (L.env h0 q = 0 ∧ L.ell F q = 0) ↔
      ∃ w : Point3 → ℝ, (∀ x ∈ F ∩ F₀, 0 ≤ w x) ∧ (∑ x ∈ F ∩ F₀, w x = 1) ∧
        (∑ x ∈ F ∩ F₀, w x * (L.proj x).1 = q.1) ∧ (∑ x ∈ F ∩ F₀, w x * (L.proj x).2 = q.2) := by
  let Ptilde := perspPolyhedron L.fr P L.hZ
  have hPV : Ptilde.vertices = P.vertices.image (perspMap L.fr) := rfl
  let v := mk3 (-L.aF F) (-L.bF F) 0
  let c := L.cF F
  have hle : ∀ u ∈ Ptilde.vertices, inner ℝ v u ≤ c := by
    intro u hu; rw [hPV] at hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have h1 := L.hup_le F hF x hx
    have h2 : 0 ≤ perspMap L.fr x 2 := by
      by_cases hxF0 : x ∈ F₀
      · rw [L.hz_base x hxF0]
      · exact le_of_lt (L.hz_int x hx hxF0)
    rw [inner3_expand]; dsimp only [v]; rw [mk3_0, mk3_1, mk3_2]; linarith
  have hfilt : Ptilde.vertices.filter (fun u => inner ℝ v u = c) = (F ∩ F₀).image (perspMap L.fr) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨hu, heq⟩
      rw [hPV] at hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have h1 := L.hup_le F hF x hx
      rw [inner3_expand] at heq; dsimp only [v] at heq; rw [mk3_0, mk3_1, mk3_2] at heq
      have hle0 : perspMap L.fr x 2 ≤ 0 := by linarith
      have hxF0 : x ∈ F₀ := by
        by_contra hnot; linarith [L.hz_int x hx hnot]
      have hz0 : perspMap L.fr x 2 = 0 := L.hz_base x hxF0
      have hxF : x ∈ F := (L.hup_eq F hF x hx).mp (by linarith)
      exact ⟨x, ⟨hxF, hxF0⟩, rfl⟩
    · rintro ⟨x, ⟨hxF, hxF0⟩, rfl⟩
      have hxV : x ∈ P.vertices := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1 hxF
      refine ⟨by rw [hPV]; exact Finset.mem_image_of_mem _ hxV, ?_⟩
      have h1 := (L.hup_eq F hF x hxV).mpr hxF
      have h2 := L.hz_base x hxF0
      rw [inner3_expand]; dsimp only [v]; rw [mk3_0, mk3_1, mk3_2]; linarith
  have hinj : Set.InjOn (perspMap L.fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
    have := congrArg (invPerspMap L.fr) hab
    rwa [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ a ha)), invPerspMap_perspMap L.fr (ne_of_gt (L.hZ b hb))] at this
  have hsub : F ∩ F₀ ⊆ P.vertices :=
    Finset.inter_subset_left.trans ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
  constructor
  · rintro ⟨hg0, hF0⟩
    let u := mk3 q.1 q.2 0
    have hu_in : u ∈ convexHull ℝ (Ptilde.vertices : Set Point3) := by
      rw [L.hHull_iff]; refine ⟨by dsimp only [u]; rw [mk3_2], fun H hH => ?_⟩
      dsimp only [u]; rw [mk3_0, mk3_1, mk3_2]
      have hle' : L.env h0 q ≤ L.ell H q := Finset.inf'_le (fun K => L.ell K q) hH
      rw [hg0] at hle'; exact hle'
    have huv : inner ℝ v u = c := by
      rw [inner3_expand]; dsimp only [v, u, c]; rw [mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2]
      dsimp only [SchlegelLift.ell] at hF0; linarith
    have hu_face : u ∈ convexHull ℝ (((F ∩ F₀).image (perspMap L.fr) : Finset Point3) : Set Point3) := by
      rw [← hfilt, ← exposed_face_eq_convexHull v c hle]
      exact ⟨hu_in, huv⟩
    obtain ⟨wu, hwu0, hwu1, hwu_sum⟩ := mem_convexHull_finset_iff.mp hu_face
    refine ⟨fun x => wu (perspMap L.fr x), fun x hx => hwu0 _ (Finset.mem_image_of_mem _ hx), ?_, ?_, ?_⟩
    · rwa [Finset.sum_image (fun a ha b hb hab => hinj (hsub ha) (hsub hb) hab)] at hwu1
    · have h0' := congrArg (fun z : Point3 => z 0) hwu_sum
      rw [point3_sum_apply, Finset.sum_image (fun a ha b hb hab => hinj (hsub ha) (hsub hb) hab)] at h0'
      exact h0'
    · have h1' := congrArg (fun z : Point3 => z 1) hwu_sum
      rw [point3_sum_apply, Finset.sum_image (fun a ha b hb hab => hinj (hsub ha) (hsub hb) hab)] at h1'
      exact h1'
  · rintro ⟨w, hw0, hw1, hq1, hq2⟩
    have hF_eval : L.ell F q = 0 := by
      have hsum0 : ∑ x ∈ F ∩ F₀, w x * (L.aF F * (L.proj x).1 + L.bF F * (L.proj x).2 + L.cF F) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hxV := hsub hx
          have h1 := (L.hup_eq F hF x hxV).mpr (Finset.mem_inter.mp hx).1
          have h2 := L.hz_base x (Finset.mem_inter.mp hx).2
          change w x * (L.aF F * perspMap L.fr x 0 + L.bF F * perspMap L.fr x 1 + L.cF F) = 0
          rw [← h1, h2, mul_zero]
      have hexp : ∑ x ∈ F ∩ F₀, w x * (L.aF F * (L.proj x).1 + L.bF F * (L.proj x).2 + L.cF F) = L.ell F q := by
        calc ∑ x ∈ F ∩ F₀, w x * (L.aF F * (L.proj x).1 + L.bF F * (L.proj x).2 + L.cF F)
            = L.aF F * (∑ x ∈ F ∩ F₀, w x * (L.proj x).1) + L.bF F * (∑ x ∈ F ∩ F₀, w x * (L.proj x).2) +
              L.cF F * (∑ x ∈ F ∩ F₀, w x) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = L.ell F q := by rw [hq1, hq2, hw1, mul_one]; rfl
      linarith
    have hge0 : 0 ≤ L.env h0 q := by
      refine (Finset.le_inf'_iff _ _).mpr fun G hG => ?_
      have hsum_nn : 0 ≤ ∑ x ∈ F ∩ F₀, w x * (L.aF G * (L.proj x).1 + L.bF G * (L.proj x).2 + L.cF G) :=
        Finset.sum_nonneg fun x hx => by
          have hxV := hsub hx
          have h1 := L.hup_le G hG x hxV
          have h2 := L.hz_base x (Finset.mem_inter.mp hx).2
          exact mul_nonneg (hw0 x hx) (by change 0 ≤ L.aF G * perspMap L.fr x 0 + L.bF G * perspMap L.fr x 1 + L.cF G; linarith)
      have hexp : ∑ x ∈ F ∩ F₀, w x * (L.aF G * (L.proj x).1 + L.bF G * (L.proj x).2 + L.cF G) = L.ell G q := by
        calc ∑ x ∈ F ∩ F₀, w x * (L.aF G * (L.proj x).1 + L.bF G * (L.proj x).2 + L.cF G)
            = L.aF G * (∑ x ∈ F ∩ F₀, w x * (L.proj x).1) + L.bF G * (∑ x ∈ F ∩ F₀, w x * (L.proj x).2) +
              L.cF G * (∑ x ∈ F ∩ F₀, w x) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = L.ell G q := by rw [hq1, hq2, hw1, mul_one]; rfl
      linarith
    exact ⟨le_antisymm (hF_eval ▸ Finset.inf'_le (fun G => L.ell G q) hF) hge0, hF_eval⟩

private lemma SchlegelLift.exists_strict_interior_point {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) {F : Finset Point3} (hF : F ∈ (facets P).erase F₀) :
    ∃ q : ℝ × ℝ, 0 < L.ell F q ∧ ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q < L.ell G q := by
  have hFm := (Finset.mem_erase.mp hF).2
  have hFne0 := (Finset.mem_erase.mp hF).1
  have hIsF := (mem_facets_iff P F).mp hFm
  have hFsub : F ⊆ P.vertices := hIsF.1
  have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (by have := isFacet_card_ge_three hIsF; omega)
  let q : ℝ × ℝ := ((F.card : ℝ)⁻¹ * ∑ x ∈ F, (L.proj x).1, (F.card : ℝ)⁻¹ * ∑ x ∈ F, (L.proj x).2)
  have hval : ∀ G ∈ (facets P).erase F₀,
      L.ell G q = (F.card : ℝ)⁻¹ * ∑ x ∈ F, L.ell G (L.proj x) := fun G _ => by
    dsimp only [SchlegelLift.ell, q]
    have hsum1 : ∑ x ∈ F, (L.aF G * (L.proj x).1 + L.bF G * (L.proj x).2 + L.cF G) =
        L.aF G * (∑ x ∈ F, (L.proj x).1) + L.bF G * (∑ x ∈ F, (L.proj x).2) + (F.card : ℝ) * L.cF G := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1]
    field_simp [ne_of_gt hcard_pos]
  have hF_val : L.ell F q = (F.card : ℝ)⁻¹ * ∑ x ∈ F, perspMap L.fr x 2 := by
    rw [hval F hF]; congr 1
    exact Finset.sum_congr rfl fun x hx => ((L.hup_eq F hF x (hFsub hx)).mpr hx).symm
  refine ⟨q, ?_, ?_⟩
  · -- Some vertex of F is not in F₀, so its z-coordinate is > 0!
    have hex : ∃ x ∈ F, x ∉ F₀ := by
      by_contra hall; push Not at hall
      have hsub : F ⊆ F₀ := hall
      have hcard := facet_inter_card_le_two P h0 hFm hF₀ hFne0
      rw [Finset.inter_eq_left.mpr hsub] at hcard
      have h3 := isFacet_card_ge_three hIsF
      omega
    obtain ⟨x₀, hx₀, hx₀_not⟩ := hex
    rw [hF_val]
    refine mul_pos (inv_pos.mpr hcard_pos) (Finset.sum_pos' ?_ ⟨x₀, hx₀, L.hz_int x₀ (hFsub hx₀) hx₀_not⟩)
    intro x hx
    by_cases hx0 : x ∈ F₀
    · rw [L.hz_base x hx0]
    · exact le_of_lt (L.hz_int x (hFsub hx) hx0)
  · intro G hG hGF
    have hGm := (Finset.mem_erase.mp hG).2
    have hex : ∃ x ∈ F, x ∉ G := by
      by_contra hall; push Not at hall
      have hcard := facet_inter_card_le_two P h0 hFm hGm hGF.symm
      rw [Finset.inter_eq_left.mpr hall] at hcard
      have h3 := isFacet_card_ge_three hIsF
      omega
    obtain ⟨x₀, hx₀, hx₀_not⟩ := hex
    rw [hF_val, hval G hG]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun x hx => L.hup_le G hG x (hFsub hx)) ?_) (inv_pos.mpr hcard_pos)
    refine ⟨x₀, hx₀, lt_of_le_of_ne (L.hup_le G hG x₀ (hFsub hx₀)) ?_⟩
    intro heq
    exact hx₀_not ((L.hup_eq G hG x₀ (hFsub hx₀)).mp heq)

private lemma SchlegelLift.exists_generic_sweep {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧
      Set.InjOn (fun x => (L.proj x).1 + lam * (L.proj x).2) (P.vertices : Set Point3) := by
  let bad : Finset ℝ :=
    (P.vertices.product P.vertices).image (fun xy =>
      if (L.proj xy.1).2 ≠ (L.proj xy.2).2 then
        -((L.proj xy.1).1 - (L.proj xy.2).1) / ((L.proj xy.1).2 - (L.proj xy.2).2)
      else 0)
  -- Pick lam ∈ (0, 1/2) \ bad using infinitude of Set.Ioo 0 (1/2)!
  have hinf : (Set.Ioo (0 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨lam, hlam_ioo, hlam_not⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
  refine ⟨lam, hlam_ioo.1, hlam_ioo.2, ?_⟩
  intro x hx y hy heq
  by_contra hxy
  have hpne : L.proj x ≠ L.proj y := fun e => hxy (L.proj_injOn h0 hx hy e)
  have hyne : (L.proj x).2 ≠ (L.proj y).2 := by
    intro hy_eq
    have hx_eq : (L.proj x).1 = (L.proj y).1 := by
      dsimp only at heq; rw [hy_eq] at heq; linarith
    exact hpne (Prod.ext hx_eq hy_eq)
  have hlam_eq : lam = -((L.proj x).1 - (L.proj y).1) / ((L.proj x).2 - (L.proj y).2) := by
    have hsub : (L.proj x).2 - (L.proj y).2 ≠ 0 := sub_ne_zero.mpr hyne
    field_simp [hsub]; linarith
  apply hlam_not
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, by
    rw [if_pos hyne]; exact hlam_eq.symm⟩)

/- --- Section 4B: Pure 1D Concave Piecewise-Affine Slice Engine --- -/

/-- A generic 1D concave piecewise-affine slice `h(y) = min_{a ∈ S} (m a * y + k a)`. -/
private structure Slice1D (α : Type*) [DecidableEq α] where
  S : Finset α
  hSne : S.Nonempty
  m : α → ℝ
  k : α → ℝ
  hpos_ex : ∃ y₀ : ℝ, 0 < S.inf' hSne (fun a => m a * y₀ + k a)
  hbdd : ∃ M : ℝ, ∀ y : ℝ, M ≤ |y| → S.inf' hSne (fun a => m a * y + k a) < 0
  hgeneric : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ y : ℝ,
    0 ≤ S.inf' hSne (fun c => m c * y + k c) →
    m a * y + k a = S.inf' hSne (fun c => m c * y + k c) →
    m b * y + k b = S.inf' hSne (fun c => m c * y + k c) →
    0 < S.inf' hSne (fun c => m c * y + k c) ∧ m a ≠ m b ∧
      ∀ c ∈ S, m c * y + k c = S.inf' hSne (fun c => m c * y + k c) → c = a ∨ c = b

private noncomputable def Slice1D.eval {α : Type*} [DecidableEq α] (sl : Slice1D α) (a : α) (y : ℝ) : ℝ :=
  sl.m a * y + sl.k a

private noncomputable def Slice1D.h {α : Type*} [DecidableEq α] (sl : Slice1D α) (y : ℝ) : ℝ :=
  sl.S.inf' sl.hSne (fun a => sl.eval a y)

private lemma Slice1D.h_le {α : Type*} [DecidableEq α] (sl : Slice1D α) {a : α} (ha : a ∈ sl.S) (y : ℝ) :
    sl.h y ≤ sl.eval a y :=
  Finset.inf'_le (fun b => sl.eval b y) ha

private lemma Slice1D.exists_attains {α : Type*} [DecidableEq α] (sl : Slice1D α) (y : ℝ) :
    ∃ a ∈ sl.S, sl.eval a y = sl.h y := by
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' sl.hSne (fun c => sl.eval c y)
  exact ⟨a, ha, heq.symm⟩

private lemma Slice1D.h_concave {α : Type*} [DecidableEq α] (sl : Slice1D α) {y₁ y₂ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * sl.h y₁ + t * sl.h y₂ ≤ sl.h ((1 - t) * y₁ + t * y₂) := by
  refine (Finset.le_inf'_iff _ _).mpr fun a ha => ?_
  have h1 := sl.h_le ha y₁
  have h2 := sl.h_le ha y₂
  have haff : sl.eval a ((1 - t) * y₁ + t * y₂) = (1 - t) * sl.eval a y₁ + t * sl.eval a y₂ := by
    dsimp only [Slice1D.eval]; ring
  rw [haff]
  nlinarith

private lemma Slice1D.h_continuous {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    Continuous sl.h := by
  have hcont : ∀ (T : Finset α) (hT : T.Nonempty), Continuous (fun y => T.inf' hT (fun a => sl.eval a y)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro hT; exact (Finset.not_nonempty_empty hT).elim
    | insert a s ha ih =>
      intro hT
      by_cases hs : s.Nonempty
      · have heq : (fun y => (insert a s).inf' hT (fun b => sl.eval b y)) =
            fun y => min (sl.eval a y) (s.inf' hs (fun b => sl.eval b y)) := by
          ext y; exact Finset.inf'_insert hs _
        rw [heq]
        exact ((continuous_const.mul continuous_id).add continuous_const).min (ih hs)
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_eq
        have heq : (fun y => (insert a (∅ : Finset α)).inf' hT (fun b => sl.eval b y)) = fun y => sl.eval a y :=
          funext fun y => Finset.inf'_singleton (b := a) (f := fun b => sl.eval b y)
        rw [heq]
        exact (continuous_const.mul continuous_id).add continuous_const
  exact hcont sl.S sl.hSne

private def Slice1D.IsStrictActive {α : Type*} [DecidableEq α] (sl : Slice1D α) (a : α) (y : ℝ) : Prop :=
  0 < sl.h y ∧ ∀ b ∈ sl.S, b ≠ a → sl.eval a y < sl.eval b y

private noncomputable def Slice1D.active {α : Type*} [DecidableEq α] (sl : Slice1D α) : Finset α :=
  sl.S.filter (fun a => ∃ y : ℝ, sl.IsStrictActive a y)

private lemma Slice1D.strictActive_attains {α : Type*} [DecidableEq α] (sl : Slice1D α)
    {a : α} (ha : a ∈ sl.S) {y : ℝ} (hact : sl.IsStrictActive a y) : sl.eval a y = sl.h y := by
  obtain ⟨b, hb, hbe⟩ := sl.exists_attains y
  by_cases hba : b = a
  · exact hba ▸ hbe
  · linarith [hact.2 b hb hba, sl.h_le ha y]

private lemma Slice1D.slope_lt_of_y_lt {α : Type*} [DecidableEq α] (sl : Slice1D α)
    {a b : α} (ha : a ∈ sl.S) (hb : b ∈ sl.S) (hab : a ≠ b)
    {y₁ y₂ : ℝ} (h1 : sl.IsStrictActive a y₁) (h2 : sl.IsStrictActive b y₂) (hy : y₁ < y₂) :
    sl.m b < sl.m a := by
  have i1 := h1.2 b hb hab.symm
  have i2 := h2.2 a ha hab
  dsimp only [Slice1D.eval] at i1 i2
  have hprod : 0 < (sl.m a - sl.m b) * (y₂ - y₁) := by nlinarith
  have hdiff : 0 < sl.m a - sl.m b := pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hy))
  linarith

private lemma Slice1D.slope_injOn_active {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    Set.InjOn sl.m (sl.active : Set α) := by
  intro a ha b hb hmeq
  by_contra hab
  have hne : a ≠ b := hab
  obtain ⟨haS, y₁, h1⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, y₂, h2⟩ := Finset.mem_filter.mp hb
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · linarith [sl.slope_lt_of_y_lt haS hbS hne h1 h2 hlt]
  · linarith [h1.2 b hbS hne.symm, h2.2 a haS hne]
  · linarith [sl.slope_lt_of_y_lt hbS haS hne.symm h2 h1 hgt]

private lemma Slice1D.active_nonempty {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    sl.active.Nonempty := by
  obtain ⟨y₀, hy₀⟩ := sl.hpos_ex
  obtain ⟨a, ha, hae⟩ := sl.exists_attains y₀
  by_cases huniq : ∀ b ∈ sl.S, b ≠ a → sl.eval a y₀ < sl.eval b y₀
  · exact ⟨a, Finset.mem_filter.mpr ⟨ha, y₀, hy₀, huniq⟩⟩
  · push Not at huniq
    obtain ⟨b, hb, hba, hle⟩ := huniq
    have hbe : sl.eval b y₀ = sl.h y₀ := le_antisymm (by linarith [sl.h_le hb y₀]) (sl.h_le hb y₀)
    have ⟨_, hne_m, honly⟩ := sl.hgeneric a ha b hb hba.symm y₀ (le_of_lt hy₀) hae hbe
    -- Perturb y₀ slightly to pick whichever of a, b has smaller slope!
    let others := (sl.S.erase a).erase b
    have hpos_oth : ∀ c ∈ others, 0 < sl.eval c y₀ - sl.h y₀ := fun c hc => by
      have hcS : c ∈ sl.S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
      refine sub_pos.mpr (lt_of_le_of_ne (sl.h_le hcS y₀) (fun e => ?_))
      rcases honly c hcS e.symm with rfl | rfl <;> contradiction
    obtain ⟨g0, hg0, hg0_le⟩ := exists_pos_le_finset others (fun c => sl.eval c y₀ - sl.h y₀) hpos_oth
    obtain ⟨M, hM, hM_le⟩ := exists_pos_le_finset sl.S (fun c => (|sl.m c| + 1)⁻¹)
      (fun c _ => inv_pos.mpr (by linarith [abs_nonneg (sl.m c)]))
    -- Simply use continuity of h and eval at y₀!
    have hcont_diff : ∀ c ∈ others, Continuous (fun y => sl.eval c y - sl.eval a y) := fun c _ =>
      ((continuous_const.mul continuous_id).add continuous_const).sub
        ((continuous_const.mul continuous_id).add continuous_const)
    have hδ_ex : ∀ c ∈ sl.S, c ≠ a → c ≠ b → ∃ δ > 0, ∀ y, |y - y₀| < δ →
        sl.eval a y < sl.eval c y ∧ sl.eval b y < sl.eval c y := by
      intro c hc hca hcb
      have hgap : 0 < sl.eval c y₀ - sl.h y₀ :=
        hpos_oth c (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩)
      let den := |sl.m c - sl.m a| + |sl.m c - sl.m b| + 1
      have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a), abs_nonneg (sl.m c - sl.m b)]
      refine ⟨(sl.eval c y₀ - sl.h y₀) / (2 * den), div_pos hgap (by linarith), fun y hy => ?_⟩
      have h1 : |sl.eval c y - sl.eval a y - (sl.eval c y₀ - sl.eval a y₀)| ≤ |sl.m c - sl.m a| * |y - y₀| := by
        have : sl.eval c y - sl.eval a y - (sl.eval c y₀ - sl.eval a y₀) = (sl.m c - sl.m a) * (y - y₀) := by
          dsimp only [Slice1D.eval]; ring
        rw [this, abs_mul]
      have h2 : |sl.eval c y - sl.eval b y - (sl.eval c y₀ - sl.eval b y₀)| ≤ |sl.m c - sl.m b| * |y - y₀| := by
        have : sl.eval c y - sl.eval b y - (sl.eval c y₀ - sl.eval b y₀) = (sl.m c - sl.m b) * (y - y₀) := by
          dsimp only [Slice1D.eval]; ring
        rw [this, abs_mul]
      have hma_le : |sl.m c - sl.m a| * |y - y₀| ≤ (sl.eval c y₀ - sl.h y₀) / 2 := by
        have : |sl.m c - sl.m a| ≤ den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m b)]
        calc |sl.m c - sl.m a| * |y - y₀| ≤ den * ((sl.eval c y₀ - sl.h y₀) / (2 * den)) :=
              mul_le_mul this (le_of_lt hy) (abs_nonneg _) (le_of_lt hden)
          _ = (sl.eval c y₀ - sl.h y₀) / 2 := by field_simp [ne_of_gt hden]
      have hmb_le : |sl.m c - sl.m b| * |y - y₀| ≤ (sl.eval c y₀ - sl.h y₀) / 2 := by
        have : |sl.m c - sl.m b| ≤ den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a)]
        calc |sl.m c - sl.m b| * |y - y₀| ≤ den * ((sl.eval c y₀ - sl.h y₀) / (2 * den)) :=
              mul_le_mul this (le_of_lt hy) (abs_nonneg _) (le_of_lt hden)
          _ = (sl.eval c y₀ - sl.h y₀) / 2 := by field_simp [ne_of_gt hden]
      rw [hae] at h1; rw [hbe] at h2
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1]⟩
    choose δc hδc hδc_ok using hδ_ex
    obtain ⟨δ1, hδ1, hδ1_le⟩ := exists_pos_le_finset_dep others
      (fun c hc => δc c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1 (Finset.mem_erase.mp hc).1)
      (fun c hc => hδc c _ _ _)
    obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuous_iff.mp sl.h_continuous y₀ (sl.h y₀) hy₀
    let ε := min δ1 δ2 / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hδ1 hδ2]
    have hε1 : ε < δ1 := by dsimp [ε]; linarith [min_le_left δ1 δ2, lt_min hδ1 hδ2]
    have hε2 : ε < δ2 := by dsimp [ε]; linarith [min_le_right δ1 δ2, lt_min hδ1 hδ2]
    have hh_pos : 0 < sl.h (y₀ + ε) := by
      have hd := hb2 (y₀ + ε) (by rw [Real.dist_eq, show y₀ + ε - y₀ = ε by ring, abs_of_pos hε]; exact hε2)
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · -- m a < m b ⇒ at y₀ + ε, eval a < eval b!
      refine ⟨a, Finset.mem_filter.mpr ⟨ha, y₀ + ε, hh_pos, fun c hc hca => ?_⟩⟩
      by_cases hcb : c = b
      · subst hcb
        have : sl.eval c (y₀ + ε) - sl.eval a (y₀ + ε) = (sl.m c - sl.m a) * ε := by
          dsimp only [Slice1D.eval] at hae hbe ⊢; linarith
        linarith [mul_pos (sub_pos.mpr hlt) hε]
      · have hco : c ∈ others := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩
        exact (hδc_ok c hc hca hcb (y₀ + ε) (by rw [show y₀ + ε - y₀ = ε by ring, abs_of_pos hε]; exact lt_of_lt_of_le hε1 (hδ1_le c hco))).1
    · -- m b < m a ⇒ at y₀ + ε, eval b < eval a!
      refine ⟨b, Finset.mem_filter.mpr ⟨hb, y₀ + ε, hh_pos, fun c hc hcb => ?_⟩⟩
      by_cases hca : c = a
      · subst hca
        have : sl.eval c (y₀ + ε) - sl.eval b (y₀ + ε) = (sl.m c - sl.m b) * ε := by
          dsimp only [Slice1D.eval] at hae hbe ⊢; linarith
        linarith [mul_pos (sub_pos.mpr hgt) hε]
      · have hco : c ∈ others := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩
        exact (hδc_ok c hc hca hcb (y₀ + ε) (by rw [show y₀ + ε - y₀ = ε by ring, abs_of_pos hε]; exact lt_of_lt_of_le hε1 (hδ1_le c hco))).2

/-- Helper: around a tie point `y*` of `a, b ∈ sl.S` (`a ≠ b`, `m a > m b`), `a` is strictly active
    just to the left and `b` is strictly active just to the right! -/
private lemma Slice1D.strictActive_around_tie {α : Type*} [DecidableEq α] (sl : Slice1D α)
    {a b : α} (ha : a ∈ sl.S) (hb : b ∈ sl.S) (hab : a ≠ b) {y : ℝ}
    (hge : 0 ≤ sl.h y) (ha_eq : sl.eval a y = sl.h y) (hb_eq : sl.eval b y = sl.h y)
    (hm : sl.m b < sl.m a) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      sl.IsStrictActive a (y - ε) ∧ sl.IsStrictActive b (y + ε) := by
  have ⟨hpos, _, honly⟩ := sl.hgeneric a ha b hb hab y hge ha_eq hb_eq
  let others := (sl.S.erase a).erase b
  have hδ_ex : ∀ c ∈ sl.S, c ≠ a → c ≠ b → ∃ δ > 0, ∀ y', |y' - y| < δ →
      sl.eval a y' < sl.eval c y' ∧ sl.eval b y' < sl.eval c y' := by
    intro c hc hca hcb
    have hgap : 0 < sl.eval c y - sl.h y := by
      refine sub_pos.mpr (lt_of_le_of_ne (sl.h_le hc y) (fun e => ?_))
      rcases honly c hc e.symm with rfl | rfl <;> contradiction
    let den := |sl.m c - sl.m a| + |sl.m c - sl.m b| + 1
    have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a), abs_nonneg (sl.m c - sl.m b)]
    refine ⟨(sl.eval c y - sl.h y) / (2 * den), div_pos hgap (by linarith), fun y' hy' => ?_⟩
    have h1 : |sl.eval c y' - sl.eval a y' - (sl.eval c y - sl.eval a y)| ≤ |sl.m c - sl.m a| * |y' - y| := by
      have : sl.eval c y' - sl.eval a y' - (sl.eval c y - sl.eval a y) = (sl.m c - sl.m a) * (y' - y) := by
        dsimp only [Slice1D.eval]; ring
      rw [this, abs_mul]
    have h2 : |sl.eval c y' - sl.eval b y' - (sl.eval c y - sl.eval b y)| ≤ |sl.m c - sl.m b| * |y' - y| := by
      have : sl.eval c y' - sl.eval b y' - (sl.eval c y - sl.eval b y) = (sl.m c - sl.m b) * (y' - y) := by
        dsimp only [Slice1D.eval]; ring
      rw [this, abs_mul]
    have hma_le : |sl.m c - sl.m a| * |y' - y| ≤ (sl.eval c y - sl.h y) / 2 := by
      have : |sl.m c - sl.m a| ≤ den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m b)]
      calc |sl.m c - sl.m a| * |y' - y| ≤ den * ((sl.eval c y - sl.h y) / (2 * den)) :=
            mul_le_mul this (le_of_lt hy') (abs_nonneg _) (le_of_lt hden)
        _ = (sl.eval c y - sl.h y) / 2 := by field_simp [ne_of_gt hden]
    have hmb_le : |sl.m c - sl.m b| * |y' - y| ≤ (sl.eval c y - sl.h y) / 2 := by
      have : |sl.m c - sl.m b| ≤ den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a)]
      calc |sl.m c - sl.m b| * |y' - y| ≤ den * ((sl.eval c y - sl.h y) / (2 * den)) :=
            mul_le_mul this (le_of_lt hy') (abs_nonneg _) (le_of_lt hden)
        _ = (sl.eval c y - sl.h y) / 2 := by field_simp [ne_of_gt hden]
    rw [ha_eq] at h1; rw [hb_eq] at h2
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1]⟩
  choose δc hδc hδc_ok using hδ_ex
  obtain ⟨δ1, hδ1, hδ1_le⟩ := exists_pos_le_finset_dep others
    (fun c hc => δc c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1 (Finset.mem_erase.mp hc).1)
    (fun c hc => hδc c _ _ _)
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuous_iff.mp sl.h_continuous y (sl.h y) hpos
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun ε hε hε_lt => ?_⟩
  have hε1 : ε < δ1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε2 : ε < δ2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hhL : 0 < sl.h (y - ε) := by
    have hd := hb2 (y - ε) (by rw [Real.dist_eq, show y - ε - y = -ε by ring, abs_neg, abs_of_pos hε]; exact hε2)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hhR : 0 < sl.h (y + ε) := by
    have hd := hb2 (y + ε) (by rw [Real.dist_eq, show y + ε - y = ε by ring, abs_of_pos hε]; exact hε2)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  refine ⟨⟨hhL, fun c hc hca => ?_⟩, ⟨hhR, fun c hc hcb => ?_⟩⟩
  · by_cases hcb : c = b
    · subst hcb
      have : sl.eval c (y - ε) - sl.eval a (y - ε) = (sl.m a - sl.m c) * ε := by
        dsimp only [Slice1D.eval] at ha_eq hb_eq ⊢; linarith
      linarith [mul_pos (sub_pos.mpr hm) hε]
    · have hco : c ∈ others := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩
      exact (hδc_ok c hc hca hcb (y - ε) (by rw [show y - ε - y = -ε by ring, abs_neg, abs_of_pos hε]; exact lt_of_lt_of_le hε1 (hδ1_le c hco))).1
  · by_cases hca : c = a
    · subst hca
      have : sl.eval c (y + ε) - sl.eval b (y + ε) = (sl.m c - sl.m b) * ε := by
        dsimp only [Slice1D.eval] at ha_eq hb_eq ⊢; linarith
      linarith [mul_pos (sub_pos.mpr hm) hε]
    · have hco : c ∈ others := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩
      exact (hδc_ok c hc hca hcb (y + ε) (by rw [show y + ε - y = ε by ring, abs_of_pos hε]; exact lt_of_lt_of_le hε1 (hδ1_le c hco))).2

private noncomputable def Slice1D.unslope {α : Type*} [DecidableEq α] (sl : Slice1D α) (r : ℝ) : α :=
  if h : ∃ a ∈ sl.active, sl.m a = r then Classical.choose h else Classical.choose sl.active_nonempty

private lemma Slice1D.unslope_spec {α : Type*} [DecidableEq α] (sl : Slice1D α) {a : α}
    (ha : a ∈ sl.active) : sl.unslope (sl.m a) = a := by
  have hex : ∃ b ∈ sl.active, sl.m b = sl.m a := ⟨a, ha, rfl⟩
  dsimp only [Slice1D.unslope]; rw [dif_pos hex]
  have hc := Classical.choose_spec hex
  exact sl.slope_injOn_active hc.1 ha hc.2

/-- The sorted list of active elements of `sl`, ordered by strictly DECREASING slope `sl.m`. -/
private noncomputable def Slice1D.chain {α : Type*} [DecidableEq α] (sl : Slice1D α) : List α :=
  ((sl.active.image sl.m).sort (· ≤ ·)).reverse.map sl.unslope

private lemma Slice1D.chain_length {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    sl.chain.length = sl.active.card := by
  dsimp only [Slice1D.chain]
  rw [List.length_map, List.length_reverse, Finset.length_sort, Finset.card_image_of_injOn sl.slope_injOn_active]

private lemma Slice1D.mem_chain_iff {α : Type*} [DecidableEq α] (sl : Slice1D α) (a : α) :
    a ∈ sl.chain ↔ a ∈ sl.active := by
  dsimp only [Slice1D.chain]
  simp only [List.mem_map, List.mem_reverse, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨b, hb, rfl⟩, rfl⟩
    rwa [sl.unslope_spec hb]
  · intro ha
    exact ⟨sl.m a, ⟨a, ha, rfl⟩, sl.unslope_spec ha⟩

private lemma Slice1D.chain_nodup {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    sl.chain.Nodup := by
  dsimp only [Slice1D.chain]
  have hnd : ((sl.active.image sl.m).sort (· ≤ ·)).reverse.Nodup :=
    List.nodup_reverse.mpr (Finset.sort_nodup _ _)
  refine List.Nodup.map_on ?_ hnd
  intro r1 hr1 r2 hr2 heq
  rw [List.mem_reverse, Finset.mem_sort, Finset.mem_image] at hr1 hr2
  obtain ⟨a1, ha1, rfl⟩ := hr1
  obtain ⟨a2, ha2, rfl⟩ := hr2
  rw [sl.unslope_spec ha1, sl.unslope_spec ha2] at heq
  rw [heq]

private lemma Slice1D.chain_sorted_gt {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    sl.chain.Pairwise (fun a b => sl.m b < sl.m a) := by
  dsimp only [Slice1D.chain]
  have hle : ((sl.active.image sl.m).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : ((sl.active.image sl.m).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlt : ((sl.active.image sl.m).sort (· ≤ ·)).Pairwise (· < ·) :=
    List.Pairwise.imp_of_mem (by
      intro x y _ _ hle'
      exact hle') (by
      have haux : ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
        intro l; induction l with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons x xs ih =>
          intro hpw hnd'
          rw [List.pairwise_cons] at hpw ⊢; rw [List.nodup_cons] at hnd'
          exact ⟨fun y hy => lt_of_le_of_ne (hpw.1 y hy) (fun e => hnd'.1 (e ▸ hy)), ih hpw.2 hnd'.2⟩
      exact haux _ hle hnd)
  have hgt : ((sl.active.image sl.m).sort (· ≤ ·)).reverse.Pairwise (fun x y => y < x) :=
    List.pairwise_reverse.mpr hlt
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hgt
  intro r1 r2 hr1 hr2 hlt'
  rw [List.mem_reverse, Finset.mem_sort, Finset.mem_image] at hr1 hr2
  obtain ⟨a1, ha1, rfl⟩ := hr1
  obtain ⟨a2, ha2, rfl⟩ := hr2
  rw [sl.unslope_spec ha1, sl.unslope_spec ha2]
  exact hlt'

/-- Main 1D Slice Tie Theorem: two elements `a, b ∈ sl.S` (`m b < m a`) share a nonneg tie point
    iff they are CONSECUTIVE in `sl.chain`! -/
private theorem Slice1D.tie_iff_consecutive {α : Type*} [DecidableEq α] (sl : Slice1D α)
    {a b : α} (ha : a ∈ sl.S) (hb : b ∈ sl.S) (hm : sl.m b < sl.m a) :
    (∃ y : ℝ, 0 ≤ sl.h y ∧ sl.eval a y = sl.h y ∧ sl.eval b y = sl.h y) ↔
      ∃ (i : ℕ) (hi : i + 1 < sl.chain.length),
        sl.chain[i]'(Nat.lt_of_succ_lt hi) = a ∧ sl.chain[i + 1]'hi = b := by
  have hab : a ≠ b := fun e => by rw [e] at hm; exact lt_irrefl _ hm
  constructor
  · rintro ⟨y, hge, hae, hbe⟩
    obtain ⟨δ, hδ, hact⟩ := sl.strictActive_around_tie ha hb hab hge hae hbe hm
    have ha_act : a ∈ sl.active := Finset.mem_filter.mpr ⟨ha, y - δ / 2, (hact (δ / 2) (by linarith) (by linarith)).1⟩
    have hb_act : b ∈ sl.active := Finset.mem_filter.mpr ⟨hb, y + δ / 2, (hact (δ / 2) (by linarith) (by linarith)).2⟩
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem ((sl.mem_chain_iff a).mpr ha_act)
    obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((sl.mem_chain_iff b).mpr hb_act)
    have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt
    have hij : i < j := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hlt
      · exfalso; exact hab (hci.symm.trans hcj)
      · have := hpw j i hj hi hgt; rw [hci, hcj] at this; linarith
    have hj_eq : j = i + 1 := by
      by_contra hne
      have hk_lt : i + 1 < j := by omega
      have hk_len : i + 1 < sl.chain.length := lt_trans hk_lt hj
      let c := sl.chain[i + 1]'hk_len
      have hc_act : c ∈ sl.active := (sl.mem_chain_iff c).mp (List.getElem_mem hk_len)
      obtain ⟨hcS, yc, hyc⟩ := Finset.mem_filter.mp hc_act
      have hma_gt : sl.m c < sl.m a := by
        have := hpw i (i + 1) hi hk_len (Nat.lt_succ_self i); rwa [hci] at this
      have hmb_lt : sl.m b < sl.m c := by
        have := hpw (i + 1) j hk_len hj hk_lt; rwa [hcj] at this
      have hca : c ≠ a := fun e => by rw [e] at hma_gt; exact lt_irrefl _ hma_gt
      have hcb : c ≠ b := fun e => by rw [e] at hmb_lt; exact lt_irrefl _ hmb_lt
      have hyc_eq : yc = y := by
        rcases lt_trichotomy yc y with hlt | heq | hgt
        · let ε := min (δ / 2) ((y - yc) / 2)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have hactL := (hact ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))).1
          have hlt' : yc < y - ε := by linarith [min_le_right (δ / 2) ((y - yc) / 2)]
          linarith [sl.slope_lt_of_y_lt hcS ha hca hyc hactL hlt']
        · exact heq
        · let ε := min (δ / 2) ((yc - y) / 2)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have hactR := (hact ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
          have hgt' : y + ε < yc := by linarith [min_le_right (δ / 2) ((yc - y) / 2)]
          linarith [sl.slope_lt_of_y_lt hb hcS hcb.symm hactR hyc hgt']
      subst hyc_eq
      have hce : sl.eval c yc = sl.h yc := sl.strictActive_attains hcS hyc
      have ⟨_, _, honly⟩ := sl.hgeneric a ha b hb hab yc hge hae hbe
      rcases honly c hcS hce with rfl | rfl <;> contradiction
    subst hj_eq
    exact ⟨i, hj, hci, hcj⟩
  · rintro ⟨i, hi, hci, hcj⟩
    have ha_act : a ∈ sl.active := (sl.mem_chain_iff a).mp (hci ▸ List.getElem_mem (Nat.lt_of_succ_lt hi))
    have hb_act : b ∈ sl.active := (sl.mem_chain_iff b).mp (hcj ▸ List.getElem_mem hi)
    obtain ⟨_, yL, hyL⟩ := Finset.mem_filter.mp ha_act
    obtain ⟨_, yR, hyR⟩ := Finset.mem_filter.mp hb_act
    have hyLR : yL < yR := by
      rcases lt_trichotomy yL yR with hlt | rfl | hgt
      · exact hlt
      · linarith [hyL.2 b hb hab.symm, hyR.2 a ha hab]
      · linarith [sl.slope_lt_of_y_lt hb ha hab.symm hyR hyL hgt]
    let A : Set ℝ := {y : ℝ | y ∈ Set.Icc yL yR ∧ sl.eval a y = sl.h y}
    have hAne : A.Nonempty := ⟨yL, ⟨le_refl _, le_of_lt hyLR⟩, sl.strictActive_attains ha hyL⟩
    have hAbdd : BddAbove A := ⟨yR, fun y hy => hy.1.2⟩
    let ystar := sSup A
    have hAclosed : IsClosed A := isClosed_Icc.inter
      (isClosed_eq ((continuous_const.mul continuous_id).add continuous_const) sl.h_continuous)
    have hystar_mem : ystar ∈ A := hAclosed.csSup_mem hAne hAbdd
    have hystar_pos : 0 < sl.h ystar := by
      let t := (ystar - yL) / (yR - yL)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hystar_mem.1.1) (le_of_lt (sub_pos.mpr hyLR))
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hyLR)).mpr (sub_le_sub_right hystar_mem.1.2 yL)
      have hcomb : (1 - t) * yL + t * yR = ystar := by
        dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hyLR)]; ring
      have hconc := sl.h_concave (y₁ := yL) (y₂ := yR) ht0 ht1
      rw [hcomb] at hconc
      have hpos_comb : 0 < (1 - t) * sl.h yL + t * sl.h yR := by
        rcases eq_or_lt_of_le ht0 with ht0' | ht0'
        · rw [← ht0', sub_zero, one_mul, zero_mul, add_zero]; exact hyL.1
        · linarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hyL.1), mul_pos ht0' hyR.1]
      linarith
    have hystar_lt : ystar < yR := lt_of_le_of_ne hystar_mem.1.2 (fun e => by
      have ha_eq := hystar_mem.2; rw [e] at ha_eq
      linarith [hyR.2 a ha hab, sl.strictActive_attains hb hyR])
    -- Some c ∈ sl.S, c ≠ a must also attain h(ystar)!
    have hex_c : ∃ c ∈ sl.S, c ≠ a ∧ sl.eval c ystar = sl.h ystar := by
      by_contra hno; push Not at hno
      have hstrict : ∀ c ∈ sl.S.erase a, 0 < sl.eval c ystar - sl.eval a ystar := fun c hc => by
        have hcS := Finset.mem_of_mem_erase hc
        have hca := (Finset.mem_erase.mp hc).1
        rw [hystar_mem.2]
        exact sub_pos.mpr (lt_of_le_of_ne (sl.h_le hcS ystar) (fun e => hno c hcS hca e.symm))
      obtain ⟨δc, hδc, hδc_ok⟩ : ∃ δ > 0, ∀ c ∈ sl.S.erase a, ∀ y', |y' - ystar| < δ →
          sl.eval a y' < sl.eval c y' := by
        have hex1 : ∀ c ∈ sl.S.erase a, ∃ δ > 0, ∀ y', |y' - ystar| < δ → sl.eval a y' < sl.eval c y' := by
          intro c hc
          have hgap := hstrict c hc
          let den := |sl.m c - sl.m a| + 1
          have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a)]
          refine ⟨(sl.eval c ystar - sl.eval a ystar) / (2 * den), div_pos hgap (by linarith), fun y' hy' => ?_⟩
          have hd : |sl.eval c y' - sl.eval a y' - (sl.eval c ystar - sl.eval a ystar)| ≤ |sl.m c - sl.m a| * |y' - ystar| := by
            have : sl.eval c y' - sl.eval a y' - (sl.eval c ystar - sl.eval a ystar) = (sl.m c - sl.m a) * (y' - ystar) := by
              dsimp only [Slice1D.eval]; ring
            rw [this, abs_mul]
          have hle1 : |sl.m c - sl.m a| * |y' - ystar| ≤ (sl.eval c ystar - sl.eval a ystar) / 2 := by
            have : |sl.m c - sl.m a| ≤ den := by dsimp [den]; linarith
            calc |sl.m c - sl.m a| * |y' - ystar| ≤ den * ((sl.eval c ystar - sl.eval a ystar) / (2 * den)) :=
                  mul_le_mul this (le_of_lt hy') (abs_nonneg _) (le_of_lt hden)
              _ = (sl.eval c ystar - sl.eval a ystar) / 2 := by field_simp [ne_of_gt hden]
          linarith [(abs_le.mp hd).1]
        choose δf hδf hδf_ok using hex1
        obtain ⟨δmin, hδmin, hδmin_le⟩ := exists_pos_le_finset_dep (sl.S.erase a) δf hδf
        exact ⟨δmin, hδmin, fun c hc y' hy' => hδf_ok c hc y' (lt_of_lt_of_le hy' (hδmin_le c hc))⟩
      let ε := min (δc / 2) ((yR - ystar) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have hmem_next : ystar + ε ∈ A := by
        refine ⟨⟨by linarith [hystar_mem.1.1], by linarith [min_le_right (δc / 2) ((yR - ystar) / 2)]⟩, ?_⟩
        apply le_antisymm
        · exact (Finset.le_inf'_iff _ _).mpr fun c hc => by
            by_cases hca : c = a
            · rw [hca]
            · exact le_of_lt (hδc_ok c (Finset.mem_erase.mpr ⟨hca, hc⟩) (ystar + ε)
                (by rw [show ystar + ε - ystar = ε by ring, abs_of_pos hε]; linarith [min_le_left (δc / 2) ((yR - ystar) / 2)]))
        · exact sl.h_le ha (ystar + ε)
      have hle_sup : ystar + ε ≤ ystar := le_csSup hAbdd hmem_next
      linarith
    obtain ⟨c, hcS, hca, hce⟩ := hex_c
    have ⟨_, hne_m, _⟩ := sl.hgeneric a ha c hcS hca.symm ystar (le_of_lt hystar_pos) hystar_mem.2 hce
    -- Must have m c < m a (if m a < m c then a would stay strictly active right of ystar!)
    have hmc_lt : sl.m c < sl.m a := by
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exfalso
        obtain ⟨δ, hδ, hact⟩ := sl.strictActive_around_tie hcS ha hca (le_of_lt hystar_pos) hce hystar_mem.2 hlt
        let ε := min (δ / 2) ((yR - ystar) / 2)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have ha_right := (hact ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
        have hmem_next : ystar + ε ∈ A :=
          ⟨⟨by linarith [hystar_mem.1.1], by linarith [min_le_right (δ / 2) ((yR - ystar) / 2)]⟩,
            sl.strictActive_attains ha ha_right⟩
        linarith [le_csSup hAbdd hmem_next]
      · exact hgt
    -- Around ystar, c is strictly active at ystar + ε ≤ yR, so c ∈ active and m b ≤ m c < m a!
    obtain ⟨δ, hδ, hact⟩ := sl.strictActive_around_tie ha hcS hca.symm (le_of_lt hystar_pos) hystar_mem.2 hce hmc_lt
    let ε := min (δ / 2) ((yR - ystar) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hc_right := (hact ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
    have hc_act : c ∈ sl.active := Finset.mem_filter.mpr ⟨hcS, ystar + ε, hc_right⟩
    have hy_lt_yR : ystar + ε < yR := by linarith [min_le_right (δ / 2) ((yR - ystar) / 2)]
    have hmb_le : sl.m b ≤ sl.m c := by
      by_cases hcb : c = b
      · rw [hcb]
      · exact le_of_lt (sl.slope_lt_of_y_lt hcS hb hcb hc_right hyR hy_lt_yR)
    -- Since a = chain[i] and b = chain[i+1] are consecutive, m b ≤ m c < m a forces c = b!
    have hcb : c = b := by
      by_contra hne
      obtain ⟨k, hk, hck⟩ := List.getElem_of_mem ((sl.mem_chain_iff c).mpr hc_act)
      have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt
      have hik : i < k := by
        rcases lt_trichotomy i k with hlt | rfl | hgt
        · exact hlt
        · exact (hca (hck.symm.trans hci)).elim
        · have := hpw k i hk (Nat.lt_of_succ_lt hi) hgt; rw [hci, hck] at this; linarith
      have hkj : k < i + 1 := by
        rcases lt_trichotomy k (i + 1) with hlt | rfl | hgt
        · exact hlt
        · exact (hne (hck.symm.trans hcj)).elim
        · have := hpw (i + 1) k hi hk hgt; rw [hcj, hck] at this; linarith
      omega
    subst hcb
    exact ⟨ystar, le_of_lt hystar_pos, hystar_mem.2, hce⟩

/-- Boundary endpoints of `Slice1D`: `sl.chain[0]` is the unique minimizer at `y_bot` (with
    positive slope), and `sl.chain[r-1]` is the unique minimizer at `y_top` (with negative slope). -/
private theorem Slice1D.chain_endpoints {α : Type*} [DecidableEq α] (sl : Slice1D α) :
    (∃ y_bot : ℝ, sl.h y_bot = 0 ∧
      (0 : ℝ) < sl.m (sl.chain[0]'(by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty)) ∧
      (∀ y : ℝ, 0 ≤ sl.h y → y_bot ≤ y) ∧
      ∀ a ∈ sl.S, sl.eval a y_bot = 0 ↔ a = sl.chain[0]'(by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty)) ∧
    (∃ y_top : ℝ, sl.h y_top = 0 ∧
      sl.m (sl.chain[sl.chain.length - 1]'(by
        have hpos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
        omega)) < (0 : ℝ) ∧
      (∀ y : ℝ, 0 ≤ sl.h y → y ≤ y_top) ∧
      ∀ a ∈ sl.S, sl.eval a y_top = 0 ↔ a = sl.chain[sl.chain.length - 1]'(by
        have hpos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
        omega)) := by
  obtain ⟨y₀, hy₀⟩ := sl.hpos_ex
  have hy₀' : 0 < sl.h y₀ := hy₀
  obtain ⟨M, hM⟩ := sl.hbdd
  have hM' : ∀ y : ℝ, M ≤ |y| → sl.h y < 0 := hM
  let D : Set ℝ := {y : ℝ | 0 ≤ sl.h y}
  have hDne : D.Nonempty := ⟨y₀, le_of_lt hy₀'⟩
  have hDbddBelow : BddBelow D := ⟨-max M 1, fun y hy => by
    change 0 ≤ sl.h y at hy
    by_contra hlt; push Not at hlt
    have habs : M ≤ |y| := by
      have h1 : max M 1 < -y := by linarith
      have h2 : (0 : ℝ) < -y := lt_of_le_of_lt (le_trans zero_le_one (le_max_right M 1)) h1
      rw [abs_of_neg (by linarith)]; linarith [le_max_left M 1]
    linarith [hM' y habs, hy]⟩
  have hDbddAbove : BddAbove D := ⟨max M 1, fun y hy => by
    change 0 ≤ sl.h y at hy
    by_contra hlt; push Not at hlt
    have habs : M ≤ |y| := by
      have h2 : (0 : ℝ) < y := lt_of_le_of_lt (le_trans zero_le_one (le_max_right M 1)) hlt
      rw [abs_of_pos h2]; linarith [le_max_left M 1]
    linarith [hM' y habs, hy]⟩
  have hDclosed : IsClosed D := isClosed_le continuous_const sl.h_continuous
  have hlen_pos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
  constructor
  · let y_bot := sInf D
    have hyb_mem : y_bot ∈ D := hDclosed.csInf_mem hDne hDbddBelow
    have hyb_eq : sl.h y_bot = 0 := by
      by_contra hne
      have hpos : 0 < sl.h y_bot := lt_of_le_of_ne hyb_mem (Ne.symm hne)
      obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp sl.h_continuous y_bot (sl.h y_bot) hpos
      have hmem' : y_bot - δ / 2 ∈ D := by
        have hd := hb (y_bot - δ / 2) (by rw [Real.dist_eq, show y_bot - δ / 2 - y_bot = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
        rw [Real.dist_eq] at hd; change 0 ≤ sl.h (y_bot - δ / 2); linarith [(abs_lt.mp hd).1]
      linarith [csInf_le hDbddBelow hmem']
    obtain ⟨a₀, ha₀, ha₀_eq⟩ := sl.exists_attains y_bot
    rw [hyb_eq] at ha₀_eq
    have ha₀_uniq : ∀ b ∈ sl.S, sl.eval b y_bot = 0 → b = a₀ := by
      intro b hb hbe
      by_contra hba
      have hne : a₀ ≠ b := Ne.symm hba
      have ⟨hpos, _, _⟩ := sl.hgeneric a₀ ha₀ b hb hne y_bot (le_of_eq hyb_eq.symm)
        (ha₀_eq.trans hyb_eq.symm) (hbe.trans hyb_eq.symm)
      have hpos' : 0 < sl.h y_bot := hpos
      linarith
    -- Show a₀ = sl.chain[0] by proving a₀ is strictly active at y_bot + ε for tiny ε > 0!
    have hyb_lt : y_bot < y₀ := lt_of_le_of_ne (csInf_le hDbddBelow (show y₀ ∈ D from le_of_lt hy₀'))
      (fun e => by have : sl.h y₀ = 0 := e ▸ hyb_eq; linarith)
    have hδ_ex : ∀ c ∈ sl.S.erase a₀, ∃ δ > 0, ∀ y', |y' - y_bot| < δ → sl.eval a₀ y' < sl.eval c y' := by
      intro c hc
      have hcS := Finset.mem_of_mem_erase hc
      have hca := (Finset.mem_erase.mp hc).1
      have hgap : 0 < sl.eval c y_bot - sl.eval a₀ y_bot := by
        rw [ha₀_eq, sub_zero]
        exact lt_of_le_of_ne (hyb_eq ▸ sl.h_le hcS y_bot) (fun e => hca (ha₀_uniq c hcS e.symm))
      let den := |sl.m c - sl.m a₀| + 1
      have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a₀)]
      refine ⟨(sl.eval c y_bot - sl.eval a₀ y_bot) / (2 * den), div_pos hgap (by linarith), fun y' hy' => ?_⟩
      have hd : |sl.eval c y' - sl.eval a₀ y' - (sl.eval c y_bot - sl.eval a₀ y_bot)| ≤ |sl.m c - sl.m a₀| * |y' - y_bot| := by
        have : sl.eval c y' - sl.eval a₀ y' - (sl.eval c y_bot - sl.eval a₀ y_bot) = (sl.m c - sl.m a₀) * (y' - y_bot) := by
          dsimp only [Slice1D.eval]; ring
        rw [this, abs_mul]
      have hle1 : |sl.m c - sl.m a₀| * |y' - y_bot| ≤ (sl.eval c y_bot - sl.eval a₀ y_bot) / 2 := by
        have : |sl.m c - sl.m a₀| ≤ den := by dsimp [den]; linarith
        calc |sl.m c - sl.m a₀| * |y' - y_bot| ≤ den * ((sl.eval c y_bot - sl.eval a₀ y_bot) / (2 * den)) :=
              mul_le_mul this (le_of_lt hy') (abs_nonneg _) (le_of_lt hden)
          _ = (sl.eval c y_bot - sl.eval a₀ y_bot) / 2 := by field_simp [ne_of_gt hden]
      linarith [(abs_le.mp hd).1]
    choose δf hδf hδf_ok using hδ_ex
    obtain ⟨δmin, hδmin, hδmin_le⟩ := exists_pos_le_finset_dep (sl.S.erase a₀) δf hδf
    have ha₀_act : ∀ ε : ℝ, 0 < ε → ε < min δmin (y₀ - y_bot) → sl.IsStrictActive a₀ (y_bot + ε) := by
      intro ε hε hε_lt
      have ht0 : 0 < ε / (y₀ - y_bot) := div_pos hε (sub_pos.mpr hyb_lt)
      have ht1 : ε / (y₀ - y_bot) < 1 := (div_lt_one (sub_pos.mpr hyb_lt)).mpr (lt_of_lt_of_le hε_lt (min_le_right _ _))
      have hcomb : (1 - ε / (y₀ - y_bot)) * y_bot + (ε / (y₀ - y_bot)) * y₀ = y_bot + ε := by
        field_simp [ne_of_gt (sub_pos.mpr hyb_lt)]; ring
      have hhpos : 0 < sl.h (y_bot + ε) := by
        have hc := sl.h_concave (y₁ := y_bot) (y₂ := y₀) (le_of_lt ht0) (le_of_lt ht1)
        rw [hcomb, hyb_eq, mul_zero, zero_add] at hc
        linarith [mul_pos ht0 hy₀']
      refine ⟨hhpos, fun c hc hca => hδf_ok c (Finset.mem_erase.mpr ⟨hca, hc⟩) (y_bot + ε) ?_⟩
      rw [show y_bot + ε - y_bot = ε by ring, abs_of_pos hε]
      exact lt_of_lt_of_le (lt_of_lt_of_le hε_lt (min_le_left _ _)) (hδmin_le c (Finset.mem_erase.mpr ⟨hca, hc⟩))
    have ha₀_in : a₀ ∈ sl.active :=
      Finset.mem_filter.mpr ⟨ha₀, y_bot + min δmin (y₀ - y_bot) / 2,
        ha₀_act _ (by linarith [lt_min hδmin (sub_pos.mpr hyb_lt)]) (by linarith [lt_min hδmin (sub_pos.mpr hyb_lt)])⟩
    have ha₀_first : a₀ = sl.chain[0]'hlen_pos := by
      let c0 := sl.chain[0]'hlen_pos
      by_contra hne
      have hc0_act : c0 ∈ sl.active := (sl.mem_chain_iff c0).mp (List.getElem_mem hlen_pos)
      obtain ⟨hc0S, y1, hy1⟩ := Finset.mem_filter.mp hc0_act
      have hy1_gt : y_bot < y1 := lt_of_le_of_ne (csInf_le hDbddBelow (le_of_lt hy1.1))
        (fun e => by rw [← e] at hy1; linarith [hy1.1])
      let ε := min (min δmin (y₀ - y_bot)) (y1 - y_bot) / 2
      have hε : 0 < ε := by
        dsimp [ε]; linarith [lt_min (lt_min hδmin (sub_pos.mpr hyb_lt)) (sub_pos.mpr hy1_gt)]
      have hactL := ha₀_act ε hε (by
        dsimp [ε]; linarith [min_le_left (min δmin (y₀ - y_bot)) (y1 - y_bot),
          lt_min (lt_min hδmin (sub_pos.mpr hyb_lt)) (sub_pos.mpr hy1_gt)])
      have hlt_y : y_bot + ε < y1 := by
        dsimp [ε]; linarith [min_le_right (min δmin (y₀ - y_bot)) (y1 - y_bot),
          lt_min (lt_min hδmin (sub_pos.mpr hyb_lt)) (sub_pos.mpr hy1_gt)]
      have hmc0_lt : sl.m c0 < sl.m a₀ := sl.slope_lt_of_y_lt ha₀ hc0S hne hactL hy1 hlt_y
      obtain ⟨k, hk, hck⟩ := List.getElem_of_mem ((sl.mem_chain_iff a₀).mpr ha₀_in)
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun e => hne (hck.symm.trans (by subst e; rfl)))
      have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt 0 k hlen_pos hk hk_pos
      rw [hck] at hpw; linarith
    have hm0_pos : (0 : ℝ) < sl.m (sl.chain[0]'hlen_pos) := by
      rw [← ha₀_first]
      have h1 : 0 < sl.eval a₀ y₀ := lt_of_lt_of_le hy₀' (sl.h_le ha₀ y₀)
      have hdiff : sl.m a₀ * (y₀ - y_bot) = sl.eval a₀ y₀ - sl.eval a₀ y_bot := by
        dsimp only [Slice1D.eval]; ring
      have hprod : 0 < sl.m a₀ * (y₀ - y_bot) := by linarith
      exact pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hyb_lt))
    refine ⟨y_bot, hyb_eq, hm0_pos, fun y hy => csInf_le hDbddBelow hy,
      fun a ha => ⟨fun heq => (ha₀_uniq a ha heq).trans ha₀_first, fun heq => ?_⟩⟩
    rw [heq, ← ha₀_first]; exact ha₀_eq
  · let y_top := sSup D
    have hyt_mem : y_top ∈ D := hDclosed.csSup_mem hDne hDbddAbove
    have hyt_eq : sl.h y_top = 0 := by
      by_contra hne
      have hpos : 0 < sl.h y_top := lt_of_le_of_ne hyt_mem (Ne.symm hne)
      obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp sl.h_continuous y_top (sl.h y_top) hpos
      have hmem' : y_top + δ / 2 ∈ D := by
        have hd := hb (y_top + δ / 2) (by rw [Real.dist_eq, show y_top + δ / 2 - y_top = δ / 2 by ring, abs_of_pos (by linarith)]; linarith)
        rw [Real.dist_eq] at hd; change 0 ≤ sl.h (y_top + δ / 2); linarith [(abs_lt.mp hd).1]
      linarith [le_csSup hDbddAbove hmem']
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := sl.exists_attains y_top
    rw [hyt_eq] at ha₁_eq
    have ha₁_uniq : ∀ b ∈ sl.S, sl.eval b y_top = 0 → b = a₁ := by
      intro b hb hbe
      by_contra hba
      have hne : a₁ ≠ b := Ne.symm hba
      have ⟨hpos, _, _⟩ := sl.hgeneric a₁ ha₁ b hb hne y_top (le_of_eq hyt_eq.symm)
        (ha₁_eq.trans hyt_eq.symm) (hbe.trans hyt_eq.symm)
      have hpos' : 0 < sl.h y_top := hpos
      linarith
    have hyt_gt : y₀ < y_top := lt_of_le_of_ne (le_csSup hDbddAbove (show y₀ ∈ D from le_of_lt hy₀'))
      (fun e => by have : sl.h y₀ = 0 := e.symm ▸ hyt_eq; linarith)
    have hδ_ex : ∀ c ∈ sl.S.erase a₁, ∃ δ > 0, ∀ y', |y' - y_top| < δ → sl.eval a₁ y' < sl.eval c y' := by
      intro c hc
      have hcS := Finset.mem_of_mem_erase hc
      have hca := (Finset.mem_erase.mp hc).1
      have hgap : 0 < sl.eval c y_top - sl.eval a₁ y_top := by
        rw [ha₁_eq, sub_zero]
        exact lt_of_le_of_ne (hyt_eq ▸ sl.h_le hcS y_top) (fun e => hca (ha₁_uniq c hcS e.symm))
      let den := |sl.m c - sl.m a₁| + 1
      have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (sl.m c - sl.m a₁)]
      refine ⟨(sl.eval c y_top - sl.eval a₁ y_top) / (2 * den), div_pos hgap (by linarith), fun y' hy' => ?_⟩
      have hd : |sl.eval c y' - sl.eval a₁ y' - (sl.eval c y_top - sl.eval a₁ y_top)| ≤ |sl.m c - sl.m a₁| * |y' - y_top| := by
        have : sl.eval c y' - sl.eval a₁ y' - (sl.eval c y_top - sl.eval a₁ y_top) = (sl.m c - sl.m a₁) * (y' - y_top) := by
          dsimp only [Slice1D.eval]; ring
        rw [this, abs_mul]
      have hle1 : |sl.m c - sl.m a₁| * |y' - y_top| ≤ (sl.eval c y_top - sl.eval a₁ y_top) / 2 := by
        have : |sl.m c - sl.m a₁| ≤ den := by dsimp [den]; linarith
        calc |sl.m c - sl.m a₁| * |y' - y_top| ≤ den * ((sl.eval c y_top - sl.eval a₁ y_top) / (2 * den)) :=
              mul_le_mul this (le_of_lt hy') (abs_nonneg _) (le_of_lt hden)
          _ = (sl.eval c y_top - sl.eval a₁ y_top) / 2 := by field_simp [ne_of_gt hden]
      linarith [(abs_le.mp hd).1]
    choose δf hδf hδf_ok using hδ_ex
    obtain ⟨δmin, hδmin, hδmin_le⟩ := exists_pos_le_finset_dep (sl.S.erase a₁) δf hδf
    have ha₁_act : ∀ ε : ℝ, 0 < ε → ε < min δmin (y_top - y₀) → sl.IsStrictActive a₁ (y_top - ε) := by
      intro ε hε hε_lt
      have ht0 : 0 < ε / (y_top - y₀) := div_pos hε (sub_pos.mpr hyt_gt)
      have ht1 : ε / (y_top - y₀) < 1 := (div_lt_one (sub_pos.mpr hyt_gt)).mpr (lt_of_lt_of_le hε_lt (min_le_right _ _))
      have hcomb : (1 - ε / (y_top - y₀)) * y_top + (ε / (y_top - y₀)) * y₀ = y_top - ε := by
        field_simp [ne_of_gt (sub_pos.mpr hyt_gt)]; ring
      have hhpos : 0 < sl.h (y_top - ε) := by
        have hc := sl.h_concave (y₁ := y_top) (y₂ := y₀) (le_of_lt ht0) (le_of_lt ht1)
        rw [hcomb, hyt_eq, mul_zero, zero_add] at hc
        linarith [mul_pos ht0 hy₀']
      refine ⟨hhpos, fun c hc hca => hδf_ok c (Finset.mem_erase.mpr ⟨hca, hc⟩) (y_top - ε) ?_⟩
      rw [show y_top - ε - y_top = -ε by ring, abs_neg, abs_of_pos hε]
      exact lt_of_lt_of_le (lt_of_lt_of_le hε_lt (min_le_left _ _)) (hδmin_le c (Finset.mem_erase.mpr ⟨hca, hc⟩))
    have ha₁_in : a₁ ∈ sl.active :=
      Finset.mem_filter.mpr ⟨ha₁, y_top - min δmin (y_top - y₀) / 2,
        ha₁_act _ (by linarith [lt_min hδmin (sub_pos.mpr hyt_gt)]) (by linarith [lt_min hδmin (sub_pos.mpr hyt_gt)])⟩
    have hlast_lt : sl.chain.length - 1 < sl.chain.length := by omega
    have ha₁_last : a₁ = sl.chain[sl.chain.length - 1]'hlast_lt := by
      let c1 := sl.chain[sl.chain.length - 1]'hlast_lt
      by_contra hne
      have hc1_act : c1 ∈ sl.active := (sl.mem_chain_iff c1).mp (List.getElem_mem hlast_lt)
      obtain ⟨hc1S, y1, hy1⟩ := Finset.mem_filter.mp hc1_act
      have hy1_lt : y1 < y_top := lt_of_le_of_ne (le_csSup hDbddAbove (le_of_lt hy1.1))
        (fun e => by rw [e] at hy1; linarith [hy1.1])
      let ε := min (min δmin (y_top - y₀)) (y_top - y1) / 2
      have hε : 0 < ε := by
        dsimp [ε]; linarith [lt_min (lt_min hδmin (sub_pos.mpr hyt_gt)) (sub_pos.mpr hy1_lt)]
      have hactR := ha₁_act ε hε (by
        dsimp [ε]; linarith [min_le_left (min δmin (y_top - y₀)) (y_top - y1),
          lt_min (lt_min hδmin (sub_pos.mpr hyt_gt)) (sub_pos.mpr hy1_lt)])
      have hlt_y : y1 < y_top - ε := by
        dsimp [ε]; linarith [min_le_right (min δmin (y_top - y₀)) (y_top - y1),
          lt_min (lt_min hδmin (sub_pos.mpr hyt_gt)) (sub_pos.mpr hy1_lt)]
      have hma₁_lt : sl.m a₁ < sl.m c1 := sl.slope_lt_of_y_lt hc1S ha₁ (Ne.symm hne) hy1 hactR hlt_y
      obtain ⟨k, hk, hck⟩ := List.getElem_of_mem ((sl.mem_chain_iff a₁).mpr ha₁_in)
      have hk_lt : k < sl.chain.length - 1 := by
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | heq
        · exact hlt
        · exact (hne (hck.symm.trans (by subst heq; rfl))).elim
      have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt k (sl.chain.length - 1) hk hlast_lt hk_lt
      rw [hck] at hpw; linarith
    have hm1_neg : sl.m (sl.chain[sl.chain.length - 1]'hlast_lt) < 0 := by
      rw [← ha₁_last]
      have h1 : 0 < sl.eval a₁ y₀ := lt_of_lt_of_le hy₀' (sl.h_le ha₁ y₀)
      have hdiff : (-sl.m a₁) * (y_top - y₀) = sl.eval a₁ y₀ - sl.eval a₁ y_top := by
        dsimp only [Slice1D.eval]; ring
      have hprod : 0 < (-sl.m a₁) * (y_top - y₀) := by linarith
      linarith [pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hyt_gt))]
    refine ⟨y_top, hyt_eq, hm1_neg, fun y hy => le_csSup hDbddAbove hy,
      fun a ha => ⟨fun heq => (ha₁_uniq a ha heq).trans ha₁_last, fun heq => ?_⟩⟩
    rw [heq, ← ha₁_last]; exact ha₁_eq

/- --- Section 4C: Schlegel 1D Slices, Euler's Formula, & Maxwell–Cremona Exactness --- -/

private noncomputable def SchlegelLift.sweepVal {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (L : SchlegelLift P F₀) (lam : ℝ) (x : Point3) : ℝ :=
  (L.proj x).1 + lam * (L.proj x).2

private noncomputable def SchlegelLift.sliceSlope {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (L : SchlegelLift P F₀) (lam : ℝ) (F : Finset Point3) : ℝ :=
  L.bF F - lam * L.aF F

private lemma SchlegelLift.ell_on_slice {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (L : SchlegelLift P F₀) (lam t y : ℝ) (F : Finset Point3) :
    L.sliceSlope lam F * y + (L.aF F * t + L.cF F) = L.ell F (t - lam * y, y) := by
  dsimp only [SchlegelLift.sliceSlope, SchlegelLift.ell]; ring

private lemma SchlegelLift.env_concave {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) {q₁ q₂ : ℝ × ℝ} {α : ℝ} (h0a : 0 ≤ α) (ha1 : α ≤ 1) :
    (1 - α) * L.env h0 q₁ + α * L.env h0 q₂ ≤
      L.env h0 ((1 - α) * q₁.1 + α * q₂.1, (1 - α) * q₁.2 + α * q₂.2) := by
  refine (Finset.le_inf'_iff _ _).mpr fun F hF => ?_
  have h1 : L.env h0 q₁ ≤ L.ell F q₁ := Finset.inf'_le (fun G => L.ell G q₁) hF
  have h2 : L.env h0 q₂ ≤ L.ell F q₂ := Finset.inf'_le (fun G => L.ell G q₂) hF
  have haff : L.ell F ((1 - α) * q₁.1 + α * q₂.1, (1 - α) * q₁.2 + α * q₂.2) =
      (1 - α) * L.ell F q₁ + α * L.ell F q₂ := by dsimp only [SchlegelLift.ell]; ring
  rw [haff]; nlinarith

private lemma SchlegelLift.exists_pos_on_slice {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam t : ℝ)
    (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y) :
    ∃ y₀ : ℝ, 0 < L.env h0 (t - lam * y₀, y₀) := by
  obtain ⟨F₁, hF₁⟩ := upper_facets_nonempty P h0 F₀
  obtain ⟨qc, hqc_pos, hqc_strict⟩ := L.exists_strict_interior_point h0 hF₀ hF₁
  have hqc_env : 0 < L.env h0 qc := by
    refine (Finset.lt_inf'_iff _).mpr fun G hG => ?_
    by_cases hGF : G = F₁
    · exact hGF ▸ hqc_pos
    · linarith [hqc_strict G hG hGF]
  let sc := qc.1 + lam * qc.2
  rcases lt_trichotomy sc t with hlt | heq | hgt
  · obtain ⟨y, hyV, hyt⟩ := hR
    let α := (t - sc) / (L.sweepVal lam y - sc)
    have hden : 0 < L.sweepVal lam y - sc := by linarith
    have hα0 : 0 < α := div_pos (by linarith) hden
    have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
    let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj y).1, (1 - α) * qc.2 + α * (L.proj y).2)
    have hsq : q.1 + lam * q.2 = t := by
      have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam y := by
        dsimp only [q, sc, SchlegelLift.sweepVal]; ring
      rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
    have hy_nn : 0 ≤ L.env h0 (L.proj y) := by
      rw [← L.z_eq_env h0 hyV]
      by_cases hyF : y ∈ F₀
      · rw [L.hz_base y hyF]
      · exact le_of_lt (L.hz_int y hyV hyF)
    have hq_pos : 0 < L.env h0 q := by
      have hc := L.env_concave h0 (q₁ := qc) (q₂ := L.proj y) (le_of_lt hα0) (le_of_lt hα1)
      linarith [mul_pos (sub_pos.mpr hα1) hqc_env, mul_nonneg (le_of_lt hα0) hy_nn]
    exact ⟨q.2, by have : (t - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl; rwa [this]⟩
  · exact ⟨qc.2, by have : (t - lam * qc.2, qc.2) = qc := Prod.ext (by dsimp [sc] at heq; linarith) rfl; rwa [this]⟩
  · obtain ⟨x, hxV, hxt⟩ := hL
    let α := (sc - t) / (sc - L.sweepVal lam x)
    have hden : 0 < sc - L.sweepVal lam x := by linarith
    have hα0 : 0 < α := div_pos (by linarith) hden
    have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
    let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj x).1, (1 - α) * qc.2 + α * (L.proj x).2)
    have hsq : q.1 + lam * q.2 = t := by
      have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam x := by
        dsimp only [q, sc, SchlegelLift.sweepVal]; ring
      rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
    have hx_nn : 0 ≤ L.env h0 (L.proj x) := by
      rw [← L.z_eq_env h0 hxV]
      by_cases hxF : x ∈ F₀
      · rw [L.hz_base x hxF]
      · exact le_of_lt (L.hz_int x hxV hxF)
    have hq_pos : 0 < L.env h0 q := by
      have hc := L.env_concave h0 (q₁ := qc) (q₂ := L.proj x) (le_of_lt hα0) (le_of_lt hα1)
      linarith [mul_pos (sub_pos.mpr hα1) hqc_env, mul_nonneg (le_of_lt hα0) hx_nn]
    exact ⟨q.2, by have : (t - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl; rwa [this]⟩

private lemma SchlegelLift.sliceAt_generic {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    (t : ℝ) (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    {F G : Finset Point3} (hF : F ∈ (facets P).erase F₀) (hG : G ∈ (facets P).erase F₀) (hFG : F ≠ G)
    (y : ℝ)
    (hge : 0 ≤ ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀) (fun H => L.sliceSlope lam H * y + (L.aF H * t + L.cF H)))
    (hFeq : L.sliceSlope lam F * y + (L.aF F * t + L.cF F) =
      ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀) (fun H => L.sliceSlope lam H * y + (L.aF H * t + L.cF H)))
    (hGeq : L.sliceSlope lam G * y + (L.aF G * t + L.cF G) =
      ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀) (fun H => L.sliceSlope lam H * y + (L.aF H * t + L.cF H))) :
    0 < ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀) (fun H => L.sliceSlope lam H * y + (L.aF H * t + L.cF H)) ∧
    L.sliceSlope lam F ≠ L.sliceSlope lam G ∧
    ∀ H ∈ (facets P).erase F₀,
      L.sliceSlope lam H * y + (L.aF H * t + L.cF H) =
        ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀) (fun K => L.sliceSlope lam K * y + (L.aF K * t + L.cF K)) →
      H = F ∨ H = G := by
  have heq_fn : ∀ H, L.sliceSlope lam H * y + (L.aF H * t + L.cF H) = L.ell H (t - lam * y, y) :=
    fun H => L.ell_on_slice lam t y H
  have hinf_eq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
      (fun H => L.sliceSlope lam H * y + (L.aF H * t + L.cF H)) = L.env h0 (t - lam * y, y) := by
    dsimp only [SchlegelLift.env]; congr 1; ext H; exact heq_fn H
  rw [hinf_eq] at hge hFeq hGeq ⊢
  rw [heq_fn] at hFeq hGeq
  let q : ℝ × ℝ := (t - lam * y, y)
  have hsq : q.1 + lam * q.2 = t := by dsimp [q]; ring
  have hFm := (Finset.mem_erase.mp hF).2
  have hGm := (Finset.mem_erase.mp hG).2
  have hFsub := ((mem_facets_iff P F).mp hFm).1
  obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_face_inter_proj h0 hF hG q).mp ⟨hge, hFeq, hGeq⟩
  have hFG_card_le : (F ∩ G).card ≤ 2 := facet_inter_card_le_two P h0 hFm hGm hFG
  have hFG_ne : (F ∩ G).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hw1; linarith
  have hFG_ge2 : 2 ≤ (F ∩ G).card := by
    by_contra hlt; push Not at hlt
    have hcard1 : (F ∩ G).card = 1 := by have := Finset.card_pos.mpr hFG_ne; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
    rw [hx_eq, Finset.sum_singleton] at hw1 hq1 hq2
    rw [hw1, one_mul] at hq1 hq2
    have hxV : x ∈ P.vertices := hFsub (Finset.mem_inter.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
    exact hnv x hxV (by dsimp only [SchlegelLift.sweepVal]; rw [hq1, hq2]; exact hsq)
  have hcard2 : (F ∩ G).card = 2 := by omega
  obtain ⟨u, v, huv, hFG_pair⟩ := Finset.card_eq_two.mp hcard2
  have huFG : u ∈ F ∩ G := hFG_pair ▸ Finset.mem_insert_self u {v}
  have hvFG : v ∈ F ∩ G := hFG_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huV : u ∈ P.vertices := hFsub (Finset.mem_inter.mp huFG).1
  have hvV : v ∈ P.vertices := hFsub (Finset.mem_inter.mp hvFG).1
  rw [hFG_pair, Finset.sum_pair huv] at hw1 hq1 hq2
  have hwu_pos : 0 < w u := lt_of_le_of_ne (hw0 u huFG) (fun e => by
    have hwv1 : w v = 1 := by linarith
    rw [← e, hwv1, zero_mul, one_mul, zero_add] at hq1 hq2
    exact hnv v hvV (by dsimp only [SchlegelLift.sweepVal]; rw [hq1, hq2]; exact hsq))
  have hwv_pos : 0 < w v := lt_of_le_of_ne (hw0 v hvFG) (fun e => by
    have hwu1 : w u = 1 := by linarith
    rw [← e, hwu1, zero_mul, one_mul, add_zero] at hq1 hq2
    exact hnv u huV (by dsimp only [SchlegelLift.sweepVal]; rw [hq1, hq2]; exact hsq))
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle0; push Not at hle0
    have h0q : L.env h0 q = 0 := le_antisymm hle0 hge
    have hz_sum : w u * perspMap L.fr u 2 + w v * perspMap L.fr v 2 = 0 := by
      have hFu := (L.hup_eq F hF u huV).mpr (Finset.mem_inter.mp huFG).1
      have hFv := (L.hup_eq F hF v hvV).mpr (Finset.mem_inter.mp hvFG).1
      have hFq : L.ell F q = 0 := hFeq.trans h0q
      dsimp only [SchlegelLift.ell] at hFq
      calc w u * perspMap L.fr u 2 + w v * perspMap L.fr v 2
          = w u * (L.aF F * (L.proj u).1 + L.bF F * (L.proj u).2 + L.cF F) +
            w v * (L.aF F * (L.proj v).1 + L.bF F * (L.proj v).2 + L.cF F) := by rw [hFu, hFv]; rfl
        _ = L.aF F * (w u * (L.proj u).1 + w v * (L.proj v).1) +
            L.bF F * (w u * (L.proj u).2 + w v * (L.proj v).2) + L.cF F * (w u + w v) := by ring
        _ = 0 := by rw [hq1, hq2, hw1, mul_one]; exact hFq
    have hu_nn : 0 ≤ perspMap L.fr u 2 := by
      by_cases hu0 : u ∈ F₀
      · rw [L.hz_base u hu0]
      · exact le_of_lt (L.hz_int u huV hu0)
    have hv_nn : 0 ≤ perspMap L.fr v 2 := by
      by_cases hv0 : v ∈ F₀
      · rw [L.hz_base v hv0]
      · exact le_of_lt (L.hz_int v hvV hv0)
    have huF0 : u ∈ F₀ := by
      by_contra hnot
      have h1 := mul_pos hwu_pos (L.hz_int u huV hnot)
      have h2 := mul_nonneg (le_of_lt hwv_pos) hv_nn
      linarith
    have hvF0 : v ∈ F₀ := by
      by_contra hnot
      have h1 := mul_nonneg (le_of_lt hwu_pos) hu_nn
      have h2 := mul_pos hwv_pos (L.hz_int v hvV hnot)
      linarith
    rcases edge_unique_two_facets P h0 huv hFm hGm hF₀ hFG
      (Finset.mem_inter.mp huFG).1 (Finset.mem_inter.mp hvFG).1
      (Finset.mem_inter.mp huFG).2 (Finset.mem_inter.mp hvFG).2 huF0 hvF0 with h1 | h2
    · exact (Finset.mem_erase.mp hF).1 h1.symm
    · exact (Finset.mem_erase.mp hG).1 h2.symm
  · intro hmeq
    dsimp only [SchlegelLift.sliceSlope] at hmeq
    have hFu := (L.hup_eq F hF u huV).mpr (Finset.mem_inter.mp huFG).1
    have hFv := (L.hup_eq F hF v hvV).mpr (Finset.mem_inter.mp hvFG).1
    have hGu := (L.hup_eq G hG u huV).mpr (Finset.mem_inter.mp huFG).2
    have hGv := (L.hup_eq G hG v hvV).mpr (Finset.mem_inter.mp hvFG).2
    have hdiff_s : (L.aF F - L.aF G) * (L.sweepVal lam v - L.sweepVal lam u) = 0 := by
      dsimp only [SchlegelLift.sweepVal, SchlegelLift.proj]
      have he1 : (L.aF F - L.aF G) * (perspMap L.fr v 0 - perspMap L.fr u 0) +
          (L.bF F - L.bF G) * (perspMap L.fr v 1 - perspMap L.fr u 1) = 0 := by linarith
      have hb : L.bF F - L.bF G = lam * (L.aF F - L.aF G) := by linarith
      rw [hb] at he1; linarith
    have hsne : L.sweepVal lam v - L.sweepVal lam u ≠ 0 :=
      sub_ne_zero.mpr (fun e => huv (hinj hvV huV e).symm)
    have ha_eq : L.aF F = L.aF G := sub_eq_zero.mp ((mul_eq_zero.mp hdiff_s).resolve_right hsne)
    have hb_eq : L.bF F = L.bF G := by rw [ha_eq] at hmeq; linarith
    have hc_eq : L.cF F = L.cF G := by rw [ha_eq, hb_eq] at hFu; linarith
    apply hFG; ext x
    constructor
    · intro hxF
      have hxV := hFsub hxF
      exact (L.hup_eq G hG x hxV).mp (by rw [← ha_eq, ← hb_eq, ← hc_eq]; exact (L.hup_eq F hF x hxV).mpr hxF)
    · intro hxG
      have hxV := ((mem_facets_iff P G).mp hGm).1 hxG
      exact (L.hup_eq F hF x hxV).mp (by rw [ha_eq, hb_eq, hc_eq]; exact (L.hup_eq G hG x hxV).mpr hxG)
  · intro H hH hHeq
    rw [heq_fn] at hHeq
    have hHm := (Finset.mem_erase.mp hH).2
    have hFu := (L.hup_eq F hF u huV).mpr (Finset.mem_inter.mp huFG).1
    have hFv := (L.hup_eq F hF v hvV).mpr (Finset.mem_inter.mp hvFG).1
    have hHu := L.hup_le H hH u huV
    have hHv := L.hup_le H hH v hvV
    let d1 := L.aF H * (L.proj u).1 + L.bF H * (L.proj u).2 + L.cF H - perspMap L.fr u 2
    let d2 := L.aF H * (L.proj v).1 + L.bF H * (L.proj v).2 + L.cF H - perspMap L.fr v 2
    have hd1 : 0 ≤ d1 := by dsimp [d1, SchlegelLift.proj]; linarith
    have hd2 : 0 ≤ d2 := by dsimp [d2, SchlegelLift.proj]; linarith
    have hsum_eq : w u * d1 + w v * d2 = 0 := by
      have hHq_eq : L.ell H q = L.ell F q := hHeq.trans hFeq.symm
      dsimp only [SchlegelLift.ell] at hHq_eq
      have h1 : w u * (L.aF H * (L.proj u).1 + L.bF H * (L.proj u).2 + L.cF H) +
          w v * (L.aF H * (L.proj v).1 + L.bF H * (L.proj v).2 + L.cF H) = L.aF H * q.1 + L.bF H * q.2 + L.cF H := by
        calc _ = L.aF H * (w u * (L.proj u).1 + w v * (L.proj v).1) +
                 L.bF H * (w u * (L.proj u).2 + w v * (L.proj v).2) + L.cF H * (w u + w v) := by ring
          _ = L.aF H * q.1 + L.bF H * q.2 + L.cF H := by rw [hq1, hq2, hw1, mul_one]
      have h2 : w u * perspMap L.fr u 2 + w v * perspMap L.fr v 2 = L.aF F * q.1 + L.bF F * q.2 + L.cF F := by
        calc _ = w u * (L.aF F * (L.proj u).1 + L.bF F * (L.proj u).2 + L.cF F) +
                 w v * (L.aF F * (L.proj v).1 + L.bF F * (L.proj v).2 + L.cF F) := by rw [hFu, hFv]; rfl
          _ = L.aF F * (w u * (L.proj u).1 + w v * (L.proj v).1) +
              L.bF F * (w u * (L.proj u).2 + w v * (L.proj v).2) + L.cF F * (w u + w v) := by ring
          _ = L.aF F * q.1 + L.bF F * q.2 + L.cF F := by rw [hq1, hq2, hw1, mul_one]
      dsimp only [d1, d2]; linarith
    have hd1z : d1 = 0 := by
      have hm1 : 0 ≤ w u * d1 := mul_nonneg (le_of_lt hwu_pos) hd1
      have hm2 : 0 ≤ w v * d2 := mul_nonneg (le_of_lt hwv_pos) hd2
      exact (mul_eq_zero.mp (show w u * d1 = 0 by linarith)).resolve_left (ne_of_gt hwu_pos)
    have hd2z : d2 = 0 := by
      have hm1 : 0 ≤ w u * d1 := mul_nonneg (le_of_lt hwu_pos) hd1
      have hm2 : 0 ≤ w v * d2 := mul_nonneg (le_of_lt hwv_pos) hd2
      exact (mul_eq_zero.mp (show w v * d2 = 0 by linarith)).resolve_left (ne_of_gt hwv_pos)
    have huH : u ∈ H := (L.hup_eq H hH u huV).mp (by dsimp [d1, SchlegelLift.proj] at hd1z; linarith)
    have hvH : v ∈ H := (L.hup_eq H hH v hvV).mp (by dsimp [d2, SchlegelLift.proj] at hd2z; linarith)
    exact edge_unique_two_facets P h0 huv hFm hGm hHm hFG
      (Finset.mem_inter.mp huFG).1 (Finset.mem_inter.mp hvFG).1
      (Finset.mem_inter.mp huFG).2 (Finset.mem_inter.mp hvFG).2 huH hvH

/-- Construct a `Slice1D` at any non-vertex sweep coordinate `t` strictly between min and max. -/
private noncomputable def SchlegelLift.sliceAt {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    (t : ℝ)
    (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t) : Slice1D (Finset Point3) where
  S := (facets P).erase F₀
  hSne := upper_facets_nonempty P h0 F₀
  m := L.sliceSlope lam
  k := fun F => L.aF F * t + L.cF F
  hpos_ex := by
    obtain ⟨y₀, hy₀⟩ := L.exists_pos_on_slice h0 hF₀ lam t hL hR
    refine ⟨y₀, ?_⟩
    have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
        (fun F => L.sliceSlope lam F * y₀ + (L.aF F * t + L.cF F)) = L.env h0 (t - lam * y₀, y₀) := by
      dsimp only [SchlegelLift.env]; congr 1; ext F; exact L.ell_on_slice lam t y₀ F
    rwa [heq]
  hbdd := by
    let Ptilde := perspPolyhedron L.fr P L.hZ
    let M : ℝ := (∑ u ∈ Ptilde.vertices, ‖u‖) + 1
    refine ⟨M, fun y hy => ?_⟩
    have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
        (fun F => L.sliceSlope lam F * y + (L.aF F * t + L.cF F)) = L.env h0 (t - lam * y, y) := by
      dsimp only [SchlegelLift.env]; congr 1; ext F; exact L.ell_on_slice lam t y F
    rw [heq]
    by_contra hge; push Not at hge
    let u := mk3 (t - lam * y) y 0
    have hu_in : u ∈ convexHull ℝ (Ptilde.vertices : Set Point3) := by
      rw [L.hHull_iff]; refine ⟨by dsimp only [u]; rw [mk3_2], fun F hF => ?_⟩
      dsimp only [u]; rw [mk3_0, mk3_1, mk3_2]
      exact le_trans hge (Finset.inf'_le (fun G => L.ell G (t - lam * y, y)) hF)
    obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hu_in
    have hnorm : ‖u‖ ≤ ∑ v ∈ Ptilde.vertices, ‖v‖ := by
      rw [← hsum]
      calc ‖∑ v ∈ Ptilde.vertices, w v • v‖
          ≤ ∑ v ∈ Ptilde.vertices, ‖w v • v‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Ptilde.vertices, ‖v‖ := Finset.sum_le_sum fun v hv => by
            rw [norm_smul, Real.norm_of_nonneg (hw0 v hv)]
            have hwle : w v ≤ 1 := by
              rw [← hw1]; exact Finset.single_le_sum (fun z hz => hw0 z hz) hv
            nlinarith [norm_nonneg v]
    have hy_le : |y| ≤ ‖u‖ := by
      have h1 : |u 1| ≤ ‖u‖ := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ‖u 1‖ ^ 2 ≤ ∑ i : Fin 3, ‖u i‖ ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg ‖u i‖) (Finset.mem_univ (1 : Fin 3))
        have := Real.le_sqrt_of_sq_le hsq
        rwa [Real.norm_eq_abs] at this
      dsimp only [u] at h1; rwa [mk3_1] at h1
    dsimp only [M] at hy; linarith
  hgeneric := fun _ hF _ hG hFG y hge hFeq hGeq =>
    L.sliceAt_generic h0 hF₀ lam hinj t hnv hF hG hFG y hge hFeq hGeq

/-- Characterization of active upper facets at a non-vertex slice `t`. -/
private lemma SchlegelLift.mem_sliceAt_active_iff {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    (t : ℝ)
    (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    (F : Finset Point3) :
    F ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active ↔
      F ∈ (facets P).erase F₀ ∧ (∃ x ∈ F, L.sweepVal lam x < t) ∧ (∃ y ∈ F, t < L.sweepVal lam y) := by
  let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
  have hS : sl.S = (facets P).erase F₀ := rfl
  have heval : ∀ H y, sl.eval H y = L.ell H (t - lam * y, y) := fun H y => L.ell_on_slice lam t y H
  have hhh : ∀ y, sl.h y = L.env h0 (t - lam * y, y) := fun y => by
    dsimp only [Slice1D.h, SchlegelLift.env]; congr 1; ext H; exact heval H y
  constructor
  · intro hact
    obtain ⟨hF, y, hy⟩ := Finset.mem_filter.mp hact
    rw [hS] at hF
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    have hFeq : L.ell F (t - lam * y, y) = L.env h0 (t - lam * y, y) := by
      rw [← heval, ← hhh]; exact sl.strictActive_attains hF hy
    have hge : 0 ≤ L.env h0 (t - lam * y, y) := by rw [← hhh]; exact le_of_lt hy.1
    obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_face_inter_proj h0 hF hF (t - lam * y, y)).mp ⟨hge, hFeq, hFeq⟩
    rw [Finset.inter_self] at hw0 hw1 hq1 hq2
    have hsum_s : ∑ x ∈ F, w x * L.sweepVal lam x = t := by
      calc ∑ x ∈ F, w x * L.sweepVal lam x
          = (∑ x ∈ F, w x * (L.proj x).1) + lam * (∑ x ∈ F, w x * (L.proj x).2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [SchlegelLift.sweepVal]; ring
        _ = t := by rw [hq1, hq2]; ring
    refine ⟨hF, ?_, ?_⟩
    · by_contra hno; push Not at hno
      have hgt : ∀ x ∈ F, t < L.sweepVal lam x := fun x hx =>
        lt_of_le_of_ne (hno x hx) (Ne.symm (hnv x (hFsub hx)))
      obtain ⟨x₀, hx₀, hw₀⟩ : ∃ x₀ ∈ F, 0 < w x₀ := by
        by_contra h0'; push Not at h0'
        have hz : ∑ x ∈ F, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h0' x hx) (hw0 x hx)
        linarith
      have hlt_sum : ∑ x ∈ F, w x * t < ∑ x ∈ F, w x * L.sweepVal lam x :=
        Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (le_of_lt (hgt x hx)) (hw0 x hx))
          ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hgt x₀ hx₀) hw₀⟩
      rw [← Finset.sum_mul, hw1, one_mul, hsum_s] at hlt_sum
      exact lt_irrefl t hlt_sum
    · by_contra hno; push Not at hno
      have hlt : ∀ x ∈ F, L.sweepVal lam x < t := fun x hx =>
        lt_of_le_of_ne (hno x hx) (hnv x (hFsub hx))
      obtain ⟨x₀, hx₀, hw₀⟩ : ∃ x₀ ∈ F, 0 < w x₀ := by
        by_contra h0'; push Not at h0'
        have hz : ∑ x ∈ F, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h0' x hx) (hw0 x hx)
        linarith
      have hlt_sum : ∑ x ∈ F, w x * L.sweepVal lam x < ∑ x ∈ F, w x * t :=
        Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (le_of_lt (hlt x hx)) (hw0 x hx))
          ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hlt x₀ hx₀) hw₀⟩
      rw [← Finset.sum_mul, hw1, one_mul, hsum_s] at hlt_sum
      exact lt_irrefl t hlt_sum
  · rintro ⟨hF, ⟨x, hxF, hxt⟩, ⟨y, hyF, hyt⟩⟩
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    obtain ⟨qc, hqc_pos, hqc_strict⟩ := L.exists_strict_interior_point h0 hF₀ hF
    let sc := qc.1 + lam * qc.2
    have hmk_act : ∀ q : ℝ × ℝ, q.1 + lam * q.2 = t → 0 < L.ell F q →
        (∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q < L.ell G q) → F ∈ sl.active := by
      intro q hsq hpos hstr
      have hqeq : (t - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
      refine Finset.mem_filter.mpr ⟨hF, q.2, ?_, ?_⟩
      · rw [hhh, hqeq]
        refine (Finset.lt_inf'_iff _).mpr fun G hG => ?_
        by_cases hGF : G = F
        · exact hGF ▸ hpos
        · linarith [hstr G hG hGF]
      · intro G hG hGF; rw [heval, heval, hqeq]; exact hstr G hG hGF
    rcases lt_trichotomy sc t with hlt | heq | hgt
    · let α := (t - sc) / (L.sweepVal lam y - sc)
      have hden : 0 < L.sweepVal lam y - sc := by linarith
      have hα0 : 0 < α := div_pos (by linarith) hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj y).1, (1 - α) * qc.2 + α * (L.proj y).2)
      have hsq : q.1 + lam * q.2 = t := by
        have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam y := by
          dsimp only [q, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
      have haff : ∀ G, L.ell G q = (1 - α) * L.ell G qc + α * L.ell G (L.proj y) := fun G => by
        dsimp only [SchlegelLift.ell, q]; ring
      have hy_z : L.ell F (L.proj y) = perspMap L.fr y 2 := ((L.hup_eq F hF y (hFsub hyF)).mpr hyF).symm
      have hy_nn : 0 ≤ perspMap L.fr y 2 := by
        by_cases hy0 : y ∈ F₀
        · rw [L.hz_base y hy0]
        · exact le_of_lt (L.hz_int y (hFsub hyF) hy0)
      refine hmk_act q hsq ?_ ?_
      · rw [haff F, hy_z]; nlinarith [mul_pos (sub_pos.mpr hα1) hqc_pos, mul_nonneg (le_of_lt hα0) hy_nn]
      · intro G hG hGF; rw [haff F, haff G, hy_z]
        have hleG : perspMap L.fr y 2 ≤ L.ell G (L.proj y) := L.hup_le G hG y (hFsub hyF)
        nlinarith [mul_lt_mul_of_pos_left (hqc_strict G hG hGF) (sub_pos.mpr hα1)]
    · exact hmk_act qc heq hqc_pos hqc_strict
    · let α := (sc - t) / (sc - L.sweepVal lam x)
      have hden : 0 < sc - L.sweepVal lam x := by linarith
      have hα0 : 0 < α := div_pos (by linarith) hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj x).1, (1 - α) * qc.2 + α * (L.proj x).2)
      have hsq : q.1 + lam * q.2 = t := by
        have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam x := by
          dsimp only [q, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
      have haff : ∀ G, L.ell G q = (1 - α) * L.ell G qc + α * L.ell G (L.proj x) := fun G => by
        dsimp only [SchlegelLift.ell, q]; ring
      have hx_z : L.ell F (L.proj x) = perspMap L.fr x 2 := ((L.hup_eq F hF x (hFsub hxF)).mpr hxF).symm
      have hx_nn : 0 ≤ perspMap L.fr x 2 := by
        by_cases hx0 : x ∈ F₀
        · rw [L.hz_base x hx0]
        · exact le_of_lt (L.hz_int x (hFsub hxF) hx0)
      refine hmk_act q hsq ?_ ?_
      · rw [haff F, hx_z]; nlinarith [mul_pos (sub_pos.mpr hα1) hqc_pos, mul_nonneg (le_of_lt hα0) hx_nn]
      · intro G hG hGF; rw [haff F, haff G, hx_z]
        have hleG : perspMap L.fr x 2 ≤ L.ell G (L.proj x) := L.hup_le G hG x (hFsub hxF)
        nlinarith [mul_lt_mul_of_pos_left (hqc_strict G hG hGF) (sub_pos.mpr hα1)]

/-- Characterization of ties on `L.sliceAt` in terms of internal edges crossing `t`. -/
private lemma SchlegelLift.sliceAt_tie_iff {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    (t : ℝ)
    (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    {F G : Finset Point3} (hF : F ∈ (facets P).erase F₀) (hG : G ∈ (facets P).erase F₀) (hFG : F ≠ G) :
    (∃ y : ℝ, 0 ≤ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).h y ∧
        (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).eval F y = (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).h y ∧
        (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).eval G y = (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).h y) ↔
      ∃ u ∈ F ∩ G, ∃ v ∈ F ∩ G, L.sweepVal lam u < t ∧ t < L.sweepVal lam v := by
  let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
  have heval : ∀ H y, sl.eval H y = L.ell H (t - lam * y, y) := fun H y => L.ell_on_slice lam t y H
  have hhh : ∀ y, sl.h y = L.env h0 (t - lam * y, y) := fun y => by
    dsimp only [Slice1D.h, SchlegelLift.env]; congr 1; ext H; exact heval H y
  have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
  constructor
  · rintro ⟨y, hge, hFeq, hGeq⟩
    rw [hhh] at hge hFeq hGeq
    rw [heval] at hFeq
    rw [heval] at hGeq
    obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_face_inter_proj h0 hF hG (t - lam * y, y)).mp ⟨hge, hFeq, hGeq⟩
    have hsum_s : ∑ x ∈ F ∩ G, w x * L.sweepVal lam x = t := by
      calc ∑ x ∈ F ∩ G, w x * L.sweepVal lam x
          = (∑ x ∈ F ∩ G, w x * (L.proj x).1) + lam * (∑ x ∈ F ∩ G, w x * (L.proj x).2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [SchlegelLift.sweepVal]; ring
        _ = t := by rw [hq1, hq2]; ring
    have hexL : ∃ u ∈ F ∩ G, L.sweepVal lam u < t := by
      by_contra hno; push Not at hno
      have hgt : ∀ x ∈ F ∩ G, t < L.sweepVal lam x := fun x hx =>
        lt_of_le_of_ne (hno x hx) (Ne.symm (hnv x (hFsub (Finset.mem_inter.mp hx).1)))
      obtain ⟨x₀, hx₀, hw₀⟩ : ∃ x₀ ∈ F ∩ G, 0 < w x₀ := by
        by_contra h0'; push Not at h0'
        have hz : ∑ x ∈ F ∩ G, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h0' x hx) (hw0 x hx)
        linarith
      have hlt_sum : ∑ x ∈ F ∩ G, w x * t < ∑ x ∈ F ∩ G, w x * L.sweepVal lam x :=
        Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (le_of_lt (hgt x hx)) (hw0 x hx))
          ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hgt x₀ hx₀) hw₀⟩
      rw [← Finset.sum_mul, hw1, one_mul, hsum_s] at hlt_sum; exact lt_irrefl t hlt_sum
    have hexR : ∃ v ∈ F ∩ G, t < L.sweepVal lam v := by
      by_contra hno; push Not at hno
      have hlt : ∀ x ∈ F ∩ G, L.sweepVal lam x < t := fun x hx =>
        lt_of_le_of_ne (hno x hx) (hnv x (hFsub (Finset.mem_inter.mp hx).1))
      obtain ⟨x₀, hx₀, hw₀⟩ : ∃ x₀ ∈ F ∩ G, 0 < w x₀ := by
        by_contra h0'; push Not at h0'
        have hz : ∑ x ∈ F ∩ G, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h0' x hx) (hw0 x hx)
        linarith
      have hlt_sum : ∑ x ∈ F ∩ G, w x * L.sweepVal lam x < ∑ x ∈ F ∩ G, w x * t :=
        Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (le_of_lt (hlt x hx)) (hw0 x hx))
          ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hlt x₀ hx₀) hw₀⟩
      rw [← Finset.sum_mul, hw1, one_mul, hsum_s] at hlt_sum; exact lt_irrefl t hlt_sum
    obtain ⟨u, hu, hut⟩ := hexL; obtain ⟨v, hv, hvt⟩ := hexR
    exact ⟨u, hu, v, hv, hut, hvt⟩
  · rintro ⟨u, hu, v, hv, hut, hvt⟩
    have huv : u ≠ v := fun e => by rw [e] at hut; linarith
    have hFm := (Finset.mem_erase.mp hF).2
    have hGm := (Finset.mem_erase.mp hG).2
    have hpair : F ∩ G = {u, v} := (facet_inter_eq_pair_of_mem P h0 hFm hGm hFG huv hu hv).1
    let α := (t - L.sweepVal lam u) / (L.sweepVal lam v - L.sweepVal lam u)
    have hden : 0 < L.sweepVal lam v - L.sweepVal lam u := by linarith
    have hα0 : 0 < α := div_pos (by linarith) hden
    have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
    let q : ℝ × ℝ := ((1 - α) * (L.proj u).1 + α * (L.proj v).1, (1 - α) * (L.proj u).2 + α * (L.proj v).2)
    have hsq : q.1 + lam * q.2 = t := by
      have hlin : q.1 + lam * q.2 = (1 - α) * L.sweepVal lam u + α * L.sweepVal lam v := by
        dsimp only [q, SchlegelLift.sweepVal]; ring
      rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
    have hq_mem : 0 ≤ L.env h0 q ∧ L.ell F q = L.env h0 q ∧ L.ell G q = L.env h0 q := by
      rw [L.mem_face_inter_proj h0 hF hG q]
      refine ⟨fun x => if x = u then 1 - α else α, fun x _ => by dsimp only; split_ifs <;> linarith, ?_, ?_, ?_⟩
      · rw [hpair, Finset.sum_pair huv, if_pos rfl, if_neg huv.symm]; ring
      · rw [hpair, Finset.sum_pair huv]; dsimp only; rw [if_pos rfl, if_neg huv.symm]
      · rw [hpair, Finset.sum_pair huv]; dsimp only; rw [if_pos rfl, if_neg huv.symm]
    have hqeq : (t - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
    exact ⟨q.2, by rw [hhh, hqeq]; exact hq_mem.1,
      by rw [heval, hhh, hqeq]; exact hq_mem.2.1,
      by rw [heval, hhh, hqeq]; exact hq_mem.2.2⟩

/-- `sliceAt.chain` is invariant between any two non-vertex values with the same left/right partition. -/
private lemma SchlegelLift.sliceAt_chain_eq_of_same_cut {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {t₁ t₂ : ℝ}
    (hL₁ : ∃ x ∈ P.vertices, L.sweepVal lam x < t₁) (hR₁ : ∃ y ∈ P.vertices, t₁ < L.sweepVal lam y)
    (hnv₁ : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t₁)
    (hL₂ : ∃ x ∈ P.vertices, L.sweepVal lam x < t₂) (hR₂ : ∃ y ∈ P.vertices, t₂ < L.sweepVal lam y)
    (hnv₂ : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t₂)
    (hcut : ∀ x ∈ P.vertices, L.sweepVal lam x < t₁ ↔ L.sweepVal lam x < t₂) :
    (L.sliceAt h0 hF₀ lam hinj t₁ hL₁ hR₁ hnv₁).chain =
      (L.sliceAt h0 hF₀ lam hinj t₂ hL₂ hR₂ hnv₂).chain := by
  let sl₁ := L.sliceAt h0 hF₀ lam hinj t₁ hL₁ hR₁ hnv₁
  let sl₂ := L.sliceAt h0 hF₀ lam hinj t₂ hL₂ hR₂ hnv₂
  have hact_eq : sl₁.active = sl₂.active := by
    ext F
    rw [L.mem_sliceAt_active_iff, L.mem_sliceAt_active_iff]
    constructor
    · rintro ⟨hF, ⟨x, hx, hxt⟩, ⟨y, hy, hyt⟩⟩
      have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
      refine ⟨hF, ⟨x, hx, (hcut x (hFsub hx)).mp hxt⟩, ⟨y, hy, ?_⟩⟩
      exact lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt hyt) ((hcut y (hFsub hy)).mpr h)))
        (Ne.symm (hnv₂ y (hFsub hy)))
    · rintro ⟨hF, ⟨x, hx, hxt⟩, ⟨y, hy, hyt⟩⟩
      have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
      refine ⟨hF, ⟨x, hx, (hcut x (hFsub hx)).mpr hxt⟩, ⟨y, hy, ?_⟩⟩
      exact lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt hyt) ((hcut y (hFsub hy)).mp h)))
        (Ne.symm (hnv₁ y (hFsub hy)))
  have hm_eq : sl₁.m = sl₂.m := rfl
  dsimp only [Slice1D.chain]
  have himg_eq : sl₁.active.image sl₁.m = sl₂.active.image sl₂.m := by rw [hact_eq, hm_eq]
  rw [himg_eq]
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_reverse, Finset.mem_sort, Finset.mem_image] at hr
  obtain ⟨F, hF2, rfl⟩ := hr
  have hF1 : F ∈ sl₁.active := hact_eq.symm ▸ hF2
  have he1 : sl₁.unslope (sl₂.m F) = F := by rw [← hm_eq]; exact sl₁.unslope_spec hF1
  have he2 : sl₂.unslope (sl₂.m F) = F := sl₂.unslope_spec hF2
  exact he1.trans he2.symm

/- --- Section 4C.2: Vertex-Crossing Contiguous Block & Passing Facets --- -/

/-- Helper: given `v ∈ F ∈ F_up` and `w ∈ F` with `s v < s w` (resp. `s w < s v`),
    for any `δ > 0` there is `ε₀ > 0` such that for all `0 < ε < ε₀`, `F` has a strictly active
    point on `L_{s v + ε}` (resp. `L_{s v - ε}`) within distance `δ` of `L.proj v`. -/
private lemma SchlegelLift.exists_near_strict_active_right {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    {v : Point3} (hv : v ∈ P.vertices) {F : Finset Point3} (hF : F ∈ (facets P).erase F₀)
    (hvF : v ∈ F) {w : Point3} (hwF : w ∈ F) (hvw : L.sweepVal lam v < L.sweepVal lam w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ y : ℝ, |(L.sweepVal lam v + ε - lam * y) - (L.proj v).1| + |y - (L.proj v).2| < δ ∧
        0 < L.env h0 (L.sweepVal lam v + ε - lam * y, y) ∧
        ∀ G ∈ (facets P).erase F₀, G ≠ F →
          L.ell F (L.sweepVal lam v + ε - lam * y, y) < L.ell G (L.sweepVal lam v + ε - lam * y, y) := by
  have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
  obtain ⟨qc, hqc_pos, hqc_strict⟩ := L.exists_strict_interior_point h0 hF₀ hF
  -- Build a strict interior point q1 of F with s(q1) > s(v)!
  have hq1_ex : ∃ q1 : ℝ × ℝ, L.sweepVal lam v < q1.1 + lam * q1.2 ∧
      0 < L.ell F q1 ∧ ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q1 < L.ell G q1 := by
    let sc := qc.1 + lam * qc.2
    by_cases hgt : L.sweepVal lam v < sc
    · exact ⟨qc, hgt, hqc_pos, hqc_strict⟩
    · -- Take (1 - β) qc + β L.proj w with β ∈ (0, 1) close to 1!
      let β := (L.sweepVal lam v + L.sweepVal lam w - 2 * sc) / (2 * (L.sweepVal lam w - sc))
      have hden : 0 < L.sweepVal lam w - sc := by linarith
      have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
      have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let q1 : ℝ × ℝ := ((1 - β) * qc.1 + β * (L.proj w).1, (1 - β) * qc.2 + β * (L.proj w).2)
      have hsq1 : q1.1 + lam * q1.2 = (L.sweepVal lam v + L.sweepVal lam w) / 2 := by
        have hlin : q1.1 + lam * q1.2 = (1 - β) * sc + β * L.sweepVal lam w := by
          dsimp only [q1, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [β]; field_simp [ne_of_gt hden]; ring
      have haff : ∀ G, L.ell G q1 = (1 - β) * L.ell G qc + β * L.ell G (L.proj w) := fun G => by
        dsimp only [SchlegelLift.ell, q1]; ring
      have hwz : L.ell F (L.proj w) = perspMap L.fr w 2 := ((L.hup_eq F hF w (hFsub hwF)).mpr hwF).symm
      have hwnn : 0 ≤ perspMap L.fr w 2 := by
        by_cases hw0 : w ∈ F₀
        · rw [L.hz_base w hw0]
        · exact le_of_lt (L.hz_int w (hFsub hwF) hw0)
      refine ⟨q1, by linarith, ?_, ?_⟩
      · rw [haff F, hwz]; nlinarith [mul_pos (sub_pos.mpr hβ1) hqc_pos, mul_nonneg (le_of_lt hβ0) hwnn]
      · intro G hG hGF; rw [haff F, haff G, hwz]
        have hleG : perspMap L.fr w 2 ≤ L.ell G (L.proj w) := L.hup_le G hG w (hFsub hwF)
        linarith [mul_lt_mul_of_pos_left (hqc_strict G hG hGF) (sub_pos.mpr hβ1), mul_le_mul_of_nonneg_left hleG (le_of_lt hβ0)]
  obtain ⟨q1, hsq1, hq1_pos, hq1_str⟩ := hq1_ex
  let ds := q1.1 + lam * q1.2 - L.sweepVal lam v
  have hds : 0 < ds := sub_pos.mpr hsq1
  let step := |q1.1 - (L.proj v).1| + |q1.2 - (L.proj v).2| + 1
  have hstep : 0 < step := by dsimp [step]; linarith [abs_nonneg (q1.1 - (L.proj v).1), abs_nonneg (q1.2 - (L.proj v).2)]
  let ε₀ := min ds (ds * δ / step)
  have hε₀ : 0 < ε₀ := lt_min hds (div_pos (mul_pos hds hδ) hstep)
  refine ⟨ε₀, hε₀, fun ε hε hε_lt => ?_⟩
  let α := ε / ds
  have hα0 : 0 < α := div_pos hε hds
  have hα1 : α < 1 := (div_lt_one hds).mpr (lt_of_lt_of_le hε_lt (min_le_left _ _))
  let q : ℝ × ℝ := ((1 - α) * (L.proj v).1 + α * q1.1, (1 - α) * (L.proj v).2 + α * q1.2)
  have hsq : q.1 + lam * q.2 = L.sweepVal lam v + ε := by
    have hlin : q.1 + lam * q.2 = (1 - α) * L.sweepVal lam v + α * (q1.1 + lam * q1.2) := by
      dsimp only [q, SchlegelLift.sweepVal]; ring
    rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hds]; dsimp only [ds]; ring
  have hqeq : (L.sweepVal lam v + ε - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
  have hvz : L.ell F (L.proj v) = perspMap L.fr v 2 := ((L.hup_eq F hF v hv).mpr hvF).symm
  have hvnn : 0 ≤ perspMap L.fr v 2 := by
    by_cases hv0 : v ∈ F₀
    · rw [L.hz_base v hv0]
    · exact le_of_lt (L.hz_int v hv hv0)
  have haff : ∀ G, L.ell G q = (1 - α) * L.ell G (L.proj v) + α * L.ell G q1 := fun G => by
    dsimp only [SchlegelLift.ell, q]; ring
  have hq_pos : 0 < L.ell F q := by
    rw [haff F, hvz]; nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hα1)) hvnn, mul_pos hα0 hq1_pos]
  have hq_str : ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q < L.ell G q := by
    intro G hG hGF; rw [haff F, haff G, hvz]
    have hleG : perspMap L.fr v 2 ≤ L.ell G (L.proj v) := L.hup_le G hG v hv
    linarith [mul_lt_mul_of_pos_left (hq1_str G hG hGF) hα0, mul_le_mul_of_nonneg_left hleG (sub_nonneg.mpr (le_of_lt hα1))]
  refine ⟨q.2, ?_, ?_, ?_⟩
  · have hd1 : (L.sweepVal lam v + ε - lam * q.2) - (L.proj v).1 = α * (q1.1 - (L.proj v).1) := by
      have : L.sweepVal lam v + ε - lam * q.2 = q.1 := by linarith
      rw [this]; dsimp only [q]; ring
    have hd2 : q.2 - (L.proj v).2 = α * (q1.2 - (L.proj v).2) := by dsimp only [q]; ring
    rw [hd1, hd2, abs_mul, abs_mul, abs_of_pos hα0]
    have hlt_α : α < δ / step := by
      dsimp only [α]
      have h1 : ε < ds * δ / step := lt_of_lt_of_le hε_lt (min_le_right _ _)
      have h2 := div_lt_div_of_pos_right h1 hds
      rwa [mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hds)] at h2
    have hle_step : |q1.1 - (L.proj v).1| + |q1.2 - (L.proj v).2| < step := by dsimp [step]; linarith
    calc α * |q1.1 - (L.proj v).1| + α * |q1.2 - (L.proj v).2|
        = α * (|q1.1 - (L.proj v).1| + |q1.2 - (L.proj v).2|) := by ring
      _ ≤ α * step := mul_le_mul_of_nonneg_left (le_of_lt hle_step) (le_of_lt hα0)
      _ < (δ / step) * step := mul_lt_mul_of_pos_right hlt_α hstep
      _ = δ := div_mul_cancel₀ _ (ne_of_gt hstep)
  · rw [hqeq]
    refine (Finset.lt_inf'_iff _).mpr fun G hG => ?_
    by_cases hGF : G = F
    · exact hGF ▸ hq_pos
    · linarith [hq_str G hG hGF]
  · intro G hG hGF; rw [hqeq]; exact hq_str G hG hGF

private lemma SchlegelLift.exists_near_strict_active_left {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    {v : Point3} (hv : v ∈ P.vertices) {F : Finset Point3} (hF : F ∈ (facets P).erase F₀)
    (hvF : v ∈ F) {w : Point3} (hwF : w ∈ F) (hwv : L.sweepVal lam w < L.sweepVal lam v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ y : ℝ, |(L.sweepVal lam v - ε - lam * y) - (L.proj v).1| + |y - (L.proj v).2| < δ ∧
        0 < L.env h0 (L.sweepVal lam v - ε - lam * y, y) ∧
        ∀ G ∈ (facets P).erase F₀, G ≠ F →
          L.ell F (L.sweepVal lam v - ε - lam * y, y) < L.ell G (L.sweepVal lam v - ε - lam * y, y) := by
  have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
  obtain ⟨qc, hqc_pos, hqc_strict⟩ := L.exists_strict_interior_point h0 hF₀ hF
  have hq1_ex : ∃ q1 : ℝ × ℝ, q1.1 + lam * q1.2 < L.sweepVal lam v ∧
      0 < L.ell F q1 ∧ ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q1 < L.ell G q1 := by
    let sc := qc.1 + lam * qc.2
    by_cases hlt : sc < L.sweepVal lam v
    · exact ⟨qc, hlt, hqc_pos, hqc_strict⟩
    · let β := (2 * sc - L.sweepVal lam v - L.sweepVal lam w) / (2 * (sc - L.sweepVal lam w))
      have hden : 0 < sc - L.sweepVal lam w := by linarith
      have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
      have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let q1 : ℝ × ℝ := ((1 - β) * qc.1 + β * (L.proj w).1, (1 - β) * qc.2 + β * (L.proj w).2)
      have hsq1 : q1.1 + lam * q1.2 = (L.sweepVal lam v + L.sweepVal lam w) / 2 := by
        have hlin : q1.1 + lam * q1.2 = (1 - β) * sc + β * L.sweepVal lam w := by
          dsimp only [q1, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [β]; field_simp [ne_of_gt hden]; ring
      have haff : ∀ G, L.ell G q1 = (1 - β) * L.ell G qc + β * L.ell G (L.proj w) := fun G => by
        dsimp only [SchlegelLift.ell, q1]; ring
      have hwz : L.ell F (L.proj w) = perspMap L.fr w 2 := ((L.hup_eq F hF w (hFsub hwF)).mpr hwF).symm
      have hwnn : 0 ≤ perspMap L.fr w 2 := by
        by_cases hw0 : w ∈ F₀
        · rw [L.hz_base w hw0]
        · exact le_of_lt (L.hz_int w (hFsub hwF) hw0)
      refine ⟨q1, by linarith, ?_, ?_⟩
      · rw [haff F, hwz]; nlinarith [mul_pos (sub_pos.mpr hβ1) hqc_pos, mul_nonneg (le_of_lt hβ0) hwnn]
      · intro G hG hGF; rw [haff F, haff G, hwz]
        have hleG : perspMap L.fr w 2 ≤ L.ell G (L.proj w) := L.hup_le G hG w (hFsub hwF)
        linarith [mul_lt_mul_of_pos_left (hqc_strict G hG hGF) (sub_pos.mpr hβ1), mul_le_mul_of_nonneg_left hleG (le_of_lt hβ0)]
  obtain ⟨q1, hsq1, hq1_pos, hq1_str⟩ := hq1_ex
  let ds := L.sweepVal lam v - (q1.1 + lam * q1.2)
  have hds : 0 < ds := sub_pos.mpr hsq1
  let step := |q1.1 - (L.proj v).1| + |q1.2 - (L.proj v).2| + 1
  have hstep : 0 < step := by dsimp [step]; linarith [abs_nonneg (q1.1 - (L.proj v).1), abs_nonneg (q1.2 - (L.proj v).2)]
  let ε₀ := min ds (ds * δ / step)
  have hε₀ : 0 < ε₀ := lt_min hds (div_pos (mul_pos hds hδ) hstep)
  refine ⟨ε₀, hε₀, fun ε hε hε_lt => ?_⟩
  let α := ε / ds
  have hα0 : 0 < α := div_pos hε hds
  have hα1 : α < 1 := (div_lt_one hds).mpr (lt_of_lt_of_le hε_lt (min_le_left _ _))
  let q : ℝ × ℝ := ((1 - α) * (L.proj v).1 + α * q1.1, (1 - α) * (L.proj v).2 + α * q1.2)
  have hsq : q.1 + lam * q.2 = L.sweepVal lam v - ε := by
    have hlin : q.1 + lam * q.2 = (1 - α) * L.sweepVal lam v + α * (q1.1 + lam * q1.2) := by
      dsimp only [q, SchlegelLift.sweepVal]; ring
    rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hds]; dsimp only [ds]; ring
  have hqeq : (L.sweepVal lam v - ε - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
  have hvz : L.ell F (L.proj v) = perspMap L.fr v 2 := ((L.hup_eq F hF v hv).mpr hvF).symm
  have hvnn : 0 ≤ perspMap L.fr v 2 := by
    by_cases hv0 : v ∈ F₀
    · rw [L.hz_base v hv0]
    · exact le_of_lt (L.hz_int v hv hv0)
  have haff : ∀ G, L.ell G q = (1 - α) * L.ell G (L.proj v) + α * L.ell G q1 := fun G => by
    dsimp only [SchlegelLift.ell, q]; ring
  have hq_pos : 0 < L.ell F q := by
    rw [haff F, hvz]; nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hα1)) hvnn, mul_pos hα0 hq1_pos]
  have hq_str : ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q < L.ell G q := by
    intro G hG hGF; rw [haff F, haff G, hvz]
    have hleG : perspMap L.fr v 2 ≤ L.ell G (L.proj v) := L.hup_le G hG v hv
    linarith [mul_lt_mul_of_pos_left (hq1_str G hG hGF) hα0, mul_le_mul_of_nonneg_left hleG (sub_nonneg.mpr (le_of_lt hα1))]
  refine ⟨q.2, ?_, ?_, ?_⟩
  · have hd1 : (L.sweepVal lam v - ε - lam * q.2) - (L.proj v).1 = α * (q1.1 - (L.proj v).1) := by
      have : L.sweepVal lam v - ε - lam * q.2 = q.1 := by linarith
      rw [this]; dsimp only [q]; ring
    have hd2 : q.2 - (L.proj v).2 = α * (q1.2 - (L.proj v).2) := by dsimp only [q]; ring
    rw [hd1, hd2, abs_mul, abs_mul, abs_of_pos hα0]
    have hlt_α : α < δ / step := by
      dsimp only [α]
      have h1 : ε < ds * δ / step := lt_of_lt_of_le hε_lt (min_le_right _ _)
      have h2 := div_lt_div_of_pos_right h1 hds
      rwa [mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hds)] at h2
    have hle_step : |q1.1 - (L.proj v).1| + |q1.2 - (L.proj v).2| < step := by dsimp [step]; linarith
    calc α * |q1.1 - (L.proj v).1| + α * |q1.2 - (L.proj v).2|
        = α * (|q1.1 - (L.proj v).1| + |q1.2 - (L.proj v).2|) := by ring
      _ ≤ α * step := mul_le_mul_of_nonneg_left (le_of_lt hle_step) (le_of_lt hα0)
      _ < (δ / step) * step := mul_lt_mul_of_pos_right hlt_α hstep
      _ = δ := div_mul_cancel₀ _ (ne_of_gt hstep)
  · rw [hqeq]
    refine (Finset.lt_inf'_iff _).mpr fun G hG => ?_
    by_cases hGF : G = F
    · exact hGF ▸ hq_pos
    · linarith [hq_str G hG hGF]
  · intro G hG hGF; rw [hqeq]; exact hq_str G hG hGF

/-- Continuity exclusion: near `L.proj v`, NO upper facet `H` with `v ∉ H` can attain `L.env h0`. -/
private lemma SchlegelLift.exists_nonincident_ball {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) {v : Point3} (hv : v ∈ P.vertices) :
    ∃ δ > 0, ∀ q : ℝ × ℝ, |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ →
      ∀ H ∈ (facets P).erase F₀, v ∉ H → L.env h0 q < L.ell H q := by
  have h3 := vertex_in_three_facets P h0 hv
  have hgt : 1 < ((facets P).filter (fun F => v ∈ F)).card := by omega
  obtain ⟨F₁, hF₁, F₂, hF₂, hne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨Fv, hFv, hvFv⟩ : ∃ F ∈ (facets P).erase F₀, v ∈ F := by
    by_cases h1 : F₁ = F₀
    · exact ⟨F₂, Finset.mem_erase.mpr ⟨fun e => hne (h1.trans e.symm), (Finset.mem_filter.mp hF₂).1⟩,
        (Finset.mem_filter.mp hF₂).2⟩
    · exact ⟨F₁, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hF₁).1⟩,
        (Finset.mem_filter.mp hF₁).2⟩
  let Hout := ((facets P).erase F₀).filter (fun H => v ∉ H)
  have hδ_ex : ∀ H ∈ Hout, ∃ δ > 0, ∀ q : ℝ × ℝ, |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ →
      L.ell Fv q < L.ell H q := by
    intro H hH
    obtain ⟨hHm, hvH⟩ := Finset.mem_filter.mp hH
    have hgap : 0 < L.ell H (L.proj v) - L.ell Fv (L.proj v) := by
      have h1 : L.ell Fv (L.proj v) = perspMap L.fr v 2 := ((L.hup_eq Fv hFv v hv).mpr hvFv).symm
      have h2 : perspMap L.fr v 2 < L.ell H (L.proj v) :=
        lt_of_le_of_ne (L.hup_le H hHm v hv) (fun e => hvH ((L.hup_eq H hHm v hv).mp e))
      linarith
    let den := |L.aF H - L.aF Fv| + |L.bF H - L.bF Fv| + 1
    have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (L.aF H - L.aF Fv), abs_nonneg (L.bF H - L.bF Fv)]
    refine ⟨(L.ell H (L.proj v) - L.ell Fv (L.proj v)) / (2 * den), div_pos hgap (by linarith), fun q hq => ?_⟩
    have hdiff : (L.ell H q - L.ell Fv q) - (L.ell H (L.proj v) - L.ell Fv (L.proj v)) =
        (L.aF H - L.aF Fv) * (q.1 - (L.proj v).1) + (L.bF H - L.bF Fv) * (q.2 - (L.proj v).2) := by
      dsimp only [SchlegelLift.ell]; ring
    have hab : |(L.ell H q - L.ell Fv q) - (L.ell H (L.proj v) - L.ell Fv (L.proj v))| ≤
        den * (|q.1 - (L.proj v).1| + |q.2 - (L.proj v).2|) := by
      rw [hdiff]
      have ha_le : |L.aF H - L.aF Fv| ≤ den := by dsimp [den]; linarith [abs_nonneg (L.bF H - L.bF Fv)]
      have hb_le : |L.bF H - L.bF Fv| ≤ den := by dsimp [den]; linarith [abs_nonneg (L.aF H - L.aF Fv)]
      calc |(L.aF H - L.aF Fv) * (q.1 - (L.proj v).1) + (L.bF H - L.bF Fv) * (q.2 - (L.proj v).2)|
          ≤ |(L.aF H - L.aF Fv) * (q.1 - (L.proj v).1)| + |(L.bF H - L.bF Fv) * (q.2 - (L.proj v).2)| := abs_add_le _ _
        _ = |L.aF H - L.aF Fv| * |q.1 - (L.proj v).1| + |L.bF H - L.bF Fv| * |q.2 - (L.proj v).2| := by rw [abs_mul, abs_mul]
        _ ≤ den * |q.1 - (L.proj v).1| + den * |q.2 - (L.proj v).2| :=
            add_le_add (mul_le_mul_of_nonneg_right ha_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hb_le (abs_nonneg _))
        _ = den * (|q.1 - (L.proj v).1| + |q.2 - (L.proj v).2|) := by ring
    have hlt2 : den * (|q.1 - (L.proj v).1| + |q.2 - (L.proj v).2|) < (L.ell H (L.proj v) - L.ell Fv (L.proj v)) / 2 := by
      calc den * (|q.1 - (L.proj v).1| + |q.2 - (L.proj v).2|)
          < den * ((L.ell H (L.proj v) - L.ell Fv (L.proj v)) / (2 * den)) := mul_lt_mul_of_pos_left hq hden
        _ = (L.ell H (L.proj v) - L.ell Fv (L.proj v)) / 2 := by field_simp [ne_of_gt hden]
    linarith [(abs_le.mp hab).1]
  choose δH hδH hδH_ok using hδ_ex
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_le_finset_dep Hout δH hδH
  refine ⟨δ, hδ, fun q hq H hH hvH => ?_⟩
  have hHm : H ∈ Hout := Finset.mem_filter.mpr ⟨hH, hvH⟩
  have hlt := hδH_ok H hHm q (lt_of_lt_of_le hq (hδ_le H hHm))
  exact lt_of_le_of_lt (Finset.inf'_le (fun G => L.ell G q) hFv) hlt

/-- Contiguous-block lemma on the right of `v`: in any slice `t_+` just to the right of `v`,
    no non-incident active facet `H` (`v ∉ H`) has slope strictly between two incident facets `F₁, F₂`. -/
private lemma SchlegelLift.right_block_contiguous {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (t : ℝ) (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    (hjust : ∀ x ∈ P.vertices, L.sweepVal lam x < t ↔ L.sweepVal lam x ≤ L.sweepVal lam v)
    {F₁ F₂ H : Finset Point3}
    (hF₁ : F₁ ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active)
    (hF₂ : F₂ ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active)
    (hH : H ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active)
    (hv1 : v ∈ F₁) (hv2 : v ∈ F₂) (hvH : v ∉ H) :
    ¬ (L.sliceSlope lam F₂ < L.sliceSlope lam H ∧ L.sliceSlope lam H < L.sliceSlope lam F₁) := by
  rintro ⟨hm2, hm1⟩
  have ⟨hF₁er, _, ⟨w₁, hw₁, hw₁t⟩⟩ := (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv F₁).mp hF₁
  have ⟨hF₂er, _, ⟨w₂, hw₂, hw₂t⟩⟩ := (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv F₂).mp hF₂
  have ⟨hHer, _, _⟩ := (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv H).mp hH
  have hF₁sub := ((mem_facets_iff P F₁).mp (Finset.mem_erase.mp hF₁er).2).1
  have hF₂sub := ((mem_facets_iff P F₂).mp (Finset.mem_erase.mp hF₂er).2).1
  have hw₁_gt : L.sweepVal lam v < L.sweepVal lam w₁ :=
    not_le.mp (fun h => not_lt.mpr (le_of_lt hw₁t) ((hjust w₁ (hF₁sub hw₁)).mpr h))
  have hw₂_gt : L.sweepVal lam v < L.sweepVal lam w₂ :=
    not_le.mp (fun h => not_lt.mpr (le_of_lt hw₂t) ((hjust w₂ (hF₂sub hw₂)).mpr h))
  obtain ⟨δ, hδ, hball⟩ := L.exists_nonincident_ball h0 hv
  let δ' := δ / (2 * (|lam| + 1))
  have hδ' : 0 < δ' := div_pos hδ (mul_pos (by norm_num) (by linarith [abs_nonneg lam]))
  obtain ⟨ε₁, hε₁, hact₁⟩ := L.exists_near_strict_active_right h0 hF₀ lam hv hF₁er hv1 hw₁ hw₁_gt hδ'
  obtain ⟨ε₂, hε₂, hact₂⟩ := L.exists_near_strict_active_right h0 hF₀ lam hv hF₂er hv2 hw₂ hw₂_gt hδ'
  have hvt : L.sweepVal lam v < t := (hjust v hv).mpr (le_refl _)
  let ε := min (min ε₁ ε₂) (min (t - L.sweepVal lam v) (δ / 4)) / 2
  have hε : 0 < ε := by
    dsimp [ε]; linarith [lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr hvt) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_le1 : ε < ε₁ := by
    dsimp [ε]; linarith [min_le_left (min ε₁ ε₂) (min (t - L.sweepVal lam v) (δ / 4)),
      min_le_left ε₁ ε₂, lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr hvt) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_le2 : ε < ε₂ := by
    dsimp [ε]; linarith [min_le_left (min ε₁ ε₂) (min (t - L.sweepVal lam v) (δ / 4)),
      min_le_right ε₁ ε₂, lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr hvt) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_lt_tv : ε < t - L.sweepVal lam v := by
    dsimp [ε]; linarith [min_le_right (min ε₁ ε₂) (min (t - L.sweepVal lam v) (δ / 4)),
      min_le_left (t - L.sweepVal lam v) (δ / 4), lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr hvt) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_lt_δ4 : ε < δ / 4 := by
    dsimp [ε]; linarith [min_le_right (min ε₁ ε₂) (min (t - L.sweepVal lam v) (δ / 4)),
      min_le_right (t - L.sweepVal lam v) (δ / 4), lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr hvt) (by linarith : (0 : ℝ) < δ / 4))]
  let t' := L.sweepVal lam v + ε
  have hcut : ∀ x ∈ P.vertices, L.sweepVal lam x < t' ↔ L.sweepVal lam x < t := by
    intro x hx
    rw [hjust x hx]
    constructor
    · intro hlt; by_contra hgt; push Not at hgt
      have hxt : t < L.sweepVal lam x := lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hgt ((hjust x hx).mp h))) (Ne.symm (hnv x hx))
      dsimp [t'] at hlt; linarith
    · intro hle; dsimp [t']; linarith
  have hL' : ∃ x ∈ P.vertices, L.sweepVal lam x < t' := ⟨v, hv, by dsimp [t']; linarith⟩
  have hR' : ∃ y ∈ P.vertices, t' < L.sweepVal lam y := by
    obtain ⟨y, hy, hyt⟩ := hR; exact ⟨y, hy, by dsimp [t']; linarith⟩
  have hnv' : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t' := by
    intro x hx heq
    have hxt : L.sweepVal lam x < t := by dsimp [t'] at heq; linarith
    have hxv : L.sweepVal lam x ≤ L.sweepVal lam v := (hjust x hx).mp hxt
    dsimp [t'] at heq; linarith
  let sl' := L.sliceAt h0 hF₀ lam hinj t' hL' hR' hnv'
  have hH' : H ∈ sl'.active := by
    have hch := L.sliceAt_chain_eq_of_same_cut h0 hF₀ lam hinj hL' hR' hnv' hL hR hnv hcut
    rw [← sl'.mem_chain_iff, hch, Slice1D.mem_chain_iff]; exact hH
  obtain ⟨y₁, hy₁_d, hy₁_pos, hy₁_str⟩ := hact₁ ε hε hε_le1
  obtain ⟨y₂, hy₂_d, hy₂_pos, hy₂_str⟩ := hact₂ ε hε hε_le2
  obtain ⟨_, yH, hyH⟩ := Finset.mem_filter.mp hH'
  have hact1' : sl'.IsStrictActive F₁ y₁ := by
    refine ⟨?_, fun G hG hGF => ?_⟩
    · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * y₁ + (L.aF G * t' + L.cF G))
      have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
          (fun G => L.sliceSlope lam G * y₁ + (L.aF G * t' + L.cF G)) = L.env h0 (t' - lam * y₁, y₁) := by
        dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam t' y₁ G
      rw [heq]; exact hy₁_pos
    · change L.sliceSlope lam F₁ * y₁ + (L.aF F₁ * t' + L.cF F₁) < L.sliceSlope lam G * y₁ + (L.aF G * t' + L.cF G)
      rw [L.ell_on_slice, L.ell_on_slice]; exact hy₁_str G hG hGF
  have hact2' : sl'.IsStrictActive F₂ y₂ := by
    refine ⟨?_, fun G hG hGF => ?_⟩
    · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * y₂ + (L.aF G * t' + L.cF G))
      have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
          (fun G => L.sliceSlope lam G * y₂ + (L.aF G * t' + L.cF G)) = L.env h0 (t' - lam * y₂, y₂) := by
        dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam t' y₂ G
      rw [heq]; exact hy₂_pos
    · change L.sliceSlope lam F₂ * y₂ + (L.aF F₂ * t' + L.cF F₂) < L.sliceSlope lam G * y₂ + (L.aF G * t' + L.cF G)
      rw [L.ell_on_slice, L.ell_on_slice]; exact hy₂_str G hG hGF
  have hHF1 : H ≠ F₁ := fun e => hvH (e ▸ hv1)
  have hHF2 : H ≠ F₂ := fun e => hvH (e ▸ hv2)
  have hy1_lt : y₁ < yH := by
    rcases lt_trichotomy y₁ yH with hlt | rfl | hgt
    · exact hlt
    · linarith [hact1'.2 H hHer hHF1, hyH.2 F₁ hF₁er hHF1.symm]
    · have : L.sliceSlope lam F₁ < L.sliceSlope lam H := sl'.slope_lt_of_y_lt hHer hF₁er hHF1 hyH hact1' hgt
      linarith
  have hyH_lt : yH < y₂ := by
    rcases lt_trichotomy yH y₂ with hlt | rfl | hgt
    · exact hlt
    · linarith [hyH.2 F₂ hF₂er hHF2.symm, hact2'.2 H hHer hHF2]
    · have : L.sliceSlope lam H < L.sliceSlope lam F₂ := sl'.slope_lt_of_y_lt hF₂er hHer hHF2.symm hact2' hyH hgt
      linarith
  have hyH_dist : |yH - (L.proj v).2| < δ' := by
    have h1 : |y₁ - (L.proj v).2| < δ' := by linarith [abs_nonneg ((t' - lam * y₁) - (L.proj v).1)]
    have h2 : |y₂ - (L.proj v).2| < δ' := by linarith [abs_nonneg ((t' - lam * y₂) - (L.proj v).1)]
    rw [abs_lt] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hqH_dist : |(t' - lam * yH) - (L.proj v).1| + |yH - (L.proj v).2| < δ := by
    have hx_diff : (t' - lam * yH) - (L.proj v).1 = ε - lam * (yH - (L.proj v).2) := by
      dsimp only [t', SchlegelLift.sweepVal]; ring
    rw [hx_diff]
    have htri : |ε - lam * (yH - (L.proj v).2)| ≤ |ε| + |lam| * |yH - (L.proj v).2| := by
      calc |ε - lam * (yH - (L.proj v).2)|
          = |ε + (-(lam * (yH - (L.proj v).2)))| := by ring_nf
        _ ≤ |ε| + |-(lam * (yH - (L.proj v).2))| := abs_add_le _ _
        _ = |ε| + |lam| * |yH - (L.proj v).2| := by rw [abs_neg, abs_mul]
    rw [abs_of_pos hε] at htri
    have hmul : (|lam| + 1) * |yH - (L.proj v).2| < δ / 2 := by
      calc (|lam| + 1) * |yH - (L.proj v).2|
          < (|lam| + 1) * δ' := mul_lt_mul_of_pos_left hyH_dist (by linarith [abs_nonneg lam])
        _ = δ / 2 := by dsimp [δ']; field_simp [ne_of_gt (show 0 < |lam| + 1 by linarith [abs_nonneg lam])]
    linarith
  have hH_att : sl'.eval H yH = sl'.h yH := sl'.strictActive_attains hHer hyH
  have hH_att' : L.ell H (t' - lam * yH, yH) = L.env h0 (t' - lam * yH, yH) := by
    have heq : sl'.h yH = L.env h0 (t' - lam * yH, yH) := by
      dsimp only [Slice1D.h, SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam t' yH G
    rw [← heq, ← hH_att]; exact (L.ell_on_slice lam t' yH H).symm
  linarith [hball (t' - lam * yH, yH) hqH_dist H hHer hvH]

/-- Symmetric contiguous-block lemma on the left of `v`. -/
private lemma SchlegelLift.left_block_contiguous {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (t : ℝ) (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    (hjust : ∀ x ∈ P.vertices, t < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x)
    {F₁ F₂ H : Finset Point3}
    (hF₁ : F₁ ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active)
    (hF₂ : F₂ ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active)
    (hH : H ∈ (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active)
    (hv1 : v ∈ F₁) (hv2 : v ∈ F₂) (hvH : v ∉ H) :
    ¬ (L.sliceSlope lam F₂ < L.sliceSlope lam H ∧ L.sliceSlope lam H < L.sliceSlope lam F₁) := by
  rintro ⟨hm2, hm1⟩
  have ⟨hF₁er, ⟨w₁, hw₁, hw₁t⟩, _⟩ := (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv F₁).mp hF₁
  have ⟨hF₂er, ⟨w₂, hw₂, hw₂t⟩, _⟩ := (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv F₂).mp hF₂
  have ⟨hHer, _, _⟩ := (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv H).mp hH
  have hF₁sub := ((mem_facets_iff P F₁).mp (Finset.mem_erase.mp hF₁er).2).1
  have hF₂sub := ((mem_facets_iff P F₂).mp (Finset.mem_erase.mp hF₂er).2).1
  have hw₁_lt : L.sweepVal lam w₁ < L.sweepVal lam v :=
    not_le.mp (fun h => not_lt.mpr (le_of_lt hw₁t) ((hjust w₁ (hF₁sub hw₁)).mpr h))
  have hw₂_lt : L.sweepVal lam w₂ < L.sweepVal lam v :=
    not_le.mp (fun h => not_lt.mpr (le_of_lt hw₂t) ((hjust w₂ (hF₂sub hw₂)).mpr h))
  obtain ⟨δ, hδ, hball⟩ := L.exists_nonincident_ball h0 hv
  let δ' := δ / (2 * (|lam| + 1))
  have hδ' : 0 < δ' := div_pos hδ (mul_pos (by norm_num) (by linarith [abs_nonneg lam]))
  obtain ⟨ε₁, hε₁, hact₁⟩ := L.exists_near_strict_active_left h0 hF₀ lam hv hF₁er hv1 hw₁ hw₁_lt hδ'
  obtain ⟨ε₂, hε₂, hact₂⟩ := L.exists_near_strict_active_left h0 hF₀ lam hv hF₂er hv2 hw₂ hw₂_lt hδ'
  have htv : t < L.sweepVal lam v := (hjust v hv).mpr (le_refl _)
  let ε := min (min ε₁ ε₂) (min (L.sweepVal lam v - t) (δ / 4)) / 2
  have hε : 0 < ε := by
    dsimp [ε]; linarith [lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr htv) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_le1 : ε < ε₁ := by
    dsimp [ε]; linarith [min_le_left (min ε₁ ε₂) (min (L.sweepVal lam v - t) (δ / 4)),
      min_le_left ε₁ ε₂, lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr htv) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_le2 : ε < ε₂ := by
    dsimp [ε]; linarith [min_le_left (min ε₁ ε₂) (min (L.sweepVal lam v - t) (δ / 4)),
      min_le_right ε₁ ε₂, lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr htv) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_lt_vt : ε < L.sweepVal lam v - t := by
    dsimp [ε]; linarith [min_le_right (min ε₁ ε₂) (min (L.sweepVal lam v - t) (δ / 4)),
      min_le_left (L.sweepVal lam v - t) (δ / 4), lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr htv) (by linarith : (0 : ℝ) < δ / 4))]
  have hε_lt_δ4 : ε < δ / 4 := by
    dsimp [ε]; linarith [min_le_right (min ε₁ ε₂) (min (L.sweepVal lam v - t) (δ / 4)),
      min_le_right (L.sweepVal lam v - t) (δ / 4), lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.mpr htv) (by linarith : (0 : ℝ) < δ / 4))]
  let t' := L.sweepVal lam v - ε
  have hcut : ∀ x ∈ P.vertices, L.sweepVal lam x < t' ↔ L.sweepVal lam x < t := by
    intro x hx
    constructor
    · intro hlt; by_contra hge; push Not at hge
      have htx : t < L.sweepVal lam x := lt_of_le_of_ne hge (Ne.symm (hnv x hx))
      have hvx : L.sweepVal lam v ≤ L.sweepVal lam x := (hjust x hx).mp htx
      dsimp [t'] at hlt; linarith
    · intro hlt; dsimp [t']; linarith
  have hL' : ∃ x ∈ P.vertices, L.sweepVal lam x < t' := by
    obtain ⟨x, hx, hxt⟩ := hL; exact ⟨x, hx, by dsimp [t']; linarith⟩
  have hR' : ∃ y ∈ P.vertices, t' < L.sweepVal lam y := ⟨v, hv, by dsimp [t']; linarith⟩
  have hnv' : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t' := by
    intro x hx heq
    have htx : t < L.sweepVal lam x := by dsimp [t'] at heq; linarith
    have hvx : L.sweepVal lam v ≤ L.sweepVal lam x := (hjust x hx).mp htx
    dsimp [t'] at heq; linarith
  let sl' := L.sliceAt h0 hF₀ lam hinj t' hL' hR' hnv'
  have hH' : H ∈ sl'.active := by
    have hch := L.sliceAt_chain_eq_of_same_cut h0 hF₀ lam hinj hL' hR' hnv' hL hR hnv hcut
    rw [← sl'.mem_chain_iff, hch, Slice1D.mem_chain_iff]; exact hH
  obtain ⟨y₁, hy₁_d, hy₁_pos, hy₁_str⟩ := hact₁ ε hε hε_le1
  obtain ⟨y₂, hy₂_d, hy₂_pos, hy₂_str⟩ := hact₂ ε hε hε_le2
  obtain ⟨_, yH, hyH⟩ := Finset.mem_filter.mp hH'
  have hact1' : sl'.IsStrictActive F₁ y₁ := by
    refine ⟨?_, fun G hG hGF => ?_⟩
    · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * y₁ + (L.aF G * t' + L.cF G))
      have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
          (fun G => L.sliceSlope lam G * y₁ + (L.aF G * t' + L.cF G)) = L.env h0 (t' - lam * y₁, y₁) := by
        dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam t' y₁ G
      rw [heq]; exact hy₁_pos
    · change L.sliceSlope lam F₁ * y₁ + (L.aF F₁ * t' + L.cF F₁) < L.sliceSlope lam G * y₁ + (L.aF G * t' + L.cF G)
      rw [L.ell_on_slice, L.ell_on_slice]; exact hy₁_str G hG hGF
  have hact2' : sl'.IsStrictActive F₂ y₂ := by
    refine ⟨?_, fun G hG hGF => ?_⟩
    · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * y₂ + (L.aF G * t' + L.cF G))
      have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
          (fun G => L.sliceSlope lam G * y₂ + (L.aF G * t' + L.cF G)) = L.env h0 (t' - lam * y₂, y₂) := by
        dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam t' y₂ G
      rw [heq]; exact hy₂_pos
    · change L.sliceSlope lam F₂ * y₂ + (L.aF F₂ * t' + L.cF F₂) < L.sliceSlope lam G * y₂ + (L.aF G * t' + L.cF G)
      rw [L.ell_on_slice, L.ell_on_slice]; exact hy₂_str G hG hGF
  have hHF1 : H ≠ F₁ := fun e => hvH (e ▸ hv1)
  have hHF2 : H ≠ F₂ := fun e => hvH (e ▸ hv2)
  have hy1_lt : y₁ < yH := by
    rcases lt_trichotomy y₁ yH with hlt | rfl | hgt
    · exact hlt
    · linarith [hact1'.2 H hHer hHF1, hyH.2 F₁ hF₁er hHF1.symm]
    · have : L.sliceSlope lam F₁ < L.sliceSlope lam H := sl'.slope_lt_of_y_lt hHer hF₁er hHF1 hyH hact1' hgt
      linarith
  have hyH_lt : yH < y₂ := by
    rcases lt_trichotomy yH y₂ with hlt | rfl | hgt
    · exact hlt
    · linarith [hyH.2 F₂ hF₂er hHF2.symm, hact2'.2 H hHer hHF2]
    · have : L.sliceSlope lam H < L.sliceSlope lam F₂ := sl'.slope_lt_of_y_lt hF₂er hHer hHF2.symm hact2' hyH hgt
      linarith
  have hyH_dist : |yH - (L.proj v).2| < δ' := by
    have h1 : |y₁ - (L.proj v).2| < δ' := by linarith [abs_nonneg ((t' - lam * y₁) - (L.proj v).1)]
    have h2 : |y₂ - (L.proj v).2| < δ' := by linarith [abs_nonneg ((t' - lam * y₂) - (L.proj v).1)]
    rw [abs_lt] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hqH_dist : |(t' - lam * yH) - (L.proj v).1| + |yH - (L.proj v).2| < δ := by
    have hx_diff : (t' - lam * yH) - (L.proj v).1 = -ε - lam * (yH - (L.proj v).2) := by
      dsimp only [t', SchlegelLift.sweepVal]; ring
    rw [hx_diff]
    have htri : |-ε - lam * (yH - (L.proj v).2)| ≤ |ε| + |lam| * |yH - (L.proj v).2| := by
      calc |-ε - lam * (yH - (L.proj v).2)|
          = |(-ε) + (-(lam * (yH - (L.proj v).2)))| := by ring_nf
        _ ≤ |-ε| + |-(lam * (yH - (L.proj v).2))| := abs_add_le _ _
        _ = |ε| + |lam| * |yH - (L.proj v).2| := by rw [abs_neg, abs_neg, abs_mul]
    rw [abs_of_pos hε] at htri
    have hmul : (|lam| + 1) * |yH - (L.proj v).2| < δ / 2 := by
      calc (|lam| + 1) * |yH - (L.proj v).2|
          < (|lam| + 1) * δ' := mul_lt_mul_of_pos_left hyH_dist (by linarith [abs_nonneg lam])
        _ = δ / 2 := by dsimp [δ']; field_simp [ne_of_gt (show 0 < |lam| + 1 by linarith [abs_nonneg lam])]
    linarith
  have hH_att : sl'.eval H yH = sl'.h yH := sl'.strictActive_attains hHer hyH
  have hH_att' : L.ell H (t' - lam * yH, yH) = L.env h0 (t' - lam * yH, yH) := by
    have heq : sl'.h yH = L.env h0 (t' - lam * yH, yH) := by
      dsimp only [Slice1D.h, SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam t' yH G
    rw [← heq, ← hH_att]; exact (L.ell_on_slice lam t' yH H).symm
  linarith [hball (t' - lam * yH, yH) hqH_dist H hHer hvH]

/-- Pure list lemma: a nonempty contiguous predicate `p` on a list `l` occupies a single
    index interval `[i₀, i₀ + k)`. -/
private lemma list_contiguous_subblock {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (hne : ∃ x ∈ l, p x)
    (hcontig : ∀ (i j k : ℕ) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
      i < j → j < k → p (l[i]'hi) → p (l[k]'hk) → p (l[j]'hj)) :
    ∃ i₀ k : ℕ, 0 < k ∧ i₀ + k ≤ l.length ∧
      (∀ (j : ℕ) (hj : j < l.length), p (l[j]'hj) ↔ i₀ ≤ j ∧ j < i₀ + k) := by
  let S : Finset ℕ := (Finset.range l.length).filter (fun j => ∃ hj : j < l.length, p (l[j]'hj))
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hpx⟩ := hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hpx⟩⟩
  let i₀ := S.min' hSne
  let i₁ := S.max' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₁_mem : i₁ ∈ S := Finset.max'_mem S hSne
  have hi₀_lt : i₀ < l.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
  have hi₁_lt : i₁ < l.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₁_mem).1
  have hi₀_p : p (l[i₀]'hi₀_lt) := (Finset.mem_filter.mp hi₀_mem).2.2
  have hi₁_p : p (l[i₁]'hi₁_lt) := (Finset.mem_filter.mp hi₁_mem).2.2
  have hle01 : i₀ ≤ i₁ := Finset.min'_le S i₁ hi₁_mem
  refine ⟨i₀, i₁ - i₀ + 1, by omega, by omega, fun j hj => ?_⟩
  constructor
  · intro hpj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hpj⟩
    have h1 : i₀ ≤ j := Finset.min'_le S j hjS
    have h2 : j ≤ i₁ := Finset.le_max' S j hjS
    omega
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt1
    · exact hi₀_p
    · rcases eq_or_lt_of_le (show j ≤ i₁ by omega) with rfl | hlt2
      · exact hi₁_p
      · exact hcontig i₀ j i₁ hi₀_lt hj hi₁_lt hlt1 hlt2 hi₀_p hi₁_p

/-- Cardinality and consecutive-pair count for a contiguous sub-block of a `Nodup` list. -/
private lemma list_subblock_card {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Prop) [DecidablePred p] {i₀ k : ℕ} (hk : i₀ + k ≤ l.length)
    (hiff : ∀ (j : ℕ) (hj : j < l.length), p (l[j]'hj) ↔ i₀ ≤ j ∧ j < i₀ + k) :
    (l.toFinset.filter p).card = k := by
  have himg : l.toFinset.filter p = (Finset.Ico i₀ (i₀ + k)).attach.image
      (fun (j : {x : ℕ // x ∈ Finset.Ico i₀ (i₀ + k)}) => l[j.1]'(lt_of_lt_of_le (Finset.mem_Ico.mp j.2).2 hk)) := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨hxl, hpx⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxl
      exact ⟨j, Finset.mem_Ico.mpr ((hiff j hj).mp hpx), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hjlt : j < l.length := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hk
      exact ⟨List.getElem_mem hjlt, (hiff j hjlt).mpr (Finset.mem_Ico.mp hj)⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
  · omega
  · intro a b hab
    apply Subtype.ext
    exact (List.Nodup.getElem_inj_iff hnd).mp hab

/-- Every internal vertex `v ∉ F₀` is NOT extreme for `L.sweepVal lam`. -/
private lemma SchlegelLift.not_extreme_of_not_mem_base {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) (lam : ℝ) {v : Point3} (hv : v ∈ P.vertices) (hvF0 : v ∉ F₀) :
    (∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v) ∧
    (∃ y ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam y) := by
  have hz_pos : 0 < L.env h0 (L.proj v) := by
    rw [← L.z_eq_env h0 hv]; exact L.hz_int v hv hvF0
  -- Perturb (L.proj v).1 by ±δ while keeping 0 ≤ L.env h0!
  have hδ_ex : ∀ F ∈ (facets P).erase F₀, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      0 < L.ell F ((L.proj v).1 + t, (L.proj v).2) := by
    intro F hF
    have hval_pos : 0 < L.ell F (L.proj v) :=
      lt_of_lt_of_le hz_pos (Finset.inf'_le (fun G => L.ell G (L.proj v)) hF)
    let den := |L.aF F| + 1
    have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (L.aF F)]
    refine ⟨L.ell F (L.proj v) / (2 * den), div_pos hval_pos (by linarith), fun t ht => ?_⟩
    have hd : L.ell F ((L.proj v).1 + t, (L.proj v).2) - L.ell F (L.proj v) = L.aF F * t := by
      dsimp only [SchlegelLift.ell]; ring
    have hbd : |L.aF F * t| ≤ L.ell F (L.proj v) / 2 := by
      rw [abs_mul]
      have ha : |L.aF F| ≤ den := by dsimp [den]; linarith
      calc |L.aF F| * |t| ≤ den * (L.ell F (L.proj v) / (2 * den)) :=
            mul_le_mul ha (le_of_lt ht) (abs_nonneg _) (le_of_lt hden)
        _ = L.ell F (L.proj v) / 2 := by field_simp [ne_of_gt hden]
    linarith [(abs_le.mp hbd).1]
  choose δF hδF hδF_ok using hδ_ex
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_le_finset_dep ((facets P).erase F₀) δF hδF
  let Ptilde := perspPolyhedron L.fr P L.hZ
  have hPV : Ptilde.vertices = P.vertices.image (perspMap L.fr) := rfl
  have hmem_s : ∀ t : ℝ, |t| < δ →
      ∃ w : Point3 → ℝ, (∀ x ∈ P.vertices, 0 ≤ w x) ∧ (∑ x ∈ P.vertices, w x = 1) ∧
        ∑ x ∈ P.vertices, w x * L.sweepVal lam x = L.sweepVal lam v + t := by
    intro t ht
    let u := mk3 ((L.proj v).1 + t) (L.proj v).2 0
    have hu_in : u ∈ convexHull ℝ (Ptilde.vertices : Set Point3) := by
      rw [L.hHull_iff]; refine ⟨by dsimp only [u]; rw [mk3_2], fun F hF => ?_⟩
      dsimp only [u]; rw [mk3_0, mk3_1, mk3_2]
      exact le_of_lt (hδF_ok F hF t (lt_of_lt_of_le ht (hδ_le F hF)))
    obtain ⟨wu, hwu0, hwu1, hwu_sum⟩ := mem_convexHull_finset_iff.mp hu_in
    have hinj_p : Set.InjOn (perspMap L.fr) (P.vertices : Set Point3) := fun a ha b hb hab => by
      have := congrArg (invPerspMap L.fr) hab
      rwa [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ a ha)), invPerspMap_perspMap L.fr (ne_of_gt (L.hZ b hb))] at this
    refine ⟨fun x => wu (perspMap L.fr x), fun x hx => hwu0 _ (by rw [hPV]; exact Finset.mem_image_of_mem _ hx), ?_, ?_⟩
    · rw [hPV, Finset.sum_image (fun a ha b hb hab => hinj_p ha hb hab)] at hwu1; exact hwu1
    · have h0' := congrArg (fun z : Point3 => z 0) hwu_sum
      have h1' := congrArg (fun z : Point3 => z 1) hwu_sum
      rw [point3_sum_apply, hPV, Finset.sum_image (fun a ha b hb hab => hinj_p ha hb hab)] at h0' h1'
      dsimp only [u] at h0' h1'; rw [mk3_0] at h0'; rw [mk3_1] at h1'
      calc ∑ x ∈ P.vertices, wu (perspMap L.fr x) * L.sweepVal lam x
          = (∑ x ∈ P.vertices, (wu (perspMap L.fr x) • perspMap L.fr x) 0) +
            lam * (∑ x ∈ P.vertices, (wu (perspMap L.fr x) • perspMap L.fr x) 1) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by
              change wu (perspMap L.fr x) * ((L.proj x).1 + lam * (L.proj x).2) =
                wu (perspMap L.fr x) * (L.proj x).1 + lam * (wu (perspMap L.fr x) * (L.proj x).2); ring
        _ = ((L.proj v).1 + t) + lam * (L.proj v).2 := by rw [h0', h1']
        _ = L.sweepVal lam v + t := by dsimp only [SchlegelLift.sweepVal]; ring
  constructor
  · obtain ⟨w, hw0, hw1, hsum⟩ := hmem_s (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    by_contra hall; push Not at hall
    have hge : L.sweepVal lam v ≤ ∑ x ∈ P.vertices, w x * L.sweepVal lam x := by
      calc L.sweepVal lam v = ∑ x ∈ P.vertices, w x * L.sweepVal lam v := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ x ∈ P.vertices, w x * L.sweepVal lam x := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hall x hx) (hw0 x hx)
    linarith
  · obtain ⟨w, hw0, hw1, hsum⟩ := hmem_s (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    by_contra hall; push Not at hall
    have hle : ∑ x ∈ P.vertices, w x * L.sweepVal lam x ≤ L.sweepVal lam v := by
      calc ∑ x ∈ P.vertices, w x * L.sweepVal lam x
          ≤ ∑ x ∈ P.vertices, w x * L.sweepVal lam v := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hall x hx) (hw0 x hx)
        _ = L.sweepVal lam v := by rw [← Finset.sum_mul, hw1, one_mul]
    linarith

/-- Contiguous-block + exact internal-edge count on the right of any non-maximum vertex `v`. -/
private lemma SchlegelLift.right_block_and_edges {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (t : ℝ) (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    (hjust : ∀ x ∈ P.vertices, L.sweepVal lam x < t ↔ L.sweepVal lam x ≤ L.sweepVal lam v) :
    let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
    ∃ i₀ k : ℕ, 0 < k ∧ i₀ + k ≤ sl.chain.length ∧
      (∀ (j : ℕ) (hj : j < sl.chain.length), v ∈ sl.chain[j]'hj ↔ i₀ ≤ j ∧ j < i₀ + k) ∧
      (sl.active.filter (fun F => v ∈ F)).card = k ∧
      (P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w ∧
        ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {v, w})).card = k - 1 := by
  intro sl
  have hvt : L.sweepVal lam v < t := (hjust v hv).mpr (le_refl _)
  -- First show ∃ F ∈ sl.active, v ∈ F!
  have hinc_ne : ∃ F ∈ sl.chain, v ∈ F := by
    have ⟨y, hyV, hyt⟩ := hR
    obtain ⟨δ, hδ, hball⟩ := L.exists_nonincident_ball h0 hv
    have hvy : L.sweepVal lam v < L.sweepVal lam y := by linarith
    let step := |(L.proj y).1 - (L.proj v).1| + |(L.proj y).2 - (L.proj v).2| + 1
    have hstep : 0 < step := by dsimp [step]; linarith [abs_nonneg ((L.proj y).1 - (L.proj v).1), abs_nonneg ((L.proj y).2 - (L.proj v).2)]
    let α := min (1 / 2) (min ((t - L.sweepVal lam v) / (L.sweepVal lam y - L.sweepVal lam v)) (δ / step)) / 2
    have hα0 : 0 < α := by
      dsimp [α]; linarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
        (lt_min (div_pos (sub_pos.mpr hvt) (sub_pos.mpr hvy)) (div_pos hδ hstep))]
    have hα1 : α < 1 := by
      dsimp [α]; linarith [min_le_left (1 / 2 : ℝ) (min ((t - L.sweepVal lam v) / (L.sweepVal lam y - L.sweepVal lam v)) (δ / step))]
    let q : ℝ × ℝ := ((1 - α) * (L.proj v).1 + α * (L.proj y).1, (1 - α) * (L.proj v).2 + α * (L.proj y).2)
    have hq_dist : |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ := by
      have h1 : q.1 - (L.proj v).1 = α * ((L.proj y).1 - (L.proj v).1) := by dsimp [q]; ring
      have h2 : q.2 - (L.proj v).2 = α * ((L.proj y).2 - (L.proj v).2) := by dsimp [q]; ring
      rw [h1, h2, abs_mul, abs_mul, abs_of_pos hα0]
      have hα_lt : α < δ / step := by
        dsimp [α]
        have hpos1 := lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
          (lt_min (div_pos (sub_pos.mpr hvt) (sub_pos.mpr hvy)) (div_pos hδ hstep))
        have hle1 : min (1 / 2) (min ((t - L.sweepVal lam v) / (L.sweepVal lam y - L.sweepVal lam v)) (δ / step)) ≤ δ / step :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hle_s : |(L.proj y).1 - (L.proj v).1| + |(L.proj y).2 - (L.proj v).2| < step := by dsimp [step]; linarith
      calc α * |(L.proj y).1 - (L.proj v).1| + α * |(L.proj y).2 - (L.proj v).2|
          = α * (|(L.proj y).1 - (L.proj v).1| + |(L.proj y).2 - (L.proj v).2|) := by ring
        _ ≤ α * step := mul_le_mul_of_nonneg_left (le_of_lt hle_s) (le_of_lt hα0)
        _ < (δ / step) * step := mul_lt_mul_of_pos_right hα_lt hstep
        _ = δ := div_mul_cancel₀ _ (ne_of_gt hstep)
    have hv_nn : 0 ≤ L.env h0 (L.proj v) := by
      rw [← L.z_eq_env h0 hv]
      by_cases h : v ∈ F₀
      · rw [L.hz_base v h]
      · exact le_of_lt (L.hz_int v hv h)
    have hy_nn : 0 ≤ L.env h0 (L.proj y) := by
      rw [← L.z_eq_env h0 hyV]
      by_cases h : y ∈ F₀
      · rw [L.hz_base y h]
      · exact le_of_lt (L.hz_int y hyV h)
    have hq_nn : 0 ≤ L.env h0 q := by
      have hc := L.env_concave h0 (q₁ := L.proj v) (q₂ := L.proj y) (le_of_lt hα0) (le_of_lt hα1)
      nlinarith
    obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_inf' (upper_facets_nonempty P h0 F₀) (fun G => L.ell G q)
    have hvF : v ∈ F := by
      by_contra hvnot
      have hlt := hball q hq_dist F hF hvnot
      change L.env h0 q = L.ell F q at hFeq; linarith
    have hsq_gt : L.sweepVal lam v < q.1 + lam * q.2 := by
      have hlin : q.1 + lam * q.2 = (1 - α) * L.sweepVal lam v + α * L.sweepVal lam y := by
        dsimp only [q, SchlegelLift.sweepVal]; ring
      rw [hlin]; nlinarith
    -- Since q ∈ conv(p '' F) has s(q) > s(v), some w ∈ F has s(w) > s(v), hence > t!
    obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_face_inter_proj h0 hF hF q).mp ⟨hq_nn, hFeq.symm, hFeq.symm⟩
    rw [Finset.inter_self] at hw0 hw1 hq1 hq2
    have hsum_s : ∑ x ∈ F, w x * L.sweepVal lam x = q.1 + lam * q.2 := by
      calc ∑ x ∈ F, w x * L.sweepVal lam x
          = (∑ x ∈ F, w x * (L.proj x).1) + lam * (∑ x ∈ F, w x * (L.proj x).2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [SchlegelLift.sweepVal]; ring
        _ = q.1 + lam * q.2 := by rw [hq1, hq2]
    have hex_w : ∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z := by
      by_contra hno; push Not at hno
      have hle : ∑ x ∈ F, w x * L.sweepVal lam x ≤ L.sweepVal lam v := by
        calc ∑ x ∈ F, w x * L.sweepVal lam x
            ≤ ∑ x ∈ F, w x * L.sweepVal lam v := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hno x hx) (hw0 x hx)
          _ = L.sweepVal lam v := by rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    obtain ⟨z, hzF, hzv⟩ := hex_w
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    have hzt : t < L.sweepVal lam z :=
      lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hzv ((hjust z (hFsub hzF)).mp h))) (Ne.symm (hnv z (hFsub hzF)))
    have hFact : F ∈ sl.active :=
      (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv F).mpr ⟨hF, ⟨v, hvF, hvt⟩, ⟨z, hzF, hzt⟩⟩
    exact ⟨F, (sl.mem_chain_iff F).mpr hFact, hvF⟩
  have hcontig : ∀ (i j m : ℕ) (hi : i < sl.chain.length) (hj : j < sl.chain.length) (hm : m < sl.chain.length),
      i < j → j < m → v ∈ sl.chain[i]'hi → v ∈ sl.chain[m]'hm → v ∈ sl.chain[j]'hj := by
    intro i j m hi hj hm hij hjm hvi hvm
    by_contra hvj
    have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt
    have hm1 : L.sliceSlope lam (sl.chain[j]'hj) < L.sliceSlope lam (sl.chain[i]'hi) := hpw i j hi hj hij
    have hm2 : L.sliceSlope lam (sl.chain[m]'hm) < L.sliceSlope lam (sl.chain[j]'hj) := hpw j m hj hm hjm
    have hact_i : sl.chain[i]'hi ∈ sl.active := (sl.mem_chain_iff _).mp (List.getElem_mem hi)
    have hact_j : sl.chain[j]'hj ∈ sl.active := (sl.mem_chain_iff _).mp (List.getElem_mem hj)
    have hact_m : sl.chain[m]'hm ∈ sl.active := (sl.mem_chain_iff _).mp (List.getElem_mem hm)
    exact L.right_block_contiguous h0 hF₀ lam hinj hv t hL hR hnv hjust hact_i hact_m hact_j hvi hvm hvj ⟨hm2, hm1⟩
  obtain ⟨i₀, k, hk_pos, hk_le, hiff⟩ := list_contiguous_subblock sl.chain (fun F => v ∈ F) hinc_ne hcontig
  have hcard_inc : (sl.active.filter (fun F => v ∈ F)).card = k := by
    have heq_set : sl.chain.toFinset = sl.active := by
      ext F; rw [List.mem_toFinset, sl.mem_chain_iff]
    rw [← heq_set]
    exact list_subblock_card sl.chain sl.chain_nodup (fun F => v ∈ F) hk_le hiff
  -- Biject Finset.Ico i₀ (i₀ + k - 1) with ER_int(v)!
  let ER := P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w ∧
    ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {v, w})
  have hpair_ex : ∀ j (hj : j ∈ Finset.Ico i₀ (i₀ + k - 1)),
      ∃ w ∈ ER, (sl.chain[j]'(by have := (Finset.mem_Ico.mp hj).2; omega)) ∩
        (sl.chain[j + 1]'(by have := (Finset.mem_Ico.mp hj).2; omega)) = {v, w} := by
    intro j hj
    have hj_lt : j + 1 < sl.chain.length := by have := (Finset.mem_Ico.mp hj).2; omega
    have hj0_lt : j < sl.chain.length := Nat.lt_of_succ_lt hj_lt
    let F := sl.chain[j]'hj0_lt
    let G := sl.chain[j + 1]'hj_lt
    have hFact : F ∈ sl.active := (sl.mem_chain_iff F).mp (List.getElem_mem hj0_lt)
    have hGact : G ∈ sl.active := (sl.mem_chain_iff G).mp (List.getElem_mem hj_lt)
    have hFer : F ∈ (facets P).erase F₀ := (Finset.mem_filter.mp hFact).1
    have hGer : G ∈ (facets P).erase F₀ := (Finset.mem_filter.mp hGact).1
    have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt j (j + 1) hj0_lt hj_lt (Nat.lt_succ_self j)
    have hFG : F ≠ G := fun e => by dsimp only [F, G] at e; rw [e] at hpw; exact lt_irrefl _ hpw
    have htie := (sl.tie_iff_consecutive hFer hGer hpw).mpr ⟨j, hj_lt, rfl, rfl⟩
    obtain ⟨u, huFG, w, hwFG, hut, hwt⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj t hL hR hnv hFer hGer hFG).mp htie
    have hvF : v ∈ F := (hiff j hj0_lt).mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩
    have hvG : v ∈ G := (hiff (j + 1) hj_lt).mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, by have := (Finset.mem_Ico.mp hj).2; omega⟩
    have hvFG : v ∈ F ∩ G := Finset.mem_inter.mpr ⟨hvF, hvG⟩
    have hvw : v ≠ w := fun e => by rw [e] at hvt; linarith
    have hpair := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hFer).2
      (Finset.mem_erase.mp hGer).2 hFG hvw hvFG hwFG).1
    have hwV : w ∈ P.vertices := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hFer).2).1 (Finset.mem_inter.mp hwFG).1
    exact ⟨w, Finset.mem_filter.mpr ⟨hwV, by linarith, F, hFer, G, hGer, hFG, hpair⟩, hpair⟩
  choose f_w hf_w hf_pair using hpair_ex
  have hER_eq : ER = (Finset.Ico i₀ (i₀ + k - 1)).attach.image (fun j => f_w j.1 j.2) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro hw
      obtain ⟨hwV, hvw, F, hFer, G, hGer, hFG, hpair⟩ := Finset.mem_filter.mp hw
      have hwt : t < L.sweepVal lam w :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvw ((hjust w hwV).mp h))) (Ne.symm (hnv w hwV))
      have hvFG : v ∈ F ∩ G := hpair ▸ Finset.mem_insert_self v {w}
      have hwFG : w ∈ F ∩ G := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      have htie := (L.sliceAt_tie_iff h0 hF₀ lam hinj t hL hR hnv hFer hGer hFG).mpr ⟨v, hvFG, w, hwFG, hvt, hwt⟩
      obtain ⟨y, hy0, hyF, hyG⟩ := htie
      have hne_m : sl.m F ≠ sl.m G := (sl.hgeneric F hFer G hGer hFG y hy0 hyF hyG).2.1
      have hex_j : ∃ (j : ℕ) (hj : j + 1 < sl.chain.length),
          (sl.chain[j]'(Nat.lt_of_succ_lt hj) = F ∧ sl.chain[j + 1]'hj = G) ∨
          (sl.chain[j]'(Nat.lt_of_succ_lt hj) = G ∧ sl.chain[j + 1]'hj = F) := by
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · obtain ⟨j, hj, h1, h2⟩ := (sl.tie_iff_consecutive hGer hFer hlt).mp ⟨y, hy0, hyG, hyF⟩
          exact ⟨j, hj, Or.inr ⟨h1, h2⟩⟩
        · obtain ⟨j, hj, h1, h2⟩ := (sl.tie_iff_consecutive hFer hGer hgt).mp ⟨y, hy0, hyF, hyG⟩
          exact ⟨j, hj, Or.inl ⟨h1, h2⟩⟩
      obtain ⟨j, hj, hcase⟩ := hex_j
      have hv_j : v ∈ sl.chain[j]'(Nat.lt_of_succ_lt hj) := by
        rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact (Finset.mem_inter.mp hvFG).1
        · exact (Finset.mem_inter.mp hvFG).2
      have hv_j1 : v ∈ sl.chain[j + 1]'hj := by
        rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · exact (Finset.mem_inter.mp hvFG).2
        · exact (Finset.mem_inter.mp hvFG).1
      have hj_lo : i₀ ≤ j := ((hiff j (Nat.lt_of_succ_lt hj)).mp hv_j).1
      have hj_hi : j + 1 < i₀ + k := ((hiff (j + 1) hj).mp hv_j1).2
      have hj_mem : j ∈ Finset.Ico i₀ (i₀ + k - 1) := Finset.mem_Ico.mpr ⟨hj_lo, by omega⟩
      refine ⟨j, hj_mem, ?_⟩
      have hp1 := hf_pair j hj_mem
      have hp2 : sl.chain[j]'(Nat.lt_of_succ_lt hj) ∩ sl.chain[j + 1]'hj = {v, w} := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hpair]
        · rw [h1, h2, Finset.inter_comm, hpair]
      have hpair_eq : ({v, f_w j hj_mem} : Finset Point3) = {v, w} := hp1.symm.trans hp2
      have hfw_ne : f_w j hj_mem ≠ v := fun e => by
        have := (Finset.mem_filter.mp (hf_w j hj_mem)).2.1; rw [e] at this; exact lt_irrefl _ this
      have hmem_w : f_w j hj_mem ∈ ({v, w} : Finset Point3) := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_w
      exact hmem_w.resolve_left hfw_ne
    · rintro ⟨j, hj, rfl⟩; exact hf_w j hj
  have hcard_ER : ER.card = k - 1 := by
    rw [hER_eq, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
    · omega
    · intro a b hab
      apply Subtype.ext
      by_contra hne
      have ha_lt : a.1 + 1 < sl.chain.length := by have := (Finset.mem_Ico.mp a.2).2; omega
      have hb_lt : b.1 + 1 < sl.chain.length := by have := (Finset.mem_Ico.mp b.2).2; omega
      let Fa := sl.chain[a.1]'(Nat.lt_of_succ_lt ha_lt)
      let Ga := sl.chain[a.1 + 1]'ha_lt
      let Fb := sl.chain[b.1]'(Nat.lt_of_succ_lt hb_lt)
      let Gb := sl.chain[b.1 + 1]'hb_lt
      have hpa := hf_pair a.1 a.2
      have hpb := hf_pair b.1 b.2
      dsimp only at hab
      rw [hab] at hpa
      have hw_ne : v ≠ f_w b.1 b.2 := fun e => by
        have := (Finset.mem_filter.mp (hf_w b.1 b.2)).2.1; rw [e] at this; exact lt_irrefl _ this
      have hFa_m : Fa ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Fa).mp (List.getElem_mem _))).1).2
      have hGa_m : Ga ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Ga).mp (List.getElem_mem _))).1).2
      have hFb_m : Fb ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Fb).mp (List.getElem_mem _))).1).2
      have hGb_m : Gb ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Gb).mp (List.getElem_mem _))).1).2
      have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt
      have hFaGa : Fa ≠ Ga := fun e => by
        have hlt := hpw a.1 (a.1 + 1) (Nat.lt_of_succ_lt ha_lt) ha_lt (Nat.lt_succ_self a.1)
        dsimp only [Fa, Ga] at e; rw [e] at hlt; exact lt_irrefl _ hlt
      have hFb_in : Fb = Fa ∨ Fb = Ga := edge_unique_two_facets P h0 hw_ne hFa_m hGa_m hFb_m hFaGa
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self v _)).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self v _)).2
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_self v _)).1
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      have hGb_in : Gb = Fa ∨ Gb = Ga := edge_unique_two_facets P h0 hw_ne hFa_m hGa_m hGb_m hFaGa
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self v _)).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self v _)).2
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_self v _)).2
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      have hFbGb : sl.m Gb < sl.m Fb := hpw b.1 (b.1 + 1) _ _ (Nat.lt_succ_self b.1)
      have hFaGa_m : sl.m Ga < sl.m Fa := hpw a.1 (a.1 + 1) _ _ (Nat.lt_succ_self a.1)
      have hFb_eq : Fb = Fa := by
        rcases hFb_in with h1 | h1
        · exact h1
        · rcases hGb_in with h2 | h2
          · rw [h1, h2] at hFbGb; linarith
          · rw [h1, h2] at hFbGb; exact (lt_irrefl _ hFbGb).elim
      exact hne ((List.Nodup.getElem_inj_iff sl.chain_nodup).mp hFb_eq).symm
  exact ⟨i₀, k, hk_pos, hk_le, hiff, hcard_inc, hcard_ER⟩

/-- Symmetric contiguous-block lemma on the left of any non-minimum vertex `v`. -/
private lemma SchlegelLift.left_block_and_edges {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (t : ℝ) (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    (hjust : ∀ x ∈ P.vertices, t < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x) :
    let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
    ∃ i₀ k : ℕ, 0 < k ∧ i₀ + k ≤ sl.chain.length ∧
      (∀ (j : ℕ) (hj : j < sl.chain.length), v ∈ sl.chain[j]'hj ↔ i₀ ≤ j ∧ j < i₀ + k) ∧
      (sl.active.filter (fun F => v ∈ F)).card = k ∧
      (P.vertices.filter (fun u => L.sweepVal lam u < L.sweepVal lam v ∧
        ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {u, v})).card = k - 1 := by
  intro sl
  have htv : t < L.sweepVal lam v := (hjust v hv).mpr (le_refl _)
  have hinc_ne : ∃ F ∈ sl.chain, v ∈ F := by
    have ⟨x, hxV, hxt⟩ := hL
    obtain ⟨δ, hδ, hball⟩ := L.exists_nonincident_ball h0 hv
    have hxv : L.sweepVal lam x < L.sweepVal lam v := by linarith
    let step := |(L.proj x).1 - (L.proj v).1| + |(L.proj x).2 - (L.proj v).2| + 1
    have hstep : 0 < step := by dsimp [step]; linarith [abs_nonneg ((L.proj x).1 - (L.proj v).1), abs_nonneg ((L.proj x).2 - (L.proj v).2)]
    let α := min (1 / 2) (min ((L.sweepVal lam v - t) / (L.sweepVal lam v - L.sweepVal lam x)) (δ / step)) / 2
    have hα0 : 0 < α := by
      dsimp [α]; linarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
        (lt_min (div_pos (sub_pos.mpr htv) (sub_pos.mpr hxv)) (div_pos hδ hstep))]
    have hα1 : α < 1 := by
      dsimp [α]; linarith [min_le_left (1 / 2 : ℝ) (min ((L.sweepVal lam v - t) / (L.sweepVal lam v - L.sweepVal lam x)) (δ / step))]
    let q : ℝ × ℝ := ((1 - α) * (L.proj v).1 + α * (L.proj x).1, (1 - α) * (L.proj v).2 + α * (L.proj x).2)
    have hq_dist : |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ := by
      have h1 : q.1 - (L.proj v).1 = α * ((L.proj x).1 - (L.proj v).1) := by dsimp [q]; ring
      have h2 : q.2 - (L.proj v).2 = α * ((L.proj x).2 - (L.proj v).2) := by dsimp [q]; ring
      rw [h1, h2, abs_mul, abs_mul, abs_of_pos hα0]
      have hα_lt : α < δ / step := by
        dsimp [α]
        have hpos1 := lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
          (lt_min (div_pos (sub_pos.mpr htv) (sub_pos.mpr hxv)) (div_pos hδ hstep))
        have hle1 : min (1 / 2) (min ((L.sweepVal lam v - t) / (L.sweepVal lam v - L.sweepVal lam x)) (δ / step)) ≤ δ / step :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hle_s : |(L.proj x).1 - (L.proj v).1| + |(L.proj x).2 - (L.proj v).2| < step := by dsimp [step]; linarith
      calc α * |(L.proj x).1 - (L.proj v).1| + α * |(L.proj x).2 - (L.proj v).2|
          = α * (|(L.proj x).1 - (L.proj v).1| + |(L.proj x).2 - (L.proj v).2|) := by ring
        _ ≤ α * step := mul_le_mul_of_nonneg_left (le_of_lt hle_s) (le_of_lt hα0)
        _ < (δ / step) * step := mul_lt_mul_of_pos_right hα_lt hstep
        _ = δ := div_mul_cancel₀ _ (ne_of_gt hstep)
    have hv_nn : 0 ≤ L.env h0 (L.proj v) := by
      rw [← L.z_eq_env h0 hv]
      by_cases h : v ∈ F₀
      · rw [L.hz_base v h]
      · exact le_of_lt (L.hz_int v hv h)
    have hx_nn : 0 ≤ L.env h0 (L.proj x) := by
      rw [← L.z_eq_env h0 hxV]
      by_cases h : x ∈ F₀
      · rw [L.hz_base x h]
      · exact le_of_lt (L.hz_int x hxV h)
    have hq_nn : 0 ≤ L.env h0 q := by
      have hc := L.env_concave h0 (q₁ := L.proj v) (q₂ := L.proj x) (le_of_lt hα0) (le_of_lt hα1)
      nlinarith
    obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_inf' (upper_facets_nonempty P h0 F₀) (fun G => L.ell G q)
    have hvF : v ∈ F := by
      by_contra hvnot
      have hlt := hball q hq_dist F hF hvnot
      change L.env h0 q = L.ell F q at hFeq; linarith
    have hsq_lt : q.1 + lam * q.2 < L.sweepVal lam v := by
      have hlin : q.1 + lam * q.2 = (1 - α) * L.sweepVal lam v + α * L.sweepVal lam x := by
        dsimp only [q, SchlegelLift.sweepVal]; ring
      rw [hlin]; nlinarith
    obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_face_inter_proj h0 hF hF q).mp ⟨hq_nn, hFeq.symm, hFeq.symm⟩
    rw [Finset.inter_self] at hw0 hw1 hq1 hq2
    have hsum_s : ∑ z ∈ F, w z * L.sweepVal lam z = q.1 + lam * q.2 := by
      calc ∑ z ∈ F, w z * L.sweepVal lam z
          = (∑ z ∈ F, w z * (L.proj z).1) + lam * (∑ z ∈ F, w z * (L.proj z).2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z _ => by dsimp only [SchlegelLift.sweepVal]; ring
        _ = q.1 + lam * q.2 := by rw [hq1, hq2]
    have hex_u : ∃ z ∈ F, L.sweepVal lam z < L.sweepVal lam v := by
      by_contra hno; push Not at hno
      have hge : L.sweepVal lam v ≤ ∑ z ∈ F, w z * L.sweepVal lam z := by
        calc L.sweepVal lam v = ∑ z ∈ F, w z * L.sweepVal lam v := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ z ∈ F, w z * L.sweepVal lam z := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hno z hz) (hw0 z hz)
      linarith
    obtain ⟨z, hzF, hzv⟩ := hex_u
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    have hzt : L.sweepVal lam z < t :=
      lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hzv ((hjust z (hFsub hzF)).mp h))) (hnv z (hFsub hzF))
    have hFact : F ∈ sl.active :=
      (L.mem_sliceAt_active_iff h0 hF₀ lam hinj t hL hR hnv F).mpr ⟨hF, ⟨z, hzF, hzt⟩, ⟨v, hvF, htv⟩⟩
    exact ⟨F, (sl.mem_chain_iff F).mpr hFact, hvF⟩
  have hcontig : ∀ (i j m : ℕ) (hi : i < sl.chain.length) (hj : j < sl.chain.length) (hm : m < sl.chain.length),
      i < j → j < m → v ∈ sl.chain[i]'hi → v ∈ sl.chain[m]'hm → v ∈ sl.chain[j]'hj := by
    intro i j m hi hj hm hij hjm hvi hvm
    by_contra hvj
    have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt
    have hm1 : L.sliceSlope lam (sl.chain[j]'hj) < L.sliceSlope lam (sl.chain[i]'hi) := hpw i j hi hj hij
    have hm2 : L.sliceSlope lam (sl.chain[m]'hm) < L.sliceSlope lam (sl.chain[j]'hj) := hpw j m hj hm hjm
    have hact_i : sl.chain[i]'hi ∈ sl.active := (sl.mem_chain_iff _).mp (List.getElem_mem hi)
    have hact_j : sl.chain[j]'hj ∈ sl.active := (sl.mem_chain_iff _).mp (List.getElem_mem hj)
    have hact_m : sl.chain[m]'hm ∈ sl.active := (sl.mem_chain_iff _).mp (List.getElem_mem hm)
    exact L.left_block_contiguous h0 hF₀ lam hinj hv t hL hR hnv hjust hact_i hact_m hact_j hvi hvm hvj ⟨hm2, hm1⟩
  obtain ⟨i₀, k, hk_pos, hk_le, hiff⟩ := list_contiguous_subblock sl.chain (fun F => v ∈ F) hinc_ne hcontig
  have hcard_inc : (sl.active.filter (fun F => v ∈ F)).card = k := by
    have heq_set : sl.chain.toFinset = sl.active := by ext F; rw [List.mem_toFinset, sl.mem_chain_iff]
    rw [← heq_set]
    exact list_subblock_card sl.chain sl.chain_nodup (fun F => v ∈ F) hk_le hiff
  let EL := P.vertices.filter (fun u => L.sweepVal lam u < L.sweepVal lam v ∧
    ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {u, v})
  have hpair_ex : ∀ j (hj : j ∈ Finset.Ico i₀ (i₀ + k - 1)),
      ∃ u ∈ EL, (sl.chain[j]'(by have := (Finset.mem_Ico.mp hj).2; omega)) ∩
        (sl.chain[j + 1]'(by have := (Finset.mem_Ico.mp hj).2; omega)) = {u, v} := by
    intro j hj
    have hj_lt : j + 1 < sl.chain.length := by have := (Finset.mem_Ico.mp hj).2; omega
    have hj0_lt : j < sl.chain.length := Nat.lt_of_succ_lt hj_lt
    let F := sl.chain[j]'hj0_lt
    let G := sl.chain[j + 1]'hj_lt
    have hFer : F ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((sl.mem_chain_iff F).mp (List.getElem_mem hj0_lt))).1
    have hGer : G ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((sl.mem_chain_iff G).mp (List.getElem_mem hj_lt))).1
    have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt j (j + 1) hj0_lt hj_lt (Nat.lt_succ_self j)
    have hFG : F ≠ G := fun e => by dsimp only [F, G] at e; rw [e] at hpw; exact lt_irrefl _ hpw
    have htie := (sl.tie_iff_consecutive hFer hGer hpw).mpr ⟨j, hj_lt, rfl, rfl⟩
    obtain ⟨u, huFG, _, _, hut, _⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj t hL hR hnv hFer hGer hFG).mp htie
    have hvF : v ∈ F := (hiff j hj0_lt).mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩
    have hvG : v ∈ G := (hiff (j + 1) hj_lt).mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, by have := (Finset.mem_Ico.mp hj).2; omega⟩
    have hvFG : v ∈ F ∩ G := Finset.mem_inter.mpr ⟨hvF, hvG⟩
    have huv : u ≠ v := fun e => by rw [e] at hut; linarith
    have hpair := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hFer).2
      (Finset.mem_erase.mp hGer).2 hFG huv huFG hvFG).1
    have huV : u ∈ P.vertices := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hFer).2).1 (Finset.mem_inter.mp huFG).1
    exact ⟨u, Finset.mem_filter.mpr ⟨huV, by linarith, F, hFer, G, hGer, hFG, hpair⟩, hpair⟩
  choose f_u hf_u hf_pair using hpair_ex
  have hEL_eq : EL = (Finset.Ico i₀ (i₀ + k - 1)).attach.image (fun j => f_u j.1 j.2) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro hu
      obtain ⟨huV, huv, F, hFer, G, hGer, hFG, hpair⟩ := Finset.mem_filter.mp hu
      have hut : L.sweepVal lam u < t :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr huv ((hjust u huV).mp h))) (hnv u huV)
      have huFG : u ∈ F ∩ G := hpair ▸ Finset.mem_insert_self u {v}
      have hvFG : v ∈ F ∩ G := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have htie := (L.sliceAt_tie_iff h0 hF₀ lam hinj t hL hR hnv hFer hGer hFG).mpr ⟨u, huFG, v, hvFG, hut, htv⟩
      obtain ⟨y, hy0, hyF, hyG⟩ := htie
      have hne_m : sl.m F ≠ sl.m G := (sl.hgeneric F hFer G hGer hFG y hy0 hyF hyG).2.1
      have hex_j : ∃ (j : ℕ) (hj : j + 1 < sl.chain.length),
          (sl.chain[j]'(Nat.lt_of_succ_lt hj) = F ∧ sl.chain[j + 1]'hj = G) ∨
          (sl.chain[j]'(Nat.lt_of_succ_lt hj) = G ∧ sl.chain[j + 1]'hj = F) := by
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · obtain ⟨j, hj, h1, h2⟩ := (sl.tie_iff_consecutive hGer hFer hlt).mp ⟨y, hy0, hyG, hyF⟩
          exact ⟨j, hj, Or.inr ⟨h1, h2⟩⟩
        · obtain ⟨j, hj, h1, h2⟩ := (sl.tie_iff_consecutive hFer hGer hgt).mp ⟨y, hy0, hyF, hyG⟩
          exact ⟨j, hj, Or.inl ⟨h1, h2⟩⟩
      obtain ⟨j, hj, hcase⟩ := hex_j
      have hv_j : v ∈ sl.chain[j]'(Nat.lt_of_succ_lt hj) := by
        rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact (Finset.mem_inter.mp hvFG).1
        · exact (Finset.mem_inter.mp hvFG).2
      have hv_j1 : v ∈ sl.chain[j + 1]'hj := by
        rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · exact (Finset.mem_inter.mp hvFG).2
        · exact (Finset.mem_inter.mp hvFG).1
      have hj_lo : i₀ ≤ j := ((hiff j (Nat.lt_of_succ_lt hj)).mp hv_j).1
      have hj_hi : j + 1 < i₀ + k := ((hiff (j + 1) hj).mp hv_j1).2
      have hj_mem : j ∈ Finset.Ico i₀ (i₀ + k - 1) := Finset.mem_Ico.mpr ⟨hj_lo, by omega⟩
      refine ⟨j, hj_mem, ?_⟩
      have hp1 := hf_pair j hj_mem
      have hp2 : sl.chain[j]'(Nat.lt_of_succ_lt hj) ∩ sl.chain[j + 1]'hj = {u, v} := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hpair]
        · rw [h1, h2, Finset.inter_comm, hpair]
      have hpair_eq : ({f_u j hj_mem, v} : Finset Point3) = {u, v} := hp1.symm.trans hp2
      have hfu_ne : f_u j hj_mem ≠ v := fun e => by
        have := (Finset.mem_filter.mp (hf_u j hj_mem)).2.1; rw [e] at this; exact lt_irrefl _ this
      have hmem_u : f_u j hj_mem ∈ ({u, v} : Finset Point3) := hpair_eq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_u
      exact hmem_u.resolve_right hfu_ne
    · rintro ⟨j, hj, rfl⟩; exact hf_u j hj
  have hcard_EL : EL.card = k - 1 := by
    rw [hEL_eq, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
    · omega
    · intro a b hab
      apply Subtype.ext
      by_contra hne
      have ha_lt : a.1 + 1 < sl.chain.length := by have := (Finset.mem_Ico.mp a.2).2; omega
      have hb_lt : b.1 + 1 < sl.chain.length := by have := (Finset.mem_Ico.mp b.2).2; omega
      let Fa := sl.chain[a.1]'(Nat.lt_of_succ_lt ha_lt)
      let Ga := sl.chain[a.1 + 1]'ha_lt
      let Fb := sl.chain[b.1]'(Nat.lt_of_succ_lt hb_lt)
      let Gb := sl.chain[b.1 + 1]'hb_lt
      have hpa := hf_pair a.1 a.2
      have hpb := hf_pair b.1 b.2
      dsimp only at hab
      rw [hab] at hpa
      have hu_ne : f_u b.1 b.2 ≠ v := fun e => by
        have := (Finset.mem_filter.mp (hf_u b.1 b.2)).2.1; rw [e] at this; exact lt_irrefl _ this
      have hFa_m : Fa ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Fa).mp (List.getElem_mem _))).1).2
      have hGa_m : Ga ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Ga).mp (List.getElem_mem _))).1).2
      have hFb_m : Fb ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Fb).mp (List.getElem_mem _))).1).2
      have hGb_m : Gb ∈ facets P := (Finset.mem_erase.mp (Finset.mem_filter.mp ((sl.mem_chain_iff Gb).mp (List.getElem_mem _))).1).2
      have hpw := List.pairwise_iff_getElem.mp sl.chain_sorted_gt
      have hFaGa : Fa ≠ Ga := fun e => by
        have hlt := hpw a.1 (a.1 + 1) (Nat.lt_of_succ_lt ha_lt) ha_lt (Nat.lt_succ_self a.1)
        dsimp only [Fa, Ga] at e; rw [e] at hlt; exact lt_irrefl _ hlt
      have hFb_in : Fb = Fa ∨ Fb = Ga := edge_unique_two_facets P h0 hu_ne hFa_m hGa_m hFb_m hFaGa
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self _ _)).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self _ _)).2
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_self _ _)).1
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      have hGb_in : Gb = Fa ∨ Gb = Ga := edge_unique_two_facets P h0 hu_ne hFa_m hGa_m hGb_m hFaGa
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self _ _)).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_self _ _)).2
        (Finset.mem_inter.mp (hpa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_self _ _)).2
        (Finset.mem_inter.mp (hpb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have hFbGb : sl.m Gb < sl.m Fb := hpw b.1 (b.1 + 1) _ _ (Nat.lt_succ_self b.1)
      have hFaGa_m : sl.m Ga < sl.m Fa := hpw a.1 (a.1 + 1) _ _ (Nat.lt_succ_self a.1)
      have hFb_eq : Fb = Fa := by
        rcases hFb_in with h1 | h1
        · exact h1
        · rcases hGb_in with h2 | h2
          · rw [h1, h2] at hFbGb; linarith
          · rw [h1, h2] at hFbGb; exact (lt_irrefl _ hFbGb).elim
      exact hne ((List.Nodup.getElem_inj_iff sl.chain_nodup).mp hFb_eq).symm
  exact ⟨i₀, k, hk_pos, hk_le, hiff, hcard_inc, hcard_EL⟩

/-- Helper: on `L_{s v}` near `L.proj v` (within `δ_v`), any point `q(η) = (s v - lam*(y_v + η), y_v + η)`
    with `η ≠ 0` and `0 < L.env h0 (q η)` has a UNIQUE upper facet attaining `L.env h0 (q η)` (and it contains `v`). -/
private lemma SchlegelLift.unique_facet_on_vertex_slice {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices) {δ : ℝ}
    (hball : ∀ q : ℝ × ℝ, |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ →
      ∀ H ∈ (facets P).erase F₀, v ∉ H → L.env h0 q < L.ell H q)
    {η : ℝ} (hη : η ≠ 0)
    (hdist : |(L.sweepVal lam v - lam * ((L.proj v).2 + η)) - (L.proj v).1| + |η| < δ)
    (hpos : 0 < L.env h0 (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η)) :
    ∃ F ∈ (facets P).erase F₀, v ∈ F ∧
      ∀ G ∈ (facets P).erase F₀, G ≠ F →
        L.ell F (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) <
          L.ell G (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) := by
  let q : ℝ × ℝ := (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η)
  have hqd : |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ := by
    dsimp only [q]; rwa [add_sub_cancel_left]
  obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_inf' (upper_facets_nonempty P h0 F₀) (fun G => L.ell G q)
  have hvF : v ∈ F := by
    by_contra hnot; have hlt := hball q hqd F hF hnot; change L.env h0 q = L.ell F q at hFeq; linarith
  refine ⟨F, hF, hvF, fun G hG hGF => ?_⟩
  refine lt_of_le_of_ne (by change L.env h0 q = L.ell F q at hFeq; rw [← hFeq]; exact Finset.inf'_le (fun H => L.ell H q) hG) (fun heq => ?_)
  have hvG : v ∈ G := by
    by_contra hnot; have hlt := hball q hqd G hG hnot; change L.env h0 q = L.ell F q at hFeq; linarith
  obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_face_inter_proj h0 hF hG q).mp
    ⟨le_of_lt hpos, hFeq.symm, heq.symm.trans hFeq.symm⟩
  have hFm := (Finset.mem_erase.mp hF).2
  have hGm := (Finset.mem_erase.mp hG).2
  have hFsub := ((mem_facets_iff P F).mp hFm).1
  have hcard_le : (F ∩ G).card ≤ 2 := facet_inter_card_le_two P h0 hFm hGm hGF.symm
  have hvFG : v ∈ F ∩ G := Finset.mem_inter.mpr ⟨hvF, hvG⟩
  -- Since q.2 = (L.proj v).2 + η ≠ (L.proj v).2, F ∩ G must contain a second vertex u ≠ v!
  have hex_u : ∃ u ∈ F ∩ G, u ≠ v := by
    by_contra hno; push Not at hno
    have hsing : F ∩ G = {v} := by
      ext z; simp only [Finset.mem_singleton]; exact ⟨fun hz => hno z hz, fun e => e ▸ hvFG⟩
    rw [hsing, Finset.sum_singleton] at hw1 hq2
    rw [hw1, one_mul] at hq2
    dsimp only [q] at hq2; exact hη (by linarith)
  obtain ⟨u, huFG, huv⟩ := hex_u
  have hpair := (facet_inter_eq_pair_of_mem P h0 hFm hGm hGF.symm huv huFG hvFG).1
  rw [hpair, Finset.sum_pair huv] at hw1 hq1 hq2
  have hwu_pos : 0 < w u := lt_of_le_of_ne (hw0 u huFG) (fun e => by
    have hwv1 : w v = 1 := by linarith
    rw [← e, hwv1, zero_mul, one_mul, zero_add] at hq2
    dsimp only [q] at hq2; exact hη (by linarith))
  have hsum_s : w u * L.sweepVal lam u + w v * L.sweepVal lam v = L.sweepVal lam v := by
    have h1 : w u * L.sweepVal lam u + w v * L.sweepVal lam v = q.1 + lam * q.2 := by
      dsimp only [SchlegelLift.sweepVal]; rw [← hq1, ← hq2]; ring
    rw [h1]; dsimp only [q]; ring
  have hsu_eq : L.sweepVal lam u = L.sweepVal lam v := by
    have h1 : w u * (L.sweepVal lam u - L.sweepVal lam v) = 0 := by
      have : w v = 1 - w u := by linarith
      rw [this] at hsum_s; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (ne_of_gt hwu_pos))
  exact huv (hinj (hFsub (Finset.mem_inter.mp huFG).1) hv hsu_eq)

/-- Helper: if `F ∈ F_up` has `v ∈ F`, `∃ x ∈ F, s x < s v`, and `∃ z ∈ F, s v < s z`, then `F`
    has a strictly active point on `L_{s v}` with `y ≠ (L.proj v).2`. -/
private lemma SchlegelLift.exists_passing_point_on_slice {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    {v : Point3} (hv : v ∈ P.vertices) {F : Finset Point3} (hF : F ∈ (facets P).erase F₀)
    (hvF : v ∈ F) {x z : Point3} (hxF : x ∈ F) (hzF : z ∈ F)
    (hxv : L.sweepVal lam x < L.sweepVal lam v) (hvz : L.sweepVal lam v < L.sweepVal lam z) :
    ∃ y : ℝ, y ≠ (L.proj v).2 ∧
      0 < L.ell F (L.sweepVal lam v - lam * y, y) ∧
      ∀ G ∈ (facets P).erase F₀, G ≠ F →
        L.ell F (L.sweepVal lam v - lam * y, y) < L.ell G (L.sweepVal lam v - lam * y, y) := by
  have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
  obtain ⟨qc, hqc_pos, hqc_str⟩ := L.exists_strict_interior_point h0 hF₀ hF
  let sc := qc.1 + lam * qc.2
  have hex_q : ∃ q : ℝ × ℝ, q.1 + lam * q.2 = L.sweepVal lam v ∧
      0 < L.ell F q ∧ ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F q < L.ell G q := by
    rcases lt_trichotomy sc (L.sweepVal lam v) with hlt | heq | hgt
    · let α := (L.sweepVal lam v - sc) / (L.sweepVal lam z - sc)
      have hden : 0 < L.sweepVal lam z - sc := by linarith
      have hα0 : 0 < α := div_pos (by linarith) hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj z).1, (1 - α) * qc.2 + α * (L.proj z).2)
      have hsq : q.1 + lam * q.2 = L.sweepVal lam v := by
        have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam z := by dsimp [q, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
      have haff : ∀ G, L.ell G q = (1 - α) * L.ell G qc + α * L.ell G (L.proj z) := fun G => by dsimp [SchlegelLift.ell, q]; ring
      have hzz : L.ell F (L.proj z) = perspMap L.fr z 2 := ((L.hup_eq F hF z (hFsub hzF)).mpr hzF).symm
      have hznn : 0 ≤ perspMap L.fr z 2 := by
        by_cases h : z ∈ F₀
        · rw [L.hz_base z h]
        · exact le_of_lt (L.hz_int z (hFsub hzF) h)
      refine ⟨q, hsq, ?_, ?_⟩
      · rw [haff F, hzz]; nlinarith [mul_pos (sub_pos.mpr hα1) hqc_pos, mul_nonneg (le_of_lt hα0) hznn]
      · intro G hG hGF; rw [haff F, haff G, hzz]
        have hleG : perspMap L.fr z 2 ≤ L.ell G (L.proj z) := L.hup_le G hG z (hFsub hzF)
        linarith [mul_lt_mul_of_pos_left (hqc_str G hG hGF) (sub_pos.mpr hα1), mul_le_mul_of_nonneg_left hleG (le_of_lt hα0)]
    · exact ⟨qc, heq, hqc_pos, hqc_str⟩
    · let α := (sc - L.sweepVal lam v) / (sc - L.sweepVal lam x)
      have hden : 0 < sc - L.sweepVal lam x := by linarith
      have hα0 : 0 < α := div_pos (by linarith) hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj x).1, (1 - α) * qc.2 + α * (L.proj x).2)
      have hsq : q.1 + lam * q.2 = L.sweepVal lam v := by
        have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam x := by dsimp [q, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
      have haff : ∀ G, L.ell G q = (1 - α) * L.ell G qc + α * L.ell G (L.proj x) := fun G => by dsimp [SchlegelLift.ell, q]; ring
      have hxz : L.ell F (L.proj x) = perspMap L.fr x 2 := ((L.hup_eq F hF x (hFsub hxF)).mpr hxF).symm
      have hxnn : 0 ≤ perspMap L.fr x 2 := by
        by_cases h : x ∈ F₀
        · rw [L.hz_base x h]
        · exact le_of_lt (L.hz_int x (hFsub hxF) h)
      refine ⟨q, hsq, ?_, ?_⟩
      · rw [haff F, hxz]; nlinarith [mul_pos (sub_pos.mpr hα1) hqc_pos, mul_nonneg (le_of_lt hα0) hxnn]
      · intro G hG hGF; rw [haff F, haff G, hxz]
        have hleG : perspMap L.fr x 2 ≤ L.ell G (L.proj x) := L.hup_le G hG x (hFsub hxF)
        linarith [mul_lt_mul_of_pos_left (hqc_str G hG hGF) (sub_pos.mpr hα1), mul_le_mul_of_nonneg_left hleG (le_of_lt hα0)]
  obtain ⟨q, hsq, hq_pos, hq_str⟩ := hex_q
  have hqeq : (L.sweepVal lam v - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
  have hy_ne : q.2 ≠ (L.proj v).2 := by
    intro heq
    have hq_v : q = L.proj v := Prod.ext (by dsimp [SchlegelLift.sweepVal] at hsq; rw [heq] at hsq; linarith) heq
    rw [hq_v] at hq_str
    -- v lies in at least 2 upper facets, contradicting strict inequality!
    have h3 := vertex_in_three_facets P h0 hv
    have hgt2 : 1 < (((facets P).erase F₀).filter (fun G => v ∈ G)).card := by
      have hsub : ((facets P).filter (fun G => v ∈ G)).erase F₀ ⊆ ((facets P).erase F₀).filter (fun G => v ∈ G) := by
        intro G hG; rw [Finset.mem_erase, Finset.mem_filter] at hG
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hG.1, hG.2.1⟩, hG.2.2⟩
      have hcard_er : ((facets P).filter (fun G => v ∈ G)).card - 1 ≤ (((facets P).filter (fun G => v ∈ G)).erase F₀).card :=
        Finset.pred_card_le_card_erase
      have := Finset.card_le_card hsub; omega
    obtain ⟨G₁, hG₁, G₂, hG₂, hne12⟩ := Finset.one_lt_card.mp hgt2
    obtain ⟨G, hGer, hvG, hGF⟩ : ∃ G ∈ (facets P).erase F₀, v ∈ G ∧ G ≠ F := by
      by_cases h1 : G₁ = F
      · exact ⟨G₂, (Finset.mem_filter.mp hG₂).1, (Finset.mem_filter.mp hG₂).2, fun e => hne12 (h1.trans e.symm)⟩
      · exact ⟨G₁, (Finset.mem_filter.mp hG₁).1, (Finset.mem_filter.mp hG₁).2, h1⟩
    have h1 := (L.hup_eq F hF v hv).mpr hvF
    have h2 := (L.hup_eq G hGer v hv).mpr hvG
    have hlt := hq_str G hGer hGF
    dsimp only [SchlegelLift.ell, SchlegelLift.proj] at hlt; linarith
  exact ⟨q.2, hy_ne, by rw [hqeq]; exact hq_pos, fun G hG hGF => by rw [hqeq]; exact hq_str G hG hGF⟩

/-- Helper: if `F ∈ F_up` is strictly active at `(t_0 - lam * y, y)`, then for all `t` sufficiently
    close to `t_0`, `F` remains strictly active at `(t - lam * y, y)`. -/
private lemma SchlegelLift.strict_active_open_in_t {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (L : SchlegelLift P F₀) (lam t₀ y : ℝ)
    {F : Finset Point3} (_hF : F ∈ (facets P).erase F₀)
    (hpos : 0 < L.ell F (t₀ - lam * y, y))
    (hstr : ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F (t₀ - lam * y, y) < L.ell G (t₀ - lam * y, y)) :
    ∃ ε₀ > 0, ∀ t : ℝ, |t - t₀| < ε₀ →
      0 < L.env h0 (t - lam * y, y) ∧
      ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F (t - lam * y, y) < L.ell G (t - lam * y, y) := by
  let den0 := |L.aF F| + 1
  have hden0 : 0 < den0 := by dsimp [den0]; linarith [abs_nonneg (L.aF F)]
  let εF := L.ell F (t₀ - lam * y, y) / (2 * den0)
  have hεF : 0 < εF := div_pos hpos (by linarith)
  have hδ_ex : ∀ G ∈ ((facets P).erase F₀).erase F, ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
      L.ell F (t - lam * y, y) < L.ell G (t - lam * y, y) := by
    intro G hG
    have hGer := Finset.mem_of_mem_erase hG
    have hGF := (Finset.mem_erase.mp hG).1
    have hgap : 0 < L.ell G (t₀ - lam * y, y) - L.ell F (t₀ - lam * y, y) := sub_pos.mpr (hstr G hGer hGF)
    let den := |L.aF G - L.aF F| + 1
    have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (L.aF G - L.aF F)]
    refine ⟨(L.ell G (t₀ - lam * y, y) - L.ell F (t₀ - lam * y, y)) / (2 * den), div_pos hgap (by linarith), fun t ht => ?_⟩
    have hd : (L.ell G (t - lam * y, y) - L.ell F (t - lam * y, y)) -
        (L.ell G (t₀ - lam * y, y) - L.ell F (t₀ - lam * y, y)) = (L.aF G - L.aF F) * (t - t₀) := by
      dsimp only [SchlegelLift.ell]; ring
    have hbd : |(L.aF G - L.aF F) * (t - t₀)| ≤ (L.ell G (t₀ - lam * y, y) - L.ell F (t₀ - lam * y, y)) / 2 := by
      rw [abs_mul]
      have ha : |L.aF G - L.aF F| ≤ den := by dsimp [den]; linarith
      calc |L.aF G - L.aF F| * |t - t₀| ≤ den * ((L.ell G (t₀ - lam * y, y) - L.ell F (t₀ - lam * y, y)) / (2 * den)) :=
            mul_le_mul ha (le_of_lt ht) (abs_nonneg _) (le_of_lt hden)
        _ = (L.ell G (t₀ - lam * y, y) - L.ell F (t₀ - lam * y, y)) / 2 := by field_simp [ne_of_gt hden]
    linarith [(abs_le.mp hbd).1]
  choose δG hδG hδG_ok using hδ_ex
  obtain ⟨δmin, hδmin, hδmin_le⟩ := exists_pos_le_finset_dep (((facets P).erase F₀).erase F) δG hδG
  refine ⟨min εF δmin, lt_min hεF hδmin, fun t ht => ?_⟩
  have hFpos : 0 < L.ell F (t - lam * y, y) := by
    have hd : L.ell F (t - lam * y, y) - L.ell F (t₀ - lam * y, y) = L.aF F * (t - t₀) := by
      dsimp only [SchlegelLift.ell]; ring
    have hbd : |L.aF F * (t - t₀)| ≤ L.ell F (t₀ - lam * y, y) / 2 := by
      rw [abs_mul]
      have ha : |L.aF F| ≤ den0 := by dsimp [den0]; linarith
      calc |L.aF F| * |t - t₀| ≤ den0 * εF := mul_le_mul ha (le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))) (abs_nonneg _) (le_of_lt hden0)
        _ = L.ell F (t₀ - lam * y, y) / 2 := by dsimp [εF]; field_simp [ne_of_gt hden0]
    linarith [(abs_le.mp hbd).1]
  have hstr' : ∀ G ∈ (facets P).erase F₀, G ≠ F → L.ell F (t - lam * y, y) < L.ell G (t - lam * y, y) := fun G hG hGF =>
    hδG_ok G (Finset.mem_erase.mpr ⟨hGF, hG⟩) t
      (lt_of_lt_of_le ht ((min_le_right _ _).trans (hδmin_le G (Finset.mem_erase.mpr ⟨hGF, hG⟩))))
  refine ⟨?_, hstr'⟩
  refine (Finset.lt_inf'_iff _).mpr fun G hG => ?_
  by_cases hGF : G = F
  · exact hGF ▸ hFpos
  · linarith [hstr' G hG hGF]

/-- Passing facets at an internal vertex `v ∉ F₀`: there are EXACTLY two upper facets
    `F_bot ≠ F_top` containing `v` that cross `L_{s v}` (`m F_top < m F_bot`), and they are
    the FIRST (max-slope) and LAST (min-slope) elements of BOTH `IncL(v)` and `IncR(v)`! -/
private lemma SchlegelLift.passing_facets_internal {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices) (hvF0 : v ∉ F₀) :
    ∃ F_bot F_top : Finset Point3,
      F_bot ∈ (facets P).erase F₀ ∧ F_top ∈ (facets P).erase F₀ ∧
      F_bot ≠ F_top ∧ L.sliceSlope lam F_top < L.sliceSlope lam F_bot ∧
      ((facets P).erase F₀).filter (fun F => v ∈ F ∧
        (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) ∧
        (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z)) = {F_bot, F_top} ∧
      (∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z) →
        L.sliceSlope lam F_top ≤ L.sliceSlope lam F ∧ L.sliceSlope lam F ≤ L.sliceSlope lam F_bot) ∧
      (∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) →
        L.sliceSlope lam F_top ≤ L.sliceSlope lam F ∧ L.sliceSlope lam F ≤ L.sliceSlope lam F_bot) := by
  have hz_pos : 0 < L.env h0 (L.proj v) := by rw [← L.z_eq_env h0 hv]; exact L.hz_int v hv hvF0
  obtain ⟨δ, hδ, hball⟩ := L.exists_nonincident_ball h0 hv
  -- Find η > 0 so q(±η) := (s v - lam*(y_v ± η), y_v ± η) has env > 0 and dist < δ!
  have hη_pos_ex : ∃ η₀ > 0, ∀ η : ℝ, |η| < η₀ →
      0 < L.env h0 (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) := by
    have hδF_ex : ∀ F ∈ (facets P).erase F₀, ∃ ηF > 0, ∀ η : ℝ, |η| < ηF →
        0 < L.ell F (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) := by
      intro F hF
      have hval : 0 < L.ell F (L.proj v) := lt_of_lt_of_le hz_pos (Finset.inf'_le (fun G => L.ell G (L.proj v)) hF)
      let den := |L.sliceSlope lam F| + 1
      have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg (L.sliceSlope lam F)]
      refine ⟨L.ell F (L.proj v) / (2 * den), div_pos hval (by linarith), fun η hη => ?_⟩
      have hd : L.ell F (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) - L.ell F (L.proj v) =
          L.sliceSlope lam F * η := by dsimp only [SchlegelLift.ell, SchlegelLift.sweepVal, SchlegelLift.sliceSlope]; ring
      have hbd : |L.sliceSlope lam F * η| ≤ L.ell F (L.proj v) / 2 := by
        rw [abs_mul]
        have hm : |L.sliceSlope lam F| ≤ den := by dsimp [den]; linarith
        calc |L.sliceSlope lam F| * |η| ≤ den * (L.ell F (L.proj v) / (2 * den)) :=
              mul_le_mul hm (le_of_lt hη) (abs_nonneg _) (le_of_lt hden)
          _ = L.ell F (L.proj v) / 2 := by field_simp [ne_of_gt hden]
      linarith [(abs_le.mp hbd).1]
    choose ηF hηF hηF_ok using hδF_ex
    obtain ⟨η₀, hη₀, hη₀_le⟩ := exists_pos_le_finset_dep ((facets P).erase F₀) ηF hηF
    exact ⟨η₀, hη₀, fun η hη => (Finset.lt_inf'_iff _).mpr fun F hF => hηF_ok F hF η (lt_of_lt_of_le hη (hη₀_le F hF))⟩
  obtain ⟨η₀, hη₀, hη₀_ok⟩ := hη_pos_ex
  have hdiv : 0 < δ / (2 * (|lam| + 1)) :=
    div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 2) (by linarith [abs_nonneg lam]))
  let η := min η₀ (δ / (2 * (|lam| + 1))) / 2
  have hη : 0 < η := by dsimp [η]; linarith [lt_min hη₀ hdiv]
  have hη_lt0 : η < η₀ := by dsimp [η]; linarith [min_le_left η₀ (δ / (2 * (|lam| + 1))), lt_min hη₀ hdiv]
  have hη_dist : ∀ sgn : ℝ, |sgn| = 1 →
      |(L.sweepVal lam v - lam * ((L.proj v).2 + sgn * η)) - (L.proj v).1| + |sgn * η| < δ := by
    intro sgn hsgn
    have hdiff : (L.sweepVal lam v - lam * ((L.proj v).2 + sgn * η)) - (L.proj v).1 = -(lam * (sgn * η)) := by
      dsimp only [SchlegelLift.sweepVal]; ring
    rw [hdiff, abs_neg, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hη]
    have hη_le : η < δ / (2 * (|lam| + 1)) := by
      dsimp [η]; linarith [min_le_right η₀ (δ / (2 * (|lam| + 1))), lt_min hη₀ hdiv]
    have hden : 0 < |lam| + 1 := by linarith [abs_nonneg lam]
    have h1 := mul_lt_mul_of_pos_left hη_le hden
    have h2 : (|lam| + 1) * (δ / (2 * (|lam| + 1))) = δ / 2 := by field_simp [ne_of_gt hden]
    linarith
  have hpos_m : 0 < L.env h0 (L.sweepVal lam v - lam * ((L.proj v).2 + (-η)), (L.proj v).2 + (-η)) :=
    hη₀_ok (-η) (by rw [abs_neg, abs_of_pos hη]; exact hη_lt0)
  have hpos_p : 0 < L.env h0 (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) :=
    hη₀_ok η (by rw [abs_of_pos hη]; exact hη_lt0)
  obtain ⟨F_bot, hFb, hvFb, hFb_str⟩ := L.unique_facet_on_vertex_slice h0 lam hinj hv hball
    (neg_ne_zero.mpr (ne_of_gt hη))
    (by simpa [neg_one_mul] using hη_dist (-1) (by norm_num)) hpos_m
  obtain ⟨F_top, hFt, hvFt, hFt_str⟩ := L.unique_facet_on_vertex_slice h0 lam hinj hv hball
    (ne_of_gt hη)
    (by simpa [one_mul] using hη_dist 1 (by norm_num)) hpos_p
  -- F_bot ≠ F_top and m F_top < m F_bot!
  have hFb_ne_Ft : F_bot ≠ F_top := by
    intro heq; subst heq
    -- Midpoint of q(-η) and q(+η) is L.proj v, contradicting v lying in ≥ 2 upper facets!
    have h3 := vertex_in_three_facets P h0 hv
    have hgt2 : 1 < (((facets P).erase F₀).filter (fun G => v ∈ G)).card := by
      have hsub : ((facets P).filter (fun G => v ∈ G)).erase F₀ ⊆ ((facets P).erase F₀).filter (fun G => v ∈ G) := by
        intro G hG; rw [Finset.mem_erase, Finset.mem_filter] at hG
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hG.1, hG.2.1⟩, hG.2.2⟩
      have := Finset.card_le_card hsub; have := Finset.pred_card_le_card_erase (s := (facets P).filter (fun G => v ∈ G)) (a := F₀); omega
    obtain ⟨G₁, hG₁, G₂, hG₂, hne12⟩ := Finset.one_lt_card.mp hgt2
    obtain ⟨G, hGer, hvG, hGF⟩ : ∃ G ∈ (facets P).erase F₀, v ∈ G ∧ G ≠ F_bot := by
      by_cases h1 : G₁ = F_bot
      · exact ⟨G₂, (Finset.mem_filter.mp hG₂).1, (Finset.mem_filter.mp hG₂).2, fun e => hne12 (h1.trans e.symm)⟩
      · exact ⟨G₁, (Finset.mem_filter.mp hG₁).1, (Finset.mem_filter.mp hG₁).2, h1⟩
    have h1 := hFb_str G hGer hGF
    have h2 := hFt_str G hGer hGF
    have hmid : L.ell F_bot (L.proj v) < L.ell G (L.proj v) := by
      have havg : ∀ H, (L.ell H (L.sweepVal lam v - lam * ((L.proj v).2 + (-η)), (L.proj v).2 + (-η)) +
          L.ell H (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η)) / 2 = L.ell H (L.proj v) := fun H => by
        dsimp only [SchlegelLift.ell, SchlegelLift.sweepVal]; ring
      linarith [havg F_bot, havg G]
    have e1 := (L.hup_eq F_bot hFb v hv).mpr hvFb
    have e2 := (L.hup_eq G hGer v hv).mpr hvG
    dsimp only [SchlegelLift.ell, SchlegelLift.proj] at hmid; linarith
  have hm_lt : L.sliceSlope lam F_top < L.sliceSlope lam F_bot := by
    have h1 := hFb_str F_top hFt hFb_ne_Ft.symm
    have h2 := hFt_str F_bot hFb hFb_ne_Ft
    have hdiff : (L.ell F_top (L.sweepVal lam v - lam * ((L.proj v).2 + (-η)), (L.proj v).2 + (-η)) -
        L.ell F_bot (L.sweepVal lam v - lam * ((L.proj v).2 + (-η)), (L.proj v).2 + (-η))) +
        (L.ell F_bot (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) -
        L.ell F_top (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η)) =
        2 * η * (L.sliceSlope lam F_bot - L.sliceSlope lam F_top) := by
      dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]; ring
    have hpos_prod : 0 < 2 * η * (L.sliceSlope lam F_bot - L.sliceSlope lam F_top) := by linarith
    have hdiff_pos : 0 < L.sliceSlope lam F_bot - L.sliceSlope lam F_top :=
      pos_of_mul_pos_right hpos_prod (by linarith)
    linarith
  -- Both F_bot and F_top remain strictly active on L_{s v ± ε} for tiny ε > 0!
  obtain ⟨ε_b, hε_b, hFb_open⟩ := L.strict_active_open_in_t h0 lam (L.sweepVal lam v) ((L.proj v).2 - η) hFb
    (by have : L.env h0 (L.sweepVal lam v - lam * ((L.proj v).2 - η), (L.proj v).2 - η) ≤
          L.ell F_bot (L.sweepVal lam v - lam * ((L.proj v).2 - η), (L.proj v).2 - η) := Finset.inf'_le _ hFb
        simpa [sub_eq_add_neg] using lt_of_lt_of_le hpos_m (by simpa [sub_eq_add_neg] using this))
    (fun G hG hGF => by simpa [sub_eq_add_neg] using hFb_str G hG hGF)
  obtain ⟨ε_t, hε_t, hFt_open⟩ := L.strict_active_open_in_t h0 lam (L.sweepVal lam v) ((L.proj v).2 + η) hFt
    (lt_of_lt_of_le hpos_p (Finset.inf'_le _ hFt)) hFt_str
  -- Pick a small gap ε_gap to all other vertices!
  let others := P.vertices.erase v
  obtain ⟨gap, hgap, hgap_le⟩ := exists_pos_le_finset others (fun x => |L.sweepVal lam x - L.sweepVal lam v|)
    (fun x hx => abs_pos.mpr (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hx).1 (hinj (Finset.mem_of_mem_erase hx) hv e))))
  have hFb_pass : (∃ x ∈ F_bot, L.sweepVal lam x < L.sweepVal lam v) ∧ (∃ z ∈ F_bot, L.sweepVal lam v < L.sweepVal lam z) := by
    let ε := min ε_b gap / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε_b hgap]
    have hε_b' : ε < ε_b := by dsimp [ε]; linarith [min_le_left ε_b gap, lt_min hε_b hgap]
    have hε_g : ε < gap := by dsimp [ε]; linarith [min_le_right ε_b gap, lt_min hε_b hgap]
    have hne_ext := L.not_extreme_of_not_mem_base h0 lam hv hvF0
    have hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ L.sweepVal lam v - ε := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε] at this; linarith
    have hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ L.sweepVal lam v + ε := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε] at this; linarith
    have hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v - ε := by
      obtain ⟨x, hx, hxv⟩ := hne_ext.1
      have := hgap_le x (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hxv; exact lt_irrefl _ hxv, hx⟩)
      rw [abs_of_neg (sub_neg.mpr hxv)] at this; exact ⟨x, hx, by linarith⟩
    have hRR : ∃ y ∈ P.vertices, L.sweepVal lam v + ε < L.sweepVal lam y := by
      obtain ⟨y, hy, hvy⟩ := hne_ext.2
      have := hgap_le y (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hvy; exact lt_irrefl _ hvy, hy⟩)
      rw [abs_of_pos (sub_pos.mpr hvy)] at this; exact ⟨y, hy, by linarith⟩
    have hL_act : F_bot ∈ (L.sliceAt h0 hF₀ lam hinj (L.sweepVal lam v - ε) hLL ⟨v, hv, by linarith⟩ hnvL).active := by
      have ⟨hp, hs⟩ := hFb_open (L.sweepVal lam v - ε) (by rw [show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_b')
      refine Finset.mem_filter.mpr ⟨hFb, (L.proj v).2 - η, ?_, fun G hG hGF => ?_⟩
      · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * ((L.proj v).2 - η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G))
        have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 - η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G)) =
            L.env h0 (L.sweepVal lam v - ε - lam * ((L.proj v).2 - η), (L.proj v).2 - η) := by
          dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam _ _ G
        rw [heq]; exact hp
      · change L.sliceSlope lam F_bot * ((L.proj v).2 - η) + (L.aF F_bot * (L.sweepVal lam v - ε) + L.cF F_bot) <
            L.sliceSlope lam G * ((L.proj v).2 - η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G)
        rw [L.ell_on_slice, L.ell_on_slice]; exact hs G hG hGF
    have hR_act : F_bot ∈ (L.sliceAt h0 hF₀ lam hinj (L.sweepVal lam v + ε) ⟨v, hv, by linarith⟩ hRR hnvR).active := by
      have ⟨hp, hs⟩ := hFb_open (L.sweepVal lam v + ε) (by rw [show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε]; exact hε_b')
      refine Finset.mem_filter.mpr ⟨hFb, (L.proj v).2 - η, ?_, fun G hG hGF => ?_⟩
      · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * ((L.proj v).2 - η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G))
        have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 - η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G)) =
            L.env h0 (L.sweepVal lam v + ε - lam * ((L.proj v).2 - η), (L.proj v).2 - η) := by
          dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam _ _ G
        rw [heq]; exact hp
      · change L.sliceSlope lam F_bot * ((L.proj v).2 - η) + (L.aF F_bot * (L.sweepVal lam v + ε) + L.cF F_bot) <
            L.sliceSlope lam G * ((L.proj v).2 - η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G)
        rw [L.ell_on_slice, L.ell_on_slice]; exact hs G hG hGF
    obtain ⟨_, ⟨x, hx, hxt⟩, _⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp hL_act
    obtain ⟨_, _, ⟨z, hz, hzt⟩⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp hR_act
    exact ⟨⟨x, hx, by linarith⟩, ⟨z, hz, by linarith⟩⟩
  have hFt_pass : (∃ x ∈ F_top, L.sweepVal lam x < L.sweepVal lam v) ∧ (∃ z ∈ F_top, L.sweepVal lam v < L.sweepVal lam z) := by
    let ε := min ε_t gap / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε_t hgap]
    have hε_t' : ε < ε_t := by dsimp [ε]; linarith [min_le_left ε_t gap, lt_min hε_t hgap]
    have hε_g : ε < gap := by dsimp [ε]; linarith [min_le_right ε_t gap, lt_min hε_t hgap]
    have hne_ext := L.not_extreme_of_not_mem_base h0 lam hv hvF0
    have hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ L.sweepVal lam v - ε := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε] at this; linarith
    have hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ L.sweepVal lam v + ε := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε] at this; linarith
    have hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v - ε := by
      obtain ⟨x, hx, hxv⟩ := hne_ext.1
      have := hgap_le x (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hxv; exact lt_irrefl _ hxv, hx⟩)
      rw [abs_of_neg (sub_neg.mpr hxv)] at this; exact ⟨x, hx, by linarith⟩
    have hRR : ∃ y ∈ P.vertices, L.sweepVal lam v + ε < L.sweepVal lam y := by
      obtain ⟨y, hy, hvy⟩ := hne_ext.2
      have := hgap_le y (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hvy; exact lt_irrefl _ hvy, hy⟩)
      rw [abs_of_pos (sub_pos.mpr hvy)] at this; exact ⟨y, hy, by linarith⟩
    have hL_act : F_top ∈ (L.sliceAt h0 hF₀ lam hinj (L.sweepVal lam v - ε) hLL ⟨v, hv, by linarith⟩ hnvL).active := by
      have ⟨hp, hs⟩ := hFt_open (L.sweepVal lam v - ε) (by rw [show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_t')
      refine Finset.mem_filter.mpr ⟨hFt, (L.proj v).2 + η, ?_, fun G hG hGF => ?_⟩
      · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * ((L.proj v).2 + η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G))
        have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 + η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G)) =
            L.env h0 (L.sweepVal lam v - ε - lam * ((L.proj v).2 + η), (L.proj v).2 + η) := by
          dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam _ _ G
        rw [heq]; exact hp
      · change L.sliceSlope lam F_top * ((L.proj v).2 + η) + (L.aF F_top * (L.sweepVal lam v - ε) + L.cF F_top) <
            L.sliceSlope lam G * ((L.proj v).2 + η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G)
        rw [L.ell_on_slice, L.ell_on_slice]; exact hs G hG hGF
    have hR_act : F_top ∈ (L.sliceAt h0 hF₀ lam hinj (L.sweepVal lam v + ε) ⟨v, hv, by linarith⟩ hRR hnvR).active := by
      have ⟨hp, hs⟩ := hFt_open (L.sweepVal lam v + ε) (by rw [show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε]; exact hε_t')
      refine Finset.mem_filter.mpr ⟨hFt, (L.proj v).2 + η, ?_, fun G hG hGF => ?_⟩
      · change 0 < ((facets P).erase F₀).inf' _ (fun G => L.sliceSlope lam G * ((L.proj v).2 + η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G))
        have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 + η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G)) =
            L.env h0 (L.sweepVal lam v + ε - lam * ((L.proj v).2 + η), (L.proj v).2 + η) := by
          dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam _ _ G
        rw [heq]; exact hp
      · change L.sliceSlope lam F_top * ((L.proj v).2 + η) + (L.aF F_top * (L.sweepVal lam v + ε) + L.cF F_top) <
            L.sliceSlope lam G * ((L.proj v).2 + η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G)
        rw [L.ell_on_slice, L.ell_on_slice]; exact hs G hG hGF
    obtain ⟨_, ⟨x, hx, hxt⟩, _⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp hL_act
    obtain ⟨_, _, ⟨z, hz, hzt⟩⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp hR_act
    exact ⟨⟨x, hx, by linarith⟩, ⟨z, hz, by linarith⟩⟩
  refine ⟨F_bot, F_top, hFb, hFt, hFb_ne_Ft, hm_lt, ?_, ?_, ?_⟩
  · ext F
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hF, hvF, ⟨x, hxF, hxv⟩, ⟨z, hzF, hvz⟩⟩
      obtain ⟨yF, hyF_ne, hyF_pos, hyF_str⟩ := L.exists_passing_point_on_slice h0 hF₀ lam hv hF hvF hxF hzF hxv hvz
      -- Convexity on the vertical line L_{s v} between y_v and yF vs y_v ± η forces F = F_bot or F = F_top!
      rcases lt_or_gt_of_ne hyF_ne with hlt | hgt
      · left
        by_contra hFne
        let μ := min η ((L.proj v).2 - yF) / 2
        have hμ : 0 < μ := by dsimp [μ]; linarith [lt_min hη (sub_pos.mpr hlt)]
        have hμ_le1 : μ < η := by dsimp [μ]; linarith [min_le_left η ((L.proj v).2 - yF), lt_min hη (sub_pos.mpr hlt)]
        have hμ_le2 : μ < (L.proj v).2 - yF := by dsimp [μ]; linarith [min_le_right η ((L.proj v).2 - yF), lt_min hη (sub_pos.mpr hlt)]
        let q' : ℝ × ℝ := (L.sweepVal lam v - lam * ((L.proj v).2 - μ), (L.proj v).2 - μ)
        have h1 : L.ell F_bot q' < L.ell F q' := by
          have hlin : ∀ H, L.ell H q' = (1 - μ / η) * L.ell H (L.proj v) +
              (μ / η) * L.ell H (L.sweepVal lam v - lam * ((L.proj v).2 + (-η)), (L.proj v).2 + (-η)) := fun H => by
            dsimp only [SchlegelLift.ell, q', SchlegelLift.sweepVal]; field_simp [ne_of_gt hη]; ring
          rw [hlin F_bot, hlin F]
          have ev1 := (L.hup_eq F_bot hFb v hv).mpr hvFb
          have ev2 := (L.hup_eq F hF v hv).mpr hvF
          have hveq : L.ell F_bot (L.proj v) = L.ell F (L.proj v) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.proj]; linarith
          rw [hveq]; linarith [mul_lt_mul_of_pos_left (hFb_str F hF hFne) (div_pos hμ hη)]
        have h2 : L.ell F q' < L.ell F_bot q' := by
          let d := (L.proj v).2 - yF
          have hd : 0 < d := sub_pos.mpr hlt
          have hlin : ∀ H, L.ell H q' = (1 - μ / d) * L.ell H (L.proj v) +
              (μ / d) * L.ell H (L.sweepVal lam v - lam * yF, yF) := fun H => by
            dsimp only [SchlegelLift.ell, q', SchlegelLift.sweepVal, d]; field_simp [ne_of_gt hd]; ring
          rw [hlin F, hlin F_bot]
          have ev1 := (L.hup_eq F_bot hFb v hv).mpr hvFb
          have ev2 := (L.hup_eq F hF v hv).mpr hvF
          have hveq : L.ell F (L.proj v) = L.ell F_bot (L.proj v) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.proj]; linarith
          rw [hveq]; linarith [mul_lt_mul_of_pos_left (hyF_str F_bot hFb (Ne.symm hFne)) (div_pos hμ hd)]
        linarith
      · right
        by_contra hFne
        let μ := min η (yF - (L.proj v).2) / 2
        have hμ : 0 < μ := by dsimp [μ]; linarith [lt_min hη (sub_pos.mpr hgt)]
        let q' : ℝ × ℝ := (L.sweepVal lam v - lam * ((L.proj v).2 + μ), (L.proj v).2 + μ)
        have h1 : L.ell F_top q' < L.ell F q' := by
          have hlin : ∀ H, L.ell H q' = (1 - μ / η) * L.ell H (L.proj v) +
              (μ / η) * L.ell H (L.sweepVal lam v - lam * ((L.proj v).2 + η), (L.proj v).2 + η) := fun H => by
            dsimp only [SchlegelLift.ell, q', SchlegelLift.sweepVal]; field_simp [ne_of_gt hη]; ring
          rw [hlin F_top, hlin F]
          have ev1 := (L.hup_eq F_top hFt v hv).mpr hvFt
          have ev2 := (L.hup_eq F hF v hv).mpr hvF
          have hveq : L.ell F_top (L.proj v) = L.ell F (L.proj v) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.proj]; linarith
          rw [hveq]; linarith [mul_lt_mul_of_pos_left (hFt_str F hF hFne) (div_pos hμ hη)]
        have h2 : L.ell F q' < L.ell F_top q' := by
          let d := yF - (L.proj v).2
          have hd : 0 < d := sub_pos.mpr hgt
          have hlin : ∀ H, L.ell H q' = (1 - μ / d) * L.ell H (L.proj v) +
              (μ / d) * L.ell H (L.sweepVal lam v - lam * yF, yF) := fun H => by
            dsimp only [SchlegelLift.ell, q', SchlegelLift.sweepVal, d]; field_simp [ne_of_gt hd]; ring
          rw [hlin F, hlin F_top]
          have ev1 := (L.hup_eq F_top hFt v hv).mpr hvFt
          have ev2 := (L.hup_eq F hF v hv).mpr hvF
          have hveq : L.ell F (L.proj v) = L.ell F_top (L.proj v) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.proj]; linarith
          rw [hveq]; linarith [mul_lt_mul_of_pos_left (hyF_str F_top hFt (Ne.symm hFne)) (div_pos hμ hd)]
        linarith
    · rintro (rfl | rfl)
      · exact ⟨hFb, hvFb, hFb_pass.1, hFb_pass.2⟩
      · exact ⟨hFt, hvFt, hFt_pass.1, hFt_pass.2⟩
  · -- Slope bounds for any right-going incident facet F: m F_top ≤ m F ≤ m F_bot!
    intro F hF hvF ⟨z, hzF, hvz⟩
    obtain ⟨ε₁, hε₁, hactF⟩ := L.exists_near_strict_active_right h0 hF₀ lam hv hF hvF hzF hvz (δ := η / 2) (by linarith)
    let ε := min ε₁ (min ε_b ε_t) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε₁ (lt_min hε_b hε_t)]
    have hε1 : ε < ε₁ := by dsimp [ε]; linarith [min_le_left ε₁ (min ε_b ε_t), lt_min hε₁ (lt_min hε_b hε_t)]
    have hεb : ε < ε_b := by dsimp [ε]; linarith [(min_le_right ε₁ (min ε_b ε_t)).trans (min_le_left ε_b ε_t), lt_min hε₁ (lt_min hε_b hε_t)]
    have hεt : ε < ε_t := by dsimp [ε]; linarith [(min_le_right ε₁ (min ε_b ε_t)).trans (min_le_right ε_b ε_t), lt_min hε₁ (lt_min hε_b hε_t)]
    obtain ⟨yF, hyF_d, _, hyF_str⟩ := hactF ε hε hε1
    have hyF_band : |yF - (L.proj v).2| < η / 2 := by
      linarith [abs_nonneg ((L.sweepVal lam v + ε - lam * yF) - (L.proj v).1)]
    have ⟨_, hFb_str'⟩ := hFb_open (L.sweepVal lam v + ε) (by rw [show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε]; exact hεb)
    have ⟨_, hFt_str'⟩ := hFt_open (L.sweepVal lam v + ε) (by rw [show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε]; exact hεt)
    constructor
    · by_cases hFtF : F = F_top
      · rw [hFtF]
      · have i1 := hyF_str F_top hFt (Ne.symm hFtF)
        have i2 := hFt_str' F hF hFtF
        have hy_lt : yF < (L.proj v).2 + η := by linarith [(abs_lt.mp hyF_band).2]
        have hprod : 0 < (L.sliceSlope lam F - L.sliceSlope lam F_top) * ((L.proj v).2 + η - yF) := by
          have : (L.ell F_top (L.sweepVal lam v + ε - lam * yF, yF) - L.ell F (L.sweepVal lam v + ε - lam * yF, yF)) +
              (L.ell F (L.sweepVal lam v + ε - lam * ((L.proj v).2 + η), (L.proj v).2 + η) -
               L.ell F_top (L.sweepVal lam v + ε - lam * ((L.proj v).2 + η), (L.proj v).2 + η)) =
              (L.sliceSlope lam F - L.sliceSlope lam F_top) * ((L.proj v).2 + η - yF) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]; ring
          linarith
        linarith [pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hy_lt))]
    · by_cases hFbF : F = F_bot
      · rw [hFbF]
      · have i1 := hFb_str' F hF hFbF
        have i2 := hyF_str F_bot hFb (Ne.symm hFbF)
        have hy_lt : (L.proj v).2 - η < yF := by linarith [(abs_lt.mp hyF_band).1]
        have hprod : 0 < (L.sliceSlope lam F_bot - L.sliceSlope lam F) * (yF - ((L.proj v).2 - η)) := by
          have : (L.ell F (L.sweepVal lam v + ε - lam * ((L.proj v).2 - η), (L.proj v).2 - η) -
               L.ell F_bot (L.sweepVal lam v + ε - lam * ((L.proj v).2 - η), (L.proj v).2 - η)) +
              (L.ell F_bot (L.sweepVal lam v + ε - lam * yF, yF) - L.ell F (L.sweepVal lam v + ε - lam * yF, yF)) =
              (L.sliceSlope lam F_bot - L.sliceSlope lam F) * (yF - ((L.proj v).2 - η)) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]; ring
          linarith
        linarith [pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hy_lt))]
  · -- Symmetric slope bounds for any left-going incident facet F!
    intro F hF hvF ⟨x, hxF, hxv⟩
    obtain ⟨ε₁, hε₁, hactF⟩ := L.exists_near_strict_active_left h0 hF₀ lam hv hF hvF hxF hxv (δ := η / 2) (by linarith)
    let ε := min ε₁ (min ε_b ε_t) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε₁ (lt_min hε_b hε_t)]
    have hε1 : ε < ε₁ := by dsimp [ε]; linarith [min_le_left ε₁ (min ε_b ε_t), lt_min hε₁ (lt_min hε_b hε_t)]
    have hεb : ε < ε_b := by dsimp [ε]; linarith [(min_le_right ε₁ (min ε_b ε_t)).trans (min_le_left ε_b ε_t), lt_min hε₁ (lt_min hε_b hε_t)]
    have hεt : ε < ε_t := by dsimp [ε]; linarith [(min_le_right ε₁ (min ε_b ε_t)).trans (min_le_right ε_b ε_t), lt_min hε₁ (lt_min hε_b hε_t)]
    obtain ⟨yF, hyF_d, _, hyF_str⟩ := hactF ε hε hε1
    have hyF_band : |yF - (L.proj v).2| < η / 2 := by
      linarith [abs_nonneg ((L.sweepVal lam v - ε - lam * yF) - (L.proj v).1)]
    have ⟨_, hFb_str'⟩ := hFb_open (L.sweepVal lam v - ε) (by rw [show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε]; exact hεb)
    have ⟨_, hFt_str'⟩ := hFt_open (L.sweepVal lam v - ε) (by rw [show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε]; exact hεt)
    constructor
    · by_cases hFtF : F = F_top
      · rw [hFtF]
      · have i1 := hyF_str F_top hFt (Ne.symm hFtF)
        have i2 := hFt_str' F hF hFtF
        have hy_lt : yF < (L.proj v).2 + η := by linarith [(abs_lt.mp hyF_band).2]
        have hprod : 0 < (L.sliceSlope lam F - L.sliceSlope lam F_top) * ((L.proj v).2 + η - yF) := by
          have : (L.ell F_top (L.sweepVal lam v - ε - lam * yF, yF) - L.ell F (L.sweepVal lam v - ε - lam * yF, yF)) +
              (L.ell F (L.sweepVal lam v - ε - lam * ((L.proj v).2 + η), (L.proj v).2 + η) -
               L.ell F_top (L.sweepVal lam v - ε - lam * ((L.proj v).2 + η), (L.proj v).2 + η)) =
              (L.sliceSlope lam F - L.sliceSlope lam F_top) * ((L.proj v).2 + η - yF) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]; ring
          linarith
        linarith [pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hy_lt))]
    · by_cases hFbF : F = F_bot
      · rw [hFbF]
      · have i1 := hFb_str' F hF hFbF
        have i2 := hyF_str F_bot hFb (Ne.symm hFbF)
        have hy_lt : (L.proj v).2 - η < yF := by linarith [(abs_lt.mp hyF_band).1]
        have hprod : 0 < (L.sliceSlope lam F_bot - L.sliceSlope lam F) * (yF - ((L.proj v).2 - η)) := by
          have : (L.ell F (L.sweepVal lam v - ε - lam * ((L.proj v).2 - η), (L.proj v).2 - η) -
               L.ell F_bot (L.sweepVal lam v - ε - lam * ((L.proj v).2 - η), (L.proj v).2 - η)) +
              (L.ell F_bot (L.sweepVal lam v - ε - lam * yF, yF) - L.ell F (L.sweepVal lam v - ε - lam * yF, yF)) =
              (L.sliceSlope lam F_bot - L.sliceSlope lam F) * (yF - ((L.proj v).2 - η)) := by
            dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]; ring
          linarith
        linarith [pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hy_lt))]

/-- On any generic slice `sl = sliceAt t`, an upper facet `G` crosses a base edge of `F₀`
    at `t` iff `G` is the bottom (`chain[0]`) or top (`chain[last]`) endpoint of `sl.chain`. -/
private lemma SchlegelLift.sliceAt_base_edge_iff {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    (t : ℝ) (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
    (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
    (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t)
    {G : Finset Point3} (hG : G ∈ (facets P).erase F₀) :
    let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
    (∃ u ∈ G ∩ F₀, ∃ v ∈ G ∩ F₀, L.sweepVal lam u < t ∧ t < L.sweepVal lam v) ↔
      (G = sl.chain[0]'(by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty) ∨
       G = sl.chain[sl.chain.length - 1]'(by
        have hpos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
        omega)) := by
  intro sl
  have hlen_pos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
  obtain ⟨⟨y_bot, hyb_eq, _, hyb_le, hyb_iff⟩, ⟨y_top, hyt_eq, _, hyt_ge, hyt_iff⟩⟩ := sl.chain_endpoints
  have hsubG := ((mem_facets_iff P G).mp (Finset.mem_erase.mp hG).2).1
  have h_eq_env : ∀ y : ℝ, sl.h y = L.env h0 (t - lam * y, y) := fun y => by
    dsimp only [Slice1D.h, SchlegelLift.env]
    congr 1; ext F; exact L.ell_on_slice lam t y F
  have h_eq_eval : ∀ F y, sl.eval F y = L.ell F (t - lam * y, y) := fun F y => L.ell_on_slice lam t y F
  constructor
  · rintro ⟨u, hu, v, hv, hut, htv⟩
    let α := (t - L.sweepVal lam u) / (L.sweepVal lam v - L.sweepVal lam u)
    have hden : 0 < L.sweepVal lam v - L.sweepVal lam u := by linarith
    have hα0 : 0 < α := div_pos (by linarith) hden
    have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
    let q : ℝ × ℝ := ((1 - α) * (L.proj u).1 + α * (L.proj v).1, (1 - α) * (L.proj u).2 + α * (L.proj v).2)
    have hsq : q.1 + lam * q.2 = t := by
      have hlin : q.1 + lam * q.2 = (1 - α) * L.sweepVal lam u + α * L.sweepVal lam v := by
        dsimp only [q, SchlegelLift.sweepVal]; ring
      rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
    have hq_eq : (t - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
    have huv : u ≠ v := fun e => by rw [e] at hut; linarith
    have hpair_sub : ({u, v} : Finset Point3) ⊆ G ∩ F₀ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hbase : L.env h0 q = 0 ∧ L.ell G q = 0 := (L.mem_base_inter_proj h0 hG q).mpr (by
      refine ⟨fun x => if x = u then 1 - α else if x = v then α else 0,
        fun x _ => by dsimp only; split_ifs <;> linarith, ?_, ?_, ?_⟩
      · rw [← Finset.sum_subset hpair_sub (fun x _ hx => by
          have h1 : x ≠ u := fun e => hx (e ▸ Finset.mem_insert_self u {v})
          have h2 : x ≠ v := fun e => hx (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          rw [if_neg h1, if_neg h2])]
        rw [Finset.sum_pair huv, if_pos rfl, if_neg huv.symm, if_pos rfl]; ring
      · rw [← Finset.sum_subset hpair_sub (fun x _ hx => by
          have h1 : x ≠ u := fun e => hx (e ▸ Finset.mem_insert_self u {v})
          have h2 : x ≠ v := fun e => hx (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          dsimp only; rw [if_neg h1, if_neg h2, zero_mul])]
        rw [Finset.sum_pair huv]; dsimp only; rw [if_pos rfl, if_neg huv.symm, if_pos rfl]
      · rw [← Finset.sum_subset hpair_sub (fun x _ hx => by
          have h1 : x ≠ u := fun e => hx (e ▸ Finset.mem_insert_self u {v})
          have h2 : x ≠ v := fun e => hx (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          dsimp only; rw [if_neg h1, if_neg h2, zero_mul])]
        rw [Finset.sum_pair huv]; dsimp only; rw [if_pos rfl, if_neg huv.symm, if_pos rfl])
    have hhq : sl.h q.2 = 0 := by rw [h_eq_env, hq_eq]; exact hbase.1
    have heqG : sl.eval G q.2 = 0 := by rw [h_eq_eval, hq_eq]; exact hbase.2
    have hq_lo : y_bot ≤ q.2 := hyb_le q.2 (le_of_eq hhq.symm)
    have hq_hi : q.2 ≤ y_top := hyt_ge q.2 (le_of_eq hhq.symm)
    have hq_end : q.2 = y_bot ∨ q.2 = y_top := by
      by_contra hmid; push Not at hmid
      have h1 : y_bot < q.2 := lt_of_le_of_ne hq_lo (Ne.symm hmid.1)
      have h2 : q.2 < y_top := lt_of_le_of_ne hq_hi hmid.2
      obtain ⟨y₀, hy₀⟩ := sl.hpos_ex
      have hy₀' : 0 < sl.h y₀ := hy₀
      have hne0 : q.2 ≠ y₀ := fun e => by rw [e] at hhq; linarith
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · let β := (q.2 - y_bot) / (y₀ - y_bot)
        have hd : 0 < y₀ - y_bot := by linarith
        have hβ0 : 0 < β := div_pos (by linarith) hd
        have hβ1 : β < 1 := (div_lt_one hd).mpr (by linarith)
        have hcomb : (1 - β) * y_bot + β * y₀ = q.2 := by dsimp [β]; field_simp [ne_of_gt hd]; ring
        have hc := sl.h_concave (y₁ := y_bot) (y₂ := y₀) (le_of_lt hβ0) (le_of_lt hβ1)
        rw [hcomb, hyb_eq, hhq] at hc; nlinarith [mul_pos hβ0 hy₀']
      · let β := (y_top - q.2) / (y_top - y₀)
        have hd : 0 < y_top - y₀ := by linarith
        have hβ0 : 0 < β := div_pos (by linarith) hd
        have hβ1 : β < 1 := (div_lt_one hd).mpr (by linarith)
        have hcomb : (1 - β) * y_top + β * y₀ = q.2 := by dsimp [β]; field_simp [ne_of_gt hd]; ring
        have hc := sl.h_concave (y₁ := y_top) (y₂ := y₀) (le_of_lt hβ0) (le_of_lt hβ1)
        rw [hcomb, hyt_eq, hhq] at hc; nlinarith [mul_pos hβ0 hy₀']
    rcases hq_end with he | he
    · left; rw [he] at heqG; exact (hyb_iff G hG).mp heqG
    · right; rw [he] at heqG; exact (hyt_iff G hG).mp heqG
  · intro hcase
    have hex_y : ∃ y₀ : ℝ, sl.h y₀ = 0 ∧ sl.eval G y₀ = 0 := by
      rcases hcase with h0' | h1'
      · exact ⟨y_bot, hyb_eq, (hyb_iff G hG).mpr h0'⟩
      · exact ⟨y_top, hyt_eq, (hyt_iff G hG).mpr h1'⟩
    obtain ⟨y₀, hy0, hG0⟩ := hex_y
    let q : ℝ × ℝ := (t - lam * y₀, y₀)
    have hbase : L.env h0 q = 0 ∧ L.ell G q = 0 := ⟨by rw [← h_eq_env]; exact hy0, by rw [← h_eq_eval]; exact hG0⟩
    obtain ⟨w, hw0, hw1, hq1, hq2⟩ := (L.mem_base_inter_proj h0 hG q).mp hbase
    have hsum_s : ∑ x ∈ G ∩ F₀, w x * L.sweepVal lam x = t := by
      calc ∑ x ∈ G ∩ F₀, w x * L.sweepVal lam x
          = (∑ x ∈ G ∩ F₀, w x * (L.proj x).1) + lam * (∑ x ∈ G ∩ F₀, w x * (L.proj x).2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [SchlegelLift.sweepVal]; ring
        _ = q.1 + lam * q.2 := by rw [hq1, hq2]
        _ = t := by dsimp [q]; ring
    have hex_u : ∃ u ∈ G ∩ F₀, L.sweepVal lam u < t := by
      by_contra hno; push Not at hno
      have hge : t < ∑ x ∈ G ∩ F₀, w x * L.sweepVal lam x := by
        have hpos_ex : ∃ x ∈ G ∩ F₀, 0 < w x := by
          by_contra h0'; push Not at h0'
          have hsum0 : ∑ x ∈ G ∩ F₀, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h0' x hx) (hw0 x hx)
          linarith
        obtain ⟨x₀, hx₀, hwx₀⟩ := hpos_ex
        calc t = ∑ x ∈ G ∩ F₀, w x * t := by rw [← Finset.sum_mul, hw1, one_mul]
          _ < ∑ x ∈ G ∩ F₀, w x * L.sweepVal lam x := Finset.sum_lt_sum
              (fun x hx => mul_le_mul_of_nonneg_left (hno x hx) (hw0 x hx))
              ⟨x₀, hx₀, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hno x₀ hx₀)
                (Ne.symm (hnv x₀ (hsubG (Finset.mem_inter.mp hx₀).1)))) hwx₀⟩
      linarith
    have hex_v : ∃ v ∈ G ∩ F₀, t < L.sweepVal lam v := by
      by_contra hno; push Not at hno
      have hle : ∑ x ∈ G ∩ F₀, w x * L.sweepVal lam x < t := by
        have hpos_ex : ∃ x ∈ G ∩ F₀, 0 < w x := by
          by_contra h0'; push Not at h0'
          have hsum0 : ∑ x ∈ G ∩ F₀, w x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h0' x hx) (hw0 x hx)
          linarith
        obtain ⟨x₀, hx₀, hwx₀⟩ := hpos_ex
        calc ∑ x ∈ G ∩ F₀, w x * L.sweepVal lam x
            < ∑ x ∈ G ∩ F₀, w x * t := Finset.sum_lt_sum
              (fun x hx => mul_le_mul_of_nonneg_left (hno x hx) (hw0 x hx))
              ⟨x₀, hx₀, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hno x₀ hx₀)
                (hnv x₀ (hsubG (Finset.mem_inter.mp hx₀).1))) hwx₀⟩
          _ = t := by rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    obtain ⟨u, hu, hut⟩ := hex_u; obtain ⟨v, hv, htv⟩ := hex_v
    exact ⟨u, hu, v, hv, hut, htv⟩

/-- Helper: at the minimum `sweepVal` vertex `v_min` (which lies in `F₀`), there are
    EXACTLY TWO right-going base edges in `F₀`. -/
private lemma SchlegelLift.base_edges_at_vmin {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices) (hmin : ∀ x ∈ P.vertices, L.sweepVal lam v ≤ L.sweepVal lam x) :
    (P.vertices.filter (fun w => w ∈ F₀ ∧ L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w)).card = 2 := by
  have hvF0 : v ∈ F₀ := by
    by_contra hnot
    obtain ⟨⟨x, hx, hxv⟩, _⟩ := L.not_extreme_of_not_mem_base h0 lam hv hnot
    linarith [hmin x hx]
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  let others := P.vertices.erase v
  obtain ⟨gap, hgap, hgap_le⟩ := exists_pos_le_finset others (fun x => L.sweepVal lam x - L.sweepVal lam v)
    (fun x hx => sub_pos.mpr (lt_of_le_of_ne (hmin x (Finset.mem_of_mem_erase hx))
      (fun e => (Finset.mem_erase.mp hx).1 (hinj hv (Finset.mem_of_mem_erase hx) e).symm)))
  let t := L.sweepVal lam v + gap / 2
  have hvt : L.sweepVal lam v < t := by dsimp [t]; linarith
  have hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t := ⟨v, hv, hvt⟩
  have hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y := by
    have h4 := isFacet_card_ge_three ((mem_facets_iff P F₀).mp hF₀)
    have hne : others.Nonempty := by
      have hcard : 2 ≤ others.card := by
        have h1 := Finset.card_le_card hF₀sub
        have h2 := Finset.card_erase_of_mem hv
        dsimp only [others]; omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, Finset.mem_of_mem_erase hy, by have := hgap_le y hy; dsimp [t]; linarith⟩
  have hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t := fun x hx e => by
    by_cases hxv : x = v
    · subst hxv; linarith
    · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩); dsimp [t] at e; linarith
  have hlt_eq_v : ∀ x ∈ P.vertices, L.sweepVal lam x < t → x = v := fun x hx hxt => by
    by_contra hxv
    have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩); dsimp [t] at hxt; linarith
  let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
  have hlen_pos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
  obtain ⟨⟨_, _, hm0_pos, _, _⟩, ⟨_, _, hm1_neg, _, _⟩⟩ := sl.chain_endpoints
  let G₀ := sl.chain[0]'hlen_pos
  let G₁ := sl.chain[sl.chain.length - 1]'(by omega)
  have hG₀_er : G₀ ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((sl.mem_chain_iff G₀).mp (List.getElem_mem hlen_pos))).1
  have hG₁_er : G₁ ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((sl.mem_chain_iff G₁).mp (List.getElem_mem (by omega)))).1
  have hG₀_ne_G₁ : G₀ ≠ G₁ := fun e => by dsimp only [G₀, G₁] at e; rw [e] at hm0_pos; linarith
  obtain ⟨u₀, hu₀, w₀, hw₀, hu₀t, htw₀⟩ := (L.sliceAt_base_edge_iff h0 hF₀ lam hinj t hL hR hnv hG₀_er).mpr (Or.inl rfl)
  obtain ⟨u₁, hu₁, w₁, hw₁, hu₁t, htw₁⟩ := (L.sliceAt_base_edge_iff h0 hF₀ lam hinj t hL hR hnv hG₁_er).mpr (Or.inr rfl)
  have hu₀_eq : u₀ = v := hlt_eq_v u₀ (hF₀sub (Finset.mem_inter.mp hu₀).2) hu₀t
  have hu₁_eq : u₁ = v := hlt_eq_v u₁ (hF₀sub (Finset.mem_inter.mp hu₁).2) hu₁t
  subst u₀; subst u₁
  have hvw₀ : v ≠ w₀ := fun e => by rw [e] at hvt; linarith
  have hvw₁ : v ≠ w₁ := fun e => by rw [e] at hvt; linarith
  have hp₀ := facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hG₀_er).2 hF₀ (Finset.mem_erase.mp hG₀_er).1 hvw₀ hu₀ hw₀
  have hp₁ := facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hG₁_er).2 hF₀ (Finset.mem_erase.mp hG₁_er).1 hvw₁ hu₁ hw₁
  have hw₀_ne_w₁ : w₀ ≠ w₁ := fun e => by
    subst e
    have hcases := edge_unique_two_facets P h0 hvw₀ (Finset.mem_erase.mp hG₀_er).2 hF₀ (Finset.mem_erase.mp hG₁_er).2
      (Finset.mem_erase.mp hG₀_er).1 (Finset.mem_inter.mp hu₀).1 (Finset.mem_inter.mp hw₀).1
      (Finset.mem_inter.mp hu₀).2 (Finset.mem_inter.mp hw₀).2
      (Finset.mem_inter.mp hu₁).1 (Finset.mem_inter.mp hw₁).1
    rcases hcases with h1 | h1
    · exact hG₀_ne_G₁ h1.symm
    · exact (Finset.mem_erase.mp hG₁_er).1 h1
  have hset_eq : P.vertices.filter (fun w => w ∈ F₀ ∧ L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w) = {w₀, w₁} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwV, hwF0, hvw_lt, hedge⟩
      obtain ⟨_, _, hvw_ne, F₁, F₂, hF₁, hF₂, hF12, hpair⟩ := (isEdge_iff_facets_inter P).mp hedge
      have hF₁m := (mem_facets_iff P F₁).mpr hF₁
      have hF₂m := (mem_facets_iff P F₂).mpr hF₂
      have hv12 : v ∈ F₁ ∩ F₂ := hpair ▸ Finset.mem_insert_self v {w}
      have hw12 : w ∈ F₁ ∩ F₂ := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      have hF0_in := edge_unique_two_facets P h0 hvw_ne hF₁m hF₂m hF₀ hF12
        (Finset.mem_inter.mp hv12).1 (Finset.mem_inter.mp hw12).1
        (Finset.mem_inter.mp hv12).2 (Finset.mem_inter.mp hw12).2 hvF0 hwF0
      obtain ⟨G, hGer, hGpair⟩ : ∃ G ∈ (facets P).erase F₀, G ∩ F₀ = {v, w} := by
        rcases hF0_in with rfl | rfl
        · exact ⟨F₂, Finset.mem_erase.mpr ⟨hF12.symm, hF₂m⟩, (Finset.inter_comm F₂ F₀).trans hpair⟩
        · exact ⟨F₁, Finset.mem_erase.mpr ⟨hF12, hF₁m⟩, hpair⟩
      have hwt : t < L.sweepVal lam w := by
        have := hgap_le w (Finset.mem_erase.mpr ⟨hvw_ne.symm, hwV⟩); dsimp [t]; linarith
      have hGend := (L.sliceAt_base_edge_iff h0 hF₀ lam hinj t hL hR hnv hGer).mp
        ⟨v, hGpair ▸ Finset.mem_insert_self v {w}, w, hGpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hvt, hwt⟩
      rcases hGend with rfl | rfl
      · left
        have heq : ({v, w} : Finset Point3) = {v, w₀} := hGpair.symm.trans hp₀.1
        have hmem : w ∈ ({v, w₀} : Finset Point3) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hvw_ne.symm
      · right
        have heq : ({v, w} : Finset Point3) = {v, w₁} := hGpair.symm.trans hp₁.1
        have hmem : w ∈ ({v, w₁} : Finset Point3) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hvw_ne.symm
    · rintro (rfl | rfl)
      · exact ⟨hF₀sub (Finset.mem_inter.mp hw₀).2, (Finset.mem_inter.mp hw₀).2, lt_trans hvt htw₀, hp₀.2⟩
      · exact ⟨hF₀sub (Finset.mem_inter.mp hw₁).2, (Finset.mem_inter.mp hw₁).2, lt_trans hvt htw₁, hp₁.2⟩
  rw [hset_eq, Finset.card_pair hw₀_ne_w₁]

/-- Helper: for an intermediate base vertex `v ∈ F₀`, any non-incident upper facet `H`
    crossing `L_{s v}` lies strictly on the far side of `(L.proj v).2 + σ * η`, giving
    `σ * sliceSlope H < σ * sliceSlope F_p`. -/
private lemma SchlegelLift.passing_facets_base_mid_noninc {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    {v : Point3} {F_p : Finset Point3} (hFp : F_p ∈ (facets P).erase F₀) (hvFp : v ∈ F_p)
    {σ η δ : ℝ} (hδ : 0 < δ) (hσ_cases : σ = -1 ∨ σ = 1) (hσ_abs : |σ| = 1)
    (hη_le : η < δ / (2 * (|lam| + 1)))
    (hσ_all : ∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → 0 < σ * (y - (L.proj v).2))
    (hball : ∀ q : ℝ × ℝ, |q.1 - (L.proj v).1| + |q.2 - (L.proj v).2| < δ →
      ∀ H ∈ (facets P).erase F₀, v ∉ H → L.env h0 q < L.ell H q)
    (hFp_str : ∀ G ∈ (facets P).erase F₀, G ≠ F_p →
      L.ell F_p (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) <
        L.ell G (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η))
    {H : Finset Point3} (hH : H ∈ (facets P).erase F₀) (hvH : v ∉ H)
    (hx : ∃ x ∈ H, L.sweepVal lam x < L.sweepVal lam v)
    (hz : ∃ z ∈ H, L.sweepVal lam v < L.sweepVal lam z) :
    σ * L.sliceSlope lam H < σ * L.sliceSlope lam F_p := by
  obtain ⟨x, hxH, hxv⟩ := hx; obtain ⟨z, hzH, hvz⟩ := hz
  have hHsub := ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2).1
  obtain ⟨qc, hqc_pos, hqc_str⟩ := L.exists_strict_interior_point h0 hF₀ hH
  let sc := qc.1 + lam * qc.2
  have hex_qH : ∃ yH : ℝ, 0 < L.ell H (L.sweepVal lam v - lam * yH, yH) ∧
      ∀ G ∈ (facets P).erase F₀, G ≠ H →
        L.ell H (L.sweepVal lam v - lam * yH, yH) < L.ell G (L.sweepVal lam v - lam * yH, yH) := by
    rcases lt_trichotomy sc (L.sweepVal lam v) with hlt | heq | hgt
    · let α := (L.sweepVal lam v - sc) / (L.sweepVal lam z - sc)
      have hden : 0 < L.sweepVal lam z - sc := by linarith
      have hα0 : 0 < α := div_pos (by linarith) hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj z).1, (1 - α) * qc.2 + α * (L.proj z).2)
      have hsq : q.1 + lam * q.2 = L.sweepVal lam v := by
        have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam z := by dsimp [q, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
      have hqeq : (L.sweepVal lam v - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
      have haff : ∀ G, L.ell G q = (1 - α) * L.ell G qc + α * L.ell G (L.proj z) := fun G => by dsimp [SchlegelLift.ell, q]; ring
      have hzz : L.ell H (L.proj z) = perspMap L.fr z 2 := ((L.hup_eq H hH z (hHsub hzH)).mpr hzH).symm
      have hznn : 0 ≤ perspMap L.fr z 2 := by
        by_cases h : z ∈ F₀
        · rw [L.hz_base z h]
        · exact le_of_lt (L.hz_int z (hHsub hzH) h)
      refine ⟨q.2, ?_, fun G hG hGH => ?_⟩
      · rw [hqeq, haff H, hzz]; linarith [mul_pos (sub_pos.mpr hα1) hqc_pos, mul_nonneg (le_of_lt hα0) hznn]
      · rw [hqeq, haff H, haff G, hzz]
        have hleG : perspMap L.fr z 2 ≤ L.ell G (L.proj z) := L.hup_le G hG z (hHsub hzH)
        linarith [mul_lt_mul_of_pos_left (hqc_str G hG hGH) (sub_pos.mpr hα1),
          mul_le_mul_of_nonneg_left hleG (le_of_lt hα0)]
    · have hqeq : (L.sweepVal lam v - lam * qc.2, qc.2) = qc := Prod.ext (by dsimp [sc] at heq; linarith) rfl
      exact ⟨qc.2, by rw [hqeq]; exact hqc_pos, fun G hG hGH => by rw [hqeq]; exact hqc_str G hG hGH⟩
    · let α := (sc - L.sweepVal lam v) / (sc - L.sweepVal lam x)
      have hden : 0 < sc - L.sweepVal lam x := by linarith
      have hα0 : 0 < α := div_pos (by linarith) hden
      have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
      let q : ℝ × ℝ := ((1 - α) * qc.1 + α * (L.proj x).1, (1 - α) * qc.2 + α * (L.proj x).2)
      have hsq : q.1 + lam * q.2 = L.sweepVal lam v := by
        have hlin : q.1 + lam * q.2 = (1 - α) * sc + α * L.sweepVal lam x := by dsimp [q, sc, SchlegelLift.sweepVal]; ring
        rw [hlin]; dsimp only [α]; field_simp [ne_of_gt hden]; ring
      have hqeq : (L.sweepVal lam v - lam * q.2, q.2) = q := Prod.ext (by linarith) rfl
      have haff : ∀ G, L.ell G q = (1 - α) * L.ell G qc + α * L.ell G (L.proj x) := fun G => by dsimp [SchlegelLift.ell, q]; ring
      have hxz : L.ell H (L.proj x) = perspMap L.fr x 2 := ((L.hup_eq H hH x (hHsub hxH)).mpr hxH).symm
      have hxnn : 0 ≤ perspMap L.fr x 2 := by
        by_cases h : x ∈ F₀
        · rw [L.hz_base x h]
        · exact le_of_lt (L.hz_int x (hHsub hxH) h)
      refine ⟨q.2, ?_, fun G hG hGH => ?_⟩
      · rw [hqeq, haff H, hxz]; linarith [mul_pos (sub_pos.mpr hα1) hqc_pos, mul_nonneg (le_of_lt hα0) hxnn]
      · rw [hqeq, haff H, haff G, hxz]
        have hleG : perspMap L.fr x 2 ≤ L.ell G (L.proj x) := L.hup_le G hG x (hHsub hxH)
        linarith [mul_lt_mul_of_pos_left (hqc_str G hG hGH) (sub_pos.mpr hα1),
          mul_le_mul_of_nonneg_left hleG (le_of_lt hα0)]
  obtain ⟨yH, hyH_pos, hyH_str⟩ := hex_qH
  have hyH_env : 0 < L.env h0 (L.sweepVal lam v - lam * yH, yH) :=
    (Finset.lt_inf'_iff _).mpr fun G hG => by
      by_cases hGH : G = H
      · exact hGH ▸ hyH_pos
      · linarith [hyH_str G hG hGH]
  have hyH_side : 0 < σ * (yH - (L.proj v).2) := hσ_all yH hyH_env
  have hyH_far : η < σ * (yH - (L.proj v).2) := by
    by_contra hle; push Not at hle
    have hdist_H : |(L.sweepVal lam v - lam * yH) - (L.proj v).1| + |yH - (L.proj v).2| < δ := by
      have hdiff : (L.sweepVal lam v - lam * yH) - (L.proj v).1 = -(lam * (yH - (L.proj v).2)) := by
        dsimp only [SchlegelLift.sweepVal]; ring
      have habs_y : |yH - (L.proj v).2| = σ * (yH - (L.proj v).2) := by
        have : |yH - (L.proj v).2| = |σ * (yH - (L.proj v).2)| := by rw [abs_mul, hσ_abs, one_mul]
        rw [this, abs_of_pos hyH_side]
      rw [hdiff, abs_neg, abs_mul, habs_y]
      have hden : 0 < |lam| + 1 := by linarith [abs_nonneg lam]
      have h1 : (|lam| + 1) * (σ * (yH - (L.proj v).2)) ≤ (|lam| + 1) * η :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hden)
      have h2 : (|lam| + 1) * η < (|lam| + 1) * (δ / (2 * (|lam| + 1))) :=
        mul_lt_mul_of_pos_left hη_le hden
      have h3 : (|lam| + 1) * (δ / (2 * (|lam| + 1))) = δ / 2 := by field_simp [ne_of_gt hden]
      have h4 : |lam| * (σ * (yH - (L.proj v).2)) + σ * (yH - (L.proj v).2) =
          (|lam| + 1) * (σ * (yH - (L.proj v).2)) := by ring
      linarith
    have hlt := hball (L.sweepVal lam v - lam * yH, yH) hdist_H H hH hvH
    have hle' : L.ell H (L.sweepVal lam v - lam * yH, yH) ≤ L.env h0 (L.sweepVal lam v - lam * yH, yH) :=
      (Finset.le_inf'_iff _ _).mpr fun G hG => by
        by_cases hGH : G = H
        · exact hGH ▸ le_refl _
        · exact le_of_lt (hyH_str G hG hGH)
    linarith [hlt, hle']
  have hHFp : H ≠ F_p := fun e => hvH (e ▸ hvFp)
  have i1 := hFp_str H hH hHFp
  have i2 := hyH_str F_p hFp hHFp.symm
  have hσ2 : σ * σ = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hprod : 0 < (σ * L.sliceSlope lam F_p - σ * L.sliceSlope lam H) * (σ * (yH - (L.proj v).2) - η) := by
    have hident : (L.ell H (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) -
        L.ell F_p (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η)) +
        (L.ell F_p (L.sweepVal lam v - lam * yH, yH) - L.ell H (L.sweepVal lam v - lam * yH, yH)) =
        (σ * L.sliceSlope lam F_p - σ * L.sliceSlope lam H) * (σ * (yH - (L.proj v).2) - η) := by
      dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]
      linear_combination -(L.bF F_p - L.bF H - lam * (L.aF F_p - L.aF H)) * (yH - (L.proj v).2) * hσ2
    linarith
  linarith [pos_of_mul_pos_left hprod (le_of_lt (sub_pos.mpr hyH_far))]

/-- Helper: right-going base-edge count `ER_base(v).card = 1` at an intermediate base vertex `v ∈ F₀`,
    given the passing facet `F_p` and slope orderings. -/
private lemma SchlegelLift.passing_facets_base_mid_edge {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices) (hvF0 : v ∈ F₀)
    (hR_ex : ∃ z ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam z)
    {F_p : Finset Point3} (hFp : F_p ∈ (facets P).erase F₀) (hvFp : v ∈ F_p)
    (hFp_R : ∃ z ∈ F_p, L.sweepVal lam v < L.sweepVal lam z)
    {σ : ℝ} (hσ_cases : σ = -1 ∨ σ = 1) (hFp_sign : 0 < σ * L.sliceSlope lam F_p)
    (hIncR_slope : ∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z) →
      σ * L.sliceSlope lam F_p ≤ σ * L.sliceSlope lam F)
    (hNonInc_slope : ∀ H ∈ (facets P).erase F₀, v ∉ H →
      (∃ x ∈ H, L.sweepVal lam x < L.sweepVal lam v) →
      (∃ z ∈ H, L.sweepVal lam v < L.sweepVal lam z) →
      σ * L.sliceSlope lam H < σ * L.sliceSlope lam F_p) :
    (P.vertices.filter (fun w => w ∈ F₀ ∧ L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w)).card = 1 := by
  let others := P.vertices.erase v
  obtain ⟨gap, hgap, hgap_le⟩ := exists_pos_le_finset others (fun x => |L.sweepVal lam x - L.sweepVal lam v|)
    (fun x hx => abs_pos.mpr (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hx).1 (hinj (Finset.mem_of_mem_erase hx) hv e))))
  let t := L.sweepVal lam v + gap / 2
  have hvt : L.sweepVal lam v < t := by dsimp [t]; linarith
  have hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t := ⟨v, hv, hvt⟩
  have hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y := by
    obtain ⟨z, hz, hvz⟩ := hR_ex
    have := hgap_le z (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hvz; exact lt_irrefl _ hvz, hz⟩)
    rw [abs_of_pos (sub_pos.mpr hvz)] at this
    exact ⟨z, hz, by dsimp [t]; linarith⟩
  have hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t := fun x hx e => by
    by_cases hxv : x = v
    · subst hxv; linarith
    · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      rw [e, show t - L.sweepVal lam v = gap / 2 by dsimp [t]; ring, abs_of_pos (by linarith)] at this; linarith
  let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
  have hlen_pos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
  obtain ⟨⟨_, _, hm0_pos, _, _⟩, ⟨_, _, hm1_neg, _, _⟩⟩ := sl.chain_endpoints
  let G₀ := sl.chain[0]'hlen_pos
  let G₁ := sl.chain[sl.chain.length - 1]'(by omega)
  have hG₀_act : G₀ ∈ sl.active := (sl.mem_chain_iff G₀).mp (List.getElem_mem hlen_pos)
  have hG₁_act : G₁ ∈ sl.active := (sl.mem_chain_iff G₁).mp (List.getElem_mem (by omega))
  obtain ⟨hG₀_er, ⟨u₀, hu₀G₀, hu₀t⟩, ⟨z₀, hz₀G₀, htz₀⟩⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ G₀).mp hG₀_act
  obtain ⟨hG₁_er, ⟨u₁, hu₁G₁, hu₁t⟩, ⟨z₁, hz₁G₁, htz₁⟩⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ G₁).mp hG₁_act
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  have hFp_act : F_p ∈ sl.active :=
    (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F_p).mpr ⟨hFp, ⟨v, hvFp, hvt⟩, by
      obtain ⟨z, hz, hvz⟩ := hFp_R
      have := hgap_le z (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hvz; exact lt_irrefl _ hvz,
        ((mem_facets_iff P F_p).mp (Finset.mem_erase.mp hFp).2).1 hz⟩)
      rw [abs_of_pos (sub_pos.mpr hvz)] at this
      exact ⟨z, hz, by dsimp [t]; linarith⟩⟩
  have hv_in_exactly_one : (v ∈ G₀ ∧ v ∉ G₁) ∨ (v ∉ G₀ ∧ v ∈ G₁) := by
    rcases hσ_cases with hσ_neg | hσ_pos
    · right
      have hnot0 : v ∉ G₀ := fun hv0 => by
        have h1 := hIncR_slope G₀ hG₀_er hv0 ⟨z₀, hz₀G₀, by linarith⟩
        have hm0' : 0 < L.sliceSlope lam G₀ := hm0_pos
        rw [hσ_neg] at h1 hFp_sign; linarith
      have hin1 : v ∈ G₁ := by
        by_contra hnot1
        have hu₁v : L.sweepVal lam u₁ < L.sweepVal lam v := by
          have hne : u₁ ≠ v := fun e => hnot1 (e ▸ hu₁G₁)
          have := hgap_le u₁ (Finset.mem_erase.mpr ⟨hne, ((mem_facets_iff P G₁).mp (Finset.mem_erase.mp hG₁_er).2).1 hu₁G₁⟩)
          rcases lt_or_gt_of_ne (fun e => hne (hinj (((mem_facets_iff P G₁).mp (Finset.mem_erase.mp hG₁_er).2).1 hu₁G₁) hv e)) with hlt | hgt
          · exact hlt
          · rw [abs_of_pos (sub_pos.mpr hgt)] at this; dsimp [t] at hu₁t; linarith
        have h1 := hNonInc_slope G₁ hG₁_er hnot1 ⟨u₁, hu₁G₁, hu₁v⟩ ⟨z₁, hz₁G₁, by linarith⟩
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((sl.mem_chain_iff F_p).mpr hFp_act)
        have hle_m : L.sliceSlope lam G₁ ≤ L.sliceSlope lam F_p := by
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | heq
          · exact le_of_lt (by rw [← hcj]; exact List.pairwise_iff_getElem.mp sl.chain_sorted_gt j (sl.chain.length - 1) hj (by omega) hlt)
          · have : G₁ = F_p := by dsimp only [G₁]; subst heq; exact hcj
            rw [this]
        rw [hσ_neg] at h1; linarith
      exact ⟨hnot0, hin1⟩
    · left
      have hnot1 : v ∉ G₁ := fun hv1 => by
        have h1 := hIncR_slope G₁ hG₁_er hv1 ⟨z₁, hz₁G₁, by linarith⟩
        have hm1' : L.sliceSlope lam G₁ < 0 := hm1_neg
        rw [hσ_pos] at h1 hFp_sign; linarith
      have hin0 : v ∈ G₀ := by
        by_contra hnot0
        have hu₀v : L.sweepVal lam u₀ < L.sweepVal lam v := by
          have hne : u₀ ≠ v := fun e => hnot0 (e ▸ hu₀G₀)
          have := hgap_le u₀ (Finset.mem_erase.mpr ⟨hne, ((mem_facets_iff P G₀).mp (Finset.mem_erase.mp hG₀_er).2).1 hu₀G₀⟩)
          rcases lt_or_gt_of_ne (fun e => hne (hinj (((mem_facets_iff P G₀).mp (Finset.mem_erase.mp hG₀_er).2).1 hu₀G₀) hv e)) with hlt | hgt
          · exact hlt
          · rw [abs_of_pos (sub_pos.mpr hgt)] at this; dsimp [t] at hu₀t; linarith
        have h1 := hNonInc_slope G₀ hG₀_er hnot0 ⟨u₀, hu₀G₀, hu₀v⟩ ⟨z₀, hz₀G₀, by linarith⟩
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((sl.mem_chain_iff F_p).mpr hFp_act)
        have hle_m : L.sliceSlope lam F_p ≤ L.sliceSlope lam G₀ := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · have : G₀ = F_p := hcj; rw [this]
          · exact le_of_lt (by rw [← hcj]; exact List.pairwise_iff_getElem.mp sl.chain_sorted_gt 0 j hlen_pos hj hpos)
        rw [hσ_pos] at h1; linarith
      exact ⟨hin0, hnot1⟩
  obtain ⟨Gstar, hGs_er, hvGs, hGs_end, hGs_uniq⟩ :
      ∃ Gstar ∈ (facets P).erase F₀, v ∈ Gstar ∧ (Gstar = G₀ ∨ Gstar = G₁) ∧
        ∀ G, (G = G₀ ∨ G = G₁) → v ∈ G → G = Gstar := by
    rcases hv_in_exactly_one with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
    · exact ⟨G₀, hG₀_er, h0', Or.inl rfl, fun G hG hvG => hG.resolve_right (fun e => h1' (e ▸ hvG))⟩
    · exact ⟨G₁, hG₁_er, h1', Or.inr rfl, fun G hG hvG => hG.resolve_left (fun e => h0' (e ▸ hvG))⟩
  obtain ⟨_, _, wstar, hwstar, _, htwstar⟩ := (L.sliceAt_base_edge_iff h0 hF₀ lam hinj t hL hR hnv hGs_er).mpr hGs_end
  have hvw_ne : v ≠ wstar := fun e => by rw [e] at hvt; linarith
  have hp_star := facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hGs_er).2 hF₀ (Finset.mem_erase.mp hGs_er).1
    hvw_ne (Finset.mem_inter.mpr ⟨hvGs, hvF0⟩) hwstar
  have hset_eq : P.vertices.filter (fun w => w ∈ F₀ ∧ L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w) = {wstar} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hwV, hwF0, hvw_lt, hedge⟩
      obtain ⟨_, _, hvw_ne', F₁, F₂, hF₁, hF₂, hF12, hpair⟩ := (isEdge_iff_facets_inter P).mp hedge
      have hF₁m := (mem_facets_iff P F₁).mpr hF₁
      have hF₂m := (mem_facets_iff P F₂).mpr hF₂
      have hv12 : v ∈ F₁ ∩ F₂ := hpair ▸ Finset.mem_insert_self v {w}
      have hw12 : w ∈ F₁ ∩ F₂ := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      have hF0_in := edge_unique_two_facets P h0 hvw_ne' hF₁m hF₂m hF₀ hF12
        (Finset.mem_inter.mp hv12).1 (Finset.mem_inter.mp hw12).1
        (Finset.mem_inter.mp hv12).2 (Finset.mem_inter.mp hw12).2 hvF0 hwF0
      obtain ⟨G, hGer, hGpair⟩ : ∃ G ∈ (facets P).erase F₀, G ∩ F₀ = {v, w} := by
        rcases hF0_in with rfl | rfl
        · exact ⟨F₂, Finset.mem_erase.mpr ⟨hF12.symm, hF₂m⟩, (Finset.inter_comm F₂ F₀).trans hpair⟩
        · exact ⟨F₁, Finset.mem_erase.mpr ⟨hF12, hF₁m⟩, hpair⟩
      have hwt : t < L.sweepVal lam w := by
        have := hgap_le w (Finset.mem_erase.mpr ⟨hvw_ne'.symm, hwV⟩)
        rw [abs_of_pos (sub_pos.mpr hvw_lt)] at this; dsimp [t]; linarith
      have hGend := (L.sliceAt_base_edge_iff h0 hF₀ lam hinj t hL hR hnv hGer).mp
        ⟨v, hGpair ▸ Finset.mem_insert_self v {w}, w, hGpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hvt, hwt⟩
      have hvG : v ∈ G := (Finset.mem_inter.mp (hGpair ▸ Finset.mem_insert_self v {w})).1
      have hGeq : G = Gstar := hGs_uniq G hGend hvG
      subst hGeq
      have heq : ({v, w} : Finset Point3) = {v, wstar} := hGpair.symm.trans hp_star.1
      have hmem : w ∈ ({v, wstar} : Finset Point3) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hvw_ne'.symm
    · rintro rfl
      exact ⟨hF₀sub (Finset.mem_inter.mp hwstar).2, (Finset.mem_inter.mp hwstar).2, lt_trans hvt htwstar, hp_star.2⟩
  rw [hset_eq, Finset.card_singleton]

/-- Passing facet and base-edge structure at an intermediate base vertex `v ∈ F₀`
    (`∃ x, s x < s v` and `∃ z, s v < s z`). Gives BOTH `F_pass(v) = {F_p}` (`card = 1`)
    AND `ER_base(v).card = 1`, plus the exact slope ordering of `IncL(v)`, `IncR(v)`, and
    non-incident facets relative to `F_p` (determined by the sign `σ = ±1` of the interior side). -/
private lemma SchlegelLift.passing_facets_base_mid {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices) (hvF0 : v ∈ F₀)
    (hL_ex : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v)
    (hR_ex : ∃ z ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam z) :
    ∃ (F_p : Finset Point3) (σ : ℝ),
      F_p ∈ (facets P).erase F₀ ∧ (σ = -1 ∨ σ = 1) ∧
      (∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → 0 < σ * (y - (L.proj v).2)) ∧
      ((facets P).erase F₀).filter (fun F => v ∈ F ∧
        (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) ∧
        (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z)) = {F_p} ∧
      (P.vertices.filter (fun w => w ∈ F₀ ∧ L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w)).card = 1 ∧
      (∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z) →
        σ * L.sliceSlope lam F_p ≤ σ * L.sliceSlope lam F) ∧
      (∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) →
        σ * L.sliceSlope lam F_p ≤ σ * L.sliceSlope lam F) ∧
      (∀ H ∈ (facets P).erase F₀, v ∉ H →
        (∃ x ∈ H, L.sweepVal lam x < L.sweepVal lam v) →
        (∃ z ∈ H, L.sweepVal lam v < L.sweepVal lam z) →
        σ * L.sliceSlope lam H < σ * L.sliceSlope lam F_p) := by
  have hv_env0 : L.env h0 (L.proj v) = 0 := by rw [← L.z_eq_env h0 hv, L.hz_base v hvF0]
  obtain ⟨y₁, hy₁_pos⟩ := L.exists_pos_on_slice h0 hF₀ lam (L.sweepVal lam v) hL_ex hR_ex
  have hy₁_ne : y₁ ≠ (L.proj v).2 := fun e => by
    have hq : (L.sweepVal lam v - lam * y₁, y₁) = L.proj v :=
      Prod.ext (by dsimp only [SchlegelLift.sweepVal]; rw [e]; ring) e
    rw [hq, hv_env0] at hy₁_pos; exact lt_irrefl 0 hy₁_pos
  let σ : ℝ := if y₁ < (L.proj v).2 then -1 else 1
  have hσ_cases : σ = -1 ∨ σ = 1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_abs : |σ| = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hσ_y1 : 0 < σ * (y₁ - (L.proj v).2) := by
    dsimp [σ]; split_ifs with hlt
    · nlinarith
    · have : (L.proj v).2 < y₁ := lt_of_le_of_ne (not_lt.mp hlt) hy₁_ne.symm
      nlinarith
  have hσ_all : ∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → 0 < σ * (y - (L.proj v).2) := by
    intro y hy_pos
    have hy_ne : y ≠ (L.proj v).2 := fun e => by
      have hq : (L.sweepVal lam v - lam * y, y) = L.proj v :=
        Prod.ext (by dsimp only [SchlegelLift.sweepVal]; rw [e]; ring) e
      rw [hq, hv_env0] at hy_pos; exact lt_irrefl 0 hy_pos
    by_contra hle; push Not at hle
    have hneg : σ * (y - (L.proj v).2) < 0 := lt_of_le_of_ne hle (fun e => by
      rcases mul_eq_zero.mp e with h1 | h2
      · rcases hσ_cases with h | h <;> linarith
      · exact hy_ne (sub_eq_zero.mp h2))
    let a := σ * (y₁ - (L.proj v).2)
    let b := -(σ * (y - (L.proj v).2))
    have ha : 0 < a := hσ_y1
    have hb : 0 < b := by dsimp [b]; linarith
    let α := a / (a + b)
    have hα0 : 0 < α := div_pos ha (by linarith)
    have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb_y : (1 - α) * y₁ + α * y = (L.proj v).2 := by
      have hlin : σ * ((1 - α) * y₁ + α * y - (L.proj v).2) = (1 - α) * a - α * b := by
        dsimp [a, b]; ring
      have hrhs : (1 - α) * a - α * b = 0 := by dsimp [α]; field_simp [ne_of_gt (by linarith : 0 < a + b)]; ring
      have hz : σ * ((1 - α) * y₁ + α * y - (L.proj v).2) = 0 := hlin.trans hrhs
      have hσne : σ ≠ 0 := by rcases hσ_cases with h | h <;> linarith
      linarith [(mul_eq_zero.mp hz).resolve_left hσne]
    have hcomb : ((1 - α) * (L.sweepVal lam v - lam * y₁) + α * (L.sweepVal lam v - lam * y),
        (1 - α) * y₁ + α * y) = L.proj v := by
      refine Prod.ext ?_ hcomb_y
      have h1 : (1 - α) * (L.sweepVal lam v - lam * y₁) + α * (L.sweepVal lam v - lam * y) =
          L.sweepVal lam v - lam * ((1 - α) * y₁ + α * y) := by ring
      rw [h1, hcomb_y]; dsimp only [SchlegelLift.sweepVal]; ring
    have hc := L.env_concave h0 (q₁ := (L.sweepVal lam v - lam * y₁, y₁))
      (q₂ := (L.sweepVal lam v - lam * y, y)) (le_of_lt hα0) (le_of_lt hα1)
    rw [hcomb, hv_env0] at hc
    linarith [mul_pos (sub_pos.mpr hα1) hy₁_pos, mul_pos hα0 hy_pos]
  obtain ⟨δ, hδ, hball⟩ := L.exists_nonincident_ball h0 hv
  have hdiv : 0 < δ / (2 * (|lam| + 1)) :=
    div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 2) (by linarith [abs_nonneg lam]))
  let η := min (σ * (y₁ - (L.proj v).2)) (δ / (2 * (|lam| + 1))) / 2
  have hη : 0 < η := by dsimp [η]; linarith [lt_min hσ_y1 hdiv]
  have hη_lt1 : η < σ * (y₁ - (L.proj v).2) := by
    dsimp [η]; linarith [min_le_left (σ * (y₁ - (L.proj v).2)) (δ / (2 * (|lam| + 1))), lt_min hσ_y1 hdiv]
  have hη_le : η < δ / (2 * (|lam| + 1)) := by
    dsimp [η]; linarith [min_le_right (σ * (y₁ - (L.proj v).2)) (δ / (2 * (|lam| + 1))), lt_min hσ_y1 hdiv]
  have hη_dist : |(L.sweepVal lam v - lam * ((L.proj v).2 + σ * η)) - (L.proj v).1| + |σ * η| < δ := by
    have hdiff : (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η)) - (L.proj v).1 = -(lam * (σ * η)) := by
      dsimp only [SchlegelLift.sweepVal]; ring
    rw [hdiff, abs_neg, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hη]
    have hden : 0 < |lam| + 1 := by linarith [abs_nonneg lam]
    have h1 := mul_lt_mul_of_pos_left hη_le hden
    have h2 : (|lam| + 1) * (δ / (2 * (|lam| + 1))) = δ / 2 := by field_simp [ne_of_gt hden]
    linarith
  have hpos_η : 0 < L.env h0 (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) := by
    let α := η / (σ * (y₁ - (L.proj v).2))
    have hα0 : 0 < α := div_pos hη hσ_y1
    have hα1 : α < 1 := (div_lt_one hσ_y1).mpr hη_lt1
    have hcomb_y : (1 - α) * (L.proj v).2 + α * y₁ = (L.proj v).2 + σ * η := by
      have h1 : (1 - α) * (L.proj v).2 + α * y₁ - (L.proj v).2 = α * (y₁ - (L.proj v).2) := by ring
      have h2 : α * (y₁ - (L.proj v).2) = σ * η := by
        dsimp only [α]
        rw [div_mul_eq_mul_div]
        have hnum : η * (y₁ - (L.proj v).2) = σ * η * (σ * (y₁ - (L.proj v).2)) := by
          linear_combination -η * (y₁ - (L.proj v).2) * hσ2
        rw [hnum, mul_div_cancel_right₀ _ (ne_of_gt hσ_y1)]
      linarith
    have hcomb : ((1 - α) * (L.proj v).1 + α * (L.sweepVal lam v - lam * y₁),
        (1 - α) * (L.proj v).2 + α * y₁) =
        (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) := by
      refine Prod.ext ?_ hcomb_y
      have h1 : (1 - α) * (L.proj v).1 + α * (L.sweepVal lam v - lam * y₁) =
          L.sweepVal lam v - lam * ((1 - α) * (L.proj v).2 + α * y₁) := by
        dsimp only [SchlegelLift.sweepVal]; ring
      rw [h1, hcomb_y]
    have hc := L.env_concave h0 (q₁ := L.proj v) (q₂ := (L.sweepVal lam v - lam * y₁, y₁))
      (le_of_lt hα0) (le_of_lt hα1)
    rw [hcomb, hv_env0] at hc
    linarith [mul_pos hα0 hy₁_pos]
  obtain ⟨F_p, hFp, hvFp, hFp_str⟩ := L.unique_facet_on_vertex_slice h0 lam hinj hv hball
    (by rcases hσ_cases with h | h <;> rw [h] <;> linarith) hη_dist hpos_η
  obtain ⟨ε_p, hε_p, hFp_open⟩ := L.strict_active_open_in_t h0 lam (L.sweepVal lam v) ((L.proj v).2 + σ * η) hFp
    (lt_of_lt_of_le hpos_η (Finset.inf'_le _ hFp)) hFp_str
  let others := P.vertices.erase v
  obtain ⟨gap, hgap, hgap_le⟩ := exists_pos_le_finset others (fun x => |L.sweepVal lam x - L.sweepVal lam v|)
    (fun x hx => abs_pos.mpr (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hx).1 (hinj (Finset.mem_of_mem_erase hx) hv e))))
  have hFp_pass : (∃ x ∈ F_p, L.sweepVal lam x < L.sweepVal lam v) ∧ (∃ z ∈ F_p, L.sweepVal lam v < L.sweepVal lam z) := by
    let ε := min ε_p gap / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε_p hgap]
    have hε_p' : ε < ε_p := by dsimp [ε]; linarith [min_le_left ε_p gap, lt_min hε_p hgap]
    have hε_g : ε < gap := by dsimp [ε]; linarith [min_le_right ε_p gap, lt_min hε_p hgap]
    have hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ L.sweepVal lam v - ε := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε] at this; linarith
    have hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ L.sweepVal lam v + ε := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε] at this; linarith
    have hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v - ε := by
      obtain ⟨x, hx, hxv⟩ := hL_ex
      have := hgap_le x (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hxv; exact lt_irrefl _ hxv, hx⟩)
      rw [abs_of_neg (sub_neg.mpr hxv)] at this; exact ⟨x, hx, by linarith⟩
    have hRR : ∃ z ∈ P.vertices, L.sweepVal lam v + ε < L.sweepVal lam z := by
      obtain ⟨z, hz, hvz⟩ := hR_ex
      have := hgap_le z (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hvz; exact lt_irrefl _ hvz, hz⟩)
      rw [abs_of_pos (sub_pos.mpr hvz)] at this; exact ⟨z, hz, by linarith⟩
    have hL_act : F_p ∈ (L.sliceAt h0 hF₀ lam hinj (L.sweepVal lam v - ε) hLL ⟨v, hv, by linarith⟩ hnvL).active := by
      have ⟨hp, hs⟩ := hFp_open (L.sweepVal lam v - ε) (by rw [show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_p')
      refine Finset.mem_filter.mpr ⟨hFp, (L.proj v).2 + σ * η, ?_, fun G hG hGF => ?_⟩
      · change 0 < ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 + σ * η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G))
        have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 + σ * η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G)) =
            L.env h0 (L.sweepVal lam v - ε - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) := by
          dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam _ _ G
        rw [heq]; exact hp
      · change L.sliceSlope lam F_p * ((L.proj v).2 + σ * η) + (L.aF F_p * (L.sweepVal lam v - ε) + L.cF F_p) <
            L.sliceSlope lam G * ((L.proj v).2 + σ * η) + (L.aF G * (L.sweepVal lam v - ε) + L.cF G)
        rw [L.ell_on_slice, L.ell_on_slice]; exact hs G hG hGF
    have hR_act : F_p ∈ (L.sliceAt h0 hF₀ lam hinj (L.sweepVal lam v + ε) ⟨v, hv, by linarith⟩ hRR hnvR).active := by
      have ⟨hp, hs⟩ := hFp_open (L.sweepVal lam v + ε) (by rw [show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε]; exact hε_p')
      refine Finset.mem_filter.mpr ⟨hFp, (L.proj v).2 + σ * η, ?_, fun G hG hGF => ?_⟩
      · change 0 < ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 + σ * η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G))
        have heq : ((facets P).erase F₀).inf' (upper_facets_nonempty P h0 F₀)
            (fun G => L.sliceSlope lam G * ((L.proj v).2 + σ * η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G)) =
            L.env h0 (L.sweepVal lam v + ε - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) := by
          dsimp only [SchlegelLift.env]; congr 1; ext G; exact L.ell_on_slice lam _ _ G
        rw [heq]; exact hp
      · change L.sliceSlope lam F_p * ((L.proj v).2 + σ * η) + (L.aF F_p * (L.sweepVal lam v + ε) + L.cF F_p) <
            L.sliceSlope lam G * ((L.proj v).2 + σ * η) + (L.aF G * (L.sweepVal lam v + ε) + L.cF G)
        rw [L.ell_on_slice, L.ell_on_slice]; exact hs G hG hGF
    obtain ⟨_, ⟨x, hx, hxt⟩, _⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp hL_act
    obtain ⟨_, _, ⟨z, hz, hzt⟩⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp hR_act
    exact ⟨⟨x, hx, by linarith⟩, ⟨z, hz, by linarith⟩⟩
  have hFp_sign : 0 < σ * L.sliceSlope lam F_p := by
    have h0v : L.ell F_p (L.proj v) = 0 := by
      have := (L.hup_eq F_p hFp v hv).mpr hvFp
      rw [L.hz_base v hvF0] at this; exact this.symm
    have hpos_val : 0 < L.ell F_p (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) :=
      lt_of_lt_of_le hpos_η (Finset.inf'_le _ hFp)
    have hdiff : L.ell F_p (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) -
        L.ell F_p (L.proj v) = η * (σ * L.sliceSlope lam F_p) := by
      dsimp only [SchlegelLift.ell, SchlegelLift.sweepVal, SchlegelLift.sliceSlope]; ring
    exact pos_of_mul_pos_right (by linarith) (le_of_lt hη)
  have hFpass_eq : ((facets P).erase F₀).filter (fun F => v ∈ F ∧
      (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) ∧
      (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z)) = {F_p} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hF, hvF, ⟨x, hxF, hxv⟩, ⟨z, hzF, hvz⟩⟩
      obtain ⟨yF, _, hyF_pos, hyF_str⟩ := L.exists_passing_point_on_slice h0 hF₀ lam hv hF hvF hxF hzF hxv hvz
      have hyF_env : 0 < L.env h0 (L.sweepVal lam v - lam * yF, yF) :=
        (Finset.lt_inf'_iff _).mpr fun G hG => by
          by_cases hGF : G = F
          · exact hGF ▸ hyF_pos
          · linarith [hyF_str G hG hGF]
      have hd_pos : 0 < σ * (yF - (L.proj v).2) := hσ_all yF hyF_env
      by_contra hFne
      let d := σ * (yF - (L.proj v).2)
      let μ := min η d / 2
      have hμ : 0 < μ := by dsimp [μ]; linarith [lt_min hη hd_pos]
      let q' : ℝ × ℝ := (L.sweepVal lam v - lam * ((L.proj v).2 + σ * μ), (L.proj v).2 + σ * μ)
      have h1 : L.ell F_p q' < L.ell F q' := by
        have hlin : ∀ H, L.ell H q' = (1 - μ / η) * L.ell H (L.proj v) +
            (μ / η) * L.ell H (L.sweepVal lam v - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) := fun H => by
          dsimp only [SchlegelLift.ell, q', SchlegelLift.sweepVal]; field_simp [ne_of_gt hη]; ring
        rw [hlin F_p, hlin F]
        have e1 := (L.hup_eq F_p hFp v hv).mpr hvFp
        have e2 := (L.hup_eq F hF v hv).mpr hvF
        have hveq : L.ell F_p (L.proj v) = L.ell F (L.proj v) := by
          dsimp only [SchlegelLift.ell, SchlegelLift.proj]; linarith
        rw [hveq]; linarith [mul_lt_mul_of_pos_left (hFp_str F hF hFne) (div_pos hμ hη)]
      have h2 : L.ell F q' < L.ell F_p q' := by
        have hlin : ∀ H, L.ell H q' = (1 - μ / d) * L.ell H (L.proj v) +
            (μ / d) * L.ell H (L.sweepVal lam v - lam * yF, yF) := fun H => by
          dsimp only [SchlegelLift.ell, q', SchlegelLift.sweepVal]
          have hd_ne : d ≠ 0 := ne_of_gt hd_pos
          field_simp [hd_ne]
          dsimp only [d]
          linear_combination (L.bF H - lam * L.aF H) * (yF - (L.proj v).2) * μ * hσ2
        rw [hlin F, hlin F_p]
        have e1 := (L.hup_eq F_p hFp v hv).mpr hvFp
        have e2 := (L.hup_eq F hF v hv).mpr hvF
        have hveq : L.ell F (L.proj v) = L.ell F_p (L.proj v) := by
          dsimp only [SchlegelLift.ell, SchlegelLift.proj]; linarith
        rw [hveq]; linarith [mul_lt_mul_of_pos_left (hyF_str F_p hFp (Ne.symm hFne)) (div_pos hμ hd_pos)]
      linarith
    · rintro rfl; exact ⟨hFp, hvFp, hFp_pass.1, hFp_pass.2⟩
  have hIncR_slope : ∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z) →
      σ * L.sliceSlope lam F_p ≤ σ * L.sliceSlope lam F := by
    intro F hF hvF ⟨z, hzF, hvz⟩
    by_cases hFFp : F = F_p
    · rw [hFFp]
    · obtain ⟨ε₁, hε₁, hactF⟩ := L.exists_near_strict_active_right h0 hF₀ lam hv hF hvF hzF hvz (δ := η / 2) (by linarith)
      let ε := min ε₁ ε_p / 2
      have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε₁ hε_p]
      have hε1 : ε < ε₁ := by dsimp [ε]; linarith [min_le_left ε₁ ε_p, lt_min hε₁ hε_p]
      have hεp : ε < ε_p := by dsimp [ε]; linarith [min_le_right ε₁ ε_p, lt_min hε₁ hε_p]
      obtain ⟨yF, hyF_d, _, hyF_str⟩ := hactF ε hε hε1
      have hyF_band : |yF - (L.proj v).2| < η / 2 := by
        linarith [abs_nonneg ((L.sweepVal lam v + ε - lam * yF) - (L.proj v).1)]
      have ⟨_, hFp_str'⟩ := hFp_open (L.sweepVal lam v + ε) (by rw [show L.sweepVal lam v + ε - L.sweepVal lam v = ε by ring, abs_of_pos hε]; exact hεp)
      have i1 := hyF_str F_p hFp (Ne.symm hFFp)
      have i2 := hFp_str' F hF hFFp
      have hdy : 0 < η - σ * (yF - (L.proj v).2) := by
        have h1 : |σ * (yF - (L.proj v).2)| < η / 2 := by rw [abs_mul, hσ_abs, one_mul]; exact hyF_band
        linarith [(abs_lt.mp h1).2]
      have hprod : 0 < (σ * L.sliceSlope lam F - σ * L.sliceSlope lam F_p) * (η - σ * (yF - (L.proj v).2)) := by
        have hident : (L.ell F_p (L.sweepVal lam v + ε - lam * yF, yF) - L.ell F (L.sweepVal lam v + ε - lam * yF, yF)) +
            (L.ell F (L.sweepVal lam v + ε - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) -
             L.ell F_p (L.sweepVal lam v + ε - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η)) =
            (σ * L.sliceSlope lam F - σ * L.sliceSlope lam F_p) * (η - σ * (yF - (L.proj v).2)) := by
          dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]
          linear_combination (L.bF F - L.bF F_p - lam * (L.aF F - L.aF F_p)) * (yF - (L.proj v).2) * (hσ2)
        linarith
      linarith [pos_of_mul_pos_left hprod (le_of_lt hdy)]
  have hIncL_slope : ∀ F ∈ (facets P).erase F₀, v ∈ F → (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) →
      σ * L.sliceSlope lam F_p ≤ σ * L.sliceSlope lam F := by
    intro F hF hvF ⟨x, hxF, hxv⟩
    by_cases hFFp : F = F_p
    · rw [hFFp]
    · obtain ⟨ε₁, hε₁, hactF⟩ := L.exists_near_strict_active_left h0 hF₀ lam hv hF hvF hxF hxv (δ := η / 2) (by linarith)
      let ε := min ε₁ ε_p / 2
      have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hε₁ hε_p]
      have hε1 : ε < ε₁ := by dsimp [ε]; linarith [min_le_left ε₁ ε_p, lt_min hε₁ hε_p]
      have hεp : ε < ε_p := by dsimp [ε]; linarith [min_le_right ε₁ ε_p, lt_min hε₁ hε_p]
      obtain ⟨yF, hyF_d, _, hyF_str⟩ := hactF ε hε hε1
      have hyF_band : |yF - (L.proj v).2| < η / 2 := by
        linarith [abs_nonneg ((L.sweepVal lam v - ε - lam * yF) - (L.proj v).1)]
      have ⟨_, hFp_str'⟩ := hFp_open (L.sweepVal lam v - ε) (by rw [show L.sweepVal lam v - ε - L.sweepVal lam v = -ε by ring, abs_neg, abs_of_pos hε]; exact hεp)
      have i1 := hyF_str F_p hFp (Ne.symm hFFp)
      have i2 := hFp_str' F hF hFFp
      have hdy : 0 < η - σ * (yF - (L.proj v).2) := by
        have h1 : |σ * (yF - (L.proj v).2)| < η / 2 := by rw [abs_mul, hσ_abs, one_mul]; exact hyF_band
        linarith [(abs_lt.mp h1).2]
      have hprod : 0 < (σ * L.sliceSlope lam F - σ * L.sliceSlope lam F_p) * (η - σ * (yF - (L.proj v).2)) := by
        have hident : (L.ell F_p (L.sweepVal lam v - ε - lam * yF, yF) - L.ell F (L.sweepVal lam v - ε - lam * yF, yF)) +
            (L.ell F (L.sweepVal lam v - ε - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η) -
             L.ell F_p (L.sweepVal lam v - ε - lam * ((L.proj v).2 + σ * η), (L.proj v).2 + σ * η)) =
            (σ * L.sliceSlope lam F - σ * L.sliceSlope lam F_p) * (η - σ * (yF - (L.proj v).2)) := by
          dsimp only [SchlegelLift.ell, SchlegelLift.sliceSlope]
          linear_combination (L.bF F - L.bF F_p - lam * (L.aF F - L.aF F_p)) * (yF - (L.proj v).2) * (hσ2)
        linarith
      linarith [pos_of_mul_pos_left hprod (le_of_lt hdy)]
  have hNonInc_slope : ∀ H ∈ (facets P).erase F₀, v ∉ H →
      (∃ x ∈ H, L.sweepVal lam x < L.sweepVal lam v) →
      (∃ z ∈ H, L.sweepVal lam v < L.sweepVal lam z) →
      σ * L.sliceSlope lam H < σ * L.sliceSlope lam F_p :=
    fun H hH hvH hx hz => L.passing_facets_base_mid_noninc h0 hF₀ lam hFp hvFp hδ hσ_cases hσ_abs hη_le hσ_all hball hFp_str hH hvH hx hz
  have hER_base_card := L.passing_facets_base_mid_edge h0 hF₀ lam hinj hv hvF0 hR_ex hFp hvFp hFp_pass.2 hσ_cases hFp_sign hIncR_slope hNonInc_slope
  exact ⟨F_p, σ, hFp, hσ_cases, hσ_all, hFpass_eq, hER_base_card, hIncR_slope, hIncL_slope, hNonInc_slope⟩

/- --- Section 4D: Euler's Formula (`V + F = E + 2`) & Existence of a Triangular Primal or Dual Facet --- -/

private noncomputable def edgesFinset (P : ConvexPolyhedron) : Finset (Finset Point3) :=
  ((P.vertices ×ˢ P.vertices).filter (fun xy => IsEdge P xy.1 xy.2)).image (fun xy => ({xy.1, xy.2} : Finset Point3))

private lemma mem_edgesFinset_iff (P : ConvexPolyhedron) (e : Finset Point3) :
    e ∈ edgesFinset P ↔ ∃ x y, x ∈ P.vertices ∧ y ∈ P.vertices ∧ IsEdge P x y ∧ e = {x, y} := by
  simp only [edgesFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hedge⟩, rfl⟩; exact ⟨x, y, hx, hy, hedge, rfl⟩
  · rintro ⟨x, y, hx, hy, hedge, rfl⟩; exact ⟨x, y, ⟨⟨hx, hy⟩, hedge⟩, rfl⟩

/-- Euler's polyhedron formula `V + F = E + 2` and the base-facet polygon edge count
    `((edgesFinset P).filter (· ⊆ F₀)).card = F₀.card` proved simultaneously by the 1D sweep. -/
private theorem euler_and_facet_edge_count (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F₀ : Finset Point3} (hF₀ : F₀ ∈ facets P) :
    P.vertices.card + (facets P).card = (edgesFinset P).card + 2 ∧
    ((edgesFinset P).filter (fun e => e ⊆ F₀)).card = F₀.card := by
  obtain ⟨L⟩ := exists_schlegelLift P h0 hF₀
  obtain ⟨lam, _, _, hinj⟩ := L.exists_generic_sweep h0
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  have hVne : P.vertices.Nonempty := Finset.card_pos.mp (by have := isFacet_card_ge_three ((mem_facets_iff P F₀).mp hF₀); have := Finset.card_le_card hF₀sub; omega)
  obtain ⟨v_min, hv_min, hmin⟩ := P.vertices.exists_min_image (L.sweepVal lam) hVne
  obtain ⟨v_max, hv_max, hmax⟩ := P.vertices.exists_max_image (L.sweepVal lam) hVne
  have hv_min_F0 : v_min ∈ F₀ := by
    by_contra hnot; obtain ⟨⟨x, hx, hxv⟩, _⟩ := L.not_extreme_of_not_mem_base h0 lam hv_min hnot
    linarith [hmin x hx]
  have hv_max_F0 : v_max ∈ F₀ := by
    by_contra hnot; obtain ⟨_, ⟨z, hz, hvz⟩⟩ := L.not_extreme_of_not_mem_base h0 lam hv_max hnot
    linarith [hmax z hz]
  have hmin_ne_max : v_min ≠ v_max := by
    intro heq
    have hcard : 3 ≤ P.vertices.card := (isFacet_card_ge_three ((mem_facets_iff P F₀).mp hF₀)).trans (Finset.card_le_card hF₀sub)
    obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne (by omega : 1 < P.vertices.card) v_min
    have h1 := hmin w hw; have h2 := hmax w hw; rw [← heq] at h2
    exact hwne (hinj hw hv_min (le_antisymm h2 h1))
  let ER : Point3 → Finset Point3 := fun v =>
    P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w)
  let ER_base : Point3 → Finset Point3 := fun v =>
    P.vertices.filter (fun w => w ∈ F₀ ∧ L.sweepVal lam v < L.sweepVal lam w ∧ IsEdge P v w)
  let ER_int : Point3 → Finset Point3 := fun v =>
    P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w ∧
      ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {v, w})
  let F_start : Point3 → Finset (Finset Point3) := fun v =>
    ((facets P).erase F₀).filter (fun F => v ∈ F ∧ ∀ x ∈ F, L.sweepVal lam v ≤ L.sweepVal lam x)
  -- Partition edgesFinset P by left endpoint!
  have hE_eq_sum : (edgesFinset P).card = ∑ v ∈ P.vertices, (ER v).card := by
    have hbij : edgesFinset P = (P.vertices.sigma ER).image (fun p => ({p.1, p.2} : Finset Point3)) := by
      ext e; simp only [mem_edgesFinset_iff, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, ER]
      constructor
      · rintro ⟨x, y, hx, hy, hedge, rfl⟩
        have hxy : x ≠ y := ((isEdge_iff_facets_inter P).mp hedge).2.2.1
        rcases lt_or_gt_of_ne (fun h => hxy (hinj hx hy h)) with hlt | hgt
        · exact ⟨⟨x, y⟩, ⟨hx, hy, hlt, hedge⟩, rfl⟩
        · have hedge' : IsEdge P y x := by
            obtain ⟨_, _, _, F, G, hF, hG, hFG, hp⟩ := (isEdge_iff_facets_inter P).mp hedge
            exact (isEdge_iff_facets_inter P).mpr ⟨hy, hx, hxy.symm, F, G, hF, hG, hFG, by rw [Finset.pair_comm]; exact hp⟩
          exact ⟨⟨y, x⟩, ⟨hy, hx, hgt, hedge'⟩, Finset.pair_comm y x⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy, _, hedge⟩, rfl⟩
        exact ⟨x, y, hx, hy, hedge, rfl⟩
    rw [hbij, Finset.card_image_of_injOn, Finset.card_sigma]
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, ER] at hp hq
    dsimp only at hpq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset Point3) := hpq ▸ Finset.mem_insert_self p.1 {p.2}
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset Point3) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with h1 | h1
    · rcases hp2 with h2 | h2
      · exfalso; rw [h1, h2] at hp; exact lt_irrefl _ hp.2.2.1
      · exact Sigma.ext h1 (heq_of_eq h2)
    · rcases hp2 with h2 | h2
      · exfalso; rw [h1, h2] at hp; linarith [hq.2.2.1]
      · exfalso; rw [h1, h2] at hp; exact lt_irrefl _ hp.2.2.1
  -- Partition base edges by left endpoint!
  have hEbase_eq_sum : ((edgesFinset P).filter (fun e => e ⊆ F₀)).card = ∑ v ∈ F₀, (ER_base v).card := by
    have hbij : (edgesFinset P).filter (fun e => e ⊆ F₀) =
        (F₀.sigma ER_base).image (fun p => ({p.1, p.2} : Finset Point3)) := by
      ext e; simp only [Finset.mem_filter, mem_edgesFinset_iff, Finset.mem_image, Finset.mem_sigma, ER_base]
      constructor
      · rintro ⟨⟨x, y, hx, hy, hedge, rfl⟩, hsub⟩
        have hxF0 : x ∈ F₀ := hsub (Finset.mem_insert_self x {y})
        have hyF0 : y ∈ F₀ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hxy : x ≠ y := ((isEdge_iff_facets_inter P).mp hedge).2.2.1
        rcases lt_or_gt_of_ne (fun h => hxy (hinj hx hy h)) with hlt | hgt
        · exact ⟨⟨x, y⟩, ⟨hxF0, hy, hyF0, hlt, hedge⟩, rfl⟩
        · have hedge' : IsEdge P y x := by
            obtain ⟨_, _, _, F, G, hF, hG, hFG, hp⟩ := (isEdge_iff_facets_inter P).mp hedge
            exact (isEdge_iff_facets_inter P).mpr ⟨hy, hx, hxy.symm, F, G, hF, hG, hFG, by rw [Finset.pair_comm]; exact hp⟩
          exact ⟨⟨y, x⟩, ⟨hyF0, hx, hxF0, hgt, hedge'⟩, Finset.pair_comm y x⟩
      · rintro ⟨⟨x, y⟩, ⟨hxF0, hy, hyF0, _, hedge⟩, rfl⟩
        refine ⟨⟨x, y, hF₀sub hxF0, hy, hedge, rfl⟩, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    rw [hbij, Finset.card_image_of_injOn, Finset.card_sigma]
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, ER_base] at hp hq
    dsimp only at hpq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset Point3) := hpq ▸ Finset.mem_insert_self p.1 {p.2}
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset Point3) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with h1 | h1
    · rcases hp2 with h2 | h2
      · exfalso; rw [h1, h2] at hp; exact lt_irrefl _ hp.2.2.2.1
      · exact Sigma.ext h1 (heq_of_eq h2)
    · rcases hp2 with h2 | h2
      · exfalso; rw [h1, h2] at hp; linarith [hq.2.2.2.1]
      · exfalso; rw [h1, h2] at hp; exact lt_irrefl _ hp.2.2.2.1
  -- Partition upper facets by unique min-sweepVal vertex!
  have hFup_eq_sum : ((facets P).erase F₀).card = ∑ v ∈ P.vertices, (F_start v).card := by
    have hbij : (facets P).erase F₀ = (P.vertices.sigma F_start).image (fun p => p.2) := by
      ext F; simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, F_start]
      constructor
      · intro hF
        have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
        have hFne : F.Nonempty := Finset.card_pos.mp (by have := isFacet_card_ge_three ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2); omega)
        obtain ⟨v, hvF, hvmin⟩ := F.exists_min_image (L.sweepVal lam) hFne
        exact ⟨⟨v, F⟩, ⟨hFsub hvF, hF, hvF, hvmin⟩, rfl⟩
      · rintro ⟨⟨v, G⟩, ⟨_, hG, _, _⟩, rfl⟩; exact hG
    rw [hbij, Finset.card_image_of_injOn, Finset.card_sigma]
    intro p hp q hq hpq
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, F_start] at hp hq
    dsimp only at hpq; subst hpq
    have hle1 := hp.2.2.2 q1 hq.2.2.1
    have hle2 := hq.2.2.2 p1 hp.2.2.1
    exact Sigma.ext (hinj hp.1 hq.1 (le_antisymm hle1 hle2)) HEq.rfl
  -- Disjoint decomposition ER v = ER_int v ∪ ER_base v (for v ∈ F₀) or ER_int v (for v ∉ F₀)!
  have hER_split : ∀ v ∈ P.vertices, (ER v).card = (ER_int v).card + if v ∈ F₀ then (ER_base v).card else 0 := by
    intro v hv
    by_cases hvF0 : v ∈ F₀
    · rw [if_pos hvF0]
      have hunion : ER v = ER_int v ∪ ER_base v := by
        ext w; simp only [ER, ER_int, ER_base, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hwV, hvw, hedge⟩
          obtain ⟨_, _, hvw_ne, F₁, F₂, hF₁, hF₂, hF12, hp⟩ := (isEdge_iff_facets_inter P).mp hedge
          have hF₁m := (mem_facets_iff P F₁).mpr hF₁
          have hF₂m := (mem_facets_iff P F₂).mpr hF₂
          by_cases h10 : F₁ = F₀
          · have hwF0 : w ∈ F₀ := by rw [← h10]; exact (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
            exact Or.inr ⟨hwV, hwF0, hvw, hedge⟩
          · by_cases h20 : F₂ = F₀
            · have hwF0 : w ∈ F₀ := by rw [← h20]; exact (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
              exact Or.inr ⟨hwV, hwF0, hvw, hedge⟩
            · exact Or.inl ⟨hwV, hvw, F₁, Finset.mem_erase.mpr ⟨h10, hF₁m⟩, F₂, Finset.mem_erase.mpr ⟨h20, hF₂m⟩, hF12, hp⟩
        · rintro (⟨hwV, hvw, F, hF, G, hG, hFG, hp⟩ | ⟨hwV, _, hvw, hedge⟩)
          · have hvw_ne : v ≠ w := fun e => by rw [e] at hvw; exact lt_irrefl _ hvw
            exact ⟨hwV, hvw, (isEdge_iff_facets_inter P).mpr ⟨hv, hwV, hvw_ne, F, G,
              (mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2,
              (mem_facets_iff P G).mp (Finset.mem_erase.mp hG).2, hFG, hp⟩⟩
          · exact ⟨hwV, hvw, hedge⟩
      have hdisj : Disjoint (ER_int v) (ER_base v) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        obtain ⟨hwV, hvw, F, hF, G, hG, hFG, hp⟩ := Finset.mem_filter.mp hw1
        obtain ⟨_, hwF0, _, _⟩ := Finset.mem_filter.mp hw2
        have hvw_ne : v ≠ w := fun e => by rw [e] at hvw; exact lt_irrefl _ hvw
        have hv12 : v ∈ F ∩ G := hp ▸ Finset.mem_insert_self v {w}
        have hw12 : w ∈ F ∩ G := hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        rcases edge_unique_two_facets P h0 hvw_ne (Finset.mem_erase.mp hF).2 (Finset.mem_erase.mp hG).2 hF₀ hFG
          (Finset.mem_inter.mp hv12).1 (Finset.mem_inter.mp hw12).1
          (Finset.mem_inter.mp hv12).2 (Finset.mem_inter.mp hw12).2 hvF0 hwF0 with h | h
        · exact (Finset.mem_erase.mp hF).1 h.symm
        · exact (Finset.mem_erase.mp hG).1 h.symm
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    · rw [if_neg hvF0, add_zero]
      congr 1; ext w; simp only [ER, ER_int, Finset.mem_filter]
      constructor
      · rintro ⟨hwV, hvw, hedge⟩
        obtain ⟨_, _, _, F₁, F₂, hF₁, hF₂, hF12, hp⟩ := (isEdge_iff_facets_inter P).mp hedge
        have hv12 : v ∈ F₁ ∩ F₂ := hp ▸ Finset.mem_insert_self v {w}
        have h10 : F₁ ≠ F₀ := fun e => hvF0 (e ▸ (Finset.mem_inter.mp hv12).1)
        have h20 : F₂ ≠ F₀ := fun e => hvF0 (e ▸ (Finset.mem_inter.mp hv12).2)
        exact ⟨hwV, hvw, F₁, Finset.mem_erase.mpr ⟨h10, (mem_facets_iff P F₁).mpr hF₁⟩,
          F₂, Finset.mem_erase.mpr ⟨h20, (mem_facets_iff P F₂).mpr hF₂⟩, hF12, hp⟩
      · rintro ⟨hwV, hvw, F, hF, G, hG, hFG, hp⟩
        have hvw_ne : v ≠ w := fun e => by rw [e] at hvw; exact lt_irrefl _ hvw
        exact ⟨hwV, hvw, (isEdge_iff_facets_inter P).mpr ⟨hv, hwV, hvw_ne, F, G,
          (mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2,
          (mem_facets_iff P G).mp (Finset.mem_erase.mp hG).2, hFG, hp⟩⟩
  -- Per-vertex identity for all v ∈ P.vertices.erase v_max!
  have hper_v : ∀ v ∈ P.vertices.erase v_max, (ER v).card = (F_start v).card + 1 := by
    intro v hv_er
    have hv := Finset.mem_of_mem_erase hv_er
    have hv_ne_max := (Finset.mem_erase.mp hv_er).1
    have hv_lt_max : L.sweepVal lam v < L.sweepVal lam v_max :=
      lt_of_le_of_ne (hmax v hv) (fun e => hv_ne_max (hinj hv hv_max e))
    let others := P.vertices.erase v
    obtain ⟨gap, hgap, hgap_le⟩ := exists_pos_le_finset others (fun x => |L.sweepVal lam x - L.sweepVal lam v|)
      (fun x hx => abs_pos.mpr (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hx).1 (hinj (Finset.mem_of_mem_erase hx) hv e))))
    let t := L.sweepVal lam v + gap / 2
    have hvt : L.sweepVal lam v < t := by dsimp [t]; linarith
    have hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y := by
      have := hgap_le v_max (Finset.mem_erase.mpr ⟨hv_ne_max.symm, hv_max⟩)
      rw [abs_of_pos (sub_pos.mpr hv_lt_max)] at this
      exact ⟨v_max, hv_max, by dsimp [t]; linarith⟩
    have hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t := fun x hx e => by
      by_cases hxv : x = v
      · subst hxv; linarith
      · have := hgap_le x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        rw [e, show t - L.sweepVal lam v = gap / 2 by dsimp [t]; ring, abs_of_pos (by linarith)] at this; linarith
    have hjust : ∀ x ∈ P.vertices, L.sweepVal lam x < t ↔ L.sweepVal lam x ≤ L.sweepVal lam v := fun x hx => by
      constructor
      · intro hxt
        by_contra hgt; push Not at hgt
        have := hgap_le x (Finset.mem_erase.mpr ⟨fun e => by rw [e] at hgt; exact lt_irrefl _ hgt, hx⟩)
        rw [abs_of_pos (sub_pos.mpr hgt)] at this; dsimp [t] at hxt; linarith
      · intro hle; linarith
    obtain ⟨_, k, hk_pos, _, _, hcard_inc, hcard_ERint⟩ := L.right_block_and_edges h0 hF₀ lam hinj hv t ⟨v, hv, hvt⟩ hR hnv hjust
    let sl := L.sliceAt h0 hF₀ lam hinj t ⟨v, hv, hvt⟩ hR hnv
    let IncR := sl.active.filter (fun F => v ∈ F)
    let F_pass := ((facets P).erase F₀).filter (fun F => v ∈ F ∧
      (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) ∧ (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z))
    have hIncR_split : IncR = F_start v ∪ F_pass := by
      ext F; dsimp only [IncR, F_start, F_pass, sl]
      simp only [Finset.mem_union, Finset.mem_filter]
      rw [L.mem_sliceAt_active_iff h0 hF₀ lam hinj t ⟨v, hv, hvt⟩ hR hnv F]
      constructor
      · rintro ⟨⟨hF, _, ⟨z, hzF, htz⟩⟩, hvF⟩
        by_cases hex : ∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v
        · exact Or.inr ⟨hF, hvF, hex, ⟨z, hzF, by linarith⟩⟩
        · push Not at hex; exact Or.inl ⟨hF, hvF, hex⟩
      · rintro (⟨hF, hvF, hminF⟩ | ⟨hF, hvF, _, ⟨z, hzF, hvz⟩⟩)
        · have hF3 := isFacet_card_ge_three ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2)
          obtain ⟨z, hzF, hzv⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) v
          have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
          have hvz : L.sweepVal lam v < L.sweepVal lam z :=
            lt_of_le_of_ne (hminF z hzF) (fun e => hzv (hinj (hFsub hzF) hv e.symm))
          have htz : t < L.sweepVal lam z :=
            lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvz ((hjust z (hFsub hzF)).mp h))) (hnv z (hFsub hzF)).symm
          exact ⟨⟨hF, ⟨v, hvF, hvt⟩, ⟨z, hzF, htz⟩⟩, hvF⟩
        · have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
          have htz : t < L.sweepVal lam z :=
            lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvz ((hjust z (hFsub hzF)).mp h))) (hnv z (hFsub hzF)).symm
          exact ⟨⟨hF, ⟨v, hvF, hvt⟩, ⟨z, hzF, htz⟩⟩, hvF⟩
    have hdisj_F : Disjoint (F_start v) F_pass := by
      rw [Finset.disjoint_left]; intro F h1 h2
      obtain ⟨_, _, hminF⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, ⟨x, hxF, hxv⟩, _⟩ := Finset.mem_filter.mp h2
      linarith [hminF x hxF]
    have hsum_k : (F_start v).card + F_pass.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj_F, ← hIncR_split]; exact hcard_inc
    have hERint_k : (ER_int v).card = k - 1 := hcard_ERint
    have hER_v := hER_split v hv
    by_cases hvF0 : v ∈ F₀
    · rw [if_pos hvF0] at hER_v
      by_cases hvm : v = v_min
      · have hFp0 : F_pass = ∅ := by
          ext F; simp only [F_pass, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hF _ ⟨x, hxF, hxv⟩ _
          have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
          rw [hvm] at hxv; linarith [hmin x (hFsub hxF)]
        have hbase2 : (ER_base v).card = 2 := by
          rw [hvm]; exact L.base_edges_at_vmin h0 hF₀ lam hinj hv_min hmin
        rw [hFp0, Finset.card_empty] at hsum_k
        omega
      · have hL_ex : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v :=
          ⟨v_min, hv_min, lt_of_le_of_ne (hmin v hv) (fun e => hvm (hinj hv_min hv e).symm)⟩
        obtain ⟨F_p, _, _, _, _, hFp_eq, hbase1, _, _, _⟩ :=
          L.passing_facets_base_mid h0 hF₀ lam hinj hv hvF0 hL_ex ⟨v_max, hv_max, hv_lt_max⟩
        have hFp1 : F_pass.card = 1 := by dsimp only [F_pass]; rw [hFp_eq, Finset.card_singleton]
        have hbase1' : (ER_base v).card = 1 := hbase1
        omega
    · rw [if_neg hvF0, add_zero] at hER_v
      obtain ⟨F_bot, F_top, _, _, hne_bt, _, hFp_eq, _, _⟩ := L.passing_facets_internal h0 hF₀ lam hinj hv hvF0
      have hFp2 : F_pass.card = 2 := by dsimp only [F_pass]; rw [hFp_eq, Finset.card_pair hne_bt]
      omega
  -- Compute ER v_max = ∅ and F_start v_max = ∅!
  have hER_max : (ER v_max).card = 0 := by
    rw [Finset.card_eq_zero]; ext w; simp only [ER, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hwV hgt _; linarith [hmax w hwV]
  have hFs_max : (F_start v_max).card = 0 := by
    rw [Finset.card_eq_zero]; ext F; simp only [F_start, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hF hvF hminF
    have hF3 := isFacet_card_ge_three ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2)
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    obtain ⟨z, hzF, hzv⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) v_max
    exact hzv (hinj (hFsub hzF) hv_max (le_antisymm (hmax z (hFsub hzF)) (hminF z hzF)))
  -- Assemble Euler's formula!
  have hEuler : P.vertices.card + (facets P).card = (edgesFinset P).card + 2 := by
    rw [hE_eq_sum, ← Finset.add_sum_erase _ _ hv_max, hER_max, zero_add]
    have hsum1 : ∑ v ∈ P.vertices.erase v_max, (ER v).card =
        (∑ v ∈ P.vertices.erase v_max, (F_start v).card) + (P.vertices.erase v_max).card := by
      calc ∑ v ∈ P.vertices.erase v_max, (ER v).card
          = ∑ v ∈ P.vertices.erase v_max, ((F_start v).card + 1) := Finset.sum_congr rfl hper_v
        _ = (∑ v ∈ P.vertices.erase v_max, (F_start v).card) + (P.vertices.erase v_max).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hFsum : ∑ v ∈ P.vertices.erase v_max, (F_start v).card = ((facets P).erase F₀).card := by
      rw [hFup_eq_sum, ← Finset.add_sum_erase _ _ hv_max, hFs_max, zero_add]
    rw [hsum1, hFsum, Finset.card_erase_of_mem hv_max, Finset.card_erase_of_mem hF₀]
    have hV1 : 1 ≤ P.vertices.card := Finset.card_pos.mpr hVne
    have hF1 : 1 ≤ (facets P).card := Finset.card_pos.mpr ⟨F₀, hF₀⟩
    omega
  -- Assemble base-facet polygon edge count!
  have hF0_edges : ((edgesFinset P).filter (fun e => e ⊆ F₀)).card = F₀.card := by
    rw [hEbase_eq_sum, ← Finset.add_sum_erase _ _ hv_max_F0]
    have hmax0 : (ER_base v_max).card = 0 := by
      rw [Finset.card_eq_zero]; ext w; simp only [ER_base, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hwV _ hgt _; linarith [hmax w hwV]
    rw [hmax0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmin_ne_max, hv_min_F0⟩)]
    have hmin2 : (ER_base v_min).card = 2 := L.base_edges_at_vmin h0 hF₀ lam hinj hv_min hmin
    have hmid1 : ∑ v ∈ (F₀.erase v_max).erase v_min, (ER_base v).card = ((F₀.erase v_max).erase v_min).card := by
      calc ∑ v ∈ (F₀.erase v_max).erase v_min, (ER_base v).card
          = ∑ _v ∈ (F₀.erase v_max).erase v_min, 1 := Finset.sum_congr rfl fun v hv => by
            have hv_ne_min := (Finset.mem_erase.mp hv).1
            have hv1 := Finset.mem_of_mem_erase hv
            have hv_ne_max := (Finset.mem_erase.mp hv1).1
            have hvF0 := Finset.mem_of_mem_erase hv1
            have hvV := hF₀sub hvF0
            have hL_ex : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v :=
              ⟨v_min, hv_min, lt_of_le_of_ne (hmin v hvV) (fun e => hv_ne_min (hinj hv_min hvV e).symm)⟩
            have hR_ex : ∃ z ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam z :=
              ⟨v_max, hv_max, lt_of_le_of_ne (hmax v hvV) (fun e => hv_ne_max (hinj hvV hv_max e))⟩
            obtain ⟨_, _, _, _, _, _, hbase1, _, _, _⟩ :=
              L.passing_facets_base_mid h0 hF₀ lam hinj hvV hvF0 hL_ex hR_ex
            exact hbase1
        _ = ((F₀.erase v_max).erase v_min).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hmin2, hmid1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmin_ne_max, hv_min_F0⟩),
      Finset.card_erase_of_mem hv_max_F0]
    have hF0_3 := isFacet_card_ge_three ((mem_facets_iff P F₀).mp hF₀)
    omega
  exact ⟨hEuler, hF0_edges⟩

/-- Double counting edge-facet incidences: `2 * E = ∑_{F ∈ facets P} F.card`. -/
private theorem two_mul_edges_eq_sum_facet_cards (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    2 * (edgesFinset P).card = ∑ F ∈ facets P, F.card := by
  have hsum_F : ∑ F ∈ facets P, F.card = ∑ F ∈ facets P, ((edgesFinset P).filter (fun e => e ⊆ F)).card :=
    Finset.sum_congr rfl fun F hF => (euler_and_facet_edge_count P h0 hF).2.symm
  have hswap : ∑ F ∈ facets P, ((edgesFinset P).filter (fun e => e ⊆ F)).card =
      ∑ e ∈ edgesFinset P, ((facets P).filter (fun F => e ⊆ F)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have heach2 : ∀ e ∈ edgesFinset P, ((facets P).filter (fun F => e ⊆ F)).card = 2 := by
    intro e he
    obtain ⟨x, y, _, _, hedge, rfl⟩ := (mem_edgesFinset_iff P e).mp he
    obtain ⟨_, _, hxy, F₁, F₂, hF₁, hF₂, hF12, hpair⟩ := (isEdge_iff_facets_inter P).mp hedge
    have hF₁m := (mem_facets_iff P F₁).mpr hF₁
    have hF₂m := (mem_facets_iff P F₂).mpr hF₂
    have hx12 : x ∈ F₁ ∩ F₂ := hpair ▸ Finset.mem_insert_self x {y}
    have hy12 : y ∈ F₁ ∩ F₂ := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hfilt_eq : (facets P).filter (fun F => ({x, y} : Finset Point3) ⊆ F) = {F₁, F₂} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hFm, hsub⟩
        exact edge_unique_two_facets P h0 hxy hF₁m hF₂m hFm hF12
          (Finset.mem_inter.mp hx12).1 (Finset.mem_inter.mp hy12).1
          (Finset.mem_inter.mp hx12).2 (Finset.mem_inter.mp hy12).2
          (hsub (Finset.mem_insert_self x {y}))
          (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      · rintro (rfl | rfl)
        · refine ⟨hF₁m, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (Finset.mem_inter.mp hx12).1
          · exact (Finset.mem_inter.mp hy12).1
        · refine ⟨hF₂m, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (Finset.mem_inter.mp hx12).2
          · exact (Finset.mem_inter.mp hy12).2
    rw [hfilt_eq, Finset.card_pair hF12]
  rw [hsum_F, hswap, Finset.sum_congr rfl heach2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- By Euler's formula, either `P` or its polar dual `P*` has a triangular facet (`card = 3`). -/
private theorem exists_triangle_or_dual_triangle (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3))) :
    (∃ F ∈ facets P, F.card = 3) ∨ (∃ K ∈ facets (dualPolyhedron P h0), K.card = 3) := by
  by_contra hno; push Not at hno
  obtain ⟨x₀, hx₀, _, _, _, _, _, _, _⟩ := exists_simplex_vertices P
  have hFne : (facets P).Nonempty := by
    have h3 := vertex_in_three_facets P h0 hx₀
    obtain ⟨F, hF⟩ := Finset.card_pos.mp (by omega : 0 < ((facets P).filter (fun F => x₀ ∈ F)).card)
    exact ⟨F, (Finset.mem_filter.mp hF).1⟩
  obtain ⟨F₀, hF₀⟩ := hFne
  have hEuler := (euler_and_facet_edge_count P h0 hF₀).1
  have h2E := two_mul_edges_eq_sum_facet_cards P h0
  have h4F : 4 * (facets P).card ≤ ∑ F ∈ facets P, F.card := by
    calc 4 * (facets P).card = ∑ _F ∈ facets P, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ F ∈ facets P, F.card := Finset.sum_le_sum fun F hF => by
          have h3 := isFacet_card_ge_three ((mem_facets_iff P F).mp hF)
          have hne3 := hno.1 F hF
          omega
  have h4V : 4 * P.vertices.card ≤ ∑ F ∈ facets P, F.card := by
    have hswap : ∑ x ∈ P.vertices, ((facets P).filter (fun F => x ∈ F)).card = ∑ F ∈ facets P, F.card := by
      have h1 : ∀ F ∈ facets P, F.card = (P.vertices.filter (fun x => x ∈ F)).card := fun F hF => by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ((mem_facets_iff P F).mp hF).1]
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    rw [← hswap]
    calc 4 * P.vertices.card = ∑ _x ∈ P.vertices, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ P.vertices, ((facets P).filter (fun F => x ∈ F)).card := Finset.sum_le_sum fun x hx => by
          let Kx := ((facets P).filter (fun F => x ∈ F)).image (facetNormal P h0)
          have hKx_mem : Kx ∈ facets (dualPolyhedron P h0) := by
            rw [facets_dualPolyhedron P h0]; exact Finset.mem_image_of_mem _ hx
          have hKx_card : Kx.card = ((facets P).filter (fun F => x ∈ F)).card :=
            Finset.card_image_of_injOn (fun F hF G hG heq =>
              facetNormal_injOn P h0 (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hG).1 heq)
          have h3 := isFacet_card_ge_three ((mem_facets_iff _ _).mp hKx_mem)
          have hne3 := hno.2 Kx hKx_mem
          omega
  omega

/- --- Section 4E: Sweep-Line Exactness for Triangular Base (`sweep_exact_lift`) --- -/

/-- Consecutive adjacent pairs of the prefix `C[0 .. i]` of a list `C`. -/
private def listEdgePrefix {α : Type*} : List α → ℕ → List (α × α)
  | _, 0 => []
  | a :: b :: t, n + 1 => (a, b) :: listEdgePrefix (b :: t) n
  | _, _ + 1 => []

private lemma listEdgePrefix_succ {α : Type*} :
    ∀ (C : List α) (i : ℕ) (hi : i + 1 < C.length),
      listEdgePrefix C (i + 1) = listEdgePrefix C i ++ [(C[i]'(Nat.lt_of_succ_lt hi), C[i + 1]'hi)]
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | _ :: _ :: _, 0, _ => rfl
  | a :: b :: t, i + 1, hi => by
    simp only [listEdgePrefix]
    rw [listEdgePrefix_succ (b :: t) i (by simp only [List.length_cons] at hi ⊢; omega)]
    rfl

private lemma listEdgePrefix_sum_eq {α : Type*} (η : α → α → ℝ) (C : List α) {i : ℕ} (hi : i < C.length) :
    ((listEdgePrefix C i).map (fun p => η p.1 p.2)).sum =
      ∑ j ∈ Finset.range i, if hj : j + 1 < C.length then η (C[j]'(Nat.lt_of_succ_lt hj)) (C[j + 1]'hj) else 0 := by
  induction i with
  | zero => simp [listEdgePrefix]
  | succ i ih =>
    rw [listEdgePrefix_succ C i hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, dif_pos hi, ih (Nat.lt_of_succ_lt hi)]

private lemma listEdgePrefix_telescope {α : Type*} (g : α → ℝ) (C : List α) {i : ℕ} (hi : i < C.length) :
    ((listEdgePrefix C i).map (fun p => g p.2 - g p.1)).sum = g (C[i]'hi) - g (C[0]'(by omega)) := by
  induction i with
  | zero => simp [listEdgePrefix]
  | succ i ih =>
    rw [listEdgePrefix_succ C i hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (Nat.lt_of_succ_lt hi)]
    ring

private lemma listEdgePrefix_mem {α : Type*} {C : List α} {i : ℕ} (hi : i < C.length)
    {p : α × α} (hp : p ∈ listEdgePrefix C i) :
    ∃ (j : ℕ) (hj : j + 1 < C.length), j < i ∧ p = (C[j]'(Nat.lt_of_succ_lt hj), C[j + 1]'hj) := by
  induction i with
  | zero => simp [listEdgePrefix] at hp
  | succ i ih =>
    rw [listEdgePrefix_succ C i hi, List.mem_append, List.mem_singleton] at hp
    rcases hp with h1 | h2
    · obtain ⟨j, hj, hji, hpj⟩ := ih (Nat.lt_of_succ_lt hi) h1
      exact ⟨j, hj, Nat.lt_succ_of_lt hji, hpj⟩
    · exact ⟨i, hi, Nat.lt_succ_self i, h2⟩

/-- Triangular base geometry (`F₀.card = 3`): `F₀ = {L.b0, L.b1, L.b2}`, `sweepVal ∈ [0, 1]`,
    interior points satisfy `0 < q.2 < 1`, and `sl.chain[0] = F_01` is CONSTANT across all slices `t ∈ (0, 1)`. -/
private lemma SchlegelLift.tri_base_properties {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (hF₀_tri : F₀.card = 3) (L : SchlegelLift P F₀)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3)) :
    F₀ = {L.b0, L.b1, L.b2} ∧
    L.sweepVal lam L.b0 = 0 ∧ L.sweepVal lam L.b2 = lam ∧ L.sweepVal lam L.b1 = 1 ∧
    (∀ x ∈ P.vertices, 0 ≤ L.sweepVal lam x ∧ L.sweepVal lam x ≤ 1) ∧
    (∀ q : ℝ × ℝ, 0 < L.env h0 q → 0 < q.2 ∧ q.2 < 1) ∧
    ∃ F_01 ∈ (facets P).erase F₀, L.b0 ∈ F_01 ∧ L.b1 ∈ F_01 ∧
      ∀ (t : ℝ) (hL : ∃ x ∈ P.vertices, L.sweepVal lam x < t)
        (hR : ∃ y ∈ P.vertices, t < L.sweepVal lam y)
        (hnv : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ t),
        (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).chain[0]'(by
          rw [(L.sliceAt h0 hF₀ lam hinj t hL hR hnv).chain_length]
          exact Finset.card_pos.mpr (L.sliceAt h0 hF₀ lam hinj t hL hR hnv).active_nonempty) = F_01 := by
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  have hb01 : L.b0 ≠ L.b1 := fun e => by
    have h0' := congrArg (fun z : Point3 => z 0) (L.hmap_b0.symm.trans (e ▸ L.hmap_b1))
    rw [mk3_0, mk3_0] at h0'; norm_num at h0'
  have hb02 : L.b0 ≠ L.b2 := fun e => by
    have h1' := congrArg (fun z : Point3 => z 1) (L.hmap_b0.symm.trans (e ▸ L.hmap_b2))
    rw [mk3_1, mk3_1] at h1'; norm_num at h1'
  have hb12 : L.b1 ≠ L.b2 := fun e => by
    have h0' := congrArg (fun z : Point3 => z 0) (L.hmap_b1.symm.trans (e ▸ L.hmap_b2))
    rw [mk3_0, mk3_0] at h0'; norm_num at h0'
  have hF0_eq : F₀ = {L.b0, L.b1, L.b2} := by
    have hsub : ({L.b0, L.b1, L.b2} : Finset Point3) ⊆ F₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact L.hb0
      · exact L.hb1
      · exact L.hb2
    have hcard : ({L.b0, L.b1, L.b2} : Finset Point3).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hb12]
      simp [hb01, hb02]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hs0 : L.sweepVal lam L.b0 = 0 := by
    dsimp only [SchlegelLift.sweepVal, SchlegelLift.proj]; rw [L.hmap_b0, mk3_0, mk3_1]; ring
  have hs1 : L.sweepVal lam L.b1 = 1 := by
    dsimp only [SchlegelLift.sweepVal, SchlegelLift.proj]; rw [L.hmap_b1, mk3_0, mk3_1]; ring
  have hs2 : L.sweepVal lam L.b2 = lam := by
    dsimp only [SchlegelLift.sweepVal, SchlegelLift.proj]; rw [L.hmap_b2, mk3_0, mk3_1]; ring
  have hs_bounds : ∀ x ∈ P.vertices, 0 ≤ L.sweepVal lam x ∧ L.sweepVal lam x ≤ 1 := by
    have hVne : P.vertices.Nonempty := ⟨L.b0, hF₀sub L.hb0⟩
    obtain ⟨v_min, hv_min, hmin⟩ := P.vertices.exists_min_image (L.sweepVal lam) hVne
    obtain ⟨v_max, hv_max, hmax⟩ := P.vertices.exists_max_image (L.sweepVal lam) hVne
    have hmin_F0 : v_min ∈ F₀ := by
      by_contra hnot; obtain ⟨⟨y, hy, hyv⟩, _⟩ := L.not_extreme_of_not_mem_base h0 lam hv_min hnot
      linarith [hmin y hy]
    have hmax_F0 : v_max ∈ F₀ := by
      by_contra hnot; obtain ⟨_, ⟨y, hy, hvy⟩⟩ := L.not_extreme_of_not_mem_base h0 lam hv_max hnot
      linarith [hmax y hy]
    have hmin_ge0 : 0 ≤ L.sweepVal lam v_min := by
      rw [hF0_eq] at hmin_F0; simp only [Finset.mem_insert, Finset.mem_singleton] at hmin_F0
      rcases hmin_F0 with rfl | rfl | rfl <;> linarith
    have hmax_le1 : L.sweepVal lam v_max ≤ 1 := by
      rw [hF0_eq] at hmax_F0; simp only [Finset.mem_insert, Finset.mem_singleton] at hmax_F0
      rcases hmax_F0 with rfl | rfl | rfl <;> linarith
    exact fun x hx => ⟨le_trans hmin_ge0 (hmin x hx), le_trans (hmax x hx) hmax_le1⟩
  -- Every q with 0 ≤ L.env h0 q lies in conv{(0,0), (1,0), (0,1)}, and if 0 < L.env h0 q then 0 < q.2 < 1!
  have hbase_conv : ∀ q : ℝ × ℝ, 0 ≤ L.env h0 q →
      ∃ w0 w1 w2 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧ q.1 = w1 ∧ q.2 = w2 := by
    intro q hq_nn
    let Ptilde := perspPolyhedron L.fr P L.hZ
    have hPV : Ptilde.vertices = P.vertices.image (perspMap L.fr) := rfl
    let u := mk3 q.1 q.2 0
    have hu_in : u ∈ convexHull ℝ (Ptilde.vertices : Set Point3) := by
      rw [L.hHull_iff]; refine ⟨by change (mk3 q.1 q.2 0) 2 ≥ 0; rw [mk3_2], fun F hF => ?_⟩
      change (mk3 q.1 q.2 0) 2 ≤ L.aF F * (mk3 q.1 q.2 0) 0 + L.bF F * (mk3 q.1 q.2 0) 1 + L.cF F
      rw [mk3_0, mk3_1, mk3_2]
      exact le_trans hq_nn (Finset.inf'_le (fun G => L.ell G q) hF)
    let vn := mk3 0 0 (-1)
    have hle_vn : ∀ z ∈ Ptilde.vertices, inner ℝ vn z ≤ 0 := by
      intro z hz; rw [hPV] at hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [inner3_expand]; dsimp only [vn]; rw [mk3_0, mk3_1, mk3_2]
      by_cases hx0 : x ∈ F₀
      · rw [L.hz_base x hx0]; ring_nf; linarith
      · linarith [L.hz_int x hx hx0]
    have hfilt_vn : Ptilde.vertices.filter (fun z => inner ℝ vn z = 0) = F₀.image (perspMap L.fr) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hz, heq⟩; rw [hPV] at hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [inner3_expand] at heq; dsimp only [vn] at heq; rw [mk3_0, mk3_1, mk3_2] at heq
        have hxF0 : x ∈ F₀ := by by_contra hnot; linarith [L.hz_int x hx hnot]
        exact ⟨x, hxF0, rfl⟩
      · rintro ⟨x, hxF0, rfl⟩
        refine ⟨by rw [hPV]; exact Finset.mem_image_of_mem _ (hF₀sub hxF0), ?_⟩
        rw [inner3_expand]; dsimp only [vn]; rw [mk3_0, mk3_1, mk3_2, L.hz_base x hxF0]; ring
    have huv : inner ℝ vn u = 0 := by
      rw [inner3_expand]; dsimp only [vn, u]; rw [mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2]; ring
    have hu_face : u ∈ convexHull ℝ ((F₀.image (perspMap L.fr) : Finset Point3) : Set Point3) := by
      rw [← hfilt_vn, ← exposed_face_eq_convexHull vn 0 hle_vn]; exact ⟨hu_in, huv⟩
    obtain ⟨w, hw0, hw1, hwsum⟩ := mem_convexHull_finset_iff.mp hu_face
    have himg : F₀.image (perspMap L.fr) = {mk3 0 0 0, mk3 1 0 0, mk3 0 1 0} := by
      have h1 : F₀.image (perspMap L.fr) = ({L.b0, L.b1, L.b2} : Finset Point3).image (perspMap L.fr) :=
        congrArg (Finset.image (perspMap L.fr)) hF0_eq
      rw [h1]; simp only [Finset.image_insert, Finset.image_singleton, L.hmap_b0, L.hmap_b1, L.hmap_b2]
    have h01' : mk3 0 0 0 ≠ mk3 1 0 0 := fun e => by have := congrArg (fun z : Point3 => z 0) e; rw [mk3_0, mk3_0] at this; norm_num at this
    have h02' : mk3 0 0 0 ≠ mk3 0 1 0 := fun e => by have := congrArg (fun z : Point3 => z 1) e; rw [mk3_1, mk3_1] at this; norm_num at this
    have h12' : mk3 1 0 0 ≠ mk3 0 1 0 := fun e => by have := congrArg (fun z : Point3 => z 0) e; rw [mk3_0, mk3_0] at this; norm_num at this
    have hw0' : ∀ x ∈ ({mk3 0 0 0, mk3 1 0 0, mk3 0 1 0} : Finset Point3), 0 ≤ w x := himg ▸ hw0
    have hw1' : ∑ x ∈ ({mk3 0 0 0, mk3 1 0 0, mk3 0 1 0} : Finset Point3), w x = 1 := himg ▸ hw1
    have hwsum' : ∑ x ∈ ({mk3 0 0 0, mk3 1 0 0, mk3 0 1 0} : Finset Point3), w x • x = u := himg ▸ hwsum
    have hwsum1 : w (mk3 0 0 0) + (w (mk3 1 0 0) + w (mk3 0 1 0)) = 1 := by
      rw [Finset.sum_insert (by simp [h01', h02']), Finset.sum_pair h12'] at hw1'; exact hw1'
    have hu0 := congrArg (fun z : Point3 => z 0) hwsum'
    have hu1 := congrArg (fun z : Point3 => z 1) hwsum'
    rw [Finset.sum_insert (by simp [h01', h02']), Finset.sum_pair h12'] at hu0 hu1
    have hsm0 : ∀ a : ℝ, ∀ p : Point3, (a • p) 0 = a * p 0 := fun _ _ => rfl
    have hsm1 : ∀ a : ℝ, ∀ p : Point3, (a • p) 1 = a * p 1 := fun _ _ => rfl
    have hadd0 : ∀ p r : Point3, (p + r) 0 = p 0 + r 0 := fun _ _ => rfl
    have hadd1 : ∀ p r : Point3, (p + r) 1 = p 1 + r 1 := fun _ _ => rfl
    simp only [hadd0, hsm0, mk3_0, u] at hu0
    simp only [hadd1, hsm1, mk3_1, u] at hu1
    refine ⟨w (mk3 0 0 0), w (mk3 1 0 0), w (mk3 0 1 0),
      hw0' _ (by simp), hw0' _ (by simp), hw0' _ (by simp), by linarith, by linarith, by linarith⟩
  -- F_01: the unique upper facet containing {L.b0, L.b1}!
  have hF01_ex : ∃ F_01 ∈ (facets P).erase F₀, L.b0 ∈ F_01 ∧ L.b1 ∈ F_01 := by
    have hcard_e := (euler_and_facet_edge_count P h0 hF₀).2
    rw [hF₀_tri] at hcard_e
    have hsub_pairs : (edgesFinset P).filter (fun e => e ⊆ F₀) ⊆
        ({({L.b0, L.b1} : Finset Point3), {L.b0, L.b2}, {L.b1, L.b2}} : Finset (Finset Point3)) := by
      intro e he
      obtain ⟨heE, hsub⟩ := Finset.mem_filter.mp he
      obtain ⟨x, y, hx, hy, hedge, rfl⟩ := (mem_edgesFinset_iff P e).mp heE
      have hxy : x ≠ y := ((isEdge_iff_facets_inter P).mp hedge).2.2.1
      have hxF : x ∈ ({L.b0, L.b1, L.b2} : Finset Point3) := hF0_eq ▸ hsub (Finset.mem_insert_self x {y})
      have hyF : y ∈ ({L.b0, L.b1, L.b2} : Finset Point3) := hF0_eq ▸ hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxF hyF ⊢
      rcases hxF with rfl | rfl | rfl <;> rcases hyF with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact (hxy rfl).elim
    have h3pairs_card : ({({L.b0, L.b1} : Finset Point3), {L.b0, L.b2}, {L.b1, L.b2}} : Finset (Finset Point3)).card ≤ 3 :=
      Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right (Finset.card_insert_le _ _ |>.trans (by simp)) 1)
    have heq_pairs := Finset.eq_of_subset_of_card_le hsub_pairs (by omega)
    have hmem01 : ({L.b0, L.b1} : Finset Point3) ∈ (edgesFinset P).filter (fun e => e ⊆ F₀) := by
      rw [heq_pairs]; simp
    obtain ⟨x, y, hx, hy, hedge, hpair_xy⟩ := (mem_edgesFinset_iff P _).mp (Finset.mem_filter.mp hmem01).1
    obtain ⟨_, _, hxy, F₁, F₂, hF₁, hF₂, hF12, hp12⟩ := (isEdge_iff_facets_inter P).mp hedge
    have hF₁m := (mem_facets_iff P F₁).mpr hF₁
    have hF₂m := (mem_facets_iff P F₂).mpr hF₂
    have hb0_12 : L.b0 ∈ F₁ ∩ F₂ := hp12 ▸ hpair_xy.symm ▸ Finset.mem_insert_self L.b0 {L.b1}
    have hb1_12 : L.b1 ∈ F₁ ∩ F₂ := hp12 ▸ hpair_xy.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self L.b1)
    have hF0_in := edge_unique_two_facets P h0 hb01 hF₁m hF₂m hF₀ hF12
      (Finset.mem_inter.mp hb0_12).1 (Finset.mem_inter.mp hb1_12).1
      (Finset.mem_inter.mp hb0_12).2 (Finset.mem_inter.mp hb1_12).2 L.hb0 L.hb1
    rcases hF0_in with rfl | rfl
    · exact ⟨F₂, Finset.mem_erase.mpr ⟨hF12.symm, hF₂m⟩, (Finset.mem_inter.mp hb0_12).2, (Finset.mem_inter.mp hb1_12).2⟩
    · exact ⟨F₁, Finset.mem_erase.mpr ⟨hF12, hF₁m⟩, (Finset.mem_inter.mp hb0_12).1, (Finset.mem_inter.mp hb1_12).1⟩
  obtain ⟨F_01, hF01_er, hb0_F01, hb1_F01⟩ := hF01_ex
  have hF01_a : L.aF F_01 = 0 ∧ L.cF F_01 = 0 := by
    have e0 := (L.hup_eq F_01 hF01_er L.b0 (hF₀sub L.hb0)).mpr hb0_F01
    have e1 := (L.hup_eq F_01 hF01_er L.b1 (hF₀sub L.hb1)).mpr hb1_F01
    rw [L.hmap_b0, mk3_0, mk3_1, mk3_2] at e0
    rw [L.hmap_b1, mk3_0, mk3_1, mk3_2] at e1
    exact ⟨by linarith, by linarith⟩
  have hq_y_bounds : ∀ q : ℝ × ℝ, 0 < L.env h0 q → 0 < q.2 ∧ q.2 < 1 := by
    intro q hq_pos
    obtain ⟨w0, w1, w2, hw0, hw1, hw2, hsum1, hq1, hq2⟩ := hbase_conv q (le_of_lt hq_pos)
    constructor
    · refine lt_of_le_of_ne (hq2 ▸ hw2) (fun e => ?_)
      have hleF01 : L.env h0 q ≤ L.ell F_01 q := Finset.inf'_le (fun G => L.ell G q) hF01_er
      have hF01_0 : L.ell F_01 q = 0 := by dsimp [SchlegelLift.ell]; rw [hF01_a.1, hF01_a.2, ← e]; ring
      linarith
    · refine lt_of_le_of_ne (by linarith) (fun e => ?_)
      have hw0_0 : w0 = 0 := by linarith
      have hw1_0 : w1 = 0 := by linarith
      have hq_b2 : q = L.proj L.b2 := by
        dsimp [SchlegelLift.proj]; rw [L.hmap_b2, mk3_0, mk3_1]; exact Prod.ext (by linarith) e
      rw [hq_b2, ← L.z_eq_env h0 (hF₀sub L.hb2), L.hz_base L.b2 L.hb2] at hq_pos
      exact lt_irrefl 0 hq_pos
  refine ⟨hF0_eq, hs0, hs2, hs1, hs_bounds, hq_y_bounds, F_01, hF01_er, hb0_F01, hb1_F01, ?_⟩
  intro t hL hR hnv
  let sl := L.sliceAt h0 hF₀ lam hinj t hL hR hnv
  have hlen_pos : 0 < sl.chain.length := by rw [sl.chain_length]; exact Finset.card_pos.mpr sl.active_nonempty
  obtain ⟨⟨y_bot, hyb_eq, hm0_pos, hyb_le, hyb_iff⟩, _⟩ := sl.chain_endpoints
  have ht0 : 0 < t := by obtain ⟨x, hx, hxt⟩ := hL; linarith [(hs_bounds x hx).1]
  have ht1 : t < 1 := by obtain ⟨y, hy, hty⟩ := hR; linarith [(hs_bounds y hy).2]
  have hbase_end := (L.sliceAt_base_edge_iff h0 hF₀ lam hinj t hL hR hnv hF01_er).mp
    ⟨L.b0, Finset.mem_inter.mpr ⟨hb0_F01, L.hb0⟩, L.b1, Finset.mem_inter.mpr ⟨hb1_F01, L.hb1⟩,
      by rw [hs0]; exact ht0, by rw [hs1]; exact ht1⟩
  have hm_F01_pos : 0 < L.sliceSlope lam F_01 := by
    have he2 := L.hup_le F_01 hF01_er L.b2 (hF₀sub L.hb2)
    have hne2 : L.b2 ∉ F_01 := fun hb2_F01 => by
      have hcard := facet_inter_card_le_two P h0 (Finset.mem_erase.mp hF01_er).2 hF₀ (Finset.mem_erase.mp hF01_er).1
      have hsub : F₀ ⊆ F_01 ∩ F₀ := by
        intro x hx; rw [hF0_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hb0_F01, L.hb0⟩
        · exact Finset.mem_inter.mpr ⟨hb1_F01, L.hb1⟩
        · exact Finset.mem_inter.mpr ⟨hb2_F01, L.hb2⟩
      have := Finset.card_le_card hsub; omega
    have hlt2 : perspMap L.fr L.b2 2 < L.aF F_01 * perspMap L.fr L.b2 0 + L.bF F_01 * perspMap L.fr L.b2 1 + L.cF F_01 :=
      lt_of_le_of_ne he2 (fun e => hne2 ((L.hup_eq F_01 hF01_er L.b2 (hF₀sub L.hb2)).mp e))
    rw [L.hmap_b2, mk3_0, mk3_1, mk3_2, hF01_a.1, hF01_a.2] at hlt2
    dsimp [SchlegelLift.sliceSlope]; rw [hF01_a.1]; linarith
  rcases hbase_end with h0' | h1'
  · exact h0'.symm
  · obtain ⟨_, ⟨_, _, hm1_neg, _, _⟩⟩ := sl.chain_endpoints
    have : L.sliceSlope lam F_01 < 0 := by change sl.m F_01 < 0; rw [h1']; exact hm1_neg
    linarith

private lemma list_eq_of_pairwise_gt_mem {α : Type*} (m : α → ℝ) :
    ∀ (A B : List α), A.Pairwise (fun x y => m y < m x) → B.Pairwise (fun x y => m y < m x) →
      (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => by have := (hmem b).mpr (by simp); simp at this
  | a :: _, [], _, _, hmem => by have := (hmem a).mp (by simp); simp at this
  | a :: as, b :: bs, hA, hB, hmem => by
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp (by simp)) with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with h2 | h2
        · exact h2.symm
        · have h1' := (List.pairwise_cons.mp hA).1 b h2
          have h2' := (List.pairwise_cons.mp hB).1 a h1
          linarith
    subst hab
    have hmem_tail : ∀ x, x ∈ as ↔ x ∈ bs := fun x => by
      have hxa : x ∈ as → x ≠ a := fun hx e => by
        have := (List.pairwise_cons.mp hA).1 x hx; rw [e] at this; exact lt_irrefl _ this
      have hxb : x ∈ bs → x ≠ a := fun hx e => by
        have := (List.pairwise_cons.mp hB).1 x hx; rw [e] at this; exact lt_irrefl _ this
      constructor
      · intro hx; exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left (hxa hx)
      · intro hx; exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left (hxb hx)
    rw [list_eq_of_pairwise_gt_mem m as bs (List.pairwise_cons.mp hA).2 (List.pairwise_cons.mp hB).2 hmem_tail]

/-- Structural comparison of two adjacent generic slices `slL` (just left of `v`) and `slR`
    (just right of `v`) at an internal vertex `v ∉ F₀` or a top-boundary base vertex `v ∈ F₀` (`σ = -1`). -/
private lemma SchlegelLift.adjacent_chains_structure {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (hcase_v : v ∉ F₀ ∨ (v ∈ F₀ ∧ ∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → y < (L.proj v).2))
    (tL : ℝ) (hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < tL) (hRL : ∃ y ∈ P.vertices, tL < L.sweepVal lam y)
    (hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tL)
    (hjustL : ∀ x ∈ P.vertices, tL < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x)
    (tR : ℝ) (hLR : ∃ x ∈ P.vertices, L.sweepVal lam x < tR) (hRR : ∃ y ∈ P.vertices, tR < L.sweepVal lam y)
    (hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tR)
    (hjustR : ∀ x ∈ P.vertices, L.sweepVal lam x < tR ↔ L.sweepVal lam x ≤ L.sweepVal lam v)
    {iL0 kL iR0 kR : ℕ}
    (hkL_pos : 0 < kL) (hkL_le : iL0 + kL ≤ (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length)
    (hiffL : ∀ (j : ℕ) (hj : j < (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length),
      v ∈ (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL)
    (hkR_pos : 0 < kR) (hkR_le : iR0 + kR ≤ (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length)
    (hiffR : ∀ (j : ℕ) (hj : j < (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length),
      v ∈ (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR) :
    ∃ F_bot : Finset Point3,
      (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain[iL0]'(by omega) = F_bot ∧
      (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain[iR0]'(by omega) = F_bot ∧
      iL0 = iR0 ∧ (∀ (j : ℕ) (hjL : j ≤ iL0) (hjR : j ≤ iR0),
        (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain[j]'(by omega) =
        (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain[j]'(by omega)) ∧
      ((v ∈ F₀ ∧ (∀ (j : ℕ), j < (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length → iL0 + kL ≤ j → False) ∧
       (∀ (j : ℕ), j < (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length → iR0 + kR ≤ j → False)) ∨
       (v ∉ F₀ ∧ ∃ F_top : Finset Point3,
         (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain[iL0 + kL - 1]'(by omega) = F_top ∧
         (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain[iR0 + kR - 1]'(by omega) = F_top ∧
         (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length - (iL0 + kL) =
           (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length - (iR0 + kR) ∧
         ∀ m : ℕ, (hmL : iL0 + kL - 1 + m < (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length) →
           (hmR : iR0 + kR - 1 + m < (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length) →
           (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain[iL0 + kL - 1 + m]'hmL =
           (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain[iR0 + kR - 1 + m]'hmR)) := by
  let slL := L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL
  let slR := L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR
  change iL0 + kL ≤ slL.chain.length at hkL_le
  change iR0 + kR ≤ slR.chain.length at hkR_le
  change ∀ (j : ℕ) (hj : j < slL.chain.length), v ∈ slL.chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL at hiffL
  change ∀ (j : ℕ) (hj : j < slR.chain.length), v ∈ slR.chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR at hiffR
  change ∃ F_bot : Finset Point3,
    slL.chain[iL0]'(by omega) = F_bot ∧ slR.chain[iR0]'(by omega) = F_bot ∧
    iL0 = iR0 ∧ (∀ (j : ℕ) (hjL : j ≤ iL0) (hjR : j ≤ iR0), slL.chain[j]'(by omega) = slR.chain[j]'(by omega)) ∧
    ((v ∈ F₀ ∧ (∀ (j : ℕ), j < slL.chain.length → iL0 + kL ≤ j → False) ∧
     (∀ (j : ℕ), j < slR.chain.length → iR0 + kR ≤ j → False)) ∨
     (v ∉ F₀ ∧ ∃ F_top : Finset Point3,
       slL.chain[iL0 + kL - 1]'(by omega) = F_top ∧ slR.chain[iR0 + kR - 1]'(by omega) = F_top ∧
       slL.chain.length - (iL0 + kL) = slR.chain.length - (iR0 + kR) ∧
       ∀ m : ℕ, (hmL : iL0 + kL - 1 + m < slL.chain.length) → (hmR : iR0 + kR - 1 + m < slR.chain.length) →
         slL.chain[iL0 + kL - 1 + m]'hmL = slR.chain[iR0 + kR - 1 + m]'hmR))
  have htLv : tL < L.sweepVal lam v := (hjustL v hv).mpr (le_refl _)
  have hvtR : L.sweepVal lam v < tR := (hjustR v hv).mpr (le_refl _)
  have hpwL := List.pairwise_iff_getElem.mp slL.chain_sorted_gt
  have hpwR := List.pairwise_iff_getElem.mp slR.chain_sorted_gt
  have hnoninc_iff : ∀ H : Finset Point3, v ∉ H → (H ∈ slL.active ↔ H ∈ slR.active) := by
    intro H hvH
    dsimp only [slL, slR]
    rw [L.mem_sliceAt_active_iff, L.mem_sliceAt_active_iff]
    constructor
    · rintro ⟨hH, ⟨x, hxH, hxtL⟩, ⟨z, hzH, htLz⟩⟩
      have hHsub := ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2).1
      have hzv : L.sweepVal lam v < L.sweepVal lam z :=
        lt_of_le_of_ne ((hjustL z (hHsub hzH)).mp htLz) (fun e => hvH (hinj hv (hHsub hzH) e ▸ hzH))
      have htRz : tR < L.sweepVal lam z :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hzv ((hjustR z (hHsub hzH)).mp h))) (hnvR z (hHsub hzH)).symm
      exact ⟨hH, ⟨x, hxH, by linarith⟩, ⟨z, hzH, htRz⟩⟩
    · rintro ⟨hH, ⟨x, hxH, hxtR⟩, ⟨z, hzH, htRz⟩⟩
      have hHsub := ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2).1
      have hxv : L.sweepVal lam x < L.sweepVal lam v :=
        lt_of_le_of_ne ((hjustR x (hHsub hxH)).mp hxtR) (fun e => hvH (hinj (hHsub hxH) hv e ▸ hxH))
      have hxtL : L.sweepVal lam x < tL :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hxv ((hjustL x (hHsub hxH)).mp h))) (hnvL x (hHsub hxH))
      exact ⟨hH, ⟨x, hxH, hxtL⟩, ⟨z, hzH, by linarith⟩⟩
  have hmem_take : ∀ (sl : Slice1D (Finset Point3)) (hm_eq : sl.m = L.sliceSlope lam) (F_b : Finset Point3)
      (i0 : ℕ) (hi0 : i0 < sl.chain.length),
      (∀ j hj, v ∈ sl.chain[j]'hj → i0 ≤ j) → sl.chain[i0]'hi0 = F_b →
      ∀ H, H ∈ sl.chain.take i0 ↔ H ∈ sl.active ∧ v ∉ H ∧ L.sliceSlope lam F_b < L.sliceSlope lam H := by
    intro sl hm_eq F_b i0 hi0 hlo hFb0 H
    constructor
    · intro hH
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hH
      rw [List.length_take_of_le (le_of_lt hi0)] at hj
      rw [List.getElem_take] at hcj
      have hj_lt : j < sl.chain.length := lt_trans hj hi0
      refine ⟨(sl.mem_chain_iff H).mp (hcj ▸ List.getElem_mem hj_lt),
        fun hvH => by have := hlo j hj_lt (hcj.symm ▸ hvH); omega, ?_⟩
      have hgt := List.pairwise_iff_getElem.mp sl.chain_sorted_gt j i0 hj_lt hi0 hj
      rw [hm_eq, hcj, hFb0] at hgt; exact hgt
    · rintro ⟨hHact, hvH, hmH⟩
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((sl.mem_chain_iff H).mpr hHact)
      have hj_lt : j < i0 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hFb0] at hcj; rw [hcj] at hmH; exact lt_irrefl _ hmH
        · have hgt' := List.pairwise_iff_getElem.mp sl.chain_sorted_gt i0 j hi0 hj hgt
          rw [hm_eq, hFb0, hcj] at hgt'; linarith
      have hlen_t : j < (sl.chain.take i0).length := by rw [List.length_take_of_le (le_of_lt hi0)]; exact hj_lt
      have heq_t : (sl.chain.take i0)[j]'hlen_t = H := by rw [List.getElem_take]; exact hcj
      exact heq_t ▸ List.getElem_mem hlen_t
  rcases hcase_v with hvF0 | ⟨hvF0, htop_y⟩
  · -- Internal vertex v ∉ F₀!
    obtain ⟨F_bot, F_top, hFb, hFt, hne_bt, hm_bt, hFp_eq, hR_bd, hL_bd⟩ := L.passing_facets_internal h0 hF₀ lam hinj hv hvF0
    have hFb_pass := Finset.mem_filter.mp (hFp_eq ▸ Finset.mem_insert_self F_bot {F_top})
    have hFt_pass := Finset.mem_filter.mp (hFp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self F_top))
    have hpass_act : ∀ F ∈ ({F_bot, F_top} : Finset (Finset Point3)), F ∈ slL.active ∧ F ∈ slR.active := by
      intro F hF
      obtain ⟨hFer, hvF, ⟨x, hxF, hxv⟩, ⟨z, hzF, hvz⟩⟩ := Finset.mem_filter.mp (hFp_eq ▸ hF)
      have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hFer).2).1
      have hxtL : L.sweepVal lam x < tL :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hxv ((hjustL x (hFsub hxF)).mp h))) (hnvL x (hFsub hxF))
      have htRz : tR < L.sweepVal lam z :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvz ((hjustR z (hFsub hzF)).mp h))) (hnvR z (hFsub hzF)).symm
      exact ⟨(L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F).mpr ⟨hFer, ⟨x, hxF, hxtL⟩, ⟨v, hvF, htLv⟩⟩,
             (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F).mpr ⟨hFer, ⟨v, hvF, hvtR⟩, ⟨z, hzF, htRz⟩⟩⟩
    have hFbL := (hpass_act F_bot (by simp)).1; have hFbR := (hpass_act F_bot (by simp)).2
    have hFtL := (hpass_act F_top (by simp)).1; have hFtR := (hpass_act F_top (by simp)).2
    have hFb_iL : slL.chain[iL0]'(by omega) = F_bot := by
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slL.mem_chain_iff F_bot).mpr hFbL)
      have hj_blk := (hiffL j hj).mp (hcj.symm ▸ hFb_pass.2.1)
      rcases eq_or_lt_of_le hj_blk.1 with heq | hlt
      · subst heq; exact hcj
      · have hm_lt : L.sliceSlope lam (slL.chain[j]'hj) < L.sliceSlope lam (slL.chain[iL0]'(by omega)) := hpwL iL0 j (by omega) hj hlt
        rw [hcj] at hm_lt
        have hact0 := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slL.mem_chain_iff _).mp (List.getElem_mem (by omega : iL0 < slL.chain.length)))
        have hv0 : v ∈ slL.chain[iL0]'(by omega) := (hiffL iL0 (by omega)).mpr ⟨le_refl _, by omega⟩
        have hbd := (hL_bd _ hact0.1 hv0 ⟨_, hact0.2.1.choose_spec.1, lt_trans hact0.2.1.choose_spec.2 htLv⟩).2
        linarith
    have hFb_iR : slR.chain[iR0]'(by omega) = F_bot := by
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slR.mem_chain_iff F_bot).mpr hFbR)
      have hj_blk := (hiffR j hj).mp (hcj.symm ▸ hFb_pass.2.1)
      rcases eq_or_lt_of_le hj_blk.1 with heq | hlt
      · subst heq; exact hcj
      · have hm_lt : L.sliceSlope lam (slR.chain[j]'hj) < L.sliceSlope lam (slR.chain[iR0]'(by omega)) := hpwR iR0 j (by omega) hj hlt
        rw [hcj] at hm_lt
        have hact0 := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slR.mem_chain_iff _).mp (List.getElem_mem (by omega : iR0 < slR.chain.length)))
        have hv0 : v ∈ slR.chain[iR0]'(by omega) := (hiffR iR0 (by omega)).mpr ⟨le_refl _, by omega⟩
        have hbd := (hR_bd _ hact0.1 hv0 ⟨_, hact0.2.2.choose_spec.1, lt_trans hvtR hact0.2.2.choose_spec.2⟩).2
        linarith
    have hFt_iL : slL.chain[iL0 + kL - 1]'(by omega) = F_top := by
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slL.mem_chain_iff F_top).mpr hFtL)
      have hj_blk := (hiffL j hj).mp (hcj.symm ▸ hFt_pass.2.1)
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj_blk.2) with heq | hlt
      · subst heq; exact hcj
      · have hm_lt : L.sliceSlope lam (slL.chain[iL0 + kL - 1]'(by omega)) < L.sliceSlope lam (slL.chain[j]'hj) := hpwL j (iL0 + kL - 1) hj (by omega) hlt
        rw [hcj] at hm_lt
        have hact1 := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slL.mem_chain_iff _).mp (List.getElem_mem (by omega : iL0 + kL - 1 < slL.chain.length)))
        have hv1 : v ∈ slL.chain[iL0 + kL - 1]'(by omega) := (hiffL (iL0 + kL - 1) (by omega)).mpr ⟨by omega, by omega⟩
        have hbd := (hL_bd _ hact1.1 hv1 ⟨_, hact1.2.1.choose_spec.1, lt_trans hact1.2.1.choose_spec.2 htLv⟩).1
        linarith
    have hFt_iR : slR.chain[iR0 + kR - 1]'(by omega) = F_top := by
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slR.mem_chain_iff F_top).mpr hFtR)
      have hj_blk := (hiffR j hj).mp (hcj.symm ▸ hFt_pass.2.1)
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj_blk.2) with heq | hlt
      · subst heq; exact hcj
      · have hm_lt : L.sliceSlope lam (slR.chain[iR0 + kR - 1]'(by omega)) < L.sliceSlope lam (slR.chain[j]'hj) := hpwR j (iR0 + kR - 1) hj (by omega) hlt
        rw [hcj] at hm_lt
        have hact1 := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slR.mem_chain_iff _).mp (List.getElem_mem (by omega : iR0 + kR - 1 < slR.chain.length)))
        have hv1 : v ∈ slR.chain[iR0 + kR - 1]'(by omega) := (hiffR (iR0 + kR - 1) (by omega)).mpr ⟨by omega, by omega⟩
        have hbd := (hR_bd _ hact1.1 hv1 ⟨_, hact1.2.2.choose_spec.1, lt_trans hvtR hact1.2.2.choose_spec.2⟩).1
        linarith
    have htake_eq : slL.chain.take iL0 = slR.chain.take iR0 := by
      apply list_eq_of_pairwise_gt_mem (L.sliceSlope lam)
      · exact slL.chain_sorted_gt.sublist (List.take_sublist iL0 slL.chain)
      · exact slR.chain_sorted_gt.sublist (List.take_sublist iR0 slR.chain)
      · intro H
        rw [hmem_take slL rfl F_bot iL0 (by omega) (fun j hj hvj => ((hiffL j hj).mp hvj).1) hFb_iL H,
            hmem_take slR rfl F_bot iR0 (by omega) (fun j hj hvj => ((hiffR j hj).mp hvj).1) hFb_iR H]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(hnoninc_iff H h2).mp h1, h2, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨(hnoninc_iff H h2).mpr h1, h2, h3⟩⟩
    have hi0_eq : iL0 = iR0 := by
      have hlen := congrArg List.length htake_eq
      rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)] at hlen; exact hlen
    have hmem_drop : ∀ (sl : Slice1D (Finset Point3)) (hm_eq : sl.m = L.sliceSlope lam) (i0 k : ℕ) (hk : 0 < k)
        (hle : i0 + k ≤ sl.chain.length),
        (∀ j hj, v ∈ sl.chain[j]'hj → j < i0 + k) → sl.chain[i0 + k - 1]'(by omega) = F_top →
        ∀ H, H ∈ sl.chain.drop (i0 + k) ↔ H ∈ sl.active ∧ v ∉ H ∧ L.sliceSlope lam H < L.sliceSlope lam F_top := by
      intro sl hm_eq i0 k hk hle hhi hFt1 H
      constructor
      · intro hH
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hH
        rw [List.length_drop] at hj
        rw [List.getElem_drop] at hcj
        have hj_lt : i0 + k + j < sl.chain.length := by omega
        refine ⟨(sl.mem_chain_iff H).mp (hcj ▸ List.getElem_mem hj_lt),
          fun hvH => by have := hhi (i0 + k + j) hj_lt (hcj.symm ▸ hvH); omega, ?_⟩
        have hgt := List.pairwise_iff_getElem.mp sl.chain_sorted_gt (i0 + k - 1) (i0 + k + j) (by omega) hj_lt (by omega)
        rw [hm_eq, hFt1, hcj] at hgt; exact hgt
      · rintro ⟨hHact, hvH, hmH⟩
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((sl.mem_chain_iff H).mpr hHact)
        have hj_ge : i0 + k ≤ j := by
          by_contra hlt; push Not at hlt
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with rfl | hlt'
          · rw [hFt1] at hcj; rw [hcj] at hmH; exact lt_irrefl _ hmH
          · have hgt' := List.pairwise_iff_getElem.mp sl.chain_sorted_gt j (i0 + k - 1) hj (by omega) hlt'
            rw [hm_eq, hFt1, hcj] at hgt'; linarith
        have hlen_d : j - (i0 + k) < (sl.chain.drop (i0 + k)).length := by rw [List.length_drop]; omega
        have heq_d : (sl.chain.drop (i0 + k))[j - (i0 + k)]'hlen_d = H := by
          rw [List.getElem_drop]; convert hcj using 2; omega
        exact heq_d ▸ List.getElem_mem hlen_d
    have hdrop_eq : slL.chain.drop (iL0 + kL) = slR.chain.drop (iR0 + kR) := by
      apply list_eq_of_pairwise_gt_mem (L.sliceSlope lam)
      · exact slL.chain_sorted_gt.sublist (List.drop_sublist (iL0 + kL) slL.chain)
      · exact slR.chain_sorted_gt.sublist (List.drop_sublist (iR0 + kR) slR.chain)
      · intro H
        rw [hmem_drop slL rfl iL0 kL hkL_pos hkL_le (fun j hj hvj => ((hiffL j hj).mp hvj).2) hFt_iL H,
            hmem_drop slR rfl iR0 kR hkR_pos hkR_le (fun j hj hvj => ((hiffR j hj).mp hvj).2) hFt_iR H]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(hnoninc_iff H h2).mp h1, h2, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨(hnoninc_iff H h2).mpr h1, h2, h3⟩⟩
    have hdrop_len : slL.chain.length - (iL0 + kL) = slR.chain.length - (iR0 + kR) := by
      have hlen := congrArg List.length hdrop_eq
      rw [List.length_drop, List.length_drop] at hlen; exact hlen
    refine ⟨F_bot, hFb_iL, hFb_iR, hi0_eq, fun j hj _ => ?_, Or.inr ⟨hvF0, F_top, hFt_iL, hFt_iR, hdrop_len, fun m hmL hmR => ?_⟩⟩
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [hFb_iL]; subst hi0_eq; exact hFb_iR.symm
      · have h1 : (slL.chain.take iL0)[j]'(by rw [List.length_take_of_le (by omega)]; exact hlt) =
            (slR.chain.take iR0)[j]'(by rw [List.length_take_of_le (by omega), ← hi0_eq]; exact hlt) := by
          simp only [htake_eq]
        simpa only [List.getElem_take] using h1
    · rcases m with _ | m
      · simpa only [add_zero] using hFt_iL.trans hFt_iR.symm
      · have h1 : (slL.chain.drop (iL0 + kL))[m]'(by rw [List.length_drop]; omega) =
            (slR.chain.drop (iR0 + kR))[m]'(by rw [List.length_drop]; omega) := by
          simp only [hdrop_eq]
        simp only [List.getElem_drop] at h1
        have eL : iL0 + kL - 1 + (m + 1) = iL0 + kL + m := by omega
        have eR : iR0 + kR - 1 + (m + 1) = iR0 + kR + m := by omega
        simp only [eL, eR]; exact h1
  · -- Top-boundary base vertex v ∈ F₀ with σ = -1!
    have hL_ex : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v := by
      obtain ⟨x, hx, hxt⟩ := hLL; exact ⟨x, hx, lt_trans hxt htLv⟩
    have hR_ex : ∃ z ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam z := by
      obtain ⟨z, hz, htz⟩ := hRR; exact ⟨z, hz, lt_trans hvtR htz⟩
    obtain ⟨F_p, σ, hFp, hσ_cases, hσ_all, hFp_eq, _, hR_bd, hL_bd, hNI_bd⟩ :=
      L.passing_facets_base_mid h0 hF₀ lam hinj hv hvF0 hL_ex hR_ex
    have hσ_neg : σ = -1 := by
      obtain ⟨y₁, hy₁⟩ := L.exists_pos_on_slice h0 hF₀ lam (L.sweepVal lam v) hL_ex hR_ex
      have h1 := htop_y y₁ hy₁; have h2 := hσ_all y₁ hy₁
      rcases hσ_cases with h | h
      · exact h
      · rw [h] at h2; linarith
    rw [hσ_neg] at hR_bd hL_bd hNI_bd
    have hFp_pass := Finset.mem_filter.mp (hFp_eq ▸ Finset.mem_singleton_self F_p)
    have hFpL : F_p ∈ slL.active := by
      obtain ⟨_, hvFp, ⟨x, hxF, hxv⟩, _⟩ := hFp_pass
      have hFsub := ((mem_facets_iff P F_p).mp (Finset.mem_erase.mp hFp).2).1
      have hxtL : L.sweepVal lam x < tL :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hxv ((hjustL x (hFsub hxF)).mp h))) (hnvL x (hFsub hxF))
      exact (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F_p).mpr ⟨hFp, ⟨x, hxF, hxtL⟩, ⟨v, hvFp, htLv⟩⟩
    have hFpR : F_p ∈ slR.active := by
      obtain ⟨_, hvFp, _, ⟨z, hzF, hvz⟩⟩ := hFp_pass
      have hFsub := ((mem_facets_iff P F_p).mp (Finset.mem_erase.mp hFp).2).1
      have htRz : tR < L.sweepVal lam z :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvz ((hjustR z (hFsub hzF)).mp h))) (hnvR z (hFsub hzF)).symm
      exact (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F_p).mpr ⟨hFp, ⟨v, hvFp, hvtR⟩, ⟨z, hzF, htRz⟩⟩
    have hFp_iL : slL.chain[iL0]'(by omega) = F_p := by
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slL.mem_chain_iff F_p).mpr hFpL)
      have hj_blk := (hiffL j hj).mp (hcj.symm ▸ hFp_pass.2.1)
      rcases eq_or_lt_of_le hj_blk.1 with heq | hlt
      · subst heq; exact hcj
      · have hm_lt : L.sliceSlope lam (slL.chain[j]'hj) < L.sliceSlope lam (slL.chain[iL0]'(by omega)) := hpwL iL0 j (by omega) hj hlt
        rw [hcj] at hm_lt
        have hact0 := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slL.mem_chain_iff _).mp (List.getElem_mem (by omega : iL0 < slL.chain.length)))
        have hv0 : v ∈ slL.chain[iL0]'(by omega) := (hiffL iL0 (by omega)).mpr ⟨le_refl _, by omega⟩
        have hbd := hL_bd _ hact0.1 hv0 ⟨_, hact0.2.1.choose_spec.1, lt_trans hact0.2.1.choose_spec.2 htLv⟩
        linarith
    have hFp_iR : slR.chain[iR0]'(by omega) = F_p := by
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slR.mem_chain_iff F_p).mpr hFpR)
      have hj_blk := (hiffR j hj).mp (hcj.symm ▸ hFp_pass.2.1)
      rcases eq_or_lt_of_le hj_blk.1 with heq | hlt
      · subst heq; exact hcj
      · have hm_lt : L.sliceSlope lam (slR.chain[j]'hj) < L.sliceSlope lam (slR.chain[iR0]'(by omega)) := hpwR iR0 j (by omega) hj hlt
        rw [hcj] at hm_lt
        have hact0 := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slR.mem_chain_iff _).mp (List.getElem_mem (by omega : iR0 < slR.chain.length)))
        have hv0 : v ∈ slR.chain[iR0]'(by omega) := (hiffR iR0 (by omega)).mpr ⟨le_refl _, by omega⟩
        have hbd := hR_bd _ hact0.1 hv0 ⟨_, hact0.2.2.choose_spec.1, lt_trans hvtR hact0.2.2.choose_spec.2⟩
        linarith
    have hno_afterL : ∀ (j : ℕ) (hj : j < slL.chain.length), iL0 + kL ≤ j → False := by
      intro j hj hge
      have hnotv : v ∉ slL.chain[j]'hj := fun hvj => by have := ((hiffL j hj).mp hvj).2; omega
      have hactj := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slL.mem_chain_iff _).mp (List.getElem_mem hj))
      have hactjR := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((hnoninc_iff _ hnotv).mp ((slL.mem_chain_iff _).mp (List.getElem_mem hj)))
      have h1 := hNI_bd _ hactj.1 hnotv ⟨_, hactj.2.1.choose_spec.1, lt_trans hactj.2.1.choose_spec.2 htLv⟩
        ⟨_, hactjR.2.2.choose_spec.1, lt_trans hvtR hactjR.2.2.choose_spec.2⟩
      have hm_lt : L.sliceSlope lam (slL.chain[j]'hj) < L.sliceSlope lam (slL.chain[iL0]'(by omega)) := hpwL iL0 j (by omega) hj (by omega)
      rw [hFp_iL] at hm_lt; linarith
    have hno_afterR : ∀ (j : ℕ) (hj : j < slR.chain.length), iR0 + kR ≤ j → False := by
      intro j hj hge
      have hnotv : v ∉ slR.chain[j]'hj := fun hvj => by have := ((hiffR j hj).mp hvj).2; omega
      have hactj := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((slR.mem_chain_iff _).mp (List.getElem_mem hj))
      have hactjL := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ _).mp ((hnoninc_iff _ hnotv).mpr ((slR.mem_chain_iff _).mp (List.getElem_mem hj)))
      have h1 := hNI_bd _ hactj.1 hnotv ⟨_, hactjL.2.1.choose_spec.1, lt_trans hactjL.2.1.choose_spec.2 htLv⟩
        ⟨_, hactj.2.2.choose_spec.1, lt_trans hvtR hactj.2.2.choose_spec.2⟩
      have hm_lt : L.sliceSlope lam (slR.chain[j]'hj) < L.sliceSlope lam (slR.chain[iR0]'(by omega)) := hpwR iR0 j (by omega) hj (by omega)
      rw [hFp_iR] at hm_lt; linarith
    have htake_eq : slL.chain.take iL0 = slR.chain.take iR0 := by
      apply list_eq_of_pairwise_gt_mem (L.sliceSlope lam)
      · exact slL.chain_sorted_gt.sublist (List.take_sublist iL0 slL.chain)
      · exact slR.chain_sorted_gt.sublist (List.take_sublist iR0 slR.chain)
      · intro H
        rw [hmem_take slL rfl F_p iL0 (by omega) (fun j hj hvj => ((hiffL j hj).mp hvj).1) hFp_iL H,
            hmem_take slR rfl F_p iR0 (by omega) (fun j hj hvj => ((hiffR j hj).mp hvj).1) hFp_iR H]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(hnoninc_iff H h2).mp h1, h2, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨(hnoninc_iff H h2).mpr h1, h2, h3⟩⟩
    have hi0_eq : iL0 = iR0 := by
      have hlen := congrArg List.length htake_eq
      rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)] at hlen; exact hlen
    refine ⟨F_p, hFp_iL, hFp_iR, hi0_eq, fun j hj _ => ?_, Or.inl ⟨hvF0, hno_afterL, hno_afterR⟩⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hFp_iL]; subst hi0_eq; exact hFp_iR.symm
    · have h1 : (slL.chain.take iL0)[j]'(by rw [List.length_take_of_le (by omega)]; exact hlt) =
          (slR.chain.take iR0)[j]'(by rw [List.length_take_of_le (by omega), ← hi0_eq]; exact hlt) := by
        simp only [htake_eq]
      simpa only [List.getElem_take] using h1

/-- Helper: sum of `η` over consecutive adjacent pairs in the left-incident block at `v` equals
    the sum of `η` over all left-going internal edge pairs `(F, G)` at `v` with `m G < m F`. -/
private lemma SchlegelLift.block_sum_left {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (tL : ℝ) (hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < tL) (hRL : ∃ y ∈ P.vertices, tL < L.sweepVal lam y)
    (hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tL)
    (hjustL : ∀ x ∈ P.vertices, tL < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x)
    {iL0 kL : ℕ} (hkL_le : iL0 + kL ≤ (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length)
    (hiffL : ∀ (j : ℕ) (hj : j < (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain.length),
      v ∈ (L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL).chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL)
    (η : Finset Point3 → Finset Point3 → ℝ) :
    let slL := L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL
    (∑ j ∈ Finset.Ico iL0 (iL0 + kL - 1), if hj : j + 1 < slL.chain.length then
        η (slL.chain[j]'(Nat.lt_of_succ_lt hj)) (slL.chain[j + 1]'hj) else 0) =
      ∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
        L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
        ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), η p.1 p.2 := by
  intro slL
  change iL0 + kL ≤ slL.chain.length at hkL_le
  change ∀ (j : ℕ) (hj : j < slL.chain.length), v ∈ slL.chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL at hiffL
  have htLv : tL < L.sweepVal lam v := (hjustL v hv).mpr (le_refl _)
  have hpwL := List.pairwise_iff_getElem.mp slL.chain_sorted_gt
  let SL := ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
    L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
    ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v})
  have hbij : SL = (Finset.Ico iL0 (iL0 + kL - 1)).attach.image (fun j =>
      (slL.chain[j.1]'(by have := (Finset.mem_Ico.mp j.2).2; omega),
       slL.chain[j.1 + 1]'(by have := (Finset.mem_Ico.mp j.2).2; omega))) := by
    ext ⟨F, G⟩; simp only [SL, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hF, hG⟩, hmFG, u, huV, huv, hp⟩
      have hFG : F ≠ G := fun e => by rw [e] at hmFG; exact lt_irrefl _ hmFG
      have hutL : L.sweepVal lam u < tL :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr huv ((hjustL u huV).mp h))) (hnvL u huV)
      have htie := (L.sliceAt_tie_iff h0 hF₀ lam hinj tL hLL hRL hnvL hF hG hFG).mpr
        ⟨u, hp ▸ Finset.mem_insert_self u {v}, v, hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hutL, htLv⟩
      obtain ⟨j, hj, hc1, hc2⟩ := (slL.tie_iff_consecutive hF hG hmFG).mp htie
      have hv1 : v ∈ slL.chain[j]'(Nat.lt_of_succ_lt hj) := hc1 ▸ (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      have hv2 : v ∈ slL.chain[j + 1]'hj := hc2 ▸ (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      exact ⟨j, Finset.mem_Ico.mpr ⟨((hiffL j _).mp hv1).1, by have := ((hiffL (j + 1) _).mp hv2).2; omega⟩, hc1, hc2⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      have hj1 := (Finset.mem_Ico.mp hj).1; have hj2 := (Finset.mem_Ico.mp hj).2
      have hlt : j + 1 < slL.chain.length := by omega
      have hFer : slL.chain[j]'(Nat.lt_of_succ_lt hlt) ∈ (facets P).erase F₀ :=
        (Finset.mem_filter.mp ((slL.mem_chain_iff _).mp (List.getElem_mem (Nat.lt_of_succ_lt hlt)))).1
      have hGer : slL.chain[j + 1]'hlt ∈ (facets P).erase F₀ :=
        (Finset.mem_filter.mp ((slL.mem_chain_iff _).mp (List.getElem_mem hlt))).1
      have hm_lt : L.sliceSlope lam (slL.chain[j + 1]'hlt) < L.sliceSlope lam (slL.chain[j]'(Nat.lt_of_succ_lt hlt)) :=
        hpwL j (j + 1) (Nat.lt_of_succ_lt hlt) hlt (Nat.lt_succ_self j)
      have hFG : slL.chain[j]'(Nat.lt_of_succ_lt hlt) ≠ slL.chain[j + 1]'hlt := fun e => by rw [e] at hm_lt; exact lt_irrefl _ hm_lt
      have htie := (slL.tie_iff_consecutive hFer hGer hm_lt).mpr ⟨j, hlt, rfl, rfl⟩
      obtain ⟨u, huFG, _, _, hutL, _⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj tL hLL hRL hnvL hFer hGer hFG).mp htie
      have hvF : v ∈ slL.chain[j]'(Nat.lt_of_succ_lt hlt) := (hiffL j _).mpr ⟨hj1, by omega⟩
      have hvG : v ∈ slL.chain[j + 1]'hlt := (hiffL (j + 1) _).mpr ⟨by omega, by omega⟩
      have huv : u ≠ v := fun e => by rw [e] at hutL; linarith
      have hp := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hFer).2 (Finset.mem_erase.mp hGer).2 hFG huv huFG (Finset.mem_inter.mpr ⟨hvF, hvG⟩)).1
      exact ⟨⟨hFer, hGer⟩, hm_lt, u, ((mem_facets_iff P _).mp (Finset.mem_erase.mp hFer).2).1 (Finset.mem_inter.mp huFG).1, by linarith, hp⟩
  change _ = ∑ p ∈ SL, η p.1 p.2
  rw [hbij, Finset.sum_image, ← Finset.sum_attach (Finset.Ico iL0 (iL0 + kL - 1))]
  · exact Finset.sum_congr rfl fun j _ => by rw [dif_pos (by have := (Finset.mem_Ico.mp j.2).2; omega)]
  · intro a _ b _ hab
    have h1 : slL.chain[a.1]'(by have := (Finset.mem_Ico.mp a.2).2; omega) =
        slL.chain[b.1]'(by have := (Finset.mem_Ico.mp b.2).2; omega) := congrArg Prod.fst hab
    exact Subtype.ext ((List.Nodup.getElem_inj_iff slL.chain_nodup).mp h1)

/-- Symmetric helper for the right-incident block at `v`. -/
private lemma SchlegelLift.block_sum_right {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (tR : ℝ) (hLR : ∃ x ∈ P.vertices, L.sweepVal lam x < tR) (hRR : ∃ y ∈ P.vertices, tR < L.sweepVal lam y)
    (hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tR)
    (hjustR : ∀ x ∈ P.vertices, L.sweepVal lam x < tR ↔ L.sweepVal lam x ≤ L.sweepVal lam v)
    {iR0 kR : ℕ} (hkR_le : iR0 + kR ≤ (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length)
    (hiffR : ∀ (j : ℕ) (hj : j < (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain.length),
      v ∈ (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR)
    (η : Finset Point3 → Finset Point3 → ℝ) :
    let slR := L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR
    (∑ j ∈ Finset.Ico iR0 (iR0 + kR - 1), if hj : j + 1 < slR.chain.length then
        η (slR.chain[j]'(Nat.lt_of_succ_lt hj)) (slR.chain[j + 1]'hj) else 0) =
      ∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
        L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
        ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), η p.1 p.2 := by
  intro slR
  change iR0 + kR ≤ slR.chain.length at hkR_le
  change ∀ (j : ℕ) (hj : j < slR.chain.length), v ∈ slR.chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR at hiffR
  have hvtR : L.sweepVal lam v < tR := (hjustR v hv).mpr (le_refl _)
  have hpwR := List.pairwise_iff_getElem.mp slR.chain_sorted_gt
  let SR := ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
    L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
    ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w})
  have hbij : SR = (Finset.Ico iR0 (iR0 + kR - 1)).attach.image (fun j =>
      (slR.chain[j.1]'(by have := (Finset.mem_Ico.mp j.2).2; omega),
       slR.chain[j.1 + 1]'(by have := (Finset.mem_Ico.mp j.2).2; omega))) := by
    ext ⟨F, G⟩; simp only [SR, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hF, hG⟩, hmFG, w, hwV, hvw, hp⟩
      have hFG : F ≠ G := fun e => by rw [e] at hmFG; exact lt_irrefl _ hmFG
      have htRw : tR < L.sweepVal lam w :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvw ((hjustR w hwV).mp h))) (hnvR w hwV).symm
      have htie := (L.sliceAt_tie_iff h0 hF₀ lam hinj tR hLR hRR hnvR hF hG hFG).mpr
        ⟨v, hp ▸ Finset.mem_insert_self v {w}, w, hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hvtR, htRw⟩
      obtain ⟨j, hj, hc1, hc2⟩ := (slR.tie_iff_consecutive hF hG hmFG).mp htie
      have hv1 : v ∈ slR.chain[j]'(Nat.lt_of_succ_lt hj) := hc1 ▸ (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_self v {w})).1
      have hv2 : v ∈ slR.chain[j + 1]'hj := hc2 ▸ (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_self v {w})).2
      exact ⟨j, Finset.mem_Ico.mpr ⟨((hiffR j _).mp hv1).1, by have := ((hiffR (j + 1) _).mp hv2).2; omega⟩, hc1, hc2⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      have hj1 := (Finset.mem_Ico.mp hj).1; have hj2 := (Finset.mem_Ico.mp hj).2
      have hlt : j + 1 < slR.chain.length := by omega
      have hFer : slR.chain[j]'(Nat.lt_of_succ_lt hlt) ∈ (facets P).erase F₀ :=
        (Finset.mem_filter.mp ((slR.mem_chain_iff _).mp (List.getElem_mem (Nat.lt_of_succ_lt hlt)))).1
      have hGer : slR.chain[j + 1]'hlt ∈ (facets P).erase F₀ :=
        (Finset.mem_filter.mp ((slR.mem_chain_iff _).mp (List.getElem_mem hlt))).1
      have hm_lt : L.sliceSlope lam (slR.chain[j + 1]'hlt) < L.sliceSlope lam (slR.chain[j]'(Nat.lt_of_succ_lt hlt)) :=
        hpwR j (j + 1) (Nat.lt_of_succ_lt hlt) hlt (Nat.lt_succ_self j)
      have hFG : slR.chain[j]'(Nat.lt_of_succ_lt hlt) ≠ slR.chain[j + 1]'hlt := fun e => by rw [e] at hm_lt; exact lt_irrefl _ hm_lt
      have htie := (slR.tie_iff_consecutive hFer hGer hm_lt).mpr ⟨j, hlt, rfl, rfl⟩
      obtain ⟨_, _, w, hwFG, _, htRw⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj tR hLR hRR hnvR hFer hGer hFG).mp htie
      have hvF : v ∈ slR.chain[j]'(Nat.lt_of_succ_lt hlt) := (hiffR j _).mpr ⟨hj1, by omega⟩
      have hvG : v ∈ slR.chain[j + 1]'hlt := (hiffR (j + 1) _).mpr ⟨by omega, by omega⟩
      have hvw : v ≠ w := fun e => by rw [← e] at htRw; linarith
      have hp := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hFer).2 (Finset.mem_erase.mp hGer).2 hFG hvw (Finset.mem_inter.mpr ⟨hvF, hvG⟩) hwFG).1
      exact ⟨⟨hFer, hGer⟩, hm_lt, w, ((mem_facets_iff P _).mp (Finset.mem_erase.mp hFer).2).1 (Finset.mem_inter.mp hwFG).1, by linarith, hp⟩
  change _ = ∑ p ∈ SR, η p.1 p.2
  rw [hbij, Finset.sum_image, ← Finset.sum_attach (Finset.Ico iR0 (iR0 + kR - 1))]
  · exact Finset.sum_congr rfl fun j _ => by rw [dif_pos (by have := (Finset.mem_Ico.mp j.2).2; omega)]
  · intro a _ b _ hab
    have h1 : slR.chain[a.1]'(by have := (Finset.mem_Ico.mp a.2).2; omega) =
        slR.chain[b.1]'(by have := (Finset.mem_Ico.mp b.2).2; omega) := congrArg Prod.fst hab
    exact Subtype.ext ((List.Nodup.getElem_inj_iff slR.chain_nodup).mp h1)

/-- Helper: compare two adjacent generic slices `slL` (just left of `v`) and `slR` (just right of `v`)
    at an internal vertex `v ∉ F₀` or a top-boundary base vertex `v ∈ F₀` (`σ = -1`).
    Proves that `listEdgePrefix` sums of `η` agree on every facet common to `slL.chain` and `slR.chain`,
    and that all upper facets containing `v` are linked by internal edges containing `v`. -/
private lemma SchlegelLift.adjacent_chains_step {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (hcase_v : v ∉ F₀ ∨ (v ∈ F₀ ∧ ∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → y < (L.proj v).2))
    (tL : ℝ) (hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < tL) (hRL : ∃ y ∈ P.vertices, tL < L.sweepVal lam y)
    (hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tL)
    (hjustL : ∀ x ∈ P.vertices, tL < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x)
    (tR : ℝ) (hLR : ∃ x ∈ P.vertices, L.sweepVal lam x < tR) (hRR : ∃ y ∈ P.vertices, tR < L.sweepVal lam y)
    (hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tR)
    (hjustR : ∀ x ∈ P.vertices, L.sweepVal lam x < tR ↔ L.sweepVal lam x ≤ L.sweepVal lam v)
    (η : Finset Point3 → Finset Point3 → ℝ)
    (hcurl : v ∉ F₀ →
      (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
          L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
          ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), η p.1 p.2) =
      (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
          L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
          ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), η p.1 p.2)) :
    let slL := L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL
    let slR := L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR
    ∀ (iL : ℕ) (hiL : iL < slL.chain.length) (iR : ℕ) (hiR : iR < slR.chain.length),
      slL.chain[iL]'hiL = slR.chain[iR]'hiR →
      ((listEdgePrefix slL.chain iL).map (fun p => η p.1 p.2)).sum =
      ((listEdgePrefix slR.chain iR).map (fun p => η p.1 p.2)).sum := by
  intro slL slR
  have htLv : tL < L.sweepVal lam v := (hjustL v hv).mpr (le_refl _)
  have hvtR : L.sweepVal lam v < tR := (hjustR v hv).mpr (le_refl _)
  obtain ⟨iL0, kL, hkL_pos, hkL_le, hiffL, _, _⟩ := L.left_block_and_edges h0 hF₀ lam hinj hv tL hLL hRL hnvL hjustL
  obtain ⟨iR0, kR, hkR_pos, hkR_le, hiffR, _, _⟩ := L.right_block_and_edges h0 hF₀ lam hinj hv tR hLR hRR hnvR hjustR
  obtain ⟨F_bot, hFb_iL, hFb_iR, hi0_eq, hpref_eq, htail_cases⟩ :=
    L.adjacent_chains_structure h0 hF₀ lam hinj hv hcase_v tL hLL hRL hnvL hjustL tR hLR hRR hnvR hjustR
      hkL_pos hkL_le hiffL hkR_pos hkR_le hiffR
  have hsum_midL := L.block_sum_left h0 hF₀ lam hinj hv tL hLL hRL hnvL hjustL hkL_le hiffL η
  have hsum_midR := L.block_sum_right h0 hF₀ lam hinj hv tR hLR hRR hnvR hjustR hkR_le hiffR η
  change iL0 + kL ≤ slL.chain.length at hkL_le
  change iR0 + kR ≤ slR.chain.length at hkR_le
  change ∀ (j : ℕ) (hj : j < slL.chain.length), v ∈ slL.chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL at hiffL
  change ∀ (j : ℕ) (hj : j < slR.chain.length), v ∈ slR.chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR at hiffR
  change slL.chain[iL0]'(by omega) = F_bot at hFb_iL
  change slR.chain[iR0]'(by omega) = F_bot at hFb_iR
  change ∀ (j : ℕ) (hjL : j ≤ iL0) (hjR : j ≤ iR0), slL.chain[j]'(by omega) = slR.chain[j]'(by omega) at hpref_eq
  change (v ∈ F₀ ∧ (∀ (j : ℕ), j < slL.chain.length → iL0 + kL ≤ j → False) ∧
      (∀ (j : ℕ), j < slR.chain.length → iR0 + kR ≤ j → False)) ∨
    (v ∉ F₀ ∧ ∃ F_top : Finset Point3,
      slL.chain[iL0 + kL - 1]'(by omega) = F_top ∧ slR.chain[iR0 + kR - 1]'(by omega) = F_top ∧
      slL.chain.length - (iL0 + kL) = slR.chain.length - (iR0 + kR) ∧
      ∀ m : ℕ, (hmL : iL0 + kL - 1 + m < slL.chain.length) → (hmR : iR0 + kR - 1 + m < slR.chain.length) →
        slL.chain[iL0 + kL - 1 + m]'hmL = slR.chain[iR0 + kR - 1 + m]'hmR) at htail_cases
  have hactL_iff := L.mem_sliceAt_active_iff h0 hF₀ lam hinj tL hLL hRL hnvL
  have hactR_iff := L.mem_sliceAt_active_iff h0 hF₀ lam hinj tR hLR hRR hnvR
  intro iL hiL iR hiR hsame
  rw [listEdgePrefix_sum_eq η slL.chain hiL, listEdgePrefix_sum_eq η slR.chain hiR]
  by_cases hleL : iL ≤ iL0
  · have hiR_eq : iR = iL := by
      have h1 : slR.chain[iL]'(by omega) = slR.chain[iR]'hiR := (hpref_eq iL hleL (by omega)).symm.trans hsame
      exact ((List.Nodup.getElem_inj_iff slR.chain_nodup).mp h1).symm
    subst iR
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < iL := Finset.mem_range.mp hj
    rw [dif_pos (by omega), dif_pos (by omega), hpref_eq j (by omega) (by omega), hpref_eq (j + 1) (by omega) (by omega)]
  · push Not at hleL
    rcases htail_cases with ⟨hnot_int, hnoL, _⟩ | ⟨hv_not_F0, F_top, hFt_iL, hFt_iR, hlen_tail, hsuf_eq⟩
    · exfalso
      have hiL_lt : iL < iL0 + kL := by by_contra hge; push Not at hge; exact hnoL iL hiL hge
      have hv_F : v ∈ slL.chain[iL]'hiL := (hiffL iL hiL).mpr ⟨by omega, hiL_lt⟩
      have hactL := (hactL_iff (slL.chain[iL]'hiL)).mp ((slL.mem_chain_iff _).mp (List.getElem_mem hiL))
      have hactR := (hactR_iff (slL.chain[iL]'hiL)).mp ((slR.mem_chain_iff (slL.chain[iL]'hiL)).mp (by rw [hsame]; exact List.getElem_mem hiR))
      have hL_ex : ∃ x ∈ P.vertices, L.sweepVal lam x < L.sweepVal lam v := by
        obtain ⟨x, hx, hxt⟩ := hLL; exact ⟨x, hx, lt_trans hxt htLv⟩
      have hR_ex : ∃ z ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam z := by
        obtain ⟨z, hz, htz⟩ := hRR; exact ⟨z, hz, lt_trans hvtR htz⟩
      obtain ⟨F_p, _, _, _, _, hFp_eq, _, _, _, _⟩ := L.passing_facets_base_mid h0 hF₀ lam hinj hv hnot_int hL_ex hR_ex
      have hpass_mem : slL.chain[iL]'hiL ∈ ({F_p} : Finset (Finset Point3)) := by
        rw [← hFp_eq]; exact Finset.mem_filter.mpr ⟨hactL.1, hv_F, ⟨_, hactL.2.1.choose_spec.1, lt_trans hactL.2.1.choose_spec.2 htLv⟩,
          ⟨_, hactR.2.2.choose_spec.1, lt_trans hvtR hactR.2.2.choose_spec.2⟩⟩
      have hpass_0 : F_bot ∈ ({F_p} : Finset (Finset Point3)) := by
        have h0L := (hactL_iff F_bot).mp ((slL.mem_chain_iff F_bot).mp (by rw [← hFb_iL]; exact List.getElem_mem (by omega : iL0 < slL.chain.length)))
        have h0R := (hactR_iff F_bot).mp ((slR.mem_chain_iff F_bot).mp (by rw [← hFb_iR]; exact List.getElem_mem (by omega : iR0 < slR.chain.length)))
        have hv0 : v ∈ F_bot := by rw [← hFb_iL]; exact (hiffL iL0 (by omega)).mpr ⟨le_refl _, by omega⟩
        rw [← hFp_eq]; exact Finset.mem_filter.mpr ⟨h0L.1, hv0, ⟨_, h0L.2.1.choose_spec.1, lt_trans h0L.2.1.choose_spec.2 htLv⟩,
          ⟨_, h0R.2.2.choose_spec.1, lt_trans hvtR h0R.2.2.choose_spec.2⟩⟩
      rw [Finset.mem_singleton] at hpass_mem hpass_0
      have heq_idx : iL = iL0 := (List.Nodup.getElem_inj_iff slL.chain_nodup).mp (hpass_mem.trans (hpass_0.symm.trans hFb_iL.symm))
      omega
    · have hiL_ge : iL0 + kL - 1 ≤ iL := by
        by_contra hlt; push Not at hlt
        have hv_F : v ∈ slL.chain[iL]'hiL := (hiffL iL hiL).mpr ⟨by omega, by omega⟩
        have hactL := (hactL_iff (slL.chain[iL]'hiL)).mp ((slL.mem_chain_iff _).mp (List.getElem_mem hiL))
        have hactR := (hactR_iff (slL.chain[iL]'hiL)).mp ((slR.mem_chain_iff (slL.chain[iL]'hiL)).mp (by rw [hsame]; exact List.getElem_mem hiR))
        obtain ⟨Fb', Ft', _, _, _, _, hFp_eq, _, _⟩ := L.passing_facets_internal h0 hF₀ lam hinj hv hv_not_F0
        have hmem_in : slL.chain[iL]'hiL ∈ ({Fb', Ft'} : Finset (Finset Point3)) := by
          rw [← hFp_eq]; exact Finset.mem_filter.mpr ⟨hactL.1, hv_F, ⟨_, hactL.2.1.choose_spec.1, lt_trans hactL.2.1.choose_spec.2 htLv⟩,
            ⟨_, hactR.2.2.choose_spec.1, lt_trans hvtR hactR.2.2.choose_spec.2⟩⟩
        have hFb_in : F_bot ∈ ({Fb', Ft'} : Finset (Finset Point3)) := by
          have h0L := (hactL_iff F_bot).mp ((slL.mem_chain_iff F_bot).mp (by rw [← hFb_iL]; exact List.getElem_mem (by omega : iL0 < slL.chain.length)))
          have h0R := (hactR_iff F_bot).mp ((slR.mem_chain_iff F_bot).mp (by rw [← hFb_iR]; exact List.getElem_mem (by omega : iR0 < slR.chain.length)))
          have hv0 : v ∈ F_bot := by rw [← hFb_iL]; exact (hiffL iL0 (by omega)).mpr ⟨le_refl _, by omega⟩
          rw [← hFp_eq]; exact Finset.mem_filter.mpr ⟨h0L.1, hv0,
            ⟨_, h0L.2.1.choose_spec.1, lt_trans h0L.2.1.choose_spec.2 htLv⟩,
            ⟨_, h0R.2.2.choose_spec.1, lt_trans hvtR h0R.2.2.choose_spec.2⟩⟩
        have hFt_in : F_top ∈ ({Fb', Ft'} : Finset (Finset Point3)) := by
          have h1L := (hactL_iff F_top).mp ((slL.mem_chain_iff F_top).mp (by rw [← hFt_iL]; exact List.getElem_mem (by omega : iL0 + kL - 1 < slL.chain.length)))
          have h1R := (hactR_iff F_top).mp ((slR.mem_chain_iff F_top).mp (by rw [← hFt_iR]; exact List.getElem_mem (by omega : iR0 + kR - 1 < slR.chain.length)))
          have hv1 : v ∈ F_top := by rw [← hFt_iL]; exact (hiffL (iL0 + kL - 1) (by omega)).mpr ⟨by omega, by omega⟩
          rw [← hFp_eq]; exact Finset.mem_filter.mpr ⟨h1L.1, hv1,
            ⟨_, h1L.2.1.choose_spec.1, lt_trans h1L.2.1.choose_spec.2 htLv⟩,
            ⟨_, h1R.2.2.choose_spec.1, lt_trans hvtR h1R.2.2.choose_spec.2⟩⟩
        have hne_iL_0 : slL.chain[iL]'hiL ≠ F_bot := fun e => by
          have := (List.Nodup.getElem_inj_iff slL.chain_nodup).mp (e.trans hFb_iL.symm); omega
        have hne_iL_1 : slL.chain[iL]'hiL ≠ F_top := fun e => by
          have := (List.Nodup.getElem_inj_iff slL.chain_nodup).mp (e.trans hFt_iL.symm); omega
        have hne_01 : F_bot ≠ F_top := fun e => by
          have := (List.Nodup.getElem_inj_iff slL.chain_nodup).mp (hFb_iL.trans (e.trans hFt_iL.symm)); omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_in hFb_in hFt_in
        rcases hmem_in with h1 | h1 <;> rcases hFb_in with h2 | h2 <;> rcases hFt_in with h3 | h3
        · exact hne_iL_0 (h1.trans h2.symm)
        · exact hne_iL_0 (h1.trans h2.symm)
        · exact hne_iL_1 (h1.trans h3.symm)
        · exact hne_01 (h2.trans h3.symm)
        · exact hne_01 (h2.trans h3.symm)
        · exact hne_iL_1 (h1.trans h3.symm)
        · exact hne_iL_0 (h1.trans h2.symm)
        · exact hne_iL_0 (h1.trans h2.symm)
      let m := iL - (iL0 + kL - 1)
      have hmL : iL0 + kL - 1 + m = iL := by omega
      have hmR_lt : iR0 + kR - 1 + m < slR.chain.length := by omega
      have hiR_eq : iR = iR0 + kR - 1 + m := by
        have h1 := hsuf_eq m (by omega) hmR_lt
        have h2 : slR.chain[iR0 + kR - 1 + m]'hmR_lt = slR.chain[iR]'hiR := by
          rw [← h1]; simp only [hmL]; exact hsame
        exact ((List.Nodup.getElem_inj_iff slR.chain_nodup).mp h2).symm
      have hsplit : ∀ (f : ℕ → ℝ) (a b c : ℕ), a ≤ b → b ≤ c →
          ∑ j ∈ Finset.range c, f j =
            (∑ j ∈ Finset.range a, f j) + (∑ j ∈ Finset.Ico a b, f j) + (∑ j ∈ Finset.Ico b c, f j) := by
        intro f a b c hab hbc
        have h1 : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have h2 : Finset.range c = Finset.range b ∪ Finset.Ico b c := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [h2, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by simp at hj1 hj2; omega),
            h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by simp at hj1 hj2; omega)]
      rw [hsplit _ iL0 (iL0 + kL - 1) iL (by omega) hiL_ge,
          hsplit _ iR0 (iR0 + kR - 1) iR (by omega) (by omega)]
      have hsum_pref : (∑ j ∈ Finset.range iL0, if hj : j + 1 < slL.chain.length then η (slL.chain[j]'(Nat.lt_of_succ_lt hj)) (slL.chain[j + 1]'hj) else 0) =
          (∑ j ∈ Finset.range iR0, if hj : j + 1 < slR.chain.length then η (slR.chain[j]'(Nat.lt_of_succ_lt hj)) (slR.chain[j + 1]'hj) else 0) := by
        rw [← hi0_eq]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < iL0 := Finset.mem_range.mp hj
        rw [dif_pos (by omega), dif_pos (by omega), hpref_eq j (by omega) (by omega), hpref_eq (j + 1) (by omega) (by omega)]
      have hsum_suf : (∑ j ∈ Finset.Ico (iL0 + kL - 1) iL, if hj : j + 1 < slL.chain.length then η (slL.chain[j]'(Nat.lt_of_succ_lt hj)) (slL.chain[j + 1]'hj) else 0) =
          (∑ j ∈ Finset.Ico (iR0 + kR - 1) iR, if hj : j + 1 < slR.chain.length then η (slR.chain[j]'(Nat.lt_of_succ_lt hj)) (slR.chain[j + 1]'hj) else 0) := by
        have hshiftL : Finset.Ico (iL0 + kL - 1) iL = (Finset.range m).image (fun r => iL0 + kL - 1 + r) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨j - (iL0 + kL - 1), by omega, by omega⟩, fun ⟨r, hr, hjeq⟩ => by omega⟩
        have hshiftR : Finset.Ico (iR0 + kR - 1) iR = (Finset.range m).image (fun r => iR0 + kR - 1 + r) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨j - (iR0 + kR - 1), by omega, by omega⟩, fun ⟨r, hr, hjeq⟩ => by omega⟩
        rw [hshiftL, hshiftR, Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_lt : r < m := Finset.mem_range.mp hr
        rw [dif_pos (by omega), dif_pos (by omega)]
        have e1 := hsuf_eq r (by omega) (by omega)
        have e2 := hsuf_eq (r + 1) (by omega) (by omega)
        have haL : iL0 + kL - 1 + r + 1 = iL0 + kL - 1 + (r + 1) := by omega
        have haR : iR0 + kR - 1 + r + 1 = iR0 + kR - 1 + (r + 1) := by omega
        rw [e1]; simp only [haL, haR]; rw [e2]
      rw [hsum_pref, hsum_suf, hsum_midL, hsum_midR, hcurl hv_not_F0]

/-- Star connectivity of upper facets containing an intermediate vertex `v`. -/
private lemma SchlegelLift.adjacent_chains_star {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {v : Point3} (hv : v ∈ P.vertices)
    (hcase_v : v ∉ F₀ ∨ (v ∈ F₀ ∧ ∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → y < (L.proj v).2))
    (tL : ℝ) (hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < tL) (hRL : ∃ y ∈ P.vertices, tL < L.sweepVal lam y)
    (hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tL)
    (hjustL : ∀ x ∈ P.vertices, tL < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x)
    (tR : ℝ) (hLR : ∃ x ∈ P.vertices, L.sweepVal lam x < tR) (hRR : ∃ y ∈ P.vertices, tR < L.sweepVal lam y)
    (hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tR)
    (hjustR : ∀ x ∈ P.vertices, L.sweepVal lam x < tR ↔ L.sweepVal lam x ≤ L.sweepVal lam v)
    (g : Finset Point3 → ℝ)
    (hg_edge : ∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀, F ≠ G →
      (∃ u ∈ P.vertices, u ≠ v ∧ F ∩ G = {u, v}) → g F = g G)
    {F G : Finset Point3} (hF : F ∈ (facets P).erase F₀) (hG : G ∈ (facets P).erase F₀)
    (hvF : v ∈ F) (hvG : v ∈ G) : g F = g G := by
  let slL := L.sliceAt h0 hF₀ lam hinj tL hLL hRL hnvL
  let slR := L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR
  have htLv : tL < L.sweepVal lam v := (hjustL v hv).mpr (le_refl _)
  have hvtR : L.sweepVal lam v < tR := (hjustR v hv).mpr (le_refl _)
  obtain ⟨iL0, kL, hkL_pos, hkL_le, hiffL, _, _⟩ := L.left_block_and_edges h0 hF₀ lam hinj hv tL hLL hRL hnvL hjustL
  obtain ⟨iR0, kR, hkR_pos, hkR_le, hiffR, _, _⟩ := L.right_block_and_edges h0 hF₀ lam hinj hv tR hLR hRR hnvR hjustR
  obtain ⟨F_bot, hFb_iL, hFb_iR, _, _, _⟩ :=
    L.adjacent_chains_structure h0 hF₀ lam hinj hv hcase_v tL hLL hRL hnvL hjustL tR hLR hRR hnvR hjustR
      hkL_pos hkL_le hiffL hkR_pos hkR_le hiffR
  change iL0 + kL ≤ slL.chain.length at hkL_le
  change iR0 + kR ≤ slR.chain.length at hkR_le
  change ∀ (j : ℕ) (hj : j < slL.chain.length), v ∈ slL.chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL at hiffL
  change ∀ (j : ℕ) (hj : j < slR.chain.length), v ∈ slR.chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR at hiffR
  change slL.chain[iL0]'(by omega) = F_bot at hFb_iL
  change slR.chain[iR0]'(by omega) = F_bot at hFb_iR
  have hpwL := List.pairwise_iff_getElem.mp slL.chain_sorted_gt
  have hpwR := List.pairwise_iff_getElem.mp slR.chain_sorted_gt
  have hactL_iff := L.mem_sliceAt_active_iff h0 hF₀ lam hinj tL hLL hRL hnvL
  have hactR_iff := L.mem_sliceAt_active_iff h0 hF₀ lam hinj tR hLR hRR hnvR
  have hmem_LR : ∀ H ∈ (facets P).erase F₀, v ∈ H → H ∈ slL.active ∨ H ∈ slR.active := by
    intro H hH hvH
    have hH3 := isFacet_card_ge_three ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2)
    have hHsub := ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2).1
    obtain ⟨u, huH, huv⟩ := Finset.exists_mem_ne (by omega : 1 < H.card) v
    rcases lt_or_gt_of_ne (fun e => huv (hinj (hHsub huH) hv e)) with hlt | hgt
    · left; rw [hactL_iff H]
      have hutL : L.sweepVal lam u < tL :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hlt ((hjustL u (hHsub huH)).mp h))) (hnvL u (hHsub huH))
      exact ⟨hH, ⟨u, huH, hutL⟩, ⟨v, hvH, htLv⟩⟩
    · right; rw [hactR_iff H]
      have htRu : tR < L.sweepVal lam u :=
        lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hgt ((hjustR u (hHsub huH)).mp h))) (hnvR u (hHsub huH)).symm
      exact ⟨hH, ⟨v, hvH, hvtR⟩, ⟨u, huH, htRu⟩⟩
  have hto_bot : ∀ H ∈ (facets P).erase F₀, v ∈ H → g H = g F_bot := by
    intro H hH hvH
    rcases hmem_LR H hH hvH with hHL | hHR
    · obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slL.mem_chain_iff H).mpr hHL)
      have hj_blk := (hiffL j hj).mp (hcj.symm ▸ hvH)
      have hstepL : ∀ (d : ℕ) (hd : iL0 + d < iL0 + kL), g (slL.chain[iL0 + d]'(by omega)) = g F_bot := by
        intro d; induction d with
        | zero => intro _; simpa only [add_zero] using congrArg g hFb_iL
        | succ d ih =>
          intro hd
          have hlt : iL0 + d + 1 < slL.chain.length := by omega
          let A := slL.chain[iL0 + d]'(Nat.lt_of_succ_lt hlt)
          let B := slL.chain[iL0 + d + 1]'hlt
          have hAer : A ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((slL.mem_chain_iff A).mp (List.getElem_mem _))).1
          have hBer : B ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((slL.mem_chain_iff B).mp (List.getElem_mem _))).1
          have hm_lt : slL.m B < slL.m A := hpwL (iL0 + d) (iL0 + d + 1) _ _ (Nat.lt_succ_self _)
          have hAB : A ≠ B := fun e => lt_irrefl _ (congrArg slL.m e ▸ hm_lt)
          have htie := (slL.tie_iff_consecutive hAer hBer hm_lt).mpr ⟨iL0 + d, hlt, rfl, rfl⟩
          obtain ⟨u, huAB, _, _, hutL, _⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj tL hLL hRL hnvL hAer hBer hAB).mp htie
          have hvA : v ∈ A := (hiffL (iL0 + d) _).mpr ⟨by omega, by omega⟩
          have hvB : v ∈ B := (hiffL (iL0 + d + 1) _).mpr ⟨by omega, by omega⟩
          have huv : u ≠ v := fun e => by rw [e] at hutL; linarith
          have hp := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hAer).2 (Finset.mem_erase.mp hBer).2 hAB huv huAB (Finset.mem_inter.mpr ⟨hvA, hvB⟩)).1
          have heq := hg_edge A hAer B hBer hAB ⟨u, ((mem_facets_iff P A).mp (Finset.mem_erase.mp hAer).2).1 (Finset.mem_inter.mp huAB).1, huv, hp⟩
          exact heq.symm.trans (ih (by omega))
      have hstep_j := hstepL (j - iL0) (by omega)
      have hidx_eq : iL0 + (j - iL0) = j := by omega
      have hce : slL.chain[iL0 + (j - iL0)]'(by omega) = H := by simp only [hidx_eq]; exact hcj
      rw [← hce]; exact hstep_j
    · obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((slR.mem_chain_iff H).mpr hHR)
      have hj_blk := (hiffR j hj).mp (hcj.symm ▸ hvH)
      have hstepR : ∀ (d : ℕ) (hd : iR0 + d < iR0 + kR), g (slR.chain[iR0 + d]'(by omega)) = g F_bot := by
        intro d; induction d with
        | zero => intro _; simpa only [add_zero] using congrArg g hFb_iR
        | succ d ih =>
          intro hd
          have hlt : iR0 + d + 1 < slR.chain.length := by omega
          let A := slR.chain[iR0 + d]'(Nat.lt_of_succ_lt hlt)
          let B := slR.chain[iR0 + d + 1]'hlt
          have hAer : A ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((slR.mem_chain_iff A).mp (List.getElem_mem _))).1
          have hBer : B ∈ (facets P).erase F₀ := (Finset.mem_filter.mp ((slR.mem_chain_iff B).mp (List.getElem_mem _))).1
          have hm_lt : slR.m B < slR.m A := hpwR (iR0 + d) (iR0 + d + 1) _ _ (Nat.lt_succ_self _)
          have hAB : A ≠ B := fun e => lt_irrefl _ (congrArg slR.m e ▸ hm_lt)
          have htie := (slR.tie_iff_consecutive hAer hBer hm_lt).mpr ⟨iR0 + d, hlt, rfl, rfl⟩
          obtain ⟨_, _, w, hwAB, _, htRw⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj tR hLR hRR hnvR hAer hBer hAB).mp htie
          have hvA : v ∈ A := (hiffR (iR0 + d) _).mpr ⟨by omega, by omega⟩
          have hvB : v ∈ B := (hiffR (iR0 + d + 1) _).mpr ⟨by omega, by omega⟩
          have hvw : w ≠ v := fun e => by rw [e] at htRw; linarith
          have hp := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hAer).2 (Finset.mem_erase.mp hBer).2 hAB hvw hwAB (Finset.mem_inter.mpr ⟨hvA, hvB⟩)).1
          have heq := hg_edge A hAer B hBer hAB ⟨w, ((mem_facets_iff P A).mp (Finset.mem_erase.mp hAer).2).1 (Finset.mem_inter.mp hwAB).1, hvw, hp⟩
          exact heq.symm.trans (ih (by omega))
      have hstep_j := hstepR (j - iR0) (by omega)
      have hidx_eq : iR0 + (j - iR0) = j := by omega
      have hce : slR.chain[iR0 + (j - iR0)]'(by omega) = H := by simp only [hidx_eq]; exact hcj
      rw [← hce]; exact hstep_j
  exact (hto_bot F hF hvF).trans (hto_bot G hG hvG).symm

/-- Sweep-line exactness for a triangular base `F₀` (`F₀.card = 3`): constructs a FIXED finite
    list of internal-edge pairs `path F` (independent of `η`) starting from `F_01` (`path F_01 = []`)
    such that for ANY zero-curl 1-cocycle `η`, `Φ η F := ((path F).map (fun p => η p.1 p.2)).sum`
    satisfies `Φ η G - Φ η F = η F G` across every internal edge, `Φ (g · - g ·) F = g F - g F_01`,
    AND the star of upper facets around EVERY vertex `v ∈ P.vertices` is internal-edge connected! -/
private theorem SchlegelLift.sweep_exact_lift {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (hF₀_tri : F₀.card = 3) (L : SchlegelLift P F₀)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3)) :
    ∃ (F_01 F_b2 : Finset Point3) (path : Finset Point3 → List (Finset Point3 × Finset Point3)),
      F_01 ∈ (facets P).erase F₀ ∧ L.b0 ∈ F_01 ∧ L.b1 ∈ F_01 ∧
      F_b2 ∈ (facets P).erase F₀ ∧ L.b2 ∈ F_b2 ∧
      path F_01 = [] ∧
      (∀ F ∈ (facets P).erase F₀, ∀ p ∈ path F,
        p.1 ∈ (facets P).erase F₀ ∧ p.2 ∈ (facets P).erase F₀ ∧
        L.sliceSlope lam p.2 < L.sliceSlope lam p.1 ∧
        ∃ u ∈ P.vertices, ∃ w ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam w ∧ p.1 ∩ p.2 = {u, w}) ∧
      (∀ (g : Finset Point3 → ℝ), ∀ F ∈ (facets P).erase F₀,
        ((path F).map (fun p => g p.2 - g p.1)).sum = g F - g F_01) ∧
      (∀ (η : Finset Point3 → Finset Point3 → ℝ),
        (∀ v ∈ P.vertices, v ∉ F₀ →
          (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
              L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
              ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), η p.1 p.2) =
          (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
              L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
              ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), η p.1 p.2)) →
        ∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀,
          L.sliceSlope lam G < L.sliceSlope lam F →
          (∃ u ∈ P.vertices, ∃ w ∈ P.vertices, u ≠ w ∧ F ∩ G = {u, w}) →
          ((path G).map (fun p => η p.1 p.2)).sum - ((path F).map (fun p => η p.1 p.2)).sum = η F G) ∧
      (∀ v ∈ P.vertices, ∀ g : Finset Point3 → ℝ,
        (∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀, F ≠ G →
          (∃ u ∈ P.vertices, u ≠ v ∧ F ∩ G = {u, v}) → g F = g G) →
        ∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀, v ∈ F → v ∈ G → g F = g G) := by
  obtain ⟨hF0_eq, hs0, hs2, hs1, hs_bounds, hq_y_bounds, F_01, hF01_er, hb0_F01, hb1_F01, hchain0_eq⟩ :=
    L.tri_base_properties h0 hF₀ hF₀_tri hlam0 hlam1 hinj
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  -- Sort P.vertices in strictly increasing sweepVal order!
  let unSweep : ℝ → Point3 := fun s =>
    if h : ∃ v ∈ P.vertices, L.sweepVal lam v = s then Classical.choose h else L.b0
  have hunSweep : ∀ v ∈ P.vertices, unSweep (L.sweepVal lam v) = v := fun v hv => by
    have hex : ∃ x ∈ P.vertices, L.sweepVal lam x = L.sweepVal lam v := ⟨v, hv, rfl⟩
    dsimp only [unSweep]; rw [dif_pos hex]
    exact hinj (Classical.choose_spec hex).1 hv (Classical.choose_spec hex).2
  let svals := (P.vertices.image (L.sweepVal lam)).sort (· ≤ ·)
  let vs : List Point3 := svals.map unSweep
  have hvs_len : vs.length = P.vertices.card := by
    dsimp only [vs, svals]; rw [List.length_map, Finset.length_sort, Finset.card_image_of_injOn hinj]
  have hvs_mem : ∀ v, v ∈ vs ↔ v ∈ P.vertices := fun v => by
    dsimp only [vs, svals]; rw [List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.mem_sort, Finset.mem_image] at hs
      obtain ⟨x, hx, rfl⟩ := hs; rw [hunSweep x hx]; exact hx
    · intro hv; exact ⟨L.sweepVal lam v, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hv), hunSweep v hv⟩
  have hvs_sorted : vs.Pairwise (fun u w => L.sweepVal lam u < L.sweepVal lam w) := by
    have hnd : svals.Nodup := Finset.sort_nodup _ _
    have hle : svals.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hlt : svals.Pairwise (· < ·) :=
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
          (fun e => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp e)))
    rw [List.pairwise_map]
    exact hlt.imp_of_mem fun {a b} ha hb hab => by
      rw [Finset.mem_sort, Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      rwa [hunSweep x hx, hunSweep y hy]
  have hvs_pw := List.pairwise_iff_getElem.mp hvs_sorted
  have hV_ge3 : 3 ≤ vs.length := by
    rw [hvs_len]; exact (isFacet_card_ge_three ((mem_facets_iff P F₀).mp hF₀)).trans (Finset.card_le_card hF₀sub)
  -- Midpoint slices t k = (s vs[k] + s vs[k+1]) / 2 for k < vs.length - 1!
  let midT : (k : ℕ) → k + 1 < vs.length → ℝ := fun k hk =>
    (L.sweepVal lam (vs[k]'(Nat.lt_of_succ_lt hk)) + L.sweepVal lam (vs[k + 1]'hk)) / 2
  have hmid_spec : ∀ (k : ℕ) (hk : k + 1 < vs.length),
      (∃ x ∈ P.vertices, L.sweepVal lam x < midT k hk) ∧
      (∃ y ∈ P.vertices, midT k hk < L.sweepVal lam y) ∧
      (∀ x ∈ P.vertices, L.sweepVal lam x ≠ midT k hk) ∧
      (∀ x ∈ P.vertices, L.sweepVal lam x < midT k hk ↔ L.sweepVal lam x ≤ L.sweepVal lam (vs[k]'(Nat.lt_of_succ_lt hk))) ∧
      (∀ x ∈ P.vertices, midT k hk < L.sweepVal lam x ↔ L.sweepVal lam (vs[k + 1]'hk) ≤ L.sweepVal lam x) := by
    intro k hk
    have hlt_k := hvs_pw k (k + 1) (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
    have hv_k : vs[k]'(Nat.lt_of_succ_lt hk) ∈ P.vertices := (hvs_mem _).mp (List.getElem_mem _)
    have hv_k1 : vs[k + 1]'hk ∈ P.vertices := (hvs_mem _).mp (List.getElem_mem _)
    have hno_between : ∀ x ∈ P.vertices, L.sweepVal lam x ≤ L.sweepVal lam (vs[k]'(Nat.lt_of_succ_lt hk)) ∨
        L.sweepVal lam (vs[k + 1]'hk) ≤ L.sweepVal lam x := by
      intro x hx
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((hvs_mem x).mpr hx)
      by_cases hjk : j ≤ k
      · left; rcases eq_or_lt_of_le hjk with rfl | hlt'
        · rw [hcj]
        · exact le_of_lt (hcj ▸ hvs_pw j k hj (Nat.lt_of_succ_lt hk) hlt')
      · right; rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with heq | hlt'
        · subst heq; rw [hcj]
        · exact le_of_lt (hcj ▸ hvs_pw (k + 1) j hk hj hlt')
    refine ⟨⟨_, hv_k, by dsimp [midT]; linarith⟩, ⟨_, hv_k1, by dsimp [midT]; linarith⟩,
      fun x hx e => by rcases hno_between x hx with h | h <;> dsimp [midT] at e <;> linarith,
      fun x hx => ⟨fun h => (hno_between x hx).resolve_right (fun hge => by dsimp [midT] at h; linarith),
        fun hle => by dsimp [midT]; linarith⟩,
      fun x hx => ⟨fun h => (hno_between x hx).resolve_left (fun hle => by dsimp [midT] at h; linarith),
        fun hge => by dsimp [midT]; linarith⟩⟩
  let slAt : (k : ℕ) → (hk : k + 1 < vs.length) → Slice1D (Finset Point3) := fun k hk =>
    L.sliceAt h0 hF₀ lam hinj (midT k hk) (hmid_spec k hk).1 (hmid_spec k hk).2.1 (hmid_spec k hk).2.2.1
  -- Every F ∈ (facets P).erase F₀ is active on at least one slice k!
  have hF_has_slice : ∀ F ∈ (facets P).erase F₀, ∃ (k : ℕ) (hk : k + 1 < vs.length), F ∈ (slAt k hk).active := by
    intro F hF
    have hF3 := isFacet_card_ge_three ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2)
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huF, humin⟩ := F.exists_min_image (L.sweepVal lam) hFne
    obtain ⟨w, hwF, hwmax⟩ := F.exists_max_image (L.sweepVal lam) hFne
    obtain ⟨z, hzF, hzu⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) u
    have huw : L.sweepVal lam u < L.sweepVal lam w :=
      lt_of_lt_of_le (lt_of_le_of_ne (humin z hzF) (fun e => hzu (hinj (hFsub hzF) (hFsub huF) e.symm))) (hwmax z hzF)
    obtain ⟨iu, hiu, hcu⟩ := List.getElem_of_mem ((hvs_mem u).mpr (hFsub huF))
    obtain ⟨iw, hiw, hcw⟩ := List.getElem_of_mem ((hvs_mem w).mpr (hFsub hwF))
    have hiu_lt_iw : iu < iw := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [hcu] at hcw; rw [hcw] at huw; exact lt_irrefl _ huw
      · have := hvs_pw iw iu hiw hiu hgt; rw [hcu, hcw] at this; linarith
    have hk : iu + 1 < vs.length := by omega
    refine ⟨iu, hk, (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F).mpr ⟨hF,
      ⟨u, huF, ((hmid_spec iu hk).2.2.2.1 u (hFsub huF)).mpr (by rw [hcu])⟩,
      ⟨w, hwF, ((hmid_spec iu hk).2.2.2.2 w (hFsub hwF)).mpr (by
        rcases eq_or_lt_of_le (show iu + 1 ≤ iw by omega) with heq | hlt'
        · subst heq; rw [hcw]
        · exact le_of_lt (hcw ▸ hvs_pw (iu + 1) iw hk hiw hlt'))⟩⟩⟩
  -- For any F ∈ F_up, the set of slices k where F ∈ (slAt k hk).active is a contiguous interval!
  have hF_interval : ∀ F ∈ (facets P).erase F₀, ∀ (k₁ k₂ k : ℕ) (hk₁ : k₁ + 1 < vs.length)
      (hk₂ : k₂ + 1 < vs.length) (hk : k + 1 < vs.length),
      k₁ ≤ k → k ≤ k₂ → F ∈ (slAt k₁ hk₁).active → F ∈ (slAt k₂ hk₂).active → F ∈ (slAt k hk).active := by
    intro F hF k₁ k₂ k hk₁ hk₂ hk h1 h2 hact1 hact2
    obtain ⟨_, ⟨u, huF, hu1⟩, _⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F).mp hact1
    obtain ⟨_, _, ⟨w, hwF, hw2⟩⟩ := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F).mp hact2
    have hFsub := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1
    have hu_le : L.sweepVal lam u ≤ L.sweepVal lam (vs[k]'(Nat.lt_of_succ_lt hk)) := by
      have h1' := ((hmid_spec k₁ hk₁).2.2.2.1 u (hFsub huF)).mp hu1
      rcases eq_or_lt_of_le h1 with rfl | hlt'
      · exact h1'
      · exact le_trans h1' (le_of_lt (hvs_pw k₁ k (Nat.lt_of_succ_lt hk₁) (Nat.lt_of_succ_lt hk) hlt'))
    have hw_ge : L.sweepVal lam (vs[k + 1]'hk) ≤ L.sweepVal lam w := by
      have h2' := ((hmid_spec k₂ hk₂).2.2.2.2 w (hFsub hwF)).mp hw2
      rcases eq_or_lt_of_le h2 with rfl | hlt'
      · exact h2'
      · exact le_trans (le_of_lt (hvs_pw (k + 1) (k₂ + 1) hk hk₂ (Nat.add_lt_add_right hlt' 1))) h2'
    exact (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ F).mpr ⟨hF,
      ⟨u, huF, ((hmid_spec k hk).2.2.2.1 u (hFsub huF)).mpr hu_le⟩,
      ⟨w, hwF, ((hmid_spec k hk).2.2.2.2 w (hFsub hwF)).mpr hw_ge⟩⟩
  -- Every intermediate vertex vs[k+1] (k + 2 < vs.length) is either ∉ F₀ or equals L.b2 (which has σ = -1)!
  have hmid_v_case : ∀ (k : ℕ) (hk2 : k + 2 < vs.length),
      let v := vs[k + 1]'(by omega)
      v ∉ F₀ ∨ (v ∈ F₀ ∧ ∀ y : ℝ, 0 < L.env h0 (L.sweepVal lam v - lam * y, y) → y < (L.proj v).2) := by
    intro k hk2 v
    by_cases hvF0 : v ∈ F₀
    · right; refine ⟨hvF0, fun y hy => ?_⟩
      have hv_eq_b2 : v = L.b2 := by
        rw [hF0_eq] at hvF0; simp only [Finset.mem_insert, Finset.mem_singleton] at hvF0
        rcases hvF0 with h0' | h1' | h2'
        · exfalso; have hlt := hvs_pw 0 (k + 1) (by omega) (by omega) (Nat.succ_pos k)
          have h0m := (hs_bounds _ ((hvs_mem _).mp (List.getElem_mem (by omega : 0 < vs.length)))).1
          change L.sweepVal lam (vs[0]'(by omega)) < L.sweepVal lam v at hlt
          rw [h0', hs0] at hlt; linarith
        · exfalso; have hlt := hvs_pw (k + 1) (k + 2) (by omega) hk2 (Nat.lt_succ_self _)
          have h1m := (hs_bounds _ ((hvs_mem _).mp (List.getElem_mem hk2))).2
          change L.sweepVal lam v < L.sweepVal lam (vs[k + 2]'hk2) at hlt
          rw [h1', hs1] at hlt; linarith
        · exact h2'
      rw [hv_eq_b2]; dsimp [SchlegelLift.proj]; rw [L.hmap_b2, mk3_1]
      exact (hq_y_bounds _ hy).2
    · exact Or.inl hvF0
  -- Choose canonical slice kF and index iF for each F ∈ (facets P).erase F₀!
  let path : Finset Point3 → List (Finset Point3 × Finset Point3) := fun F =>
    if hF : F = F_01 then []
    else if hF' : F ∈ (facets P).erase F₀ then
      let k := Classical.choose (hF_has_slice F hF')
      let hk := Classical.choose (Classical.choose_spec (hF_has_slice F hF'))
      let hact := Classical.choose_spec (Classical.choose_spec (hF_has_slice F hF'))
      let hmem := ((slAt k hk).mem_chain_iff F).mpr hact
      let i := Classical.choose (List.getElem_of_mem hmem)
      listEdgePrefix (slAt k hk).chain i
    else []
  -- Helper: path F agrees with listEdgePrefix (slAt k hk).chain i for ANY zero-curl η and ANY slice k containing F!
  have hpath_eq_any : ∀ (η : Finset Point3 → Finset Point3 → ℝ),
      (∀ v ∈ P.vertices, v ∉ F₀ →
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), η p.1 p.2) =
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), η p.1 p.2)) →
      ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ + 1 < vs.length) (hk₂ : k₂ + 1 < vs.length)
        (i₁ : ℕ) (hi₁ : i₁ < (slAt k₁ hk₁).chain.length)
        (i₂ : ℕ) (hi₂ : i₂ < (slAt k₂ hk₂).chain.length),
        (slAt k₁ hk₁).chain[i₁]'hi₁ = (slAt k₂ hk₂).chain[i₂]'hi₂ →
        ((listEdgePrefix (slAt k₁ hk₁).chain i₁).map (fun p => η p.1 p.2)).sum =
        ((listEdgePrefix (slAt k₂ hk₂).chain i₂).map (fun p => η p.1 p.2)).sum := by
    intro η hcurl
    have hstep_adj : ∀ (k : ℕ) (hk2 : k + 2 < vs.length)
        (i₁ : ℕ) (hi₁ : i₁ < (slAt k (by omega)).chain.length)
        (i₂ : ℕ) (hi₂ : i₂ < (slAt (k + 1) hk2).chain.length),
        (slAt k (by omega)).chain[i₁]'hi₁ = (slAt (k + 1) hk2).chain[i₂]'hi₂ →
        ((listEdgePrefix (slAt k (by omega)).chain i₁).map (fun p => η p.1 p.2)).sum =
        ((listEdgePrefix (slAt (k + 1) hk2).chain i₂).map (fun p => η p.1 p.2)).sum := by
      intro k hk2
      exact L.adjacent_chains_step h0 hF₀ lam hinj ((hvs_mem _).mp (List.getElem_mem (by omega : k + 1 < vs.length)))
        (hmid_v_case k hk2) (midT k (by omega)) (hmid_spec k (by omega)).1 (hmid_spec k (by omega)).2.1
        (hmid_spec k (by omega)).2.2.1 (hmid_spec k (by omega)).2.2.2.2
        (midT (k + 1) hk2) (hmid_spec (k + 1) hk2).1 (hmid_spec (k + 1) hk2).2.1
        (hmid_spec (k + 1) hk2).2.2.1 (hmid_spec (k + 1) hk2).2.2.2.1 η (hcurl _ ((hvs_mem _).mp (List.getElem_mem _)))
    -- Induction on |k₂ - k₁|!
    have hle_case : ∀ (d : ℕ) (k₁ : ℕ) (hk₁ : k₁ + 1 < vs.length) (hk₂ : k₁ + d + 1 < vs.length)
        (i₁ : ℕ) (hi₁ : i₁ < (slAt k₁ hk₁).chain.length)
        (i₂ : ℕ) (hi₂ : i₂ < (slAt (k₁ + d) hk₂).chain.length),
        (slAt k₁ hk₁).chain[i₁]'hi₁ = (slAt (k₁ + d) hk₂).chain[i₂]'hi₂ →
        ((listEdgePrefix (slAt k₁ hk₁).chain i₁).map (fun p => η p.1 p.2)).sum =
        ((listEdgePrefix (slAt (k₁ + d) hk₂).chain i₂).map (fun p => η p.1 p.2)).sum := by
      intro d; induction d with
      | zero =>
        intro k₁ hk₁ _ i₁ hi₁ i₂ hi₂ hsame
        have heq_i : i₁ = i₂ := (List.Nodup.getElem_inj_iff (slAt k₁ hk₁).chain_nodup).mp hsame
        subst heq_i; rfl
      | succ d ih =>
        intro k₁ hk₁ hk₂ i₁ hi₁ i₂ hi₂ hsame
        let F := (slAt k₁ hk₁).chain[i₁]'hi₁
        have hact1 : F ∈ (slAt k₁ hk₁).active := ((slAt k₁ hk₁).mem_chain_iff F).mp (List.getElem_mem hi₁)
        have hact2 : F ∈ (slAt (k₁ + (d + 1)) hk₂).active :=
          ((slAt (k₁ + (d + 1)) hk₂).mem_chain_iff F).mp (by rw [show F = (slAt (k₁ + (d + 1)) hk₂).chain[i₂]'hi₂ from hsame]; exact List.getElem_mem hi₂)
        have hFer : F ∈ (facets P).erase F₀ := (Finset.mem_filter.mp hact1).1
        have hact_m : F ∈ (slAt (k₁ + d) (by omega)).active := hF_interval F hFer k₁ (k₁ + (d + 1)) (k₁ + d) hk₁ hk₂ (by omega) (by omega) (by omega) hact1 hact2
        obtain ⟨im, him, hcm⟩ := List.getElem_of_mem (((slAt (k₁ + d) (by omega)).mem_chain_iff F).mpr hact_m)
        exact (ih k₁ hk₁ (by omega) i₁ hi₁ im him hcm.symm).trans
          (hstep_adj (k₁ + d) (by omega) im him i₂ hi₂ (hcm.trans hsame))
    intro k₁ k₂ hk₁ hk₂ i₁ hi₁ i₂ hi₂ hsame
    by_cases h12 : k₁ ≤ k₂
    · rcases Nat.exists_eq_add_of_le h12 with ⟨d, rfl⟩
      exact hle_case d k₁ hk₁ hk₂ i₁ hi₁ i₂ hi₂ hsame
    · rcases Nat.exists_eq_add_of_le (show k₂ ≤ k₁ by omega) with ⟨d, rfl⟩
      exact (hle_case d k₂ hk₂ hk₁ i₂ hi₂ i₁ hi₁ hsame.symm).symm
  -- Find F_b2 ∈ (facets P).erase F₀ with L.b2 ∈ F_b2!
  have hFb2_ex : ∃ F_b2 ∈ (facets P).erase F₀, L.b2 ∈ F_b2 := by
    have h3 := vertex_in_three_facets P h0 (hF₀sub L.hb2)
    have hgt : 1 < ((facets P).filter (fun F => L.b2 ∈ F)).card := by omega
    obtain ⟨G₁, hG₁, G₂, hG₂, hne⟩ := Finset.one_lt_card.mp hgt
    by_cases h1 : G₁ = F₀
    · exact ⟨G₂, Finset.mem_erase.mpr ⟨fun e => hne (h1.trans e.symm), (Finset.mem_filter.mp hG₂).1⟩, (Finset.mem_filter.mp hG₂).2⟩
    · exact ⟨G₁, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hG₁).1⟩, (Finset.mem_filter.mp hG₁).2⟩
  obtain ⟨F_b2, hFb2_er, hb2_Fb2⟩ := hFb2_ex
  refine ⟨F_01, F_b2, path, hF01_er, hb0_F01, hb1_F01, hFb2_er, hb2_Fb2, by simp only [path, dite_true], ?_, ?_, ?_, ?_⟩
  · -- Every edge pair in path F is a valid internal edge with m p.2 < m p.1!
    intro F hF p hp
    dsimp only [path] at hp
    by_cases hF1 : F = F_01
    · rw [dif_pos hF1] at hp; simp at hp
    · rw [dif_neg hF1, dif_pos hF] at hp
      set k := Classical.choose (hF_has_slice F hF)
      set hk := Classical.choose (Classical.choose_spec (hF_has_slice F hF))
      set hact := Classical.choose_spec (Classical.choose_spec (hF_has_slice F hF))
      set hmem := ((slAt k hk).mem_chain_iff F).mpr hact
      set i := Classical.choose (List.getElem_of_mem hmem)
      have hi : i < (slAt k hk).chain.length := (Classical.choose_spec (List.getElem_of_mem hmem)).1
      obtain ⟨j, hj, _, hpj⟩ := listEdgePrefix_mem hi hp
      subst hpj
      let A := (slAt k hk).chain[j]'(Nat.lt_of_succ_lt hj)
      let B := (slAt k hk).chain[j + 1]'hj
      have hAer : A ∈ (facets P).erase F₀ := (Finset.mem_filter.mp (((slAt k hk).mem_chain_iff A).mp (List.getElem_mem _))).1
      have hBer : B ∈ (facets P).erase F₀ := (Finset.mem_filter.mp (((slAt k hk).mem_chain_iff B).mp (List.getElem_mem _))).1
      have hm_lt : L.sliceSlope lam B < L.sliceSlope lam A :=
        List.pairwise_iff_getElem.mp (slAt k hk).chain_sorted_gt j (j + 1) _ _ (Nat.lt_succ_self j)
      have hAB : A ≠ B := fun e => by rw [e] at hm_lt; exact lt_irrefl _ hm_lt
      have htie := ((slAt k hk).tie_iff_consecutive hAer hBer hm_lt).mpr ⟨j, hj, rfl, rfl⟩
      obtain ⟨u, huAB, w, hwAB, hut, htw⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj (midT k hk) _ _ _ hAer hBer hAB).mp htie
      have huw : u ≠ w := fun e => by rw [e] at hut; linarith
      have hpair := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hAer).2 (Finset.mem_erase.mp hBer).2 hAB huw huAB hwAB).1
      have hAsub := ((mem_facets_iff P A).mp (Finset.mem_erase.mp hAer).2).1
      exact ⟨hAer, hBer, hm_lt, u, hAsub (Finset.mem_inter.mp huAB).1, w, hAsub (Finset.mem_inter.mp hwAB).1, lt_trans hut htw, hpair⟩
  · -- Telescoping for g B - g A!
    intro g F hF
    dsimp only [path]
    by_cases hF1 : F = F_01
    · rw [dif_pos hF1, hF1]; simp
    · rw [dif_neg hF1, dif_pos hF]
      set k := Classical.choose (hF_has_slice F hF)
      set hk := Classical.choose (Classical.choose_spec (hF_has_slice F hF))
      set hact := Classical.choose_spec (Classical.choose_spec (hF_has_slice F hF))
      set hmem := ((slAt k hk).mem_chain_iff F).mpr hact
      set i := Classical.choose (List.getElem_of_mem hmem)
      have hspec := Classical.choose_spec (List.getElem_of_mem hmem)
      rw [listEdgePrefix_telescope g (slAt k hk).chain hspec.1, hspec.2, hchain0_eq (midT k hk) _ _ _]
  · -- Exactness Φ η G - Φ η F = η F G on every internal edge!
    intro η hcurl F hF G hG hmFG ⟨u, huV, w, hwV, huw, hpair⟩
    have hFG : F ≠ G := fun e => by rw [e] at hmFG; exact lt_irrefl _ hmFG
    -- Order u, w by sweepVal to pick a slice k strictly between them!
    obtain ⟨u', hu'V, w', hw'V, hu'w', hpair'⟩ :
        ∃ u' ∈ P.vertices, ∃ w' ∈ P.vertices, L.sweepVal lam u' < L.sweepVal lam w' ∧ F ∩ G = {u', w'} := by
      rcases lt_or_gt_of_ne (fun e => huw (hinj huV hwV e)) with hlt | hgt
      · exact ⟨u, huV, w, hwV, hlt, hpair⟩
      · exact ⟨w, hwV, u, huV, hgt, by rw [Finset.pair_comm]; exact hpair⟩
    obtain ⟨iu, hiu, hcu⟩ := List.getElem_of_mem ((hvs_mem u').mpr hu'V)
    obtain ⟨iw, hiw, hcw⟩ := List.getElem_of_mem ((hvs_mem w').mpr hw'V)
    have hiu_lt_iw : iu < iw := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [hcu] at hcw; rw [hcw] at hu'w'; exact lt_irrefl _ hu'w'
      · have := hvs_pw iw iu hiw hiu hgt; rw [hcu, hcw] at this; linarith
    have hk : iu + 1 < vs.length := by omega
    have hu'_lt : L.sweepVal lam u' < midT iu hk := ((hmid_spec iu hk).2.2.2.1 u' hu'V).mpr (by rw [hcu])
    have hw'_gt : midT iu hk < L.sweepVal lam w' := ((hmid_spec iu hk).2.2.2.2 w' hw'V).mpr (by
      rcases eq_or_lt_of_le (show iu + 1 ≤ iw by omega) with heq | hlt'
      · subst heq; rw [hcw]
      · exact le_of_lt (hcw ▸ hvs_pw (iu + 1) iw hk hiw hlt'))
    have htie := (L.sliceAt_tie_iff h0 hF₀ lam hinj (midT iu hk) (hmid_spec iu hk).1 (hmid_spec iu hk).2.1 (hmid_spec iu hk).2.2.1 hF hG hFG).mpr
      ⟨u', hpair' ▸ Finset.mem_insert_self u' {w'}, w', hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w'), hu'_lt, hw'_gt⟩
    obtain ⟨j, hj, hcF, hcG⟩ := ((slAt iu hk).tie_iff_consecutive hF hG hmFG).mp htie
    have hpath_eq_sl : ∀ (H : Finset Point3) (hH : H ∈ (facets P).erase F₀) (idx : ℕ) (hidx : idx < (slAt iu hk).chain.length),
        (slAt iu hk).chain[idx]'hidx = H →
        ((path H).map (fun p => η p.1 p.2)).sum = ((listEdgePrefix (slAt iu hk).chain idx).map (fun p => η p.1 p.2)).sum := by
      intro H hH idx hidx hcH
      dsimp only [path]
      by_cases hH1 : H = F_01
      · rw [dif_pos hH1]
        have hidx0 : idx = 0 := (List.Nodup.getElem_inj_iff (slAt iu hk).chain_nodup).mp
          (hcH.trans (hH1.trans (hchain0_eq (midT iu hk) (hmid_spec iu hk).1 (hmid_spec iu hk).2.1 (hmid_spec iu hk).2.2.1).symm))
        subst hidx0; simp [listEdgePrefix]
      · rw [dif_neg hH1, dif_pos hH]
        set kH := Classical.choose (hF_has_slice H hH)
        set hkH := Classical.choose (Classical.choose_spec (hF_has_slice H hH))
        set hactH := Classical.choose_spec (Classical.choose_spec (hF_has_slice H hH))
        set hmemH := ((slAt kH hkH).mem_chain_iff H).mpr hactH
        set iH := Classical.choose (List.getElem_of_mem hmemH)
        have hspecH := Classical.choose_spec (List.getElem_of_mem hmemH)
        exact hpath_eq_any η hcurl kH iu hkH hk iH hspecH.1 idx hidx (hspecH.2.trans hcH.symm)
    rw [hpath_eq_sl G hG (j + 1) hj hcG, hpath_eq_sl F hF j (Nat.lt_of_succ_lt hj) hcF,
        listEdgePrefix_succ (slAt iu hk).chain j hj, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, hcF, hcG]
    ring
  · -- Star connectivity at EVERY vertex v ∈ P.vertices!
    intro v hv g hg_edge F hF G hG hvF hvG
    obtain ⟨iv, hiv, hcv⟩ := List.getElem_of_mem ((hvs_mem v).mpr hv)
    by_cases h0v : iv = 0
    · -- v = vs[0] = L.b0: every upper facet containing v is in slAt 0!
      have hk0 : 0 + 1 < vs.length := by omega
      have hvb0 : v = vs[0]'(by omega) := by subst h0v; exact hcv.symm
      obtain ⟨iR0, kR, hkR_pos, hkR_le, hiffR, _, _⟩ := L.right_block_and_edges h0 hF₀ lam hinj hv (midT 0 hk0)
        (hmid_spec 0 hk0).1 (hmid_spec 0 hk0).2.1 (hmid_spec 0 hk0).2.2.1 (fun x hx => by
          rw [hvb0]; exact (hmid_spec 0 hk0).2.2.2.1 x hx)
      change iR0 + kR ≤ (slAt 0 hk0).chain.length at hkR_le
      change ∀ (j : ℕ) (hj : j < (slAt 0 hk0).chain.length), v ∈ (slAt 0 hk0).chain[j]'hj ↔ iR0 ≤ j ∧ j < iR0 + kR at hiffR
      have hpwR := List.pairwise_iff_getElem.mp (slAt 0 hk0).chain_sorted_gt
      have hto0 : ∀ H ∈ (facets P).erase F₀, v ∈ H → g H = g ((slAt 0 hk0).chain[iR0]'(by omega)) := by
        intro H hH hvH
        have hH3 := isFacet_card_ge_three ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2)
        have hHsub := ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2).1
        obtain ⟨w, hwH, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < H.card) v
        have hmin0 : ∀ x ∈ P.vertices, L.sweepVal lam v ≤ L.sweepVal lam x := fun x hx => by
          obtain ⟨jx, hjx, hcx⟩ := List.getElem_of_mem ((hvs_mem x).mpr hx)
          rcases Nat.eq_zero_or_pos jx with rfl | hpos
          · rw [← hcx, ← hvb0]
          · rw [hvb0, ← hcx]; exact le_of_lt (hvs_pw 0 jx (by omega) hjx hpos)
        have hvw : L.sweepVal lam v < L.sweepVal lam w :=
          lt_of_le_of_ne (hmin0 w (hHsub hwH)) (fun e => hwv (hinj hv (hHsub hwH) e).symm)
        have hHact : H ∈ (slAt 0 hk0).active := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ H).mpr ⟨hH,
          ⟨v, hvH, ((hmid_spec 0 hk0).2.2.2.1 v hv).mpr (by rw [← hvb0])⟩,
          ⟨w, hwH, lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr hvw (((hmid_spec 0 hk0).2.2.2.1 w (hHsub hwH)).mp h |> fun hle => by rwa [← hvb0] at hle)))
            ((hmid_spec 0 hk0).2.2.1 w (hHsub hwH)).symm⟩⟩
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (((slAt 0 hk0).mem_chain_iff H).mpr hHact)
        have hj_blk := (hiffR j hj).mp (hcj.symm ▸ hvH)
        have hstep : ∀ (d : ℕ) (hd : iR0 + d < iR0 + kR), g ((slAt 0 hk0).chain[iR0 + d]'(by omega)) = g ((slAt 0 hk0).chain[iR0]'(by omega)) := by
          intro d; induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hlt : iR0 + d + 1 < (slAt 0 hk0).chain.length := by omega
            let A := (slAt 0 hk0).chain[iR0 + d]'(Nat.lt_of_succ_lt hlt)
            let B := (slAt 0 hk0).chain[iR0 + d + 1]'hlt
            have hAer := (Finset.mem_filter.mp (((slAt 0 hk0).mem_chain_iff A).mp (List.getElem_mem _))).1
            have hBer := (Finset.mem_filter.mp (((slAt 0 hk0).mem_chain_iff B).mp (List.getElem_mem _))).1
            have hm_lt : (slAt 0 hk0).m B < (slAt 0 hk0).m A := hpwR (iR0 + d) (iR0 + d + 1) _ _ (Nat.lt_succ_self _)
            have hAB : A ≠ B := fun e => by rw [e] at hm_lt; exact lt_irrefl _ hm_lt
            have htie := ((slAt 0 hk0).tie_iff_consecutive hAer hBer hm_lt).mpr ⟨iR0 + d, hlt, rfl, rfl⟩
            obtain ⟨_, _, w', hw'AB, _, htw'⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj (midT 0 hk0) _ _ _ hAer hBer hAB).mp htie
            have hvA : v ∈ A := (hiffR (iR0 + d) _).mpr ⟨by omega, by omega⟩
            have hvB : v ∈ B := (hiffR (iR0 + d + 1) _).mpr ⟨by omega, by omega⟩
            have hvw' : w' ≠ v := fun e => by
              rw [e] at htw'; have := ((hmid_spec 0 hk0).2.2.2.1 v hv).mpr (by rw [← hvb0]); linarith
            have hp := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hAer).2 (Finset.mem_erase.mp hBer).2 hAB hvw' hw'AB (Finset.mem_inter.mpr ⟨hvA, hvB⟩)).1
            have heq := hg_edge A hAer B hBer hAB ⟨w', ((mem_facets_iff P A).mp (Finset.mem_erase.mp hAer).2).1 (Finset.mem_inter.mp hw'AB).1, hvw', hp⟩
            exact heq.symm.trans (ih (by omega))
        have hstep_j := hstep (j - iR0) (by omega)
        have hidx_eq : iR0 + (j - iR0) = j := by omega
        have hce : (slAt 0 hk0).chain[iR0 + (j - iR0)]'(by omega) = H := by simp only [hidx_eq]; exact hcj
        rw [← hce]; exact hstep_j
      exact (hto0 F hF hvF).trans (hto0 G hG hvG).symm
    · by_cases hlastv : iv + 1 = vs.length
      · -- v = vs[last] = L.b1: every upper facet containing v is in slAt (last - 1)!
        have hkl : vs.length - 2 + 1 < vs.length := by omega
        have hvb1 : v = vs[vs.length - 2 + 1]'hkl := by convert hcv.symm using 2; omega
        obtain ⟨iL0, kL, hkL_pos, hkL_le, hiffL, _, _⟩ := L.left_block_and_edges h0 hF₀ lam hinj hv (midT (vs.length - 2) hkl)
          (hmid_spec _ hkl).1 (hmid_spec _ hkl).2.1 (hmid_spec _ hkl).2.2.1 (fun x hx => by
            rw [hvb1]; exact (hmid_spec _ hkl).2.2.2.2 x hx)
        change iL0 + kL ≤ (slAt (vs.length - 2) hkl).chain.length at hkL_le
        change ∀ (j : ℕ) (hj : j < (slAt (vs.length - 2) hkl).chain.length), v ∈ (slAt (vs.length - 2) hkl).chain[j]'hj ↔ iL0 ≤ j ∧ j < iL0 + kL at hiffL
        have hpwL := List.pairwise_iff_getElem.mp (slAt (vs.length - 2) hkl).chain_sorted_gt
        have hto0 : ∀ H ∈ (facets P).erase F₀, v ∈ H → g H = g ((slAt (vs.length - 2) hkl).chain[iL0]'(by omega)) := by
          intro H hH hvH
          have hH3 := isFacet_card_ge_three ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2)
          have hHsub := ((mem_facets_iff P H).mp (Finset.mem_erase.mp hH).2).1
          obtain ⟨u, huH, huv⟩ := Finset.exists_mem_ne (by omega : 1 < H.card) v
          have hmax1 : ∀ x ∈ P.vertices, L.sweepVal lam x ≤ L.sweepVal lam v := fun x hx => by
            obtain ⟨jx, hjx, hcx⟩ := List.getElem_of_mem ((hvs_mem x).mpr hx)
            rcases eq_or_lt_of_le (show jx ≤ vs.length - 2 + 1 by omega) with heq | hlt'
            · rw [hvb1, ← hcx]; subst heq; rfl
            · rw [hvb1, ← hcx]; exact le_of_lt (hvs_pw jx (vs.length - 2 + 1) hjx hkl hlt')
          have huv_lt : L.sweepVal lam u < L.sweepVal lam v :=
            lt_of_le_of_ne (hmax1 u (hHsub huH)) (fun e => huv (hinj (hHsub huH) hv e))
          have hHact : H ∈ (slAt (vs.length - 2) hkl).active := (L.mem_sliceAt_active_iff _ _ _ _ _ _ _ _ H).mpr ⟨hH,
            ⟨u, huH, lt_of_le_of_ne (not_lt.mp (fun h => not_le.mpr huv_lt (((hmid_spec _ hkl).2.2.2.2 u (hHsub huH)).mp h |> fun hge => by rwa [← hvb1] at hge)))
              ((hmid_spec _ hkl).2.2.1 u (hHsub huH))⟩,
            ⟨v, hvH, ((hmid_spec _ hkl).2.2.2.2 v hv).mpr (by rw [← hvb1])⟩⟩
          obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (((slAt (vs.length - 2) hkl).mem_chain_iff H).mpr hHact)
          have hj_blk := (hiffL j hj).mp (hcj.symm ▸ hvH)
          have hstep : ∀ (d : ℕ) (hd : iL0 + d < iL0 + kL), g ((slAt (vs.length - 2) hkl).chain[iL0 + d]'(by omega)) = g ((slAt (vs.length - 2) hkl).chain[iL0]'(by omega)) := by
            intro d; induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have hlt : iL0 + d + 1 < (slAt (vs.length - 2) hkl).chain.length := by omega
              let A := (slAt (vs.length - 2) hkl).chain[iL0 + d]'(Nat.lt_of_succ_lt hlt)
              let B := (slAt (vs.length - 2) hkl).chain[iL0 + d + 1]'hlt
              have hAer := (Finset.mem_filter.mp (((slAt (vs.length - 2) hkl).mem_chain_iff A).mp (List.getElem_mem _))).1
              have hBer := (Finset.mem_filter.mp (((slAt (vs.length - 2) hkl).mem_chain_iff B).mp (List.getElem_mem _))).1
              have hm_lt : (slAt (vs.length - 2) hkl).m B < (slAt (vs.length - 2) hkl).m A := hpwL (iL0 + d) (iL0 + d + 1) _ _ (Nat.lt_succ_self _)
              have hAB : A ≠ B := fun e => by rw [e] at hm_lt; exact lt_irrefl _ hm_lt
              have htie := ((slAt (vs.length - 2) hkl).tie_iff_consecutive hAer hBer hm_lt).mpr ⟨iL0 + d, hlt, rfl, rfl⟩
              obtain ⟨u', hu'AB, _, _, hu't, _⟩ := (L.sliceAt_tie_iff h0 hF₀ lam hinj (midT (vs.length - 2) hkl) _ _ _ hAer hBer hAB).mp htie
              have hvA : v ∈ A := (hiffL (iL0 + d) _).mpr ⟨by omega, by omega⟩
              have hvB : v ∈ B := (hiffL (iL0 + d + 1) _).mpr ⟨by omega, by omega⟩
              have huv' : u' ≠ v := fun e => by
                rw [e] at hu't; have := ((hmid_spec _ hkl).2.2.2.2 v hv).mpr (by rw [← hvb1]); linarith
              have hp := (facet_inter_eq_pair_of_mem P h0 (Finset.mem_erase.mp hAer).2 (Finset.mem_erase.mp hBer).2 hAB huv' hu'AB (Finset.mem_inter.mpr ⟨hvA, hvB⟩)).1
              have heq := hg_edge A hAer B hBer hAB ⟨u', ((mem_facets_iff P A).mp (Finset.mem_erase.mp hAer).2).1 (Finset.mem_inter.mp hu'AB).1, huv', hp⟩
              exact heq.symm.trans (ih (by omega))
          have hstep_j := hstep (j - iL0) (by omega)
          have hidx_eq : iL0 + (j - iL0) = j := by omega
          have hce : (slAt (vs.length - 2) hkl).chain[iL0 + (j - iL0)]'(by omega) = H := by simp only [hidx_eq]; exact hcj
          rw [← hce]; exact hstep_j
        exact (hto0 F hF hvF).trans (hto0 G hG hvG).symm
      · -- Intermediate vertex vs[iv] (1 ≤ iv ≤ vs.length - 2): apply adjacent_chains_step Part 2!
        have hk2 : (iv - 1) + 2 < vs.length := by omega
        have hv_eq : v = vs[(iv - 1) + 1]'(by omega) := by convert hcv.symm using 2; omega
        exact L.adjacent_chains_star h0 hF₀ lam hinj hv (hv_eq ▸ hmid_v_case (iv - 1) hk2)
          (midT (iv - 1) (by omega)) (hmid_spec _ _).1 (hmid_spec _ _).2.1 (hmid_spec _ _).2.2.1
          (fun x hx => by rw [hv_eq]; exact (hmid_spec (iv - 1) (by omega)).2.2.2.2 x hx)
          (midT ((iv - 1) + 1) hk2) (hmid_spec _ _).1 (hmid_spec _ _).2.1 (hmid_spec _ _).2.2.1
          (fun x hx => by rw [hv_eq]; exact (hmid_spec ((iv - 1) + 1) hk2).2.2.2.1 x hx)
          g hg_edge hF hG hvF hvG

/- ============================================================================
   SECTION 5: Tutte Laplacian, Rational Maxwell–Cremona Lift & Final Assembly
   ============================================================================ -/

private lemma isRat_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : ∀ i j, IsRat (M i j)) : IsRat M.det := by
  rw [Matrix.det_apply']
  refine isRat_sum Finset.univ fun σ _ => ?_
  refine isRat_mul ⟨((Equiv.Perm.sign σ : ℤ) : ℚ), by simp⟩ ?_
  exact isRat_prod Finset.univ fun i _ => hM (σ i) i

private lemma isRat_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : ∀ i j, IsRat (M i j)) (i j : ι) : IsRat (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine isRat_matrix_det _ fun k l => ?_
  by_cases hkj : k = j
  · subst hkj
    rw [Matrix.updateRow_self]
    by_cases hli : l = i
    · subst hli; simp only [Pi.single_eq_same]; exact isRat_one
    · simp only [Pi.single_eq_of_ne hli]; exact isRat_zero
  · rw [Matrix.updateRow_ne hkj]; exact hM k l

private lemma continuous_matrix_det {α ι : Type*} [TopologicalSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℝ) (hM : ∀ i j, Continuous (fun a => M a i j)) :
    Continuous (fun a => (M a).det) := by
  have heq : (fun a => (M a).det) =
      fun a => ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M a (σ i) i) := by
    ext a; exact Matrix.det_apply' (M a)
  rw [heq]
  exact continuous_finsetSum Finset.univ fun σ _ =>
    continuous_const.mul (continuous_finsetProd Finset.univ fun i _ => hM (σ i) i)

private lemma continuous_matrix_adjugate {α ι : Type*} [TopologicalSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℝ) (hM : ∀ i j, Continuous (fun a => M a i j)) (i j : ι) :
    Continuous (fun a => (M a).adjugate i j) := by
  have heq : (fun a => (M a).adjugate i j) =
      fun a => ((M a).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext a; exact Matrix.adjugate_apply (M a) i j
  rw [heq]
  refine continuous_matrix_det _ fun k l => ?_
  by_cases hkj : k = j
  · subst hkj
    have hconst : (fun a => (M a).updateRow k (Pi.single i (1 : ℝ)) k l) =
        fun (_ : α) => (Pi.single i (1 : ℝ) : ι → ℝ) l := by
      ext a; rw [Matrix.updateRow_self]
    rw [hconst]; exact continuous_const
  · have hne : (fun a => (M a).updateRow j (Pi.single i (1 : ℝ)) k l) = fun a => M a k l := by
      ext a; rw [Matrix.updateRow_ne hkj]
    rw [hne]; exact hM k l

private lemma sum_Ico_chain_telescope {α : Type*} (g : α → ℝ) (ch : List α)
    {a b : ℕ} (hab : a ≤ b) (hb : b < ch.length) :
    (∑ j ∈ Finset.Ico a b, if hj : j + 1 < ch.length then g (ch[j + 1]'hj) - g (ch[j]'(Nat.lt_of_succ_lt hj)) else 0) =
      g (ch[b]'hb) - g (ch[a]'(Nat.lt_of_le_of_lt hab hb)) := by
  rcases Nat.exists_eq_add_of_le hab with ⟨d, rfl⟩
  revert hb
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hb
    have h1 : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + d ∉ Finset.Ico a (a + d) := by simp
    rw [h1, Finset.sum_insert hnot, ih (by omega) (by omega), dif_pos (by omega)]
    have hidx : a + d + 1 = a + (d + 1) := by omega
    simp only [hidx]; ring

/-- Every internal edge `{u, w}` of a Schlegel lift lies in a unique ordered pair of upper facets
    `(F, G)` with strictly decreasing slice slope `L.sliceSlope lam G < L.sliceSlope lam F`. -/
private lemma SchlegelLift.internal_edge_unique_pair {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (_hF₀ : F₀ ∈ facets P) (L : SchlegelLift P F₀) (lam : ℝ)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3))
    {u w : Point3} (hu : u ∈ P.vertices) (hw : w ∈ P.vertices) (huw : u ≠ w)
    {F G : Finset Point3} (hF : F ∈ (facets P).erase F₀) (hG : G ∈ (facets P).erase F₀)
    (hFG : F ≠ G) (hpair : F ∩ G = {u, w}) :
    L.sliceSlope lam F ≠ L.sliceSlope lam G ∧
    (∃! FG : Finset Point3 × Finset Point3,
      FG.1 ∈ (facets P).erase F₀ ∧ FG.2 ∈ (facets P).erase F₀ ∧
      L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧ FG.1 ∩ FG.2 = {u, w}) := by
  have huFG : u ∈ F ∩ G := hpair ▸ Finset.mem_insert_self u {w}
  have hwFG : w ∈ F ∩ G := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have huF := (Finset.mem_inter.mp huFG).1; have huG := (Finset.mem_inter.mp huFG).2
  have hwF := (Finset.mem_inter.mp hwFG).1; have hwG := (Finset.mem_inter.mp hwFG).2
  have hneq_m : L.sliceSlope lam F ≠ L.sliceSlope lam G := by
    intro hm_eq
    have heq_u : (L.aF G - L.aF F) * (L.proj u).1 + (L.bF G - L.bF F) * (L.proj u).2 + (L.cF G - L.cF F) = 0 := by
      have h1 := (L.hup_eq F hF u hu).mpr huF
      have h2 := (L.hup_eq G hG u hu).mpr huG
      dsimp [SchlegelLift.proj]; linarith
    have heq_w : (L.aF G - L.aF F) * (L.proj w).1 + (L.bF G - L.bF F) * (L.proj w).2 + (L.cF G - L.cF F) = 0 := by
      have h1 := (L.hup_eq F hF w hw).mpr hwF
      have h2 := (L.hup_eq G hG w hw).mpr hwG
      dsimp [SchlegelLift.proj]; linarith
    have hdm : L.bF G - L.bF F = lam * (L.aF G - L.aF F) := by
      dsimp [SchlegelLift.sliceSlope] at hm_eq; linarith
    have hds : L.sweepVal lam w - L.sweepVal lam u ≠ 0 :=
      sub_ne_zero.mpr (fun e => huw (hinj hw hu e).symm)
    have hda_ds : (L.aF G - L.aF F) * (L.sweepVal lam w - L.sweepVal lam u) = 0 := by
      dsimp [SchlegelLift.sweepVal]; linear_combination (heq_w - heq_u) - ((L.proj w).2 - (L.proj u).2) * hdm
    have hda : L.aF G = L.aF F := sub_eq_zero.mp ((mul_eq_zero.mp hda_ds).resolve_right hds)
    have hdb : L.bF G = L.bF F := by rw [hda, sub_self, mul_zero] at hdm; linarith
    have hdc : L.cF G = L.cF F := by rw [hda, hdb] at heq_u; linarith
    apply hFG; ext x
    by_cases hxV : x ∈ P.vertices
    · rw [← L.hup_eq F hF x hxV, ← L.hup_eq G hG x hxV, hda, hdb, hdc]
    · exact iff_of_false (fun h => hxV (((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1 h))
        (fun h => hxV (((mem_facets_iff P G).mp (Finset.mem_erase.mp hG).2).1 h))
  refine ⟨hneq_m, ?_⟩
  have huniq : ∀ F' G' : Finset Point3,
      F' ∈ (facets P).erase F₀ → G' ∈ (facets P).erase F₀ →
      L.sliceSlope lam G' < L.sliceSlope lam F' → F' ∩ G' = {u, w} →
      (F' = F ∧ G' = G) ∨ (F' = G ∧ G' = F) := by
    intro F' G' hF' hG' hm' hpair'
    have huF' := (Finset.mem_inter.mp (hpair' ▸ Finset.mem_insert_self u {w})).1
    have huG' := (Finset.mem_inter.mp (hpair' ▸ Finset.mem_insert_self u {w})).2
    have hwF' := (Finset.mem_inter.mp (hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
    have hwG' := (Finset.mem_inter.mp (hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
    have h1 := edge_unique_two_facets P h0 huw (Finset.mem_erase.mp hF).2 (Finset.mem_erase.mp hG).2
      (Finset.mem_erase.mp hF').2 hFG huF hwF huG hwG huF' hwF'
    have h2 := edge_unique_two_facets P h0 huw (Finset.mem_erase.mp hF).2 (Finset.mem_erase.mp hG).2
      (Finset.mem_erase.mp hG').2 hFG huF hwF huG hwG huG' hwG'
    have hne' : F' ≠ G' := fun e => by rw [e] at hm'; exact lt_irrefl _ hm'
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne' rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne' rfl).elim
  rcases lt_or_gt_of_ne hneq_m with hlt | hgt
  · refine ⟨(G, F), ⟨hG, hF, hlt, by rw [Finset.inter_comm]; exact hpair⟩, ?_⟩
    rintro ⟨F', G'⟩ ⟨hF', hG', hm', hpair'⟩
    rcases huniq F' G' hF' hG' hm' hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rfl
  · refine ⟨(F, G), ⟨hF, hG, hgt, hpair⟩, ?_⟩
    rintro ⟨F', G'⟩ ⟨hF', hG', hm', hpair'⟩
    rcases huniq F' G' hF' hG' hm' hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · linarith

/-- Maxwell–Cremona positive equilibrium stress on internal edges of a triangular-base Schlegel lift,
    together with exact slope-jump formulas, 2D force balance at every internal vertex, and
    ascending sweep-value internal-edge connectivity to the base triangle `F₀`. -/
private lemma SchlegelLift.stress_equilibrium {P : ConvexPolyhedron} {F₀ : Finset Point3}
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    (hF₀ : F₀ ∈ facets P) (hF₀_tri : F₀.card = 3) (L : SchlegelLift P F₀)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hinj : Set.InjOn (L.sweepVal lam) (P.vertices : Set Point3)) :
    ∃ ω : Point3 → Point3 → ℝ,
      (∀ x y, ω x y = ω y x) ∧
      (∀ x y, 0 ≤ ω x y) ∧
      (∀ x y, 0 < ω x y ↔
        x ∈ P.vertices ∧ y ∈ P.vertices ∧ x ≠ y ∧
        ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {x, y}) ∧
      (∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀,
        L.sliceSlope lam G < L.sliceSlope lam F →
        ∀ u ∈ P.vertices, ∀ w ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam w →
        F ∩ G = {u, w} →
          L.aF G - L.aF F = ω u w * ((L.proj w).2 - (L.proj u).2) ∧
          L.bF G - L.bF F = -(ω u w * ((L.proj w).1 - (L.proj u).1)) ∧
          L.cF G - L.cF F = -((L.aF G - L.aF F) * (L.proj u).1 + (L.bF G - L.bF F) * (L.proj u).2)) ∧
      (∀ v ∈ P.vertices, v ∉ F₀ →
        (∑ u ∈ P.vertices, ω v u * ((L.proj u).1 - (L.proj v).1)) = 0 ∧
        (∑ u ∈ P.vertices, ω v u * ((L.proj u).2 - (L.proj v).2)) = 0) ∧
      (∀ v ∈ P.vertices, v ∉ F₀ →
        ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ 0 < ω v w) := by
  let isIntEdge (x y : Point3) : Prop :=
    x ∈ P.vertices ∧ y ∈ P.vertices ∧ x ≠ y ∧
    ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {x, y}
  have hisInt_symm : ∀ x y, isIntEdge x y ↔ isIntEdge y x := fun x y => by
    constructor <;> rintro ⟨hx, hy, hne, F, hF, G, hG, hFG, hp⟩ <;>
      exact ⟨hy, hx, hne.symm, F, hF, G, hG, hFG, by rw [Finset.pair_comm]; exact hp⟩
  have hpair_uniq : ∀ x y, isIntEdge x y →
      ∃! FG : Finset Point3 × Finset Point3,
        FG.1 ∈ (facets P).erase F₀ ∧ FG.2 ∈ (facets P).erase F₀ ∧
        L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧ FG.1 ∩ FG.2 = {x, y} := by
    intro x y ⟨hx, hy, hne, F, hF, G, hG, hFG, hp⟩
    exact (L.internal_edge_unique_pair h0 hF₀ lam hinj hx hy hne hF hG hFG hp).2
  let ω (x y : Point3) : ℝ :=
    if h : isIntEdge x y then
      let FG := Classical.choose (hpair_uniq x y h).exists
      (L.sliceSlope lam FG.1 - L.sliceSlope lam FG.2) / |L.sweepVal lam y - L.sweepVal lam x|
    else 0
  have hω_eval : ∀ {x y : Point3} {F G : Finset Point3},
      x ∈ P.vertices → y ∈ P.vertices → x ≠ y →
      F ∈ (facets P).erase F₀ → G ∈ (facets P).erase F₀ →
      L.sliceSlope lam G < L.sliceSlope lam F → F ∩ G = {x, y} →
      ω x y = (L.sliceSlope lam F - L.sliceSlope lam G) / |L.sweepVal lam y - L.sweepVal lam x| := by
    intro x y F G hx hy hne hF hG hm hp
    have hFG : F ≠ G := fun e => by rw [e] at hm; exact lt_irrefl _ hm
    have he : isIntEdge x y := ⟨hx, hy, hne, F, hF, G, hG, hFG, hp⟩
    dsimp only [ω]; rw [dif_pos he]
    have hspec := Classical.choose_spec (hpair_uniq x y he).exists
    have heq : Classical.choose (hpair_uniq x y he).exists = (F, G) :=
      (hpair_uniq x y he).unique hspec ⟨hF, hG, hm, hp⟩
    rw [heq]
  have hω_symm : ∀ x y, ω x y = ω y x := by
    intro x y
    by_cases h : isIntEdge x y
    · obtain ⟨FG, hFG_spec⟩ := (hpair_uniq x y h).exists
      have h' : isIntEdge y x := (hisInt_symm x y).mp h
      rw [hω_eval h.1 h.2.1 h.2.2.1 hFG_spec.1 hFG_spec.2.1 hFG_spec.2.2.1 hFG_spec.2.2.2,
          hω_eval h.2.1 h.1 h.2.2.1.symm hFG_spec.1 hFG_spec.2.1 hFG_spec.2.2.1 (by rw [Finset.pair_comm]; exact hFG_spec.2.2.2),
          abs_sub_comm]
    · have h' : ¬ isIntEdge y x := fun h' => h ((hisInt_symm x y).mpr h')
      dsimp only [ω]; rw [dif_neg h, dif_neg h']
  have hω_pos_iff : ∀ x y, 0 < ω x y ↔ isIntEdge x y := by
    intro x y
    by_cases h : isIntEdge x y
    · refine iff_of_true ?_ h
      dsimp only [ω]; rw [dif_pos h]
      have hspec := Classical.choose_spec (hpair_uniq x y h).exists
      have hnum : 0 < L.sliceSlope lam (Classical.choose (hpair_uniq x y h).exists).1 -
          L.sliceSlope lam (Classical.choose (hpair_uniq x y h).exists).2 := sub_pos.mpr hspec.2.2.1
      have hden : 0 < |L.sweepVal lam y - L.sweepVal lam x| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun e => h.2.2.1 (hinj h.2.1 h.1 e).symm))
      exact div_pos hnum hden
    · refine iff_of_false ?_ h
      dsimp only [ω]; rw [dif_neg h]; exact lt_irrefl 0
  have hω_nonneg : ∀ x y, 0 ≤ ω x y := fun x y => by
    by_cases h : isIntEdge x y
    · exact le_of_lt ((hω_pos_iff x y).mpr h)
    · dsimp only [ω]; rw [dif_neg h]
  have hjump : ∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀,
      L.sliceSlope lam G < L.sliceSlope lam F →
      ∀ u ∈ P.vertices, ∀ w ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam w →
      F ∩ G = {u, w} →
        L.aF G - L.aF F = ω u w * ((L.proj w).2 - (L.proj u).2) ∧
        L.bF G - L.bF F = -(ω u w * ((L.proj w).1 - (L.proj u).1)) ∧
        L.cF G - L.cF F = -((L.aF G - L.aF F) * (L.proj u).1 + (L.bF G - L.bF F) * (L.proj u).2) := by
    intro F hF G hG hm u hu w hw huw hp
    have hne : u ≠ w := fun e => by rw [e] at huw; exact lt_irrefl _ huw
    have hω_uw : ω u w = (L.sliceSlope lam F - L.sliceSlope lam G) / (L.sweepVal lam w - L.sweepVal lam u) := by
      rw [hω_eval hu hw hne hF hG hm hp, abs_of_pos (sub_pos.mpr huw)]
    have huF := (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_self u {w})).1
    have huG := (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_self u {w})).2
    have hwF := (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
    have hwG := (Finset.mem_inter.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
    have heq_u : (L.aF G - L.aF F) * (L.proj u).1 + (L.bF G - L.bF F) * (L.proj u).2 + (L.cF G - L.cF F) = 0 := by
      have h1 := (L.hup_eq F hF u hu).mpr huF
      have h2 := (L.hup_eq G hG u hu).mpr huG
      dsimp [SchlegelLift.proj]; linarith
    have heq_w : (L.aF G - L.aF F) * (L.proj w).1 + (L.bF G - L.bF F) * (L.proj w).2 + (L.cF G - L.cF F) = 0 := by
      have h1 := (L.hup_eq F hF w hw).mpr hwF
      have h2 := (L.hup_eq G hG w hw).mpr hwG
      dsimp [SchlegelLift.proj]; linarith
    have hds_ne : L.sweepVal lam w - L.sweepVal lam u ≠ 0 := ne_of_gt (sub_pos.mpr huw)
    have hda : L.aF G - L.aF F = ω u w * ((L.proj w).2 - (L.proj u).2) := by
      rw [hω_uw, div_mul_eq_mul_div, eq_div_iff hds_ne]
      dsimp [SchlegelLift.sweepVal, SchlegelLift.sliceSlope]
      linear_combination heq_w - heq_u
    have hdb : L.bF G - L.bF F = -(ω u w * ((L.proj w).1 - (L.proj u).1)) := by
      rw [hω_uw, div_mul_eq_mul_div, ← neg_div, eq_div_iff hds_ne]
      dsimp [SchlegelLift.sweepVal, SchlegelLift.sliceSlope]
      linear_combination lam * (heq_w - heq_u)
    exact ⟨hda, hdb, by linarith⟩
  -- For every internal vertex v ∈ P.vertices \ F₀, build adjacent slices tL < s v < tR!
  obtain ⟨_, hs0, _, hs1, hs_bounds, _, _, _, _, _, _⟩ :=
    L.tri_base_properties h0 hF₀ hF₀_tri hlam0 hlam1 hinj
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  have hequil_and_conn : ∀ v ∈ P.vertices, v ∉ F₀ →
      ((∑ u ∈ P.vertices, ω v u * ((L.proj u).1 - (L.proj v).1)) = 0 ∧
       (∑ u ∈ P.vertices, ω v u * ((L.proj u).2 - (L.proj v).2)) = 0) ∧
      (∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ 0 < ω v w) := by
    intro v hv hvF0
    have hvb0 : v ≠ L.b0 := fun e => hvF0 (e ▸ L.hb0)
    have hvb1 : v ≠ L.b1 := fun e => hvF0 (e ▸ L.hb1)
    have hs_pos : 0 < L.sweepVal lam v :=
      lt_of_le_of_ne (hs_bounds v hv).1 (fun e => hvb0 (hinj (hF₀sub L.hb0) hv (hs0.trans e)).symm)
    have hs_lt1 : L.sweepVal lam v < 1 :=
      lt_of_le_of_ne (hs_bounds v hv).2 (fun e => hvb1 (hinj hv (hF₀sub L.hb1) (e.trans hs1.symm)))
    let VL := P.vertices.filter (fun u => L.sweepVal lam u < L.sweepVal lam v)
    let VR := P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w)
    have hVL_ne : VL.Nonempty := ⟨L.b0, Finset.mem_filter.mpr ⟨hF₀sub L.hb0, by linarith⟩⟩
    have hVR_ne : VR.Nonempty := ⟨L.b1, Finset.mem_filter.mpr ⟨hF₀sub L.hb1, by linarith⟩⟩
    obtain ⟨u_prev, hu_prev_mem, hu_prev_max⟩ := VL.exists_max_image (L.sweepVal lam) hVL_ne
    obtain ⟨w_next, hw_next_mem, hw_next_min⟩ := VR.exists_min_image (L.sweepVal lam) hVR_ne
    have hu_prev_V : u_prev ∈ P.vertices := (Finset.mem_filter.mp hu_prev_mem).1
    have hu_prev_lt : L.sweepVal lam u_prev < L.sweepVal lam v := (Finset.mem_filter.mp hu_prev_mem).2
    have hw_next_V : w_next ∈ P.vertices := (Finset.mem_filter.mp hw_next_mem).1
    have hw_next_gt : L.sweepVal lam v < L.sweepVal lam w_next := (Finset.mem_filter.mp hw_next_mem).2
    let tL := (L.sweepVal lam u_prev + L.sweepVal lam v) / 2
    let tR := (L.sweepVal lam v + L.sweepVal lam w_next) / 2
    have hLL : ∃ x ∈ P.vertices, L.sweepVal lam x < tL := ⟨u_prev, hu_prev_V, by dsimp [tL]; linarith⟩
    have hRL : ∃ y ∈ P.vertices, tL < L.sweepVal lam y := ⟨v, hv, by dsimp [tL]; linarith⟩
    have hnvL : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tL := fun x hx e => by
      by_cases hlt : L.sweepVal lam x < L.sweepVal lam v
      · have := hu_prev_max x (Finset.mem_filter.mpr ⟨hx, hlt⟩); dsimp [tL] at e; linarith
      · push Not at hlt; dsimp [tL] at e; linarith
    have hjustL : ∀ x ∈ P.vertices, tL < L.sweepVal lam x ↔ L.sweepVal lam v ≤ L.sweepVal lam x := fun x hx => by
      constructor
      · intro h; by_contra hlt; push Not at hlt
        have := hu_prev_max x (Finset.mem_filter.mpr ⟨hx, hlt⟩); dsimp [tL] at h; linarith
      · intro h; dsimp [tL]; linarith
    have hLR : ∃ x ∈ P.vertices, L.sweepVal lam x < tR := ⟨v, hv, by dsimp [tR]; linarith⟩
    have hRR : ∃ y ∈ P.vertices, tR < L.sweepVal lam y := ⟨w_next, hw_next_V, by dsimp [tR]; linarith⟩
    have hnvR : ∀ x ∈ P.vertices, L.sweepVal lam x ≠ tR := fun x hx e => by
      by_cases hgt : L.sweepVal lam v < L.sweepVal lam x
      · have := hw_next_min x (Finset.mem_filter.mpr ⟨hx, hgt⟩); dsimp [tR] at e; linarith
      · push Not at hgt; dsimp [tR] at e; linarith
    have hjustR : ∀ x ∈ P.vertices, L.sweepVal lam x < tR ↔ L.sweepVal lam x ≤ L.sweepVal lam v := fun x hx => by
      constructor
      · intro h; by_contra hgt; push Not at hgt
        have := hw_next_min x (Finset.mem_filter.mpr ⟨hx, hgt⟩); dsimp [tR] at h; linarith
      · intro h; dsimp [tR]; linarith
    obtain ⟨iL0, kL, hkL_pos, hkL_le, hiffL, _, _⟩ :=
      L.left_block_and_edges h0 hF₀ lam hinj hv tL hLL hRL hnvL hjustL
    obtain ⟨iR0, kR, hkR_pos, hkR_le, hiffR, hcard_R, hER_card⟩ :=
      L.right_block_and_edges h0 hF₀ lam hinj hv tR hLR hRR hnvR hjustR
    obtain ⟨F_bot, hFb_iL, hFb_iR, _, _, htail⟩ :=
      L.adjacent_chains_structure h0 hF₀ lam hinj hv (Or.inl hvF0)
        tL hLL hRL hnvL hjustL tR hLR hRR hnvR hjustR
        hkL_pos hkL_le hiffL hkR_pos hkR_le hiffR
    rcases htail with ⟨habs, _, _⟩ | ⟨_, F_top, hFt_iL, hFt_iR, _, _⟩
    · exact (hvF0 habs).elim
    -- 1. Ascending connectivity: passing_facets_internal gives 2 distinct facets in slR.active containing v, so 2 ≤ kR!
    have hconn : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ 0 < ω v w := by
      obtain ⟨Fb', Ft', hFb'er, hFt'er, hne', _, hFp_eq, _, _⟩ :=
        L.passing_facets_internal h0 hF₀ lam hinj hv hvF0
      have hact_R := L.mem_sliceAt_active_iff h0 hF₀ lam hinj tR hLR hRR hnvR
      have hFb'_mem : Fb' ∈ ((facets P).erase F₀).filter (fun F =>
          v ∈ F ∧ (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) ∧
            (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z)) := by
        rw [hFp_eq]; exact Finset.mem_insert_self Fb' {Ft'}
      have hFt'_mem : Ft' ∈ ((facets P).erase F₀).filter (fun F =>
          v ∈ F ∧ (∃ x ∈ F, L.sweepVal lam x < L.sweepVal lam v) ∧
            (∃ z ∈ F, L.sweepVal lam v < L.sweepVal lam z)) := by
        rw [hFp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Ft')
      have hFb'p := (Finset.mem_filter.mp hFb'_mem).2
      have hFt'p := (Finset.mem_filter.mp hFt'_mem).2
      have hFb'R : Fb' ∈ (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).active.filter (fun F => v ∈ F) := by
        refine Finset.mem_filter.mpr ⟨(hact_R Fb').mpr ⟨hFb'er, ⟨v, hFb'p.1, by dsimp [tR]; linarith⟩, ?_⟩, hFb'p.1⟩
        obtain ⟨w, hwFb', hvw⟩ := hFb'p.2.2
        have hwV := ((mem_facets_iff P Fb').mp (Finset.mem_erase.mp hFb'er).2).1 hwFb'
        exact ⟨w, hwFb', by have := hw_next_min w (Finset.mem_filter.mpr ⟨hwV, hvw⟩); dsimp [tR]; linarith⟩
      have hFt'R : Ft' ∈ (L.sliceAt h0 hF₀ lam hinj tR hLR hRR hnvR).active.filter (fun F => v ∈ F) := by
        refine Finset.mem_filter.mpr ⟨(hact_R Ft').mpr ⟨hFt'er, ⟨v, hFt'p.1, by dsimp [tR]; linarith⟩, ?_⟩, hFt'p.1⟩
        obtain ⟨w, hwFt', hvw⟩ := hFt'p.2.2
        have hwV := ((mem_facets_iff P Ft').mp (Finset.mem_erase.mp hFt'er).2).1 hwFt'
        exact ⟨w, hwFt', by have := hw_next_min w (Finset.mem_filter.mpr ⟨hwV, hvw⟩); dsimp [tR]; linarith⟩
      have hkR_ge2 : 2 ≤ kR := by
        rw [← hcard_R]
        exact (Finset.card_pair hne').symm.le.trans (Finset.card_le_card fun F hF => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> assumption)
      have hER_pos : 0 < (P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w ∧
          ∃ F ∈ (facets P).erase F₀, ∃ G ∈ (facets P).erase F₀, F ≠ G ∧ F ∩ G = {v, w})).card := by
        rw [hER_card]; omega
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hER_pos
      obtain ⟨hwV, hvw, hexFG⟩ := Finset.mem_filter.mp hw_mem
      have hne_vw : v ≠ w := fun e => by rw [e] at hvw; exact lt_irrefl _ hvw
      exact ⟨w, hwV, hvw, (hω_pos_iff v w).mpr ⟨hv, hwV, hne_vw, hexFG⟩⟩
    -- 2. Curl telescoping for g = L.aF and g = L.bF!
    have hcurl_g : ∀ g : Finset Point3 → ℝ,
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), (g p.2 - g p.1)) =
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), (g p.2 - g p.1)) := by
      intro g
      have hL := L.block_sum_left h0 hF₀ lam hinj hv tL hLL hRL hnvL hjustL hkL_le hiffL (fun F G => g G - g F)
      have hR := L.block_sum_right h0 hF₀ lam hinj hv tR hLR hRR hnvR hjustR hkR_le hiffR (fun F G => g G - g F)
      rw [← hL, ← hR, sum_Ico_chain_telescope g _ (by omega) (by omega),
          sum_Ico_chain_telescope g _ (by omega) (by omega), hFb_iL, hFt_iL, hFb_iR, hFt_iR]
    -- Reindex PL and PR sums to UL and UR sums via the unique facet-pair bijection!
    let UL := P.vertices.filter (fun u => L.sweepVal lam u < L.sweepVal lam v ∧ isIntEdge u v)
    let UR := P.vertices.filter (fun w => L.sweepVal lam v < L.sweepVal lam w ∧ isIntEdge v w)
    have hsum_L_eq : ∀ (f : Point3 → ℝ),
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}),
            ω (if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
                then Classical.choose h else L.b0) v *
              (f v - f (if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
                then Classical.choose h else L.b0))) =
        ∑ u ∈ UL, ω u v * (f v - f u) := by
      intro f
      refine Finset.sum_nbij (fun p => if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
          then Classical.choose h else L.b0) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_prod, hm, hex⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        rw [dif_pos hex]
        have ⟨huV, huv, hpair⟩ := Classical.choose_spec hex
        have hne : Classical.choose hex ≠ v := fun e => by rw [e] at huv; exact lt_irrefl _ huv
        have hFG : p.1 ≠ p.2 := fun e => by rw [e] at hm; exact lt_irrefl _ hm
        exact Finset.mem_filter.mpr ⟨huV, huv, ⟨huV, hv, hne, p.1, hp1, p.2, hp2, hFG, hpair⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp1_prod, hm1, hex1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp2_prod, hm2, hex2⟩ := Finset.mem_filter.mp hp₂
        dsimp only at heq; rw [dif_pos hex1, dif_pos hex2] at heq
        have h1 := Classical.choose_spec hex1
        have h2 := Classical.choose_spec hex2
        rw [← heq] at h2
        have hne : Classical.choose hex1 ≠ v := fun e => by have hlt := h1.2.1; rw [e] at hlt; exact lt_irrefl _ hlt
        have hFG1 : p₁.1 ≠ p₁.2 := fun e => by rw [e] at hm1; exact lt_irrefl _ hm1
        have he : isIntEdge (Classical.choose hex1) v :=
          ⟨h1.1, hv, hne, p₁.1, (Finset.mem_product.mp hp1_prod).1, p₁.2, (Finset.mem_product.mp hp1_prod).2, hFG1, h1.2.2⟩
        exact (hpair_uniq _ v he).unique
          ⟨(Finset.mem_product.mp hp1_prod).1, (Finset.mem_product.mp hp1_prod).2, hm1, h1.2.2⟩
          ⟨(Finset.mem_product.mp hp2_prod).1, (Finset.mem_product.mp hp2_prod).2, hm2, h2.2.2⟩
      · intro u hu
        obtain ⟨huV, huv, he⟩ := Finset.mem_filter.mp hu
        obtain ⟨FG, hFG_spec⟩ := (hpair_uniq u v he).exists
        have hex : ∃ u' ∈ P.vertices, L.sweepVal lam u' < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u', v} :=
          ⟨u, huV, huv, hFG_spec.2.2.2⟩
        refine ⟨FG, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hFG_spec.1, hFG_spec.2.1⟩, hFG_spec.2.2.1, hex⟩, ?_⟩
        dsimp only; rw [dif_pos hex]
        have hcs := Classical.choose_spec hex
        have hpair_eq : ({Classical.choose hex, v} : Finset Point3) = {u, v} := hcs.2.2.symm.trans hFG_spec.2.2.2
        have hmem : Classical.choose hex ∈ ({u, v} : Finset Point3) := hpair_eq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_right (fun e => by have hlt := hcs.2.1; rw [e] at hlt; exact lt_irrefl _ hlt)
      · intro _ _; rfl
    have hsum_R_eq : ∀ (f : Point3 → ℝ),
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}),
            ω v (if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
                then Classical.choose h else L.b0) *
              (f (if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
                then Classical.choose h else L.b0) - f v)) =
        ∑ w ∈ UR, ω v w * (f w - f v) := by
      intro f
      refine Finset.sum_nbij (fun p => if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
          then Classical.choose h else L.b0) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_prod, hm, hex⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        rw [dif_pos hex]
        have ⟨hwV, hvw, hpair⟩ := Classical.choose_spec hex
        have hne : v ≠ Classical.choose hex := fun e => lt_irrefl _ (by
          calc L.sweepVal lam v < L.sweepVal lam (Classical.choose hex) := hvw
            _ = L.sweepVal lam v := congrArg (L.sweepVal lam) e.symm)
        have hFG : p.1 ≠ p.2 := fun e => by rw [e] at hm; exact lt_irrefl _ hm
        exact Finset.mem_filter.mpr ⟨hwV, hvw, ⟨hv, hwV, hne, p.1, hp1, p.2, hp2, hFG, hpair⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp1_prod, hm1, hex1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp2_prod, hm2, hex2⟩ := Finset.mem_filter.mp hp₂
        dsimp only at heq; rw [dif_pos hex1, dif_pos hex2] at heq
        have h1 := Classical.choose_spec hex1
        have h2 := Classical.choose_spec hex2
        rw [← heq] at h2
        have hne : v ≠ Classical.choose hex1 := fun e => by have hlt := h1.2.1; rw [← e] at hlt; exact lt_irrefl _ hlt
        have hFG1 : p₁.1 ≠ p₁.2 := fun e => by rw [e] at hm1; exact lt_irrefl _ hm1
        have he : isIntEdge v (Classical.choose hex1) :=
          ⟨hv, h1.1, hne, p₁.1, (Finset.mem_product.mp hp1_prod).1, p₁.2, (Finset.mem_product.mp hp1_prod).2, hFG1, h1.2.2⟩
        exact (hpair_uniq v _ he).unique
          ⟨(Finset.mem_product.mp hp1_prod).1, (Finset.mem_product.mp hp1_prod).2, hm1, h1.2.2⟩
          ⟨(Finset.mem_product.mp hp2_prod).1, (Finset.mem_product.mp hp2_prod).2, hm2, h2.2.2⟩
      · intro w hw
        obtain ⟨hwV, hvw, he⟩ := Finset.mem_filter.mp hw
        obtain ⟨FG, hFG_spec⟩ := (hpair_uniq v w he).exists
        have hex : ∃ w' ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w' ∧ FG.1 ∩ FG.2 = {v, w'} :=
          ⟨w, hwV, hvw, hFG_spec.2.2.2⟩
        refine ⟨FG, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hFG_spec.1, hFG_spec.2.1⟩, hFG_spec.2.2.1, hex⟩, ?_⟩
        dsimp only; rw [dif_pos hex]
        have hcs := Classical.choose_spec hex
        have hpair_eq : ({v, Classical.choose hex} : Finset Point3) = {v, w} := hcs.2.2.symm.trans hFG_spec.2.2.2
        have hmem : Classical.choose hex ∈ ({v, w} : Finset Point3) := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left (fun e => lt_irrefl _ (by
          calc L.sweepVal lam v < L.sweepVal lam (Classical.choose hex) := hcs.2.1
            _ = L.sweepVal lam v := congrArg (L.sweepVal lam) e))
      · intro _ _; rfl
    have hsplit_sum : ∀ f : Point3 → ℝ,
        ∑ u ∈ P.vertices, ω v u * (f u - f v) =
          (∑ w ∈ UR, ω v w * (f w - f v)) - (∑ u ∈ UL, ω u v * (f v - f u)) := by
      intro f
      have hdisj : Disjoint UR UL := Finset.disjoint_left.mpr fun x h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2.1
        have h2' := (Finset.mem_filter.mp h2).2.1
        linarith
      have hsub : UR ∪ UL ⊆ P.vertices := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hzero : ∀ u ∈ P.vertices, u ∉ UR ∪ UL → ω v u * (f u - f v) = 0 := by
        intro u huV hunot
        by_cases he : isIntEdge v u
        · exfalso
          rcases lt_or_gt_of_ne (fun e => he.2.2.1 (hinj hv huV e)) with hlt | hgt
          · exact hunot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV, hlt, he⟩))
          · exact hunot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV, hgt, (hisInt_symm v u).mp he⟩))
        · have h0' : ω v u = 0 := by dsimp only [ω]; rw [dif_neg he]
          rw [h0', zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
      have hneg : ∑ u ∈ UL, ω v u * (f u - f v) = -(∑ u ∈ UL, ω u v * (f v - f u)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hω_symm v u]; ring
      rw [hneg, sub_eq_add_neg]
    -- Apply hcurl_g to L.aF (gives y-equilibrium) and L.bF (gives x-equilibrium)!
    have heq_y : ∑ u ∈ P.vertices, ω v u * ((L.proj u).2 - (L.proj v).2) = 0 := by
      rw [hsplit_sum (fun x => (L.proj x).2), ← hsum_L_eq (fun x => (L.proj x).2),
          ← hsum_R_eq (fun x => (L.proj x).2)]
      have hL_eq : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}),
            ω (if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
                then Classical.choose h else L.b0) v *
              ((L.proj v).2 - (L.proj (if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
                then Classical.choose h else L.b0)).2)) =
          ∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), (L.aF p.2 - L.aF p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp_prod, hm, hex⟩ := Finset.mem_filter.mp hp
        rw [dif_pos hex]
        have hcs := Classical.choose_spec hex
        exact (hjump p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 hm _ hcs.1 v hv hcs.2.1 hcs.2.2).1.symm
      have hR_eq : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}),
            ω v (if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
                then Classical.choose h else L.b0) *
              ((L.proj (if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
                then Classical.choose h else L.b0)).2 - (L.proj v).2)) =
          ∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), (L.aF p.2 - L.aF p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp_prod, hm, hex⟩ := Finset.mem_filter.mp hp
        rw [dif_pos hex]
        have hcs := Classical.choose_spec hex
        exact (hjump p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 hm v hv _ hcs.1 hcs.2.1 hcs.2.2).1.symm
      rw [hL_eq, hR_eq, hcurl_g L.aF, sub_self]
    have heq_x : ∑ u ∈ P.vertices, ω v u * ((L.proj u).1 - (L.proj v).1) = 0 := by
      rw [hsplit_sum (fun x => (L.proj x).1), ← hsum_L_eq (fun x => (L.proj x).1),
          ← hsum_R_eq (fun x => (L.proj x).1)]
      have hL_eq : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}),
            ω (if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
                then Classical.choose h else L.b0) v *
              ((L.proj v).1 - (L.proj (if h : ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ p.1 ∩ p.2 = {u, v}
                then Classical.choose h else L.b0)).1)) =
          -(∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), (L.bF p.2 - L.bF p.1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp_prod, hm, hex⟩ := Finset.mem_filter.mp hp
        rw [dif_pos hex]
        have hcs := Classical.choose_spec hex
        have hj := (hjump p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 hm _ hcs.1 v hv hcs.2.1 hcs.2.2).2.1
        linarith
      have hR_eq : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}),
            ω v (if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
                then Classical.choose h else L.b0) *
              ((L.proj (if h : ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ p.1 ∩ p.2 = {v, w}
                then Classical.choose h else L.b0)).1 - (L.proj v).1)) =
          -(∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ w ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam w ∧ FG.1 ∩ FG.2 = {v, w}), (L.bF p.2 - L.bF p.1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp_prod, hm, hex⟩ := Finset.mem_filter.mp hp
        rw [dif_pos hex]
        have hcs := Classical.choose_spec hex
        have hj := (hjump p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 hm v hv _ hcs.1 hcs.2.1 hcs.2.2).2.1
        linarith
      rw [hL_eq, hR_eq, hcurl_g L.bF, sub_self]
    exact ⟨⟨heq_x, heq_y⟩, hconn⟩
  exact ⟨ω, hω_symm, hω_nonneg, hω_pos_iff, hjump, fun v hv hvF0 => (hequil_and_conn v hv hvF0).1,
    fun v hv hvF0 => (hequil_and_conn v hv hvF0).2⟩

/-- Invertibility of the weighted Tutte Laplacian on internal vertices `V_int = P.vertices \ F₀`:
    proved via the Dirichlet energy identity and ascending `sweepVal` connectivity to `F₀`. -/
private lemma tutteLaplacian_det_ne_zero (V F₀ : Finset Point3) (_hF₀sub : F₀ ⊆ V)
    (s : Point3 → ℝ) (ω : Point3 → Point3 → ℝ)
    (hω_symm : ∀ x y, ω x y = ω y x) (hω_nonneg : ∀ x y, 0 ≤ ω x y)
    (hω_diag : ∀ x, ω x x = 0)
    (hconn : ∀ v ∈ V, v ∉ F₀ → ∃ w ∈ V, s v < s w ∧ 0 < ω v w) :
    let V_int := V \ F₀
    let M : Matrix {v // v ∈ V_int} {v // v ∈ V_int} ℝ :=
      fun i j => if i = j then ∑ u ∈ V, ω i.1 u else -(ω i.1 j.1)
    M.det ≠ 0 := by
  intro V_int M hdet_zero
  obtain ⟨f, hf_ne, hf_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  let f_ext : Point3 → ℝ := fun x => if hx : x ∈ V_int then f ⟨x, hx⟩ else 0
  have hmul_eq : ∀ i : {v // v ∈ V_int},
      (M.mulVec f) i = ∑ u ∈ V, ω i.1 u * (f_ext i.1 - f_ext u) := by
    intro i
    have hf_i : f_ext i.1 = f i := dif_pos i.2
    have hsum_Vint : ∑ j : {v // v ∈ V_int}, ω i.1 j.1 * f j = ∑ u ∈ V, ω i.1 u * f_ext u := by
      have h1 : ∑ j : {v // v ∈ V_int}, ω i.1 j.1 * f j = ∑ u ∈ V_int, ω i.1 u * f_ext u := by
        refine Finset.sum_nbij (fun j => j.1) (fun j _ => j.2) (fun a _ b _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩) (fun j _ => by dsimp only [f_ext]; rw [dif_pos j.2])
      rw [h1]
      refine Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => ?_
      dsimp only [f_ext]; rw [dif_neg hu, mul_zero]
    have h1 : (M.mulVec f) i = (∑ u ∈ V, ω i.1 u) * f i - ∑ j : {v // v ∈ V_int}, ω i.1 j.1 * f j := by
      simp only [Matrix.mulVec, dotProduct, M]
      have hrest : ∑ j ∈ Finset.univ.erase i, (-(ω i.1 j.1) * f j) = -(∑ j : {v // v ∈ V_int}, ω i.1 j.1 * f j) := by
        rw [← Finset.sum_neg_distrib]
        have hself : ω i.1 i.1 * f i = 0 := by rw [hω_diag, zero_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hself, neg_zero, zero_add]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsplit : ∑ j : {v // v ∈ V_int}, (if i = j then ∑ u ∈ V, ω i.1 u else -ω i.1 j.1) * f j =
          (∑ u ∈ V, ω i.1 u) * f i + ∑ j ∈ Finset.univ.erase i, (-(ω i.1 j.1) * f j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
        congr 1
        refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [hsplit, hrest, sub_eq_add_neg]
    rw [h1, hsum_Vint, ← hf_i, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  -- Dirichlet identity: ∑ x ∈ V, ∑ y ∈ V, ω x y * (f_ext x - f_ext y)^2 = 0!
  have hDir : ∑ x ∈ V, ∑ y ∈ V, ω x y * (f_ext x - f_ext y) ^ 2 = 0 := by
    have hstep1 : ∑ x ∈ V, ∑ y ∈ V, ω x y * (f_ext x - f_ext y) ^ 2 =
        2 * ∑ x ∈ V, f_ext x * ∑ y ∈ V, ω x y * (f_ext x - f_ext y) := by
      have hA : ∑ x ∈ V, ∑ y ∈ V, ω x y * (f_ext x - f_ext y) ^ 2 =
          (∑ x ∈ V, ∑ y ∈ V, ω x y * f_ext x * (f_ext x - f_ext y)) -
          (∑ x ∈ V, ∑ y ∈ V, ω x y * f_ext y * (f_ext x - f_ext y)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      have hB : ∑ x ∈ V, ∑ y ∈ V, ω x y * f_ext y * (f_ext x - f_ext y) =
          -(∑ x ∈ V, ∑ y ∈ V, ω x y * f_ext x * (f_ext x - f_ext y)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hω_symm y x]; ring
      rw [hA, hB]
      have hC : ∑ x ∈ V, ∑ y ∈ V, ω x y * f_ext x * (f_ext x - f_ext y) =
          ∑ x ∈ V, f_ext x * ∑ y ∈ V, ω x y * (f_ext x - f_ext y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hC]; ring
    rw [hstep1]
    have hsum0 : ∑ x ∈ V, f_ext x * ∑ y ∈ V, ω x y * (f_ext x - f_ext y) = 0 := by
      refine Finset.sum_eq_zero fun x hxV => ?_
      by_cases hxI : x ∈ V_int
      · have h0' : (M.mulVec f) ⟨x, hxI⟩ = 0 := congrFun hf_zero ⟨x, hxI⟩
        rw [← hmul_eq ⟨x, hxI⟩, h0', mul_zero]
      · dsimp only [f_ext]; rw [dif_neg hxI, zero_mul]
    rw [hsum0, mul_zero]
  have hedge_eq : ∀ x ∈ V, ∀ y ∈ V, 0 < ω x y → f_ext x = f_ext y := by
    intro x hx y hy hpos
    have hnn : ∀ a ∈ V, 0 ≤ ∑ b ∈ V, ω a b * (f_ext a - f_ext b) ^ 2 := fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (hω_nonneg a b) (sq_nonneg _)
    have hrow : ∑ b ∈ V, ω x b * (f_ext x - f_ext b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hDir x hx
    have hterm : ω x y * (f_ext x - f_ext y) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hω_nonneg x b) (sq_nonneg _)).mp hrow y hy
    have hsq : (f_ext x - f_ext y) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  -- Descending induction on card {z ∈ V : s x < s z} proves f_ext x = 0 for all x ∈ V!
  have hall_zero : ∀ k : ℕ, ∀ x ∈ V, (V.filter (fun z => s x < s z)).card ≤ k → f_ext x = 0 := by
    intro k; induction k with
    | zero =>
      intro x hxV hcard
      by_cases hxF0 : x ∈ F₀
      · dsimp only [f_ext]; rw [dif_neg (fun h => (Finset.mem_sdiff.mp h).2 hxF0)]
      · exfalso
        obtain ⟨w, hwV, hxw, _⟩ := hconn x hxV hxF0
        have hpos : 0 < (V.filter (fun z => s x < s z)).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwV, hxw⟩⟩
        omega
    | succ k ih =>
      intro x hxV hcard
      by_cases hxF0 : x ∈ F₀
      · dsimp only [f_ext]; rw [dif_neg (fun h => (Finset.mem_sdiff.mp h).2 hxF0)]
      · obtain ⟨w, hwV, hxw, hωpos⟩ := hconn x hxV hxF0
        have hss : V.filter (fun z => s w < s z) ⊂ V.filter (fun z => s x < s z) := by
          rw [Finset.ssubset_iff_of_subset (fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans hxw (Finset.mem_filter.mp hz).2⟩)]
          exact ⟨w, Finset.mem_filter.mpr ⟨hwV, hxw⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        have hw_card : (V.filter (fun z => s w < s z)).card ≤ k := by
          have := Finset.card_lt_card hss; omega
        rw [hedge_eq x hxV w hwV hωpos]
        exact ih w hwV hw_card
  apply hf_ne
  ext i
  have hiV : i.1 ∈ V := (Finset.mem_sdiff.mp i.2).1
  have hz := hall_zero V.card i.1 hiV (Finset.card_le_card (Finset.filter_subset _ _))
  dsimp only [f_ext] at hz; rwa [dif_pos i.2] at hz

/-- Rational approximation of any 3D convex polyhedron with `0 ∈ interior conv(vertices)` and a
    triangular facet `F₀` (`F₀.card = 3`), via rational stress perturbation, the Tutte Laplacian,
    the sweep-line Maxwell–Cremona lift, and rational perspective back-projection. -/
private theorem hasRatApprox_of_triangular_facet (P : ConvexPolyhedron)
    (h0 : (0 : Point3) ∈ interior (convexHull ℝ (P.vertices : Set Point3)))
    {F₀ : Finset Point3} (hF₀ : F₀ ∈ facets P) (hF₀_tri : F₀.card = 3) :
    HasRatApprox P := by
  obtain ⟨L⟩ := exists_schlegelLift P h0 hF₀
  obtain ⟨lam, hlam0, hlam1, hinj⟩ := L.exists_generic_sweep h0
  apply hasRatApprox_of_persp L.fr P L.hZ
  let Ptilde := perspPolyhedron L.fr P L.hZ
  obtain ⟨δ_stab, hδ_stab, hstab⟩ := polyhedron_of_perturbed_incidences Ptilde
  obtain ⟨hF0_eq, _, _, _, _, _, _, _, _, _, _⟩ := L.tri_base_properties h0 hF₀ hF₀_tri hlam0 hlam1 hinj
  obtain ⟨F_01, F_b2, path, hF01_er, hb0_F01, hb1_F01, hFb2_er, hb2_Fb2, hpath_01, hpath_mem, hpath_tel, hpath_exact, hstar⟩ :=
    L.sweep_exact_lift h0 hF₀ hF₀_tri hlam0 hlam1 hinj
  obtain ⟨ω, hω_symm, hω_nonneg, hω_pos_iff, hjump, hequil, hconn⟩ :=
    L.stress_equilibrium h0 hF₀ hF₀_tri hlam0 hlam1 hinj
  have hF₀sub := ((mem_facets_iff P F₀).mp hF₀).1
  -- Set of unordered internal edges E = { {x, y} | 0 < ω x y }
  let intEdges : Finset (Finset Point3) :=
    (P.vertices ×ˢ P.vertices).image (fun xy => ({xy.1, xy.2} : Finset Point3)) |>.filter
      (fun e => ∃ x ∈ P.vertices, ∃ y ∈ P.vertices, 0 < ω x y ∧ e = {x, y})
  let E := {e : Finset Point3 // e ∈ intEdges}
  let V_int := P.vertices \ F₀
  let VI := {v : Point3 // v ∈ V_int}
  -- Base weight vector w₀ : E → ℝ
  let w₀ : E → ℝ := fun e =>
    let hex := (Finset.mem_filter.mp e.2).2
    let x := Classical.choose hex
    let y := Classical.choose (Classical.choose_spec hex).2
    ω x y
  let ωOf (w : E → ℝ) (x y : Point3) : ℝ :=
    if h : ({x, y} : Finset Point3) ∈ intEdges then w ⟨{x, y}, h⟩ else 0
  have hωOf_symm : ∀ w x y, ωOf w x y = ωOf w y x := fun w x y => by
    have hcomm : ({x, y} : Finset Point3) = {y, x} := Finset.pair_comm x y
    dsimp only [ωOf]; simp only [hcomm]
  have hωOf_w₀ : ∀ x y, ωOf w₀ x y = ω x y := by
    intro x y
    by_cases hmem : ({x, y} : Finset Point3) ∈ intEdges
    · dsimp only [ωOf]; rw [dif_pos hmem]
      dsimp only [w₀]
      set hex := (Finset.mem_filter.mp hmem).2
      set x' := Classical.choose hex
      set y' := Classical.choose (Classical.choose_spec hex).2
      have hspec := (Classical.choose_spec (Classical.choose_spec hex).2).2
      have hpair_eq : ({x, y} : Finset Point3) = {x', y'} := hspec.2
      have hx_in : x ∈ ({x', y'} : Finset Point3) := hpair_eq ▸ Finset.mem_insert_self x {y}
      have hy_in : y ∈ ({x', y'} : Finset Point3) := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hx'y' : x' ≠ y' := ((hω_pos_iff x' y').mp hspec.1).2.2.1
      have hxy : x ≠ y := fun e => by
        rw [e, Finset.pair_eq_singleton] at hpair_eq
        have h1 : x' = y := Finset.mem_singleton.mp (hpair_eq.symm ▸ Finset.mem_insert_self x' {y'})
        have h2 : y' = y := Finset.mem_singleton.mp (hpair_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y'))
        exact hx'y' (h1.trans h2.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      rcases hx_in with hx' | hx' <;> rcases hy_in with hy' | hy'
      · exact (hxy (hx'.trans hy'.symm)).elim
      · exact congrArg₂ ω hx'.symm hy'.symm
      · exact (hω_symm x' y').trans (congrArg₂ ω hx'.symm hy'.symm)
      · exact (hxy (hx'.trans hy'.symm)).elim
    · dsimp only [ωOf]; rw [dif_neg hmem]
      by_contra hne
      have hpos : 0 < ω x y := lt_of_le_of_ne (hω_nonneg x y) hne
      have hI := (hω_pos_iff x y).mp hpos
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hI.1, hI.2.1⟩, rfl⟩,
        x, hI.1, y, hI.2.1, hpos, rfl⟩)
  have hωOf_diag : ∀ w x, ωOf w x x = 0 := fun w x => by
    dsimp only [ωOf]
    rw [dif_neg]
    intro hmem
    obtain ⟨a, _, b, _, hpos, heq⟩ := (Finset.mem_filter.mp hmem).2
    have hab : a ≠ b := ((hω_pos_iff a b).mp hpos).2.2.1
    rw [Finset.pair_eq_singleton] at heq
    have h1 : a = x := Finset.mem_singleton.mp (heq.symm ▸ Finset.mem_insert_self a {b})
    have h2 : b = x := Finset.mem_singleton.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact hab (h1.trans h2.symm)
  have hωOf_cont : ∀ x y, Continuous (fun w : E → ℝ => ωOf w x y) := fun x y => by
    by_cases hmem : ({x, y} : Finset Point3) ∈ intEdges
    · have heq : (fun w : E → ℝ => ωOf w x y) = fun w => w ⟨{x, y}, hmem⟩ := by
        ext w; dsimp only [ωOf]; rw [dif_pos hmem]
      rw [heq]; exact continuous_apply _
    · have heq : (fun w : E → ℝ => ωOf w x y) = fun _ => 0 := by
        ext w; dsimp only [ωOf]; rw [dif_neg hmem]
      rw [heq]; exact continuous_const
  have hωOf_rat : ∀ w : E → ℝ, (∀ e : E, IsRat (w e)) → ∀ x y, IsRat (ωOf w x y) := fun w hw x y => by
    dsimp only [ωOf]
    split_ifs with hmem
    · exact hw ⟨{x, y}, hmem⟩
    · exact isRat_zero
  -- Weighted Tutte Laplacian M w and RHS vectors rhs1 w, rhs2 w
  let M (w : E → ℝ) : Matrix VI VI ℝ :=
    fun i j => if i = j then ∑ u ∈ P.vertices, ωOf w i.1 u else -(ωOf w i.1 j.1)
  let rhs1 (w : E → ℝ) (i : VI) : ℝ := ∑ b ∈ F₀, ωOf w i.1 b * (L.proj b).1
  let rhs2 (w : E → ℝ) (i : VI) : ℝ := ∑ b ∈ F₀, ωOf w i.1 b * (L.proj b).2
  have hM_det_w0 : (M w₀).det ≠ 0 := by
    have hM_eq : M w₀ = fun i j : VI => if i = j then ∑ u ∈ P.vertices, ω i.1 u else -(ω i.1 j.1) := by
      ext i j; dsimp only [M]; split_ifs <;> simp only [hωOf_w₀]
    rw [hM_eq]
    exact tutteLaplacian_det_ne_zero P.vertices F₀ hF₀sub (L.sweepVal lam) ω hω_symm hω_nonneg
      (fun x => by rw [← hωOf_w₀]; exact hωOf_diag w₀ x) hconn
  have hM_cont : ∀ i j : VI, Continuous (fun w : E → ℝ => M w i j) := fun i j => by
    dsimp only [M]
    split_ifs
    · exact continuous_finsetSum P.vertices fun u _ => hωOf_cont i.1 u
    · exact (hωOf_cont i.1 j.1).neg
  have hdet_cont : Continuous (fun w : E → ℝ => (M w).det) := continuous_matrix_det M hM_cont
  have hadj_cont : ∀ i j : VI, Continuous (fun w : E → ℝ => (M w).adjugate i j) :=
    continuous_matrix_adjugate M hM_cont
  have hrhs1_cont : ∀ i : VI, Continuous (fun w : E → ℝ => rhs1 w i) := fun i =>
    continuous_finsetSum F₀ fun b _ => (hωOf_cont i.1 b).mul continuous_const
  have hrhs2_cont : ∀ i : VI, Continuous (fun w : E → ℝ => rhs2 w i) := fun i =>
    continuous_finsetSum F₀ fun b _ => (hωOf_cont i.1 b).mul continuous_const
  -- Solution coordinates p1 w x, p2 w x
  let p1 (w : E → ℝ) (x : Point3) : ℝ :=
    if hx : x ∈ V_int then ((M w).det)⁻¹ * ∑ j : VI, (M w).adjugate ⟨x, hx⟩ j * rhs1 w j else (L.proj x).1
  let p2 (w : E → ℝ) (x : Point3) : ℝ :=
    if hx : x ∈ V_int then ((M w).det)⁻¹ * ∑ j : VI, (M w).adjugate ⟨x, hx⟩ j * rhs2 w j else (L.proj x).2
  have hp1_cont : ∀ x, ContinuousAt (fun w : E → ℝ => p1 w x) w₀ := fun x => by
    by_cases hx : x ∈ V_int
    · have heq : (fun w : E → ℝ => p1 w x) =
          fun w => ((M w).det)⁻¹ * ∑ j : VI, (M w).adjugate ⟨x, hx⟩ j * rhs1 w j := by
        ext w; dsimp only [p1]; rw [dif_pos hx]
      rw [heq]
      exact (hdet_cont.continuousAt.inv₀ hM_det_w0).mul
        (continuous_finsetSum Finset.univ fun j _ => (hadj_cont ⟨x, hx⟩ j).mul (hrhs1_cont j)).continuousAt
    · have heq : (fun w : E → ℝ => p1 w x) = fun _ => (L.proj x).1 := by
        ext w; dsimp only [p1]; rw [dif_neg hx]
      rw [heq]; exact continuousAt_const
  have hp2_cont : ∀ x, ContinuousAt (fun w : E → ℝ => p2 w x) w₀ := fun x => by
    by_cases hx : x ∈ V_int
    · have heq : (fun w : E → ℝ => p2 w x) =
          fun w => ((M w).det)⁻¹ * ∑ j : VI, (M w).adjugate ⟨x, hx⟩ j * rhs2 w j := by
        ext w; dsimp only [p2]; rw [dif_pos hx]
      rw [heq]
      exact (hdet_cont.continuousAt.inv₀ hM_det_w0).mul
        (continuous_finsetSum Finset.univ fun j _ => (hadj_cont ⟨x, hx⟩ j).mul (hrhs2_cont j)).continuousAt
    · have heq : (fun w : E → ℝ => p2 w x) = fun _ => (L.proj x).2 := by
        ext w; dsimp only [p2]; rw [dif_neg hx]
      rw [heq]; exact continuousAt_const
  -- Generic Tutte equilibrium helper for any w with (M w).det ≠ 0!
  have htutte_solve : ∀ (w : E → ℝ), (M w).det ≠ 0 →
      ∀ (g : Point3 → ℝ),
      let rhs_g : VI → ℝ := fun i => ∑ b ∈ F₀, ωOf w i.1 b * g b
      let x_int : VI → ℝ := fun i => ((M w).det)⁻¹ * ∑ j : VI, (M w).adjugate i j * rhs_g j
      let x_ext : Point3 → ℝ := fun u => if hu : u ∈ V_int then x_int ⟨u, hu⟩ else g u
      ∀ v ∈ P.vertices, v ∉ F₀ →
        ∑ u ∈ P.vertices, ωOf w v u * (x_ext u - x_ext v) = 0 := by
    intro w hdet g rhs_g x_int x_ext v hv hvF0
    have hvI : v ∈ V_int := Finset.mem_sdiff.mpr ⟨hv, hvF0⟩
    have hMx : (M w).mulVec x_int = rhs_g := by
      have hx_eq : x_int = ((M w).det)⁻¹ • ((M w).adjugate.mulVec rhs_g) := by
        ext i; simp only [x_int, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [hx_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hMxi : ((M w).mulVec x_int) ⟨v, hvI⟩ = rhs_g ⟨v, hvI⟩ := congrFun hMx ⟨v, hvI⟩
    have hexpand : ((M w).mulVec x_int) ⟨v, hvI⟩ - rhs_g ⟨v, hvI⟩ =
        ∑ u ∈ P.vertices, ωOf w v u * (x_ext v - x_ext u) := by
      have hVsplit : P.vertices = V_int ∪ F₀ := (Finset.sdiff_union_of_subset hF₀sub).symm
      have hdisj : Disjoint V_int F₀ := Finset.sdiff_disjoint
      have hxv : x_ext v = x_int ⟨v, hvI⟩ := dif_pos hvI
      have hsum_Vint : ∑ j : VI, ωOf w v j.1 * x_int j = ∑ u ∈ V_int, ωOf w v u * x_ext u :=
        Finset.sum_nbij (fun j => j.1) (fun j _ => j.2) (fun a _ b _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩) (fun j _ => by dsimp only [x_ext]; rw [dif_pos j.2])
      have hsum_F0 : ∑ b ∈ F₀, ωOf w v b * x_ext b = rhs_g ⟨v, hvI⟩ := by
        refine Finset.sum_congr rfl fun b hb => ?_
        dsimp only [x_ext]; rw [dif_neg (fun h => (Finset.mem_sdiff.mp h).2 hb)]
      have hmul : ((M w).mulVec x_int) ⟨v, hvI⟩ =
          (∑ u ∈ P.vertices, ωOf w v u) * x_int ⟨v, hvI⟩ - ∑ j : VI, ωOf w v j.1 * x_int j := by
        simp only [Matrix.mulVec, dotProduct, M]
        have hsplit : ∑ j : VI, (if (⟨v, hvI⟩ : VI) = j then ∑ u ∈ P.vertices, ωOf w v u else -ωOf w v j.1) * x_int j =
            (∑ u ∈ P.vertices, ωOf w v u) * x_int ⟨v, hvI⟩ +
            ∑ j ∈ Finset.univ.erase ⟨v, hvI⟩, (-(ωOf w v j.1) * x_int j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨v, hvI⟩), if_pos rfl]
          congr 1; refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
        have hrest : ∑ j ∈ Finset.univ.erase ⟨v, hvI⟩, (-(ωOf w v j.1) * x_int j) =
            -(∑ j : VI, ωOf w v j.1 * x_int j) := by
          rw [← Finset.sum_neg_distrib]
          have hself : ωOf w v v * x_int ⟨v, hvI⟩ = 0 := by rw [hωOf_diag, zero_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨v, hvI⟩), hself, neg_zero, zero_add]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hrest, sub_eq_add_neg]
      rw [hmul, hsum_Vint, ← hsum_F0, ← hxv]
      have hsum_all : (∑ u ∈ V_int, ωOf w v u * x_ext u) + (∑ b ∈ F₀, ωOf w v b * x_ext b) =
          ∑ u ∈ P.vertices, ωOf w v u * x_ext u := by
        rw [← Finset.sum_union hdisj, ← hVsplit]
      calc (∑ u ∈ P.vertices, ωOf w v u) * x_ext v - (∑ u ∈ V_int, ωOf w v u * x_ext u) -
            (∑ b ∈ F₀, ωOf w v b * x_ext b)
          = (∑ u ∈ P.vertices, ωOf w v u) * x_ext v - ∑ u ∈ P.vertices, ωOf w v u * x_ext u := by linarith
        _ = ∑ u ∈ P.vertices, ωOf w v u * (x_ext v - x_ext u) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
    have h0' : ∑ u ∈ P.vertices, ωOf w v u * (x_ext v - x_ext u) = 0 := by linarith
    have hneg : ∑ u ∈ P.vertices, ωOf w v u * (x_ext u - x_ext v) =
        -(∑ u ∈ P.vertices, ωOf w v u * (x_ext v - x_ext u)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hneg, h0', neg_zero]
  -- Check that p1 w₀ = (L.proj ·).1 and p2 w₀ = (L.proj ·).2 identically!
  have hp_w0 : ∀ (g : Point3 → ℝ),
      (∀ v ∈ P.vertices, v ∉ F₀ → ∑ u ∈ P.vertices, ω v u * (g u - g v) = 0) →
      ∀ x, (if hx : x ∈ V_int then ((M w₀).det)⁻¹ * ∑ j : VI, (M w₀).adjugate ⟨x, hx⟩ j *
        (∑ b ∈ F₀, ωOf w₀ j.1 b * g b) else g x) = g x := by
    intro g hg x
    by_cases hx : x ∈ V_int
    · rw [dif_pos hx]
      let g_int : VI → ℝ := fun i => g i.1
      let rhs_g : VI → ℝ := fun i => ∑ b ∈ F₀, ωOf w₀ i.1 b * g b
      have hMg : (M w₀).mulVec g_int = rhs_g := by
        ext i
        have hiV : i.1 ∈ P.vertices := (Finset.mem_sdiff.mp i.2).1
        have hiF0 : i.1 ∉ F₀ := (Finset.mem_sdiff.mp i.2).2
        have hVsplit : P.vertices = V_int ∪ F₀ := (Finset.sdiff_union_of_subset hF₀sub).symm
        have hdisj : Disjoint V_int F₀ := Finset.sdiff_disjoint
        have hsum_Vint : ∑ j : VI, ωOf w₀ i.1 j.1 * g_int j = ∑ u ∈ V_int, ωOf w₀ i.1 u * g u :=
          Finset.sum_nbij (fun j => j.1) (fun j _ => j.2) (fun a _ b _ h => Subtype.ext h)
            (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        have hmul : ((M w₀).mulVec g_int) i =
            (∑ u ∈ P.vertices, ωOf w₀ i.1 u) * g i.1 - ∑ j : VI, ωOf w₀ i.1 j.1 * g_int j := by
          simp only [Matrix.mulVec, dotProduct, M, g_int]
          have hsplit : ∑ j : VI, (if i = j then ∑ u ∈ P.vertices, ωOf w₀ i.1 u else -ωOf w₀ i.1 j.1) * g j.1 =
              (∑ u ∈ P.vertices, ωOf w₀ i.1 u) * g i.1 + ∑ j ∈ Finset.univ.erase i, (-(ωOf w₀ i.1 j.1) * g j.1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
            congr 1; refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
          have hrest : ∑ j ∈ Finset.univ.erase i, (-(ωOf w₀ i.1 j.1) * g j.1) = -(∑ j : VI, ωOf w₀ i.1 j.1 * g j.1) := by
            rw [← Finset.sum_neg_distrib]
            have hself : ωOf w₀ i.1 i.1 * g i.1 = 0 := by rw [hωOf_diag, zero_mul]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hself, neg_zero, zero_add]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsplit, hrest, sub_eq_add_neg]
        have heq0 : ∑ u ∈ P.vertices, ωOf w₀ i.1 u * (g u - g i.1) = 0 := by
          simpa only [hωOf_w₀] using hg i.1 hiV hiF0
        have hsum_all : (∑ u ∈ V_int, ωOf w₀ i.1 u * g u) + rhs_g i = ∑ u ∈ P.vertices, ωOf w₀ i.1 u * g u := by
          dsimp only [rhs_g]; rw [← Finset.sum_union hdisj, ← hVsplit]
        have hexp : ∑ u ∈ P.vertices, ωOf w₀ i.1 u * (g u - g i.1) =
            (∑ u ∈ P.vertices, ωOf w₀ i.1 u * g u) - (∑ u ∈ P.vertices, ωOf w₀ i.1 u) * g i.1 := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [hmul, hsum_Vint]; linarith
      have hsol : ((M w₀).det)⁻¹ • ((M w₀).adjugate.mulVec rhs_g) = g_int := by
        rw [← hMg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
            smul_smul, inv_mul_cancel₀ hM_det_w0, one_smul]
      exact congrFun hsol ⟨x, hx⟩
    · rw [dif_neg hx]
  have hp1_w0 : ∀ x, p1 w₀ x = (L.proj x).1 := hp_w0 (fun x => (L.proj x).1) (fun v hv hvF0 => (hequil v hv hvF0).1)
  have hp2_w0 : ∀ x, p2 w₀ x = (L.proj x).2 := hp_w0 (fun x => (L.proj x).2) (fun v hv hvF0 => (hequil v hv hvF0).2)
  -- Rationality of p1 w, p2 w when w is rational!
  have hproj_F0_rat : ∀ b ∈ F₀, IsRat (L.proj b).1 ∧ IsRat (L.proj b).2 := by
    intro b hb
    rw [hF0_eq] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · dsimp [SchlegelLift.proj]; rw [L.hmap_b0, mk3_0, mk3_1]; exact ⟨isRat_zero, isRat_zero⟩
    · dsimp [SchlegelLift.proj]; rw [L.hmap_b1, mk3_0, mk3_1]; exact ⟨isRat_one, isRat_zero⟩
    · dsimp [SchlegelLift.proj]; rw [L.hmap_b2, mk3_0, mk3_1]; exact ⟨isRat_zero, isRat_one⟩
  have hp_rat : ∀ w : E → ℝ, (∀ e : E, IsRat (w e)) → ∀ x ∈ P.vertices, IsRat (p1 w x) ∧ IsRat (p2 w x) := by
    intro w hw x hxV
    have hM_rat : ∀ i j : VI, IsRat (M w i j) := fun i j => by
      dsimp only [M]; split_ifs
      · exact isRat_sum P.vertices fun u _ => hωOf_rat w hw i.1 u
      · exact isRat_neg (hωOf_rat w hw i.1 j.1)
    have hr1_rat : ∀ j : VI, IsRat (rhs1 w j) := fun j =>
      isRat_sum F₀ fun b hb => isRat_mul (hωOf_rat w hw j.1 b) (hproj_F0_rat b hb).1
    have hr2_rat : ∀ j : VI, IsRat (rhs2 w j) := fun j =>
      isRat_sum F₀ fun b hb => isRat_mul (hωOf_rat w hw j.1 b) (hproj_F0_rat b hb).2
    by_cases hxI : x ∈ V_int
    · dsimp only [p1, p2]; rw [dif_pos hxI, dif_pos hxI]
      exact ⟨isRat_mul (isRat_inv (isRat_matrix_det (M w) hM_rat))
        (isRat_sum Finset.univ fun j _ => isRat_mul (isRat_matrix_adjugate (M w) hM_rat ⟨x, hxI⟩ j) (hr1_rat j)),
        isRat_mul (isRat_inv (isRat_matrix_det (M w) hM_rat))
        (isRat_sum Finset.univ fun j _ => isRat_mul (isRat_matrix_adjugate (M w) hM_rat ⟨x, hxI⟩ j) (hr2_rat j))⟩
    · have hxF0 : x ∈ F₀ := by by_contra h; exact hxI (Finset.mem_sdiff.mpr ⟨hxV, h⟩)
      dsimp only [p1, p2]; rw [dif_neg hxI, dif_neg hxI]; exact hproj_F0_rat x hxF0
  -- Sweep-line Maxwell–Cremona lift (aF', bF', cF', z') parameterized by w : E → ℝ!
  let pairUV (F G : Finset Point3) : Point3 × Point3 :=
    if h : ∃ u ∈ P.vertices, ∃ v ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ F ∩ G = {u, v}
    then (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
    else (L.b0, L.b0)
  have hpairUV_eq : ∀ {F G : Finset Point3} {u v : Point3},
      u ∈ P.vertices → v ∈ P.vertices → L.sweepVal lam u < L.sweepVal lam v → F ∩ G = {u, v} →
      pairUV F G = (u, v) := by
    intro F G u v hu hv huv hp
    have hex : ∃ u' ∈ P.vertices, ∃ v' ∈ P.vertices, L.sweepVal lam u' < L.sweepVal lam v' ∧ F ∩ G = {u', v'} :=
      ⟨u, hu, v, hv, huv, hp⟩
    dsimp only [pairUV]; rw [dif_pos hex]
    set u' := Classical.choose hex
    have h1 := Classical.choose_spec hex
    set v' := Classical.choose h1.2
    have h2 := Classical.choose_spec h1.2
    have hu'_in : u' ∈ ({u, v} : Finset Point3) := hp ▸ h2.2.2 ▸ Finset.mem_insert_self u' {v'}
    have hv'_in : v' ∈ ({u, v} : Finset Point3) := hp ▸ h2.2.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
    have hlt' : L.sweepVal lam u' < L.sweepVal lam v' := h2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in hv'_in
    rcases hu'_in with hu' | hu' <;> rcases hv'_in with hv' | hv'
    · exfalso; rw [hu', hv'] at hlt'; exact lt_irrefl _ hlt'
    · exact Prod.ext hu' hv'
    · exfalso; rw [hu', hv'] at hlt'; linarith
    · exfalso; rw [hu', hv'] at hlt'; exact lt_irrefl _ hlt'
  let ηa (w : E → ℝ) (F G : Finset Point3) : ℝ :=
    let uv := pairUV F G; ωOf w uv.1 uv.2 * (p2 w uv.2 - p2 w uv.1)
  let ηb (w : E → ℝ) (F G : Finset Point3) : ℝ :=
    let uv := pairUV F G; -(ωOf w uv.1 uv.2 * (p1 w uv.2 - p1 w uv.1))
  let ηc (w : E → ℝ) (F G : Finset Point3) : ℝ :=
    let uv := pairUV F G; -(ηa w F G * p1 w uv.1 + ηb w F G * p2 w uv.1)
  let Φa (w : E → ℝ) (F : Finset Point3) : ℝ := ((path F).map (fun pq => ηa w pq.1 pq.2)).sum
  let Φb (w : E → ℝ) (F : Finset Point3) : ℝ := ((path F).map (fun pq => ηb w pq.1 pq.2)).sum
  let Φc (w : E → ℝ) (F : Finset Point3) : ℝ := ((path F).map (fun pq => ηc w pq.1 pq.2)).sum
  let aF' (w : E → ℝ) (F : Finset Point3) : ℝ := Φa w F
  let bF' (w : E → ℝ) (F : Finset Point3) : ℝ := -(Φb w F_b2 + Φc w F_b2) + Φb w F
  let cF' (w : E → ℝ) (F : Finset Point3) : ℝ := Φc w F
  -- Canonical upper facet Fx x ∈ (facets P).erase F₀ containing x ∈ P.vertices
  have hFx_ex : ∀ x ∈ P.vertices, ∃ F ∈ (facets P).erase F₀, x ∈ F := by
    intro x hx
    have h3 := vertex_in_three_facets P h0 hx
    obtain ⟨G₁, hG₁, G₂, hG₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((facets P).filter (fun F => x ∈ F)).card)
    by_cases h1 : G₁ = F₀
    · exact ⟨G₂, Finset.mem_erase.mpr ⟨fun e => hne (h1.trans e.symm), (Finset.mem_filter.mp hG₂).1⟩, (Finset.mem_filter.mp hG₂).2⟩
    · exact ⟨G₁, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hG₁).1⟩, (Finset.mem_filter.mp hG₁).2⟩
  let Fx (x : Point3) : Finset Point3 :=
    if hx : x ∈ P.vertices then Classical.choose (hFx_ex x hx) else F_01
  have hFx_spec : ∀ x ∈ P.vertices, Fx x ∈ (facets P).erase F₀ ∧ x ∈ Fx x := fun x hx => by
    dsimp only [Fx]; rw [dif_pos hx]; exact Classical.choose_spec (hFx_ex x hx)
  let z' (w : E → ℝ) (x : Point3) : ℝ := aF' w (Fx x) * p1 w x + bF' w (Fx x) * p2 w x + cF' w (Fx x)
  -- Values at w₀: aF' w₀ = L.aF, bF' w₀ = L.bF, cF' w₀ = L.cF, z' w₀ x = perspMap L.fr x 2!
  have habc_w0 : ∀ F ∈ (facets P).erase F₀,
      aF' w₀ F = L.aF F ∧ bF' w₀ F = L.bF F ∧ cF' w₀ F = L.cF F := by
    have hc01 : L.cF F_01 = 0 := by
      have h := (L.hup_eq F_01 hF01_er L.b0 (hF₀sub L.hb0)).mpr hb0_F01
      rw [L.hmap_b0, mk3_0, mk3_1, mk3_2] at h; linarith
    have ha01 : L.aF F_01 = 0 := by
      have h := (L.hup_eq F_01 hF01_er L.b1 (hF₀sub L.hb1)).mpr hb1_F01
      rw [L.hmap_b1, mk3_0, mk3_1, mk3_2] at h; linarith
    have hbc2 : L.bF F_b2 + L.cF F_b2 = 0 := by
      have h := (L.hup_eq F_b2 hFb2_er L.b2 (hF₀sub L.hb2)).mpr hb2_Fb2
      rw [L.hmap_b2, mk3_0, mk3_1, mk3_2] at h; linarith
    have hΦ_eq : ∀ F ∈ (facets P).erase F₀,
        Φa w₀ F = L.aF F - L.aF F_01 ∧ Φb w₀ F = L.bF F - L.bF F_01 ∧ Φc w₀ F = L.cF F - L.cF F_01 := by
      intro F hF
      have ha_m : (path F).map (fun pq => ηa w₀ pq.1 pq.2) = (path F).map (fun pq => L.aF pq.2 - L.aF pq.1) := by
        refine List.map_congr_left fun pq hpq => ?_
        obtain ⟨hp1, hp2, hm, u, huV, v, hvV, huv, hpair⟩ := hpath_mem F hF pq hpq
        dsimp only [ηa]; rw [hpairUV_eq huV hvV huv hpair, hωOf_w₀, hp2_w0, hp2_w0]
        exact (hjump pq.1 hp1 pq.2 hp2 hm u huV v hvV huv hpair).1.symm
      have hb_m : (path F).map (fun pq => ηb w₀ pq.1 pq.2) = (path F).map (fun pq => L.bF pq.2 - L.bF pq.1) := by
        refine List.map_congr_left fun pq hpq => ?_
        obtain ⟨hp1, hp2, hm, u, huV, v, hvV, huv, hpair⟩ := hpath_mem F hF pq hpq
        dsimp only [ηb]; rw [hpairUV_eq huV hvV huv hpair, hωOf_w₀, hp1_w0, hp1_w0]
        exact (hjump pq.1 hp1 pq.2 hp2 hm u huV v hvV huv hpair).2.1.symm
      have hc_m : (path F).map (fun pq => ηc w₀ pq.1 pq.2) = (path F).map (fun pq => L.cF pq.2 - L.cF pq.1) := by
        refine List.map_congr_left fun pq hpq => ?_
        obtain ⟨hp1, hp2, hm, u, huV, v, hvV, huv, hpair⟩ := hpath_mem F hF pq hpq
        have hj := hjump pq.1 hp1 pq.2 hp2 hm u huV v hvV huv hpair
        dsimp only [ηc, ηa, ηb]; rw [hpairUV_eq huV hvV huv hpair, hωOf_w₀, hp1_w0, hp1_w0, hp2_w0, hp2_w0]
        rw [← hj.1, ← hj.2.1]; exact hj.2.2.symm
      dsimp only [Φa, Φb, Φc]; rw [ha_m, hb_m, hc_m]
      exact ⟨hpath_tel L.aF F hF, hpath_tel L.bF F hF, hpath_tel L.cF F hF⟩
    intro F hF
    obtain ⟨haF, hbF, hcF⟩ := hΦ_eq F hF
    obtain ⟨_, hb2, hc2⟩ := hΦ_eq F_b2 hFb2_er
    dsimp only [aF', bF', cF']
    exact ⟨by linarith, by linarith, by linarith⟩
  have hz_w0 : ∀ x ∈ P.vertices, z' w₀ x = perspMap L.fr x 2 := by
    intro x hx
    obtain ⟨hFx_er, hxFx⟩ := hFx_spec x hx
    obtain ⟨ha, hb, hc⟩ := habc_w0 (Fx x) hFx_er
    dsimp only [z']; rw [ha, hb, hc, hp1_w0, hp2_w0]
    exact ((L.hup_eq (Fx x) hFx_er x hx).mpr hxFx).symm
  -- Continuity of aF', bF', cF', z' at w₀!
  have hlist_sum_cont : ∀ (l : List (Finset Point3 × Finset Point3)) (f : (E → ℝ) → Finset Point3 × Finset Point3 → ℝ),
      (∀ p ∈ l, ContinuousAt (fun w => f w p) w₀) →
      ContinuousAt (fun w => (l.map (f w)).sum) w₀ := by
    intro l; induction l with
    | nil => intro _ _; simpa using continuousAt_const
    | cons hd tl ih =>
      intro f hf
      have heq : (fun w => ((hd :: tl).map (f w)).sum) = fun w => f w hd + (tl.map (f w)).sum := by
        ext w; simp
      rw [heq]
      exact (hf hd (List.mem_cons_self ..)).add (ih f fun p hp => hf p (List.mem_cons_of_mem _ hp))
  have hηa_cont : ∀ F G, ContinuousAt (fun w => ηa w F G) w₀ := fun F G =>
    (hωOf_cont _ _).continuousAt.mul ((hp2_cont _).sub (hp2_cont _))
  have hηb_cont : ∀ F G, ContinuousAt (fun w => ηb w F G) w₀ := fun F G =>
    ((hωOf_cont _ _).continuousAt.mul ((hp1_cont _).sub (hp1_cont _))).neg
  have hηc_cont : ∀ F G, ContinuousAt (fun w => ηc w F G) w₀ := fun F G =>
    (((hηa_cont F G).mul (hp1_cont _)).add ((hηb_cont F G).mul (hp2_cont _))).neg
  have haF'_cont : ∀ F, ContinuousAt (fun w => aF' w F) w₀ := fun F =>
    hlist_sum_cont (path F) (fun w pq => ηa w pq.1 pq.2) fun pq _ => hηa_cont pq.1 pq.2
  have hbF'_cont : ∀ F, ContinuousAt (fun w => bF' w F) w₀ := fun F =>
    (((hlist_sum_cont (path F_b2) (fun w pq => ηb w pq.1 pq.2) fun pq _ => hηb_cont pq.1 pq.2).add
      (hlist_sum_cont (path F_b2) (fun w pq => ηc w pq.1 pq.2) fun pq _ => hηc_cont pq.1 pq.2)).neg).add
      (hlist_sum_cont (path F) (fun w pq => ηb w pq.1 pq.2) fun pq _ => hηb_cont pq.1 pq.2)
  have hcF'_cont : ∀ F, ContinuousAt (fun w => cF' w F) w₀ := fun F =>
    hlist_sum_cont (path F) (fun w pq => ηc w pq.1 pq.2) fun pq _ => hηc_cont pq.1 pq.2
  have hz'_cont : ∀ x, ContinuousAt (fun w => z' w x) w₀ := fun x =>
    (((haF'_cont (Fx x)).mul (hp1_cont x)).add ((hbF'_cont (Fx x)).mul (hp2_cont x))).add (hcF'_cont (Fx x))
  -- Exactness of the lifted planes for ANY w with (M w).det ≠ 0!
  have hexact_planes : ∀ (w : E → ℝ), (M w).det ≠ 0 →
      (∀ F ∈ (facets P).erase F₀, ∀ x ∈ F,
        aF' w F * p1 w x + bF' w F * p2 w x + cF' w F = z' w x) ∧
      (∀ x ∈ F₀, z' w x = 0) := by
    intro w hdet
    have heq1 : ∀ v ∈ P.vertices, v ∉ F₀ → ∑ u ∈ P.vertices, ωOf w v u * (p1 w u - p1 w v) = 0 :=
      htutte_solve w hdet (fun u => (L.proj u).1)
    have heq2 : ∀ v ∈ P.vertices, v ∉ F₀ → ∑ u ∈ P.vertices, ωOf w v u * (p2 w u - p2 w v) = 0 :=
      htutte_solve w hdet (fun u => (L.proj u).2)
    -- Zero-curl for ηa w, ηb w, ηc w at every v ∈ P.vertices \ F₀!
    have hcurl_aux : ∀ v ∈ P.vertices, v ∉ F₀ →
        ∀ (f : Point3 → ℝ), (∑ u ∈ P.vertices, ωOf w v u * (f u - f v) = 0) →
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}),
            ωOf w (pairUV p.1 p.2).1 (pairUV p.1 p.2).2 * (f (pairUV p.1 p.2).2 - f (pairUV p.1 p.2).1)) =
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}),
            ωOf w (pairUV p.1 p.2).1 (pairUV p.1 p.2).2 * (f (pairUV p.1 p.2).2 - f (pairUV p.1 p.2).1)) := by
      intro v hv hvF0 f hf0
      let UL := P.vertices.filter (fun u => L.sweepVal lam u < L.sweepVal lam v ∧ 0 < ω u v)
      let UR := P.vertices.filter (fun u => L.sweepVal lam v < L.sweepVal lam u ∧ 0 < ω v u)
      have hLHS : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}),
            ωOf w (pairUV p.1 p.2).1 (pairUV p.1 p.2).2 * (f (pairUV p.1 p.2).2 - f (pairUV p.1 p.2).1)) =
          ∑ u ∈ UL, ωOf w u v * (f v - f u) := by
        refine Finset.sum_nbij (fun p => (pairUV p.1 p.2).1) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp_prod, hm, u, huV, huv, hpair⟩ := Finset.mem_filter.mp hp
          rw [hpairUV_eq huV hv huv hpair]
          have hne : u ≠ v := fun e => by rw [e] at huv; exact lt_irrefl _ huv
          have hFG : p.1 ≠ p.2 := fun e => by rw [e] at hm; exact lt_irrefl _ hm
          exact Finset.mem_filter.mpr ⟨huV, huv, (hω_pos_iff u v).mpr ⟨huV, hv, hne,
            p.1, (Finset.mem_product.mp hp_prod).1, p.2, (Finset.mem_product.mp hp_prod).2, hFG, hpair⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp1_prod, hm1, u₁, hu₁, huv₁, hpair₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp2_prod, hm2, u₂, hu₂, huv₂, hpair₂⟩ := Finset.mem_filter.mp hp₂
          dsimp only at heq; rw [hpairUV_eq hu₁ hv huv₁ hpair₁, hpairUV_eq hu₂ hv huv₂ hpair₂] at heq
          dsimp only at heq; subst heq
          have hne : u₁ ≠ v := fun e => by rw [e] at huv₁; exact lt_irrefl _ huv₁
          have hFG1 : p₁.1 ≠ p₁.2 := fun e => by rw [e] at hm1; exact lt_irrefl _ hm1
          exact (L.internal_edge_unique_pair h0 hF₀ lam hinj hu₁ hv hne
            (Finset.mem_product.mp hp1_prod).1 (Finset.mem_product.mp hp1_prod).2 hFG1 hpair₁).2.unique
            ⟨(Finset.mem_product.mp hp1_prod).1, (Finset.mem_product.mp hp1_prod).2, hm1, hpair₁⟩
            ⟨(Finset.mem_product.mp hp2_prod).1, (Finset.mem_product.mp hp2_prod).2, hm2, hpair₂⟩
        · intro u hu
          obtain ⟨huV, huv, hpos⟩ := Finset.mem_filter.mp hu
          obtain ⟨_, _, hne, F, hF, G, hG, hFG, hp⟩ := (hω_pos_iff u v).mp hpos
          obtain ⟨FG, hFG_spec⟩ := (L.internal_edge_unique_pair h0 hF₀ lam hinj huV hv hne hF hG hFG hp).2.exists
          refine ⟨FG, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hFG_spec.1, hFG_spec.2.1⟩,
            hFG_spec.2.2.1, u, huV, huv, hFG_spec.2.2.2⟩, ?_⟩
          dsimp only; rw [hpairUV_eq huV hv huv hFG_spec.2.2.2]
        · intro p hp
          obtain ⟨_, _, u, huV, huv, hpair⟩ := Finset.mem_filter.mp hp
          rw [hpairUV_eq huV hv huv hpair]
      have hRHS : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}),
            ωOf w (pairUV p.1 p.2).1 (pairUV p.1 p.2).2 * (f (pairUV p.1 p.2).2 - f (pairUV p.1 p.2).1)) =
          ∑ u ∈ UR, ωOf w v u * (f u - f v) := by
        refine Finset.sum_nbij (fun p => (pairUV p.1 p.2).2) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp_prod, hm, u, huV, hvu, hpair⟩ := Finset.mem_filter.mp hp
          rw [hpairUV_eq hv huV hvu hpair]
          have hne : v ≠ u := fun e => by rw [e] at hvu; exact lt_irrefl _ hvu
          have hFG : p.1 ≠ p.2 := fun e => by rw [e] at hm; exact lt_irrefl _ hm
          exact Finset.mem_filter.mpr ⟨huV, hvu, (hω_pos_iff v u).mpr ⟨hv, huV, hne,
            p.1, (Finset.mem_product.mp hp_prod).1, p.2, (Finset.mem_product.mp hp_prod).2, hFG, hpair⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp1_prod, hm1, u₁, hu₁, hvu₁, hpair₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp2_prod, hm2, u₂, hu₂, hvu₂, hpair₂⟩ := Finset.mem_filter.mp hp₂
          dsimp only at heq; rw [hpairUV_eq hv hu₁ hvu₁ hpair₁, hpairUV_eq hv hu₂ hvu₂ hpair₂] at heq
          dsimp only at heq; subst heq
          have hne : v ≠ u₁ := fun e => by rw [e] at hvu₁; exact lt_irrefl _ hvu₁
          have hFG1 : p₁.1 ≠ p₁.2 := fun e => by rw [e] at hm1; exact lt_irrefl _ hm1
          exact (L.internal_edge_unique_pair h0 hF₀ lam hinj hv hu₁ hne
            (Finset.mem_product.mp hp1_prod).1 (Finset.mem_product.mp hp1_prod).2 hFG1 hpair₁).2.unique
            ⟨(Finset.mem_product.mp hp1_prod).1, (Finset.mem_product.mp hp1_prod).2, hm1, hpair₁⟩
            ⟨(Finset.mem_product.mp hp2_prod).1, (Finset.mem_product.mp hp2_prod).2, hm2, hpair₂⟩
        · intro u hu
          obtain ⟨huV, hvu, hpos⟩ := Finset.mem_filter.mp hu
          obtain ⟨_, _, hne, F, hF, G, hG, hFG, hp⟩ := (hω_pos_iff v u).mp hpos
          obtain ⟨FG, hFG_spec⟩ := (L.internal_edge_unique_pair h0 hF₀ lam hinj hv huV hne hF hG hFG hp).2.exists
          refine ⟨FG, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hFG_spec.1, hFG_spec.2.1⟩,
            hFG_spec.2.2.1, u, huV, hvu, hFG_spec.2.2.2⟩, ?_⟩
          dsimp only; rw [hpairUV_eq hv huV hvu hFG_spec.2.2.2]
        · intro p hp
          obtain ⟨_, _, u, huV, hvu, hpair⟩ := Finset.mem_filter.mp hp
          rw [hpairUV_eq hv huV hvu hpair]
      rw [hLHS, hRHS]
      have hdisj : Disjoint UR UL := Finset.disjoint_left.mpr fun x h1 h2 => by
        linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
      have hsub : UR ∪ UL ⊆ P.vertices := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hzero : ∀ u ∈ P.vertices, u ∉ UR ∪ UL → ωOf w v u * (f u - f v) = 0 := by
        intro u huV hunot
        have hnot_in : ({v, u} : Finset Point3) ∉ intEdges := by
          intro hmem
          have hpos : 0 < ω v u := by
            obtain ⟨a, _, b, _, hpos', heq⟩ := (Finset.mem_filter.mp hmem).2
            have hab : a ≠ b := ((hω_pos_iff a b).mp hpos').2.2.1
            have hv_in : v ∈ ({a, b} : Finset Point3) := heq ▸ Finset.mem_insert_self v {u}
            have hu_in : u ∈ ({a, b} : Finset Point3) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
            have hvu_ne : v ≠ u := fun e => by
              rw [e, Finset.pair_eq_singleton] at heq
              exact hab ((Finset.mem_singleton.mp (heq.symm ▸ Finset.mem_insert_self a {b})).trans
                (Finset.mem_singleton.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hu_in
            rcases hv_in with rfl | rfl <;> rcases hu_in with rfl | rfl
            · exact (hvu_ne rfl).elim
            · exact hpos'
            · rwa [hω_symm]
            · exact (hvu_ne rfl).elim
          have hvu_ne : v ≠ u := ((hω_pos_iff v u).mp hpos).2.2.1
          rcases lt_or_gt_of_ne (fun e => hvu_ne (hinj hv huV e)) with hlt | hgt
          · exact hunot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV, hlt, hpos⟩))
          · exact hunot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV, hgt, by rwa [hω_symm]⟩))
        dsimp only [ωOf]; rw [dif_neg hnot_in, zero_mul]
      have htot := hf0
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj] at htot
      have hneg : ∑ u ∈ UL, ωOf w v u * (f u - f v) = -(∑ u ∈ UL, ωOf w u v * (f v - f u)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by rw [hωOf_symm w v u]; ring
      linarith
    have hcurl_a : ∀ v ∈ P.vertices, v ∉ F₀ →
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), ηa w p.1 p.2) =
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}), ηa w p.1 p.2) :=
      fun v hv hvF0 => hcurl_aux v hv hvF0 (p2 w) (heq2 v hv hvF0)
    have hcurl_b : ∀ v ∈ P.vertices, v ∉ F₀ →
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), ηb w p.1 p.2) =
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}), ηb w p.1 p.2) := fun v hv hvF0 => by
      dsimp only [ηb]; simp only [Finset.sum_neg_distrib]
      exact congrArg Neg.neg (hcurl_aux v hv hvF0 (p1 w) (heq1 v hv hvF0))
    have hcurl_c : ∀ v ∈ P.vertices, v ∉ F₀ →
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), ηc w p.1 p.2) =
        (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}), ηc w p.1 p.2) := by
      intro v hv hvF0
      have hL : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), ηc w p.1 p.2) =
          -(∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), ηa w p.1 p.2) * p1 w v -
          (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam u < L.sweepVal lam v ∧ FG.1 ∩ FG.2 = {u, v}), ηb w p.1 p.2) * p2 w v := by
        rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨_, _, u, huV, huv, hpair⟩ := Finset.mem_filter.mp hp
        dsimp only [ηc, ηa, ηb]; rw [hpairUV_eq huV hv huv hpair]; ring
      have hR : (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}), ηc w p.1 p.2) =
          -(∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}), ηa w p.1 p.2) * p1 w v -
          (∑ p ∈ ((facets P).erase F₀ ×ˢ (facets P).erase F₀).filter (fun FG =>
            L.sliceSlope lam FG.2 < L.sliceSlope lam FG.1 ∧
            ∃ u ∈ P.vertices, L.sweepVal lam v < L.sweepVal lam u ∧ FG.1 ∩ FG.2 = {v, u}), ηb w p.1 p.2) * p2 w v := by
        rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨_, _, u, huV, hvu, hpair⟩ := Finset.mem_filter.mp hp
        dsimp only [ηc, ηa, ηb]; rw [hpairUV_eq hv huV hvu hpair]; ring
      rw [hL, hR, hcurl_a v hv hvF0, hcurl_b v hv hvF0]
    -- Star constancy at every v ∈ P.vertices!
    have hval_const : ∀ v ∈ P.vertices, ∀ F ∈ (facets P).erase F₀, ∀ G ∈ (facets P).erase F₀,
        v ∈ F → v ∈ G →
        aF' w F * p1 w v + bF' w F * p2 w v + cF' w F =
        aF' w G * p1 w v + bF' w G * p2 w v + cF' w G := by
      intro v hv
      refine hstar v hv (fun F => aF' w F * p1 w v + bF' w F * p2 w v + cF' w F) ?_
      intro F hF G hG hFG ⟨u, huV, huv, hpair⟩
      have hjump_edge : ∀ A ∈ (facets P).erase F₀, ∀ B ∈ (facets P).erase F₀,
          L.sliceSlope lam B < L.sliceSlope lam A → A ∩ B = {u, v} →
          aF' w A * p1 w v + bF' w A * p2 w v + cF' w A =
          aF' w B * p1 w v + bF' w B * p2 w v + cF' w B := by
        intro A hA B hB hmAB hpAB
        have hda := hpath_exact (ηa w) hcurl_a A hA B hB hmAB ⟨u, huV, v, hv, huv, hpAB⟩
        have hdb := hpath_exact (ηb w) hcurl_b A hA B hB hmAB ⟨u, huV, v, hv, huv, hpAB⟩
        have hdc := hpath_exact (ηc w) hcurl_c A hA B hB hmAB ⟨u, huV, v, hv, huv, hpAB⟩
        have hdiff : (aF' w B - aF' w A) * p1 w v + (bF' w B - bF' w A) * p2 w v + (cF' w B - cF' w A) = 0 := by
          have ha' : aF' w B - aF' w A = ηa w A B := hda
          have hb' : bF' w B - bF' w A = ηb w A B := by dsimp only [bF']; linarith
          have hc' : cF' w B - cF' w A = ηc w A B := hdc
          rw [ha', hb', hc']
          rcases lt_or_gt_of_ne (fun e => huv (hinj huV hv e)) with hlt | hgt
          · dsimp only [ηc, ηa, ηb]; rw [hpairUV_eq huV hv hlt hpAB]; ring
          · dsimp only [ηc, ηa, ηb]; rw [hpairUV_eq hv huV hgt (by rw [Finset.pair_comm]; exact hpAB)]; ring
        linarith
      have hne_m := (L.internal_edge_unique_pair h0 hF₀ lam hinj huV hv huv hF hG hFG hpair).1
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exact (hjump_edge G hG F hF hlt (by rw [Finset.inter_comm]; exact hpair)).symm
      · exact hjump_edge F hF G hG hgt hpair
    refine ⟨fun F hF x hxF => ?_, fun x hxF0 => ?_⟩
    · have hxV := ((mem_facets_iff P F).mp (Finset.mem_erase.mp hF).2).1 hxF
      obtain ⟨hFx_er, hxFx⟩ := hFx_spec x hxV
      exact hval_const x hxV F hF (Fx x) hFx_er hxF hxFx
    · have hxV := hF₀sub hxF0
      obtain ⟨hFx_er, hxFx⟩ := hFx_spec x hxV
      rw [hF0_eq] at hxF0; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF0
      have hp_b : ∀ b ∈ F₀, p1 w b = (L.proj b).1 ∧ p2 w b = (L.proj b).2 := fun b hb => by
        have hnotI : b ∉ V_int := fun h => (Finset.mem_sdiff.mp h).2 hb
        dsimp only [p1, p2]; rw [dif_neg hnotI, dif_neg hnotI]; exact ⟨rfl, rfl⟩
      rcases hxF0 with rfl | rfl | rfl
      · rw [show z' w L.b0 = aF' w F_01 * p1 w L.b0 + bF' w F_01 * p2 w L.b0 + cF' w F_01 from
            hval_const L.b0 hxV (Fx L.b0) hFx_er F_01 hF01_er hxFx hb0_F01]
        rw [(hp_b L.b0 L.hb0).1, (hp_b L.b0 L.hb0).2]
        dsimp only [SchlegelLift.proj, aF', bF', cF', Φa, Φb, Φc]
        rw [L.hmap_b0, mk3_0, mk3_1, hpath_01]; simp
      · rw [show z' w L.b1 = aF' w F_01 * p1 w L.b1 + bF' w F_01 * p2 w L.b1 + cF' w F_01 from
            hval_const L.b1 hxV (Fx L.b1) hFx_er F_01 hF01_er hxFx hb1_F01]
        rw [(hp_b L.b1 L.hb1).1, (hp_b L.b1 L.hb1).2]
        dsimp only [SchlegelLift.proj, aF', bF', cF', Φa, Φb, Φc]
        rw [L.hmap_b1, mk3_0, mk3_1, hpath_01]; simp
      · rw [show z' w L.b2 = aF' w F_b2 * p1 w L.b2 + bF' w F_b2 * p2 w L.b2 + cF' w F_b2 from
            hval_const L.b2 hxV (Fx L.b2) hFx_er F_b2 hFb2_er hxFx hb2_Fb2]
        rw [(hp_b L.b2 L.hb2).1, (hp_b L.b2 L.hb2).2]
        dsimp only [SchlegelLift.proj, aF', bF', cF']
        rw [L.hmap_b2, mk3_0, mk3_1]; ring
  -- Now prove HasRatApprox Ptilde!
  intro ε hε
  let δ_target := min ε δ_stab
  have hδ_target : 0 < δ_target := lt_min hε hδ_stab
  -- 1. Open ball around w₀ where (M w).det ≠ 0
  obtain ⟨δ_det, hδ_det, hdet_ok⟩ : ∃ δ > 0, ∀ w : E → ℝ, (∀ e : E, |w e - w₀ e| < δ) → (M w).det ≠ 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hdet_cont.continuousAt (|(M w₀).det|) (abs_pos.mpr hM_det_w0)
    refine ⟨δ, hδ, fun w hw heq => ?_⟩
    have hlt := hball ((dist_pi_lt_iff hδ).mpr hw)
    rw [heq, Real.dist_eq, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  -- 2. Open ball around w₀ where every vertex moves by < δ_target
  have hδ_vert_ex : ∀ x ∈ P.vertices, ∃ δ > 0, ∀ w : E → ℝ, (∀ e : E, |w e - w₀ e| < δ) →
      dist (mk3 (p1 w x) (p2 w x) (z' w x)) (perspMap L.fr x) < δ_target := by
    intro x hx
    have h3 : 0 < δ_target / 3 := div_pos hδ_target (by norm_num)
    obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp (hp1_cont x) (δ_target / 3) h3
    obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp (hp2_cont x) (δ_target / 3) h3
    obtain ⟨δ3, hδ3, h3'⟩ := Metric.continuousAt_iff.mp (hz'_cont x) (δ_target / 3) h3
    refine ⟨min δ1 (min δ2 δ3), lt_min hδ1 (lt_min hδ2 hδ3), fun w hw => ?_⟩
    have e1 := h1 ((dist_pi_lt_iff hδ1).mpr fun e => lt_of_lt_of_le (hw e) (min_le_left _ _))
    have e2 := h2 ((dist_pi_lt_iff hδ2).mpr fun e => lt_of_lt_of_le (hw e) ((min_le_right _ _).trans (min_le_left _ _)))
    have e3 := h3' ((dist_pi_lt_iff hδ3).mpr fun e => lt_of_lt_of_le (hw e) ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hp1_w0, Real.dist_eq] at e1
    rw [hp2_w0, Real.dist_eq] at e2
    rw [hz_w0 x hx, Real.dist_eq] at e3
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hle : Real.sqrt (‖(mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x) 0‖ ^ 2 +
        ‖(mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x) 1‖ ^ 2 +
        ‖(mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x) 2‖ ^ 2) ≤
        |(mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x) 0| +
        |(mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x) 1| +
        |(mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x) 2| := by
      let dv := mk3 (p1 w x) (p2 w x) (z' w x) - perspMap L.fr x
      have hnn : 0 ≤ |dv 0| + |dv 1| + |dv 2| := by
        linarith [abs_nonneg (dv 0), abs_nonneg (dv 1), abs_nonneg (dv 2)]
      refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (dv 0), abs_nonneg (dv 1), abs_nonneg (dv 2)]
    simp only [PiLp.sub_apply, mk3_0, mk3_1, mk3_2] at hle ⊢
    dsimp only [SchlegelLift.proj] at e1 e2
    linarith
  choose δ_v hδ_v hδ_v_ok using hδ_vert_ex
  obtain ⟨δ_V, hδ_V, hδ_V_le⟩ := exists_pos_le_finset_dep P.vertices δ_v hδ_v
  -- 3. Open ball around w₀ where z' w x > 0 for all x ∈ V_int
  have hδ_int_ex : ∀ x ∈ V_int, ∃ δ > 0, ∀ w : E → ℝ, (∀ e : E, |w e - w₀ e| < δ) → 0 < z' w x := by
    intro x hx
    obtain ⟨hxV, hxF0⟩ := Finset.mem_sdiff.mp hx
    have hpos : 0 < z' w₀ x := by rw [hz_w0 x hxV]; exact L.hz_int x hxV hxF0
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hz'_cont x) (z' w₀ x) hpos
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hlt := hball ((dist_pi_lt_iff hδ).mpr hw)
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  choose δ_i hδ_i hδ_i_ok using hδ_int_ex
  obtain ⟨δ_I, hδ_I, hδ_I_le⟩ := exists_pos_le_finset_dep V_int δ_i hδ_i
  -- 4. Open ball around w₀ where strict upper-facet inequalities hold for all F ∈ F_up and x ∈ P.vertices \ F
  let nonInc := ((facets P).erase F₀ ×ˢ P.vertices).filter (fun Fx => Fx.2 ∉ Fx.1)
  have hδ_up_ex : ∀ p ∈ nonInc, ∃ δ > 0, ∀ w : E → ℝ, (∀ e : E, |w e - w₀ e| < δ) →
      z' w p.2 < aF' w p.1 * p1 w p.2 + bF' w p.1 * p2 w p.2 + cF' w p.1 := by
    intro p hp
    obtain ⟨hp_prod, hxnotF⟩ := Finset.mem_filter.mp hp
    obtain ⟨hF, hxV⟩ := Finset.mem_product.mp hp_prod
    let gap (w : E → ℝ) : ℝ := aF' w p.1 * p1 w p.2 + bF' w p.1 * p2 w p.2 + cF' w p.1 - z' w p.2
    have hgap_cont : ContinuousAt gap w₀ :=
      ((((haF'_cont p.1).mul (hp1_cont p.2)).add ((hbF'_cont p.1).mul (hp2_cont p.2))).add (hcF'_cont p.1)).sub (hz'_cont p.2)
    have hgap_pos : 0 < gap w₀ := by
      obtain ⟨ha, hb, hc⟩ := habc_w0 p.1 hF
      dsimp only [gap]
      rw [ha, hb, hc, hp1_w0, hp2_w0, hz_w0 p.2 hxV]
      have hle := L.hup_le p.1 hF p.2 hxV
      have hne : perspMap L.fr p.2 2 ≠ L.aF p.1 * perspMap L.fr p.2 0 + L.bF p.1 * perspMap L.fr p.2 1 + L.cF p.1 :=
        fun h => hxnotF ((L.hup_eq p.1 hF p.2 hxV).mp h)
      dsimp only [SchlegelLift.proj]
      exact sub_pos.mpr (lt_of_le_of_ne hle hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hgap_cont (gap w₀) hgap_pos
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hlt := hball ((dist_pi_lt_iff hδ).mpr hw)
    rw [Real.dist_eq] at hlt
    have : 0 < gap w := by linarith [(abs_lt.mp hlt).1]
    dsimp only [gap] at this; linarith
  choose δ_u hδ_u hδ_u_ok using hδ_up_ex
  obtain ⟨δ_U, hδ_U, hδ_U_le⟩ := exists_pos_le_finset_dep nonInc δ_u hδ_u
  -- Combine all four open balls and pick a rational stress vector w' : E → ℝ!
  let δ_all := min (min δ_det δ_V) (min δ_I δ_U)
  have hδ_all : 0 < δ_all := lt_min (lt_min hδ_det hδ_V) (lt_min hδ_I hδ_U)
  choose w' hw'_rat hw'_near using fun e : E => isRat_near (w₀ e) hδ_all
  have hdet' : (M w').det ≠ 0 := hdet_ok w' fun e =>
    lt_of_lt_of_le (hw'_near e) ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hup_exact, hbase_exact⟩ := hexact_planes w' hdet'
  -- Rationality of aF' w', bF' w', cF' w', z' w'!
  have hη_rat : ∀ F ∈ (facets P).erase F₀, ∀ pq ∈ path F,
      IsRat (ηa w' pq.1 pq.2) ∧ IsRat (ηb w' pq.1 pq.2) ∧ IsRat (ηc w' pq.1 pq.2) := by
    intro F hF pq hpq
    obtain ⟨_, _, _, u, huV, v, hvV, huv, hpair⟩ := hpath_mem F hF pq hpq
    have hpu := hp_rat w' hw'_rat u huV
    have hpv := hp_rat w' hw'_rat v hvV
    have hωr := hωOf_rat w' hw'_rat u v
    have hra : IsRat (ηa w' pq.1 pq.2) := by
      dsimp only [ηa]; rw [hpairUV_eq huV hvV huv hpair]
      exact isRat_mul hωr (isRat_sub hpv.2 hpu.2)
    have hrb : IsRat (ηb w' pq.1 pq.2) := by
      dsimp only [ηb]; rw [hpairUV_eq huV hvV huv hpair]
      exact isRat_neg (isRat_mul hωr (isRat_sub hpv.1 hpu.1))
    have hrc : IsRat (ηc w' pq.1 pq.2) := by
      dsimp only [ηc]; rw [hpairUV_eq huV hvV huv hpair]
      exact isRat_neg (isRat_add (isRat_mul hra hpu.1) (isRat_mul hrb hpu.2))
    exact ⟨hra, hrb, hrc⟩
  have hlist_rat : ∀ (l : List (Finset Point3 × Finset Point3)) (f : Finset Point3 × Finset Point3 → ℝ),
      (∀ pq ∈ l, IsRat (f pq)) → IsRat (l.map f).sum := by
    intro l; induction l with
    | nil => intro _ _; exact isRat_zero
    | cons hd tl ih =>
      intro f hf; simp only [List.map_cons, List.sum_cons]
      exact isRat_add (hf hd (List.mem_cons_self ..)) (ih f fun pq hpq => hf pq (List.mem_cons_of_mem _ hpq))
  have habc_rat : ∀ F ∈ (facets P).erase F₀, IsRat (aF' w' F) ∧ IsRat (bF' w' F) ∧ IsRat (cF' w' F) := by
    intro F hF
    have hΦa : IsRat (Φa w' F) := hlist_rat (path F) _ fun pq hpq => (hη_rat F hF pq hpq).1
    have hΦb : IsRat (Φb w' F) := hlist_rat (path F) _ fun pq hpq => (hη_rat F hF pq hpq).2.1
    have hΦc : IsRat (Φc w' F) := hlist_rat (path F) _ fun pq hpq => (hη_rat F hF pq hpq).2.2
    have hΦb2 : IsRat (Φb w' F_b2) := hlist_rat (path F_b2) _ fun pq hpq => (hη_rat F_b2 hFb2_er pq hpq).2.1
    have hΦc2 : IsRat (Φc w' F_b2) := hlist_rat (path F_b2) _ fun pq hpq => (hη_rat F_b2 hFb2_er pq hpq).2.2
    exact ⟨hΦa, isRat_add (isRat_neg (isRat_add hΦb2 hΦc2)) hΦb, hΦc⟩
  -- Define perturbed vertex map qtilde and facet planes (n', r') on Ptilde!
  let qtilde : Point3 → Point3 := fun u =>
    let x := invPerspMap L.fr u
    mk3 (p1 w' x) (p2 w' x) (z' w' x)
  have hqt_eval : ∀ x ∈ P.vertices, qtilde (perspMap L.fr x) = mk3 (p1 w' x) (p2 w' x) (z' w' x) := fun x hx => by
    dsimp only [qtilde]; rw [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ x hx))]
  let n' : Finset Point3 → Point3 := fun G =>
    if G = F₀.image (perspMap L.fr) then mk3 0 0 (-1)
    else
      let F := G.image (invPerspMap L.fr)
      mk3 (-aF' w' F) (-bF' w' F) 1
  let r' : Finset Point3 → ℝ := fun G =>
    if G = F₀.image (perspMap L.fr) then 0
    else cF' w' (G.image (invPerspMap L.fr))
  have himg_inv : ∀ F ⊆ P.vertices, (F.image (perspMap L.fr)).image (invPerspMap L.fr) = F := by
    intro F hFsub
    rw [Finset.image_image]
    ext x; simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨y, hyF, hyx⟩ => by rw [invPerspMap_perspMap L.fr (ne_of_gt (L.hZ y (hFsub hyF)))] at hyx; rwa [← hyx],
      fun hxF => ⟨x, hxF, invPerspMap_perspMap L.fr (ne_of_gt (L.hZ x (hFsub hxF)))⟩⟩
  have hqt_dist : ∀ u ∈ Ptilde.vertices, dist (qtilde u) u < δ_target := by
    intro u hu
    obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hu
    rw [hqt_eval x hxV]
    exact hδ_v_ok x hxV w' fun e =>
      lt_of_lt_of_le (hw'_near e) (((min_le_left _ _).trans (min_le_right _ _)).trans (hδ_V_le x hxV))
  have hstab_out := hstab qtilde n' r'
    (fun u hu => lt_of_lt_of_le (hqt_dist u hu) (min_le_right _ _))
    (by
      intro G hG
      rw [facets_perspPolyhedron L.fr P L.hZ] at hG
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
      have hFsub := ((mem_facets_iff P F).mp hF).1
      by_cases hFF0 : F = F₀
      · subst F
        dsimp only [n', r']; rw [if_pos rfl, if_pos rfl]
        refine ⟨fun h => by have h2 := congrArg (fun v : Point3 => v 2) h; rw [mk3_2] at h2; change (-1 : ℝ) = 0 at h2; norm_num at h2, fun u hu => ?_, fun u hu huF0 => ?_⟩
        · obtain ⟨x, hxF0, rfl⟩ := Finset.mem_image.mp hu
          rw [hqt_eval x (hF₀sub hxF0), inner3_expand, mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2, hbase_exact x hxF0]
          ring
        · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hu
          have hxnotF0 : x ∉ F₀ := fun h => huF0 (Finset.mem_image_of_mem _ h)
          have hxI : x ∈ V_int := Finset.mem_sdiff.mpr ⟨hxV, hxnotF0⟩
          have hzpos : 0 < z' w' x := hδ_i_ok x hxI w' fun e =>
            lt_of_lt_of_le (hw'_near e) (((min_le_right _ _).trans (min_le_left _ _)).trans (hδ_I_le x hxI))
          rw [hqt_eval x hxV, inner3_expand, mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2]; linarith
      · have hne_img : F.image (perspMap L.fr) ≠ F₀.image (perspMap L.fr) := fun h => by
          have := congrArg (Finset.image (invPerspMap L.fr)) h
          rw [himg_inv F hFsub, himg_inv F₀ hF₀sub] at this; exact hFF0 this
        have hFer : F ∈ (facets P).erase F₀ := Finset.mem_erase.mpr ⟨hFF0, hF⟩
        dsimp only [n', r']; rw [if_neg hne_img, if_neg hne_img, himg_inv F hFsub]
        refine ⟨fun h => by have h2 := congrArg (fun v : Point3 => v 2) h; rw [mk3_2] at h2; change (1 : ℝ) = 0 at h2; norm_num at h2, fun u hu => ?_, fun u hu hunotF => ?_⟩
        · obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hu
          rw [hqt_eval x (hFsub hxF), inner3_expand, mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2]
          linarith [hup_exact F hFer x hxF]
        · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hu
          have hxnotF : x ∉ F := fun h => hunotF (Finset.mem_image_of_mem _ h)
          have hmem_ni : (F, x) ∈ nonInc := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hFer, hxV⟩, hxnotF⟩
          have hlt := hδ_u_ok (F, x) hmem_ni w' fun e =>
            lt_of_lt_of_le (hw'_near e) (((min_le_right _ _).trans (min_le_right _ _)).trans (hδ_U_le (F, x) hmem_ni))
          rw [hqt_eval x hxV, inner3_expand, mk3_0, mk3_1, mk3_2, mk3_0, mk3_1, mk3_2]; linarith)
  refine ⟨qtilde, ?_, hstab_out.1, hstab_out.2, fun u hu => lt_of_lt_of_le (hqt_dist u hu) (min_le_left _ _)⟩
  intro u hu
  obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hu
  rw [hqt_eval x hxV]
  have hp := hp_rat w' hw'_rat x hxV
  have habc := habc_rat (Fx x) (hFx_spec x hxV).1
  have hz : IsRat (z' w' x) :=
    isRat_add (isRat_add (isRat_mul habc.1 hp.1) (isRat_mul habc.2.1 hp.2)) habc.2.2
  intro i; fin_cases i
  · exact hp.1
  · exact hp.2
  · exact hz

end OMA.P_opg_edge_unfolding_convex_polyhedra_R1_H2_R1_H1

open OMA.S_opg_edge_unfolding_convex_polyhedra
open OMA.P_opg_edge_unfolding_convex_polyhedra_R1_H2_R1_H1

/-- Every three-dimensional convex polyhedron can be approximated arbitrarily closely by a
    combinatorially isomorphic convex polyhedron with rational vertex coordinates. -/
theorem OMA.solution :
    OMA.R_opg_edge_unfolding_convex_polyhedra_R1_H2_R1.H1 := by
  intro P _ _ ε hε
  obtain ⟨c₀, hc₀_rat, hc₀_int⟩ := exists_rat_mem_interior P
  let P' := translatePolyhedron P (-c₀)
  have h0 : (0 : Point3) ∈ interior (convexHull ℝ (P'.vertices : Set Point3)) := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc₀_int)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz => ?_⟩)
    have hz' : z + c₀ ∈ convexHull ℝ (P.vertices : Set Point3) := hball (by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : z + c₀ - c₀ = z - 0 := by abel
      rw [heq]; exact hz)
    obtain ⟨w, hw0, hw1, hsum⟩ := mem_convexHull_finset_iff.mp hz'
    rw [mem_convexHull_finset_iff]
    refine ⟨fun u => w (u + c₀), fun u hu => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have heq : v + -c₀ + c₀ = v := by abel
      dsimp only; rw [heq]; exact hw0 v hv
    · rw [← hw1]
      refine Finset.sum_nbij (· + c₀) ?_ ?_ ?_ ?_
      · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        have heq : v + -c₀ + c₀ = v := by abel
        rw [heq]; exact hv
      · intro a _ b _ h; exact add_right_cancel h
      · intro v hv; exact ⟨v + -c₀, Finset.mem_image_of_mem _ hv, by dsimp only; abel⟩
      · intro _ _; rfl
    · have h1 : ∑ u ∈ P'.vertices, w (u + c₀) • u = ∑ v ∈ P.vertices, w v • (v + -c₀) := by
        refine Finset.sum_nbij (· + c₀) ?_ ?_ ?_ ?_
        · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
          have heq : v + -c₀ + c₀ = v := by abel
          rw [heq]; exact hv
        · intro a _ b _ h; exact add_right_cancel h
        · intro v hv; exact ⟨v + -c₀, Finset.mem_image_of_mem _ hv, by dsimp only; abel⟩
        · intro u _; have heq : u + c₀ + -c₀ = u := by abel
          rw [heq]
      rw [h1]
      have hexp : ∑ v ∈ P.vertices, w v • (v + -c₀) =
          (∑ v ∈ P.vertices, w v • v) + (∑ v ∈ P.vertices, w v) • (-c₀) := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => smul_add _ _ _
      rw [hexp, hsum, hw1, one_smul]; abel
  have hP' : HasRatApprox P' := by
    rcases exists_triangle_or_dual_triangle P' h0 with ⟨F₀, hF₀, hF₀_tri⟩ | ⟨K₀, hK₀, hK₀_tri⟩
    · exact hasRatApprox_of_triangular_facet P' h0 hF₀ hF₀_tri
    · exact hasRatApprox_of_dual P' h0
        (hasRatApprox_of_triangular_facet (dualPolyhedron P' h0)
          (zero_mem_interior_dualPolyhedron P' h0) hK₀ hK₀_tri)
  have hP : HasRatApprox P := hasRatApprox_of_translate_rat P (isRat3_neg hc₀_rat) hP'
  obtain ⟨q, hrat, hinj, hQ, hdist⟩ := hP ε hε
  exact ⟨q, ⟨hrat, hinj, hQ⟩, hdist⟩

import OMAReductions.R_wp_voronoi_diagram_R1_H2_R1_H3_R1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.Block

/-
Proof of `wp-voronoi-diagram.R1.H2.R1.H3.R1.H2` (Positive decomposition of the identity by
paired facets of a lattice-tiling parallelohedron).

Author: Xavier Butler (with AI research assistance).

For a centrally symmetric polytope `P₀ = P - c = {z | ∀ i, 2 ⟪n i, z⟫ ≤ ⟪n i, v i⟫}` tiling
`ℝᵈ` by a lattice with paired facets (`z ∈ F_i ⇒ z - v_i ∈ P₀`), we prove the Minkowski–Fubini
identity
  `Vol(P₀) * ⟪e, y⟫ = ∑_{u ∈ U} (Area_{d-1}(F_u) / 2) * ⟪u, e⟫ * ⟪v_u, y⟫`
for every unit vector `e` and every `y ∈ ℝᵈ`, by slicing `P₀` parallel to `e` via Fubini's
theorem, projecting the upper and lower facets onto `e⊥` with exact Jacobian `|⟪u, e⟫|`, and
applying central symmetry of each facet around `(1/2) • v_u`. Grouping duplicate unit normals
yields strictly positive weights `w i > 0` with `∑ i, (w i * ⟪n i, x⟫) • v i = x`.
-/

namespace VoronoiH2Proof

open Set MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Topology ENNReal

section LinearAlgebraHelpers

variable {m₀ : ℕ}

private abbrev E (m₀ : ℕ) := EuclideanSpace ℝ (Fin (m₀ + 1))
private abbrev E' (m₀ : ℕ) := EuclideanSpace ℝ (Fin m₀)

private noncomputable def e0 (m₀ : ℕ) : E m₀ :=
  EuclideanSpace.single (0 : Fin (m₀ + 1)) (1 : ℝ)

private lemma norm_e0 (m₀ : ℕ) : ‖e0 m₀‖ = 1 := by
  simp [e0, PiLp.norm_single]

private lemma inner_e0_right (x : E m₀) : ⟪x, e0 m₀⟫ = x 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

private lemma inner_e0_left (x : E m₀) : ⟪e0 m₀, x⟫ = x 0 := by
  rw [real_inner_comm, inner_e0_right]

/-- Householder reflection sending `e0 m₀` to any unit vector `u : E m₀`. -/
private noncomputable def householderFun (u : E m₀) (x : E m₀) : E m₀ :=
  if u = e0 m₀ then x
  else x - (2 * ⟪u - e0 m₀, x⟫ / ‖u - e0 m₀‖ ^ 2) • (u - e0 m₀)

private lemma householderFun_add (u x y : E m₀) :
    householderFun u (x + y) = householderFun u x + householderFun u y := by
  unfold householderFun
  split_ifs
  · rfl
  · rw [inner_add_right]
    simp only [mul_add, add_div, add_smul]
    abel

private lemma householderFun_smul (u : E m₀) (r : ℝ) (x : E m₀) :
    householderFun u (r • x) = r • householderFun u x := by
  unfold householderFun
  split_ifs
  · rfl
  · rw [real_inner_smul_right, smul_sub (r := r) (x := x), smul_smul]
    congr 2
    ring

private lemma householderFun_invol (u x : E m₀) :
    householderFun u (householderFun u x) = x := by
  unfold householderFun
  split_ifs with h
  · rfl
  · have ha : ‖u - e0 m₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have ha2 : ‖u - e0 m₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hinner : ⟪u - e0 m₀, u - e0 m₀⟫ = ‖u - e0 m₀‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [inner_sub_right, real_inner_smul_right, hinner]
    have hcoeff :
        2 * (⟪u - e0 m₀, x⟫ - 2 * ⟪u - e0 m₀, x⟫ / ‖u - e0 m₀‖ ^ 2 * ‖u - e0 m₀‖ ^ 2) /
          ‖u - e0 m₀‖ ^ 2 = -(2 * ⟪u - e0 m₀, x⟫ / ‖u - e0 m₀‖ ^ 2) := by
      field_simp [ha2]
      ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderFun_norm (u x : E m₀) :
    ‖householderFun u x‖ = ‖x‖ := by
  unfold householderFun
  split_ifs with h
  · rfl
  · have ha : ‖u - e0 m₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have ha2 : ‖u - e0 m₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hsq : ‖x - (2 * ⟪u - e0 m₀, x⟫ / ‖u - e0 m₀‖ ^ 2) • (u - e0 m₀)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm x (u - e0 m₀)]
      field_simp [ha2]
      ring
    nlinarith [norm_nonneg (x - (2 * ⟪u - e0 m₀, x⟫ / ‖u - e0 m₀‖ ^ 2) • (u - e0 m₀)),
      norm_nonneg x]

private lemma householderFun_e0 {u : E m₀} (hu : ‖u‖ = 1) :
    householderFun u (e0 m₀) = u := by
  unfold householderFun
  split_ifs with h
  · exact h.symm
  · have ha : ‖u - e0 m₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have ha2 : ‖u - e0 m₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hsq : ‖u - e0 m₀‖ ^ 2 = 2 - 2 * ⟪u, e0 m₀⟫ := by
      rw [norm_sub_sq_real, hu, norm_e0]
      ring
    have hdot : ⟪u - e0 m₀, e0 m₀⟫ = ⟪u, e0 m₀⟫ - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_e0, one_pow]
    have hcoeff : 2 * ⟪u - e0 m₀, e0 m₀⟫ / ‖u - e0 m₀‖ ^ 2 = -1 := by
      rw [hdot, hsq]
      have hne : 2 - 2 * ⟪u, e0 m₀⟫ ≠ 0 := hsq ▸ ha2
      rw [div_eq_iff hne]
      ring
    rw [hcoeff, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

/-- Householder linear isometry equivalence sending `e0 m₀` to `u`. -/
private noncomputable def householder (u : E m₀) : E m₀ ≃ₗᵢ[ℝ] E m₀ where
  toFun := householderFun u
  invFun := householderFun u
  map_add' := householderFun_add u
  map_smul' := householderFun_smul u
  left_inv := householderFun_invol u
  right_inv := householderFun_invol u
  norm_map' := householderFun_norm u

private lemma householder_e0 {u : E m₀} (hu : ‖u‖ = 1) :
    householder u (e0 m₀) = u :=
  householderFun_e0 hu

/-- Coordinate splitting `E m₀ ≃ₗ[ℝ] ℝ × E' m₀` preserving Lebesgue measure. -/
private def splitFun (x : E m₀) : ℝ × E' m₀ :=
  (x 0, WithLp.toLp 2 (Fin.tail x.ofLp))

private def mergeFun (p : ℝ × E' m₀) : E m₀ :=
  WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)

private lemma merge_split (x : E m₀) : mergeFun (x 0, (splitFun x).2) = x := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private lemma mergeFun_zero_add (w₁ w₂ : E' m₀) :
    mergeFun (0, w₁ + w₂) = mergeFun (0, w₁) + mergeFun (0, w₂) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mergeFun]
  | succ j => rfl

private lemma mergeFun_zero_smul (r : ℝ) (w : E' m₀) :
    mergeFun (0, r • w) = r • mergeFun (0, w) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mergeFun]
  | succ j => rfl

private lemma mergeFun_zero_neg (w : E' m₀) :
    mergeFun (0, -w) = -mergeFun (0, w) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mergeFun]
  | succ j => rfl

private def splitLinearEquiv (m₀ : ℕ) : E m₀ ≃ₗ[ℝ] ℝ × E' m₀ where
  toFun := splitFun
  invFun := mergeFun
  left_inv x := merge_split x
  right_inv p := by
    rcases p with ⟨t, w⟩
    ext
    · rfl
    · rfl
  map_add' x y := by
    ext
    · rfl
    · rfl
  map_smul' r x := by
    ext
    · rfl
    · rfl

private noncomputable def splitMeasurableEquiv (m₀ : ℕ) : E m₀ ≃ᵐ ℝ × E' m₀ :=
  (splitLinearEquiv m₀).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma mergeFun_eq_add_smul (t : ℝ) (w : E' m₀) :
    mergeFun (t, w) = mergeFun (0, w) + t • e0 m₀ := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mergeFun, e0]
  | succ j => simp [mergeFun, e0]

private lemma inner_e0_merge_zero (w : E' m₀) :
    ⟪e0 m₀, mergeFun (0, w)⟫ = 0 := by
  rw [inner_e0_left]
  rfl

private lemma norm_merge_zero (w : E' m₀) :
    ‖mergeFun (0, w)‖ = ‖w‖ := by
  have h1 : ‖mergeFun (0, w)‖ ^ 2 = ∑ i : Fin (m₀ + 1), ‖(mergeFun (0, w)) i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have h2 : ‖w‖ ^ 2 = ∑ i : Fin m₀, ‖w i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  have hsum : ∑ i : Fin (m₀ + 1), ‖(mergeFun (0, w)) i‖ ^ 2 = ∑ i : Fin m₀, ‖w i‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [mergeFun]
  nlinarith [norm_nonneg (mergeFun (0, w)), norm_nonneg w]

private lemma measurePreserving_split (m₀ : ℕ) :
    MeasurePreserving (splitMeasurableEquiv m₀) volume volume := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (m₀ + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m₀ + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₀ + 1) => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m₀ + 1) => ℝ) 0
  have h3 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin m₀ → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m₀))
  have hcomp := (h3.comp h2).comp h1
  have hfun : (splitMeasurableEquiv m₀ : E m₀ → ℝ × E' m₀) =
      (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin m₀ → ℝ))) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₀ + 1) => ℝ) 0) ∘
      (@WithLp.ofLp 2 (Fin (m₀ + 1) → ℝ)) := by
    funext x
    ext
    · rfl
    · rfl
  rw [hfun]
  exact hcomp

private lemma measurePreserving_merge (m₀ : ℕ) :
    MeasurePreserving (splitMeasurableEquiv m₀).symm volume volume :=
  (measurePreserving_split m₀).symm (splitMeasurableEquiv m₀)

/-- Linear map `E' → E'` obtained by restricting `Q` to `e0⊥` and projecting to `e0⊥`. -/
private noncomputable def projBlock (Q : E m₀ ≃ₗᵢ[ℝ] E m₀) : E' m₀ →ₗ[ℝ] E' m₀ where
  toFun w := (splitFun (Q (mergeFun (0, w)))).2
  map_add' x y := by
    rw [mergeFun_zero_add, map_add]
    rfl
  map_smul' r x := by
    rw [mergeFun_zero_smul, map_smul]
    rfl

private lemma abs_det_linearIsometryEquiv (Q : E m₀ ≃ₗᵢ[ℝ] E m₀) :
    |LinearMap.det Q.toLinearMap| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin (m₀ + 1)) ℝ).toBasis
  let A := LinearMap.toMatrix b b Q.toLinearMap
  have hdet : A.det = LinearMap.det Q.toLinearMap := LinearMap.det_toMatrix b Q.toLinearMap
  have horth : A.transpose * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∀ k l : Fin (m₀ + 1), A k l = (Q (b l)) k := by
      intro k l
      simp [A, b, LinearMap.toMatrix_apply]
    simp_rw [Matrix.transpose_apply, hcol]
    have hinner : ∑ k : Fin (m₀ + 1), (Q (b i)) k * (Q (b j)) k = ⟪Q (b i), Q (b j)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [mul_comm]
    rw [hinner, Q.inner_map_map]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hsq : A.det ^ 2 = 1 := by
    have := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith
  rw [← hdet]
  have habs : |A.det| ^ 2 = 1 := by rw [sq_abs, hsq]
  nlinarith [abs_nonneg A.det]

private lemma abs_det_projBlock (Q : E m₀ ≃ₗᵢ[ℝ] E m₀) :
    |LinearMap.det (projBlock Q)| = |⟪Q (e0 m₀), e0 m₀⟫| := by
  let eSplit : Fin (m₀ + 1) ≃ Unit ⊕ Fin m₀ :=
    { toFun := fun i => Fin.cases (Sum.inl ()) Sum.inr i
      invFun := fun s => Sum.elim (fun _ => 0) Fin.succ s
      left_inv := fun i => by cases i using Fin.cases <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | j <;> rfl }
  let bE : Module.Basis (Unit ⊕ Fin m₀) ℝ (E m₀) :=
    (EuclideanSpace.basisFun (Fin (m₀ + 1)) ℝ).toBasis.reindex eSplit
  let bE' : Module.Basis (Fin m₀) ℝ (E' m₀) :=
    (EuclideanSpace.basisFun (Fin m₀) ℝ).toBasis
  have hbE_inl : bE (Sum.inl ()) = e0 m₀ := by
    ext i
    simp [bE, eSplit, e0, EuclideanSpace.basisFun_apply]
  have hbE_inr : ∀ j : Fin m₀, bE (Sum.inr j) = mergeFun (0, bE' j) := by
    intro j
    ext i
    cases i using Fin.cases with
    | zero =>
      simp [bE, eSplit, mergeFun, EuclideanSpace.basisFun_apply]
    | succ k =>
      simp [bE, bE', eSplit, mergeFun, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hbE_repr_inl : ∀ x : E m₀, bE.repr x (Sum.inl ()) = x 0 := by
    intro x
    change (EuclideanSpace.basisFun (Fin (m₀ + 1)) ℝ).toBasis.repr x (eSplit.symm (Sum.inl ())) = x 0
    simp [eSplit]
  have hbE_repr_inr : ∀ (x : E m₀) (j : Fin m₀), bE.repr x (Sum.inr j) = x j.succ := by
    intro x j
    change (EuclideanSpace.basisFun (Fin (m₀ + 1)) ℝ).toBasis.repr x (eSplit.symm (Sum.inr j)) = x j.succ
    simp [eSplit]
  let M : E m₀ →ₗ[ℝ] E m₀ :=
    { toFun := fun x => (x 0) • e0 m₀ + Q (x - (x 0) • e0 m₀)
      map_add' := fun x y => by
        have hsub : (x + y) - ((x + y) 0) • e0 m₀ =
            (x - (x 0) • e0 m₀) + (y - (y 0) • e0 m₀) := by
          simp [add_smul]; abel
        rw [hsub, map_add]
        simp [add_smul]; abel
      map_smul' := fun r x => by
        have hsub : r • x - ((r • x) 0) • e0 m₀ = r • (x - (x 0) • e0 m₀) := by
          simp [smul_sub, smul_smul]
        rw [hsub, map_smul]
        simp [smul_add, smul_smul] }
  have hM_e0 : M (e0 m₀) = e0 m₀ := by
    change ((e0 m₀) 0) • e0 m₀ + Q (e0 m₀ - ((e0 m₀) 0) • e0 m₀) = e0 m₀
    have h0 : (e0 m₀) 0 = 1 := by simp [e0]
    rw [h0, one_smul, sub_self, map_zero, add_zero]
  have hM_inr : ∀ j : Fin m₀, M (bE (Sum.inr j)) = Q (mergeFun (0, bE' j)) := by
    intro j
    rw [hbE_inr j]
    change ((mergeFun (0, bE' j)) 0) • e0 m₀ +
      Q (mergeFun (0, bE' j) - ((mergeFun (0, bE' j)) 0) • e0 m₀) = Q (mergeFun (0, bE' j))
    have h0 : (mergeFun (0, bE' j)) 0 = 0 := rfl
    rw [h0, zero_smul, zero_add, sub_zero]
  have hdetM : LinearMap.det M = LinearMap.det (projBlock Q) := by
    rw [← LinearMap.det_toMatrix bE M, ← LinearMap.det_toMatrix bE' (projBlock Q)]
    let B : Matrix Unit (Fin m₀) ℝ := Matrix.of fun _ j => (Q (mergeFun (0, bE' j))) 0
    let D : Matrix (Fin m₀) (Fin m₀) ℝ := LinearMap.toMatrix bE' bE' (projBlock Q)
    have hmat : LinearMap.toMatrix bE bE M = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B 0 D := by
      ext r c
      rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j
      · rw [LinearMap.toMatrix_apply, hbE_inl, hM_e0, hbE_repr_inl]
        simp [e0]
      · rw [LinearMap.toMatrix_apply, hM_inr, hbE_repr_inl]
        rfl
      · rw [LinearMap.toMatrix_apply, hbE_inl, hM_e0, hbE_repr_inr]
        simp [e0]
      · rw [LinearMap.toMatrix_apply, hM_inr, hbE_repr_inr]
        simp [D, LinearMap.toMatrix_apply, bE', projBlock, splitFun, Fin.tail]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdetQM : LinearMap.det (Q.symm.toLinearMap.comp M) = ⟪Q (e0 m₀), e0 m₀⟫ := by
    rw [← LinearMap.det_toMatrix bE (Q.symm.toLinearMap.comp M)]
    let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (Q.symm (e0 m₀)) 0
    let C : Matrix (Fin m₀) Unit ℝ := Matrix.of fun i _ => (Q.symm (e0 m₀)) i.succ
    have hmat : LinearMap.toMatrix bE bE (Q.symm.toLinearMap.comp M) =
        Matrix.fromBlocks A 0 C (1 : Matrix (Fin m₀) (Fin m₀) ℝ) := by
      ext r c
      rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j
      · rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hbE_inl, hM_e0, hbE_repr_inl]
        rfl
      · rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hM_inr, hbE_repr_inl]
        simp [mergeFun]
      · rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hbE_inl, hM_e0, hbE_repr_inr]
        rfl
      · rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hM_inr, hbE_repr_inr]
        change (Q.symm (Q (mergeFun (0, bE' j)))) i.succ = (1 : Matrix (Fin m₀) (Fin m₀) ℝ) i j
        rw [Q.symm_apply_apply]
        simp [mergeFun, bE', EuclideanSpace.basisFun_apply, Pi.single_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_unique]
    have hA : A () () = ⟪Q.symm (e0 m₀), e0 m₀⟫ := by
      simp [A, inner_e0_right]
    rw [hA]
    have hsym := Q.inner_map_map (Q.symm (e0 m₀)) (e0 m₀)
    simp only [LinearIsometryEquiv.apply_symm_apply] at hsym
    rw [← hsym, real_inner_comm]
  have hmul : LinearMap.det (Q.symm.toLinearMap.comp M) =
      LinearMap.det Q.symm.toLinearMap * LinearMap.det M := LinearMap.det_comp _ _
  have hQsymm : |LinearMap.det Q.symm.toLinearMap| = 1 := abs_det_linearIsometryEquiv Q.symm
  rw [← hdetM]
  calc
    |LinearMap.det M| = |LinearMap.det Q.symm.toLinearMap| * |LinearMap.det M| := by
      rw [hQsymm, one_mul]
    _ = |LinearMap.det Q.symm.toLinearMap * LinearMap.det M| := (abs_mul _ _).symm
    _ = |LinearMap.det (Q.symm.toLinearMap.comp M)| := by rw [← hmul]
    _ = |⟪Q (e0 m₀), e0 m₀⟫| := by rw [hdetQM]

end LinearAlgebraHelpers

section PolytopeAndMeasure

variable {m₀ : ℕ}

private lemma affine_hyperplane_measure_zero (L : E' m₀ →ₗ[ℝ] ℝ) (hL : L ≠ 0) (α : ℝ) :
    volume {w : E' m₀ | L w = α} = 0 := by
  by_cases hne : ({w : E' m₀ | L w = α} : Set (E' m₀)).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hw₀' : L w₀ = α := hw₀
    have hsub : {w : E' m₀ | L w = α} = (fun z => (-w₀) + z) ⁻¹' (LinearMap.ker L : Set (E' m₀)) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        map_add, map_neg, hw₀']
      constructor <;> intro h <;> linarith
    rw [hsub, MeasureTheory.measure_preimage_add]
    apply Measure.addHaar_submodule volume (LinearMap.ker L)
    intro htop
    apply hL
    ext w
    have : w ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp this
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Change of variables for an affine map `w ↦ a + T w` with `T : E' m₀ →ₗ[ℝ] E' m₀`, `det T ≠ 0`. -/
private lemma setIntegral_image_affine {T : E' m₀ →ₗ[ℝ] E' m₀} (hT : LinearMap.det T ≠ 0)
    (a : E' m₀) {s : Set (E' m₀)} (hs : MeasurableSet s)
    (g : E' m₀ → ℝ) (hg : Continuous g) :
    ∫ w in (fun z => a + T z) '' s, g w = |LinearMap.det T| * ∫ z in s, g (a + T z) := by
  have hT_unit : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hT)
  obtain ⟨uT, huT⟩ := hT_unit
  let Tinv : E' m₀ →ₗ[ℝ] E' m₀ := uT.inv
  let eT : E' m₀ ≃ₗ[ℝ] E' m₀ := LinearEquiv.ofLinearMap T Tinv
    (by rw [← huT]; exact uT.mul_inv) (by rw [← huT]; exact uT.inv_mul)
  have hT_eq_eT : (T : E' m₀ → E' m₀) = eT := rfl
  have hT_inj : Function.Injective T := eT.injective
  have hTs : MeasurableSet (T '' s) := by
    rw [hT_eq_eT]
    exact eT.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs
  have hadd_eq : (fun z => a + T z) '' s = (fun y => a + y) '' (T '' s) := by
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [hadd_eq]
  have hadd_int : ∫ w in (fun y => a + y) '' (T '' s), g w = ∫ y in T '' s, g (a + y) := by
    have hpre : (fun y => a + y) ⁻¹' ((fun y => a + y) '' (T '' s)) = T '' s :=
      Set.preimage_image_eq (T '' s) (add_right_injective a)
    have hmp : MeasurePreserving (fun y : E' m₀ => a + y) volume volume :=
      MeasureTheory.measurePreserving_add_left volume a
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.addLeft a).measurableEmbedding g
      ((fun y => a + y) '' (T '' s))
    rw [hpre] at h
    exact h.symm
  rw [hadd_int]
  have hmap : Measure.map T volume = ENNReal.ofReal |(LinearMap.det T)⁻¹| • (volume : Measure (E' m₀)) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT
  have hpre : T ⁻¹' (T '' s) = s := Set.preimage_image_eq s hT_inj
  have hcont_g : Continuous (fun y => g (a + y)) := hg.comp (continuous_const.add continuous_id)
  have hint := setIntegral_map (μ := volume) hTs hcont_g.aestronglyMeasurable
    (T.continuous_of_finiteDimensional.measurable.aemeasurable)
  rw [hpre, hmap, Measure.restrict_smul, MeasureTheory.integral_smul_measure] at hint
  have hpos : 0 < |(LinearMap.det T)⁻¹| := abs_pos.mpr (inv_ne_zero hT)
  have hsmul : (ENNReal.ofReal |(LinearMap.det T)⁻¹|).toReal = |(LinearMap.det T)⁻¹| :=
    ENNReal.toReal_ofReal hpos.le
  rw [hsmul, smul_eq_mul] at hint
  have hmul := congrArg (fun r : ℝ => |LinearMap.det T| * r) hint
  rw [← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hT), one_mul] at hmul
  exact hmul

/-- Finite sum of set integrals over measurable sets with measure-zero pairwise intersections. -/
private lemma setIntegral_biUnion_ae_disjoint {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (S : ι → Set (E' m₀)) (f : E' m₀ → ℝ)
    (hmeas : ∀ i ∈ I, MeasurableSet (S i))
    (hint : ∀ i ∈ I, IntegrableOn f (S i) volume)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → volume (S i ∩ S j) = 0) :
    ∫ w in (⋃ i ∈ I, S i), f w = ∑ i ∈ I, ∫ w in S i, f w := by
  induction I using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hmeas_s : MeasurableSet (⋃ i ∈ s, S i) :=
      Finset.measurableSet_biUnion s (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
    have hint_a : IntegrableOn f (S a) volume := hint a (Finset.mem_insert_self a s)
    have hint_s : IntegrableOn f (⋃ i ∈ s, S i) volume := by
      rw [integrableOn_finset_iUnion]
      exact fun i hi => hint i (Finset.mem_insert_of_mem hi)
    have hdisj_as : AEDisjoint volume (S a) (⋃ i ∈ s, S i) := by
      change volume (S a ∩ ⋃ i ∈ s, S i) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).mpr fun i hi =>
        hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, S i) = S a ∪ (⋃ i ∈ s, S i) := by
      ext w; simp
    rw [hunion, MeasureTheory.setIntegral_union₀ hdisj_as hmeas_s.nullMeasurableSet hint_a hint_s,
      Finset.sum_insert ha, ih]
    · exact fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
    · exact fun i hi => hint i (Finset.mem_insert_of_mem hi)
    · exact fun i hi j hj hij =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

/-- Integral of an odd linear function over a centrally symmetric measurable set vanishes. -/
private lemma setIntegral_neg_symm_eq_zero {s : Set (E' m₀)}
    (hsym : ∀ w, w ∈ s ↔ -w ∈ s) (L : E' m₀ →ₗ[ℝ] ℝ) :
    ∫ w in s, L w = 0 := by
  have hmp : MeasurePreserving (fun w : E' m₀ => -w) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := E' m₀)).measurePreserving
  have hpre : (fun w : E' m₀ => -w) ⁻¹' s = s := by
    ext w; exact (hsym w).symm
  have h1 : ∫ w in s, L w = ∫ w in s, L (-w) := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (E' m₀)).measurableEmbedding L s
    rw [hpre] at h
    exact h.symm
  have h2 : ∫ w in s, L (-w) = -(∫ w in s, L w) := by
    simp_rw [map_neg]
    exact integral_neg _
  linarith

private lemma continuous_finset_inf' {ι : Type*} [DecidableEq ι]
    (f : ι → E' m₀ → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∀ (S : Finset ι) (hS : S.Nonempty), Continuous (fun w => S.inf' hS (fun i => f i w)) := by
  intro S
  induction S using Finset.induction with
  | empty => intro hS; exact (Finset.not_nonempty_empty hS).elim
  | @insert a s _ ih =>
    intro hS
    by_cases hs : s.Nonempty
    · have heq : (fun w => (insert a s).inf' hS (fun i => f i w)) =
          (fun w => min (f a w) (s.inf' hs (fun i => f i w))) := by
        ext w; exact Finset.inf'_insert hs (fun i => f i w)
      rw [heq]; exact (hf a).min (ih hs)
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      have heq : (fun w => (insert a s).inf' hS (fun i => f i w)) = f a := by
        ext w
        have h1 : insert a s = {a} := by rw [hse]; rfl
        have h2 : (insert a s).inf' hS (fun i => f i w) = ({a} : Finset ι).inf' (by simp) (fun i => f i w) := by
          congr 1
        rw [h2, Finset.inf'_singleton]
      rw [heq]; exact hf a

private lemma continuous_finset_sup' {ι : Type*} [DecidableEq ι]
    (f : ι → E' m₀ → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∀ (S : Finset ι) (hS : S.Nonempty), Continuous (fun w => S.sup' hS (fun i => f i w)) := by
  intro S
  induction S using Finset.induction with
  | empty => intro hS; exact (Finset.not_nonempty_empty hS).elim
  | @insert a s _ ih =>
    intro hS
    by_cases hs : s.Nonempty
    · have heq : (fun w => (insert a s).sup' hS (fun i => f i w)) =
          (fun w => max (f a w) (s.sup' hs (fun i => f i w))) := by
        ext w; exact Finset.sup'_insert hs (fun i => f i w)
      rw [heq]; exact (hf a).max (ih hs)
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      have heq : (fun w => (insert a s).sup' hS (fun i => f i w)) = f a := by
        ext w
        have h1 : insert a s = {a} := by rw [hse]; rfl
        have h2 : (insert a s).sup' hS (fun i => f i w) = ({a} : Finset ι).sup' (by simp) (fun i => f i w) := by
          congr 1
        rw [h2, Finset.sup'_singleton]
      rw [heq]; exact hf a

end PolytopeAndMeasure

section FacetDeduplication

variable {m₀ m : ℕ}

private lemma unit_perp_strict {u : Fin m → E m₀} {h : Fin m → ℝ}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    {P0 : Set (E m₀)} (hP0_u : ∀ z : E m₀, z ∈ P0 ↔ ∀ k, ⟪u k, z⟫ ≤ h k)
    {i k : Fin m} {q : E m₀} {r : ℝ} (hr : 0 < r)
    (hball : ∀ y : E m₀, ⟪u i, y⟫ = 0 → ‖y‖ < r → q + y ∈ P0)
    (hne1 : u k ≠ u i) (hne2 : u k ≠ -u i) :
    ⟪u k, q⟫ < h k := by
  let y : E m₀ := u k - ⟪u i, u k⟫ • u i
  have hy_perp : ⟪u i, y⟫ = 0 := by
    simp [y, inner_sub_right, real_inner_smul_right, hu_norm i]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have huk : u k = ⟪u i, u k⟫ • u i := sub_eq_zero.mp hy0
    have hnorm1 : |⟪u i, u k⟫| = 1 := by
      have := congrArg norm huk
      rw [hu_norm k, norm_smul, Real.norm_eq_abs, hu_norm i, mul_one] at this
      exact this.symm
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm1 with h1 | hm1
    · rw [h1, one_smul] at huk; exact hne1 huk
    · rw [hm1, neg_one_smul] at huk; exact hne2 huk
  have hy_dot : 0 < ⟪u k, y⟫ := by
    have h1 : ⟪y, y⟫ = ⟪u k, y⟫ - ⟪u i, u k⟫ * ⟪u i, y⟫ := by
      rw [inner_sub_left, real_inner_smul_left]
    rw [hy_perp, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at h1
    rw [← h1]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  let t : ℝ := r / (2 * ‖y‖)
  have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hy_ne))
  have hty_norm : ‖t • y‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have : t * ‖y‖ = r / 2 := by simp only [t]; field_simp [hyn.ne']
    linarith
  have hty_perp : ⟪u i, t • y⟫ = 0 := by rw [real_inner_smul_right, hy_perp, mul_zero]
  have hle := (hP0_u _).mp (hball (t • y) hty_perp hty_norm) k
  rw [inner_add_right, real_inner_smul_right] at hle
  nlinarith

private lemma v_eq_of_u_eq_aux
    {P : Set (E m₀)} {L : Set (E m₀)} {c : E m₀} {v n : Fin m → E m₀}
    (hdisj : ∀ t ∈ L, ∀ t' ∈ L, t ≠ t' →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P)))
    (hP : ∀ x, x ∈ P ↔ ∀ i, 2 * ⟪n i, x - c⟫ ≤ ⟪n i, v i⟫)
    (hsym : ∀ x : E m₀, c + x ∈ P ↔ c - x ∈ P)
    (hfac : ∀ i, v i ∈ L ∧ 0 < ⟪n i, v i⟫ ∧
      (∃ r : ℝ, 0 < r ∧ ∀ y : E m₀, ⟪n i, y⟫ = 0 → ‖y‖ < r → c + (1 / 2 : ℝ) • v i + y ∈ P) ∧
      ∀ x ∈ P, 2 * ⟪n i, x - c⟫ = ⟪n i, v i⟫ → x - v i ∈ P)
    {i j : Fin m} (hij : (‖n i‖)⁻¹ • n i = (‖n j‖)⁻¹ • n j) :
    v i = v j := by
  let P0 : Set (E m₀) := {z : E m₀ | c + z ∈ P}
  have hn_pos : ∀ k, 0 < ‖n k‖ := fun k => norm_pos_iff.mpr fun h0 => by
    have h := (hfac k).2.1; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  let u : Fin m → E m₀ := fun k => (‖n k‖)⁻¹ • n k
  have hu_eq : u i = u j := hij
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k => by
    simp [u, norm_smul, inv_mul_cancel₀ (hn_pos k).ne']
  let h : Fin m → ℝ := fun k => ⟪u k, v k⟫ / 2
  have hh_pos : ∀ k, 0 < h k := fun k => by
    have h1 : ⟪u k, v k⟫ = (‖n k‖)⁻¹ * ⟪n k, v k⟫ := by simp [u, real_inner_smul_left]
    dsimp only [h]; rw [h1]
    have := mul_pos (inv_pos.mpr (hn_pos k)) (hfac k).2.1
    linarith
  have hP0_u : ∀ z : E m₀, z ∈ P0 ↔ ∀ k, ⟪u k, z⟫ ≤ h k := by
    intro z
    change c + z ∈ P ↔ _
    rw [hP]
    refine forall_congr' fun k => ?_
    rw [add_sub_cancel_left]
    have h1 : ⟪u k, z⟫ = (‖n k‖)⁻¹ * ⟪n k, z⟫ := by simp [u, real_inner_smul_left]
    have h2 : ⟪u k, v k⟫ = (‖n k‖)⁻¹ * ⟪n k, v k⟫ := by simp [u, real_inner_smul_left]
    have hnp : 0 < ‖n k‖ := hn_pos k
    dsimp only [h]; rw [h1, h2]
    constructor
    · intro hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnp.le)
      linarith
    · intro hle
      have h3 : (‖n k‖)⁻¹ * (2 * ⟪n k, z⟫) ≤ (‖n k‖)⁻¹ * ⟪n k, v k⟫ := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hnp.le
      rw [← mul_assoc, mul_inv_cancel₀ hnp.ne', one_mul, ← mul_assoc,
        mul_inv_cancel₀ hnp.ne', one_mul] at h4
      exact h4
  have hP0_sym : ∀ z : E m₀, z ∈ P0 ↔ -z ∈ P0 := fun z => by
    change c + z ∈ P ↔ c + (-z) ∈ P
    rw [← sub_eq_add_neg]; exact hsym z
  have hmid : ∀ k, (1 / 2 : ℝ) • v k ∈ P0 := fun k => by
    obtain ⟨r, hr, hb⟩ := (hfac k).2.2.1
    simpa [P0] using hb 0 (inner_zero_right _) (by simpa using hr)
  have hheq : h i = h j := by
    have h1 := (hP0_u _).mp (hmid i) j
    have h2 := (hP0_u _).mp (hmid j) i
    rw [← hu_eq, real_inner_smul_right] at h1
    rw [hu_eq, real_inner_smul_right] at h2
    dsimp only [h] at h1 h2 ⊢; linarith
  have h_opp : ∀ k, u k = -u i → h k = h i := by
    intro k hk
    have h1 := (hP0_u _).mp ((hP0_sym _).mp (hmid i)) k
    have h2 := (hP0_u _).mp ((hP0_sym _).mp (hmid k)) i
    rw [hk, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right] at h1
    have h2' : ⟪u i, -((1 / 2 : ℝ) • v k)⟫ = (1 / 2 : ℝ) * ⟪u k, v k⟫ := by
      have hui : u i = -u k := by rw [hk, neg_neg]
      rw [hui, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right]
    rw [h2'] at h2
    dsimp only [h] at h1 h2 ⊢; linarith
  obtain ⟨r, hr, hball⟩ := (hfac i).2.2.1
  let p : E m₀ := (1 / 2 : ℝ) • v i
  have hperp_iff : ∀ y : E m₀, ⟪u i, y⟫ = 0 → ⟪n i, y⟫ = 0 := fun y hy => by
    have h1 : ⟪u i, y⟫ = (‖n i‖)⁻¹ * ⟪n i, y⟫ := by simp [u, real_inner_smul_left]
    rw [hy] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (hn_pos i).ne')
  have hball_sub_i : ∀ y : E m₀, ⟪u i, y⟫ = 0 → ‖y‖ < r → (p - v i) + y ∈ P0 := by
    intro y hy hyr
    have hny : ⟪n i, -y⟫ = 0 := by rw [inner_neg_right, hperp_iff y hy, neg_zero]
    have hm : p + (-y) ∈ P0 := by
      have := hball (-y) hny (by simpa using hyr)
      simpa [P0, p, add_assoc] using this
    have hneg := (hP0_sym _).mp hm
    convert hneg using 1
    simp only [p]; module
  have hball_sub_j : ∀ y : E m₀, ⟪u i, y⟫ = 0 → ‖y‖ < r → (p - v j) + y ∈ P0 := by
    intro y hy hyr
    have hny : ⟪n i, y⟫ = 0 := hperp_iff y hy
    have hm : p + y ∈ P0 := by
      have := hball y hny hyr
      simpa [P0, p, add_assoc] using this
    have heq_j : 2 * ⟪n j, (c + (p + y)) - c⟫ = ⟪n j, v j⟫ := by
      rw [add_sub_cancel_left]
      have hnj : n j = ‖n j‖ • u j := by
        simp [u, smul_smul, mul_inv_cancel₀ (hn_pos j).ne']
      rw [hnj, ← hu_eq, real_inner_smul_left (x := u i), real_inner_smul_left (x := u i),
        inner_add_right, hy, add_zero]
      have hp_u : ⟪u i, p⟫ = h i := by simp [p, h, real_inner_smul_right]; ring
      have hvj_u : ⟪u i, v j⟫ = 2 * h j := by rw [hu_eq]; dsimp only [h]; ring
      rw [hp_u, hvj_u, hheq]; ring
    have hsh := (hfac j).2.2.2 (c + (p + y)) hm heq_j
    change c + ((p - v j) + y) ∈ P
    convert hsh using 1; abel
  have hstrict_i : ∀ k, u k ≠ -u i → ⟪u k, p - v i⟫ < h k := by
    intro k hk
    by_cases hki : u k = u i
    · rw [hki, inner_sub_right]
      have hp_u : ⟪u i, p⟫ = h i := by simp [p, h, real_inner_smul_right]; ring
      have hvi_u : ⟪u i, v i⟫ = 2 * h i := by dsimp only [h]; ring
      rw [hp_u, hvi_u]; linarith [hh_pos i, hh_pos k]
    · exact unit_perp_strict hu_norm hP0_u hr hball_sub_i hki hk
  have hstrict_j : ∀ k, u k ≠ -u i → ⟪u k, p - v j⟫ < h k := by
    intro k hk
    by_cases hki : u k = u i
    · rw [hki, inner_sub_right]
      have hp_u : ⟪u i, p⟫ = h i := by simp [p, h, real_inner_smul_right]; ring
      have hvj_u : ⟪u i, v j⟫ = 2 * h j := by rw [hu_eq]; dsimp only [h]; ring
      rw [hp_u, hvj_u, hheq]; linarith [hh_pos j, hh_pos k]
    · exact unit_perp_strict hu_norm hP0_u hr hball_sub_j hki hk
  let S_k := Finset.univ.filter fun k : Fin m => u k ≠ -u i
  let margin (k : Fin m) : ℝ := min (h k - ⟪u k, p - v i⟫) (h k - ⟪u k, p - v j⟫)
  have hm_pos : ∀ k ∈ S_k, 0 < margin k := fun k hk =>
    lt_min (sub_pos.mpr (hstrict_i k (Finset.mem_filter.mp hk).2))
      (sub_pos.mpr (hstrict_j k (Finset.mem_filter.mp hk).2))
  let t₀ : ℝ := if hS : S_k.Nonempty then min (h i) ((S_k.inf' hS margin) / 2) else h i
  have ht₀ : 0 < t₀ := by
    dsimp only [t₀]
    split_ifs with hS
    · exact lt_min (hh_pos i) (half_pos ((Finset.lt_inf'_iff hS).mpr hm_pos))
    · exact hh_pos i
  have hmem_int : ∀ z : E m₀, (∀ k, ⟪u k, z⟫ < h k) → z ∈ interior P0 := by
    intro z hz
    let O : Set (E m₀) := ⋂ k : Fin m, {x : E m₀ | ⟪u k, x⟫ < h k}
    have hO_open : IsOpen O := isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hO_sub : O ⊆ P0 := fun x hx => (hP0_u x).mpr fun k => (Set.mem_iInter.mp hx k).le
    exact mem_interior.mpr ⟨O, hO_sub, hO_open, Set.mem_iInter.mpr hz⟩
  have hqi : p + t₀ • u i - v i ∈ interior P0 := hmem_int _ fun k => by
    have hrew : p + t₀ • u i - v i = (p - v i) + t₀ • u i := by abel
    rw [hrew, inner_add_right, real_inner_smul_right]
    by_cases hk : u k = -u i
    · have h1 : ⟪u k, p - v i⟫ = h i := by
        rw [hk, inner_neg_left, inner_sub_right]
        have hp_u : ⟪u i, p⟫ = h i := by simp [p, h, real_inner_smul_right]; ring
        have hvi_u : ⟪u i, v i⟫ = 2 * h i := by dsimp only [h]; ring
        linarith
      have h2 : ⟪u k, u i⟫ = -1 := by
        rw [hk, inner_neg_left, real_inner_self_eq_norm_sq, hu_norm i, one_pow]
      rw [h_opp k hk, h1, h2]; linarith
    · have hkS : k ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hS : S_k.Nonempty := ⟨k, hkS⟩
      have ht_le : t₀ ≤ margin k / 2 := by
        have h1 : t₀ ≤ (S_k.inf' hS margin) / 2 := by
          dsimp only [t₀]; rw [dif_pos hS]; exact min_le_right _ _
        have h2 : S_k.inf' hS margin ≤ margin k := Finset.inf'_le margin hkS
        linarith
      have hdot : ⟪u k, u i⟫ ≤ 1 := by
        have := real_inner_le_norm (u k) (u i); rwa [hu_norm k, hu_norm i, mul_one] at this
      have hm1 : margin k ≤ h k - ⟪u k, p - v i⟫ := min_le_left _ _
      have hmp : 0 < margin k := hm_pos k hkS
      nlinarith
  have hqj : p + t₀ • u i - v j ∈ interior P0 := hmem_int _ fun k => by
    have hrew : p + t₀ • u i - v j = (p - v j) + t₀ • u i := by abel
    rw [hrew, inner_add_right, real_inner_smul_right]
    by_cases hk : u k = -u i
    · have h1 : ⟪u k, p - v j⟫ = h i := by
        rw [hk, inner_neg_left, inner_sub_right]
        have hp_u : ⟪u i, p⟫ = h i := by simp [p, h, real_inner_smul_right]; ring
        have hvj_u : ⟪u i, v j⟫ = 2 * h i := by rw [hu_eq, hheq]; dsimp only [h]; ring
        linarith
      have h2 : ⟪u k, u i⟫ = -1 := by
        rw [hk, inner_neg_left, real_inner_self_eq_norm_sq, hu_norm i, one_pow]
      rw [h_opp k hk, h1, h2]; linarith
    · have hkS : k ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hS : S_k.Nonempty := ⟨k, hkS⟩
      have ht_le : t₀ ≤ margin k / 2 := by
        have h1 : t₀ ≤ (S_k.inf' hS margin) / 2 := by
          dsimp only [t₀]; rw [dif_pos hS]; exact min_le_right _ _
        have h2 : S_k.inf' hS margin ≤ margin k := Finset.inf'_le margin hkS
        linarith
      have hdot : ⟪u k, u i⟫ ≤ 1 := by
        have := real_inner_le_norm (u k) (u i); rwa [hu_norm k, hu_norm i, mul_one] at this
      have hm2 : margin k ≤ h k - ⟪u k, p - v j⟫ := min_le_right _ _
      have hmp : 0 < margin k := hm_pos k hkS
      nlinarith
  have hpt_int : ∀ w : E m₀, p + t₀ • u i - w ∈ interior P0 →
      c + p + t₀ • u i ∈ interior ((fun x => w + x) '' P) := by
    intro w hw
    have hhomeo : (fun x : E m₀ => (w + c) + x) '' interior P0 =
        interior ((fun x : E m₀ => (w + c) + x) '' P0) :=
      (Homeomorph.addLeft (w + c)).image_interior P0
    have himg : (fun x : E m₀ => (w + c) + x) '' P0 = (fun x => w + x) '' P := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨c + x, hx, by dsimp only; abel⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x - c, by change c + (x - c) ∈ P; rwa [add_sub_cancel], by dsimp only; abel⟩
    rw [← himg, ← hhomeo]
    exact ⟨p + t₀ • u i - w, hw, by dsimp only; abel⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdisj (v i) (hfac i).1 (v j) (hfac j).1 hne)
    (hpt_int (v i) hqi) (hpt_int (v j) hqj)

end FacetDeduplication

section MinkowskiFubini

variable {m₀ : ℕ}

/-- Single-facet integral formula via exact Jacobian `|⟪u₀, e⟫|` and central symmetry of `F_u`. -/
private lemma single_facet_integral
    (e y u₀ v₀ : E m₀) (h₀ : ℝ) (he : ‖e‖ = 1) (hu₀ : ‖u₀‖ = 1)
    (hh₀ : h₀ = ⟪u₀, v₀⟫ / 2) (hdot_ne : ⟪u₀, e⟫ ≠ 0)
    (F_u : Set (E' m₀)) (hF_compact : IsCompact F_u)
    (hF_sym : ∀ w : E' m₀, w ∈ F_u ↔ -w ∈ F_u)
    (bound : E' m₀ → ℝ) (hbound_cont : Continuous bound)
    (hbound_eq : ∀ z ∈ F_u,
      let x := (1 / 2 : ℝ) • v₀ + householder u₀ (mergeFun (0, z))
      let w := (splitFun ((householder e).symm x)).2
      bound w = (h₀ - ⟪(householder e).symm u₀, mergeFun (0, w)⟫) / ⟪u₀, e⟫) :
    ∫ w in (fun z : E' m₀ =>
        (splitFun ((householder e).symm ((1 / 2 : ℝ) • v₀ +
          householder u₀ (mergeFun (0, z))))).2) '' F_u,
      ⟪householder e (mergeFun (bound w, w)), y⟫ =
      (1 / 2 : ℝ) * (volume F_u).toReal * |⟪u₀, e⟫| * ⟪v₀, y⟫ := by
  let He : E m₀ ≃ₗᵢ[ℝ] E m₀ := householder e
  have hHe_e0 : He (e0 m₀) = e := householder_e0 he
  have hHe_symm_e : He.symm e = e0 m₀ := by rw [← hHe_e0, LinearIsometryEquiv.symm_apply_apply]
  let Q : E m₀ ≃ₗᵢ[ℝ] E m₀ := (householder u₀).trans He.symm
  let T : E' m₀ →ₗ[ℝ] E' m₀ := projBlock Q
  let a₀ : E' m₀ := (splitFun (He.symm ((1 / 2 : ℝ) • v₀))).2
  have hdetT : |LinearMap.det T| = |⟪u₀, e⟫| := by
    rw [abs_det_projBlock Q]
    have h1 : ⟪Q (e0 m₀), e0 m₀⟫ = ⟪u₀, e⟫ := by
      change ⟪He.symm (householder u₀ (e0 m₀)), e0 m₀⟫ = ⟪u₀, e⟫
      rw [householder_e0 hu₀]
      have := He.symm.inner_map_map u₀ e; rwa [hHe_symm_e] at this
    rw [h1]
  have hdetT_ne : LinearMap.det T ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdetT
    exact hdot_ne (abs_eq_zero.mp hdetT.symm)
  have hG_aff :
      (fun z : E' m₀ => (splitFun (He.symm ((1 / 2 : ℝ) • v₀ + householder u₀ (mergeFun (0, z))))).2) '' F_u =
        (fun z => a₀ + T z) '' F_u := by
    ext w
    simp only [Set.mem_image]
    constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩
    · ext k; simp [a₀, T, projBlock, Q, splitFun, map_add, Fin.tail]
    · ext k; simp [a₀, T, projBlock, Q, splitFun, map_add, Fin.tail]
  let g : E' m₀ → ℝ := fun w => ⟪He (mergeFun (bound w, w)), y⟫
  have hg_cont : Continuous g :=
    (He.continuous.comp ((splitLinearEquiv m₀).symm.toContinuousLinearEquiv.continuous.comp
      (hbound_cont.prodMk continuous_id))).inner continuous_const
  have hF_meas : MeasurableSet F_u := hF_compact.isClosed.measurableSet
  change ∫ w in _, g w = _
  rw [hG_aff, setIntegral_image_affine hdetT_ne a₀ hF_meas g hg_cont, hdetT]
  have hmerge_inner : ∀ (t : ℝ) (w : E' m₀),
      ⟪He.symm u₀, mergeFun (t, w)⟫ = ⟪He.symm u₀, mergeFun (0, w)⟫ + t * ⟪u₀, e⟫ := by
    intro t w
    rw [mergeFun_eq_add_smul, inner_add_right, real_inner_smul_right]
    have h1 : ⟪He.symm u₀, e0 m₀⟫ = ⟪u₀, e⟫ := by
      have := He.symm.inner_map_map u₀ e; rwa [hHe_symm_e] at this
    rw [h1]
  let Ly : E' m₀ →ₗ[ℝ] ℝ :=
    { toFun := fun z => ⟪householder u₀ (mergeFun (0, z)), y⟫
      map_add' := fun z₁ z₂ => by rw [mergeFun_zero_add, map_add, inner_add_left]
      map_smul' := fun r z => by
        simp only [mergeFun_zero_smul, map_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
  have hpt : ∀ z ∈ F_u, g (a₀ + T z) = ⟪(1 / 2 : ℝ) • v₀, y⟫ + Ly z := by
    intro z hz
    let x : E m₀ := (1 / 2 : ℝ) • v₀ + householder u₀ (mergeFun (0, z))
    have hphi : a₀ + T z = (splitFun (He.symm x)).2 := by
      ext k; simp [a₀, T, projBlock, Q, x, splitFun, map_add, Fin.tail]
    have hbeq : bound (a₀ + T z) = (h₀ - ⟪He.symm u₀, mergeFun (0, a₀ + T z)⟫) / ⟪u₀, e⟫ := by
      rw [hphi]; exact hbound_eq z hz
    have hmerge_x : mergeFun ((He.symm x) 0, a₀ + T z) = He.symm x := by
      rw [hphi]; exact merge_split (He.symm x)
    have hux : ⟪u₀, x⟫ = h₀ := by
      rw [inner_add_right, real_inner_smul_right]
      have h1 : ⟪u₀, householder u₀ (mergeFun (0, z))⟫ = 0 := by
        have := (householder u₀).inner_map_map (e0 m₀) (mergeFun (0, z))
        rw [householder_e0 hu₀, inner_e0_merge_zero] at this; exact this
      rw [h1, add_zero, hh₀]; ring
    have ht_eq : (He.symm x) 0 = bound (a₀ + T z) := by
      rw [hbeq]
      have h2 : ⟪He.symm u₀, mergeFun ((He.symm x) 0, a₀ + T z)⟫ = h₀ := by
        rw [hmerge_x, He.symm.inner_map_map, hux]
      rw [hmerge_inner] at h2
      rw [eq_div_iff hdot_ne]; linarith
    dsimp only [g, Ly]
    rw [← ht_eq, hmerge_x, He.apply_symm_apply]
    change ⟪(1 / 2 : ℝ) • v₀ + householder u₀ (mergeFun (0, z)), y⟫ = _
    rw [inner_add_left]
    rfl
  rw [MeasureTheory.setIntegral_congr_fun hF_meas hpt]
  have hint1 : IntegrableOn (fun _ : E' m₀ => ⟪(1 / 2 : ℝ) • v₀, y⟫) F_u volume :=
    continuous_const.continuousOn.integrableOn_compact hF_compact
  have hint2 : IntegrableOn (fun z : E' m₀ => Ly z) F_u volume :=
    Ly.continuous_of_finiteDimensional.continuousOn.integrableOn_compact hF_compact
  rw [MeasureTheory.integral_add hint1 hint2,
    setIntegral_neg_symm_eq_zero hF_sym Ly, add_zero,
    MeasureTheory.setIntegral_const, smul_eq_mul, real_inner_smul_left, Measure.real_def]
  ring

/-- Core Minkowski–Fubini identity for a compact polytope `P0` cut out by distinct unit normals
`U : Finset (E m₀)` with centrally symmetric facets around `(1/2) • v_u`. -/
private theorem minkowski_fubini_identity
    (U : Finset (E m₀)) (vU : E m₀ → E m₀) (hU : E m₀ → ℝ)
    (hU_norm : ∀ u₀ ∈ U, ‖u₀‖ = 1)
    (hU_h : ∀ u₀ ∈ U, hU u₀ = ⟪u₀, vU u₀⟫ / 2)
    (hU_pos : ∀ u₀ ∈ U, 0 < hU u₀)
    (P0 : Set (E m₀)) (hP0_compact : IsCompact P0)
    (hP0_u : ∀ z : E m₀, z ∈ P0 ↔ ∀ u₀ ∈ U, ⟪u₀, z⟫ ≤ hU u₀)
    (F_flat : E m₀ → Set (E' m₀))
    (hF_def : ∀ u₀ ∈ U, F_flat u₀ =
      {w : E' m₀ | (1 / 2 : ℝ) • vU u₀ + householder u₀ (mergeFun (0, w)) ∈ P0})
    (hF_compact : ∀ u₀ ∈ U, IsCompact (F_flat u₀))
    (hF_sym : ∀ u₀ ∈ U, ∀ w : E' m₀, w ∈ F_flat u₀ ↔ -w ∈ F_flat u₀)
    (e y : E m₀) (he : ‖e‖ = 1) :
    (volume P0).toReal * ⟪e, y⟫ =
      ∑ u₀ ∈ U, (1 / 2 : ℝ) * (volume (F_flat u₀)).toReal * ⟪u₀, e⟫ * ⟪vU u₀, y⟫ := by
  have hP0_closed : IsClosed P0 := hP0_compact.isClosed
  have hP0_bounded : Bornology.IsBounded P0 := hP0_compact.isBounded
  have hP0_meas : MeasurableSet P0 := hP0_closed.measurableSet
  have h0_mem : (0 : E m₀) ∈ P0 := (hP0_u 0).mpr fun u₀ hu₀ => by
    rw [inner_zero_right]; exact (hU_pos u₀ hu₀).le
  let He : E m₀ ≃ₗᵢ[ℝ] E m₀ := householder e
  have hHe_e0 : He (e0 m₀) = e := householder_e0 he
  have hHe_symm_e : He.symm e = e0 m₀ := by rw [← hHe_e0, LinearIsometryEquiv.symm_apply_apply]
  let Q0 : Set (E m₀) := He.symm '' P0
  have hQ0_iff : ∀ z : E m₀, z ∈ Q0 ↔ ∀ u₀ ∈ U, ⟪He.symm u₀, z⟫ ≤ hU u₀ := by
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩ u₀ hu₀
      rw [He.symm.inner_map_map]
      exact (hP0_u x).mp hx u₀ hu₀
    · intro hz
      refine ⟨He z, ?_, He.symm_apply_apply z⟩
      rw [hP0_u]
      intro u₀ hu₀
      have h1 := hz u₀ hu₀
      have h2 : ⟪u₀, He z⟫ = ⟪He.symm u₀, z⟫ := by
        have := He.symm.inner_map_map u₀ (He z)
        simpa using this.symm
      rw [h2]; exact h1
  have hQ0_compact : IsCompact Q0 := hP0_compact.image He.symm.continuous
  have hvolQ0 : volume Q0 = volume P0 := by
    have hQ0_pre : Q0 = He ⁻¹' P0 := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hz; exact ⟨He z, hz, He.symm_apply_apply z⟩
    rw [hQ0_pre]
    exact He.measurePreserving.measure_preimage hP0_meas.nullMeasurableSet
  let Upos : Finset (E m₀) := U.filter fun u₀ => 0 < ⟪u₀, e⟫
  let Uneg : Finset (E m₀) := U.filter fun u₀ => ⟪u₀, e⟫ < 0
  have hUpos_ne : Upos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨R, hR⟩ := hP0_bounded.subset_closedBall 0
    have hR0 : 0 ≤ R := by simpa [Metric.mem_closedBall] using hR h0_mem
    have hz_mem : (R + 1) • e ∈ P0 := (hP0_u _).mpr fun u₀ hu₀ => by
      have hle0 : ⟪u₀, e⟫ ≤ 0 := by
        by_contra hgt
        have : u₀ ∈ Upos := Finset.mem_filter.mpr ⟨hu₀, lt_of_not_ge hgt⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      rw [real_inner_smul_right]; nlinarith [hU_pos u₀ hu₀]
    have hnorm : ‖(R + 1) • e‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hz_mem
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he, mul_one] at hnorm
    linarith
  have hUneg_ne : Uneg.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨R, hR⟩ := hP0_bounded.subset_closedBall 0
    have hR0 : 0 ≤ R := by simpa [Metric.mem_closedBall] using hR h0_mem
    have hz_mem : (-(R + 1)) • e ∈ P0 := (hP0_u _).mpr fun u₀ hu₀ => by
      have hge0 : 0 ≤ ⟪u₀, e⟫ := by
        by_contra hlt
        have : u₀ ∈ Uneg := Finset.mem_filter.mpr ⟨hu₀, lt_of_not_ge hlt⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      rw [real_inner_smul_right]; nlinarith [hU_pos u₀ hu₀]
    have hnorm : ‖(-(R + 1)) • e‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hz_mem
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), he, mul_one] at hnorm
    linarith
  let sliceVal (u₀ : E m₀) (w : E' m₀) : ℝ :=
    (hU u₀ - ⟪He.symm u₀, mergeFun (0, w)⟫) / ⟪u₀, e⟫
  let bFun (w : E' m₀) : ℝ := Upos.inf' hUpos_ne (fun u₀ => sliceVal u₀ w)
  let aFun (w : E' m₀) : ℝ := Uneg.sup' hUneg_ne (fun u₀ => sliceVal u₀ w)
  let projP : Set (E' m₀) :=
    {w : E' m₀ | (∀ u₀ ∈ U, ⟪u₀, e⟫ = 0 → ⟪He.symm u₀, mergeFun (0, w)⟫ ≤ hU u₀) ∧
      aFun w ≤ bFun w}
  have hmerge_inner : ∀ (u₀ : E m₀) (t : ℝ) (w : E' m₀),
      ⟪He.symm u₀, mergeFun (t, w)⟫ = ⟪He.symm u₀, mergeFun (0, w)⟫ + t * ⟪u₀, e⟫ := by
    intro u₀ t w
    rw [mergeFun_eq_add_smul, inner_add_right, real_inner_smul_right]
    have h1 : ⟪He.symm u₀, e0 m₀⟫ = ⟪u₀, e⟫ := by
      have := He.symm.inner_map_map u₀ e; rwa [hHe_symm_e] at this
    rw [h1]
  have hslice_iff : ∀ (t : ℝ) (w : E' m₀),
      mergeFun (t, w) ∈ Q0 ↔ w ∈ projP ∧ t ∈ Set.Icc (aFun w) (bFun w) := by
    intro t w
    rw [hQ0_iff]
    constructor
    · intro hlt
      have hzero : ∀ u₀ ∈ U, ⟪u₀, e⟫ = 0 → ⟪He.symm u₀, mergeFun (0, w)⟫ ≤ hU u₀ := fun u₀ hu₀ h0 => by
        have := hlt u₀ hu₀; rw [hmerge_inner u₀ t w, h0, mul_zero, add_zero] at this; exact this
      have hle_b : t ≤ bFun w := (Finset.le_inf'_iff hUpos_ne _).mpr fun u₀ hu₀ => by
        obtain ⟨huU, hpos⟩ := Finset.mem_filter.mp hu₀
        have := hlt u₀ huU; rw [hmerge_inner u₀ t w] at this
        dsimp only [sliceVal]; rw [le_div_iff₀ hpos]; linarith
      have ha_le : aFun w ≤ t := (Finset.sup'_le_iff hUneg_ne _).mpr fun u₀ hu₀ => by
        obtain ⟨huU, hneg⟩ := Finset.mem_filter.mp hu₀
        have := hlt u₀ huU; rw [hmerge_inner u₀ t w] at this
        dsimp only [sliceVal]; rw [div_le_iff_of_neg hneg]; linarith
      exact ⟨⟨hzero, ha_le.trans hle_b⟩, ⟨ha_le, hle_b⟩⟩
    · rintro ⟨⟨hzero, _⟩, ⟨ha_le, hle_b⟩⟩ u₀ hu₀
      rw [hmerge_inner u₀ t w]
      rcases lt_trichotomy ⟪u₀, e⟫ 0 with hneg | h0 | hpos
      · have huN : u₀ ∈ Uneg := Finset.mem_filter.mpr ⟨hu₀, hneg⟩
        have h1 : sliceVal u₀ w ≤ t := (Finset.le_sup' (fun x => sliceVal x w) huN).trans ha_le
        dsimp only [sliceVal] at h1; rw [div_le_iff_of_neg hneg] at h1; linarith
      · rw [h0, mul_zero, add_zero]; exact hzero u₀ hu₀ h0
      · have huP : u₀ ∈ Upos := Finset.mem_filter.mpr ⟨hu₀, hpos⟩
        have h1 : t ≤ sliceVal u₀ w := hle_b.trans (Finset.inf'_le (fun x => sliceVal x w) huP)
        dsimp only [sliceVal] at h1; rw [le_div_iff₀ hpos] at h1; linarith
  have hprojP_eq_image : projP = (fun z => (splitFun z).2) '' Q0 := by
    ext w
    constructor
    · intro hw
      refine ⟨mergeFun (aFun w, w), (hslice_iff (aFun w) w).mpr ⟨hw, ⟨le_rfl, hw.2⟩⟩, ?_⟩
      ext i; rfl
    · rintro ⟨z, hz, rfl⟩
      rw [← merge_split z] at hz
      exact ((hslice_iff (z 0) (splitFun z).2).mp hz).1
  have hprojP_compact : IsCompact projP := by
    rw [hprojP_eq_image]
    exact hQ0_compact.image
      (continuous_snd.comp (splitLinearEquiv m₀).toContinuousLinearEquiv.continuous)
  have hprojP_meas : MeasurableSet projP := hprojP_compact.isClosed.measurableSet
  have hsliceVal_cont : ∀ u₀, Continuous (sliceVal u₀) := fun u₀ =>
    (continuous_const.sub (continuous_const.inner
      ((splitLinearEquiv m₀).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_const.prodMk continuous_id)))).div_const _
  have hbFun_cont : Continuous bFun := continuous_finset_inf' sliceVal hsliceVal_cont Upos hUpos_ne
  have haFun_cont : Continuous aFun := continuous_finset_sup' sliceVal hsliceVal_cont Uneg hUneg_ne
  have hFubini : (volume P0).toReal = ∫ w in projP, (bFun w - aFun w) := by
    rw [← hvolQ0]
    let S_prod : Set (ℝ × E' m₀) := (splitMeasurableEquiv m₀).symm ⁻¹' Q0
    have hS_meas : MeasurableSet S_prod :=
      hQ0_compact.isClosed.measurableSet.preimage (splitMeasurableEquiv m₀).symm.measurable
    have hvol_eq : volume Q0 = volume S_prod :=
      ((measurePreserving_merge m₀).measure_preimage hQ0_compact.isClosed.measurableSet.nullMeasurableSet).symm
    rw [hvol_eq]
    have hprod_eq : (volume : Measure (ℝ × E' m₀)) S_prod =
        ∫⁻ w : E' m₀, volume {t : ℝ | (t, w) ∈ S_prod} := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]; rfl
    have hslice_vol : ∀ w : E' m₀,
        volume {t : ℝ | (t, w) ∈ S_prod} =
          if w ∈ projP then ENNReal.ofReal (bFun w - aFun w) else 0 := by
      intro w
      have hset : {t : ℝ | (t, w) ∈ S_prod} =
          if w ∈ projP then Set.Icc (aFun w) (bFun w) else ∅ := by
        ext t
        change mergeFun (t, w) ∈ Q0 ↔ _
        split_ifs with hw
        · exact ⟨fun ht => ((hslice_iff t w).mp ht).2, fun ht => (hslice_iff t w).mpr ⟨hw, ht⟩⟩
        · exact ⟨fun ht => (hw ((hslice_iff t w).mp ht).1).elim, fun ht => ht.elim⟩
      rw [hset]
      split_ifs with hw
      · rw [Real.volume_Icc]
      · simp
    rw [hprod_eq]
    simp_rw [hslice_vol]
    have hnn : ∀ w ∈ projP, 0 ≤ bFun w - aFun w := fun w hw => sub_nonneg.mpr hw.2
    have hlint : ∫⁻ w : E' m₀, (if w ∈ projP then ENNReal.ofReal (bFun w - aFun w) else 0) =
        ∫⁻ w in projP, ENNReal.ofReal (bFun w - aFun w) := by
      rw [← lintegral_indicator hprojP_meas]
      congr 1; ext w; simp [Set.indicator]
    rw [hlint]
    exact (MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem hprojP_meas hnn)
      (hbFun_cont.sub haFun_cont).aestronglyMeasurable).symm
  let upperInt (w : E' m₀) : ℝ := ⟪He (mergeFun (bFun w, w)), y⟫
  let lowerInt (w : E' m₀) : ℝ := ⟪He (mergeFun (aFun w, w)), y⟫
  have hupper_cont : Continuous upperInt :=
    (He.continuous.comp ((splitLinearEquiv m₀).symm.toContinuousLinearEquiv.continuous.comp
      (hbFun_cont.prodMk continuous_id))).inner continuous_const
  have hlower_cont : Continuous lowerInt :=
    (He.continuous.comp ((splitLinearEquiv m₀).symm.toContinuousLinearEquiv.continuous.comp
      (haFun_cont.prodMk continuous_id))).inner continuous_const
  have hsub_pointwise : ∀ w : E' m₀, upperInt w - lowerInt w = (bFun w - aFun w) * ⟪e, y⟫ := by
    intro w
    dsimp only [upperInt, lowerInt]
    rw [← inner_sub_left, ← map_sub]
    have hdiff : mergeFun (bFun w, w) - mergeFun (aFun w, w) = (bFun w - aFun w) • e0 m₀ := by
      rw [mergeFun_eq_add_smul (bFun w) w, mergeFun_eq_add_smul (aFun w) w]; module
    rw [hdiff, map_smul, hHe_e0, real_inner_smul_left]
  have hvol_ey : (volume P0).toReal * ⟪e, y⟫ =
      (∫ w in projP, upperInt w) - (∫ w in projP, lowerInt w) := by
    rw [hFubini, ← MeasureTheory.integral_mul_const]
    simp_rw [← hsub_pointwise]
    exact MeasureTheory.integral_sub
      (hupper_cont.continuousOn.integrableOn_compact hprojP_compact)
      (hlower_cont.continuousOn.integrableOn_compact hprojP_compact)
  let G_set (u₀ : E m₀) : Set (E' m₀) :=
    (fun z : E' m₀ =>
      (splitFun (He.symm ((1 / 2 : ℝ) • vU u₀ + householder u₀ (mergeFun (0, z))))).2) '' F_flat u₀
  have hG_eq_pos : ∀ u₀ ∈ Upos, G_set u₀ = {w ∈ projP | bFun w = sliceVal u₀ w} := by
    intro u₀ hu₀
    obtain ⟨huU, hpos⟩ := Finset.mem_filter.mp hu₀
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      let x : E m₀ := (1 / 2 : ℝ) • vU u₀ + householder u₀ (mergeFun (0, z))
      have hxP0 : x ∈ P0 := by rw [hF_def u₀ huU] at hz; exact hz
      have hxQ0 : He.symm x ∈ Q0 := ⟨x, hxP0, rfl⟩
      have hmerge_x : mergeFun ((He.symm x) 0, (splitFun (He.symm x)).2) = He.symm x :=
        merge_split (He.symm x)
      have hmem_sl := (hslice_iff ((He.symm x) 0) (splitFun (He.symm x)).2).mp (hmerge_x.symm ▸ hxQ0)
      have hux : ⟪u₀, x⟫ = hU u₀ := by
        rw [inner_add_right, real_inner_smul_right]
        have h1 : ⟪u₀, householder u₀ (mergeFun (0, z))⟫ = 0 := by
          have := (householder u₀).inner_map_map (e0 m₀) (mergeFun (0, z))
          rw [householder_e0 (hU_norm u₀ huU), inner_e0_merge_zero] at this; exact this
        rw [h1, add_zero, hU_h u₀ huU]; ring
      have ht_eq : (He.symm x) 0 = sliceVal u₀ (splitFun (He.symm x)).2 := by
        have h2 : ⟪He.symm u₀, mergeFun ((He.symm x) 0, (splitFun (He.symm x)).2)⟫ = hU u₀ := by
          rw [hmerge_x, He.symm.inner_map_map, hux]
        rw [hmerge_inner] at h2
        dsimp only [sliceVal]; rw [eq_div_iff hpos.ne']; linarith
      have hb_le : bFun (splitFun (He.symm x)).2 ≤ sliceVal u₀ (splitFun (He.symm x)).2 :=
        Finset.inf'_le (fun u₁ => sliceVal u₁ (splitFun (He.symm x)).2) hu₀
      exact ⟨hmem_sl.1, le_antisymm hb_le (ht_eq ▸ hmem_sl.2.2)⟩
    · rintro ⟨hw, hbeq⟩
      let x : E m₀ := He (mergeFun (bFun w, w))
      have hxQ0 : mergeFun (bFun w, w) ∈ Q0 := (hslice_iff (bFun w) w).mpr ⟨hw, ⟨hw.2, le_rfl⟩⟩
      have hxP0 : x ∈ P0 := by
        obtain ⟨x', hx', hxx'⟩ := hxQ0
        have hxx : x = x' := by dsimp only [x]; rw [← hxx']; exact He.apply_symm_apply x'
        rwa [hxx]
      have hux : ⟪u₀, x⟫ = hU u₀ := by
        have h1 : ⟪u₀, x⟫ = ⟪He.symm u₀, mergeFun (bFun w, w)⟫ := by
          have := He.symm.inner_map_map u₀ x; simpa [x] using this.symm
        rw [h1, hmerge_inner, hbeq]
        dsimp only [sliceVal]; rw [div_mul_cancel₀ _ hpos.ne']; ring
      let y0 : E m₀ := x - (1 / 2 : ℝ) • vU u₀
      have hy0_perp : ⟪u₀, y0⟫ = 0 := by
        rw [inner_sub_right, hux, real_inner_smul_right, hU_h u₀ huU]; ring
      let q0 : E m₀ := (householder u₀).symm y0
      have hq0_0 : q0 0 = 0 := by
        rw [← inner_e0_left]
        have h1 := (householder u₀).inner_map_map (e0 m₀) q0
        rw [householder_e0 (hU_norm u₀ huU), LinearIsometryEquiv.apply_symm_apply] at h1
        rw [← h1, hy0_perp]
      let z : E' m₀ := (splitFun q0).2
      have hq0_eq : mergeFun (0, z) = q0 := by
        have hms := merge_split q0
        rwa [hq0_0] at hms
      refine ⟨z, ?_, ?_⟩
      · rw [hF_def u₀ huU]
        change (1 / 2 : ℝ) • vU u₀ + householder u₀ (mergeFun (0, z)) ∈ P0
        rw [hq0_eq, LinearIsometryEquiv.apply_symm_apply]
        simpa [y0] using hxP0
      · dsimp only
        rw [hq0_eq, LinearIsometryEquiv.apply_symm_apply]
        have hadd : (1 / 2 : ℝ) • vU u₀ + y0 = x := by simp [y0]
        rw [hadd]
        have : He.symm x = mergeFun (bFun w, w) := He.symm_apply_apply _
        rw [this]; ext i; rfl
  have hG_eq_neg : ∀ u₀ ∈ Uneg, G_set u₀ = {w ∈ projP | aFun w = sliceVal u₀ w} := by
    intro u₀ hu₀
    obtain ⟨huU, hneg⟩ := Finset.mem_filter.mp hu₀
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      let x : E m₀ := (1 / 2 : ℝ) • vU u₀ + householder u₀ (mergeFun (0, z))
      have hxP0 : x ∈ P0 := by rw [hF_def u₀ huU] at hz; exact hz
      have hxQ0 : He.symm x ∈ Q0 := ⟨x, hxP0, rfl⟩
      have hmerge_x : mergeFun ((He.symm x) 0, (splitFun (He.symm x)).2) = He.symm x :=
        merge_split (He.symm x)
      have hmem_sl := (hslice_iff ((He.symm x) 0) (splitFun (He.symm x)).2).mp (hmerge_x.symm ▸ hxQ0)
      have hux : ⟪u₀, x⟫ = hU u₀ := by
        rw [inner_add_right, real_inner_smul_right]
        have h1 : ⟪u₀, householder u₀ (mergeFun (0, z))⟫ = 0 := by
          have := (householder u₀).inner_map_map (e0 m₀) (mergeFun (0, z))
          rw [householder_e0 (hU_norm u₀ huU), inner_e0_merge_zero] at this; exact this
        rw [h1, add_zero, hU_h u₀ huU]; ring
      have ht_eq : (He.symm x) 0 = sliceVal u₀ (splitFun (He.symm x)).2 := by
        have h2 : ⟪He.symm u₀, mergeFun ((He.symm x) 0, (splitFun (He.symm x)).2)⟫ = hU u₀ := by
          rw [hmerge_x, He.symm.inner_map_map, hux]
        rw [hmerge_inner] at h2
        dsimp only [sliceVal]; rw [eq_div_iff hneg.ne]; linarith
      have ha_ge : sliceVal u₀ (splitFun (He.symm x)).2 ≤ aFun (splitFun (He.symm x)).2 :=
        Finset.le_sup' (fun u₁ => sliceVal u₁ (splitFun (He.symm x)).2) hu₀
      exact ⟨hmem_sl.1, le_antisymm (ht_eq ▸ hmem_sl.2.1) ha_ge⟩
    · rintro ⟨hw, haeq⟩
      let x : E m₀ := He (mergeFun (aFun w, w))
      have hxQ0 : mergeFun (aFun w, w) ∈ Q0 := (hslice_iff (aFun w) w).mpr ⟨hw, ⟨le_rfl, hw.2⟩⟩
      have hxP0 : x ∈ P0 := by
        obtain ⟨x', hx', hxx'⟩ := hxQ0
        have hxx : x = x' := by dsimp only [x]; rw [← hxx']; exact He.apply_symm_apply x'
        rwa [hxx]
      have hux : ⟪u₀, x⟫ = hU u₀ := by
        have h1 : ⟪u₀, x⟫ = ⟪He.symm u₀, mergeFun (aFun w, w)⟫ := by
          have := He.symm.inner_map_map u₀ x; simpa [x] using this.symm
        rw [h1, hmerge_inner, haeq]
        dsimp only [sliceVal]; rw [div_mul_cancel₀ _ hneg.ne]; ring
      let y0 : E m₀ := x - (1 / 2 : ℝ) • vU u₀
      have hy0_perp : ⟪u₀, y0⟫ = 0 := by
        rw [inner_sub_right, hux, real_inner_smul_right, hU_h u₀ huU]; ring
      let q0 : E m₀ := (householder u₀).symm y0
      have hq0_0 : q0 0 = 0 := by
        rw [← inner_e0_left]
        have h1 := (householder u₀).inner_map_map (e0 m₀) q0
        rw [householder_e0 (hU_norm u₀ huU), LinearIsometryEquiv.apply_symm_apply] at h1
        rw [← h1, hy0_perp]
      let z : E' m₀ := (splitFun q0).2
      have hq0_eq : mergeFun (0, z) = q0 := by
        have hms := merge_split q0
        rwa [hq0_0] at hms
      refine ⟨z, ?_, ?_⟩
      · rw [hF_def u₀ huU]
        change (1 / 2 : ℝ) • vU u₀ + householder u₀ (mergeFun (0, z)) ∈ P0
        rw [hq0_eq, LinearIsometryEquiv.apply_symm_apply]
        simpa [y0] using hxP0
      · dsimp only
        rw [hq0_eq, LinearIsometryEquiv.apply_symm_apply]
        have hadd : (1 / 2 : ℝ) • vU u₀ + y0 = x := by simp [y0]
        rw [hadd]
        have : He.symm x = mergeFun (aFun w, w) := He.symm_apply_apply _
        rw [this]; ext i; rfl
  have hdisj_same_sign : ∀ (u₁ u₂ : E m₀), u₁ ∈ U → u₂ ∈ U → u₁ ≠ u₂ →
      0 < ⟪u₁, e⟫ * ⟪u₂, e⟫ →
      volume {w : E' m₀ | sliceVal u₁ w = sliceVal u₂ w} = 0 := by
    intro u₁ u₂ hu₁ hu₂ hne hsame
    have h1ne : ⟪u₁, e⟫ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsame; exact lt_irrefl 0 hsame
    have h2ne : ⟪u₂, e⟫ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsame; exact lt_irrefl 0 hsame
    let dvec : E m₀ := (⟪u₁, e⟫)⁻¹ • He.symm u₁ - (⟪u₂, e⟫)⁻¹ • He.symm u₂
    let L : E' m₀ →ₗ[ℝ] ℝ :=
      { toFun := fun w => ⟪dvec, mergeFun (0, w)⟫
        map_add' := fun w₁ w₂ => by rw [mergeFun_zero_add, inner_add_right]
        map_smul' := fun r w => by
          simp only [mergeFun_zero_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    have hL_ne : L ≠ 0 := by
      intro hL0
      have hd0 : dvec 0 = 0 := by
        rw [← inner_e0_right]
        simp only [dvec, inner_sub_left, real_inner_smul_left]
        have h1 : ⟪He.symm u₁, e0 m₀⟫ = ⟪u₁, e⟫ := by
          have := He.symm.inner_map_map u₁ e; rwa [hHe_symm_e] at this
        have h2 : ⟪He.symm u₂, e0 m₀⟫ = ⟪u₂, e⟫ := by
          have := He.symm.inner_map_map u₂ e; rwa [hHe_symm_e] at this
        rw [h1, h2, inv_mul_cancel₀ h1ne, inv_mul_cancel₀ h2ne, sub_self]
      have hdvec0 : dvec = 0 := by
        have hinner0 : ⟪dvec, mergeFun (0, (splitFun dvec).2)⟫ = 0 := by
          have := LinearMap.congr_fun hL0 (splitFun dvec).2
          simpa [L] using this
        have hmerge_d : mergeFun (0, (splitFun dvec).2) = dvec := by
          have hms := merge_split dvec
          rwa [hd0] at hms
        rw [hmerge_d, real_inner_self_eq_norm_sq] at hinner0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner0)
      have heq_s : (⟪u₁, e⟫)⁻¹ • u₁ = (⟪u₂, e⟫)⁻¹ • u₂ := by
        apply He.symm.injective
        rw [map_smul, map_smul]
        exact sub_eq_zero.mp hdvec0
      have hnorm_eq : |⟪u₁, e⟫| = |⟪u₂, e⟫| := by
        have := congrArg norm heq_s
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
          hU_norm u₁ hu₁, hU_norm u₂ hu₂, mul_one, mul_one] at this
        exact inv_injective this
      have heq_dot : ⟪u₁, e⟫ = ⟪u₂, e⟫ := by
        rcases abs_eq_abs.mp hnorm_eq with hpos' | hneg'
        · exact hpos'
        · rw [hneg'] at hsame; nlinarith [sq_nonneg ⟪u₂, e⟫]
      rw [heq_dot] at heq_s
      exact hne (smul_right_injective (E m₀) (inv_ne_zero h2ne) heq_s)
    let α : ℝ := hU u₁ / ⟪u₁, e⟫ - hU u₂ / ⟪u₂, e⟫
    have hset_eq : {w : E' m₀ | sliceVal u₁ w = sliceVal u₂ w} = {w : E' m₀ | L w = α} := by
      ext w
      simp only [Set.mem_ofPred_eq, sliceVal, L, dvec, α, LinearMap.coe_mk, AddHom.coe_mk,
        inner_sub_left, real_inner_smul_left]
      constructor <;> intro h1 <;> (field_simp [h1ne, h2ne] at h1 ⊢; linarith)
    rw [hset_eq]
    exact affine_hyperplane_measure_zero L hL_ne α
  have hprojP_union_pos : projP = ⋃ u₀ ∈ Upos, G_set u₀ := by
    ext w; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hw
      obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf' hUpos_ne (fun u₁ => sliceVal u₁ w)
      exact ⟨u₀, hu₀, by rw [hG_eq_pos u₀ hu₀]; exact ⟨hw, hmin⟩⟩
    · rintro ⟨u₀, hu₀, hw⟩
      rw [hG_eq_pos u₀ hu₀] at hw; exact hw.1
  have hprojP_union_neg : projP = ⋃ u₀ ∈ Uneg, G_set u₀ := by
    ext w; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hw
      obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_mem_eq_sup' hUneg_ne (fun u₁ => sliceVal u₁ w)
      exact ⟨u₀, hu₀, by rw [hG_eq_neg u₀ hu₀]; exact ⟨hw, hmax⟩⟩
    · rintro ⟨u₀, hu₀, hw⟩
      rw [hG_eq_neg u₀ hu₀] at hw; exact hw.1
  have hG_meas_pos : ∀ u₀ ∈ Upos, MeasurableSet (G_set u₀) := fun u₀ hu₀ => by
    rw [hG_eq_pos u₀ hu₀]
    exact hprojP_meas.inter (isClosed_eq hbFun_cont (hsliceVal_cont u₀)).measurableSet
  have hG_meas_neg : ∀ u₀ ∈ Uneg, MeasurableSet (G_set u₀) := fun u₀ hu₀ => by
    rw [hG_eq_neg u₀ hu₀]
    exact hprojP_meas.inter (isClosed_eq haFun_cont (hsliceVal_cont u₀)).measurableSet
  have hupper_sum : ∫ w in projP, upperInt w =
      ∑ u₀ ∈ Upos, (1 / 2 : ℝ) * (volume (F_flat u₀)).toReal * ⟪u₀, e⟫ * ⟪vU u₀, y⟫ := by
    rw [hprojP_union_pos, setIntegral_biUnion_ae_disjoint Upos G_set upperInt hG_meas_pos]
    · refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
      obtain ⟨huU, hpos⟩ := Finset.mem_filter.mp hu₀
      have hsf := single_facet_integral e y u₀ (vU u₀) (hU u₀) he (hU_norm u₀ huU)
        (hU_h u₀ huU) hpos.ne' (F_flat u₀) (hF_compact u₀ huU) (hF_sym u₀ huU) bFun hbFun_cont
        (fun z hz => by
          have hmem : (splitFun (He.symm ((1 / 2 : ℝ) • vU u₀ +
              householder u₀ (mergeFun (0, z))))).2 ∈ G_set u₀ := ⟨z, hz, rfl⟩
          rw [hG_eq_pos u₀ hu₀] at hmem
          exact hmem.2)
      rw [abs_of_pos hpos] at hsf
      exact hsf
    · intro u₀ hu₀
      exact (hupper_cont.continuousOn.integrableOn_compact hprojP_compact).mono_set
        (fun w hw => by rw [hG_eq_pos u₀ hu₀] at hw; exact hw.1)
    · intro u₁ hu₁ u₂ hu₂ hne
      have hsub : G_set u₁ ∩ G_set u₂ ⊆ {w : E' m₀ | sliceVal u₁ w = sliceVal u₂ w} := by
        intro w ⟨hw₁, hw₂⟩
        rw [hG_eq_pos u₁ hu₁] at hw₁
        rw [hG_eq_pos u₂ hu₂] at hw₂
        exact hw₁.2.symm.trans hw₂.2
      exact measure_mono_null hsub
        (hdisj_same_sign u₁ u₂ (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hne
          (mul_pos (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2))
  have hlower_sum : ∫ w in projP, lowerInt w =
      ∑ u₀ ∈ Uneg, -(1 / 2 : ℝ) * (volume (F_flat u₀)).toReal * ⟪u₀, e⟫ * ⟪vU u₀, y⟫ := by
    rw [hprojP_union_neg, setIntegral_biUnion_ae_disjoint Uneg G_set lowerInt hG_meas_neg]
    · refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
      obtain ⟨huU, hneg⟩ := Finset.mem_filter.mp hu₀
      have hsf := single_facet_integral e y u₀ (vU u₀) (hU u₀) he (hU_norm u₀ huU)
        (hU_h u₀ huU) hneg.ne (F_flat u₀) (hF_compact u₀ huU) (hF_sym u₀ huU) aFun haFun_cont
        (fun z hz => by
          have hmem : (splitFun (He.symm ((1 / 2 : ℝ) • vU u₀ +
              householder u₀ (mergeFun (0, z))))).2 ∈ G_set u₀ := ⟨z, hz, rfl⟩
          rw [hG_eq_neg u₀ hu₀] at hmem
          exact hmem.2)
      rw [abs_of_neg hneg] at hsf
      linarith
    · intro u₀ hu₀
      exact (hlower_cont.continuousOn.integrableOn_compact hprojP_compact).mono_set
        (fun w hw => by rw [hG_eq_neg u₀ hu₀] at hw; exact hw.1)
    · intro u₁ hu₁ u₂ hu₂ hne
      have hsub : G_set u₁ ∩ G_set u₂ ⊆ {w : E' m₀ | sliceVal u₁ w = sliceVal u₂ w} := by
        intro w ⟨hw₁, hw₂⟩
        rw [hG_eq_neg u₁ hu₁] at hw₁
        rw [hG_eq_neg u₂ hu₂] at hw₂
        exact hw₁.2.symm.trans hw₂.2
      exact measure_mono_null hsub
        (hdisj_same_sign u₁ u₂ (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hne
          (mul_pos_of_neg_of_neg (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2))
  rw [hvol_ey, hupper_sum, hlower_sum]
  have hneg_simp : -(∑ u₀ ∈ Uneg, -(1 / 2 : ℝ) * (volume (F_flat u₀)).toReal * ⟪u₀, e⟫ * ⟪vU u₀, y⟫) =
      ∑ u₀ ∈ Uneg, (1 / 2 : ℝ) * (volume (F_flat u₀)).toReal * ⟪u₀, e⟫ * ⟪vU u₀, y⟫ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u₀ _ => by ring
  rw [sub_eq_add_neg, hneg_simp]
  let term (u₀ : E m₀) : ℝ := (1 / 2 : ℝ) * (volume (F_flat u₀)).toReal * ⟪u₀, e⟫ * ⟪vU u₀, y⟫
  change (∑ u₀ ∈ Upos, term u₀) + (∑ u₀ ∈ Uneg, term u₀) = ∑ u₀ ∈ U, term u₀
  have hdisj_pn : Disjoint Upos Uneg := by
    rw [Finset.disjoint_filter]; intro u₀ _ h1 h2; linarith
  rw [← Finset.sum_union hdisj_pn]
  have hsub_pn : Upos ∪ Uneg ⊆ U := by
    intro u₀ hu₀
    rcases Finset.mem_union.mp hu₀ with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  refine Finset.sum_subset hsub_pn ?_
  intro u₀ huU hnot
  have h0 : ⟪u₀, e⟫ = 0 := by
    rcases lt_trichotomy ⟪u₀, e⟫ 0 with hneg | h0 | hpos
    · exact (hnot (Finset.mem_union_right Upos (Finset.mem_filter.mpr ⟨huU, hneg⟩))).elim
    · exact h0
    · exact (hnot (Finset.mem_union_left Uneg (Finset.mem_filter.mpr ⟨huU, hpos⟩))).elim
  simp [term, h0]

end MinkowskiFubini

section MainAssembly

variable {m₀ m : ℕ}

private theorem positive_identity_decomposition
    (F : Finset (E m₀))
    (b : Module.Basis (Fin (m₀ + 1)) ℝ (E m₀))
    (c : E m₀) (v n : Fin m → E m₀)
    (htile :
      (⋃ t ∈ Submodule.span ℤ (range b), (fun x => t + x) '' convexHull ℝ (F : Set (E m₀))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b), ∀ u ∈ Submodule.span ℤ (range b), t ≠ u →
        Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (E m₀))))
          (interior ((fun x => u + x) '' convexHull ℝ (F : Set (E m₀)))))
    (hP : ∀ x, x ∈ convexHull ℝ (F : Set (E m₀)) ↔ ∀ i, 2 * ⟪n i, x - c⟫ ≤ ⟪n i, v i⟫)
    (hsym : ∀ x : E m₀, c + x ∈ convexHull ℝ (F : Set (E m₀)) ↔ c - x ∈ convexHull ℝ (F : Set (E m₀)))
    (hfac : ∀ i, v i ∈ Submodule.span ℤ (range b) ∧ 0 < ⟪n i, v i⟫ ∧
      (∃ r : ℝ, 0 < r ∧ ∀ y : E m₀, ⟪n i, y⟫ = 0 → ‖y‖ < r →
        c + (1 / 2 : ℝ) • v i + y ∈ convexHull ℝ (F : Set (E m₀))) ∧
      ∀ x ∈ convexHull ℝ (F : Set (E m₀)), 2 * ⟪n i, x - c⟫ = ⟪n i, v i⟫ →
        x - v i ∈ convexHull ℝ (F : Set (E m₀))) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ x : E m₀, ∑ i, (w i * ⟪n i, x⟫) • v i = x := by
  let P : Set (E m₀) := convexHull ℝ (F : Set (E m₀))
  let P0 : Set (E m₀) := {z : E m₀ | c + z ∈ P}
  have hP0_sym : ∀ z : E m₀, z ∈ P0 ↔ -z ∈ P0 := fun z => by
    change c + z ∈ P ↔ c + (-z) ∈ P
    rw [← sub_eq_add_neg]; exact hsym z
  have hP0_compact : IsCompact P0 := by
    have hP0_eq : P0 = (fun x => x - c) '' P := by
      ext z
      constructor
      · intro hz; exact ⟨c + z, hz, add_sub_cancel_left c z⟩
      · rintro ⟨x, hx, rfl⟩; change c + (x - c) ∈ P; rwa [add_sub_cancel]
    rw [hP0_eq]
    exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) F.finite_toSet).image
      (continuous_id.sub continuous_const)
  have hn_pos : ∀ i, 0 < ‖n i‖ := fun i => norm_pos_iff.mpr fun h0 => by
    have h := (hfac i).2.1; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  let u : Fin m → E m₀ := fun i => (‖n i‖)⁻¹ • n i
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => by
    simp [u, norm_smul, inv_mul_cancel₀ (hn_pos i).ne']
  let h : Fin m → ℝ := fun i => ⟪u i, v i⟫ / 2
  have hh_pos : ∀ i, 0 < h i := fun i => by
    have h1 : ⟪u i, v i⟫ = (‖n i‖)⁻¹ * ⟪n i, v i⟫ := by simp [u, real_inner_smul_left]
    dsimp only [h]; rw [h1]
    have := mul_pos (inv_pos.mpr (hn_pos i)) (hfac i).2.1
    linarith
  have hP0_u : ∀ z : E m₀, z ∈ P0 ↔ ∀ i, ⟪u i, z⟫ ≤ h i := by
    intro z
    change c + z ∈ P ↔ _
    rw [hP]
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left]
    have h1 : ⟪u i, z⟫ = (‖n i‖)⁻¹ * ⟪n i, z⟫ := by simp [u, real_inner_smul_left]
    have h2 : ⟪u i, v i⟫ = (‖n i‖)⁻¹ * ⟪n i, v i⟫ := by simp [u, real_inner_smul_left]
    have hnp : 0 < ‖n i‖ := hn_pos i
    dsimp only [h]; rw [h1, h2]
    constructor
    · intro hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnp.le)
      linarith
    · intro hle
      have h3 : (‖n i‖)⁻¹ * (2 * ⟪n i, z⟫) ≤ (‖n i‖)⁻¹ * ⟪n i, v i⟫ := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hnp.le
      rw [← mul_assoc, mul_inv_cancel₀ hnp.ne', one_mul, ← mul_assoc,
        mul_inv_cancel₀ hnp.ne', one_mul] at h4
      exact h4
  have h0_int : (0 : E m₀) ∈ interior P0 := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · let δ : ℝ := (Finset.univ.inf' hm h) / 2
      have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff hm).mpr fun i _ => hh_pos i)
      refine ⟨δ, hδ, fun z hz => (hP0_u z).mpr fun i => ?_⟩
      have hle : ⟪u i, z⟫ ≤ ‖u i‖ * ‖z‖ := real_inner_le_norm (u i) z
      have hz' : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hinf : Finset.univ.inf' hm h ≤ h i := Finset.inf'_le h (Finset.mem_univ i)
      have hδ_le : δ < h i := by dsimp only [δ]; linarith [hh_pos i]
      rw [hu_norm i, one_mul] at hle
      linarith
    · refine ⟨1, zero_lt_one, fun z _ => (hP0_u z).mpr fun i => (hm ⟨i, Finset.mem_univ i⟩).elim⟩
  have hvolP0_pos : 0 < volume P0 :=
    MeasureTheory.Measure.measure_pos_of_nonempty_interior volume ⟨0, h0_int⟩
  have hvolP0_lt_top : volume P0 < ⊤ := hP0_compact.measure_lt_top
  have hvolP0_toReal_pos : 0 < (volume P0).toReal :=
    ENNReal.toReal_pos hvolP0_pos.ne' hvolP0_lt_top.ne
  have hv_eq : ∀ i j, u i = u j → v i = v j := fun i j hij =>
    v_eq_of_u_eq_aux htile.2 hP hsym hfac hij
  have hh_eq : ∀ i j, u i = u j → h i = h j := fun i j hij => by
    dsimp only [h]; rw [hij, hv_eq i j hij]
  let F_flat (i : Fin m) : Set (E' m₀) :=
    {w : E' m₀ | (1 / 2 : ℝ) • v i + householder (u i) (mergeFun (0, w)) ∈ P0}
  have hF_compact : ∀ i, IsCompact (F_flat i) := fun i => by
    let φ : E' m₀ → E m₀ := fun w => (1 / 2 : ℝ) • v i + householder (u i) (mergeFun (0, w))
    have hφ_cont : Continuous φ :=
      continuous_const.add ((householder (u i)).continuous.comp
        ((splitLinearEquiv m₀).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_const.prodMk continuous_id)))
    have hclosed : IsClosed (F_flat i) := hP0_compact.isClosed.preimage hφ_cont
    have hbdd : Bornology.IsBounded (F_flat i) := by
      obtain ⟨R, hR⟩ := hP0_compact.isBounded.subset_closedBall 0
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R + ‖(1 / 2 : ℝ) • v i‖, fun w hw => ?_⟩
      have h1 : ‖φ w‖ ≤ R := by
        have hmem : φ w ∈ Metric.closedBall (0 : E m₀) R := hR hw
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have h2 : ‖w‖ = ‖φ w - (1 / 2 : ℝ) • v i‖ := by
        have h3 : φ w - (1 / 2 : ℝ) • v i = householder (u i) (mergeFun (0, w)) := by simp [φ]
        rw [h3, (householder (u i)).norm_map, norm_merge_zero]
      rw [Metric.mem_closedBall, dist_zero_right, h2]
      calc ‖φ w - (1 / 2 : ℝ) • v i‖ ≤ ‖φ w‖ + ‖(1 / 2 : ℝ) • v i‖ := norm_sub_le _ _
        _ ≤ R + ‖(1 / 2 : ℝ) • v i‖ := by linarith
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hF_area_pos : ∀ i, 0 < (volume (F_flat i)).toReal := fun i => by
    obtain ⟨r, hr, hball⟩ := (hfac i).2.2.1
    have hsub : Metric.ball (0 : E' m₀) r ⊆ F_flat i := fun w hw => by
      have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      let y := householder (u i) (mergeFun (0, w))
      have hy_norm : ‖y‖ < r := by simpa [y, (householder (u i)).norm_map, norm_merge_zero] using hwn
      have hy_perp_u : ⟪u i, y⟫ = 0 := by
        have h1 := (householder (u i)).inner_map_map (e0 m₀) (mergeFun (0, w))
        rw [householder_e0 (hu_norm i), inner_e0_merge_zero] at h1; exact h1
      have hy_perp_n : ⟪n i, y⟫ = 0 := by
        have h1 : ⟪u i, y⟫ = (‖n i‖)⁻¹ * ⟪n i, y⟫ := by simp [u, real_inner_smul_left]
        rw [hy_perp_u] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (hn_pos i).ne')
      simpa [F_flat, P0, y, add_assoc] using hball y hy_perp_n hy_norm
    have hpos : 0 < volume (F_flat i) :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hr) (measure_mono hsub)
    exact ENNReal.toReal_pos hpos.ne' (hF_compact i).measure_lt_top.ne
  have hF_sym : ∀ i w, w ∈ F_flat i ↔ -w ∈ F_flat i := by
    have haux : ∀ i w, w ∈ F_flat i → -w ∈ F_flat i := fun i w hw => by
      let y := householder (u i) (mergeFun (0, w))
      have hy_perp_u : ⟪u i, y⟫ = 0 := by
        have h1 := (householder (u i)).inner_map_map (e0 m₀) (mergeFun (0, w))
        rw [householder_e0 (hu_norm i), inner_e0_merge_zero] at h1; exact h1
      have hy_perp_n : ⟪n i, y⟫ = 0 := by
        have h1 : ⟪u i, y⟫ = (‖n i‖)⁻¹ * ⟪n i, y⟫ := by simp [u, real_inner_smul_left]
        rw [hy_perp_u] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (hn_pos i).ne')
      have heq_n : 2 * ⟪n i, (c + ((1 / 2 : ℝ) • v i + y)) - c⟫ = ⟪n i, v i⟫ := by
        rw [add_sub_cancel_left, inner_add_right, real_inner_smul_right, hy_perp_n, add_zero]; ring
      have hsh := (hfac i).2.2.2 (c + ((1 / 2 : ℝ) • v i + y)) hw heq_n
      have hsh0 : -(1 / 2 : ℝ) • v i + y ∈ P0 := by
        change c + (-(1 / 2 : ℝ) • v i + y) ∈ P
        convert hsh using 1; module
      have hneg0 : (1 / 2 : ℝ) • v i - y ∈ P0 := by
        have := (hP0_sym _).mp hsh0; convert this using 1; module
      change (1 / 2 : ℝ) • v i + householder (u i) (mergeFun (0, -w)) ∈ P0
      rw [mergeFun_zero_neg, map_neg, ← sub_eq_add_neg]; exact hneg0
    intro i w; exact ⟨haux i w, fun h1 => by simpa using haux i (-w) h1⟩
  have hF_eq : ∀ i j, u i = u j → F_flat i = F_flat j := fun i j hij => by
    ext w; simp [F_flat, hij, hv_eq i j hij]
  let U : Finset (E m₀) := Finset.univ.image u
  have hrep_ex : ∀ u₀ : E m₀, u₀ ∈ U → ∃ i : Fin m, u i = u₀ := fun u₀ hu₀ => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu₀; exact ⟨i, hi⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have huniv : P0 = Set.univ := by
      ext z; simp only [hP0_u, Set.mem_univ, iff_true]
      intro i; exact (hm0 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)).elim
    rw [huniv] at hvolP0_lt_top
    simp at hvolP0_lt_top
  let rep : E m₀ → Fin m := fun u₀ =>
    if h0 : u₀ ∈ U then Classical.choose (hrep_ex u₀ h0) else ⟨0, hm_pos⟩
  have hrep_spec : ∀ u₀ ∈ U, u (rep u₀) = u₀ := fun u₀ hu₀ => by
    simp only [rep, dif_pos hu₀]; exact Classical.choose_spec (hrep_ex u₀ hu₀)
  have hMink : ∀ (e y : E m₀), ‖e‖ = 1 →
      (volume P0).toReal * ⟪e, y⟫ =
        ∑ u₀ ∈ U, (1 / 2 : ℝ) * (volume (F_flat (rep u₀))).toReal *
          ⟪u₀, e⟫ * ⟪v (rep u₀), y⟫ := fun e y he =>
    minkowski_fubini_identity U (fun u₀ => v (rep u₀)) (fun u₀ => h (rep u₀))
      (fun u₀ hu₀ => hrep_spec u₀ hu₀ ▸ hu_norm (rep u₀))
      (fun u₀ hu₀ => by dsimp only [h]; rw [hrep_spec u₀ hu₀])
      (fun u₀ _ => hh_pos (rep u₀))
      P0 hP0_compact
      (fun z => by
        rw [hP0_u]
        constructor
        · intro hz u₀ hu₀
          have h1 := hz (rep u₀)
          rwa [hrep_spec u₀ hu₀] at h1
        · intro hz i
          have hiU : u i ∈ U := Finset.mem_image_of_mem u (Finset.mem_univ i)
          have h1 := hz (u i) hiU
          rwa [hh_eq (rep (u i)) i (hrep_spec (u i) hiU)] at h1)
      (fun u₀ => F_flat (rep u₀))
      (fun u₀ hu₀ => by simp [F_flat, hrep_spec u₀ hu₀])
      (fun u₀ _ => hF_compact (rep u₀))
      (fun u₀ _ => hF_sym (rep u₀))
      e y he
  let mult (i : Fin m) : ℕ := (Finset.univ.filter fun j : Fin m => u j = u i).card
  have hmult_pos : ∀ i, 0 < mult i := fun i =>
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  let w : Fin m → ℝ := fun i =>
    (volume (F_flat i)).toReal / (2 * (volume P0).toReal * ‖n i‖ * (mult i : ℝ))
  have hw_pos : ∀ i, 0 < w i := fun i => by
    apply div_pos (hF_area_pos i)
    have hmp : (0 : ℝ) < (mult i : ℝ) := Nat.cast_pos.mpr (hmult_pos i)
    have hnp := hn_pos i
    exact mul_pos (mul_pos (mul_pos two_pos hvolP0_toReal_pos) hnp) hmp
  refine ⟨w, hw_pos, ?_⟩
  have hbasis : ∀ (k : Fin (m₀ + 1)) (y : E m₀),
      ⟪∑ i : Fin m, (w i * ⟪n i, EuclideanSpace.single k (1 : ℝ)⟫) • v i, y⟫ =
        ⟪EuclideanSpace.single k (1 : ℝ), y⟫ := by
    intro k y
    let ek : E m₀ := EuclideanSpace.single k (1 : ℝ)
    have hek : ‖ek‖ = 1 := by simp [ek, PiLp.norm_single]
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    have hterm : ∀ i : Fin m,
        w i * ⟪n i, ek⟫ * ⟪v i, y⟫ =
          ((volume (F_flat i)).toReal / (2 * (volume P0).toReal * (mult i : ℝ))) *
            ⟪u i, ek⟫ * ⟪v i, y⟫ := fun i => by
      have hni : ⟪u i, ek⟫ = (‖n i‖)⁻¹ * ⟪n i, ek⟫ := by simp [u, real_inner_smul_left]
      have hnp : ‖n i‖ ≠ 0 := (hn_pos i).ne'
      dsimp only [w]; rw [hni]; field_simp [hnp]
    change ∑ i : Fin m, w i * ⟪n i, ek⟫ * ⟪v i, y⟫ = ⟪ek, y⟫
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := U)
      (fun i _ => Finset.mem_image_of_mem u (Finset.mem_univ i))]
    have hfib : ∀ u₀ ∈ U,
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => u j = u₀),
          ((volume (F_flat i)).toReal / (2 * (volume P0).toReal * (mult i : ℝ))) *
            ⟪u i, ek⟫ * ⟪v i, y⟫ =
        ((1 / 2 : ℝ) * (volume (F_flat (rep u₀))).toReal * ⟪u₀, ek⟫ * ⟪v (rep u₀), y⟫) /
          (volume P0).toReal := fun u₀ hu₀ => by
      have hru : u (rep u₀) = u₀ := hrep_spec u₀ hu₀
      let fib := Finset.univ.filter (fun j : Fin m => u j = u₀)
      have hfib_ne : fib.Nonempty := ⟨rep u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩⟩
      have hfib_card : (fib.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hfib_ne).ne'
      have hconst : ∀ i ∈ fib,
          ((volume (F_flat i)).toReal / (2 * (volume P0).toReal * (mult i : ℝ))) *
            ⟪u i, ek⟫ * ⟪v i, y⟫ =
          ((volume (F_flat (rep u₀))).toReal / (2 * (volume P0).toReal * (fib.card : ℝ))) *
            ⟪u₀, ek⟫ * ⟪v (rep u₀), y⟫ := fun i hi => by
        have hui : u i = u₀ := (Finset.mem_filter.mp hi).2
        have h1 : F_flat i = F_flat (rep u₀) := hF_eq i (rep u₀) (hui.trans hru.symm)
        have h2 : v i = v (rep u₀) := hv_eq i (rep u₀) (hui.trans hru.symm)
        have h3 : mult i = fib.card := by
          dsimp only [mult, fib]; rw [hui]
        rw [h1, h2, h3, hui]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      field_simp [hfib_card, hvolP0_toReal_pos.ne']
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_div, ← hMink ek y hek]
    rw [mul_div_cancel_left₀ _ hvolP0_toReal_pos.ne']
  intro x
  apply ext_inner_right ℝ
  intro y
  have hx : x = ∑ k : Fin (m₀ + 1), x k • EuclideanSpace.single k (1 : ℝ) := by
    have hrepr := (EuclideanSpace.basisFun (Fin (m₀ + 1)) ℝ).sum_repr' x
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hrepr.symm
  have h1 : ∑ i : Fin m, (w i * ⟪n i, x⟫) • v i =
      ∑ k : Fin (m₀ + 1), x k • ∑ i : Fin m, (w i * ⟪n i, EuclideanSpace.single k (1 : ℝ)⟫) • v i := by
    have hstep : ∀ i : Fin m,
        (w i * ⟪n i, x⟫) • v i =
          ∑ k : Fin (m₀ + 1), x k • ((w i * ⟪n i, EuclideanSpace.single k (1 : ℝ)⟫) • v i) := fun i => by
      conv_lhs => rw [hx]
      rw [inner_sum]
      simp_rw [real_inner_smul_right]
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]; congr 1; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (Finset.smul_sum).symm
  rw [h1, sum_inner]
  conv_rhs => rw [hx, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left, hbasis k y]

end MainAssembly

end VoronoiH2Proof

theorem OMA.solution : OMA.R_wp_voronoi_diagram_R1_H2_R1_H3_R1.H2 := by
  intro d m hd F b c v n
  dsimp only
  intro hdata
  obtain ⟨m₀, rfl⟩ : ∃ m₀, d = m₀ + 1 := ⟨d - 1, by omega⟩
  exact VoronoiH2Proof.positive_identity_decomposition F b c v n
    hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2

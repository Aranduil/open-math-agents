import OMAStatements.S_fewest_points_spherical_8_design_s3

-- Reduction fewest-points-spherical-8-design-s3.R1 of Fewest points in a spherical 8-design on the 3-sphere
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_fewest_points_spherical_8_design_s3_R1

open OMA.S_fewest_points_spherical_8_design_s3
open MeasureTheory
open scoped RealInnerProductSpace
open scoped Pointwise

-- A single scalar energy suffices for the upper bound. The fivefold orbit
-- construction of M. Bimrose is a natural source of witnesses.

def H1 : Prop := ∃ x : Fin 95 → (EuclideanSpace ℝ (Fin 4)), Function.Injective x ∧ (∀ i, ‖x i‖ = 1) ∧
    128 * (∑ i, ∑ j, (1+⟪x i,x j⟫)^8) = 2431*(95:ℝ)^2

-- Exclude 31 through 64 retained points via the residual matrices.
-- The 30 unit probes can be chosen once for the entire range.
-- One candidate uses lexicographically ordered triples in [-2,2]³ of integers.
-- For s = a² + b² + c² take (4a,4b,4c,s-4)/(s+4) at zero-based indices
-- 1,49,115,109,46,76,34,123,35,12,112,63,57,67,61,53,62,96,32,88,
-- 86,55,36,82,43,66,4,100,37,87.
def H2 : Prop := ∃ p : Fin 30 → (EuclideanSpace ℝ (Fin 4)), (∀ i, ‖p i‖ = 1) ∧
    let t := fun i j => ⟪p i,p j⟫
    let C := Matrix.of fun i j => (1+2*t i j^2)/24 + (3*t i j+2*t i j^3)/64
    0 < C.det ∧
    ∀ n : ℕ, 61 ≤ n → n ≤ 94 → ∀ z : Fin (n-30) → (EuclideanSpace ℝ (Fin 4)), (∀ i, ‖z i‖ = 1) →
    let K : ℝ → ℝ := fun s => 3-12*s-48*s^2+32*s^3+80*s^4
    let Q := 1 - (n:ℝ)⁻¹ • Matrix.of fun i j => K ⟪z i,z j⟫
    let f := fun k i => ⟪p i,z k⟫^2 + ⟪p i,z k⟫^3
    let M := Matrix.of fun i j => n*C i j - ∑ k, f k i * f k j
    let D := fun u : (EuclideanSpace ℝ (Fin 4)) => M⁻¹ * Matrix.of fun i j =>
      n*((1+2*t i j+2*t i j^2)*(⟪p i,u⟫+⟪p j,u⟫)/64) - ∑ k, f k i * f k j * ⟪u,z k⟫
    Q.PosSemidef → Q.rank ≤ n-55 →
    M.PosDef → (n:ℝ)^30 * C.det ≤ n.choose 30 * M.det →
    (∀ u v, D u * D v = D v * D u) →
    (∑ j : Fin 4, (D (EuclideanSpace.single j 1))^2) = 1 →
    (∀ u : (EuclideanSpace ℝ (Fin 4)), ‖u‖ = 1 →
      ((D u)^7).trace + (∑ k, ⟪u,z k⟫^7) = 0 ∧
      ((D u)^8).trace + (∑ k, ⟪u,z k⟫^8) = 7*n/128) → False

-- First derive all eight directional moments for any design.
-- Orthogonal invariance uses the cone formula for volume.toSphere.

variable {n : ℕ} {x : Fin n → (EuclideanSpace ℝ (Fin 4))}

private lemma design_pos (h : IsDesign x) : 0 < n := by
  let : NeZero (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  have h0 := h.2.2 1 (by simp)
  by_contra! hn
  have he : n = 0 := by omega
  simp only [he, Nat.cast_zero, inv_zero, zero_mul, map_one, average_const] at h0
  exact zero_ne_one h0

private lemma sphere_inv (e : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) (f : (EuclideanSpace ℝ (Fin 4)) → ℝ) :
    (⨍ y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), f (e y) ∂volume.toSphere) = ⨍ y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), f y ∂volume.toSphere := by
  let g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {
    toFun := fun y => ⟨e y, by simp⟩
    invFun := fun y => ⟨e.symm y, by simp⟩
    left_inv := fun y => Subtype.ext (e.symm_apply_apply y)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hg : MeasurePreserving g volume.toSphere volume.toSphere := by
    refine ⟨g.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply g.measurable hs, Measure.toSphere_apply' _ (g.measurable hs),
      Measure.toSphere_apply' _ hs]
    have hm : Set.Ioo (0:ℝ) 1 • ((↑) '' (g ⁻¹' s) : Set (EuclideanSpace ℝ (Fin 4))) =
        e ⁻¹' (Set.Ioo (0:ℝ) 1 • ((↑) '' s : Set (EuclideanSpace ℝ (Fin 4)))) := by
      ext z
      constructor
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨r, hr, e y, ⟨g y, hy, rfl⟩, (map_smul e r (y : (EuclideanSpace ℝ (Fin 4)))).symm⟩
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hz⟩
        refine ⟨r, hr, e.symm y, ⟨g.symm y, ?_, rfl⟩, ?_⟩
        · change g (g.symm y) ∈ s; simpa using hy
        · exact e.injective (by rw [map_smul, e.apply_symm_apply]; exact hz)
    rw [hm, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  rw [average_eq, average_eq]
  congr 1
  exact hg.integral_comp g.measurableEmbedding (fun y => f y)

open MvPolynomial in
private lemma dot_avg (h : IsDesign x) (a : (EuclideanSpace ℝ (Fin 4))) (k : ℕ) (hk : k ≤ 8) :
    (n : ℝ)⁻¹ * ∑ i, ⟪a, x i⟫ ^ k = ⨍ y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ⟪a, (y : (EuclideanSpace ℝ (Fin 4)))⟫ ^ k ∂volume.toSphere := by
  let p : MvPolynomial (Fin 4) ℝ := ∑ j, C (a j) * X j
  have hp : p.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have hv (z : (EuclideanSpace ℝ (Fin 4))) : eval (WithLp.equiv 2 (Fin 4 → ℝ) z) (p ^ k) = ⟪a,z⟫ ^ k := by
    simp [p, PiLp.inner_apply, mul_comm]
  have ht := h.2.2 (p ^ k) ((totalDegree_pow p k).trans
    ((Nat.mul_le_mul_left k hp).trans (by simpa using hk)))
  simp_rw [hv] at ht
  exact ht

private lemma dot_inv (h : IsDesign x) {a b : (EuclideanSpace ℝ (Fin 4))} (hab : ‖a‖ = ‖b‖) {k : ℕ} (hk : k ≤ 8) :
    ∑ i, ⟪a,x i⟫ ^ k = ∑ i, ⟪b,x i⟫ ^ k := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast design_pos h
  apply mul_left_cancel₀ (inv_ne_zero hn.ne')
  rw [dot_avg h a k hk, dot_avg h b k hk]
  let e : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)) := (ℝ ∙ (a - b))ᗮ.reflection
  have he : e a = b := Submodule.reflection_sub hab
  have heq := sphere_inv e (fun z => ⟪b,z⟫ ^ k)
  rw [← he] at heq
  simp only [LinearIsometryEquiv.inner_map_map] at heq
  rw [he] at heq
  exact heq

private lemma dot_odd (h : IsDesign x) (a : (EuclideanSpace ℝ (Fin 4))) {k : ℕ} (hk : k ≤ 8) (ho : Odd k) :
    ∑ i, ⟪a,x i⟫ ^ k = 0 := by
  have hh := dot_inv h (norm_neg a) hk
  simp only [inner_neg_left, ho.neg_pow, Finset.sum_neg_distrib] at hh
  linarith

private lemma dot_even (h : IsDesign x) (a : (EuclideanSpace ℝ (Fin 4))) (ha : ‖a‖ = 1) (v : (EuclideanSpace ℝ (Fin 4))) {m : ℕ} (hm : 2*m ≤ 8) :
    ∑ i, ⟪v,x i⟫ ^ (2*m) = (∑ i, ⟪a,x i⟫ ^ (2*m)) * (‖v‖^2)^m := by
  have hh : ‖v‖ = ‖‖v‖ • a‖ := by simp [norm_smul, ha]
  rw [dot_inv h hh hm, ← pow_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, mul_pow, mul_comm]

-- Differentiate the even moment in a line direction twice, then sum
-- over an orthonormal basis to contract the last two factors.

private lemma two_derivs (u v : Fin n → ℝ) (m : ℕ) (b c : ℝ)
    (hf : ∀ t : ℝ, ∑ i, (u i + t * v i) ^ (2*m+2) = c * (1 + 2*t*b + t^2) ^ (m+1)) :
    (2*(m:ℝ)+1) * ∑ i, (u i ^ (2*m) * v i ^ 2) = c * (1 + 2*m*b^2) := by
  have d (i : Fin n) (t : ℝ) : HasDerivAt (fun s => u i + s * v i) (v i) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (v i)).const_add (u i))
  have q (t : ℝ) : HasDerivAt (fun s => 1 + 2*s*b + s^2) (2*b+2*t) t := by
    simpa using ((((hasDerivAt_id' t).const_mul 2).mul_const b).const_add 1).fun_add
      ((hasDerivAt_id' t).fun_pow 2)
  have hf' : (fun t : ℝ => ∑ i, (u i + t * v i) ^ (2*m+1) * v i) =
      (fun t => c * (1 + 2*t*b + t^2) ^ m * (b+t)) := by
    funext t
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (d i t).fun_pow (2*m+2))
    have h2 := ((q t).fun_pow (m+1)).const_mul c
    rw [show (fun t : ℝ => ∑ i, (u i + t * v i) ^ (2*m+2)) = _ from funext hf] at h1
    have h3 := h1.unique h2
    simp only [Nat.add_sub_cancel, show 2*m+2-1=2*m+1 by omega, mul_assoc,
      ← Finset.mul_sum] at h3
    push_cast at h3
    apply mul_left_cancel₀ (show 2*(m:ℝ)+2 ≠ 0 by positivity)
    linear_combination h3
  have h4 := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((d i 0).fun_pow (2*m+1)).mul_const (v i))
  have h5 := (((q 0).fun_pow m).const_mul c).mul ((hasDerivAt_id' (0:ℝ)).const_add b)
  rw [hf'] at h4
  have h6 := h4.unique h5
  simp only [Nat.add_sub_cancel, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero, one_pow, mul_one, mul_assoc, ← sq, ← Finset.mul_sum] at h6
  push_cast at h6
  linear_combination h6

private lemma dot_step (h : IsDesign x) (a : (EuclideanSpace ℝ (Fin 4))) (ha : ‖a‖ = 1) (m : ℕ) (hm : 2*(m+1) ≤ 8) :
    (2*(m:ℝ)+1) * ∑ i, ⟪a,x i⟫ ^ (2*m) =
      (4+2*(m:ℝ)) * ∑ i, ⟪a,x i⟫ ^ (2*(m+1)) := by
  let c := ∑ i, ⟪a,x i⟫ ^ (2*(m+1))
  have hc (j : Fin 4) : (2*(m:ℝ)+1) * ∑ i, (⟪a,x i⟫ ^ (2*m) * (x i j)^2) =
      c * (1 + 2*m*(a j)^2) := by
    apply two_derivs (fun i => ⟪a,x i⟫) (fun i => x i j) m (a j) c
    intro t
    have hd := dot_even h a ha (a + t • EuclideanSpace.single j (1:ℝ)) hm
    rw [norm_add_sq_real, ha, norm_smul, real_inner_smul_right, real_inner_comm,
        EuclideanSpace.inner_single_left] at hd
    simpa [c, mul_add, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      mul_assoc] using hd
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hc j)
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ha] at hs
  simp_rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, h.2.1] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    one_pow, mul_one] at hs
  exact hs.trans (mul_comm _ _)

private lemma dot_moments (h : IsDesign x) (a : (EuclideanSpace ℝ (Fin 4))) (ha : ‖a‖ = 1) :
    (∑ i, ⟪a,x i⟫) = 0 ∧
    (∑ i, ⟪a,x i⟫ ^ 2) = n / 4 ∧
    (∑ i, ⟪a,x i⟫ ^ 3) = 0 ∧
    (∑ i, ⟪a,x i⟫ ^ 4) = n / 8 ∧
    (∑ i, ⟪a,x i⟫ ^ 5) = 0 ∧
    (∑ i, ⟪a,x i⟫ ^ 6) = 5 * n / 64 ∧
    (∑ i, ⟪a,x i⟫ ^ 7) = 0 ∧
    (∑ i, ⟪a,x i⟫ ^ 8) = 7 * n / 128 := by
  have h2 := dot_step h a ha 0 (by decide)
  have h4 := dot_step h a ha 1 (by decide)
  have h6 := dot_step h a ha 2 (by decide)
  have h8 := dot_step h a ha 3 (by decide)
  norm_num at h2 h4 h6 h8
  refine ⟨?_, ?_, dot_odd h a (by decide) (by decide), ?_,
    dot_odd h a (by decide) (by decide), ?_, dot_odd h a (by decide) (by decide), ?_⟩
  · simpa using dot_odd h a (k := 1) (by decide) (by decide)
  all_goals linarith

-- For any difference D of two averaging functionals, the quadratic
-- expression D_y D_z p(y)p(z)(1 + y·z)^k is a sum of squares. Vanishing
-- forces D to annihilate all products p f with f of degree at most k.

open MvPolynomial in
private lemma kernel_pos (D : MvPolynomial (Fin 4) ℝ →+ ℝ)
    (hc : ∀ t p, D (C t * p) = t * D p) (k : ℕ) (p : MvPolynomial (Fin 4) ℝ) :
    ∃ q : MvPolynomial (Fin 4) ℝ,
      (∀ y : (EuclideanSpace ℝ (Fin 4)), eval y.ofLp q = D (p * (1 + ∑ j, C (y j) * X j)^k)) ∧
      0 ≤ D (p*q) ∧
      (D (p*q) = 0 → ∀ f, f.totalDegree ≤ k → D (p*f) = 0) := by
  induction k generalizing p with
  | zero =>
    refine ⟨C (D p), by simp, ?_, ?_⟩
    · rw [mul_comm, hc]
      exact mul_self_nonneg _
    · rw [mul_comm, hc, mul_self_eq_zero]
      intro he f hf
      rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hf), mul_comm, hc, he, mul_zero]
  | succ k ih =>
    obtain ⟨q, hq, hqp, hqz⟩ := ih p
    choose g hg hgp hgz using fun j : Fin 4 => ih (p * X j)
    let r := q + ∑ j, X j * g j
    have hr : D (p*r) = D (p*q) + ∑ j, D (p*X j * g j) := by
      simp [r, mul_add, Finset.mul_sum, map_sum, mul_assoc]
    refine ⟨r, ?_, ?_, ?_⟩
    · intro y
      rw [pow_succ, mul_add, mul_one, Finset.mul_sum, mul_add, Finset.mul_sum, map_add,
        map_sum]
      simp only [map_add, map_sum, map_mul, eval_X, hq, hg]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← hc]
      congr 1
      ring
    · rw [hr]
      exact add_nonneg hqp (Finset.sum_nonneg fun j _ => hgp j)
    · rw [hr, add_eq_zero_iff_of_nonneg hqp (Finset.sum_nonneg fun j _ => hgp j),
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgp j)]
      rintro ⟨hz, hj⟩ f hf
      have hmon (d : Fin 4 →₀ ℕ) (a : ℝ) :
          (monomial d a).totalDegree ≤ k+1 → D (p * monomial d a) = 0 := by
        apply induction_on_monomial (motive := fun b => b.totalDegree ≤ k+1 → D (p*b) = 0)
        · intro a _
          exact hqz hz _ (by simp)
        · intro b j _ hb
          by_cases h : b = 0
          · simp [h]
          rw [totalDegree_mul_of_isDomain h (X_ne_zero j), totalDegree_X] at hb
          rw [mul_comm b, ← mul_assoc]
          exact hgz j (hj j (Finset.mem_univ j)) b (Nat.le_of_succ_le_succ hb)
      rw [f.as_sum, Finset.mul_sum, map_sum]
      exact Finset.sum_eq_zero fun d hd => hmon d _ ((totalDegree_monomial_le _ _).trans
        ((le_totalDegree hd).trans hf))

open MvPolynomial in
private lemma design_of_constant (hn : 0 < n) (hx : ∀ i, ‖x i‖ = 1) (hj : Function.Injective x)
    (c : ℝ) (ht : ∀ y : (EuclideanSpace ℝ (Fin 4)), ‖y‖ = 1 → ∑ i, (1 + ⟪y,x i⟫)^8 = c) : IsDesign x := by
  let : NeZero (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  let a : (EuclideanSpace ℝ (Fin 4)) := x ⟨0,hn⟩
  let B := ⨍ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (1 + ⟪a,(z : (EuclideanSpace ℝ (Fin 4)))⟫)^8 ∂volume.toSphere
  have hb (y : (EuclideanSpace ℝ (Fin 4))) (hy : ‖y‖ = 1) :
      (⨍ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (1 + ⟪y,(z : (EuclideanSpace ℝ (Fin 4)))⟫)^8 ∂volume.toSphere) = B := by
    let e : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)) := (ℝ ∙ (a - y))ᗮ.reflection
    have he : e a = y := Submodule.reflection_sub ((hx _).trans hy.symm)
    have h := sphere_inv e (fun z => (1 + ⟪y,z⟫)^8)
    rw [← he] at h
    simp only [LinearIsometryEquiv.inner_map_map] at h
    rw [he] at h
    exact h.symm
  let d (p : MvPolynomial (Fin 4) ℝ) :=
    (n:ℝ)⁻¹ * ∑ i, eval (x i).ofLp p - ⨍ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), eval (z : (EuclideanSpace ℝ (Fin 4))).ofLp p ∂volume.toSphere
  have hi (p : MvPolynomial (Fin 4) ℝ) :
      Integrable (fun z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => eval (z : (EuclideanSpace ℝ (Fin 4))).ofLp p) volume.toSphere :=
    ((continuous_eval p).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp
      continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D : MvPolynomial (Fin 4) ℝ →+ ℝ := {
    toFun := d
    map_zero' := by simp [d, average_eq]
    map_add' := by
      intro p q
      simp only [d, map_add, Finset.sum_add_distrib, average_eq, integral_add (hi p) (hi q),
        smul_eq_mul]
      ring }
  have hc (t : ℝ) (p : MvPolynomial (Fin 4) ℝ) : D (C t*p) = t * D p := by
    change d _ = t * d p
    simp only [d, map_mul, eval_C, ← Finset.mul_sum, average_eq, integral_const_mul, smul_eq_mul]
    ring
  obtain ⟨q, hq, _, hqz⟩ := kernel_pos D hc 8 1
  have he (y : (EuclideanSpace ℝ (Fin 4))) (hy : ‖y‖ = 1) : eval y.ofLp q = (n:ℝ)⁻¹ * c - B := by
    have hl (z : (EuclideanSpace ℝ (Fin 4))) : eval z.ofLp ((1 + ∑ j, C (y j) * X j : MvPolynomial (Fin 4) ℝ)^8) =
        (1 + ⟪y,z⟫)^8 := by simp [PiLp.inner_apply, mul_comm]
    rw [hq, one_mul]
    change d _ = _
    simp only [d, hl, ht y hy, hb y hy]
  have hd : D (1*q) = 0 := by
    rw [one_mul]
    change d q = 0
    have he' (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := he (z : (EuclideanSpace ℝ (Fin 4))) (by simp)
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [d, fun i => he (x i) (hx i), he', average_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn', sub_self]
  refine ⟨hj, hx, fun f hf => sub_eq_zero.mp ?_⟩
  have hs := hqz hd f hf
  rw [one_mul] at hs
  exact hs

-- Positive definiteness of U_k on the three-sphere. Write a unit vector
-- as two complex numbers. For its two-by-two unitary matrix, the trace
-- on degree k binary forms satisfies the Chebyshev recurrence.

open Polynomial
open scoped ComplexConjugate

private lemma trace_u (a b c d : ℂ) (t : ℝ) (hs : a+d = 2*t) (hp : a*d-b*c = 1)
    (k : ℕ) :
    (∑ r ∈ Finset.range (k+1),
      ((C a * X + C b)^r * (C c * X + C d)^(k-r)).coeff r) =
      Complex.ofReal ((Chebyshev.U ℝ k).eval t) := by
  let A := C a * X + C b
  let D := C c * X + C d
  let T (n : ℕ) := ∑ r ∈ Finset.range (n+1), (A^r * D^(n-r)).coeff r
  let W (n : ℕ) := ∑ r ∈ Finset.range (n+1), (A^r * D^(n-r)).coeff (r+1)
  have lin (u v : ℂ) (p : ℂ[X]) (r : ℕ) :
      ((C u * X + C v) * p).coeff (r+1) = u * p.coeff r + v * p.coeff (r+1) := by
    rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_mul]
  have tr (n : ℕ) : T (n+1) = a * T n + b * W n + d^(n+1) := by
    unfold T W
    rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      rw [Nat.add_sub_add_right, pow_succ', mul_assoc]
      exact lin a b _ r
    · simp [D, coeff_zero_eq_eval_zero]
  have wr (n : ℕ) : W (n+1) = c * T n + d * W n := by
    unfold T W
    rw [Finset.sum_range_succ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have ha : A.natDegree ≤ 1 := by
      exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_mul_le).trans (by simp)) (by simp))
    have hzero : (A^(n+1)).coeff (n+1+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ ha)) (by simp))
    rw [Nat.sub_self, pow_zero, mul_one, hzero, add_zero]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show n+1-r = n-r+1 by have := Finset.mem_range.mp hr; omega,
        pow_succ', mul_left_comm]
    exact lin c d _ r
  have hrec (n : ℕ) : T (n+2) = 2*(t:ℂ)*T (n+1) - T n := by
    rw [← hs, ← one_mul (T n), ← hp, tr (n+1), wr n, tr n, pow_succ d (n+1)]
    ring
  change T k = _
  induction k using Nat.twoStepInduction with
  | zero => simp [T]
  | one =>
    have z : T 0 = 1 := by simp [T]
    have w : W 0 = 0 := by simp [W, coeff_one]
    simpa [tr 0, z, w] using hs
  | more k ih ih' =>
    rw [hrec, ih, ih', show ((k+2:ℕ):ℤ) = (k:ℤ)+2 by omega, Chebyshev.U_add_two]
    simp

private lemma binom_coeff {R : Type*} [CommRing R] (a b : R) (k r : ℕ) (hr : r ≤ k) :
    ((C a * X + C b)^k).coeff r = a^r * b^(k-r) * (k.choose r:R) := by
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
  · rw [mul_pow, ← map_pow, ← map_pow, show (↑(k.choose r) : R[X]) = C (↑(k.choose r) : R)
        by simp, coeff_mul_C, coeff_mul_C, coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [mul_pow, ← map_pow, ← map_pow, show (↑(k.choose j) : R[X]) = C (↑(k.choose j) : R)
        by simp, coeff_mul_C, coeff_mul_C, coeff_C_mul_X_pow, if_neg (Ne.symm hj), zero_mul,
        zero_mul]

-- Extract equal powers of the two variables in the binomial expansion
-- to obtain a Gram representation, with positive binomial weights.

private lemma mix_coeff (p q p' q' A D : ℂ[X])
    (he : p.map C * C (p'.map (conj : ℂ →+* ℂ)) +
          q.map C * C (q'.map (conj : ℂ →+* ℂ)) = C A * X + C D)
    (k r : ℕ) (hr : r ≤ k) :
    (A^r * D^(k-r)).coeff r = ∑ l ∈ Finset.range (k+1),
      ((k.choose l : ℂ) / k.choose r) *
       ((p^l * q^(k-l)).coeff r * conj ((p'^l * q'^(k-l)).coeff r)) := by
  have h := binom_coeff A D k r hr
  rw [← he, add_pow, finsetSum_coeff] at h
  have hn : (k.choose r : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  apply mul_right_cancel₀ hn
  rw [Finset.sum_mul, ← coeff_mul_C, map_natCast, ← h, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← Polynomial.map_pow, ← Polynomial.map_pow,
    ← Polynomial.map_mul, ← map_pow, ← map_pow, ← map_mul, ← Polynomial.map_pow,
    ← Polynomial.map_pow, ← Polynomial.map_mul]
  rw [show (↑(k.choose l) : ℂ[X][X]) = C (C (↑(k.choose l) : ℂ)) by simp,
    coeff_mul_C, coeff_mul_C, coeff_mul_C, coeff_map, coeff_C_mul, coeff_map]
  field_simp

private lemma spin_gram (u v w z : ℂ) (hu : u * conj u + v * conj v = 1)
    (hw : w * conj w + z * conj z = 1)
    (t : ℝ) (ht : u*conj w + v*conj z + (conj u*w + conj v*z) = 2*t)
    (k : ℕ) :
    Complex.ofReal ((Chebyshev.U ℝ k).eval t) =
      ∑ r ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        ((k.choose l : ℂ) / k.choose r) *
        ((((C u * X + C (-conj v))^l * (C v * X + C (conj u))^(k-l)).coeff r) *
          conj (((C w * X + C (-conj z))^l * (C z * X + C (conj w))^(k-l)).coeff r)) := by
  let a := u*conj w + v*conj z
  let b := v*w-u*z
  let c := conj u*conj z-conj v*conj w
  let d := conj u*w + conj v*z
  have hp : a*d-b*c = 1 := by
    calc
      _ = (u * conj u + v * conj v) * (w * conj w + z * conj z) := by unfold a b c d; ring
      _ = 1 := by rw [hu, hw, one_mul]
  rw [← trace_u a b c d t ht hp k]
  apply Finset.sum_congr rfl
  intro r hr
  apply mix_coeff _ _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  simp only [a, b, c, d, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul, map_C, map_X,
     map_add, map_sub, map_mul, map_neg, starRingEnd_self_apply]
  ring

private lemma gram_sum_nonneg {ι : Type} [Fintype ι] (k : ℕ)
    (f : ℕ → ℕ → ι → ℂ) (g : ι → ι → ℝ)
    (h : ∀ i j, Complex.ofReal (g i j) =
      ∑ r ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        ((k.choose l : ℂ) / k.choose r) * (f r l i * conj (f r l j))) :
    0 ≤ ∑ i, ∑ j, g i j := by
  have he : ∑ i, ∑ j, g i j =
      ∑ r ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        ((k.choose l : ℝ) / k.choose r) * Complex.normSq (∑ i, f r l i) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, h, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, ← Complex.mul_conj, map_sum]
    simp_rw [show ∀ i, (∑ j, ∑ r ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        ((k.choose l : ℂ) / k.choose r) * (f r l i * conj (f r l j))) = _ from
      fun i => Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [show ∀ i, (∑ j, ∑ l ∈ Finset.range (k+1),
        ((k.choose l : ℂ) / k.choose r) * (f r l i * conj (f r l j))) = _ from
      fun i => Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [he]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)

private lemma sphere_wpd {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → (EuclideanSpace ℝ (Fin 4))) (hx : ∀ i, ‖x i‖ = 1) (k : ℕ) :
    0 ≤ ∑ i, ∑ j, w i * w j * (Chebyshev.U ℝ k).eval ⟪x i,x j⟫ := by
  let u (i : ι) : ℂ := ⟨x i 0, x i 1⟩
  let v (i : ι) : ℂ := ⟨x i 2, x i 3⟩
  have hu (i : ι) : u i * conj (u i) + v i * conj (v i) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← Complex.ofReal_one]
    apply congrArg Complex.ofReal
    have hi := EuclideanSpace.real_norm_sq_eq (x i)
    rw [hx i] at hi
    simp [Fin.sum_univ_succ] at hi
    simp [Complex.normSq_apply, u, v]
    nlinarith
  let f (r l : ℕ) (i : ι) :=
    ((C (u i) * X + C (-conj (v i)))^l * (C (v i) * X + C (conj (u i)))^(k-l)).coeff r
  apply gram_sum_nonneg k (fun r l i => w i * f r l i)
  intro i j
  have hg := spin_gram _ _ _ _ (hu i) (hu j) ⟪x i,x j⟫ (by
    apply Complex.ext <;> simp [u, v, PiLp.inner_apply, Fin.sum_univ_succ] <;> ring) k
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hg]
  simp only [Finset.mul_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  unfold f
  ring

private lemma sphere_pd {n : ℕ} (x : Fin n → (EuclideanSpace ℝ (Fin 4))) (hx : ∀ i, ‖x i‖ = 1) (k : ℕ) :
    0 ≤ ∑ i, ∑ j, (Chebyshev.U ℝ k).eval ⟪x i,x j⟫ := by
  simpa using sphere_wpd (fun _ => 1) x hx k

-- The nonconstant part of the degree eight energy is positive definite.
-- Varying the coefficient of a single extra point gives constancy when
-- the energy bound is attained.

set_option maxHeartbeats 600000 in
private lemma expand_eight (t : ℝ) :
    256*(1+t)^8-4862 =
      7072*(Chebyshev.U ℝ 1).eval t +
      6188*(Chebyshev.U ℝ 2).eval t +
      3808*(Chebyshev.U ℝ 3).eval t +
      1700*(Chebyshev.U ℝ 4).eval t +
      544*(Chebyshev.U ℝ 5).eval t +
      119*(Chebyshev.U ℝ 6).eval t +
      16*(Chebyshev.U ℝ 7).eval t +
      (Chebyshev.U ℝ 8).eval t := by
  let f (k : ℤ) := (Chebyshev.U ℝ k).eval t
  have recu (k : ℤ) : f (k+2) = 2*t*f (k+1) - f k := by
    simp [f, Chebyshev.U_add_two]
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = 2*t := by simp [f]
  have h2 : f 2 = -1 + 4*t^2 := by
    rw [show (2:ℤ) = 0+2 by decide, recu, show (0:ℤ)+1 = 1 by decide, h1, h0]
    ring
  have h3 : f 3 = -4*t + 8*t^3 := by
    rw [show (3:ℤ) = 1+2 by decide, recu, show (1:ℤ)+1 = 2 by decide, h2, h1]
    ring
  have h4 : f 4 = 1 - 12*t^2 + 16*t^4 := by
    rw [show (4:ℤ) = 2+2 by decide, recu, show (2:ℤ)+1 = 3 by decide, h3, h2]
    ring
  have h5 : f 5 = 6*t - 32*t^3 + 32*t^5 := by
    rw [show (5:ℤ) = 3+2 by decide, recu, show (3:ℤ)+1 = 4 by decide, h4, h3]
    ring
  have h6 : f 6 = -1 + 24*t^2 - 80*t^4 + 64*t^6 := by
    rw [show (6:ℤ) = 4+2 by decide, recu, show (4:ℤ)+1 = 5 by decide, h5, h4]
    ring
  have h7 : f 7 = -8*t + 80*t^3 - 192*t^5 + 128*t^7 := by
    rw [show (7:ℤ) = 5+2 by decide, recu, show (5:ℤ)+1 = 6 by decide, h6, h5]
    ring
  have h8 : f 8 = 1 - 40*t^2 + 240*t^4 - 448*t^6 + 256*t^8 := by
    rw [show (8:ℤ) = 6+2 by decide, recu, show (6:ℤ)+1 = 7 by decide, h7, h6]
    ring
  change _ = 7072*f 1 + 6188*f 2 + 3808*f 3 + 1700*f 4 + 544*f 5 + 119*f 6 + 16*f 7 + f 8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

set_option maxHeartbeats 600000 in
private lemma energy_nonneg {ι : Type} [Fintype ι] (w : ι → ℝ)
    (y : ι → (EuclideanSpace ℝ (Fin 4))) (hy : ∀ i, ‖y i‖ = 1) :
    0 ≤ ∑ i, ∑ j, w i * w j * (256*(1+⟪y i,y j⟫)^8-4862) := by
  simp only [expand_eight, mul_add, Finset.sum_add_distrib]
  have h1 := sphere_wpd w y hy 1
  have h2 := sphere_wpd w y hy 2
  have h3 := sphere_wpd w y hy 3
  have h4 := sphere_wpd w y hy 4
  have h5 := sphere_wpd w y hy 5
  have h6 := sphere_wpd w y hy 6
  have h7 := sphere_wpd w y hy 7
  have h8 := sphere_wpd w y hy 8
  have h (k : ℤ) (c : ℝ) : ∀ i j, w i * w j * (c * (Chebyshev.U ℝ k).eval ⟪y i,y j⟫) =
      c * (w i * w j * (Chebyshev.U ℝ k).eval ⟪y i,y j⟫) := by intros; ring
  simp only [h, ← Finset.mul_sum]
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6 h7 h8
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma design_of_energy (hn : 0 < n) (hx : ∀ i, ‖x i‖ = 1) (hj : Function.Injective x)
    (he : 128 * (∑ i, ∑ j, (1+⟪x i,x j⟫)^8) = 2431*(n:ℝ)^2) : IsDesign x := by
  let F (u v : (EuclideanSpace ℝ (Fin 4))) := 256*(1+⟪u,v⟫)^8-4862
  have he' : (∑ i, ∑ j, F (x i) (x j)) = 0 := by
    simp only [F, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  apply design_of_constant hn hx hj (4862*(n:ℝ)/256)
  intro a ha
  let y : Option (Fin n) → (EuclideanSpace ℝ (Fin 4)) := fun i => i.elim a x
  have hy : ∀ i, ‖y i‖ = 1 := by
    rintro (_ | i)
    · exact ha
    · exact hx i
  let s := ∑ j, F a (x j)
  have hp (r : ℝ) : 0 ≤ F a a + 2*r*s := by
    let w : Option (Fin n) → ℝ := fun i => i.elim 1 (fun _ => r)
    have hs : 0 ≤ ∑ i, ∑ j, w i * w j * F (y i) (y j) := energy_nonneg w y hy
    have hc (i : Fin n) : F (x i) a = F a (x i) := by unfold F; rw [real_inner_comm]
    simp only [Fintype.sum_option, w, y, Option.elim_none, Option.elim_some, one_mul, mul_one,
      hc, Finset.sum_add_distrib, ← Finset.mul_sum, he', mul_zero] at hs
    unfold s
    linarith
  have hs : s = 0 := by
    by_contra hne
    have hh := hp (-(F a a+1)/(2*s))
    rw [show 2 * (-(F a a+1)/(2*s)) * s = -(F a a+1) by field_simp] at hh
    linarith
  simp only [s, F, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

-- Linear programming bound. The factored degree 13 polynomial is
-- nonnegative on [-1,1]. The four high-degree coefficients have the
-- required sign, and the remaining part has known row sum 229154 n.

set_option maxHeartbeats 800000 in
private lemma cert_id (t : ℝ) :
    (908-802*t)*(-1 + 18*t + 24*t^2 - 208*t^3 - 272*t^4 + 352*t^5 + 448*t^6)^2 =
      (17990 - 346872*t - 1159728*t^2 + 5869056*t^3 + 12423936*t^4 - 22141824*t^5 - 37931520*t^6 + 23219712*t^7 + 34953216*t^8) -
      180*(Chebyshev.U ℝ 10).eval t - 49039*(Chebyshev.U ℝ 11).eval t -
      17262*(Chebyshev.U ℝ 12).eval t - 19649*(Chebyshev.U ℝ 13).eval t := by
  let f (k : ℤ) := (Chebyshev.U ℝ k).eval t
  have recu (k : ℤ) : f (k+2) = 2*t*f (k+1) - f k := by
    simp [f, Chebyshev.U_add_two]
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = 2*t := by simp [f]
  have h2 : f 2 = -1 + 4*t^2 := by
    rw [show (2:ℤ) = 0+2 by decide, recu, show (0:ℤ)+1 = 1 by decide, h1, h0]
    ring
  have h3 : f 3 = -4*t + 8*t^3 := by
    rw [show (3:ℤ) = 1+2 by decide, recu, show (1:ℤ)+1 = 2 by decide, h2, h1]
    ring
  have h4 : f 4 = 1 - 12*t^2 + 16*t^4 := by
    rw [show (4:ℤ) = 2+2 by decide, recu, show (2:ℤ)+1 = 3 by decide, h3, h2]
    ring
  have h5 : f 5 = 6*t - 32*t^3 + 32*t^5 := by
    rw [show (5:ℤ) = 3+2 by decide, recu, show (3:ℤ)+1 = 4 by decide, h4, h3]
    ring
  have h6 : f 6 = -1 + 24*t^2 - 80*t^4 + 64*t^6 := by
    rw [show (6:ℤ) = 4+2 by decide, recu, show (4:ℤ)+1 = 5 by decide, h5, h4]
    ring
  have h7 : f 7 = -8*t + 80*t^3 - 192*t^5 + 128*t^7 := by
    rw [show (7:ℤ) = 5+2 by decide, recu, show (5:ℤ)+1 = 6 by decide, h6, h5]
    ring
  have h8 : f 8 = 1 - 40*t^2 + 240*t^4 - 448*t^6 + 256*t^8 := by
    rw [show (8:ℤ) = 6+2 by decide, recu, show (6:ℤ)+1 = 7 by decide, h7, h6]
    ring
  have h9 : f 9 = 10*t - 160*t^3 + 672*t^5 - 1024*t^7 + 512*t^9 := by
    rw [show (9:ℤ) = 7+2 by decide, recu, show (7:ℤ)+1 = 8 by decide, h8, h7]
    ring
  have h10 : f 10 = -1 + 60*t^2 - 560*t^4 + 1792*t^6 - 2304*t^8 + 1024*t^10 := by
    rw [show (10:ℤ) = 8+2 by decide, recu, show (8:ℤ)+1 = 9 by decide, h9, h8]
    ring
  have h11 : f 11 = -12*t + 280*t^3 - 1792*t^5 + 4608*t^7 - 5120*t^9 + 2048*t^11 := by
    rw [show (11:ℤ) = 9+2 by decide, recu, show (9:ℤ)+1 = 10 by decide, h10, h9]
    ring
  have h12 : f 12 = 1 - 84*t^2 + 1120*t^4 - 5376*t^6 + 11520*t^8 - 11264*t^10 + 4096*t^12 := by
    rw [show (12:ℤ) = 10+2 by decide, recu, show (10:ℤ)+1 = 11 by decide, h11, h10]
    ring
  have h13 : f 13 = 14*t - 448*t^3 + 4032*t^5 - 15360*t^7 + 28160*t^9 - 24576*t^11 + 8192*t^13 := by
    rw [show (13:ℤ) = 11+2 by decide, recu, show (11:ℤ)+1 = 12 by decide, h12, h11]
    ring
  change _ = _ - 180*f 10 - 49039*f 11 - 17262*f 12 - 19649*f 13
  rw [h10, h11, h12, h13]
  ring

private lemma dot_le (a b : (EuclideanSpace ℝ (Fin 4))) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ⟪a,b⟫ ≤ 1 := by
  simpa [ha, hb] using (le_abs_self _).trans (abs_real_inner_le_norm a b)

set_option maxHeartbeats 600000 in
private lemma lp_bound (h : IsDesign x) : 61 ≤ n := by
  let F (t : ℝ) := (908-802*t)*(-1 + 18*t + 24*t^2 - 208*t^3 - 272*t^4 + 352*t^5 + 448*t^6)^2
  let L (t : ℝ) := 17990 - 346872*t - 1159728*t^2 + 5869056*t^3 + 12423936*t^4 - 22141824*t^5 - 37931520*t^6 + 23219712*t^7 + 34953216*t^8
  have hrow (i : Fin n) : (∑ j, L ⟪x i,x j⟫) = 229154*n := by
    obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := dot_moments h (x i) (h.2.1 i)
    simp only [L, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      s1, s2, s3, s4, s5, s6, s7, s8]
    ring
  have hlow (i : Fin n) : 13814026 ≤ ∑ j, F ⟪x i,x j⟫ := by
    have hd : F ⟪x i,x i⟫ = 13814026 := by norm_num [F, real_inner_self_eq_norm_sq, h.2.1]
    rw [← hd]
    refine Finset.single_le_sum (f := fun j => F ⟪x i,x j⟫) ?_ (Finset.mem_univ i)
    intro j _
    exact mul_nonneg (by linarith [dot_le (x i) (x j) (h.2.1 i) (h.2.1 j)]) (sq_nonneg _)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlow i)
  have hid (t : ℝ) : F t = L t -
      180*(Chebyshev.U ℝ 10).eval t - 49039*(Chebyshev.U ℝ 11).eval t -
      17262*(Chebyshev.U ℝ 12).eval t - 19649*(Chebyshev.U ℝ 13).eval t := cert_id t
  simp only [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hn : (0:ℝ) < n := by exact_mod_cast design_pos h
  have hc : 13814026 ≤ 229154 * (n:ℝ) := by
    apply le_of_mul_le_mul_left _ hn
    have u10 := sphere_pd x h.2.1 10
    have u11 := sphere_pd x h.2.1 11
    have u12 := sphere_pd x h.2.1 12
    have u13 := sphere_pd x h.2.1 13
    norm_num only [Nat.cast_ofNat] at u10 u11 u12 u13
    linarith only [ht, u10, u11, u12, u13]
  have hn60 : (60:ℝ) < n := by linarith
  have : 60 < n := by exact_mod_cast hn60
  omega

-- Recover mixed moments of the quadratic and cubic probe functions.
-- Weighting by 1 + u·x gives both the mass and first moment matrices.

private lemma dir_deriv (v u : (EuclideanSpace ℝ (Fin 4))) (k : ℕ)
    (g : ℝ → ℝ) (d : ℝ) (hg : HasDerivAt g d 0)
    (he : ∀ t : ℝ, ∑ i, ⟪v + t • u,x i⟫^(k+1) = g t) :
    ((k:ℝ)+1) * ∑ i, (⟪v,x i⟫^k * ⟪u,x i⟫) = d := by
  have h (i : Fin n) : HasDerivAt (fun t : ℝ => ⟪v + t • u,x i⟫) ⟪u,x i⟫ 0 := by
    simp only [inner_add_left, real_inner_smul_left]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ⟪u,x i⟫).const_add ⟪v,x i⟫)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).fun_pow (k+1))
  rw [show (fun t : ℝ => ∑ i, ⟪v + t • u,x i⟫^(k+1)) = g from funext he] at hd
  simpa only [Nat.add_sub_cancel, zero_smul, add_zero, mul_assoc, ← Finset.mul_sum,
    Nat.cast_add, Nat.cast_one] using hd.unique hg

private lemma aux_powers (h : IsDesign x) (v u : (EuclideanSpace ℝ (Fin 4))) :
    (∑ i, ⟪v,x i⟫^4 * (1+⟪u,x i⟫)) = (n:ℝ)/8 * (‖v‖^2)^2 ∧
    (∑ i, ⟪v,x i⟫^5 * (1+⟪u,x i⟫)) = 5*(n:ℝ)/64 * (‖v‖^2)^2 * ⟪v,u⟫ ∧
    (∑ i, ⟪v,x i⟫^6 * (1+⟪u,x i⟫)) = 5*(n:ℝ)/64 * (‖v‖^2)^3 := by
  let a := x ⟨0, design_pos h⟩
  have ha : ‖a‖ = 1 := h.2.1 _
  obtain ⟨_,_,_,s4,_,s6,_,_⟩ := dot_moments h a ha
  have h4 : ∑ i, ⟪v,x i⟫^4 = (n:ℝ)/8 * (‖v‖^2)^2 :=
    (dot_even h a ha v (m := 2) (by decide)).trans (by rw [show 2*2=4 by decide,s4])
  have h5 := dot_odd h v (k := 5) (by decide) (by decide)
  have h6 (w : (EuclideanSpace ℝ (Fin 4))) : ∑ i, ⟪w,x i⟫^6 = 5*(n:ℝ)/64 * (‖w‖^2)^3 :=
    (dot_even h a ha w (m := 3) (by decide)).trans (by rw [show 2*3=6 by decide,s6])
  have d4 := dir_deriv (x := x) v u 4 (fun _ => 0) 0 (hasDerivAt_const _ _)
    (fun t => dot_odd h _ (by decide) (by decide))
  have d6 := dir_deriv (x := x) v u 6 (fun _ => 0) 0 (hasDerivAt_const _ _)
    (fun t => dot_odd h _ (by decide) (by decide))
  have dq : HasDerivAt (fun t : ℝ => ‖v + t • u‖^2) (2*⟪v,u⟫) 0 := by
    simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, ← mul_assoc]
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const ⟪v,u⟫).const_add (‖v‖^2)).fun_add
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (‖u‖^2))
  have d5 := dir_deriv (x := x) v u 5 _ _
    ((dq.fun_pow 3).const_mul (5*(n:ℝ)/64)) (fun t => h6 _)
  norm_num at d4 d5 d6
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h4,d4]
  · linarith only [h5,d5]
  · linarith only [h6 v,d6]

set_option maxHeartbeats 1400000 in
private lemma probe_mom (h : IsDesign x) (a b u : (EuclideanSpace ℝ (Fin 4))) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∑ i, (⟪a,x i⟫^2+⟪a,x i⟫^3) * (⟪b,x i⟫^2+⟪b,x i⟫^3) * (1+⟪u,x i⟫)) =
    (n:ℝ) * ((1+2*⟪a,b⟫^2)/24 + (3*⟪a,b⟫+2*⟪a,b⟫^3)/64 +
      (1+2*⟪a,b⟫+2*⟪a,b⟫^2)*(⟪a,u⟫+⟪b,u⟫)/64) := by
  let P (w : (EuclideanSpace ℝ (Fin 4))) (k : ℕ) := ∑ i, ⟪w,x i⟫^k * (1+⟪u,x i⟫)
  calc
    _ = (P (a+b) 4 + P (a-b) 4 - 2*P a 4 - 2*P b 4)/12 +
        (18*P (a+b) 5 - P (a + (2:ℝ) • b) 5 - P (b + (2:ℝ) • a) 5 +
          15*P a 5 + 15*P b 5)/60 +
        (34*(P (a+b) 6 - P (a-b) 6) -
          (P (a + (2:ℝ) • b) 6 - P (a - (2:ℝ) • b) 6) -
          (P (b + (2:ℝ) • a) 6 - P (b - (2:ℝ) • a) 6))/720 := by
      simp only [P, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    _ = _ := by
      have f4 (w : (EuclideanSpace ℝ (Fin 4))) : P w 4 = _ := (aux_powers h w u).1
      have f5 (w : (EuclideanSpace ℝ (Fin 4))) : P w 5 = _ := (aux_powers h w u).2.1
      have f6 (w : (EuclideanSpace ℝ (Fin 4))) : P w 6 = _ := (aux_powers h w u).2.2
      simp only [f4, f5, f6, norm_add_sq_real, norm_sub_sq_real, ha, hb, norm_smul,
        inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm b a]
      norm_num
      ring

-- Polarize the power sums to multiply two degree-four kernels.
-- Their evaluation matrix divided by n is a projection of trace 55.

set_option maxHeartbeats 2200000 in
private lemma reproduces (h : IsDesign x) (a b : (EuclideanSpace ℝ (Fin 4))) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let K : ℝ → ℝ := fun t : ℝ => 3-12*t-48*t^2+32*t^3+80*t^4
    (∑ i, K ⟪a,x i⟫ * K ⟪b,x i⟫) = (n:ℝ) * K ⟪a,b⟫ := by
  intro K
  let P (w : (EuclideanSpace ℝ (Fin 4))) (k : ℕ) := ∑ i, ⟪w,x i⟫^k
  obtain ⟨_,s2,_,s4,_,s6,_,s8⟩ := dot_moments h a ha
  have p0 (w : (EuclideanSpace ℝ (Fin 4))) : P w 0 = n := by simp [P]
  have p1 (w : (EuclideanSpace ℝ (Fin 4))) : P w 1 = 0 := dot_odd h w (by decide) (by decide)
  have p2 (w : (EuclideanSpace ℝ (Fin 4))) : P w 2 = (n:ℝ)/4 * (‖w‖^2)^1 :=
    (dot_even h a ha w (m := 1) (by decide)).trans (by rw [show 2*1=2 by decide,s2])
  have p3 (w : (EuclideanSpace ℝ (Fin 4))) : P w 3 = 0 := dot_odd h w (by decide) (by decide)
  have p4 (w : (EuclideanSpace ℝ (Fin 4))) : P w 4 = (n:ℝ)/8 * (‖w‖^2)^2 :=
    (dot_even h a ha w (m := 2) (by decide)).trans (by rw [show 2*2=4 by decide,s4])
  have p5 (w : (EuclideanSpace ℝ (Fin 4))) : P w 5 = 0 := dot_odd h w (by decide) (by decide)
  have p6 (w : (EuclideanSpace ℝ (Fin 4))) : P w 6 = 5*(n:ℝ)/64 * (‖w‖^2)^3 :=
    (dot_even h a ha w (m := 3) (by decide)).trans (by rw [show 2*3=6 by decide,s6])
  have p7 (w : (EuclideanSpace ℝ (Fin 4))) : P w 7 = 0 := dot_odd h w (by decide) (by decide)
  have p8 (w : (EuclideanSpace ℝ (Fin 4))) : P w 8 = 7*(n:ℝ)/128 * (‖w‖^2)^4 :=
    (dot_even h a ha w (m := 4) (by decide)).trans (by rw [show 2*4=8 by decide,s8])
  calc
    _ = 9*P a 0
        - 36*P a 1 - 36*P b 1
        - 216*P a 2 - 216*P b 2 + 72*P (a + b) 2
        - 96*P a 3 - 96*P b 3 + 192*P (a + b) 3
        - 144*P a 4 - 144*P b 4 + 144*P (a + b) 4 + 240*P (a - b) 4
        + 144*P a 5 - (864/5)*P (a + b) 5 + 32*P (a - b) 5 + (8/5)*P (a + (2:ℝ) • b) 5 - (24/5)*P (a - (2:ℝ) • b) 5
        + 384*P a 6 + 384*P b 6 - (256/5)*P (a + b) 6 - (6656/45)*P (a - b) 6 - (128/45)*P (a + (2:ℝ) • b) 6 - (128/45)*P ((2:ℝ) • a + b) 6
        + 384*P a 7 + 384*P b 7 + (8704/63)*P (a + b) 7 - (64/21)*P (a + (2:ℝ) • b) 7 + (64/63)*P (a - (2:ℝ) • b) 7 - (64/21)*P ((2:ℝ) • a + b) 7 - (64/63)*P ((2:ℝ) • a - b) 7
        + 480*P a 8 + 480*P b 8 + (5440/63)*P (a + b) 8 + (5440/63)*P (a - b) 8 - (80/63)*P (a + (2:ℝ) • b) 8 - (80/63)*P (a - (2:ℝ) • b) 8 - (80/63)*P ((2:ℝ) • a + b) 8 - (80/63)*P ((2:ℝ) • a - b) 8 := by
      simp only [P, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [K, inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    _ = _ := by
      simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, K, norm_add_sq_real,
        norm_sub_sq_real, ha, hb, norm_smul, real_inner_smul_left, real_inner_smul_right]
      norm_num
      ring

private lemma trace_idem {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (h : P * P = P) :
    P.trace = (P.rank : ℝ) := by
  have hp : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x,rfl⟩
    change (P.mulVecLin ∘ₗ P.mulVecLin) x = _
    rw [← Matrix.mulVecLin_mul, h]
  have he := hp.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m))] at he
  change (LinearMap.toMatrix' (Matrix.toLin' P)).trace = _ at he
  rw [LinearMap.toMatrix'_toLin'] at he
  exact he

open scoped Matrix in
private lemma projection_bound {m : ℕ} (h : IsDesign x) (r : Fin m → Fin n)
    (hr : Function.Injective r) :
    let K : ℝ → ℝ := fun t => 3-12*t-48*t^2+32*t^3+80*t^4
    let Q : Matrix (Fin m) (Fin m) ℝ :=
      1 - (n:ℝ)⁻¹ • Matrix.of fun i j => K ⟪x (r i),x (r j)⟫
    Q.PosSemidef ∧ Q.rank ≤ n-55 := by
  intro K Q
  let A := Matrix.of fun i j => K ⟪x i,x j⟫
  let J := (n:ℝ)⁻¹ • A
  let P := 1-J
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (design_pos h).ne'
  have had (i : Fin n) : A i i = 55 := by norm_num [A, K, real_inner_self_eq_norm_sq, h.2.1]
  have ha (i j : Fin n) : A i j = A j i := by
    unfold A
    simp only [Matrix.of_apply]
    rw [real_inner_comm]
  have he : A * A = (n:ℝ) • A := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [show ∀ k, A k j = A j k from fun k => ha k j]
    exact reproduces h (x i) (x j) (h.2.1 i) (h.2.1 j)
  have hj : J * J = J := by
    rw [show J = (n:ℝ)⁻¹ • A by rfl, smul_mul_assoc, mul_smul_comm, he, ← mul_smul (n:ℝ)⁻¹ (n:ℝ),
      inv_mul_cancel₀ hn, one_smul]
  have hp : P * P = P := by
    unfold P
    rw [sub_mul, one_mul, mul_sub, mul_one, hj, sub_self, sub_zero]
  have hpp : P.PosSemidef := by
    have hpt : Pᴴ = P := by
      ext i j
      simp [P, J, Matrix.one_apply, eq_comm, ha j i]
    have hh := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hpt, hp] at hh
  have htrace : P.trace = (n:ℝ)-55 := by
    rw [show P = 1-J by rfl, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul]
    simp only [Matrix.trace, Matrix.diag_apply, had, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  have hpr : P.rank + 55 = n := by
    rw [trace_idem P hp] at htrace
    exact_mod_cast (show (P.rank:ℝ)+55 = n by linarith)
  have hq : Q = P.submatrix r r := by
    ext i j
    simp [Q, P, J, A, Matrix.one_apply, hr.eq_iff]
  rw [hq]
  exact ⟨hpp.submatrix r, (P.rank_submatrix_le r r).trans (by omega)⟩

-- Cauchy-Binet with ordered row selections. At least one selection
-- attains the mean square determinant over all injective selections.

private lemma sum_sq_minor {d n : ℕ} (A : Fin n → Fin d → ℝ) :
    ∑ r : Fin d → Fin n, (Matrix.of (fun i j => A (r i) j)).det ^ 2 =
      (d.factorial:ℝ)*(Matrix.of (fun i j => ∑ k, A k i * A k j)).det := by
  let B (r : Fin d → Fin n) := Matrix.of (fun i j => A (r i) j)
  let T := (Matrix.detRowAlternating (R := ℝ) (n := Fin d)).toMultilinearMap
  let G := Matrix.of (fun i j => ∑ k, A k i * A k j)
  have he : G.det = ∑ r : Fin d → Fin n, (∏ i, A (r i) i) * (B r).det := by
    have hv : (fun i => ∑ k, A k i • A k) = (fun i j => ∑ k, A k i * A k j) := by
      funext i j
      simp [Finset.sum_apply]
    have ht : G.det = T (fun i => ∑ k, A k i • A k) := by rw [hv]; rfl
    rw [ht, T.map_sum_finset (α := fun _ => Fin n) (fun i k => A k i • A k)
      (fun _ => Finset.univ), Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro r _
    rw [T.map_smul_univ (fun i => A (r i) i) (fun i => A (r i)), smul_eq_mul]
    rfl
  have hp (r : Fin d → Fin n) :
      (B r).det ^ 2 = ∑ σ : Equiv.Perm (Fin d),
        (∏ i, A (r (σ i)) i) * (B (r ∘ σ)).det := by
    rw [sq]
    nth_rw 1 [Matrix.det_apply']
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [show B (r ∘ σ) = (B r).submatrix σ id by rfl, Matrix.det_permute]
    simp only [B, Matrix.of_apply]
    ring
  change (∑ r : Fin d → Fin n, (B r).det ^ 2) = (d.factorial:ℝ) * G.det
  simp_rw [hp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin d), G.det := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [he]
      exact (σ.symm.arrowCongr (Equiv.refl (Fin n))).sum_comp
        (fun r => (∏ i, A (r i) i) * (B r).det)
    _ = _ := by simp [Fintype.card_perm]

private lemma big_minor {d n : ℕ} (hn : 0 < n) (A : Fin n → Fin d → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : 0 < G.det)
    (h : Matrix.of (fun i j => ∑ k, A k i * A k j) = (n:ℝ) • G) :
    ∃ e : Fin d ⊕ Fin (n-d) ≃ Fin n,
      (n:ℝ)^d * G.det ≤ n.choose d * (Matrix.of (fun i j => A (e (Sum.inl i)) j)).det^2 := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B (r : Fin d → Fin n) := Matrix.of (fun i j => A (r i) j)
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun r => (B r).det^2)
    Finset.univ_nonempty
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t (_ : t ∈ Finset.univ) =>
    show (B t).det^2 ≤ if Function.Injective t then (B r).det^2 else 0 from by
      split
      · exact hr t (Finset.mem_univ _)
      · rename_i hn
        unfold Function.Injective at hn
        push Not at hn
        obtain ⟨i,j,hij,hnij⟩ := hn
        rw [Matrix.det_zero_of_row_eq hnij (by change A (t i) = A (t j); rw [hij])]
        simp)
  let eqv : {t : Fin d → Fin n // Function.Injective t} ≃ (Fin d ↪ Fin n) :=
    ⟨fun t => ⟨t.1,t.2⟩, fun t => ⟨t,t.injective⟩, fun _ => rfl, fun _ => rfl⟩
  have hs : ∑ t, (B t).det ^ 2 = (d.factorial:ℝ) * ((n:ℝ) ^ d * G.det) := by
    unfold B
    rw [sum_sq_minor, h, Matrix.det_smul, Fintype.card_fin]
  rw [hs, ← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype,
    Fintype.card_congr eqv, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul, mul_assoc] at hh
  have hl : (n:ℝ)^d * G.det ≤ n.choose d * (B r).det^2 :=
    le_of_mul_le_mul_left hh (by positivity)
  have hd : (B r).det ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hl
    exact (not_le_of_gt (mul_pos (by positivity) hG)) hl
  have hr' : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact hd (Matrix.det_zero_of_row_eq hne (by change A (r i) = A (r j); rw [hij]))
  let g := Equiv.ofInjective r hr'
  have hc : Fintype.card (↑(Set.range r)ᶜ) = n-d := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr g, Fintype.card_fin, Fintype.card_fin]
  let e := (Equiv.sumCongr g (Fintype.equivFinOfCardEq hc).symm).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range r))
  exact ⟨e, hl⟩

-- If A is the square evaluation matrix on the omitted points then
-- M = Aᵀ A. Multiplication by the linear forms on these points is
-- represented by simultaneous conjugates of diagonal matrices.
-- Their power traces count all omitted points with equal weights.

open scoped Matrix in
private lemma multiplication_matrices {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) (y : Fin d → (EuclideanSpace ℝ (Fin 4))) (hy : ∀ i, ‖y i‖ = 1)
    (M : Matrix (Fin d) (Fin d) ℝ) (L : (EuclideanSpace ℝ (Fin 4)) → Matrix (Fin d) (Fin d) ℝ)
    (hm : M = Aᵀ * A)
    (hl : ∀ u, L u = Aᵀ * Matrix.diagonal (fun i => ⟪u,y i⟫) * A) :
    let D := fun u => M⁻¹ * L u
    M.PosDef ∧ (∀ u v, D u * D v = D v * D u) ∧
      (∑ j : Fin 4, (D (EuclideanSpace.single j 1))^2) = 1 ∧
      ∀ u k, ((D u)^k).trace = ∑ i, ⟪u,y i⟫^k := by
  intro D
  have hA' := isUnit_iff_ne_zero.mpr hA
  have hAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hA'
  have hM : M.PosDef := by
    have hpos : M.PosSemidef := by
      rw [hm]
      simpa using Matrix.posSemidef_conjTranspose_mul_self A
    apply hpos.posDef_iff_det_ne_zero.mpr
    rw [hm, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hA hA
  let Y := fun u => Matrix.diagonal (fun i => ⟪u,y i⟫)
  have he (u : (EuclideanSpace ℝ (Fin 4))) : D u = A⁻¹ * Y u * A := by
    unfold D
    rw [hm, hl, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc A⁻¹ Aᵀ⁻¹ Aᵀ, Matrix.nonsing_inv_mul _ hAt, mul_one]
  have prod (B C : Matrix (Fin d) (Fin d) ℝ) :
      (A⁻¹ * B * A) * (A⁻¹ * C * A) = A⁻¹ * (B * C) * A := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A⁻¹, Matrix.mul_nonsing_inv _ hA', one_mul]
  have pw (u : (EuclideanSpace ℝ (Fin 4))) (k : ℕ) : D u ^ k = A⁻¹ * Y u ^ k * A := by
    induction k with
    | zero => simp [Matrix.nonsing_inv_mul _ hA']
    | succ k ih => rw [pow_succ, ih, he, prod, pow_succ]
  refine ⟨hM, ?_, ?_, ?_⟩
  · intro u v
    rw [he, he, prod, prod]
    simp only [Y, Matrix.diagonal_mul_diagonal]
    congr 3
    funext i
    exact mul_comm _ _
  · simp only [pw, ← Finset.sum_mul, ← Finset.mul_sum]
    have hs : ∑ j : Fin 4, Y (EuclideanSpace.single j 1) ^ 2 = 1 := by
      ext i k
      by_cases h : i = k
      · subst k
        simpa [Matrix.sum_apply, Y, Matrix.diagonal_pow, EuclideanSpace.inner_single_left,
          hy] using (EuclideanSpace.real_norm_sq_eq (y i)).symm
      · simp [Matrix.sum_apply, Y, Matrix.diagonal_pow, h]
    rw [hs, mul_one, Matrix.nonsing_inv_mul _ hA']
  · intro u k
    rw [pw, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hA', one_mul]
    simp [Y, Matrix.diagonal_pow, Matrix.trace_diagonal]

-- Select 30 rows and compute their contribution from the remaining
-- points. No coordinates of those 30 rows occur in the exclusion test.

open scoped Matrix in
set_option maxHeartbeats 1000000 in
private lemma exclude_middle (h2 : H2) (h : IsDesign x) (hn : 61 ≤ n) (hn' : n ≤ 94) : False := by
  obtain ⟨p, hp, hg⟩ := h2
  let t := fun i j => ⟪p i,p j⟫
  let C := Matrix.of fun i j => (1+2*t i j^2)/24 + (3*t i j+2*t i j^3)/64
  let B := fun u : (EuclideanSpace ℝ (Fin 4)) => Matrix.of fun i j =>
    (1+2*t i j+2*t i j^2)*(⟪p i,u⟫+⟪p j,u⟫)/64
  let W := fun k i => ⟪p i,x k⟫^2 + ⟪p i,x k⟫^3
  have hc : 0 < C.det := hg.1
  have hsum (i j : Fin 30) (u : (EuclideanSpace ℝ (Fin 4))) :
      ∑ k, W k i * W k j * (1 + ⟪u,x k⟫) = n * (C i j + B u i j) :=
    probe_mom h (p i) (p j) u (hp i) (hp j)
  have hC (i j : Fin 30) : ∑ k, W k i * W k j = n*C i j := by
    simpa [B] using hsum i j 0
  have hB (i j : Fin 30) (u : (EuclideanSpace ℝ (Fin 4))) :
      (∑ k, W k i * W k j * ⟪u,x k⟫) = n*B u i j := by
    have hh := hsum i j u
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hC] at hh
    exact add_left_cancel hh
  obtain ⟨e, he⟩ := big_minor (design_pos h) W C hc (by ext i j; exact hC i j)
  let y := fun i => x (e (Sum.inl i))
  let z := fun i => x (e (Sum.inr i))
  let A := Matrix.of (fun i j => W (e (Sum.inl i)) j)
  let f := fun k => W (e (Sum.inr k))
  let M := Matrix.of fun i j => n*C i j - ∑ k, f k i * f k j
  let L := fun u : (EuclideanSpace ℝ (Fin 4)) => Matrix.of fun i j =>
    n*B u i j - ∑ k, f k i * f k j * ⟪u,z k⟫
  have hs (g : Fin n → ℝ) :
      ∑ i, g i = (∑ i, g (e (Sum.inl i))) + ∑ i, g (e (Sum.inr i)) := by
    rw [← e.sum_comp g, Fintype.sum_sum_type]
  have hm : M = Aᵀ * A := by
    ext i j
    rw [Matrix.mul_apply]
    change (n:ℝ)*C i j - (∑ k, f k i * f k j) = _
    rw [← hC, hs, add_sub_cancel_right]
    rfl
  have hl (u : (EuclideanSpace ℝ (Fin 4))) : L u = Aᵀ * Matrix.diagonal (fun i => ⟪u,y i⟫) * A := by
    ext i j
    rw [Matrix.mul_apply]
    change (n:ℝ)*B u i j - (∑ k, f k i * f k j * ⟪u,z k⟫) = _
    rw [← hB, hs, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_right_comm]
    rfl
  have had : A.det ≠ 0 := by
    have ha : 0 < (n.choose 30:ℝ) * A.det^2 :=
      lt_of_lt_of_le (mul_pos (by have := design_pos h; positivity) hc) he
    intro heq
    rw [heq, zero_pow (by decide : 2 ≠ 0), mul_zero] at ha
    exact lt_irrefl _ ha
  obtain ⟨hmpos, hcomm, hsp, htr⟩ :=
    multiplication_matrices A had y (fun _ => h.2.1 _) M L hm hl
  have hq := projection_bound h (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  apply hg.2 n hn hn' z (fun _ => h.2.1 _) hq.1 hq.2 hmpos _ hcomm hsp
  · intro u hu
    obtain ⟨_,_,_,_,_,_,s7,s8⟩ := dot_moments h u hu
    rw [hs] at s7 s8
    change ((M⁻¹ * L u)^7).trace + _ = _ ∧ ((M⁻¹ * L u)^8).trace + _ = _
    rw [htr, htr]
    exact ⟨s7,s8⟩
  · change _ ≤ (n.choose 30:ℝ) * M.det
    rw [hm, Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact he

theorem main : H1 → H2 → type_of% @OMA.S_fewest_points_spherical_8_design_s3.main := by
  intro h1 h2
  constructor
  · obtain ⟨x,hj,hx,he⟩ := h1
    exact ⟨x, design_of_energy (by decide) hx hj (by push_cast; exact he)⟩
  · rintro n ⟨x,hx⟩
    by_contra! hn
    exact exclude_middle h2 hx (lp_bound hx) (by omega)

end OMA.R_fewest_points_spherical_8_design_s3_R1

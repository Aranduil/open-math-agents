import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H1_R1
import Mathlib

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1

open scoped Classical
open CategoryTheory

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → Nonempty (DivisibleBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point ℤ)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → Nonempty (DivisibleBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point ℤ)

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1

section

/-!
# Divisibility of geometric points on elliptic curves over Qbar

Proves that for every elliptic curve `E` over `ℚ` (in particular with `0 < E.Δ`),
the group `(E.baseChange (AlgebraicClosure ℚ)).toAffine.Point` is `ℤ`-divisible.

Proof outline:
1. Over an algebraically closed field `K` of characteristic 0, every `x ∈ K` lifts to
   a nonsingular point `(x, y)` on `W`, so `W.Point` is infinite.
2. Multiplication by 2 is surjective on `W.Point` via the degree-4 duplication polynomial
   `Φ₂(X) - x₀ Ψ₂²(X)` and nonsingularity.
3. Repeatedly halving a nonzero 2-torsion point produces elements not annihilated by any `N > 0`.
4. Specializing `n • G_pt` from the generic point `G_pt` over `W.FunctionField` shows that
   `x(n • G_pt)` is a nonconstant rational function `U(X)/V(X)` in lowest terms; hence
   `range (n • ·)` has finite complement in the infinite abelian group `W.Point`, so it is `⊤`.
-/

namespace SerreUniformityDivisibleChild0

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate Classical

section Helpers

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private lemma exists_y_equation (W : Affine K) (x : K) : ∃ y : K, W.Equation x y := by
  let q : K[X] :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hnd : q.natDegree = 2 := by
      dsimp only [q]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [Polynomial.IsRoot, q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

private lemma infinite_point (W : Affine K) [W.IsElliptic] : Infinite W.Point := by
  have hinj : Function.Injective (fun x : K =>
      let y := (exists_y_equation W x).choose
      Point.some x y (W.equation_iff_nonsingular.mp (exists_y_equation W x).choose_spec)) := by
    intro x₁ x₂ h
    exact (Point.some.inj h).1
  exact Infinite.of_injective _ hinj

private lemma two_nsmul_surj (W : Affine K) [W.IsElliptic] :
    Function.Surjective (fun Q : W.Point => (2 : ℕ) • Q) := by
  intro P
  cases P with
  | zero => exact ⟨0, by dsimp only; rw [smul_zero, Point.zero_def]⟩
  | some x₀ y₀ h₀ =>
    let phi2 : K[X] := X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈
    let psi2sq : K[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆
    let f : K[X] := phi2 - C x₀ * psi2sq
    have hdeg : f.degree ≠ 0 := by
      have hnd : f.natDegree = 4 := by
        dsimp only [f, phi2, psi2sq]
        compute_degree!
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hdeg
    obtain ⟨y, hEq⟩ := exists_y_equation W x
    have hNS : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
    have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.equation_iff x y).mp hEq
    let px : K := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
    let py : K := 2 * y + W.a₁ * x + W.a₃
    have hpy2 : py ^ 2 = psi2sq.eval x := by
      simp only [py, psi2sq, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination 4 * hEq'
    have hphi2 : px ^ 2 - W.a₁ * px * py - (W.a₂ + 2 * x) * py ^ 2 = phi2.eval x := by
      simp only [px, py, phi2, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination (-(4 * W.a₂ + 8 * x + W.a₁ ^ 2)) * hEq'
    have hfx : phi2.eval x = x₀ * psi2sq.eval x := by
      simp only [Polynomial.IsRoot, f, eval_sub, eval_mul, eval_C] at hx
      exact sub_eq_zero.mp hx
    have hpy_ne : py ≠ 0 := by
      intro hpy0
      have hpsi0 : psi2sq.eval x = 0 := by rw [← hpy2, hpy0, zero_pow two_ne_zero]
      have hphi0 : phi2.eval x = 0 := by rw [hfx, hpsi0, mul_zero]
      have hpx2 : px ^ 2 = 0 := by
        rw [hpy0] at hphi2
        linear_combination hphi2 + hphi0
      have hpx0 : px = 0 := eq_zero_of_pow_eq_zero hpx2
      have hns := (W.nonsingular_iff' x y).mp hNS
      rcases hns.2 with h1 | h2
      · exact h1 hpx0
      · exact h2 hpy0
    have hy_ne : y ≠ W.negY x y := by
      intro hy
      apply hpy_ne
      simp only [py]
      simp only [WeierstrassCurve.Affine.negY] at hy
      linear_combination hy
    have h2Q : (2 : ℕ) • Point.some x y hNS =
        Point.some (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y))
          (W.nonsingular_add hNS hNS fun h => hy_ne h.2) := by
      rw [two_nsmul]
      exact Point.add_of_Y_ne hy_ne
    have hslope : W.slope x x y y = -px / py := by
      rw [W.slope_of_Y_ne rfl hy_ne]
      congr 1 <;> simp only [px, py, WeierstrassCurve.Affine.negY] <;> ring
    have haddX : W.addX x x (W.slope x x y y) = x₀ := by
      rw [WeierstrassCurve.Affine.addX, hslope]
      field_simp [hpy_ne]
      linear_combination hphi2 + hfx - x₀ * hpy2
    have hOr : (2 : ℕ) • Point.some x y hNS = Point.some x₀ y₀ h₀ ∨
        (2 : ℕ) • Point.some x y hNS = -Point.some x₀ y₀ h₀ := by
      rw [h2Q]
      exact Point.X_eq_iff.mp haddX
    rcases hOr with hEqP | hNegP
    · exact ⟨Point.some x y hNS, hEqP⟩
    · refine ⟨-Point.some x y hNS, ?_⟩
      dsimp only
      rw [smul_neg, hNegP, neg_neg]

private lemma exists_nsmul_ne_zero (W : Affine K) [W.IsElliptic] :
    ∀ N : ℕ, 0 < N → ∃ Q : W.Point, N • Q ≠ 0 := by
  let psi2sq : K[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆
  have hdeg : psi2sq.degree ≠ 0 := by
    have hnd : psi2sq.natDegree = 3 := by
      dsimp only [psi2sq]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨x₂, hx₂⟩ := IsAlgClosed.exists_root psi2sq hdeg
  obtain ⟨y₂, hEq₂⟩ := exists_y_equation W x₂
  have hNS₂ : W.Nonsingular x₂ y₂ := W.equation_iff_nonsingular.mp hEq₂
  have hEq₂' : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ :=
    (W.equation_iff x₂ y₂).mp hEq₂
  have hpy0 : 2 * y₂ + W.a₁ * x₂ + W.a₃ = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    have hsq : (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 = psi2sq.eval x₂ := by
      simp only [psi2sq, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination 4 * hEq₂'
    rw [hsq]
    exact hx₂
  have hy₂ : y₂ = W.negY x₂ y₂ := by
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination hpy0
  let Q₀ : W.Point := Point.some x₂ y₂ hNS₂
  have hQ₀_ne : Q₀ ≠ 0 := Point.some_ne_zero hNS₂
  have h2Q₀ : (2 : ℕ) • Q₀ = 0 := by
    rw [two_nsmul]
    exact Point.add_of_Y_eq rfl hy₂
  have hsurj := two_nsmul_surj W
  let Q : ℕ → W.Point := Nat.rec Q₀ (fun _ P => (hsurj P).choose)
  have hQ_step : ∀ k : ℕ, (2 : ℕ) • Q (k + 1) = Q k := fun k => (hsurj (Q k)).choose_spec
  have hQ_pow : ∀ k : ℕ, (2 ^ k) • Q k = Q₀ := by
    intro k
    induction k with
    | zero => simp [Q]
    | succ k ih =>
      rw [pow_succ, mul_nsmul', hQ_step, ih]
  intro N hN
  obtain ⟨a, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hN)
  refine ⟨Q a, ?_⟩
  rw [mul_comm, mul_nsmul', hQ_pow a]
  obtain ⟨j, rfl⟩ := hm_odd
  rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul', h2Q₀, smul_zero, zero_add]
  exact hQ₀_ne

private lemma addSubgroup_eq_top_of_compl_finite {A : Type*} [AddCommGroup A] [Infinite A]
    (H : AddSubgroup A) (hfin : ((H : Set A)ᶜ).Finite) : H = ⊤ := by
  have hHinf : (H : Set A).Infinite := by
    intro hHfin
    have huniv : (Set.univ : Set A).Finite := by
      rw [← Set.union_compl_self (H : Set A)]
      exact hHfin.union hfin
    exact Set.infinite_univ huniv
  ext a
  simp only [AddSubgroup.mem_top, iff_true]
  have hcoset : ((fun h : A => a + h) '' (H : Set A)).Infinite :=
    hHinf.image (add_right_injective a).injOn
  have hnot : ¬ ((fun h : A => a + h) '' (H : Set A)) ⊆ (H : Set A)ᶜ := fun hsub =>
    hcoset (hfin.subset hsub)
  rw [Set.not_subset] at hnot
  obtain ⟨y, ⟨h₁, hh₁, rfl⟩, hy⟩ := hnot
  rw [Set.mem_compl_iff, not_not] at hy
  have ha : a = (a + h₁) - h₁ := by abel
  rw [ha]
  exact H.sub_mem hy hh₁

end Helpers

section CoordRing

variable {K : Type*} [Field K]

/- ### Generic point, involution, and specialization -/

private lemma eval₂_polynomial (W : Affine K) {R : Type*} [CommRing R] (f : K[X] →+* R) (y : R) :
    Polynomial.eval₂ f y W.polynomial =
      y ^ 2 + f (C W.a₁ * X + C W.a₃) * y - f (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  unfold WeierstrassCurve.Affine.polynomial
  simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]

private lemma coordinateRing_Y_sq (W : Affine K) :
    CoordinateRing.mk W Y ^ 2 +
      CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) * CoordinateRing.mk W Y -
      CoordinateRing.mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := by
  have hroot : Polynomial.eval₂ (AdjoinRoot.of W.polynomial)
      (AdjoinRoot.root W.polynomial) W.polynomial = 0 :=
    AdjoinRoot.eval₂_root W.polynomial
  rw [eval₂_polynomial] at hroot
  exact hroot

private noncomputable def evQ (W : Affine K) (x y : K) (h : W.Equation x y) :
    W.CoordinateRing →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom x) y (by
    rw [eval₂_polynomial]
    simp only [coe_evalRingHom, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have h' := (W.equation_iff x y).mp h
    linear_combination h')

private lemma evQ_mk_C (W : Affine K) (x y : K) (h : W.Equation x y) (p : K[X]) :
    evQ W x y h (CoordinateRing.mk W (C p)) = p.eval x := by
  change AdjoinRoot.lift (Polynomial.evalRingHom x) y _ (AdjoinRoot.of W.polynomial p) = p.eval x
  rw [AdjoinRoot.lift_of]
  rfl

private lemma evQ_mk_Y (W : Affine K) (x y : K) (h : W.Equation x y) :
    evQ W x y h (CoordinateRing.mk W Y) = y := by
  change AdjoinRoot.lift (Polynomial.evalRingHom x) y _ (AdjoinRoot.root W.polynomial) = y
  exact AdjoinRoot.lift_root _

private noncomputable def invHom (W : Affine K) : W.CoordinateRing →+* W.CoordinateRing :=
  AdjoinRoot.lift (AdjoinRoot.of W.polynomial) (CoordinateRing.mk W W.negPolynomial) (by
    rw [eval₂_polynomial]
    change CoordinateRing.mk W W.negPolynomial ^ 2 +
      CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) * CoordinateRing.mk W W.negPolynomial -
      CoordinateRing.mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0
    have hneg : CoordinateRing.mk W W.negPolynomial =
        -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
      unfold WeierstrassCurve.Affine.negPolynomial
      rw [map_sub, map_neg]
    have hY2 := coordinateRing_Y_sq W
    rw [hneg]
    linear_combination hY2)

private lemma invHom_mk_C (W : Affine K) (p : K[X]) :
    invHom W (CoordinateRing.mk W (C p)) = CoordinateRing.mk W (C p) := by
  change AdjoinRoot.lift (AdjoinRoot.of W.polynomial) _ _ (AdjoinRoot.of W.polynomial p) = _
  rw [AdjoinRoot.lift_of]
  rfl

private lemma invHom_mk_Y (W : Affine K) :
    invHom W (CoordinateRing.mk W Y) = CoordinateRing.mk W W.negPolynomial := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.root W.polynomial) = _
  exact AdjoinRoot.lift_root _

private lemma invHom_comp_self (W : Affine K) (r : W.CoordinateRing) :
    invHom W (invHom W r) = r := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  simp only [CoordinateRing.smul, map_add, map_mul, map_one, invHom_mk_C, invHom_mk_Y]
  have hneg : CoordinateRing.mk W W.negPolynomial =
      -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
    unfold WeierstrassCurve.Affine.negPolynomial
    rw [map_sub, map_neg]
  rw [hneg, map_sub, map_neg, invHom_mk_Y, hneg, invHom_mk_C]
  ring

private noncomputable def invAlgEquiv (W : Affine K) :
    W.CoordinateRing ≃ₐ[K] W.CoordinateRing where
  toFun := invHom W
  invFun := invHom W
  left_inv := invHom_comp_self W
  right_inv := invHom_comp_self W
  map_mul' := map_mul (invHom W)
  map_add' := map_add (invHom W)
  commutes' c := invHom_mk_C W (C c)

private noncomputable def normPoly (W : Affine K) (r : W.CoordinateRing) : K[X] :=
  let p := (CoordinateRing.exists_smul_basis_eq r).choose
  let q := (CoordinateRing.exists_smul_basis_eq r).choose_spec.choose
  p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
    q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)

private lemma mk_C_normPoly (W : Affine K) (r : W.CoordinateRing) :
    CoordinateRing.mk W (C (normPoly W r)) = r * invHom W r := by
  let p := (CoordinateRing.exists_smul_basis_eq r).choose
  let q := (CoordinateRing.exists_smul_basis_eq r).choose_spec.choose
  have hr : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y = r :=
    (CoordinateRing.exists_smul_basis_eq r).choose_spec.choose_spec
  change CoordinateRing.mk W (C (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
    q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))) = r * invHom W r
  rw [← hr]
  have hneg : CoordinateRing.mk W W.negPolynomial =
      -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
    unfold WeierstrassCurve.Affine.negPolynomial
    rw [map_sub, map_neg]
  have hY2 := coordinateRing_Y_sq W
  simp only [CoordinateRing.smul, map_add, map_sub, map_mul, map_pow, map_one,
    invHom_mk_C, invHom_mk_Y, hneg] at hY2 ⊢
  linear_combination (CoordinateRing.mk W (C q) ^ 2) * hY2

private lemma normPoly_ne_zero (W : Affine K) {r : W.CoordinateRing} (hr : r ≠ 0) :
    normPoly W r ≠ 0 := by
  intro h0
  have hmul : r * invHom W r = 0 := by
    rw [← mk_C_normPoly, h0, map_zero, map_zero]
  rcases mul_eq_zero.mp hmul with h | h
  · exact hr h
  · have h2 := congrArg (invHom W) h
    rw [invHom_comp_self, map_zero] at h2
    exact hr h2

private lemma normPoly_eval_eq_zero_of_evQ_eq_zero (W : Affine K) {r : W.CoordinateRing}
    {x y : K} (h : W.Equation x y) (hev : evQ W x y h r = 0) :
    (normPoly W r).eval x = 0 := by
  rw [← evQ_mk_C W x y h, mk_C_normPoly, map_mul, hev, zero_mul]

private lemma mk_C_ne_zero (W : Affine K) {P : K[X]} (hP : P ≠ 0) :
    CoordinateRing.mk W (C P) ≠ 0 := by
  intro h0
  have h2 : P • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
    rw [CoordinateRing.smul, mul_one, zero_smul, add_zero]
    exact h0
  exact hP (CoordinateRing.smul_basis_eq_zero h2).1

private lemma eq_mk_C_of_invHom_eq (W : Affine K) [CharZero K] {r : W.CoordinateRing}
    (hinv : invHom W r = r) : ∃ p : K[X], r = CoordinateRing.mk W (C p) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  have hneg : CoordinateRing.mk W W.negPolynomial =
      -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
    unfold WeierstrassCurve.Affine.negPolynomial
    rw [map_sub, map_neg]
  have h0 : (-q * (C W.a₁ * X + C W.a₃)) • (1 : W.CoordinateRing) +
      (-2 * q) • CoordinateRing.mk W Y = 0 := by
    have hsub : invHom W (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) -
        (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) = 0 := sub_eq_zero.mpr hinv
    simp only [CoordinateRing.smul, map_add, map_mul, map_one, invHom_mk_C, invHom_mk_Y,
      hneg, map_neg, map_ofNat] at hsub ⊢
    linear_combination hsub
  have h2q : -2 * q = 0 := (CoordinateRing.smul_basis_eq_zero h0).2
  have hq : q = 0 := by
    have hne : (-2 : K[X]) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval (0 : K)) h
      norm_num at this
    exact (mul_eq_zero.mp h2q).resolve_left hne
  exact ⟨p, by rw [hq, zero_smul, add_zero, CoordinateRing.smul, mul_one]⟩

private lemma exists_poly_ratio_of_fixed (W : Affine K) [CharZero K]
    (σL : W.FunctionField ≃ₐ[K] W.FunctionField)
    (hσL : ∀ r : W.CoordinateRing,
      σL (algebraMap W.CoordinateRing W.FunctionField r) =
        algebraMap W.CoordinateRing W.FunctionField (invHom W r))
    {u : W.FunctionField} (hfix : σL u = u) :
    ∃ U V : K[X], V ≠ 0 ∧
      u = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C U)) /
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) u
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let c : W.CoordinateRing := a * invHom W b
  let V : K[X] := normPoly W b
  have hV0 : V ≠ 0 := normPoly_ne_zero W hb0
  have hVeq : CoordinateRing.mk W (C V) = b * invHom W b := mk_C_normPoly W b
  have hσb_ne : invHom W b ≠ 0 := by
    intro h0
    have := congrArg (invHom W) h0
    rw [invHom_comp_self, map_zero] at this
    exact hb0 this
  have hσb_L : algebraMap W.CoordinateRing W.FunctionField (invHom W b) ≠ 0 := by
    intro h0
    exact hσb_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hu_eq : algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField c /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
    rw [hVeq, map_mul, map_mul]
    field_simp [hσb_L]
  have hσV : σL (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V))) =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
    rw [hσL, invHom_mk_C]
  have hVL_ne : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) ≠ 0 := by
    rw [hVeq, map_mul]
    refine mul_ne_zero ?_ hσb_L
    intro h0
    exact hb0 (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hc_fix : invHom W c = c := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [← hσL]
    have h1 := hfix
    rw [hu_eq, map_div₀, hσV] at h1
    exact (div_left_inj' hVL_ne).mp h1
  obtain ⟨U, hU⟩ := eq_mk_C_of_invHom_eq W hc_fix
  exact ⟨U, V, hV0, by rw [hu_eq, hU]⟩

private lemma generic_point_nonsingular (W : Affine K) [W.IsElliptic] :
    (W.baseChange W.FunctionField).Nonsingular
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) := by
  have : (W.baseChange W.FunctionField).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (W.map (algebraMap K W.FunctionField)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact W.isUnit_Δ.map _
  rw [← (W.baseChange W.FunctionField).equation_iff_nonsingular,
    WeierstrassCurve.Affine.equation_iff]
  have hY2 := congrArg (algebraMap W.CoordinateRing W.FunctionField) (coordinateRing_Y_sq W)
  simp only [map_sub, map_add, map_pow, map_mul, map_zero] at hY2
  change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) ^ 2 +
    algebraMap K W.FunctionField W.a₁ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) +
    algebraMap K W.FunctionField W.a₃ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) =
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) ^ 3 +
    algebraMap K W.FunctionField W.a₂ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) ^ 2 +
    algebraMap K W.FunctionField W.a₄ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) +
    algebraMap K W.FunctionField W.a₆
  have hC (c : K) : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap K W.FunctionField c := rfl
  simp only [hC] at hY2
  linear_combination hY2

private lemma spec_div_eq (W : Affine K) {a₁ b₁ a₂ b₂ : W.CoordinateRing}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap W.CoordinateRing W.FunctionField a₁ /
        algebraMap W.CoordinateRing W.FunctionField b₁ =
      algebraMap W.CoordinateRing W.FunctionField a₂ /
        algebraMap W.CoordinateRing W.FunctionField b₂)
    {x y : K} (h : W.Equation x y)
    (hev₁ : evQ W x y h b₁ ≠ 0) (hev₂ : evQ W x y h b₂ ≠ 0) :
    evQ W x y h a₁ / evQ W x y h b₁ = evQ W x y h a₂ / evQ W x y h b₂ := by
  have hL₁ : algebraMap W.CoordinateRing W.FunctionField b₁ ≠ 0 := by
    intro h0; exact hb₁ (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hL₂ : algebraMap W.CoordinateRing W.FunctionField b₂ ≠ 0 := by
    intro h0; exact hb₂ (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hmul : a₁ * b₂ = a₂ * b₁ := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hL₁ hL₂).mp heq
  have hevmul : evQ W x y h a₁ * evQ W x y h b₂ = evQ W x y h a₂ * evQ W x y h b₁ := by
    rw [← map_mul, ← map_mul, hmul]
  exact (div_eq_div_iff hev₁ hev₂).mpr hevmul

private lemma exists_bad_of_ne_zero (W : Affine K) (r : W.CoordinateRing) (hr : r ≠ 0) :
    ∃ B : Finset K, ∀ (x y : K) (h : W.Equation x y), x ∉ B → evQ W x y h r ≠ 0 := by
  refine ⟨(normPoly W r).roots.toFinset, fun x y h hx hev => hx ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (normPoly_ne_zero W hr)]
  exact normPoly_eval_eq_zero_of_evQ_eq_zero W h hev

private lemma algebraMap_mk_C_C (W : Affine K) (c : K) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap K W.FunctionField c := rfl

private lemma spec_step_tangent (W : Affine K) [W.IsElliptic]
    {ak bk ck dk : W.CoordinateRing} {Bk : Finset K}
    (hbk : bk ≠ 0) (hdk : dk ≠ 0)
    {uk vk : W.FunctionField} (huk : (W.baseChange W.FunctionField).Nonsingular uk vk)
    (huk_eq : uk = algebraMap W.CoordinateRing W.FunctionField ak /
        algebraMap W.CoordinateRing W.FunctionField bk)
    (hvk_eq : vk = algebraMap W.CoordinateRing W.FunctionField ck /
        algebraMap W.CoordinateRing W.FunctionField dk)
    (hux : uk = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
    (hvy : vk ≠ (W.baseChange W.FunctionField).negY
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)))
    {k : ℕ}
    (hBk : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ Bk →
      evQ W x y h.1 bk ≠ 0 ∧ evQ W x y h.1 dk ≠ 0 ∧
      ∃ h', k • Point.some x y h =
        Point.some (evQ W x y h.1 ak / evQ W x y h.1 bk)
          (evQ W x y h.1 ck / evQ W x y h.1 dk) h') :
    let X_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))
    let Y_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)
    let u := (W.baseChange W.FunctionField).addX uk X_L
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    let v := (W.baseChange W.FunctionField).addY uk X_L vk
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    ∃ (a b c d : W.CoordinateRing) (B : Finset K),
      b ≠ 0 ∧ d ≠ 0 ∧
      u = algebraMap W.CoordinateRing W.FunctionField a /
          algebraMap W.CoordinateRing W.FunctionField b ∧
      v = algebraMap W.CoordinateRing W.FunctionField c /
          algebraMap W.CoordinateRing W.FunctionField d ∧
      ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
        evQ W x y h.1 b ≠ 0 ∧ evQ W x y h.1 d ≠ 0 ∧
        ∃ h', (k + 1) • Point.some x y h =
          Point.some (evQ W x y h.1 a / evQ W x y h.1 b)
            (evQ W x y h.1 c / evQ W x y h.1 d) h' := by
  intro X_L Y_L u v
  set X_R : W.CoordinateRing := CoordinateRing.mk W (C X)
  set Y_R : W.CoordinateRing := CoordinateRing.mk W Y
  set φ := algebraMap W.CoordinateRing W.FunctionField
  set ψ := algebraMap K W.FunctionField
  have hvkY : vk = Y_L :=
    WeierstrassCurve.Affine.Y_eq_of_Y_ne huk.1 (generic_point_nonsingular W).1 hux hvy
  set py_R : W.CoordinateRing :=
    2 * Y_R + CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))
  set px_R : W.CoordinateRing :=
    CoordinateRing.mk W (C (3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)) -
      CoordinateRing.mk W (C (C W.a₁)) * Y_R
  have hpy_L : φ py_R = Y_L - (W.baseChange W.FunctionField).negY X_L Y_L := by
    rw [WeierstrassCurve.Affine.negY]
    change φ (2 * Y_R + CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))) =
      Y_L - (-Y_L - ψ W.a₁ * X_L - ψ W.a₃)
    simp only [map_add, map_mul, map_ofNat]
    change 2 * Y_L + (ψ W.a₁ * X_L + ψ W.a₃) = Y_L - (-Y_L - ψ W.a₁ * X_L - ψ W.a₃)
    ring
  have hpx_L : φ px_R = 3 * X_L ^ 2 + 2 * ψ W.a₂ * X_L + ψ W.a₄ - ψ W.a₁ * Y_L := by
    change φ (CoordinateRing.mk W (C (3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)) -
      CoordinateRing.mk W (C (C W.a₁)) * Y_R) = _
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    change 3 * X_L ^ 2 + (2 * ψ W.a₂) * X_L + ψ W.a₄ - ψ W.a₁ * Y_L = _
    ring
  have hpyR_ne : py_R ≠ 0 := by
    intro h0
    apply hvy
    rw [hvkY]
    have h1 := congrArg φ h0
    rw [map_zero, hpy_L, sub_eq_zero] at h1
    exact h1
  obtain ⟨Bpy, hBpy⟩ := exists_bad_of_ne_zero W py_R hpyR_ne
  have hslope_L : (W.baseChange W.FunctionField).slope uk X_L vk Y_L = φ px_R / φ py_R := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hux hvy, hux, hvkY, hpy_L]
    congr 1
    exact hpx_L.symm
  let a_new : W.CoordinateRing :=
    px_R ^ 2 + CoordinateRing.mk W (C (C W.a₁)) * px_R * py_R -
      (CoordinateRing.mk W (C (C W.a₂)) + 2 * X_R) * py_R ^ 2
  let b_new : W.CoordinateRing := py_R ^ 2
  let c_new : W.CoordinateRing :=
    -(px_R * (a_new - X_R * b_new) + Y_R * py_R * b_new) -
      CoordinateRing.mk W (C (C W.a₁)) * a_new * py_R -
      CoordinateRing.mk W (C (C W.a₃)) * py_R ^ 3
  let d_new : W.CoordinateRing := py_R ^ 3
  have hb_ne : b_new ≠ 0 := pow_ne_zero 2 hpyR_ne
  have hd_ne : d_new ≠ 0 := pow_ne_zero 3 hpyR_ne
  have hpyL_ne : φ py_R ≠ 0 := by
    intro h0; exact hpyR_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hu_frac : u = φ a_new / φ b_new := by
    dsimp only [u]
    rw [WeierstrassCurve.Affine.addX, hslope_L, hux]
    change (φ px_R / φ py_R) ^ 2 + ψ W.a₁ * (φ px_R / φ py_R) - ψ W.a₂ - X_L - X_L =
      φ a_new / φ b_new
    simp only [a_new, b_new, map_sub, map_add, map_mul, map_pow, map_ofNat]
    change (φ px_R / φ py_R) ^ 2 + ψ W.a₁ * (φ px_R / φ py_R) - ψ W.a₂ - X_L - X_L =
      (φ px_R ^ 2 + ψ W.a₁ * φ px_R * φ py_R - (ψ W.a₂ + 2 * X_L) * φ py_R ^ 2) / φ py_R ^ 2
    field_simp [hpyL_ne]
    ring
  have hv_frac : v = φ c_new / φ d_new := by
    dsimp only [v]
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    change -((W.baseChange W.FunctionField).slope uk X_L vk Y_L * (u - uk) + vk) -
      ψ W.a₁ * u - ψ W.a₃ = φ c_new / φ d_new
    rw [hu_frac, hslope_L, hux, hvkY]
    simp only [c_new, d_new, b_new, map_sub, map_neg, map_add, map_mul, map_pow]
    change -(φ px_R / φ py_R * (φ a_new / φ py_R ^ 2 - X_L) + Y_L) -
      ψ W.a₁ * (φ a_new / φ py_R ^ 2) - ψ W.a₃ =
      (-(φ px_R * (φ a_new - X_L * φ py_R ^ 2) + Y_L * φ py_R * φ py_R ^ 2) -
        ψ W.a₁ * φ a_new * φ py_R - ψ W.a₃ * φ py_R ^ 3) / φ py_R ^ 3
    field_simp [hpyL_ne]
  refine ⟨a_new, b_new, c_new, d_new, Bk ∪ Bpy, hb_ne, hd_ne, hu_frac, hv_frac, ?_⟩
  intro x y h hx
  have hxBk : x ∉ Bk := fun hm => hx (Finset.mem_union_left _ hm)
  have hxBpy : x ∉ Bpy := fun hm => hx (Finset.mem_union_right _ hm)
  obtain ⟨hb_ev, hd_ev, h', hkQ⟩ := hBk x y h hxBk
  have hpy_ev_ne : evQ W x y h.1 py_R ≠ 0 := hBpy x y h.1 hxBpy
  have hpy_ev_val : evQ W x y h.1 py_R = y - W.negY x y := by
    simp only [py_R, Y_R, map_add, map_mul, map_ofNat, evQ_mk_C, evQ_mk_Y,
      eval_C, eval_X, WeierstrassCurve.Affine.negY]
    ring
  have hpx_ev_val : evQ W x y h.1 px_R = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    simp only [px_R, Y_R, map_sub, map_add, map_mul, map_pow, map_ofNat, evQ_mk_C, evQ_mk_Y,
      eval_C, eval_X]
  have hux_ev : evQ W x y h.1 ak / evQ W x y h.1 bk = x := by
    have h1 := spec_div_eq W (a₂ := X_R) (b₂ := 1) hbk one_ne_zero
      (by rw [← huk_eq, hux, map_one, div_one]) h.1 hb_ev (by simp)
    rw [map_one, div_one] at h1
    rw [h1, evQ_mk_C, eval_X]
  have hvy_ev : evQ W x y h.1 ck / evQ W x y h.1 dk = y := by
    have h1 := spec_div_eq W (a₂ := Y_R) (b₂ := 1) hdk one_ne_zero
      (by rw [← hvk_eq, hvkY, map_one, div_one]) h.1 hd_ev (by simp)
    rw [map_one, div_one] at h1
    rw [h1, evQ_mk_Y]
  have hy_ne : y ≠ W.negY x y := sub_ne_zero.mp (hpy_ev_val ▸ hpy_ev_ne)
  refine ⟨by simp [b_new, hpy_ev_ne], by simp [d_new, hpy_ev_ne], ?_⟩
  rw [add_nsmul, one_nsmul, hkQ]
  have haddQ := Point.add_of_Y_ne (h₁ := h') (h₂ := h) (by rwa [hvy_ev])
  rw [haddQ]
  have ha_eq : W.addX (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 a_new / evQ W x y h.1 b_new := by
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne hux_ev
      (by rwa [hvy_ev]), hux_ev, hvy_ev, ← hpx_ev_val, ← hpy_ev_val]
    simp only [a_new, b_new, X_R, map_sub, map_add, map_mul, map_pow, map_ofNat,
      evQ_mk_C, eval_C, eval_X]
    field_simp [hpy_ev_ne]
    ring
  have hc_eq : W.addY (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (evQ W x y h.1 ck / evQ W x y h.1 dk)
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 c_new / evQ W x y h.1 d_new := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne hux_ev (by rwa [hvy_ev]),
      hux_ev, hvy_ev, ← hpx_ev_val, ← hpy_ev_val]
    simp only [c_new, d_new, a_new, b_new, X_R, Y_R, map_sub, map_neg, map_add, map_mul,
      map_pow, map_ofNat, evQ_mk_C, evQ_mk_Y, eval_C, eval_X]
    field_simp [hpy_ev_ne]
    ring
  refine ⟨by
    rw [← ha_eq, ← hc_eq]
    exact W.nonsingular_add h' h (fun h0 => by rw [hvy_ev] at h0; exact hy_ne h0.2), ?_⟩
  congr 1

private lemma spec_step_secant (W : Affine K) [W.IsElliptic]
    {ak bk ck dk : W.CoordinateRing} {Bk : Finset K}
    (hbk : bk ≠ 0) (hdk : dk ≠ 0)
    {uk vk : W.FunctionField}
    (huk_eq : uk = algebraMap W.CoordinateRing W.FunctionField ak /
        algebraMap W.CoordinateRing W.FunctionField bk)
    (hvk_eq : vk = algebraMap W.CoordinateRing W.FunctionField ck /
        algebraMap W.CoordinateRing W.FunctionField dk)
    (hux : uk ≠ algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
    {k : ℕ}
    (hBk : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ Bk →
      evQ W x y h.1 bk ≠ 0 ∧ evQ W x y h.1 dk ≠ 0 ∧
      ∃ h', k • Point.some x y h =
        Point.some (evQ W x y h.1 ak / evQ W x y h.1 bk)
          (evQ W x y h.1 ck / evQ W x y h.1 dk) h') :
    let X_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))
    let Y_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)
    let u := (W.baseChange W.FunctionField).addX uk X_L
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    let v := (W.baseChange W.FunctionField).addY uk X_L vk
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    ∃ (a b c d : W.CoordinateRing) (B : Finset K),
      b ≠ 0 ∧ d ≠ 0 ∧
      u = algebraMap W.CoordinateRing W.FunctionField a /
          algebraMap W.CoordinateRing W.FunctionField b ∧
      v = algebraMap W.CoordinateRing W.FunctionField c /
          algebraMap W.CoordinateRing W.FunctionField d ∧
      ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
        evQ W x y h.1 b ≠ 0 ∧ evQ W x y h.1 d ≠ 0 ∧
        ∃ h', (k + 1) • Point.some x y h =
          Point.some (evQ W x y h.1 a / evQ W x y h.1 b)
            (evQ W x y h.1 c / evQ W x y h.1 d) h' := by
  intro X_L Y_L u v
  set X_R : W.CoordinateRing := CoordinateRing.mk W (C X)
  set Y_R : W.CoordinateRing := CoordinateRing.mk W Y
  set φ := algebraMap W.CoordinateRing W.FunctionField
  set ψ := algebraMap K W.FunctionField
  have hbkL : φ bk ≠ 0 := by
    intro h0; exact hbk (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hdkL : φ dk ≠ 0 := by
    intro h0; exact hdk (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  let dx_R : W.CoordinateRing := ak - X_R * bk
  have hdx_ne : dx_R ≠ 0 := by
    intro h0
    apply hux
    rw [huk_eq]
    have h1 := congrArg φ h0
    simp only [dx_R, map_sub, map_mul, map_zero] at h1
    exact (div_eq_iff hbkL).mpr (sub_eq_zero.mp h1)
  obtain ⟨Bdx, hBdx⟩ := exists_bad_of_ne_zero W dx_R hdx_ne
  let sNum : W.CoordinateRing := (ck - Y_R * dk) * bk
  let sDen : W.CoordinateRing := dx_R * dk
  have hsDen_ne : sDen ≠ 0 := mul_ne_zero hdx_ne hdk
  have hsDen_L : φ sDen ≠ 0 := by
    intro h0; exact hsDen_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hslope_L : (W.baseChange W.FunctionField).slope uk X_L vk Y_L = φ sNum / φ sDen := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hux, huk_eq, hvk_eq]
    have hsub_ne : φ ak / φ bk - X_L ≠ 0 := sub_ne_zero.mpr (huk_eq ▸ hux)
    simp only [sNum, sDen, dx_R, map_mul, map_sub]
    change (φ ck / φ dk - Y_L) / (φ ak / φ bk - X_L) =
      (φ ck - Y_L * φ dk) * φ bk / ((φ ak - X_L * φ bk) * φ dk)
    field_simp [hbkL, hdkL, hsub_ne]
  let a_new : W.CoordinateRing :=
    (sNum ^ 2 + CoordinateRing.mk W (C (C W.a₁)) * sNum * sDen -
      (CoordinateRing.mk W (C (C W.a₂)) + X_R) * sDen ^ 2) * bk - ak * sDen ^ 2
  let b_new : W.CoordinateRing := sDen ^ 2 * bk
  let c_new : W.CoordinateRing :=
    -(sNum * (a_new * bk - ak * b_new) * dk + ck * sDen * b_new * bk) -
      CoordinateRing.mk W (C (C W.a₁)) * a_new * sDen * bk * dk -
      CoordinateRing.mk W (C (C W.a₃)) * b_new * sDen * bk * dk
  let d_new : W.CoordinateRing := b_new * sDen * bk * dk
  have hb_ne : b_new ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsDen_ne) hbk
  have hd_ne : d_new ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb_ne hsDen_ne) hbk) hdk
  have hu_frac : u = φ a_new / φ b_new := by
    dsimp only [u]
    rw [WeierstrassCurve.Affine.addX, hslope_L, huk_eq]
    change (φ sNum / φ sDen) ^ 2 + ψ W.a₁ * (φ sNum / φ sDen) - ψ W.a₂ -
      φ ak / φ bk - X_L = φ a_new / φ b_new
    simp only [a_new, b_new, map_sub, map_add, map_mul, map_pow]
    change (φ sNum / φ sDen) ^ 2 + ψ W.a₁ * (φ sNum / φ sDen) - ψ W.a₂ -
      φ ak / φ bk - X_L =
      ((φ sNum ^ 2 + ψ W.a₁ * φ sNum * φ sDen - (ψ W.a₂ + X_L) * φ sDen ^ 2) * φ bk -
        φ ak * φ sDen ^ 2) / (φ sDen ^ 2 * φ bk)
    field_simp [hsDen_L, hbkL]
    ring
  have hv_frac : v = φ c_new / φ d_new := by
    dsimp only [v]
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    change -((W.baseChange W.FunctionField).slope uk X_L vk Y_L * (u - uk) + vk) -
      ψ W.a₁ * u - ψ W.a₃ = φ c_new / φ d_new
    rw [hu_frac, hslope_L, huk_eq, hvk_eq]
    have hφC (c : K) : φ (CoordinateRing.mk W (C (C c))) = ψ c := rfl
    simp only [c_new, d_new, map_sub, map_neg, map_add, map_mul, hφC]
    have hbL : φ b_new ≠ 0 := by
      intro h0; exact hb_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
    field_simp [hsDen_L, hbkL, hdkL, hbL]
  refine ⟨a_new, b_new, c_new, d_new, Bk ∪ Bdx, hb_ne, hd_ne, hu_frac, hv_frac, ?_⟩
  intro x y h hx
  have hxBk : x ∉ Bk := fun hm => hx (Finset.mem_union_left _ hm)
  have hxBdx : x ∉ Bdx := fun hm => hx (Finset.mem_union_right _ hm)
  obtain ⟨hb_ev, hd_ev, h', hkQ⟩ := hBk x y h hxBk
  have hdx_ev_ne : evQ W x y h.1 dx_R ≠ 0 := hBdx x y h.1 hxBdx
  have hsDen_ev_ne : evQ W x y h.1 sDen ≠ 0 := by
    simp only [sDen, map_mul]
    exact mul_ne_zero hdx_ev_ne hd_ev
  have hux_ev_ne : evQ W x y h.1 ak / evQ W x y h.1 bk ≠ x := by
    intro hEq'
    apply hdx_ev_ne
    simp only [dx_R, X_R, map_sub, map_mul, evQ_mk_C, eval_X]
    have := (div_eq_iff hb_ev).mp hEq'
    linear_combination this
  have hslope_ev : W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (evQ W x y h.1 ck / evQ W x y h.1 dk) y =
      evQ W x y h.1 sNum / evQ W x y h.1 sDen := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hux_ev_ne]
    have hsub_ne : evQ W x y h.1 ak / evQ W x y h.1 bk - x ≠ 0 :=
      sub_ne_zero.mpr hux_ev_ne
    simp only [sNum, sDen, dx_R, X_R, Y_R, map_mul, map_sub, evQ_mk_C, evQ_mk_Y, eval_X]
    field_simp [hb_ev, hd_ev, hdx_ev_ne, hsub_ne]
  have hb_new_ev : evQ W x y h.1 b_new ≠ 0 := by
    simp only [b_new, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero 2 hsDen_ev_ne) hb_ev
  have hd_new_ev : evQ W x y h.1 d_new ≠ 0 := by
    simp only [d_new, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb_new_ev hsDen_ev_ne) hb_ev) hd_ev
  refine ⟨hb_new_ev, hd_new_ev, ?_⟩
  rw [add_nsmul, one_nsmul, hkQ, Point.add_of_X_ne hux_ev_ne]
  have ha_eq : W.addX (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 a_new / evQ W x y h.1 b_new := by
    rw [WeierstrassCurve.Affine.addX, hslope_ev]
    simp only [a_new, b_new, X_R, map_sub, map_add, map_mul, map_pow, evQ_mk_C, eval_C, eval_X]
    field_simp [hsDen_ev_ne, hb_ev]
    ring
  have hc_eq : W.addY (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (evQ W x y h.1 ck / evQ W x y h.1 dk)
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 c_new / evQ W x y h.1 d_new := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha_eq, hslope_ev]
    simp only [c_new, d_new, map_sub, map_neg, map_add, map_mul, evQ_mk_C, eval_C]
    field_simp [hsDen_ev_ne, hb_ev, hd_ev, hb_new_ev]
  refine ⟨by rw [← ha_eq, ← hc_eq]; exact W.nonsingular_add h' h (fun h0 => hux_ev_ne h0.1), ?_⟩
  congr 1

private lemma spec_nsmul (W : Affine K) [W.IsElliptic] :
    let G_pt : (W.baseChange W.FunctionField).Point :=
      Point.some
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
        (generic_point_nonsingular W)
    ∀ k : ℕ,
      (k • G_pt = 0 →
        ∃ B : Finset K, ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
          k • Point.some x y h = 0) ∧
      (∀ u v hu, k • G_pt = Point.some u v hu →
        ∃ (a b c d : W.CoordinateRing) (B : Finset K),
          b ≠ 0 ∧ d ≠ 0 ∧
          u = algebraMap W.CoordinateRing W.FunctionField a /
              algebraMap W.CoordinateRing W.FunctionField b ∧
          v = algebraMap W.CoordinateRing W.FunctionField c /
              algebraMap W.CoordinateRing W.FunctionField d ∧
          ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
            evQ W x y h.1 b ≠ 0 ∧ evQ W x y h.1 d ≠ 0 ∧
            ∃ h', k • Point.some x y h =
              Point.some (evQ W x y h.1 a / evQ W x y h.1 b)
                (evQ W x y h.1 c / evQ W x y h.1 d) h') := by
  intro G_pt k
  induction k with
  | zero =>
    constructor
    · intro _; exact ⟨∅, fun x y h _ => zero_nsmul _⟩
    · intro u v hu h0
      rw [zero_nsmul] at h0
      exact (Point.some_ne_zero hu h0.symm).elim
  | succ k ih =>
    set X_R : W.CoordinateRing := CoordinateRing.mk W (C X)
    set Y_R : W.CoordinateRing := CoordinateRing.mk W Y
    set X_L : W.FunctionField := algebraMap W.CoordinateRing W.FunctionField X_R
    set Y_L : W.FunctionField := algebraMap W.CoordinateRing W.FunctionField Y_R
    cases hk : k • G_pt with
    | zero =>
      obtain ⟨Bk, hBk⟩ := ih.1 hk
      have hsucc : (k + 1) • G_pt = G_pt := by
        rw [add_nsmul, hk, ← Point.zero_def, zero_add, one_nsmul]
      constructor
      · intro h0; rw [hsucc] at h0; exact (Point.some_ne_zero _ h0).elim
      · intro u v hu hEq
        rw [hsucc] at hEq
        have huX : u = X_L := (Point.some.inj hEq).1.symm
        have hvY : v = Y_L := (Point.some.inj hEq).2.symm
        refine ⟨X_R, 1, Y_R, 1, Bk, one_ne_zero, one_ne_zero, by simp [huX, X_L],
          by simp [hvY, Y_L], fun x y h hx => ?_⟩
        have hXev : evQ W x y h.1 X_R / evQ W x y h.1 1 = x := by
          rw [map_one, div_one, evQ_mk_C, eval_X]
        have hYev : evQ W x y h.1 Y_R / evQ W x y h.1 1 = y := by
          rw [map_one, div_one, evQ_mk_Y]
        refine ⟨by simp, by simp, by rw [hXev, hYev]; exact h, ?_⟩
        rw [add_nsmul, hBk x y h hx, zero_add, one_nsmul]
        simp only [hXev, hYev]
    | some uk vk huk =>
      obtain ⟨ak, bk, ck, dk, Bk, hbk, hdk, huk_eq, hvk_eq, hBk⟩ := ih.2 uk vk huk hk
      by_cases hux : uk = X_L
      · by_cases hvy : vk = (W.baseChange W.FunctionField).negY X_L Y_L
        · have hsucc0 : (k + 1) • G_pt = 0 := by
            rw [add_nsmul, one_nsmul, hk]
            exact Point.add_of_Y_eq hux hvy
          constructor
          · intro _
            refine ⟨Bk, fun x y h hx => ?_⟩
            obtain ⟨hb_ev, hd_ev, h', hkQ⟩ := hBk x y h hx
            have hux_ev : evQ W x y h.1 ak / evQ W x y h.1 bk = x := by
              have h1 := spec_div_eq W (a₂ := X_R) (b₂ := 1) hbk one_ne_zero
                (by rw [← huk_eq, hux, map_one, div_one]) h.1 hb_ev (by simp)
              rw [map_one, div_one, evQ_mk_C, eval_X] at h1
              exact h1
            have hneg_R : algebraMap W.CoordinateRing W.FunctionField
                (CoordinateRing.mk W W.negPolynomial) =
                (W.baseChange W.FunctionField).negY X_L Y_L := by
              unfold WeierstrassCurve.Affine.negPolynomial
              rw [WeierstrassCurve.Affine.negY]
              simp only [map_sub, map_neg, map_add, map_mul, algebraMap_mk_C_C]
              change -Y_L - (algebraMap K W.FunctionField W.a₁ * X_L +
                algebraMap K W.FunctionField W.a₃) =
                -Y_L - algebraMap K W.FunctionField W.a₁ * X_L - algebraMap K W.FunctionField W.a₃
              ring
            have hvy_ev : evQ W x y h.1 ck / evQ W x y h.1 dk = W.negY x y := by
              have h1 := spec_div_eq W (a₂ := CoordinateRing.mk W W.negPolynomial) (b₂ := 1)
                hdk one_ne_zero
                (by rw [← hvk_eq, hvy, ← hneg_R, map_one, div_one]) h.1 hd_ev (by simp)
              rw [map_one, div_one] at h1
              rw [h1]
              unfold WeierstrassCurve.Affine.negPolynomial
              simp only [map_sub, map_neg, evQ_mk_Y, evQ_mk_C, eval_add, eval_mul, eval_C, eval_X,
                WeierstrassCurve.Affine.negY]
              ring
            rw [add_nsmul, one_nsmul, hkQ]
            exact Point.add_of_Y_eq hux_ev hvy_ev
          · intro u v hu hEq
            rw [hsucc0] at hEq
            exact (Point.some_ne_zero hu hEq.symm).elim
        · have hsucc_some : (k + 1) • G_pt =
              Point.some ((W.baseChange W.FunctionField).addX uk X_L
                ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
              ((W.baseChange W.FunctionField).addY uk X_L vk
                ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
              ((W.baseChange W.FunctionField).nonsingular_add huk
                (generic_point_nonsingular W) (fun h => hvy h.2)) := by
            rw [add_nsmul, one_nsmul, hk]
            exact Point.add_of_Y_ne hvy
          constructor
          · intro h0; rw [hsucc_some] at h0; exact (Point.some_ne_zero _ h0).elim
          · intro u v hu hEq
            rw [hsucc_some] at hEq
            have hu_eq := (Point.some.inj hEq).1.symm
            have hv_eq := (Point.some.inj hEq).2.symm
            rw [hu_eq, hv_eq]
            exact spec_step_tangent W hbk hdk huk huk_eq hvk_eq hux hvy hBk
      · have hsucc_some : (k + 1) • G_pt =
            Point.some ((W.baseChange W.FunctionField).addX uk X_L
              ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
            ((W.baseChange W.FunctionField).addY uk X_L vk
              ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
            ((W.baseChange W.FunctionField).nonsingular_add huk
              (generic_point_nonsingular W) (fun h => hux h.1)) := by
          rw [add_nsmul, one_nsmul, hk]
          exact Point.add_of_X_ne hux
        constructor
        · intro h0; rw [hsucc_some] at h0; exact (Point.some_ne_zero _ h0).elim
        · intro u v hu hEq
          rw [hsucc_some] at hEq
          have hu_eq := (Point.some.inj hEq).1.symm
          have hv_eq := (Point.some.inj hEq).2.symm
          rw [hu_eq, hv_eq]
          exact spec_step_secant W hbk hdk huk_eq hvk_eq hux hBk

end CoordRing

section MainSurj

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private lemma nsmul_surj (W : Affine K) [W.IsElliptic] (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun Q : W.Point => n • Q) := by
  have : Infinite W.Point := infinite_point W
  let G_pt : (W.baseChange W.FunctionField).Point :=
    Point.some
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      (generic_point_nonsingular W)
  have finite_of_finset_x : ∀ B : Finset K,
      {P : W.Point | P = 0 ∨ ∃ x ∈ B, ∃ y h, P = Point.some x y h}.Finite := by
    intro B
    refine (Set.finite_singleton (0 : W.Point)).union ?_
    have hsub : {P : W.Point | ∃ x ∈ B, ∃ y h, P = Point.some x y h} ⊆
        ⋃ x ∈ (B : Set K),
          let y := (exists_y_equation W x).choose
          let h := W.equation_iff_nonsingular.mp (exists_y_equation W x).choose_spec
          ({Point.some x y h, -Point.some x y h} : Set W.Point) := by
      rintro P ⟨x, hx, y, h, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨x, hx, ?_⟩
      exact Point.X_eq_iff.mp rfl
    exact (B.finite_toSet.biUnion fun x _ =>
      (Set.finite_singleton _).insert _).subset hsub
  have hspec := spec_nsmul W n
  cases hnG : n • G_pt with
  | zero =>
    obtain ⟨B, hB⟩ := hspec.1 hnG
    let H : AddSubgroup W.Point :=
      (nsmulAddMonoidHom n : W.Point →+ W.Point).ker
    have hcompl : ((H : Set W.Point)ᶜ).Finite := by
      apply (finite_of_finset_x B).subset
      intro P hP
      cases P with
      | zero => exact Or.inl rfl
      | some x y h =>
        right
        by_contra hx
        push Not at hx
        have hxB : x ∉ B := fun hm => hx x hm y h rfl
        exact hP (hB x y h hxB)
    have htop := addSubgroup_eq_top_of_compl_finite H hcompl
    obtain ⟨Q, hQ⟩ := exists_nsmul_ne_zero W n hn
    have hmem : Q ∈ H := by rw [htop]; trivial
    exact (hQ hmem).elim
  | some u v hu =>
    obtain ⟨a, b, c, d, B₀, hb, hd, hu_eq, hv_eq, hB₀⟩ := hspec.2 u v hu hnG
    let σL : W.FunctionField ≃ₐ[K] W.FunctionField :=
      IsFractionRing.algEquivOfAlgEquiv (invAlgEquiv W)
    have hσL : ∀ r : W.CoordinateRing,
        σL (algebraMap W.CoordinateRing W.FunctionField r) =
          algebraMap W.CoordinateRing W.FunctionField (invHom W r) := fun r =>
      IsFractionRing.algEquivOfAlgEquiv_algebraMap (invAlgEquiv W) r
    have hmapG : Point.map (W' := W) σL.toAlgHom G_pt = -G_pt := by
      dsimp only [G_pt]
      rw [Point.map_some, Point.neg_some, Point.some.injEq]
      refine ⟨?_, ?_⟩
      · rw [AlgEquiv.coe_toAlgHom, hσL, invHom_mk_C]
      · rw [AlgEquiv.coe_toAlgHom, hσL, invHom_mk_Y, WeierstrassCurve.Affine.negY]
        unfold WeierstrassCurve.Affine.negPolynomial
        simp only [map_sub, map_neg, map_add, map_mul, algebraMap_mk_C_C]
        change -algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) -
          (algebraMap K W.FunctionField W.a₁ *
            algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) +
            algebraMap K W.FunctionField W.a₃) =
          -algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) -
            algebraMap K W.FunctionField W.a₁ *
              algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) -
            algebraMap K W.FunctionField W.a₃
        ring
    have hmap_nG : Point.map (W' := W) σL.toAlgHom (n • G_pt) = -(n • G_pt) := by
      rw [map_nsmul, hmapG, smul_neg]
    have hu_fix : σL u = u := by
      rw [hnG, Point.map_some, Point.neg_some, Point.some.injEq] at hmap_nG
      simpa only [AlgEquiv.coe_toAlgHom] using hmap_nG.1
    obtain ⟨U₀, V₀, hV₀_ne, hu_UV₀⟩ := exists_poly_ratio_of_fixed W σL hσL hu_fix
    let g : K[X] := EuclideanDomain.gcd U₀ V₀
    have hg_ne : g ≠ 0 := fun h0 => hV₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    obtain ⟨U, hU_eq⟩ := EuclideanDomain.gcd_dvd_left U₀ V₀
    obtain ⟨V, hV_eq⟩ := EuclideanDomain.gcd_dvd_right U₀ V₀
    have hV_ne : V ≠ 0 := fun h0 => hV₀_ne (by rw [hV_eq, h0, mul_zero])
    have hcop : IsCoprime U V := by
      obtain ⟨s, t, hst⟩ : ∃ s t : K[X], s * U₀ + t * V₀ = g :=
        ⟨EuclideanDomain.gcdA U₀ V₀, EuclideanDomain.gcdB U₀ V₀,
          by rw [mul_comm _ U₀, mul_comm _ V₀]; exact (EuclideanDomain.gcd_eq_gcd_ab U₀ V₀).symm⟩
      refine ⟨s, t, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (s * U + t * V) = s * (g * U) + t * (g * V) := by ring
        _ = s * U₀ + t * V₀ := by rw [← hU_eq, ← hV_eq]
        _ = g := hst
        _ = g * 1 := (mul_one g).symm
    have hL_ne_of_poly : ∀ P : K[X], P ≠ 0 →
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C P)) ≠ 0 :=
      fun P hP h0 => mk_C_ne_zero W hP
        (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
    have hgL_ne := hL_ne_of_poly g hg_ne
    have hVL_ne := hL_ne_of_poly V hV_ne
    have hV_R_ne := mk_C_ne_zero W hV_ne
    have hu_UV : u = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C U)) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
      have hU_eq' : U₀ = g * U := hU_eq
      have hV_eq' : V₀ = g * V := hV_eq
      rw [hu_UV₀, hU_eq', hV_eq']
      simp only [map_mul]
      field_simp [hgL_ne, hVL_ne]
    let B : Finset K := B₀ ∪ V.roots.toFinset
    have hB_spec : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
        V.eval x ≠ 0 ∧ ∃ y' h', n • Point.some x y h = Point.some (U.eval x / V.eval x) y' h' := by
      intro x y h hx
      have hx₀ : x ∉ B₀ := fun hm => hx (Finset.mem_union_left _ hm)
      have hxV : x ∉ V.roots.toFinset := fun hm => hx (Finset.mem_union_right _ hm)
      have hVx : V.eval x ≠ 0 := by
        intro h0; exact hxV (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hV_ne).mpr h0))
      obtain ⟨hb_ev, _, h', hnQ⟩ := hB₀ x y h hx₀
      have hdiv := spec_div_eq W hb hV_R_ne (by rw [← hu_eq, hu_UV]) h.1 hb_ev
        (by rw [evQ_mk_C]; exact hVx)
      rw [evQ_mk_C, evQ_mk_C] at hdiv
      refine ⟨hVx, _, by rwa [← hdiv], ?_⟩
      rw [hnQ]
      congr 1
    have hnonconst : 1 ≤ U.natDegree ∨ 1 ≤ V.natDegree := by
      by_contra hconst
      push Not at hconst
      have hUd : U.natDegree = 0 := by omega
      have hVd : V.natDegree = 0 := by omega
      obtain ⟨cU, rfl⟩ := Polynomial.natDegree_eq_zero.mp hUd
      obtain ⟨cV, rfl⟩ := Polynomial.natDegree_eq_zero.mp hVd
      let c₀ : K := cU / cV
      obtain ⟨yc, hEqc⟩ := exists_y_equation W c₀
      let Pc : W.Point := Point.some c₀ yc (W.equation_iff_nonsingular.mp hEqc)
      let S : Set W.Point := {Q | n • Q = Pc ∨ n • Q = -Pc}
      have hS_compl : Sᶜ.Finite := by
        apply (finite_of_finset_x B).subset
        intro Q hQ
        cases Q with
        | zero => exact Or.inl rfl
        | some x y h =>
          right
          by_contra hx
          push Not at hx
          have hxB : x ∉ B := fun hm => hx x hm y h rfl
          obtain ⟨_, y', h', hnQ⟩ := hB_spec x y h hxB
          apply hQ
          show n • Point.some x y h = Pc ∨ n • Point.some x y h = -Pc
          rw [hnQ]
          simp only [eval_C]
          exact Point.X_eq_iff.mp rfl
      have hS_inf : S.Infinite := by
        intro hSf
        exact Set.infinite_univ (by rw [← Set.union_compl_self S]; exact hSf.union hS_compl)
      have hall3 : ∀ P : W.Point, n • P = 0 ∨ n • P = Pc + Pc ∨ n • P = -(Pc + Pc) := by
        intro P
        have hcoset : ((fun Q : W.Point => P + Q) '' S).Infinite :=
          hS_inf.image (add_right_injective P).injOn
        have hnot : ¬ ((fun Q : W.Point => P + Q) '' S) ⊆ Sᶜ := fun hsub =>
          hcoset (hS_compl.subset hsub)
        rw [Set.not_subset] at hnot
        obtain ⟨Q₂, ⟨Q₁, hQ₁, rfl⟩, hQ₂⟩ := hnot
        rw [Set.mem_compl_iff, not_not] at hQ₂
        have hP : P = (P + Q₁) - Q₁ := by abel
        have hnP : n • P = n • (P + Q₁) - n • Q₁ := by rw [← smul_sub, ← hP]
        rcases hQ₂ with h2 | h2 <;> rcases hQ₁ with h1 | h1 <;> rw [hnP, h2, h1]
        · left; abel
        · right; left; abel
        · right; right; abel
        · left; abel
      have hall6 : ∀ P : W.Point, (6 * n) • P = 0 := by
        intro P
        have h1 := hall3 P
        have h2 := hall3 (2 • P)
        rw [smul_comm] at h2
        rw [mul_nsmul']
        rcases h1 with h1 | h1 | h1
        · rw [h1, smul_zero]
        · rw [h1] at h2 ⊢
          rcases h2 with h2 | h2 | h2
          · rw [show (6 : ℕ) = 3 * 2 by decide, mul_nsmul', h2, smul_zero]
          · have h0 : Pc + Pc = 0 := by
              have h2' : (Pc + Pc) + (Pc + Pc) = Pc + Pc := by simpa [two_nsmul] using h2
              have hsub := congrArg (fun z => z - (Pc + Pc)) h2'
              simpa [add_sub_cancel_right, sub_self] using hsub
            rw [h0, smul_zero]
          · have h3 : (3 : ℕ) • (Pc + Pc) = 0 := by
              have h2' : (Pc + Pc) + (Pc + Pc) = -(Pc + Pc) := by simpa [two_nsmul] using h2
              rw [show (3 : ℕ) • (Pc + Pc) = ((Pc + Pc) + (Pc + Pc)) + (Pc + Pc) by
                simp [succ_nsmul, add_assoc], h2', neg_add_cancel]
            rw [show (6 : ℕ) = 2 * 3 by decide, mul_nsmul', h3, smul_zero]
        · rw [h1] at h2 ⊢
          rcases h2 with h2 | h2 | h2
          · rw [show (6 : ℕ) = 3 * 2 by decide, mul_nsmul', h2, smul_zero]
          · have h3 : (3 : ℕ) • (-(Pc + Pc)) = 0 := by
              have h2' : -(Pc + Pc) + -(Pc + Pc) = Pc + Pc := by simpa [two_nsmul] using h2
              rw [show (3 : ℕ) • (-(Pc + Pc)) = (-(Pc + Pc) + -(Pc + Pc)) + -(Pc + Pc) by
                simp [succ_nsmul, add_assoc], h2', add_neg_cancel]
            rw [show (6 : ℕ) = 2 * 3 by decide, mul_nsmul', h3, smul_zero]
          · have h0 : -(Pc + Pc) = 0 := by
              have h2' : -(Pc + Pc) + -(Pc + Pc) = -(Pc + Pc) := by simpa [two_nsmul] using h2
              have hsub := congrArg (fun z => z - -(Pc + Pc)) h2'
              simpa [add_sub_cancel_right, sub_self] using hsub
            rw [h0, smul_zero]
      exact (exists_nsmul_ne_zero W (6 * n) (by omega)).elim (fun Q hQ => hQ (hall6 Q))
    let BadX : Finset K :=
      insert 0 (insert (U.leadingCoeff / V.leadingCoeff)
        (B.image (fun x => U.eval x / V.eval x)))
    let img : AddSubgroup W.Point := (nsmulAddMonoidHom n : W.Point →+ W.Point).range
    have hcompl : ((img : Set W.Point)ᶜ).Finite := by
      apply (finite_of_finset_x BadX).subset
      intro P hP
      cases P with
      | zero => exact Or.inl rfl
      | some x₀ y₀ h₀ =>
        right
        by_contra hx₀
        push Not at hx₀
        have hx₀Bad : x₀ ∉ BadX := fun hm => hx₀ x₀ hm y₀ h₀ rfl
        have hx₀_ne0 : x₀ ≠ 0 := fun h =>
          hx₀Bad (by rw [h]; exact Finset.mem_insert_self _ _)
        have hx₀_neLead : x₀ ≠ U.leadingCoeff / V.leadingCoeff := fun h =>
          hx₀Bad (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        let F : K[X] := U - C x₀ * V
        have hFdeg : F.degree ≠ 0 := by
          have h1 : 1 ≤ F.natDegree := by
            by_cases hlt : V.natDegree < U.natDegree
            · have hCV : (C x₀ * V).natDegree < U.natDegree := by
                rw [natDegree_C_mul hx₀_ne0]; exact hlt
              rw [natDegree_sub_eq_left_of_natDegree_lt hCV]
              omega
            · by_cases hgt : U.natDegree < V.natDegree
              · have hCV : U.natDegree < (C x₀ * V).natDegree := by
                  rw [natDegree_C_mul hx₀_ne0]; exact hgt
                rw [natDegree_sub_eq_right_of_natDegree_lt hCV, natDegree_C_mul hx₀_ne0]
                omega
              · have heq : U.natDegree = V.natDegree := by omega
                have hpos : 1 ≤ U.natDegree := by omega
                have hcoeff : F.coeff U.natDegree ≠ 0 := by
                  simp only [F, coeff_sub, coeff_C_mul, coeff_natDegree]
                  rw [heq, coeff_natDegree]
                  intro h0
                  apply hx₀_neLead
                  have hVl : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hV_ne
                  exact (eq_div_iff hVl).mpr (by linear_combination -h0)
                exact le_trans hpos (Polynomial.le_natDegree_of_ne_zero hcoeff)
          intro h0
          have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          omega
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hFdeg
        have hUx : U.eval x = x₀ * V.eval x := by
          simp only [Polynomial.IsRoot, F, eval_sub, eval_mul, eval_C] at hx
          exact sub_eq_zero.mp hx
        have hVx_ne : V.eval x ≠ 0 := by
          intro hVx0
          have hUx0 : U.eval x = 0 := by rw [hUx, hVx0, mul_zero]
          obtain ⟨s, t, hst⟩ := hcop
          have hev := congrArg (Polynomial.eval x) hst
          simp only [eval_add, eval_mul, eval_one, hUx0, hVx0, mul_zero, add_zero] at hev
          exact zero_ne_one hev
        have hdiv_x : U.eval x / V.eval x = x₀ := (div_eq_iff hVx_ne).mpr hUx
        have hxB : x ∉ B := by
          intro hm
          apply hx₀Bad
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image.mpr ⟨x, hm, hdiv_x⟩
        obtain ⟨y, hEqy⟩ := exists_y_equation W x
        have hNSy : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEqy
        obtain ⟨_, y', h', hnQ⟩ := hB_spec x y hNSy hxB
        have hOr : n • Point.some x y hNSy = Point.some x₀ y₀ h₀ ∨
            n • Point.some x y hNSy = -Point.some x₀ y₀ h₀ := by
          rw [hnQ]
          exact Point.X_eq_iff.mp hdiv_x
        apply hP
        rcases hOr with hEqP | hNegP
        · exact ⟨Point.some x y hNSy, hEqP⟩
        · exact ⟨-Point.some x y hNSy, by
            change n • (-Point.some x y hNSy) = _
            rw [smul_neg, hNegP, neg_neg]⟩
    have htop := addSubgroup_eq_top_of_compl_finite img hcompl
    intro P
    have hmem : P ∈ img := by rw [htop]; trivial
    exact hmem

end MainSurj

end SerreUniformityDivisibleChild0

open scoped Classical in
theorem omaChildProof0 : OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1.H1 := by
  intro E hE _
  let W : WeierstrassCurve.Affine (AlgebraicClosure ℚ) :=
    (E.baseChange (AlgebraicClosure ℚ)).toAffine
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  refine ⟨divisibleByOfSMulRightSurj (A := W.Point) (α := ℤ) ?_⟩
  intro m hm P
  rcases Int.natAbs_eq m with hpos | hneg
  · obtain ⟨Q, hQ⟩ := SerreUniformityDivisibleChild0.nsmul_surj W m.natAbs (Int.natAbs_pos.mpr hm) P
    refine ⟨Q, ?_⟩
    dsimp only
    rw [hpos, natCast_zsmul]
    exact hQ
  · obtain ⟨Q, hQ⟩ := SerreUniformityDivisibleChild0.nsmul_surj W m.natAbs (Int.natAbs_pos.mpr hm) P
    refine ⟨-Q, ?_⟩
    dsimp only
    rw [hneg, zsmul_neg, neg_zsmul, neg_neg, natCast_zsmul]
    exact hQ

end

section

/-!
# Divisibility of geometric points on elliptic curves over Qbar

Proves that for every elliptic curve `E` over `ℚ` (in particular with `E.Δ ≤ 0`),
the group `(E.baseChange (AlgebraicClosure ℚ)).toAffine.Point` is `ℤ`-divisible.

Proof outline:
1. Over an algebraically closed field `K` of characteristic 0, every `x ∈ K` lifts to
   a nonsingular point `(x, y)` on `W`, so `W.Point` is infinite.
2. Multiplication by 2 is surjective on `W.Point` via the degree-4 duplication polynomial
   `Φ₂(X) - x₀ Ψ₂²(X)` and nonsingularity.
3. Repeatedly halving a nonzero 2-torsion point produces elements not annihilated by any `N > 0`.
4. Specializing `n • G_pt` from the generic point `G_pt` over `W.FunctionField` shows that
   `x(n • G_pt)` is a nonconstant rational function `U(X)/V(X)` in lowest terms; hence
   `range (n • ·)` has finite complement in the infinite abelian group `W.Point`, so it is `⊤`.
-/

namespace SerreUniformityDivisibleChild1

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate Classical

section Helpers

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private lemma exists_y_equation (W : Affine K) (x : K) : ∃ y : K, W.Equation x y := by
  let q : K[X] :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hnd : q.natDegree = 2 := by
      dsimp only [q]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [Polynomial.IsRoot, q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

private lemma infinite_point (W : Affine K) [W.IsElliptic] : Infinite W.Point := by
  have hinj : Function.Injective (fun x : K =>
      let y := (exists_y_equation W x).choose
      Point.some x y (W.equation_iff_nonsingular.mp (exists_y_equation W x).choose_spec)) := by
    intro x₁ x₂ h
    exact (Point.some.inj h).1
  exact Infinite.of_injective _ hinj

private lemma two_nsmul_surj (W : Affine K) [W.IsElliptic] :
    Function.Surjective (fun Q : W.Point => (2 : ℕ) • Q) := by
  intro P
  cases P with
  | zero => exact ⟨0, by dsimp only; rw [smul_zero, Point.zero_def]⟩
  | some x₀ y₀ h₀ =>
    let phi2 : K[X] := X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈
    let psi2sq : K[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆
    let f : K[X] := phi2 - C x₀ * psi2sq
    have hdeg : f.degree ≠ 0 := by
      have hnd : f.natDegree = 4 := by
        dsimp only [f, phi2, psi2sq]
        compute_degree!
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hdeg
    obtain ⟨y, hEq⟩ := exists_y_equation W x
    have hNS : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
    have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.equation_iff x y).mp hEq
    let px : K := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
    let py : K := 2 * y + W.a₁ * x + W.a₃
    have hpy2 : py ^ 2 = psi2sq.eval x := by
      simp only [py, psi2sq, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination 4 * hEq'
    have hphi2 : px ^ 2 - W.a₁ * px * py - (W.a₂ + 2 * x) * py ^ 2 = phi2.eval x := by
      simp only [px, py, phi2, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination (-(4 * W.a₂ + 8 * x + W.a₁ ^ 2)) * hEq'
    have hfx : phi2.eval x = x₀ * psi2sq.eval x := by
      simp only [Polynomial.IsRoot, f, eval_sub, eval_mul, eval_C] at hx
      exact sub_eq_zero.mp hx
    have hpy_ne : py ≠ 0 := by
      intro hpy0
      have hpsi0 : psi2sq.eval x = 0 := by rw [← hpy2, hpy0, zero_pow two_ne_zero]
      have hphi0 : phi2.eval x = 0 := by rw [hfx, hpsi0, mul_zero]
      have hpx2 : px ^ 2 = 0 := by
        rw [hpy0] at hphi2
        linear_combination hphi2 + hphi0
      have hpx0 : px = 0 := eq_zero_of_pow_eq_zero hpx2
      have hns := (W.nonsingular_iff' x y).mp hNS
      rcases hns.2 with h1 | h2
      · exact h1 hpx0
      · exact h2 hpy0
    have hy_ne : y ≠ W.negY x y := by
      intro hy
      apply hpy_ne
      simp only [py]
      simp only [WeierstrassCurve.Affine.negY] at hy
      linear_combination hy
    have h2Q : (2 : ℕ) • Point.some x y hNS =
        Point.some (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y))
          (W.nonsingular_add hNS hNS fun h => hy_ne h.2) := by
      rw [two_nsmul]
      exact Point.add_of_Y_ne hy_ne
    have hslope : W.slope x x y y = -px / py := by
      rw [W.slope_of_Y_ne rfl hy_ne]
      congr 1 <;> simp only [px, py, WeierstrassCurve.Affine.negY] <;> ring
    have haddX : W.addX x x (W.slope x x y y) = x₀ := by
      rw [WeierstrassCurve.Affine.addX, hslope]
      field_simp [hpy_ne]
      linear_combination hphi2 + hfx - x₀ * hpy2
    have hOr : (2 : ℕ) • Point.some x y hNS = Point.some x₀ y₀ h₀ ∨
        (2 : ℕ) • Point.some x y hNS = -Point.some x₀ y₀ h₀ := by
      rw [h2Q]
      exact Point.X_eq_iff.mp haddX
    rcases hOr with hEqP | hNegP
    · exact ⟨Point.some x y hNS, hEqP⟩
    · refine ⟨-Point.some x y hNS, ?_⟩
      dsimp only
      rw [smul_neg, hNegP, neg_neg]

private lemma exists_nsmul_ne_zero (W : Affine K) [W.IsElliptic] :
    ∀ N : ℕ, 0 < N → ∃ Q : W.Point, N • Q ≠ 0 := by
  let psi2sq : K[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆
  have hdeg : psi2sq.degree ≠ 0 := by
    have hnd : psi2sq.natDegree = 3 := by
      dsimp only [psi2sq]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨x₂, hx₂⟩ := IsAlgClosed.exists_root psi2sq hdeg
  obtain ⟨y₂, hEq₂⟩ := exists_y_equation W x₂
  have hNS₂ : W.Nonsingular x₂ y₂ := W.equation_iff_nonsingular.mp hEq₂
  have hEq₂' : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ :=
    (W.equation_iff x₂ y₂).mp hEq₂
  have hpy0 : 2 * y₂ + W.a₁ * x₂ + W.a₃ = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    have hsq : (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 = psi2sq.eval x₂ := by
      simp only [psi2sq, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination 4 * hEq₂'
    rw [hsq]
    exact hx₂
  have hy₂ : y₂ = W.negY x₂ y₂ := by
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination hpy0
  let Q₀ : W.Point := Point.some x₂ y₂ hNS₂
  have hQ₀_ne : Q₀ ≠ 0 := Point.some_ne_zero hNS₂
  have h2Q₀ : (2 : ℕ) • Q₀ = 0 := by
    rw [two_nsmul]
    exact Point.add_of_Y_eq rfl hy₂
  have hsurj := two_nsmul_surj W
  let Q : ℕ → W.Point := Nat.rec Q₀ (fun _ P => (hsurj P).choose)
  have hQ_step : ∀ k : ℕ, (2 : ℕ) • Q (k + 1) = Q k := fun k => (hsurj (Q k)).choose_spec
  have hQ_pow : ∀ k : ℕ, (2 ^ k) • Q k = Q₀ := by
    intro k
    induction k with
    | zero => simp [Q]
    | succ k ih =>
      rw [pow_succ, mul_nsmul', hQ_step, ih]
  intro N hN
  obtain ⟨a, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hN)
  refine ⟨Q a, ?_⟩
  rw [mul_comm, mul_nsmul', hQ_pow a]
  obtain ⟨j, rfl⟩ := hm_odd
  rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul', h2Q₀, smul_zero, zero_add]
  exact hQ₀_ne

private lemma addSubgroup_eq_top_of_compl_finite {A : Type*} [AddCommGroup A] [Infinite A]
    (H : AddSubgroup A) (hfin : ((H : Set A)ᶜ).Finite) : H = ⊤ := by
  have hHinf : (H : Set A).Infinite := by
    intro hHfin
    have huniv : (Set.univ : Set A).Finite := by
      rw [← Set.union_compl_self (H : Set A)]
      exact hHfin.union hfin
    exact Set.infinite_univ huniv
  ext a
  simp only [AddSubgroup.mem_top, iff_true]
  have hcoset : ((fun h : A => a + h) '' (H : Set A)).Infinite :=
    hHinf.image (add_right_injective a).injOn
  have hnot : ¬ ((fun h : A => a + h) '' (H : Set A)) ⊆ (H : Set A)ᶜ := fun hsub =>
    hcoset (hfin.subset hsub)
  rw [Set.not_subset] at hnot
  obtain ⟨y, ⟨h₁, hh₁, rfl⟩, hy⟩ := hnot
  rw [Set.mem_compl_iff, not_not] at hy
  have ha : a = (a + h₁) - h₁ := by abel
  rw [ha]
  exact H.sub_mem hy hh₁

end Helpers

section CoordRing

variable {K : Type*} [Field K]

/- ### Generic point, involution, and specialization -/

private lemma eval₂_polynomial (W : Affine K) {R : Type*} [CommRing R] (f : K[X] →+* R) (y : R) :
    Polynomial.eval₂ f y W.polynomial =
      y ^ 2 + f (C W.a₁ * X + C W.a₃) * y - f (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  unfold WeierstrassCurve.Affine.polynomial
  simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]

private lemma coordinateRing_Y_sq (W : Affine K) :
    CoordinateRing.mk W Y ^ 2 +
      CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) * CoordinateRing.mk W Y -
      CoordinateRing.mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := by
  have hroot : Polynomial.eval₂ (AdjoinRoot.of W.polynomial)
      (AdjoinRoot.root W.polynomial) W.polynomial = 0 :=
    AdjoinRoot.eval₂_root W.polynomial
  rw [eval₂_polynomial] at hroot
  exact hroot

private noncomputable def evQ (W : Affine K) (x y : K) (h : W.Equation x y) :
    W.CoordinateRing →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom x) y (by
    rw [eval₂_polynomial]
    simp only [coe_evalRingHom, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have h' := (W.equation_iff x y).mp h
    linear_combination h')

private lemma evQ_mk_C (W : Affine K) (x y : K) (h : W.Equation x y) (p : K[X]) :
    evQ W x y h (CoordinateRing.mk W (C p)) = p.eval x := by
  change AdjoinRoot.lift (Polynomial.evalRingHom x) y _ (AdjoinRoot.of W.polynomial p) = p.eval x
  rw [AdjoinRoot.lift_of]
  rfl

private lemma evQ_mk_Y (W : Affine K) (x y : K) (h : W.Equation x y) :
    evQ W x y h (CoordinateRing.mk W Y) = y := by
  change AdjoinRoot.lift (Polynomial.evalRingHom x) y _ (AdjoinRoot.root W.polynomial) = y
  exact AdjoinRoot.lift_root _

private noncomputable def invHom (W : Affine K) : W.CoordinateRing →+* W.CoordinateRing :=
  AdjoinRoot.lift (AdjoinRoot.of W.polynomial) (CoordinateRing.mk W W.negPolynomial) (by
    rw [eval₂_polynomial]
    change CoordinateRing.mk W W.negPolynomial ^ 2 +
      CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) * CoordinateRing.mk W W.negPolynomial -
      CoordinateRing.mk W (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0
    have hneg : CoordinateRing.mk W W.negPolynomial =
        -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
      unfold WeierstrassCurve.Affine.negPolynomial
      rw [map_sub, map_neg]
    have hY2 := coordinateRing_Y_sq W
    rw [hneg]
    linear_combination hY2)

private lemma invHom_mk_C (W : Affine K) (p : K[X]) :
    invHom W (CoordinateRing.mk W (C p)) = CoordinateRing.mk W (C p) := by
  change AdjoinRoot.lift (AdjoinRoot.of W.polynomial) _ _ (AdjoinRoot.of W.polynomial p) = _
  rw [AdjoinRoot.lift_of]
  rfl

private lemma invHom_mk_Y (W : Affine K) :
    invHom W (CoordinateRing.mk W Y) = CoordinateRing.mk W W.negPolynomial := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.root W.polynomial) = _
  exact AdjoinRoot.lift_root _

private lemma invHom_comp_self (W : Affine K) (r : W.CoordinateRing) :
    invHom W (invHom W r) = r := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  simp only [CoordinateRing.smul, map_add, map_mul, map_one, invHom_mk_C, invHom_mk_Y]
  have hneg : CoordinateRing.mk W W.negPolynomial =
      -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
    unfold WeierstrassCurve.Affine.negPolynomial
    rw [map_sub, map_neg]
  rw [hneg, map_sub, map_neg, invHom_mk_Y, hneg, invHom_mk_C]
  ring

private noncomputable def invAlgEquiv (W : Affine K) :
    W.CoordinateRing ≃ₐ[K] W.CoordinateRing where
  toFun := invHom W
  invFun := invHom W
  left_inv := invHom_comp_self W
  right_inv := invHom_comp_self W
  map_mul' := map_mul (invHom W)
  map_add' := map_add (invHom W)
  commutes' c := invHom_mk_C W (C c)

private noncomputable def normPoly (W : Affine K) (r : W.CoordinateRing) : K[X] :=
  let p := (CoordinateRing.exists_smul_basis_eq r).choose
  let q := (CoordinateRing.exists_smul_basis_eq r).choose_spec.choose
  p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
    q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)

private lemma mk_C_normPoly (W : Affine K) (r : W.CoordinateRing) :
    CoordinateRing.mk W (C (normPoly W r)) = r * invHom W r := by
  let p := (CoordinateRing.exists_smul_basis_eq r).choose
  let q := (CoordinateRing.exists_smul_basis_eq r).choose_spec.choose
  have hr : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y = r :=
    (CoordinateRing.exists_smul_basis_eq r).choose_spec.choose_spec
  change CoordinateRing.mk W (C (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
    q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))) = r * invHom W r
  rw [← hr]
  have hneg : CoordinateRing.mk W W.negPolynomial =
      -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
    unfold WeierstrassCurve.Affine.negPolynomial
    rw [map_sub, map_neg]
  have hY2 := coordinateRing_Y_sq W
  simp only [CoordinateRing.smul, map_add, map_sub, map_mul, map_pow, map_one,
    invHom_mk_C, invHom_mk_Y, hneg] at hY2 ⊢
  linear_combination (CoordinateRing.mk W (C q) ^ 2) * hY2

private lemma normPoly_ne_zero (W : Affine K) {r : W.CoordinateRing} (hr : r ≠ 0) :
    normPoly W r ≠ 0 := by
  intro h0
  have hmul : r * invHom W r = 0 := by
    rw [← mk_C_normPoly, h0, map_zero, map_zero]
  rcases mul_eq_zero.mp hmul with h | h
  · exact hr h
  · have h2 := congrArg (invHom W) h
    rw [invHom_comp_self, map_zero] at h2
    exact hr h2

private lemma normPoly_eval_eq_zero_of_evQ_eq_zero (W : Affine K) {r : W.CoordinateRing}
    {x y : K} (h : W.Equation x y) (hev : evQ W x y h r = 0) :
    (normPoly W r).eval x = 0 := by
  rw [← evQ_mk_C W x y h, mk_C_normPoly, map_mul, hev, zero_mul]

private lemma mk_C_ne_zero (W : Affine K) {P : K[X]} (hP : P ≠ 0) :
    CoordinateRing.mk W (C P) ≠ 0 := by
  intro h0
  have h2 : P • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
    rw [CoordinateRing.smul, mul_one, zero_smul, add_zero]
    exact h0
  exact hP (CoordinateRing.smul_basis_eq_zero h2).1

private lemma eq_mk_C_of_invHom_eq (W : Affine K) [CharZero K] {r : W.CoordinateRing}
    (hinv : invHom W r = r) : ∃ p : K[X], r = CoordinateRing.mk W (C p) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  have hneg : CoordinateRing.mk W W.negPolynomial =
      -CoordinateRing.mk W Y - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
    unfold WeierstrassCurve.Affine.negPolynomial
    rw [map_sub, map_neg]
  have h0 : (-q * (C W.a₁ * X + C W.a₃)) • (1 : W.CoordinateRing) +
      (-2 * q) • CoordinateRing.mk W Y = 0 := by
    have hsub : invHom W (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) -
        (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) = 0 := sub_eq_zero.mpr hinv
    simp only [CoordinateRing.smul, map_add, map_mul, map_one, invHom_mk_C, invHom_mk_Y,
      hneg, map_neg, map_ofNat] at hsub ⊢
    linear_combination hsub
  have h2q : -2 * q = 0 := (CoordinateRing.smul_basis_eq_zero h0).2
  have hq : q = 0 := by
    have hne : (-2 : K[X]) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval (0 : K)) h
      norm_num at this
    exact (mul_eq_zero.mp h2q).resolve_left hne
  exact ⟨p, by rw [hq, zero_smul, add_zero, CoordinateRing.smul, mul_one]⟩

private lemma exists_poly_ratio_of_fixed (W : Affine K) [CharZero K]
    (σL : W.FunctionField ≃ₐ[K] W.FunctionField)
    (hσL : ∀ r : W.CoordinateRing,
      σL (algebraMap W.CoordinateRing W.FunctionField r) =
        algebraMap W.CoordinateRing W.FunctionField (invHom W r))
    {u : W.FunctionField} (hfix : σL u = u) :
    ∃ U V : K[X], V ≠ 0 ∧
      u = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C U)) /
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) u
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let c : W.CoordinateRing := a * invHom W b
  let V : K[X] := normPoly W b
  have hV0 : V ≠ 0 := normPoly_ne_zero W hb0
  have hVeq : CoordinateRing.mk W (C V) = b * invHom W b := mk_C_normPoly W b
  have hσb_ne : invHom W b ≠ 0 := by
    intro h0
    have := congrArg (invHom W) h0
    rw [invHom_comp_self, map_zero] at this
    exact hb0 this
  have hσb_L : algebraMap W.CoordinateRing W.FunctionField (invHom W b) ≠ 0 := by
    intro h0
    exact hσb_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hu_eq : algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField c /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
    rw [hVeq, map_mul, map_mul]
    field_simp [hσb_L]
  have hσV : σL (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V))) =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
    rw [hσL, invHom_mk_C]
  have hVL_ne : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) ≠ 0 := by
    rw [hVeq, map_mul]
    refine mul_ne_zero ?_ hσb_L
    intro h0
    exact hb0 (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hc_fix : invHom W c = c := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [← hσL]
    have h1 := hfix
    rw [hu_eq, map_div₀, hσV] at h1
    exact (div_left_inj' hVL_ne).mp h1
  obtain ⟨U, hU⟩ := eq_mk_C_of_invHom_eq W hc_fix
  exact ⟨U, V, hV0, by rw [hu_eq, hU]⟩

private lemma generic_point_nonsingular (W : Affine K) [W.IsElliptic] :
    (W.baseChange W.FunctionField).Nonsingular
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) := by
  have : (W.baseChange W.FunctionField).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (W.map (algebraMap K W.FunctionField)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact W.isUnit_Δ.map _
  rw [← (W.baseChange W.FunctionField).equation_iff_nonsingular,
    WeierstrassCurve.Affine.equation_iff]
  have hY2 := congrArg (algebraMap W.CoordinateRing W.FunctionField) (coordinateRing_Y_sq W)
  simp only [map_sub, map_add, map_pow, map_mul, map_zero] at hY2
  change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) ^ 2 +
    algebraMap K W.FunctionField W.a₁ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) +
    algebraMap K W.FunctionField W.a₃ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) =
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) ^ 3 +
    algebraMap K W.FunctionField W.a₂ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) ^ 2 +
    algebraMap K W.FunctionField W.a₄ *
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) +
    algebraMap K W.FunctionField W.a₆
  have hC (c : K) : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap K W.FunctionField c := rfl
  simp only [hC] at hY2
  linear_combination hY2

private lemma spec_div_eq (W : Affine K) {a₁ b₁ a₂ b₂ : W.CoordinateRing}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap W.CoordinateRing W.FunctionField a₁ /
        algebraMap W.CoordinateRing W.FunctionField b₁ =
      algebraMap W.CoordinateRing W.FunctionField a₂ /
        algebraMap W.CoordinateRing W.FunctionField b₂)
    {x y : K} (h : W.Equation x y)
    (hev₁ : evQ W x y h b₁ ≠ 0) (hev₂ : evQ W x y h b₂ ≠ 0) :
    evQ W x y h a₁ / evQ W x y h b₁ = evQ W x y h a₂ / evQ W x y h b₂ := by
  have hL₁ : algebraMap W.CoordinateRing W.FunctionField b₁ ≠ 0 := by
    intro h0; exact hb₁ (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hL₂ : algebraMap W.CoordinateRing W.FunctionField b₂ ≠ 0 := by
    intro h0; exact hb₂ (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hmul : a₁ * b₂ = a₂ * b₁ := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hL₁ hL₂).mp heq
  have hevmul : evQ W x y h a₁ * evQ W x y h b₂ = evQ W x y h a₂ * evQ W x y h b₁ := by
    rw [← map_mul, ← map_mul, hmul]
  exact (div_eq_div_iff hev₁ hev₂).mpr hevmul

private lemma exists_bad_of_ne_zero (W : Affine K) (r : W.CoordinateRing) (hr : r ≠ 0) :
    ∃ B : Finset K, ∀ (x y : K) (h : W.Equation x y), x ∉ B → evQ W x y h r ≠ 0 := by
  refine ⟨(normPoly W r).roots.toFinset, fun x y h hx hev => hx ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (normPoly_ne_zero W hr)]
  exact normPoly_eval_eq_zero_of_evQ_eq_zero W h hev

private lemma algebraMap_mk_C_C (W : Affine K) (c : K) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap K W.FunctionField c := rfl

private lemma spec_step_tangent (W : Affine K) [W.IsElliptic]
    {ak bk ck dk : W.CoordinateRing} {Bk : Finset K}
    (hbk : bk ≠ 0) (hdk : dk ≠ 0)
    {uk vk : W.FunctionField} (huk : (W.baseChange W.FunctionField).Nonsingular uk vk)
    (huk_eq : uk = algebraMap W.CoordinateRing W.FunctionField ak /
        algebraMap W.CoordinateRing W.FunctionField bk)
    (hvk_eq : vk = algebraMap W.CoordinateRing W.FunctionField ck /
        algebraMap W.CoordinateRing W.FunctionField dk)
    (hux : uk = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
    (hvy : vk ≠ (W.baseChange W.FunctionField).negY
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)))
    {k : ℕ}
    (hBk : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ Bk →
      evQ W x y h.1 bk ≠ 0 ∧ evQ W x y h.1 dk ≠ 0 ∧
      ∃ h', k • Point.some x y h =
        Point.some (evQ W x y h.1 ak / evQ W x y h.1 bk)
          (evQ W x y h.1 ck / evQ W x y h.1 dk) h') :
    let X_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))
    let Y_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)
    let u := (W.baseChange W.FunctionField).addX uk X_L
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    let v := (W.baseChange W.FunctionField).addY uk X_L vk
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    ∃ (a b c d : W.CoordinateRing) (B : Finset K),
      b ≠ 0 ∧ d ≠ 0 ∧
      u = algebraMap W.CoordinateRing W.FunctionField a /
          algebraMap W.CoordinateRing W.FunctionField b ∧
      v = algebraMap W.CoordinateRing W.FunctionField c /
          algebraMap W.CoordinateRing W.FunctionField d ∧
      ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
        evQ W x y h.1 b ≠ 0 ∧ evQ W x y h.1 d ≠ 0 ∧
        ∃ h', (k + 1) • Point.some x y h =
          Point.some (evQ W x y h.1 a / evQ W x y h.1 b)
            (evQ W x y h.1 c / evQ W x y h.1 d) h' := by
  intro X_L Y_L u v
  set X_R : W.CoordinateRing := CoordinateRing.mk W (C X)
  set Y_R : W.CoordinateRing := CoordinateRing.mk W Y
  set φ := algebraMap W.CoordinateRing W.FunctionField
  set ψ := algebraMap K W.FunctionField
  have hvkY : vk = Y_L :=
    WeierstrassCurve.Affine.Y_eq_of_Y_ne huk.1 (generic_point_nonsingular W).1 hux hvy
  set py_R : W.CoordinateRing :=
    2 * Y_R + CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))
  set px_R : W.CoordinateRing :=
    CoordinateRing.mk W (C (3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)) -
      CoordinateRing.mk W (C (C W.a₁)) * Y_R
  have hpy_L : φ py_R = Y_L - (W.baseChange W.FunctionField).negY X_L Y_L := by
    rw [WeierstrassCurve.Affine.negY]
    change φ (2 * Y_R + CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))) =
      Y_L - (-Y_L - ψ W.a₁ * X_L - ψ W.a₃)
    simp only [map_add, map_mul, map_ofNat]
    change 2 * Y_L + (ψ W.a₁ * X_L + ψ W.a₃) = Y_L - (-Y_L - ψ W.a₁ * X_L - ψ W.a₃)
    ring
  have hpx_L : φ px_R = 3 * X_L ^ 2 + 2 * ψ W.a₂ * X_L + ψ W.a₄ - ψ W.a₁ * Y_L := by
    change φ (CoordinateRing.mk W (C (3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)) -
      CoordinateRing.mk W (C (C W.a₁)) * Y_R) = _
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    change 3 * X_L ^ 2 + (2 * ψ W.a₂) * X_L + ψ W.a₄ - ψ W.a₁ * Y_L = _
    ring
  have hpyR_ne : py_R ≠ 0 := by
    intro h0
    apply hvy
    rw [hvkY]
    have h1 := congrArg φ h0
    rw [map_zero, hpy_L, sub_eq_zero] at h1
    exact h1
  obtain ⟨Bpy, hBpy⟩ := exists_bad_of_ne_zero W py_R hpyR_ne
  have hslope_L : (W.baseChange W.FunctionField).slope uk X_L vk Y_L = φ px_R / φ py_R := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hux hvy, hux, hvkY, hpy_L]
    congr 1
    exact hpx_L.symm
  let a_new : W.CoordinateRing :=
    px_R ^ 2 + CoordinateRing.mk W (C (C W.a₁)) * px_R * py_R -
      (CoordinateRing.mk W (C (C W.a₂)) + 2 * X_R) * py_R ^ 2
  let b_new : W.CoordinateRing := py_R ^ 2
  let c_new : W.CoordinateRing :=
    -(px_R * (a_new - X_R * b_new) + Y_R * py_R * b_new) -
      CoordinateRing.mk W (C (C W.a₁)) * a_new * py_R -
      CoordinateRing.mk W (C (C W.a₃)) * py_R ^ 3
  let d_new : W.CoordinateRing := py_R ^ 3
  have hb_ne : b_new ≠ 0 := pow_ne_zero 2 hpyR_ne
  have hd_ne : d_new ≠ 0 := pow_ne_zero 3 hpyR_ne
  have hpyL_ne : φ py_R ≠ 0 := by
    intro h0; exact hpyR_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hu_frac : u = φ a_new / φ b_new := by
    dsimp only [u]
    rw [WeierstrassCurve.Affine.addX, hslope_L, hux]
    change (φ px_R / φ py_R) ^ 2 + ψ W.a₁ * (φ px_R / φ py_R) - ψ W.a₂ - X_L - X_L =
      φ a_new / φ b_new
    simp only [a_new, b_new, map_sub, map_add, map_mul, map_pow, map_ofNat]
    change (φ px_R / φ py_R) ^ 2 + ψ W.a₁ * (φ px_R / φ py_R) - ψ W.a₂ - X_L - X_L =
      (φ px_R ^ 2 + ψ W.a₁ * φ px_R * φ py_R - (ψ W.a₂ + 2 * X_L) * φ py_R ^ 2) / φ py_R ^ 2
    field_simp [hpyL_ne]
    ring
  have hv_frac : v = φ c_new / φ d_new := by
    dsimp only [v]
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    change -((W.baseChange W.FunctionField).slope uk X_L vk Y_L * (u - uk) + vk) -
      ψ W.a₁ * u - ψ W.a₃ = φ c_new / φ d_new
    rw [hu_frac, hslope_L, hux, hvkY]
    simp only [c_new, d_new, b_new, map_sub, map_neg, map_add, map_mul, map_pow]
    change -(φ px_R / φ py_R * (φ a_new / φ py_R ^ 2 - X_L) + Y_L) -
      ψ W.a₁ * (φ a_new / φ py_R ^ 2) - ψ W.a₃ =
      (-(φ px_R * (φ a_new - X_L * φ py_R ^ 2) + Y_L * φ py_R * φ py_R ^ 2) -
        ψ W.a₁ * φ a_new * φ py_R - ψ W.a₃ * φ py_R ^ 3) / φ py_R ^ 3
    field_simp [hpyL_ne]
  refine ⟨a_new, b_new, c_new, d_new, Bk ∪ Bpy, hb_ne, hd_ne, hu_frac, hv_frac, ?_⟩
  intro x y h hx
  have hxBk : x ∉ Bk := fun hm => hx (Finset.mem_union_left _ hm)
  have hxBpy : x ∉ Bpy := fun hm => hx (Finset.mem_union_right _ hm)
  obtain ⟨hb_ev, hd_ev, h', hkQ⟩ := hBk x y h hxBk
  have hpy_ev_ne : evQ W x y h.1 py_R ≠ 0 := hBpy x y h.1 hxBpy
  have hpy_ev_val : evQ W x y h.1 py_R = y - W.negY x y := by
    simp only [py_R, Y_R, map_add, map_mul, map_ofNat, evQ_mk_C, evQ_mk_Y,
      eval_C, eval_X, WeierstrassCurve.Affine.negY]
    ring
  have hpx_ev_val : evQ W x y h.1 px_R = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    simp only [px_R, Y_R, map_sub, map_add, map_mul, map_pow, map_ofNat, evQ_mk_C, evQ_mk_Y,
      eval_C, eval_X]
  have hux_ev : evQ W x y h.1 ak / evQ W x y h.1 bk = x := by
    have h1 := spec_div_eq W (a₂ := X_R) (b₂ := 1) hbk one_ne_zero
      (by rw [← huk_eq, hux, map_one, div_one]) h.1 hb_ev (by simp)
    rw [map_one, div_one] at h1
    rw [h1, evQ_mk_C, eval_X]
  have hvy_ev : evQ W x y h.1 ck / evQ W x y h.1 dk = y := by
    have h1 := spec_div_eq W (a₂ := Y_R) (b₂ := 1) hdk one_ne_zero
      (by rw [← hvk_eq, hvkY, map_one, div_one]) h.1 hd_ev (by simp)
    rw [map_one, div_one] at h1
    rw [h1, evQ_mk_Y]
  have hy_ne : y ≠ W.negY x y := sub_ne_zero.mp (hpy_ev_val ▸ hpy_ev_ne)
  refine ⟨by simp [b_new, hpy_ev_ne], by simp [d_new, hpy_ev_ne], ?_⟩
  rw [add_nsmul, one_nsmul, hkQ]
  have haddQ := Point.add_of_Y_ne (h₁ := h') (h₂ := h) (by rwa [hvy_ev])
  rw [haddQ]
  have ha_eq : W.addX (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 a_new / evQ W x y h.1 b_new := by
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne hux_ev
      (by rwa [hvy_ev]), hux_ev, hvy_ev, ← hpx_ev_val, ← hpy_ev_val]
    simp only [a_new, b_new, X_R, map_sub, map_add, map_mul, map_pow, map_ofNat,
      evQ_mk_C, eval_C, eval_X]
    field_simp [hpy_ev_ne]
    ring
  have hc_eq : W.addY (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (evQ W x y h.1 ck / evQ W x y h.1 dk)
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 c_new / evQ W x y h.1 d_new := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne hux_ev (by rwa [hvy_ev]),
      hux_ev, hvy_ev, ← hpx_ev_val, ← hpy_ev_val]
    simp only [c_new, d_new, a_new, b_new, X_R, Y_R, map_sub, map_neg, map_add, map_mul,
      map_pow, map_ofNat, evQ_mk_C, evQ_mk_Y, eval_C, eval_X]
    field_simp [hpy_ev_ne]
    ring
  refine ⟨by
    rw [← ha_eq, ← hc_eq]
    exact W.nonsingular_add h' h (fun h0 => by rw [hvy_ev] at h0; exact hy_ne h0.2), ?_⟩
  congr 1

private lemma spec_step_secant (W : Affine K) [W.IsElliptic]
    {ak bk ck dk : W.CoordinateRing} {Bk : Finset K}
    (hbk : bk ≠ 0) (hdk : dk ≠ 0)
    {uk vk : W.FunctionField}
    (huk_eq : uk = algebraMap W.CoordinateRing W.FunctionField ak /
        algebraMap W.CoordinateRing W.FunctionField bk)
    (hvk_eq : vk = algebraMap W.CoordinateRing W.FunctionField ck /
        algebraMap W.CoordinateRing W.FunctionField dk)
    (hux : uk ≠ algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
    {k : ℕ}
    (hBk : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ Bk →
      evQ W x y h.1 bk ≠ 0 ∧ evQ W x y h.1 dk ≠ 0 ∧
      ∃ h', k • Point.some x y h =
        Point.some (evQ W x y h.1 ak / evQ W x y h.1 bk)
          (evQ W x y h.1 ck / evQ W x y h.1 dk) h') :
    let X_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))
    let Y_L := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)
    let u := (W.baseChange W.FunctionField).addX uk X_L
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    let v := (W.baseChange W.FunctionField).addY uk X_L vk
      ((W.baseChange W.FunctionField).slope uk X_L vk Y_L)
    ∃ (a b c d : W.CoordinateRing) (B : Finset K),
      b ≠ 0 ∧ d ≠ 0 ∧
      u = algebraMap W.CoordinateRing W.FunctionField a /
          algebraMap W.CoordinateRing W.FunctionField b ∧
      v = algebraMap W.CoordinateRing W.FunctionField c /
          algebraMap W.CoordinateRing W.FunctionField d ∧
      ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
        evQ W x y h.1 b ≠ 0 ∧ evQ W x y h.1 d ≠ 0 ∧
        ∃ h', (k + 1) • Point.some x y h =
          Point.some (evQ W x y h.1 a / evQ W x y h.1 b)
            (evQ W x y h.1 c / evQ W x y h.1 d) h' := by
  intro X_L Y_L u v
  set X_R : W.CoordinateRing := CoordinateRing.mk W (C X)
  set Y_R : W.CoordinateRing := CoordinateRing.mk W Y
  set φ := algebraMap W.CoordinateRing W.FunctionField
  set ψ := algebraMap K W.FunctionField
  have hbkL : φ bk ≠ 0 := by
    intro h0; exact hbk (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hdkL : φ dk ≠ 0 := by
    intro h0; exact hdk (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  let dx_R : W.CoordinateRing := ak - X_R * bk
  have hdx_ne : dx_R ≠ 0 := by
    intro h0
    apply hux
    rw [huk_eq]
    have h1 := congrArg φ h0
    simp only [dx_R, map_sub, map_mul, map_zero] at h1
    exact (div_eq_iff hbkL).mpr (sub_eq_zero.mp h1)
  obtain ⟨Bdx, hBdx⟩ := exists_bad_of_ne_zero W dx_R hdx_ne
  let sNum : W.CoordinateRing := (ck - Y_R * dk) * bk
  let sDen : W.CoordinateRing := dx_R * dk
  have hsDen_ne : sDen ≠ 0 := mul_ne_zero hdx_ne hdk
  have hsDen_L : φ sDen ≠ 0 := by
    intro h0; exact hsDen_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
  have hslope_L : (W.baseChange W.FunctionField).slope uk X_L vk Y_L = φ sNum / φ sDen := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hux, huk_eq, hvk_eq]
    have hsub_ne : φ ak / φ bk - X_L ≠ 0 := sub_ne_zero.mpr (huk_eq ▸ hux)
    simp only [sNum, sDen, dx_R, map_mul, map_sub]
    change (φ ck / φ dk - Y_L) / (φ ak / φ bk - X_L) =
      (φ ck - Y_L * φ dk) * φ bk / ((φ ak - X_L * φ bk) * φ dk)
    field_simp [hbkL, hdkL, hsub_ne]
  let a_new : W.CoordinateRing :=
    (sNum ^ 2 + CoordinateRing.mk W (C (C W.a₁)) * sNum * sDen -
      (CoordinateRing.mk W (C (C W.a₂)) + X_R) * sDen ^ 2) * bk - ak * sDen ^ 2
  let b_new : W.CoordinateRing := sDen ^ 2 * bk
  let c_new : W.CoordinateRing :=
    -(sNum * (a_new * bk - ak * b_new) * dk + ck * sDen * b_new * bk) -
      CoordinateRing.mk W (C (C W.a₁)) * a_new * sDen * bk * dk -
      CoordinateRing.mk W (C (C W.a₃)) * b_new * sDen * bk * dk
  let d_new : W.CoordinateRing := b_new * sDen * bk * dk
  have hb_ne : b_new ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsDen_ne) hbk
  have hd_ne : d_new ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb_ne hsDen_ne) hbk) hdk
  have hu_frac : u = φ a_new / φ b_new := by
    dsimp only [u]
    rw [WeierstrassCurve.Affine.addX, hslope_L, huk_eq]
    change (φ sNum / φ sDen) ^ 2 + ψ W.a₁ * (φ sNum / φ sDen) - ψ W.a₂ -
      φ ak / φ bk - X_L = φ a_new / φ b_new
    simp only [a_new, b_new, map_sub, map_add, map_mul, map_pow]
    change (φ sNum / φ sDen) ^ 2 + ψ W.a₁ * (φ sNum / φ sDen) - ψ W.a₂ -
      φ ak / φ bk - X_L =
      ((φ sNum ^ 2 + ψ W.a₁ * φ sNum * φ sDen - (ψ W.a₂ + X_L) * φ sDen ^ 2) * φ bk -
        φ ak * φ sDen ^ 2) / (φ sDen ^ 2 * φ bk)
    field_simp [hsDen_L, hbkL]
    ring
  have hv_frac : v = φ c_new / φ d_new := by
    dsimp only [v]
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    change -((W.baseChange W.FunctionField).slope uk X_L vk Y_L * (u - uk) + vk) -
      ψ W.a₁ * u - ψ W.a₃ = φ c_new / φ d_new
    rw [hu_frac, hslope_L, huk_eq, hvk_eq]
    have hφC (c : K) : φ (CoordinateRing.mk W (C (C c))) = ψ c := rfl
    simp only [c_new, d_new, map_sub, map_neg, map_add, map_mul, hφC]
    have hbL : φ b_new ≠ 0 := by
      intro h0; exact hb_ne (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
    field_simp [hsDen_L, hbkL, hdkL, hbL]
  refine ⟨a_new, b_new, c_new, d_new, Bk ∪ Bdx, hb_ne, hd_ne, hu_frac, hv_frac, ?_⟩
  intro x y h hx
  have hxBk : x ∉ Bk := fun hm => hx (Finset.mem_union_left _ hm)
  have hxBdx : x ∉ Bdx := fun hm => hx (Finset.mem_union_right _ hm)
  obtain ⟨hb_ev, hd_ev, h', hkQ⟩ := hBk x y h hxBk
  have hdx_ev_ne : evQ W x y h.1 dx_R ≠ 0 := hBdx x y h.1 hxBdx
  have hsDen_ev_ne : evQ W x y h.1 sDen ≠ 0 := by
    simp only [sDen, map_mul]
    exact mul_ne_zero hdx_ev_ne hd_ev
  have hux_ev_ne : evQ W x y h.1 ak / evQ W x y h.1 bk ≠ x := by
    intro hEq'
    apply hdx_ev_ne
    simp only [dx_R, X_R, map_sub, map_mul, evQ_mk_C, eval_X]
    have := (div_eq_iff hb_ev).mp hEq'
    linear_combination this
  have hslope_ev : W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (evQ W x y h.1 ck / evQ W x y h.1 dk) y =
      evQ W x y h.1 sNum / evQ W x y h.1 sDen := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hux_ev_ne]
    have hsub_ne : evQ W x y h.1 ak / evQ W x y h.1 bk - x ≠ 0 :=
      sub_ne_zero.mpr hux_ev_ne
    simp only [sNum, sDen, dx_R, X_R, Y_R, map_mul, map_sub, evQ_mk_C, evQ_mk_Y, eval_X]
    field_simp [hb_ev, hd_ev, hdx_ev_ne, hsub_ne]
  have hb_new_ev : evQ W x y h.1 b_new ≠ 0 := by
    simp only [b_new, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero 2 hsDen_ev_ne) hb_ev
  have hd_new_ev : evQ W x y h.1 d_new ≠ 0 := by
    simp only [d_new, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb_new_ev hsDen_ev_ne) hb_ev) hd_ev
  refine ⟨hb_new_ev, hd_new_ev, ?_⟩
  rw [add_nsmul, one_nsmul, hkQ, Point.add_of_X_ne hux_ev_ne]
  have ha_eq : W.addX (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 a_new / evQ W x y h.1 b_new := by
    rw [WeierstrassCurve.Affine.addX, hslope_ev]
    simp only [a_new, b_new, X_R, map_sub, map_add, map_mul, map_pow, evQ_mk_C, eval_C, eval_X]
    field_simp [hsDen_ev_ne, hb_ev]
    ring
  have hc_eq : W.addY (evQ W x y h.1 ak / evQ W x y h.1 bk) x
      (evQ W x y h.1 ck / evQ W x y h.1 dk)
      (W.slope (evQ W x y h.1 ak / evQ W x y h.1 bk) x
        (evQ W x y h.1 ck / evQ W x y h.1 dk) y) =
      evQ W x y h.1 c_new / evQ W x y h.1 d_new := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha_eq, hslope_ev]
    simp only [c_new, d_new, map_sub, map_neg, map_add, map_mul, evQ_mk_C, eval_C]
    field_simp [hsDen_ev_ne, hb_ev, hd_ev, hb_new_ev]
  refine ⟨by rw [← ha_eq, ← hc_eq]; exact W.nonsingular_add h' h (fun h0 => hux_ev_ne h0.1), ?_⟩
  congr 1

private lemma spec_nsmul (W : Affine K) [W.IsElliptic] :
    let G_pt : (W.baseChange W.FunctionField).Point :=
      Point.some
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
        (generic_point_nonsingular W)
    ∀ k : ℕ,
      (k • G_pt = 0 →
        ∃ B : Finset K, ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
          k • Point.some x y h = 0) ∧
      (∀ u v hu, k • G_pt = Point.some u v hu →
        ∃ (a b c d : W.CoordinateRing) (B : Finset K),
          b ≠ 0 ∧ d ≠ 0 ∧
          u = algebraMap W.CoordinateRing W.FunctionField a /
              algebraMap W.CoordinateRing W.FunctionField b ∧
          v = algebraMap W.CoordinateRing W.FunctionField c /
              algebraMap W.CoordinateRing W.FunctionField d ∧
          ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
            evQ W x y h.1 b ≠ 0 ∧ evQ W x y h.1 d ≠ 0 ∧
            ∃ h', k • Point.some x y h =
              Point.some (evQ W x y h.1 a / evQ W x y h.1 b)
                (evQ W x y h.1 c / evQ W x y h.1 d) h') := by
  intro G_pt k
  induction k with
  | zero =>
    constructor
    · intro _; exact ⟨∅, fun x y h _ => zero_nsmul _⟩
    · intro u v hu h0
      rw [zero_nsmul] at h0
      exact (Point.some_ne_zero hu h0.symm).elim
  | succ k ih =>
    set X_R : W.CoordinateRing := CoordinateRing.mk W (C X)
    set Y_R : W.CoordinateRing := CoordinateRing.mk W Y
    set X_L : W.FunctionField := algebraMap W.CoordinateRing W.FunctionField X_R
    set Y_L : W.FunctionField := algebraMap W.CoordinateRing W.FunctionField Y_R
    cases hk : k • G_pt with
    | zero =>
      obtain ⟨Bk, hBk⟩ := ih.1 hk
      have hsucc : (k + 1) • G_pt = G_pt := by
        rw [add_nsmul, hk, ← Point.zero_def, zero_add, one_nsmul]
      constructor
      · intro h0; rw [hsucc] at h0; exact (Point.some_ne_zero _ h0).elim
      · intro u v hu hEq
        rw [hsucc] at hEq
        have huX : u = X_L := (Point.some.inj hEq).1.symm
        have hvY : v = Y_L := (Point.some.inj hEq).2.symm
        refine ⟨X_R, 1, Y_R, 1, Bk, one_ne_zero, one_ne_zero, by simp [huX, X_L],
          by simp [hvY, Y_L], fun x y h hx => ?_⟩
        have hXev : evQ W x y h.1 X_R / evQ W x y h.1 1 = x := by
          rw [map_one, div_one, evQ_mk_C, eval_X]
        have hYev : evQ W x y h.1 Y_R / evQ W x y h.1 1 = y := by
          rw [map_one, div_one, evQ_mk_Y]
        refine ⟨by simp, by simp, by rw [hXev, hYev]; exact h, ?_⟩
        rw [add_nsmul, hBk x y h hx, zero_add, one_nsmul]
        simp only [hXev, hYev]
    | some uk vk huk =>
      obtain ⟨ak, bk, ck, dk, Bk, hbk, hdk, huk_eq, hvk_eq, hBk⟩ := ih.2 uk vk huk hk
      by_cases hux : uk = X_L
      · by_cases hvy : vk = (W.baseChange W.FunctionField).negY X_L Y_L
        · have hsucc0 : (k + 1) • G_pt = 0 := by
            rw [add_nsmul, one_nsmul, hk]
            exact Point.add_of_Y_eq hux hvy
          constructor
          · intro _
            refine ⟨Bk, fun x y h hx => ?_⟩
            obtain ⟨hb_ev, hd_ev, h', hkQ⟩ := hBk x y h hx
            have hux_ev : evQ W x y h.1 ak / evQ W x y h.1 bk = x := by
              have h1 := spec_div_eq W (a₂ := X_R) (b₂ := 1) hbk one_ne_zero
                (by rw [← huk_eq, hux, map_one, div_one]) h.1 hb_ev (by simp)
              rw [map_one, div_one, evQ_mk_C, eval_X] at h1
              exact h1
            have hneg_R : algebraMap W.CoordinateRing W.FunctionField
                (CoordinateRing.mk W W.negPolynomial) =
                (W.baseChange W.FunctionField).negY X_L Y_L := by
              unfold WeierstrassCurve.Affine.negPolynomial
              rw [WeierstrassCurve.Affine.negY]
              simp only [map_sub, map_neg, map_add, map_mul, algebraMap_mk_C_C]
              change -Y_L - (algebraMap K W.FunctionField W.a₁ * X_L +
                algebraMap K W.FunctionField W.a₃) =
                -Y_L - algebraMap K W.FunctionField W.a₁ * X_L - algebraMap K W.FunctionField W.a₃
              ring
            have hvy_ev : evQ W x y h.1 ck / evQ W x y h.1 dk = W.negY x y := by
              have h1 := spec_div_eq W (a₂ := CoordinateRing.mk W W.negPolynomial) (b₂ := 1)
                hdk one_ne_zero
                (by rw [← hvk_eq, hvy, ← hneg_R, map_one, div_one]) h.1 hd_ev (by simp)
              rw [map_one, div_one] at h1
              rw [h1]
              unfold WeierstrassCurve.Affine.negPolynomial
              simp only [map_sub, map_neg, evQ_mk_Y, evQ_mk_C, eval_add, eval_mul, eval_C, eval_X,
                WeierstrassCurve.Affine.negY]
              ring
            rw [add_nsmul, one_nsmul, hkQ]
            exact Point.add_of_Y_eq hux_ev hvy_ev
          · intro u v hu hEq
            rw [hsucc0] at hEq
            exact (Point.some_ne_zero hu hEq.symm).elim
        · have hsucc_some : (k + 1) • G_pt =
              Point.some ((W.baseChange W.FunctionField).addX uk X_L
                ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
              ((W.baseChange W.FunctionField).addY uk X_L vk
                ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
              ((W.baseChange W.FunctionField).nonsingular_add huk
                (generic_point_nonsingular W) (fun h => hvy h.2)) := by
            rw [add_nsmul, one_nsmul, hk]
            exact Point.add_of_Y_ne hvy
          constructor
          · intro h0; rw [hsucc_some] at h0; exact (Point.some_ne_zero _ h0).elim
          · intro u v hu hEq
            rw [hsucc_some] at hEq
            have hu_eq := (Point.some.inj hEq).1.symm
            have hv_eq := (Point.some.inj hEq).2.symm
            rw [hu_eq, hv_eq]
            exact spec_step_tangent W hbk hdk huk huk_eq hvk_eq hux hvy hBk
      · have hsucc_some : (k + 1) • G_pt =
            Point.some ((W.baseChange W.FunctionField).addX uk X_L
              ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
            ((W.baseChange W.FunctionField).addY uk X_L vk
              ((W.baseChange W.FunctionField).slope uk X_L vk Y_L))
            ((W.baseChange W.FunctionField).nonsingular_add huk
              (generic_point_nonsingular W) (fun h => hux h.1)) := by
          rw [add_nsmul, one_nsmul, hk]
          exact Point.add_of_X_ne hux
        constructor
        · intro h0; rw [hsucc_some] at h0; exact (Point.some_ne_zero _ h0).elim
        · intro u v hu hEq
          rw [hsucc_some] at hEq
          have hu_eq := (Point.some.inj hEq).1.symm
          have hv_eq := (Point.some.inj hEq).2.symm
          rw [hu_eq, hv_eq]
          exact spec_step_secant W hbk hdk huk_eq hvk_eq hux hBk

end CoordRing

section MainSurj

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private lemma nsmul_surj (W : Affine K) [W.IsElliptic] (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun Q : W.Point => n • Q) := by
  have : Infinite W.Point := infinite_point W
  let G_pt : (W.baseChange W.FunctionField).Point :=
    Point.some
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)))
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      (generic_point_nonsingular W)
  have finite_of_finset_x : ∀ B : Finset K,
      {P : W.Point | P = 0 ∨ ∃ x ∈ B, ∃ y h, P = Point.some x y h}.Finite := by
    intro B
    refine (Set.finite_singleton (0 : W.Point)).union ?_
    have hsub : {P : W.Point | ∃ x ∈ B, ∃ y h, P = Point.some x y h} ⊆
        ⋃ x ∈ (B : Set K),
          let y := (exists_y_equation W x).choose
          let h := W.equation_iff_nonsingular.mp (exists_y_equation W x).choose_spec
          ({Point.some x y h, -Point.some x y h} : Set W.Point) := by
      rintro P ⟨x, hx, y, h, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨x, hx, ?_⟩
      exact Point.X_eq_iff.mp rfl
    exact (B.finite_toSet.biUnion fun x _ =>
      (Set.finite_singleton _).insert _).subset hsub
  have hspec := spec_nsmul W n
  cases hnG : n • G_pt with
  | zero =>
    obtain ⟨B, hB⟩ := hspec.1 hnG
    let H : AddSubgroup W.Point :=
      (nsmulAddMonoidHom n : W.Point →+ W.Point).ker
    have hcompl : ((H : Set W.Point)ᶜ).Finite := by
      apply (finite_of_finset_x B).subset
      intro P hP
      cases P with
      | zero => exact Or.inl rfl
      | some x y h =>
        right
        by_contra hx
        push Not at hx
        have hxB : x ∉ B := fun hm => hx x hm y h rfl
        exact hP (hB x y h hxB)
    have htop := addSubgroup_eq_top_of_compl_finite H hcompl
    obtain ⟨Q, hQ⟩ := exists_nsmul_ne_zero W n hn
    have hmem : Q ∈ H := by rw [htop]; trivial
    exact (hQ hmem).elim
  | some u v hu =>
    obtain ⟨a, b, c, d, B₀, hb, hd, hu_eq, hv_eq, hB₀⟩ := hspec.2 u v hu hnG
    let σL : W.FunctionField ≃ₐ[K] W.FunctionField :=
      IsFractionRing.algEquivOfAlgEquiv (invAlgEquiv W)
    have hσL : ∀ r : W.CoordinateRing,
        σL (algebraMap W.CoordinateRing W.FunctionField r) =
          algebraMap W.CoordinateRing W.FunctionField (invHom W r) := fun r =>
      IsFractionRing.algEquivOfAlgEquiv_algebraMap (invAlgEquiv W) r
    have hmapG : Point.map (W' := W) σL.toAlgHom G_pt = -G_pt := by
      dsimp only [G_pt]
      rw [Point.map_some, Point.neg_some, Point.some.injEq]
      refine ⟨?_, ?_⟩
      · rw [AlgEquiv.coe_toAlgHom, hσL, invHom_mk_C]
      · rw [AlgEquiv.coe_toAlgHom, hσL, invHom_mk_Y, WeierstrassCurve.Affine.negY]
        unfold WeierstrassCurve.Affine.negPolynomial
        simp only [map_sub, map_neg, map_add, map_mul, algebraMap_mk_C_C]
        change -algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) -
          (algebraMap K W.FunctionField W.a₁ *
            algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) +
            algebraMap K W.FunctionField W.a₃) =
          -algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y) -
            algebraMap K W.FunctionField W.a₁ *
              algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X)) -
            algebraMap K W.FunctionField W.a₃
        ring
    have hmap_nG : Point.map (W' := W) σL.toAlgHom (n • G_pt) = -(n • G_pt) := by
      rw [map_nsmul, hmapG, smul_neg]
    have hu_fix : σL u = u := by
      rw [hnG, Point.map_some, Point.neg_some, Point.some.injEq] at hmap_nG
      simpa only [AlgEquiv.coe_toAlgHom] using hmap_nG.1
    obtain ⟨U₀, V₀, hV₀_ne, hu_UV₀⟩ := exists_poly_ratio_of_fixed W σL hσL hu_fix
    let g : K[X] := EuclideanDomain.gcd U₀ V₀
    have hg_ne : g ≠ 0 := fun h0 => hV₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    obtain ⟨U, hU_eq⟩ := EuclideanDomain.gcd_dvd_left U₀ V₀
    obtain ⟨V, hV_eq⟩ := EuclideanDomain.gcd_dvd_right U₀ V₀
    have hV_ne : V ≠ 0 := fun h0 => hV₀_ne (by rw [hV_eq, h0, mul_zero])
    have hcop : IsCoprime U V := by
      obtain ⟨s, t, hst⟩ : ∃ s t : K[X], s * U₀ + t * V₀ = g :=
        ⟨EuclideanDomain.gcdA U₀ V₀, EuclideanDomain.gcdB U₀ V₀,
          by rw [mul_comm _ U₀, mul_comm _ V₀]; exact (EuclideanDomain.gcd_eq_gcd_ab U₀ V₀).symm⟩
      refine ⟨s, t, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (s * U + t * V) = s * (g * U) + t * (g * V) := by ring
        _ = s * U₀ + t * V₀ := by rw [← hU_eq, ← hV_eq]
        _ = g := hst
        _ = g * 1 := (mul_one g).symm
    have hL_ne_of_poly : ∀ P : K[X], P ≠ 0 →
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C P)) ≠ 0 :=
      fun P hP h0 => mk_C_ne_zero W hP
        (IsFractionRing.injective W.CoordinateRing W.FunctionField (by rwa [map_zero]))
    have hgL_ne := hL_ne_of_poly g hg_ne
    have hVL_ne := hL_ne_of_poly V hV_ne
    have hV_R_ne := mk_C_ne_zero W hV_ne
    have hu_UV : u = algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C U)) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C V)) := by
      have hU_eq' : U₀ = g * U := hU_eq
      have hV_eq' : V₀ = g * V := hV_eq
      rw [hu_UV₀, hU_eq', hV_eq']
      simp only [map_mul]
      field_simp [hgL_ne, hVL_ne]
    let B : Finset K := B₀ ∪ V.roots.toFinset
    have hB_spec : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
        V.eval x ≠ 0 ∧ ∃ y' h', n • Point.some x y h = Point.some (U.eval x / V.eval x) y' h' := by
      intro x y h hx
      have hx₀ : x ∉ B₀ := fun hm => hx (Finset.mem_union_left _ hm)
      have hxV : x ∉ V.roots.toFinset := fun hm => hx (Finset.mem_union_right _ hm)
      have hVx : V.eval x ≠ 0 := by
        intro h0; exact hxV (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hV_ne).mpr h0))
      obtain ⟨hb_ev, _, h', hnQ⟩ := hB₀ x y h hx₀
      have hdiv := spec_div_eq W hb hV_R_ne (by rw [← hu_eq, hu_UV]) h.1 hb_ev
        (by rw [evQ_mk_C]; exact hVx)
      rw [evQ_mk_C, evQ_mk_C] at hdiv
      refine ⟨hVx, _, by rwa [← hdiv], ?_⟩
      rw [hnQ]
      congr 1
    have hnonconst : 1 ≤ U.natDegree ∨ 1 ≤ V.natDegree := by
      by_contra hconst
      push Not at hconst
      have hUd : U.natDegree = 0 := by omega
      have hVd : V.natDegree = 0 := by omega
      obtain ⟨cU, rfl⟩ := Polynomial.natDegree_eq_zero.mp hUd
      obtain ⟨cV, rfl⟩ := Polynomial.natDegree_eq_zero.mp hVd
      let c₀ : K := cU / cV
      obtain ⟨yc, hEqc⟩ := exists_y_equation W c₀
      let Pc : W.Point := Point.some c₀ yc (W.equation_iff_nonsingular.mp hEqc)
      let S : Set W.Point := {Q | n • Q = Pc ∨ n • Q = -Pc}
      have hS_compl : Sᶜ.Finite := by
        apply (finite_of_finset_x B).subset
        intro Q hQ
        cases Q with
        | zero => exact Or.inl rfl
        | some x y h =>
          right
          by_contra hx
          push Not at hx
          have hxB : x ∉ B := fun hm => hx x hm y h rfl
          obtain ⟨_, y', h', hnQ⟩ := hB_spec x y h hxB
          apply hQ
          show n • Point.some x y h = Pc ∨ n • Point.some x y h = -Pc
          rw [hnQ]
          simp only [eval_C]
          exact Point.X_eq_iff.mp rfl
      have hS_inf : S.Infinite := by
        intro hSf
        exact Set.infinite_univ (by rw [← Set.union_compl_self S]; exact hSf.union hS_compl)
      have hall3 : ∀ P : W.Point, n • P = 0 ∨ n • P = Pc + Pc ∨ n • P = -(Pc + Pc) := by
        intro P
        have hcoset : ((fun Q : W.Point => P + Q) '' S).Infinite :=
          hS_inf.image (add_right_injective P).injOn
        have hnot : ¬ ((fun Q : W.Point => P + Q) '' S) ⊆ Sᶜ := fun hsub =>
          hcoset (hS_compl.subset hsub)
        rw [Set.not_subset] at hnot
        obtain ⟨Q₂, ⟨Q₁, hQ₁, rfl⟩, hQ₂⟩ := hnot
        rw [Set.mem_compl_iff, not_not] at hQ₂
        have hP : P = (P + Q₁) - Q₁ := by abel
        have hnP : n • P = n • (P + Q₁) - n • Q₁ := by rw [← smul_sub, ← hP]
        rcases hQ₂ with h2 | h2 <;> rcases hQ₁ with h1 | h1 <;> rw [hnP, h2, h1]
        · left; abel
        · right; left; abel
        · right; right; abel
        · left; abel
      have hall6 : ∀ P : W.Point, (6 * n) • P = 0 := by
        intro P
        have h1 := hall3 P
        have h2 := hall3 (2 • P)
        rw [smul_comm] at h2
        rw [mul_nsmul']
        rcases h1 with h1 | h1 | h1
        · rw [h1, smul_zero]
        · rw [h1] at h2 ⊢
          rcases h2 with h2 | h2 | h2
          · rw [show (6 : ℕ) = 3 * 2 by decide, mul_nsmul', h2, smul_zero]
          · have h0 : Pc + Pc = 0 := by
              have h2' : (Pc + Pc) + (Pc + Pc) = Pc + Pc := by simpa [two_nsmul] using h2
              have hsub := congrArg (fun z => z - (Pc + Pc)) h2'
              simpa [add_sub_cancel_right, sub_self] using hsub
            rw [h0, smul_zero]
          · have h3 : (3 : ℕ) • (Pc + Pc) = 0 := by
              have h2' : (Pc + Pc) + (Pc + Pc) = -(Pc + Pc) := by simpa [two_nsmul] using h2
              rw [show (3 : ℕ) • (Pc + Pc) = ((Pc + Pc) + (Pc + Pc)) + (Pc + Pc) by
                simp [succ_nsmul, add_assoc], h2', neg_add_cancel]
            rw [show (6 : ℕ) = 2 * 3 by decide, mul_nsmul', h3, smul_zero]
        · rw [h1] at h2 ⊢
          rcases h2 with h2 | h2 | h2
          · rw [show (6 : ℕ) = 3 * 2 by decide, mul_nsmul', h2, smul_zero]
          · have h3 : (3 : ℕ) • (-(Pc + Pc)) = 0 := by
              have h2' : -(Pc + Pc) + -(Pc + Pc) = Pc + Pc := by simpa [two_nsmul] using h2
              rw [show (3 : ℕ) • (-(Pc + Pc)) = (-(Pc + Pc) + -(Pc + Pc)) + -(Pc + Pc) by
                simp [succ_nsmul, add_assoc], h2', add_neg_cancel]
            rw [show (6 : ℕ) = 2 * 3 by decide, mul_nsmul', h3, smul_zero]
          · have h0 : -(Pc + Pc) = 0 := by
              have h2' : -(Pc + Pc) + -(Pc + Pc) = -(Pc + Pc) := by simpa [two_nsmul] using h2
              have hsub := congrArg (fun z => z - -(Pc + Pc)) h2'
              simpa [add_sub_cancel_right, sub_self] using hsub
            rw [h0, smul_zero]
      exact (exists_nsmul_ne_zero W (6 * n) (by omega)).elim (fun Q hQ => hQ (hall6 Q))
    let BadX : Finset K :=
      insert 0 (insert (U.leadingCoeff / V.leadingCoeff)
        (B.image (fun x => U.eval x / V.eval x)))
    let img : AddSubgroup W.Point := (nsmulAddMonoidHom n : W.Point →+ W.Point).range
    have hcompl : ((img : Set W.Point)ᶜ).Finite := by
      apply (finite_of_finset_x BadX).subset
      intro P hP
      cases P with
      | zero => exact Or.inl rfl
      | some x₀ y₀ h₀ =>
        right
        by_contra hx₀
        push Not at hx₀
        have hx₀Bad : x₀ ∉ BadX := fun hm => hx₀ x₀ hm y₀ h₀ rfl
        have hx₀_ne0 : x₀ ≠ 0 := fun h =>
          hx₀Bad (by rw [h]; exact Finset.mem_insert_self _ _)
        have hx₀_neLead : x₀ ≠ U.leadingCoeff / V.leadingCoeff := fun h =>
          hx₀Bad (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        let F : K[X] := U - C x₀ * V
        have hFdeg : F.degree ≠ 0 := by
          have h1 : 1 ≤ F.natDegree := by
            by_cases hlt : V.natDegree < U.natDegree
            · have hCV : (C x₀ * V).natDegree < U.natDegree := by
                rw [natDegree_C_mul hx₀_ne0]; exact hlt
              rw [natDegree_sub_eq_left_of_natDegree_lt hCV]
              omega
            · by_cases hgt : U.natDegree < V.natDegree
              · have hCV : U.natDegree < (C x₀ * V).natDegree := by
                  rw [natDegree_C_mul hx₀_ne0]; exact hgt
                rw [natDegree_sub_eq_right_of_natDegree_lt hCV, natDegree_C_mul hx₀_ne0]
                omega
              · have heq : U.natDegree = V.natDegree := by omega
                have hpos : 1 ≤ U.natDegree := by omega
                have hcoeff : F.coeff U.natDegree ≠ 0 := by
                  simp only [F, coeff_sub, coeff_C_mul, coeff_natDegree]
                  rw [heq, coeff_natDegree]
                  intro h0
                  apply hx₀_neLead
                  have hVl : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hV_ne
                  exact (eq_div_iff hVl).mpr (by linear_combination -h0)
                exact le_trans hpos (Polynomial.le_natDegree_of_ne_zero hcoeff)
          intro h0
          have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          omega
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hFdeg
        have hUx : U.eval x = x₀ * V.eval x := by
          simp only [Polynomial.IsRoot, F, eval_sub, eval_mul, eval_C] at hx
          exact sub_eq_zero.mp hx
        have hVx_ne : V.eval x ≠ 0 := by
          intro hVx0
          have hUx0 : U.eval x = 0 := by rw [hUx, hVx0, mul_zero]
          obtain ⟨s, t, hst⟩ := hcop
          have hev := congrArg (Polynomial.eval x) hst
          simp only [eval_add, eval_mul, eval_one, hUx0, hVx0, mul_zero, add_zero] at hev
          exact zero_ne_one hev
        have hdiv_x : U.eval x / V.eval x = x₀ := (div_eq_iff hVx_ne).mpr hUx
        have hxB : x ∉ B := by
          intro hm
          apply hx₀Bad
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image.mpr ⟨x, hm, hdiv_x⟩
        obtain ⟨y, hEqy⟩ := exists_y_equation W x
        have hNSy : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEqy
        obtain ⟨_, y', h', hnQ⟩ := hB_spec x y hNSy hxB
        have hOr : n • Point.some x y hNSy = Point.some x₀ y₀ h₀ ∨
            n • Point.some x y hNSy = -Point.some x₀ y₀ h₀ := by
          rw [hnQ]
          exact Point.X_eq_iff.mp hdiv_x
        apply hP
        rcases hOr with hEqP | hNegP
        · exact ⟨Point.some x y hNSy, hEqP⟩
        · exact ⟨-Point.some x y hNSy, by
            change n • (-Point.some x y hNSy) = _
            rw [smul_neg, hNegP, neg_neg]⟩
    have htop := addSubgroup_eq_top_of_compl_finite img hcompl
    intro P
    have hmem : P ∈ img := by rw [htop]; trivial
    exact hmem

end MainSurj

end SerreUniformityDivisibleChild1

open scoped Classical in
theorem omaChildProof1 : OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1.H2 := by
  intro E hE _
  let W : WeierstrassCurve.Affine (AlgebraicClosure ℚ) :=
    (E.baseChange (AlgebraicClosure ℚ)).toAffine
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  refine ⟨divisibleByOfSMulRightSurj (A := W.Point) (α := ℤ) ?_⟩
  intro m hm P
  rcases Int.natAbs_eq m with hpos | hneg
  · obtain ⟨Q, hQ⟩ := SerreUniformityDivisibleChild1.nsmul_surj W m.natAbs (Int.natAbs_pos.mpr hm) P
    refine ⟨Q, ?_⟩
    dsimp only
    rw [hpos, natCast_zsmul]
    exact hQ
  · obtain ⟨Q, hQ⟩ := SerreUniformityDivisibleChild1.nsmul_surj W m.natAbs (Int.natAbs_pos.mpr hm) P
    refine ⟨-Q, ?_⟩
    dsimp only
    rw [hneg, zsmul_neg, neg_zsmul, neg_neg, natCast_zsmul]
    exact hQ

end

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1.H2 :=
  OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1

import OMAReductions.R_opg_dense_rational_distance_sets_in_the_plane_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Floor.Ring

/-
Proof of `opg-dense-rational-distance-sets-in-the-plane.R1.H1`:
the set of points in `ℝ²` at rational distances from the vertices `(0, 0)`, `(3, 0)`,
`(0, 4)` of the 3-4-5 right triangle is dense in `ℝ²`.

Method:
For each rational slope `t = m / n` with `m = 7 j + 1`, `n = 7 k` (`k ≥ 1`), the locus of
points on the line through `(0, 0)` of direction `((n² - m²)/(m² + n²), 2 m n/(m² + n²))`
whose distances to `(0, 0)`, `(3, 0)`, `(0, 4)` are rational is birational to the shifted
elliptic curve `E_{m, n} : Y² = X³ + B X² + C X` (`B > 0`, `C > 0`), whose largest real root
is `0`. The explicit rational point `Q = (X_Q, Y_Q) ∈ E_{m, n}(ℚ)` has `X_Q > 0` (so it lies
on the real identity component `E°`) and 7-adic valuations `v₇(X_Q) = -2`, `v₇(Y_Q) = -3`.
1. Chord-and-tangent addition preserves `E°`.
2. Euler's elliptic-integral homomorphism `ψ : E° → [0, 1)` satisfies
   `ψ(P₁ + P₂) = Int.fract (ψ(P₁) + ψ(P₂))`, yielding associativity on `E°` and 1D Kronecker
   density of `{N • Q | N ≥ 1}` once `Q` has infinite order.
3. Elementary 7-adic formal-group filtration `(t, w) = (-X/Y, -1/Y)` proves `N • Q ≠ O` for
   all `N ≥ 1`.
4. The birational map pulls the dense orbit `{N • Q}` back to rational-distance points dense
   on every such line, hence dense in `ℝ²`.

Author: Xavier Butler (with AI research assistance).
-/

namespace DenseRatDistRightTriangleH1

/- ============================================================================
   Section 1: Affine points and chord-and-tangent addition on Y² = X³ + B X² + C X
   ============================================================================ -/

/-- Affine points together with the point at infinity `zero` on `Y² = X³ + B X² + C X`. -/
inductive Pt (K : Type*) where
  | zero : Pt K
  | affine : K → K → Pt K
  deriving DecidableEq

/-- Curve equation `Y² = X³ + B X² + C X`. -/
def OnCurve {K : Type*} [CommRing K] (B C : K) : Pt K → Prop
  | .zero => True
  | .affine x y => y ^ 2 = x ^ 3 + B * x ^ 2 + C * x

/-- Negation on `Y² = X³ + B X² + C X`. -/
def negP {K : Type*} [Neg K] : Pt K → Pt K
  | .zero => .zero
  | .affine x y => .affine x (-y)

/-- Chord-and-tangent addition on `Y² = X³ + B X² + C X`. -/
def addP {K : Type*} [Field K] [DecidableEq K] (B C : K) : Pt K → Pt K → Pt K
  | .zero, P => P
  | P, .zero => P
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ = -y₂ then .zero
      else
        let lam := (3 * x₁ ^ 2 + 2 * B * x₁ + C) / (2 * y₁)
        let x₃ := lam ^ 2 - B - 2 * x₁
        .affine x₃ (lam * (x₁ - x₃) - y₁)
    else
      let lam := (y₁ - y₂) / (x₁ - x₂)
      let x₃ := lam ^ 2 - B - x₁ - x₂
      .affine x₃ (lam * (x₁ - x₃) - y₁)

/-- Natural-number scalar multiplication on `Pt K`. -/
def nsmulP {K : Type*} [Field K] [DecidableEq K] (B C : K) : ℕ → Pt K → Pt K
  | 0, _ => .zero
  | k + 1, P => addP B C (nsmulP B C k P) P

lemma zero_addP {K : Type*} [Field K] [DecidableEq K] (B C : K) (P : Pt K) :
    addP B C .zero P = P := by
  cases P <;> rfl

lemma addP_zero {K : Type*} [Field K] [DecidableEq K] (B C : K) (P : Pt K) :
    addP B C P .zero = P := by
  cases P <;> rfl

lemma onCurve_negP {K : Type*} [CommRing K] {B C : K} {P : Pt K} (h : OnCurve B C P) :
    OnCurve B C (negP P) := by
  cases P with
  | zero => trivial
  | affine x y =>
    simpa [OnCurve, negP] using h

/-- Commutativity of `addP` for points on the curve. -/
lemma addP_comm_onCurve {K : Type*} [Field K] [DecidableEq K] {B C : K} {P Q : Pt K}
    (hP : OnCurve B C P) (hQ : OnCurve B C Q) :
    addP B C P Q = addP B C Q P := by
  cases P with
  | zero => simp [zero_addP, addP_zero]
  | affine x₁ y₁ =>
    cases Q with
    | zero => simp [zero_addP, addP_zero]
    | affine x₂ y₂ =>
      simp only [addP]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte]
        have hy2 : y₁ ^ 2 = y₂ ^ 2 := by
          rw [hP, hQ]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | hneg
        · rfl
        · have hneg' : y₂ = -y₁ := by rw [hneg, neg_neg]
          rw [if_pos hneg, if_pos hneg']
      · have hx' : x₂ ≠ x₁ := Ne.symm hx
        simp only [hx, hx', ↓reduceIte]
        have hne1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hne2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx'
        have hlam : (y₁ - y₂) / (x₁ - x₂) = (y₂ - y₁) / (x₂ - x₁) := by
          field_simp [hne1, hne2]; ring
        have hx3 : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - B - x₁ - x₂ =
            ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - B - x₂ - x₁ := by
          rw [hlam]; ring
        congr 1
        rw [← hx3, ← hlam]
        field_simp [hne1]; ring

lemma onCurve_addP {K : Type*} [Field K] [DecidableEq K] [CharZero K] {B C : K} {P Q : Pt K}
    (hP : OnCurve B C P) (hQ : OnCurve B C Q) :
    OnCurve B C (addP B C P Q) := by
  cases P with
  | zero => simpa [zero_addP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | zero => simpa [addP_zero] using hP
    | affine x₂ y₂ =>
      simp only [OnCurve] at hP hQ
      simp only [addP]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte]
        by_cases hy : y₁ = -y₂
        · simp [hy, OnCurve]
        · simp only [hy, ↓reduceIte, OnCurve]
          have hy2 : y₁ ^ 2 = y₂ ^ 2 := by rw [hP, hQ]
          have hy12 : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp hy2).resolve_right hy
          have hyne : y₁ ≠ 0 := by
            intro h0
            apply hy
            rw [h0, ← hy12, h0, neg_zero]
          have h2y : (2 : K) * y₁ ≠ 0 := mul_ne_zero two_ne_zero hyne
          set lam := (3 * x₁ ^ 2 + 2 * B * x₁ + C) / (2 * y₁)
          set x₃ := lam ^ 2 - B - 2 * x₁
          have hlam : 2 * y₁ * lam = 3 * x₁ ^ 2 + 2 * B * x₁ + C := by
            dsimp [lam]; field_simp [h2y]
          have hdiff : (lam * (x₁ - x₃) - y₁) ^ 2 - (x₃ ^ 3 + B * x₃ ^ 2 + C * x₃) =
              (x₁ - x₃) ^ 2 * (lam ^ 2 - B - 2 * x₁ - x₃) -
              (x₁ - x₃) * (2 * y₁ * lam - (3 * x₁ ^ 2 + 2 * B * x₁ + C)) +
              (y₁ ^ 2 - (x₁ ^ 3 + B * x₁ ^ 2 + C * x₁)) := by ring
          have hx3' : lam ^ 2 - B - 2 * x₁ - x₃ = 0 := by dsimp [x₃]; ring
          have hlam' : 2 * y₁ * lam - (3 * x₁ ^ 2 + 2 * B * x₁ + C) = 0 := sub_eq_zero.mpr hlam
          have hp' : y₁ ^ 2 - (x₁ ^ 3 + B * x₁ ^ 2 + C * x₁) = 0 := sub_eq_zero.mpr hP
          rw [hx3', hlam', hp'] at hdiff
          exact sub_eq_zero.mp (by simpa using hdiff)
      · simp only [hx, ↓reduceIte, OnCurve]
        have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        set lam := (y₁ - y₂) / (x₁ - x₂)
        set x₃ := lam ^ 2 - B - x₁ - x₂
        have hlam : lam * (x₁ - x₂) = y₁ - y₂ := by
          dsimp [lam]; field_simp [hne]
        have hx3' : lam ^ 2 - B - x₁ - x₂ - x₃ = 0 := by dsimp [x₃]; ring
        have hp1 : y₁ ^ 2 - (x₁ ^ 3 + B * x₁ ^ 2 + C * x₁) = 0 := sub_eq_zero.mpr hP
        have hp2 : y₂ ^ 2 - (x₂ ^ 3 + B * x₂ ^ 2 + C * x₂) = 0 := sub_eq_zero.mpr hQ
        have hlam0 : lam * (x₁ - x₂) - (y₁ - y₂) = 0 := sub_eq_zero.mpr hlam
        have hpoly : (x₁ - x₂) * ((lam * (x₁ - x₃) - y₁) ^ 2 - (x₃ ^ 3 + B * x₃ ^ 2 + C * x₃)) =
            (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃) * (lam ^ 2 - B - x₁ - x₂ - x₃) +
            (x₁ - x₃) * (y₂ ^ 2 - (x₂ ^ 3 + B * x₂ ^ 2 + C * x₂)) -
            (x₂ - x₃) * (y₁ ^ 2 - (x₁ ^ 3 + B * x₁ ^ 2 + C * x₁)) +
            (lam * (x₁ ^ 2 - x₁ * x₂ - x₁ * x₃ + x₂ * x₃) -
              x₁ * y₁ - x₁ * y₂ + x₃ * y₁ + x₃ * y₂) * (lam * (x₁ - x₂) - (y₁ - y₂)) := by ring
        rw [hx3', hp1, hp2, hlam0] at hpoly
        have hpoly0 : (x₁ - x₂) * ((lam * (x₁ - x₃) - y₁) ^ 2 - (x₃ ^ 3 + B * x₃ ^ 2 + C * x₃)) = 0 := by
          simpa using hpoly
        exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly0).resolve_left hne)

lemma onCurve_nsmulP {K : Type*} [Field K] [DecidableEq K] [CharZero K] {B C : K} {P : Pt K}
    (hP : OnCurve B C P) (k : ℕ) : OnCurve B C (nsmulP B C k P) := by
  induction k with
  | zero => trivial
  | succ k ih => exact onCurve_addP ih hP

/-- Cast a rational point to a real point. -/
def mapQtoR : Pt ℚ → Pt ℝ
  | .zero => .zero
  | .affine x y => .affine (x : ℝ) (y : ℝ)

lemma mapQtoR_injective : Function.Injective mapQtoR := by
  intro P Q h
  cases P <;> cases Q <;> simp [mapQtoR] at h ⊢
  exact ⟨Rat.cast_injective h.1, Rat.cast_injective h.2⟩

lemma mapQtoR_onCurve {B C : ℚ} {P : Pt ℚ} (h : OnCurve B C P) :
    OnCurve (B : ℝ) (C : ℝ) (mapQtoR P) := by
  cases P with
  | zero => trivial
  | affine x y =>
    simp only [OnCurve, mapQtoR] at h ⊢
    exact_mod_cast h

lemma mapQtoR_addP (B C : ℚ) (P Q : Pt ℚ) :
    mapQtoR (addP B C P Q) = addP (B : ℝ) (C : ℝ) (mapQtoR P) (mapQtoR Q) := by
  cases P with
  | zero => simp [zero_addP, mapQtoR]
  | affine x₁ y₁ =>
    cases Q with
    | zero => simp [addP_zero, mapQtoR]
    | affine x₂ y₂ =>
      simp only [addP, mapQtoR]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte]
        by_cases hy : y₁ = -y₂
        · have hyR : (y₁ : ℝ) = -(y₂ : ℝ) := by rw [hy]; push_cast; rfl
          rw [if_pos hy, if_pos hyR]
        · have hyR : (y₁ : ℝ) ≠ -(y₂ : ℝ) := by
            intro h
            apply hy
            exact Rat.cast_injective (by simpa using h)
          rw [if_neg hy, if_neg hyR]
          push_cast; rfl
      · have hxR : (x₁ : ℝ) ≠ (x₂ : ℝ) := fun h => hx (Rat.cast_injective h)
        rw [if_neg hx, if_neg hxR]
        push_cast; rfl

lemma mapQtoR_nsmulP (B C : ℚ) (k : ℕ) (P : Pt ℚ) :
    mapQtoR (nsmulP B C k P) = nsmulP (B : ℝ) (C : ℝ) k (mapQtoR P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [nsmulP, mapQtoR_addP, ih]

/-- The real identity component `E° = {O} ∪ {(x, y) ∈ E(ℝ) | 0 ≤ x}` when `B > 0, C > 0`. -/
def InIdComp (B C : ℝ) (P : Pt ℝ) : Prop :=
  OnCurve B C P ∧ match P with
  | .zero => True
  | .affine x _ => 0 ≤ x

lemma inIdComp_zero (B C : ℝ) : InIdComp B C .zero := ⟨trivial, trivial⟩

lemma inIdComp_negP {B C : ℝ} {P : Pt ℝ} (h : InIdComp B C P) : InIdComp B C (negP P) := by
  refine ⟨onCurve_negP h.1, ?_⟩
  cases P with
  | zero => trivial
  | affine x y => exact h.2

/-- Closure of the real identity component `E°` under chord-and-tangent addition (`C > 0`). -/
lemma inIdComp_addP {B C : ℝ} (_hB : 0 < B) (hC : 0 < C) {P Q : Pt ℝ}
    (hP : InIdComp B C P) (hQ : InIdComp B C Q) :
    InIdComp B C (addP B C P Q) := by
  refine ⟨onCurve_addP hP.1 hQ.1, ?_⟩
  cases P with
  | zero => simpa [zero_addP] using hQ.2
  | affine x₁ y₁ =>
    cases Q with
    | zero => simpa [addP_zero] using hP.2
    | affine x₂ y₂ =>
      have hx₁ : 0 ≤ x₁ := hP.2
      have hx₂ : 0 ≤ x₂ := hQ.2
      have hC1 : y₁ ^ 2 = x₁ ^ 3 + B * x₁ ^ 2 + C * x₁ := hP.1
      have hC2 : y₂ ^ 2 = x₂ ^ 3 + B * x₂ ^ 2 + C * x₂ := hQ.1
      simp only [addP]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte]
        by_cases hy : y₁ = -y₂
        · simp [hy]
        · simp only [hy, ↓reduceIte]
          have hy2 : y₁ ^ 2 = y₂ ^ 2 := by rw [hC1, hC2]
          have hy12 : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp hy2).resolve_right hy
          have hyne : y₁ ≠ 0 := by
            intro h0; apply hy; rw [h0, ← hy12, h0, neg_zero]
          have h4y : 4 * y₁ ^ 2 > 0 := by positivity
          have hid : ((3 * x₁ ^ 2 + 2 * B * x₁ + C) / (2 * y₁)) ^ 2 - B - 2 * x₁ =
              (x₁ ^ 2 - C) ^ 2 / (4 * y₁ ^ 2) := by
            field_simp [hyne]
            rw [hC1]; ring
          rw [hid]
          positivity
      · simp only [hx, ↓reduceIte]
        have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        rcases eq_or_lt_of_le hx₁ with rfl | hx₁pos
        · have hy₁ : y₁ = 0 := by nlinarith [hC1]
          have hx₂pos : 0 < x₂ := lt_of_le_of_ne hx₂ hx
          have hid : ((y₁ - y₂) / (0 - x₂)) ^ 2 - B - 0 - x₂ = C / x₂ := by
            rw [hy₁]
            field_simp [hx₂pos.ne']
            simp only [zero_sub, neg_sq]
            rw [hC2]; ring
          rw [hid]
          exact div_nonneg hC.le hx₂pos.le
        · rcases eq_or_lt_of_le hx₂ with rfl | hx₂pos
          · have hy₂ : y₂ = 0 := by nlinarith [hC2]
            have hid : ((y₁ - y₂) / (x₁ - 0)) ^ 2 - B - x₁ - 0 = C / x₁ := by
              rw [hy₂]
              field_simp [hx₁pos.ne']
              simp only [sub_zero]
              rw [hC1]; ring
            rw [hid]
            exact div_nonneg hC.le hx₁pos.le
          · have hid : x₁ * x₂ * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - B - x₁ - x₂) =
                (x₁ * y₂ - x₂ * y₁) ^ 2 / (x₁ - x₂) ^ 2 := by
              field_simp [hne]
              linear_combination x₂ * (x₁ - x₂) * hC1 - x₁ * (x₁ - x₂) * hC2
            have hprod_nonneg : 0 ≤ x₁ * x₂ * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - B - x₁ - x₂) := by
              rw [hid]; positivity
            have hx12 : 0 < x₁ * x₂ := mul_pos hx₁pos hx₂pos
            nlinarith

lemma inIdComp_nsmulP {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P : Pt ℝ}
    (hP : InIdComp B C P) (k : ℕ) : InIdComp B C (nsmulP B C k P) := by
  induction k with
  | zero => exact inIdComp_zero B C
  | succ k ih => exact inIdComp_addP hB hC ih hP

/- ============================================================================
   Section 2: Euler's elliptic-integral homomorphism E° ≃ ℝ / (2 Ω ℤ) & Kronecker
   ============================================================================ -/

/-- Smooth global parameterization `Φ : ℝ → E° \ {O}`. -/
noncomputable def Phi (B C : ℝ) (r : ℝ) : Pt ℝ :=
  .affine (r ^ 2) (r * Real.sqrt (r ^ 4 + B * r ^ 2 + C))

/-- Inverse coordinate `θ : E° \ {O} → ℝ`. -/
noncomputable def theta : Pt ℝ → ℝ
  | .zero => 0
  | .affine x y => if 0 ≤ y then Real.sqrt x else -Real.sqrt x

lemma rad_pos {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    0 < r ^ 4 + B * r ^ 2 + C := by
  have h1 : 0 ≤ r ^ 4 := by positivity
  have h2 : 0 ≤ B * r ^ 2 := by positivity
  linarith

lemma phi_inIdComp {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    InIdComp B C (Phi B C r) := by
  refine ⟨?_, sq_nonneg r⟩
  simp only [OnCurve, Phi]
  have hr : 0 ≤ r ^ 4 + B * r ^ 2 + C := (rad_pos hB hC r).le
  rw [mul_pow, Real.sq_sqrt hr]
  ring

lemma phi_ne_zero (B C r : ℝ) : Phi B C r ≠ .zero := by
  simp [Phi]

lemma phi_neg (B C r : ℝ) : Phi B C (-r) = negP (Phi B C r) := by
  simp only [Phi, negP, neg_sq]
  have h4 : (-r) ^ 4 = r ^ 4 := by ring
  rw [h4, neg_mul]

lemma theta_phi {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    theta (Phi B C r) = r := by
  simp only [theta, Phi]
  have hsq : 0 < Real.sqrt (r ^ 4 + B * r ^ 2 + C) := Real.sqrt_pos.mpr (rad_pos hB hC r)
  by_cases hr : 0 ≤ r
  · have hy : 0 ≤ r * Real.sqrt (r ^ 4 + B * r ^ 2 + C) := mul_nonneg hr hsq.le
    rw [if_pos hy, Real.sqrt_sq hr]
  · push Not at hr
    have hy : ¬ (0 ≤ r * Real.sqrt (r ^ 4 + B * r ^ 2 + C)) := by
      push Not
      exact mul_neg_of_neg_of_pos hr hsq
    rw [if_neg hy, Real.sqrt_sq_eq_abs, abs_of_neg hr, neg_neg]

lemma phi_theta {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P : Pt ℝ}
    (hP : InIdComp B C P) (hne : P ≠ .zero) :
    Phi B C (theta P) = P := by
  cases P with
  | zero => exact (hne rfl).elim
  | affine x y =>
    have hx : 0 ≤ x := hP.2
    have hc : y ^ 2 = x ^ 3 + B * x ^ 2 + C * x := hP.1
    have hrad : 0 ≤ x ^ 2 + B * x + C := by nlinarith [sq_nonneg x]
    have hysq : y ^ 2 = (Real.sqrt x * Real.sqrt (x ^ 2 + B * x + C)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hrad]
      linarith
    simp only [Phi, theta]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy]
      have hx2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
      have hx4 : (Real.sqrt x) ^ 4 = x ^ 2 := by
        calc (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by ring
        _ = x ^ 2 := by rw [hx2]
      rw [hx2, hx4]
      congr 1
      have hprod : 0 ≤ Real.sqrt x * Real.sqrt (x ^ 2 + B * x + C) := by positivity
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hysq]
    · rw [if_neg hy]
      push Not at hy
      have hx2 : (-Real.sqrt x) ^ 2 = x := by rw [neg_sq, Real.sq_sqrt hx]
      have hx4 : (-Real.sqrt x) ^ 4 = x ^ 2 := by
        calc (-Real.sqrt x) ^ 4 = ((-Real.sqrt x) ^ 2) ^ 2 := by ring
        _ = x ^ 2 := by rw [hx2]
      rw [hx2, hx4]
      congr 1
      have hprod : 0 ≤ Real.sqrt x * Real.sqrt (x ^ 2 + B * x + C) := by positivity
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with h1 | h2
      · linarith
      · linarith

/-- Helper: `HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x` for `0 < x`. -/
lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ)) (Or.inl hx.ne')
  have hfn : (fun t : ℝ => t ^ (1 / 2 : ℝ)) = Real.sqrt := by
    funext t; exact (Real.sqrt_eq_rpow t).symm
  rw [hfn] at h1
  convert h1 using 1
  have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hsub, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hsq]

/-- Elliptic integrand `1 / √(ρ⁴ + B ρ² + C)`. -/
noncomputable def ellIntegrand (B C : ℝ) (ρ : ℝ) : ℝ :=
  (Real.sqrt (ρ ^ 4 + B * ρ ^ 2 + C))⁻¹

/-- Elliptic integral `φ(r) = ∫₀ʳ dρ / √(ρ⁴ + B ρ² + C)`. -/
noncomputable def ellPhi (B C : ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, ellIntegrand B C ρ

lemma ellIntegrand_pos {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ρ : ℝ) :
    0 < ellIntegrand B C ρ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (rad_pos hB hC ρ))

lemma ellIntegrand_continuous {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    Continuous (ellIntegrand B C) := by
  refine Continuous.inv₀ ?_ (fun ρ => (Real.sqrt_pos.mpr (rad_pos hB hC ρ)).ne')
  exact Real.continuous_sqrt.comp (by fun_prop)

lemma hasDerivAt_ellPhi {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    HasDerivAt (ellPhi B C) (ellIntegrand B C r) r := by
  have hc := ellIntegrand_continuous hB hC
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds r))
    hc.continuousAt

lemma ellPhi_continuous {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    Continuous (ellPhi B C) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_ellPhi hB hC r).continuousAt

lemma ellPhi_zero (B C : ℝ) : ellPhi B C 0 = 0 := by
  simp [ellPhi]

lemma ellPhi_strictMono {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    StrictMono (ellPhi B C) := by
  intro a b hab
  have hcont : ContinuousOn (ellPhi B C) (Set.Icc a b) :=
    (ellPhi_continuous hB hC).continuousOn
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (ellPhi B C) (ellIntegrand B C) hab hcont
    (fun x _ => hasDerivAt_ellPhi hB hC x)
  have hpos : 0 < ellIntegrand B C c := ellIntegrand_pos hB hC c
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [hc] at hpos
  have := (div_pos_iff_of_pos_right hba).mp hpos
  linarith

lemma ellPhi_neg {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    ellPhi B C (-r) = -ellPhi B C r := by
  let g : ℝ → ℝ := fun t => ellPhi B C (-t) + ellPhi B C t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 := (hasDerivAt_ellPhi hB hC (-t)).comp t (hasDerivAt_neg t)
    have h2 := hasDerivAt_ellPhi hB hC t
    refine (h1.add h2).congr_deriv ?_
    simp only [ellIntegrand]
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    have h2' : (-t) ^ 2 = t ^ 2 := by ring
    rw [h4, h2']; ring
  have hg_eq : g r = g 0 := by
    rcases le_total 0 r with hr | hr
    · rcases eq_or_lt_of_le hr with rfl | hlt
      · rfl
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
          (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
          (fun x _ => hg_deriv x)
        have hdiv : (g r - g 0) / (r - 0) = 0 := hc.symm
        have hne : r - 0 ≠ 0 := by linarith
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hne)
    · rcases eq_or_lt_of_le hr with rfl | hlt
      · rfl
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
          (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
          (fun x _ => hg_deriv x)
        have hdiv : (g 0 - g r) / (0 - r) = 0 := hc.symm
        have hne : 0 - r ≠ 0 := by linarith
        exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hne)).symm
  have hg0 : g 0 = 0 := by simp [g, ellPhi_zero]
  linarith [hg_eq, hg0]

lemma ellPhi_le_bound {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    ellPhi B C r ≤ (Real.sqrt C)⁻¹ + 1 := by
  have h01 : ellPhi B C 1 ≤ (Real.sqrt C)⁻¹ := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (ellPhi B C) (ellIntegrand B C)
      (by norm_num : (0 : ℝ) < 1)
      (ellPhi_continuous hB hC).continuousOn
      (fun x _ => hasDerivAt_ellPhi hB hC x)
    rw [ellPhi_zero, sub_zero, sub_zero, div_one] at hc
    rw [← hc]
    exact inv_anti₀ (Real.sqrt_pos.mpr hC)
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]))
  by_cases hr : r ≤ 1
  · have hmono := (ellPhi_strictMono hB hC).monotone hr
    linarith
  · push Not at hr
    let h : ℝ → ℝ := fun t => -t⁻¹ - ellPhi B C t
    have hh_deriv : ∀ t ∈ Set.Ioo (1 : ℝ) r, HasDerivAt h ((t ^ 2)⁻¹ - ellIntegrand B C t) t := by
      intro t ht
      have htne : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun u : ℝ => -u⁻¹) ((t ^ 2)⁻¹) t := by
        refine (hasDerivAt_inv htne).neg.congr_deriv ?_
        rw [neg_neg]
      exact h1.sub (hasDerivAt_ellPhi hB hC t)
    have hh_cont : ContinuousOn h (Set.Icc (1 : ℝ) r) := by
      refine ContinuousOn.sub ?_ (ellPhi_continuous hB hC).continuousOn
      exact ContinuousOn.neg (continuousOn_inv₀.mono (fun t ht => by
        change t ≠ 0; linarith [ht.1]))
    obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope h
      (fun t => (t ^ 2)⁻¹ - ellIntegrand B C t) hr hh_cont hh_deriv
    have hc_pos : 0 < c := by linarith [hcI.1]
    have hderiv_nonneg : 0 ≤ (c ^ 2)⁻¹ - ellIntegrand B C c := by
      rw [sub_nonneg]
      have hsq : c ^ 2 ≤ Real.sqrt (c ^ 4 + B * c ^ 2 + C) := by
        calc c ^ 2 = Real.sqrt ((c ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg c)).symm
        _ ≤ Real.sqrt (c ^ 4 + B * c ^ 2 + C) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_nonneg c]
      exact inv_anti₀ (sq_pos_of_pos hc_pos) hsq
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hhr : 0 ≤ h r - h 1 := by
      have hdiv : 0 ≤ (h r - h 1) / (r - 1) := by rw [← hc]; exact hderiv_nonneg
      exact (div_nonneg_iff.mp hdiv).elim (fun ⟨h1, _⟩ => h1) (fun ⟨_, h2⟩ => by linarith)
    have hrinv : 0 < r⁻¹ := inv_pos.mpr (by linarith)
    have hhr' : 0 ≤ (-r⁻¹ - ellPhi B C r) - (-(1 : ℝ) - ellPhi B C 1) := by
      simpa [h] using hhr
    linarith

/-- Half-period `Ω = sup_r φ(r) > 0`. -/
noncomputable def ellOmega (B C : ℝ) : ℝ :=
  ⨆ r : ℝ, ellPhi B C r

lemma ellPhi_bddAbove {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    BddAbove (Set.range (ellPhi B C)) :=
  ⟨(Real.sqrt C)⁻¹ + 1, by rintro _ ⟨r, rfl⟩; exact ellPhi_le_bound hB hC r⟩

lemma ellPhi_lt_ellOmega {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    ellPhi B C r < ellOmega B C := by
  have h1 : ellPhi B C r < ellPhi B C (r + 1) := ellPhi_strictMono hB hC (by linarith)
  have h2 : ellPhi B C (r + 1) ≤ ellOmega B C :=
    le_ciSup (ellPhi_bddAbove hB hC) (r + 1)
  linarith

lemma neg_ellOmega_lt_ellPhi {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    -ellOmega B C < ellPhi B C r := by
  have h := ellPhi_lt_ellOmega hB hC (-r)
  rw [ellPhi_neg hB hC] at h
  linarith

lemma ellOmega_pos {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    0 < ellOmega B C := by
  have h := ellPhi_lt_ellOmega hB hC 0
  rwa [ellPhi_zero] at h

lemma tendsto_ellPhi_atTop {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    Filter.Tendsto (ellPhi B C) Filter.atTop (nhds (ellOmega B C)) :=
  tendsto_atTop_ciSup (ellPhi_strictMono hB hC).monotone (ellPhi_bddAbove hB hC)

lemma tendsto_ellPhi_atBot {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    Filter.Tendsto (ellPhi B C) Filter.atBot (nhds (-ellOmega B C)) := by
  have h1 : Filter.Tendsto (fun r => -ellPhi B C (-r)) Filter.atBot (nhds (-ellOmega B C)) :=
    ((tendsto_ellPhi_atTop hB hC).comp Filter.tendsto_neg_atBot_atTop).neg
  refine h1.congr (fun r => ?_)
  rw [ellPhi_neg hB hC, neg_neg]

/-- Gluing lemma: a continuous function on `[a, b]` with zero derivative away from a finite set
    is constant on `[a, b]`. -/
lemma eq_of_continuousOn_deriv_zero_except_finite
    {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (S : Finset ℝ)
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ S → HasDerivAt F 0 x) :
    F b = F a := by
  classical
  suffices h : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      ContinuousOn F (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ S → HasDerivAt F 0 x) →
      (S.filter (fun p => a < p ∧ p < b)).card ≤ n →
      F b = F a from
    h (S.filter (fun p => a < p ∧ p < b)).card a b hab hcont hderiv le_rfl
  intro n
  induction n with
  | zero =>
    intro a b hab hcont hderiv hcard
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hempty : S.filter (fun p => a < p ∧ p < b) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hderiv_all : ∀ x ∈ Set.Ioo a b, HasDerivAt F 0 x := by
        intro x hx
        apply hderiv x hx
        intro hxS
        have hmem : x ∈ S.filter (fun p => a < p ∧ p < b) :=
          Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hlt hcont hderiv_all
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hne)
  | succ n ih =>
    intro a b hab hcont hderiv hcard
    by_cases h0 : (S.filter (fun p => a < p ∧ p < b)).card = 0
    · exact ih a b hab hcont hderiv (by omega)
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hp' := Finset.mem_filter.mp hp
      have hap : a < p := hp'.2.1
      have hpb : p < b := hp'.2.2
      have hsub1 : S.filter (fun q => a < q ∧ q < p) ⊂ S.filter (fun q => a < q ∧ q < b) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, hp, fun h => lt_irrefl p (Finset.mem_filter.mp h).2.2⟩
        · intro q hq
          have hq' := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hq'.1, hq'.2.1, lt_trans hq'.2.2 hpb⟩
      have hsub2 : S.filter (fun q => p < q ∧ q < b) ⊂ S.filter (fun q => a < q ∧ q < b) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, hp, fun h => lt_irrefl p (Finset.mem_filter.mp h).2.1⟩
        · intro q hq
          have hq' := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hq'.1, lt_trans hap hq'.2.1, hq'.2.2⟩
      have hc1 : (S.filter (fun q => a < q ∧ q < p)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub1) hcard)
      have hc2 : (S.filter (fun q => p < q ∧ q < b)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub2) hcard)
      have h1 := ih a p hap.le (hcont.mono (Set.Icc_subset_Icc_right hpb.le))
        (fun x hx hxS => hderiv x ⟨hx.1, lt_trans hx.2 hpb⟩ hxS) hc1
      have h2 := ih p b hpb.le (hcont.mono (Set.Icc_subset_Icc_left hap.le))
        (fun x hx hxS => hderiv x ⟨lt_trans hap hx.1, hx.2⟩ hxS) hc2
      exact h2.trans h1

/-- Addition parameter map `r ↦ θ(Φ(r) + Φ(r₂))`. -/
noncomputable def addTheta (B C : ℝ) (r₂ r : ℝ) : ℝ :=
  theta (addP B C (Phi B C r) (Phi B C r₂))

/-- Special case `r₂ = 0`: `addTheta B C 0 r = -√C / r` for `r ≠ 0`. -/
lemma addTheta_zero {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r : ℝ} (hr : r ≠ 0) :
    addTheta B C 0 r = -Real.sqrt C / r := by
  have hPhi : addP B C (Phi B C r) (Phi B C 0) = Phi B C (-Real.sqrt C / r) := by
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    simp only [addP, Phi]
    have h0 : (0 : ℝ) ^ 2 = 0 := by ring
    rw [h0, zero_mul, if_neg hr2]
    have hsq_r : 0 < Real.sqrt (r ^ 4 + B * r ^ 2 + C) := Real.sqrt_pos.mpr (rad_pos hB hC r)
    have hrad_r : 0 ≤ r ^ 4 + B * r ^ 2 + C := (rad_pos hB hC r).le
    have hx3 : ((r * Real.sqrt (r ^ 4 + B * r ^ 2 + C) - 0) / (r ^ 2 - 0)) ^ 2 - B - r ^ 2 - 0 =
        (-Real.sqrt C / r) ^ 2 := by
      rw [sub_zero, sub_zero, sub_zero, div_pow, mul_pow, Real.sq_sqrt hrad_r, div_pow, neg_sq,
        Real.sq_sqrt hC.le]
      field_simp [hr]
      ring
    congr 1
    rw [hx3]
    have hy_lhs : (r * Real.sqrt (r ^ 4 + B * r ^ 2 + C) - 0) / (r ^ 2 - 0) *
        (r ^ 2 - (-Real.sqrt C / r) ^ 2) - r * Real.sqrt (r ^ 4 + B * r ^ 2 + C) =
        -(C / r ^ 3) * Real.sqrt (r ^ 4 + B * r ^ 2 + C) := by
      rw [sub_zero, sub_zero, div_pow, neg_sq, Real.sq_sqrt hC.le]
      field_simp [hr]
      ring
    rw [hy_lhs]
    have hrad_rhs : (-Real.sqrt C / r) ^ 4 + B * (-Real.sqrt C / r) ^ 2 + C =
        (C / r ^ 4) * (r ^ 4 + B * r ^ 2 + C) := by
      have h4 : (-Real.sqrt C / r) ^ 4 = C ^ 2 / r ^ 4 := by
        calc (-Real.sqrt C / r) ^ 4 = ((-Real.sqrt C) ^ 2) ^ 2 / r ^ 4 := by ring
        _ = C ^ 2 / r ^ 4 := by rw [neg_sq, Real.sq_sqrt hC.le]
      have h2 : (-Real.sqrt C / r) ^ 2 = C / r ^ 2 := by
        rw [div_pow, neg_sq, Real.sq_sqrt hC.le]
      rw [h4, h2]
      field_simp [hr]
      ring
    rw [hrad_rhs, Real.sqrt_mul (by positivity), Real.sqrt_div hC.le]
    have hsq_r4 : Real.sqrt (r ^ 4) = r ^ 2 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (sq_nonneg r)]
    rw [hsq_r4]
    field_simp [hr]
    rw [Real.sq_sqrt hC.le]
  simp only [addTheta, hPhi, theta_phi hB hC]

lemma euler_add_zero_right {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r : ℝ} (hr : r ≠ 0) :
    ellPhi B C (addTheta B C 0 r) - ellPhi B C r =
      if r < 0 then ellOmega B C else -ellOmega B C := by
  let F : ℝ → ℝ := fun t => ellPhi B C (-Real.sqrt C / t) - ellPhi B C t
  have hF_eq : ∀ t : ℝ, t ≠ 0 → ellPhi B C (addTheta B C 0 t) - ellPhi B C t = F t := by
    intro t ht; simp [F, addTheta_zero hB hC ht]
  have hF_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt F 0 t := by
    intro t ht
    have hinv : HasDerivAt (fun u : ℝ => -Real.sqrt C / u) (Real.sqrt C / t ^ 2) t := by
      have hi : HasDerivAt (fun u : ℝ => -Real.sqrt C * u⁻¹) (-Real.sqrt C * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht).const_mul (-Real.sqrt C)
      have hi' : HasDerivAt (fun u : ℝ => -Real.sqrt C / u) (-Real.sqrt C * -(t ^ 2)⁻¹) t :=
        hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (div_eq_mul_inv _ _).symm)
      refine hi'.congr_deriv ?_
      ring
    have h1 := (hasDerivAt_ellPhi hB hC (-Real.sqrt C / t)).comp t hinv
    have h2 := hasDerivAt_ellPhi hB hC t
    refine (h1.sub h2).congr_deriv ?_
    have hrad : (-Real.sqrt C / t) ^ 4 + B * (-Real.sqrt C / t) ^ 2 + C =
        (C / t ^ 4) * (t ^ 4 + B * t ^ 2 + C) := by
      have h4 : (-Real.sqrt C / t) ^ 4 = C ^ 2 / t ^ 4 := by
        calc (-Real.sqrt C / t) ^ 4 = ((-Real.sqrt C) ^ 2) ^ 2 / t ^ 4 := by ring
        _ = C ^ 2 / t ^ 4 := by rw [neg_sq, Real.sq_sqrt hC.le]
      have h2' : (-Real.sqrt C / t) ^ 2 = C / t ^ 2 := by
        rw [div_pow, neg_sq, Real.sq_sqrt hC.le]
      rw [h4, h2']; field_simp [ht]; ring
    simp only [ellIntegrand]
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div hC.le]
    have hsq_t4 : Real.sqrt (t ^ 4) = t ^ 2 := by
      have : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (sq_nonneg t)]
    rw [hsq_t4]
    have hs1 : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hs2 : Real.sqrt (t ^ 4 + B * t ^ 2 + C) ≠ 0 :=
      (Real.sqrt_pos.mpr (rad_pos hB hC t)).ne'
    field_simp [ht, hs1, hs2]
    ring
  rw [hF_eq r hr]
  by_cases hneg : r < 0
  · rw [if_pos hneg]
    have hconst : ∀ L : ℝ, L ≤ r → F L = F r := by
      intro L hLr
      symm
      exact eq_of_continuousOn_deriv_zero_except_finite hLr
        (fun x hx => (hF_deriv x (by linarith [hx.2])).continuousAt.continuousWithinAt)
        ∅ (fun x hx _ => hF_deriv x (by linarith [hx.2]))
    have htend : Filter.Tendsto F Filter.atBot (nhds (ellOmega B C)) := by
      have hq : Filter.Tendsto (fun t : ℝ => -Real.sqrt C / t) Filter.atBot (nhds 0) :=
        tendsto_const_nhds.div_atBot Filter.tendsto_id
      have h1 : Filter.Tendsto (fun t : ℝ => ellPhi B C (-Real.sqrt C / t))
          Filter.atBot (nhds (ellPhi B C 0)) :=
        (ellPhi_continuous hB hC).continuousAt.tendsto.comp hq
      have hsub := h1.sub (tendsto_ellPhi_atBot hB hC)
      simpa [F, ellPhi_zero] using hsub
    have hconst_ev : F =ᶠ[Filter.atBot] fun _ => F r :=
      Filter.eventually_atBot.mpr ⟨r, hconst⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) htend
  · rw [if_neg hneg]
    have hpos : 0 < r := lt_of_le_of_ne (not_lt.mp hneg) hr.symm
    have hconst : ∀ R : ℝ, r ≤ R → F R = F r := by
      intro R hrR
      exact eq_of_continuousOn_deriv_zero_except_finite hrR
        (fun x hx => (hF_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        ∅ (fun x hx _ => hF_deriv x (by linarith [hx.1]))
    have htend : Filter.Tendsto F Filter.atTop (nhds (-ellOmega B C)) := by
      have hq : Filter.Tendsto (fun t : ℝ => -Real.sqrt C / t) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have h1 : Filter.Tendsto (fun t : ℝ => ellPhi B C (-Real.sqrt C / t))
          Filter.atTop (nhds (ellPhi B C 0)) :=
        (ellPhi_continuous hB hC).continuousAt.tendsto.comp hq
      have hsub := h1.sub (tendsto_ellPhi_atTop hB hC)
      simpa [F, ellPhi_zero] using hsub
    have hconst_ev : F =ᶠ[Filter.atTop] fun _ => F r :=
      Filter.eventually_atTop.mpr ⟨r, hconst⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) htend

/-- Algebraic helper: `x₃` and `y₃` along the chord from `Φ(r)` to `Φ(r₂)` when `r² ≠ r₂²`. -/
noncomputable def xCoord (r : ℝ) : ℝ := r ^ 2

noncomputable def yCoord (B C r : ℝ) : ℝ := r * Real.sqrt (r ^ 4 + B * r ^ 2 + C)

noncomputable def chordLam (B C r₂ r : ℝ) : ℝ :=
  (yCoord B C r - yCoord B C r₂) / (xCoord r - xCoord r₂)

noncomputable def chordX3 (B C r₂ r : ℝ) : ℝ :=
  (chordLam B C r₂ r) ^ 2 - B - xCoord r - xCoord r₂

noncomputable def chordY3 (B C r₂ r : ℝ) : ℝ :=
  chordLam B C r₂ r * (xCoord r - chordX3 B C r₂ r) - yCoord B C r

/-- Smooth rational slope `(x₁² + x₁ x₂ + x₂² + B(x₁ + x₂) + C) / (y₁ + y₂)` matching
    both chord and tangent near `r = r₂` (`r₂ ≠ 0`). -/
noncomputable def smoothLam (B C r₂ r : ℝ) : ℝ :=
  (xCoord r ^ 2 + xCoord r * xCoord r₂ + xCoord r₂ ^ 2 +
    B * (xCoord r + xCoord r₂) + C) / (yCoord B C r + yCoord B C r₂)

noncomputable def smoothX3 (B C r₂ r : ℝ) : ℝ :=
  (smoothLam B C r₂ r) ^ 2 - B - xCoord r - xCoord r₂

noncomputable def smoothY3 (B C r₂ r : ℝ) : ℝ :=
  smoothLam B C r₂ r * (xCoord r - smoothX3 B C r₂ r) - yCoord B C r

lemma yCoord_sq {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    (yCoord B C r) ^ 2 = (xCoord r) ^ 3 + B * (xCoord r) ^ 2 + C * (xCoord r) := by
  simp only [xCoord, yCoord]
  rw [mul_pow, Real.sq_sqrt (rad_pos hB hC r).le]
  ring

lemma yCoord_continuous (B C : ℝ) :
    Continuous (yCoord B C) :=
  continuous_id.mul (Real.continuous_sqrt.comp (by fun_prop))

lemma yCoord_ne_zero {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r : ℝ} (hr : r ≠ 0) :
    yCoord B C r ≠ 0 :=
  mul_ne_zero hr (Real.sqrt_pos.mpr (rad_pos hB hC r)).ne'

lemma smoothLam_eq_addP {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r₂ r : ℝ}
    (hsum : yCoord B C r + yCoord B C r₂ ≠ 0) :
    addP B C (Phi B C r) (Phi B C r₂) = .affine (smoothX3 B C r₂ r) (smoothY3 B C r₂ r) := by
  have h1 := yCoord_sq hB hC r
  have h2 := yCoord_sq hB hC r₂
  simp only [addP, Phi]
  change (if xCoord r = xCoord r₂ then
    if yCoord B C r = -yCoord B C r₂ then Pt.zero
    else
      let lam := (3 * xCoord r ^ 2 + 2 * B * xCoord r + C) / (2 * yCoord B C r)
      let x₃ := lam ^ 2 - B - 2 * xCoord r
      Pt.affine x₃ (lam * (xCoord r - x₃) - yCoord B C r)
  else
    let lam := (yCoord B C r - yCoord B C r₂) / (xCoord r - xCoord r₂)
    let x₃ := lam ^ 2 - B - xCoord r - xCoord r₂
    Pt.affine x₃ (lam * (xCoord r - x₃) - yCoord B C r)) =
    Pt.affine (smoothX3 B C r₂ r) (smoothY3 B C r₂ r)
  have hny : yCoord B C r ≠ -yCoord B C r₂ := fun h => hsum (by linarith)
  by_cases hx : xCoord r = xCoord r₂
  · rw [if_pos hx, if_neg hny]
    have hy2 : (yCoord B C r) ^ 2 = (yCoord B C r₂) ^ 2 := by rw [h1, h2, hx]
    have hy_eq : yCoord B C r = yCoord B C r₂ :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp hy2).resolve_right hny
    have hlam : (3 * xCoord r ^ 2 + 2 * B * xCoord r + C) / (2 * yCoord B C r) =
        smoothLam B C r₂ r := by
      simp only [smoothLam, hx, hy_eq]
      congr 1 <;> ring
    dsimp only
    rw [hlam]
    have hx3' : smoothLam B C r₂ r ^ 2 - B - 2 * xCoord r = smoothX3 B C r₂ r := by
      simp only [smoothX3, hx]; ring
    rw [hx3']
    rfl
  · rw [if_neg hx]
    have hne : xCoord r - xCoord r₂ ≠ 0 := sub_ne_zero.mpr hx
    have hlam : (yCoord B C r - yCoord B C r₂) / (xCoord r - xCoord r₂) =
        smoothLam B C r₂ r := by
      simp only [smoothLam]
      field_simp [hne, hsum]
      linear_combination h1 - h2
    dsimp only
    rw [hlam]
    rfl

lemma addP_eq_chord {B C : ℝ} {r₂ r : ℝ} (hneq : r ≠ r₂) (hnegn : r ≠ -r₂) :
    addP B C (Phi B C r) (Phi B C r₂) = .affine (chordX3 B C r₂ r) (chordY3 B C r₂ r) := by
  have hx : xCoord r ≠ xCoord r₂ := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h2
    · exact hneq h1
    · exact hnegn h2
  simp only [addP, Phi]
  change (if xCoord r = xCoord r₂ then _ else _) = _
  rw [if_neg hx]
  rfl

/-- Helper: if `x(u) → x₀ ≥ 0`, `y(u) → y₀`, and `θ(x(u), y(u))` agrees with `f(u)` near `u₀`,
    then `f` is continuous at `u₀`. -/
lemma continuousAt_theta_affine {x y : ℝ → ℝ} {u₀ : ℝ}
    (hx : ContinuousAt x u₀) (hy : ContinuousAt y u₀)
    (hnonneg : ∀ᶠ u in nhds u₀, 0 ≤ x u)
    (hzero : y u₀ = 0 → x u₀ = 0) :
    ContinuousAt (fun u => theta (.affine (x u) (y u))) u₀ := by
  by_cases hy0 : y u₀ = 0
  · have hx0 : x u₀ = 0 := hzero hy0
    have hval : theta (.affine (x u₀) (y u₀)) = 0 := by
      simp [theta, hy0, hx0]
    rw [ContinuousAt, hval]
    have hsq : Filter.Tendsto (fun u => Real.sqrt (x u)) (nhds u₀) (nhds 0) := by
      have h1 : Filter.Tendsto (fun u => Real.sqrt (x u)) (nhds u₀) (nhds (Real.sqrt (x u₀))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hx
      simpa [hx0] using h1
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [hnonneg] with u hu
    simp only [theta, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  · rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hev : ∀ᶠ u in nhds u₀, y u < 0 := hy.eventually (gt_mem_nhds hlt)
      have hcongr : (fun u => theta (.affine (x u) (y u))) =ᶠ[nhds u₀]
          (fun u => -Real.sqrt (x u)) := by
        filter_upwards [hev] with u hu
        simp [theta, not_le.mpr hu]
      exact (Real.continuous_sqrt.continuousAt.comp hx).neg.congr hcongr.symm
    · have hev : ∀ᶠ u in nhds u₀, 0 < y u := hy.eventually (lt_mem_nhds hgt)
      have hcongr : (fun u => theta (.affine (x u) (y u))) =ᶠ[nhds u₀]
          (fun u => Real.sqrt (x u)) := by
        filter_upwards [hev] with u hu
        simp [theta, hu.le]
      exact (Real.continuous_sqrt.continuousAt.comp hx).congr hcongr.symm

lemma continuousAt_addTheta {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r₂ r : ℝ}
    (hr₂ : r₂ ≠ 0) (hnegn : r ≠ -r₂) :
    ContinuousAt (addTheta B C r₂) r := by
  by_cases hreq : r = r₂
  · subst hreq
    have hsum0 : yCoord B C r + yCoord B C r ≠ 0 := by
      have hy := yCoord_ne_zero hB hC hr₂
      intro h0
      exact hy (by linarith)
    have hcont_sum : ContinuousAt (fun u => yCoord B C u + yCoord B C r) r :=
      (yCoord_continuous B C).continuousAt.add continuousAt_const
    have hev_sum : ∀ᶠ u in nhds r, yCoord B C u + yCoord B C r ≠ 0 :=
      hcont_sum.eventually (isOpen_ne.mem_nhds hsum0)
    have hcongr : addTheta B C r =ᶠ[nhds r]
        fun u => theta (.affine (smoothX3 B C r u) (smoothY3 B C r u)) := by
      filter_upwards [hev_sum] with u hu
      simp only [addTheta, smoothLam_eq_addP hB hC hu]
    have hcont_lam : ContinuousAt (smoothLam B C r) r := by
      refine ContinuousAt.div ?_ hcont_sum hsum0
      have hx : Continuous xCoord := continuous_pow 2
      exact (by fun_prop : Continuous fun u =>
        xCoord u ^ 2 + xCoord u * xCoord r + xCoord r ^ 2 +
          B * (xCoord u + xCoord r) + C).continuousAt
    have hcont_x3 : ContinuousAt (smoothX3 B C r) r := by
      have h1 : ContinuousAt (fun u => (smoothLam B C r u) ^ 2 - B - xCoord u - xCoord r) r :=
        (((hcont_lam.pow 2).sub continuousAt_const).sub
          ((continuous_pow 2).continuousAt)).sub continuousAt_const
      exact h1
    have hcont_y3 : ContinuousAt (smoothY3 B C r) r :=
      (hcont_lam.mul ((continuous_pow 2).continuousAt.sub hcont_x3)).sub
        (yCoord_continuous B C).continuousAt
    have hnonneg : ∀ᶠ u in nhds r, 0 ≤ smoothX3 B C r u := by
      filter_upwards [hev_sum] with u hu
      have hin := inIdComp_addP hB hC (phi_inIdComp hB hC u) (phi_inIdComp hB hC r)
      rw [smoothLam_eq_addP hB hC hu] at hin
      exact hin.2
    have hzero : smoothY3 B C r r = 0 → smoothX3 B C r r = 0 := by
      intro hy0
      have hin := inIdComp_addP hB hC (phi_inIdComp hB hC r) (phi_inIdComp hB hC r)
      rw [smoothLam_eq_addP hB hC hsum0] at hin
      have hc : (smoothY3 B C r r) ^ 2 =
          (smoothX3 B C r r) ^ 3 + B * (smoothX3 B C r r) ^ 2 + C * (smoothX3 B C r r) := hin.1
      have hx0 : 0 ≤ smoothX3 B C r r := hin.2
      rw [hy0] at hc
      nlinarith [sq_nonneg (smoothX3 B C r r)]
    exact (continuousAt_theta_affine hcont_x3 hcont_y3 hnonneg hzero).congr hcongr.symm
  · have hxne : xCoord r - xCoord r₂ ≠ 0 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with h1 | h2
      · exact hreq h1
      · exact hnegn h2
    have hcont_den : ContinuousAt (fun u => xCoord u - xCoord r₂) r :=
      (continuous_pow 2).continuousAt.sub continuousAt_const
    have hev_ne : ∀ᶠ u in nhds r, u ≠ r₂ ∧ u ≠ -r₂ :=
      Filter.Eventually.and (isOpen_ne.mem_nhds hreq) (isOpen_ne.mem_nhds hnegn)
    have hcongr : addTheta B C r₂ =ᶠ[nhds r]
        fun u => theta (.affine (chordX3 B C r₂ u) (chordY3 B C r₂ u)) := by
      filter_upwards [hev_ne] with u ⟨hu1, hu2⟩
      simp only [addTheta, addP_eq_chord hu1 hu2]
    have hcont_lam : ContinuousAt (chordLam B C r₂) r :=
      ((yCoord_continuous B C).continuousAt.sub continuousAt_const).div hcont_den hxne
    have hcont_x3 : ContinuousAt (chordX3 B C r₂) r :=
      (((hcont_lam.pow 2).sub continuousAt_const).sub
        (continuous_pow 2).continuousAt).sub continuousAt_const
    have hcont_y3 : ContinuousAt (chordY3 B C r₂) r :=
      (hcont_lam.mul ((continuous_pow 2).continuousAt.sub hcont_x3)).sub
        (yCoord_continuous B C).continuousAt
    have hnonneg : ∀ᶠ u in nhds r, 0 ≤ chordX3 B C r₂ u := by
      filter_upwards [hev_ne] with u ⟨hu1, hu2⟩
      have hin := inIdComp_addP hB hC (phi_inIdComp hB hC u) (phi_inIdComp hB hC r₂)
      rw [addP_eq_chord hu1 hu2] at hin
      exact hin.2
    have hzero : chordY3 B C r₂ r = 0 → chordX3 B C r₂ r = 0 := by
      intro hy0
      have hin := inIdComp_addP hB hC (phi_inIdComp hB hC r) (phi_inIdComp hB hC r₂)
      rw [addP_eq_chord hreq hnegn] at hin
      have hc : (chordY3 B C r₂ r) ^ 2 =
          (chordX3 B C r₂ r) ^ 3 + B * (chordX3 B C r₂ r) ^ 2 + C * (chordX3 B C r₂ r) := hin.1
      have hx0 : 0 ≤ chordX3 B C r₂ r := hin.2
      rw [hy0] at hc
      nlinarith [sq_nonneg (chordX3 B C r₂ r)]
    exact (continuousAt_theta_affine hcont_x3 hcont_y3 hnonneg hzero).congr hcongr.symm

lemma hasDerivAt_yCoord {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    HasDerivAt (yCoord B C) ((3 * r ^ 4 + 2 * B * r ^ 2 + C) /
      Real.sqrt (r ^ 4 + B * r ^ 2 + C)) r := by
  have hrad : 0 < r ^ 4 + B * r ^ 2 + C := rad_pos hB hC r
  have hp : HasDerivAt (fun u : ℝ => u ^ 4 + B * u ^ 2 + C) (4 * r ^ 3 + 2 * B * r) r := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * r ^ 3) r := by
      refine (hasDerivAt_pow 4 r).congr_deriv ?_; norm_num
    have h2 : HasDerivAt (fun u : ℝ => B * u ^ 2) (2 * B * r) r := by
      refine ((hasDerivAt_pow 2 r).const_mul B).congr_deriv ?_; ring
    exact (h1.add h2).add_const C
  have hsq : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 4 + B * u ^ 2 + C))
      (1 / (2 * Real.sqrt (r ^ 4 + B * r ^ 2 + C)) * (4 * r ^ 3 + 2 * B * r)) r :=
    (hasDerivAt_real_sqrt hrad).comp r hp
  refine ((hasDerivAt_id r).mul hsq).congr_deriv ?_
  have hsne : Real.sqrt (r ^ 4 + B * r ^ 2 + C) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  dsimp only [id]
  field_simp [hsne]
  have hrad' : r ^ 2 * (r ^ 2 + B) + C = r ^ 4 + B * r ^ 2 + C := by ring
  rw [hrad', Real.sq_sqrt hrad.le]
  ring

/-- Euler's 1753 differential identity: `d/dr [φ(addTheta r₂ r)] = φ'(r)` away from the
    finite set `{r₂, -r₂, 0, √C / r₂}`. -/
lemma hasDerivAt_ellPhi_addTheta {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r₂ r : ℝ}
    (hr₂ : r₂ ≠ 0) (hr0 : r ≠ 0) (hreq : r ≠ r₂) (hnegn : r ≠ -r₂)
    (hneqC : r ≠ Real.sqrt C / r₂) :
    HasDerivAt (fun u => ellPhi B C (addTheta B C r₂ u)) (ellIntegrand B C r) r := by
  have hx1_ne_x2 : xCoord r - xCoord r₂ ≠ 0 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with h1 | h2
    · exact hreq h1
    · exact hnegn h2
  have hx1_pos : 0 < xCoord r := sq_pos_of_ne_zero hr0
  have hx2_pos : 0 < xCoord r₂ := sq_pos_of_ne_zero hr₂
  have hy1_ne : yCoord B C r ≠ 0 := yCoord_ne_zero hB hC hr0
  have hC1 : (yCoord B C r) ^ 2 = (xCoord r) ^ 3 + B * (xCoord r) ^ 2 + C * (xCoord r) :=
    yCoord_sq hB hC r
  have hC2 : (yCoord B C r₂) ^ 2 = (xCoord r₂) ^ 3 + B * (xCoord r₂) ^ 2 + C * (xCoord r₂) :=
    yCoord_sq hB hC r₂
  -- Show chordX3 > 0 (since r ≠ √C / r₂)
  have hx3_pos : 0 < chordX3 B C r₂ r := by
    have hin := inIdComp_addP hB hC (phi_inIdComp hB hC r) (phi_inIdComp hB hC r₂)
    rw [addP_eq_chord hreq hnegn] at hin
    rcases eq_or_lt_of_le hin.2 with hx0 | hxpos
    · exfalso
      have hid : xCoord r * xCoord r₂ * chordX3 B C r₂ r =
          (xCoord r * yCoord B C r₂ - xCoord r₂ * yCoord B C r) ^ 2 /
            (xCoord r - xCoord r₂) ^ 2 := by
        simp only [chordX3, chordLam]
        field_simp [hx1_ne_x2]
        linear_combination xCoord r₂ * (xCoord r - xCoord r₂) * hC1 -
          xCoord r * (xCoord r - xCoord r₂) * hC2
      rw [← hx0, mul_zero] at hid
      have hnum0 : xCoord r * yCoord B C r₂ - xCoord r₂ * yCoord B C r = 0 := by
        have := (div_eq_zero_iff.mp hid.symm).resolve_right (pow_ne_zero 2 hx1_ne_x2)
        exact eq_zero_of_pow_eq_zero this
      have hsq_eq : (xCoord r * yCoord B C r₂) ^ 2 = (xCoord r₂ * yCoord B C r) ^ 2 := by
        rw [sub_eq_zero.mp hnum0]
      have hpoly : (xCoord r) ^ 2 * ((xCoord r₂) ^ 3 + B * (xCoord r₂) ^ 2 + C * xCoord r₂) =
          (xCoord r₂) ^ 2 * ((xCoord r) ^ 3 + B * (xCoord r) ^ 2 + C * xCoord r) := by
        linear_combination hsq_eq - (xCoord r) ^ 2 * hC2 + (xCoord r₂) ^ 2 * hC1
      have hfact : xCoord r * xCoord r₂ * (xCoord r - xCoord r₂) *
          (xCoord r * xCoord r₂ - C) = 0 := by
        linear_combination -hpoly
      have hprodC : xCoord r * xCoord r₂ = C := by
        have h12 : xCoord r * xCoord r₂ * (xCoord r - xCoord r₂) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hx1_pos.ne' hx2_pos.ne') hx1_ne_x2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left h12)
      -- Sign check: x₁ y₂ = x₂ y₁ with x₁ > 0, x₂ > 0 forces r and r₂ to have the SAME sign!
      have hsgn : 0 < r * r₂ := by
        have hxy : r ^ 2 * (r₂ * Real.sqrt (r₂ ^ 4 + B * r₂ ^ 2 + C)) =
            r₂ ^ 2 * (r * Real.sqrt (r ^ 4 + B * r ^ 2 + C)) := by
          simpa [xCoord, yCoord] using sub_eq_zero.mp hnum0
        have hs1 : 0 < Real.sqrt (r ^ 4 + B * r ^ 2 + C) := Real.sqrt_pos.mpr (rad_pos hB hC r)
        have hs2 : 0 < Real.sqrt (r₂ ^ 4 + B * r₂ ^ 2 + C) := Real.sqrt_pos.mpr (rad_pos hB hC r₂)
        have hmul_r2 : r ^ 2 * r₂ ^ 2 * Real.sqrt (r₂ ^ 4 + B * r₂ ^ 2 + C) =
            (r * r₂) * (r₂ ^ 2 * Real.sqrt (r ^ 4 + B * r ^ 2 + C)) := by
          linear_combination r₂ * hxy
        have hlhs : 0 < r ^ 2 * r₂ ^ 2 * Real.sqrt (r₂ ^ 4 + B * r₂ ^ 2 + C) := by
          exact mul_pos (mul_pos (sq_pos_of_ne_zero hr0) (sq_pos_of_ne_zero hr₂)) hs2
        have hcoef : 0 < r₂ ^ 2 * Real.sqrt (r ^ 4 + B * r ^ 2 + C) :=
          mul_pos (sq_pos_of_ne_zero hr₂) hs1
        nlinarith
      have hrr2_sq : (r * r₂) ^ 2 = (Real.sqrt C) ^ 2 := by
        rw [Real.sq_sqrt hC.le, mul_pow]
        simpa [xCoord] using hprodC
      have hrr2 : r * r₂ = Real.sqrt C := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrr2_sq with h1 | h2
        · exact h1
        · linarith [Real.sqrt_pos.mpr hC]
      apply hneqC
      exact (eq_div_iff hr₂).mpr hrr2
    · exact hxpos
  have hin3 := inIdComp_addP hB hC (phi_inIdComp hB hC r) (phi_inIdComp hB hC r₂)
  rw [addP_eq_chord hreq hnegn] at hin3
  have hC3 : (chordY3 B C r₂ r) ^ 2 =
      (chordX3 B C r₂ r) ^ 3 + B * (chordX3 B C r₂ r) ^ 2 + C * (chordX3 B C r₂ r) := hin3.1
  have hy3_ne : chordY3 B C r₂ r ≠ 0 := by
    intro h0
    rw [h0] at hC3
    nlinarith [sq_pos_of_ne_zero hx3_pos.ne']
  -- Derivatives of x₁, y₁, chordLam, chordX3
  have hdx1 : HasDerivAt xCoord (2 * r) r := by
    refine (hasDerivAt_pow 2 r).congr_deriv ?_; norm_num
  have hdy1 : HasDerivAt (yCoord B C) ((3 * xCoord r ^ 2 + 2 * B * xCoord r + C) /
      (2 * yCoord B C r) * (2 * r)) r := by
    refine (hasDerivAt_yCoord hB hC r).congr_deriv ?_
    simp only [xCoord, yCoord]
    have hsne : Real.sqrt (r ^ 4 + B * r ^ 2 + C) ≠ 0 :=
      (Real.sqrt_pos.mpr (rad_pos hB hC r)).ne'
    field_simp [hr0, hsne]
  set x₁' : ℝ := 2 * r
  set y₁' : ℝ := (3 * xCoord r ^ 2 + 2 * B * xCoord r + C) / (2 * yCoord B C r) * (2 * r)
  have hdlam : HasDerivAt (chordLam B C r₂)
      ((y₁' * (xCoord r - xCoord r₂) - (yCoord B C r - yCoord B C r₂) * x₁') /
        (xCoord r - xCoord r₂) ^ 2) r :=
    (hdy1.sub_const _).div (hdx1.sub_const _) hx1_ne_x2
  set lam' := (y₁' * (xCoord r - xCoord r₂) - (yCoord B C r - yCoord B C r₂) * x₁') /
    (xCoord r - xCoord r₂) ^ 2
  have hdx3 : HasDerivAt (chordX3 B C r₂) (2 * chordLam B C r₂ r * lam' - x₁') r := by
    have hsq := hdlam.pow 2
    refine (((hsq.sub_const B).sub hdx1).sub_const (xCoord r₂)).congr_deriv ?_
    ring
  -- Euler's algebraic identity: (chordX3)' = (chordY3 / yCoord r) * (2 * r)
  have heuler : 2 * chordLam B C r₂ r * lam' - x₁' =
      (chordY3 B C r₂ r / yCoord B C r) * (2 * r) := by
    have hC1_3 : (yCoord B C r) ^ 3 =
        yCoord B C r * ((xCoord r) ^ 3 + B * (xCoord r) ^ 2 + C * xCoord r) := by
      rw [pow_succ, hC1]; ring
    have hC2_3 : (yCoord B C r₂) ^ 3 =
        yCoord B C r₂ * ((xCoord r₂) ^ 3 + B * (xCoord r₂) ^ 2 + C * xCoord r₂) := by
      rw [pow_succ, hC2]; ring
    dsimp [lam', y₁', x₁', chordY3, chordX3, chordLam]
    field_simp [hx1_ne_x2, hy1_ne]
    ring_nf
    rw [hC1_3, hC2_3, hC1, hC2]
    ring
  rw [heuler] at hdx3
  -- Locally `addTheta B C r₂` agrees with `σ * √(chordX3)`
  have hev_ne : ∀ᶠ u in nhds r, u ≠ r₂ ∧ u ≠ -r₂ :=
    Filter.Eventually.and (isOpen_ne.mem_nhds hreq) (isOpen_ne.mem_nhds hnegn)
  have hcont_y3 : ContinuousAt (chordY3 B C r₂) r := by
    have hcl : ContinuousAt (chordLam B C r₂) r := hdlam.continuousAt
    exact (hcl.mul (hdx1.continuousAt.sub hdx3.continuousAt)).sub hdy1.continuousAt
  set r₃ := addTheta B C r₂ r
  have hphi_r3 : Phi B C r₃ = .affine (chordX3 B C r₂ r) (chordY3 B C r₂ r) := by
    have h1 := phi_theta hB hC hin3 (by simp)
    simpa [r₃, addTheta, addP_eq_chord hreq hnegn] using h1
  have hr3_y : r₃ * Real.sqrt (r₃ ^ 4 + B * r₃ ^ 2 + C) = chordY3 B C r₂ r := by
    have := congrArg (fun p => match p with | .zero => (0 : ℝ) | .affine _ y => y) hphi_r3
    simpa [Phi] using this
  have hr3_x : r₃ ^ 2 = chordX3 B C r₂ r := by
    have := congrArg (fun p => match p with | .zero => (0 : ℝ) | .affine x _ => x) hphi_r3
    simpa [Phi] using this
  have hrad3 : Real.sqrt (r₃ ^ 4 + B * r₃ ^ 2 + C) ≠ 0 :=
    (Real.sqrt_pos.mpr (rad_pos hB hC r₃)).ne'
  have hsqx3 : Real.sqrt (chordX3 B C r₂ r) ≠ 0 := (Real.sqrt_pos.mpr hx3_pos).ne'
  have hsqx1 : Real.sqrt (r ^ 4 + B * r ^ 2 + C) ≠ 0 :=
    (Real.sqrt_pos.mpr (rad_pos hB hC r)).ne'
  rcases lt_or_gt_of_ne hy3_ne with hy3_neg | hy3_pos
  · have hev_y : ∀ᶠ u in nhds r, chordY3 B C r₂ u < 0 :=
      hcont_y3.eventually (gt_mem_nhds hy3_neg)
    have hcongr : addTheta B C r₂ =ᶠ[nhds r] fun u => -Real.sqrt (chordX3 B C r₂ u) := by
      filter_upwards [hev_ne, hev_y] with u ⟨hu1, hu2⟩ huy
      simp [addTheta, addP_eq_chord hu1 hu2, theta, not_le.mpr huy]
    have hd_th : HasDerivAt (addTheta B C r₂)
        (-(1 / (2 * Real.sqrt (chordX3 B C r₂ r)) *
          ((chordY3 B C r₂ r / yCoord B C r) * (2 * r)))) r :=
      (((hasDerivAt_real_sqrt hx3_pos).comp r hdx3).neg).congr_of_eventuallyEq hcongr
    have hcomp := (hasDerivAt_ellPhi hB hC r₃).comp r hd_th
    refine hcomp.congr_deriv ?_
    have hr3_eq : r₃ = -Real.sqrt (chordX3 B C r₂ r) := by
      simp [r₃, addTheta, addP_eq_chord hreq hnegn, theta, not_le.mpr hy3_neg]
    simp only [ellIntegrand]
    have hdy3 : -Real.sqrt (chordX3 B C r₂ r) * Real.sqrt (r₃ ^ 4 + B * r₃ ^ 2 + C) =
        chordY3 B C r₂ r := by rw [← hr3_eq, hr3_y]
    rw [← hdy3]
    dsimp only [yCoord]
    field_simp [hsqx1, hrad3, hsqx3, hr0]
  · have hev_y : ∀ᶠ u in nhds r, 0 < chordY3 B C r₂ u :=
      hcont_y3.eventually (lt_mem_nhds hy3_pos)
    have hcongr : addTheta B C r₂ =ᶠ[nhds r] fun u => Real.sqrt (chordX3 B C r₂ u) := by
      filter_upwards [hev_ne, hev_y] with u ⟨hu1, hu2⟩ huy
      simp [addTheta, addP_eq_chord hu1 hu2, theta, huy.le]
    have hd_th : HasDerivAt (addTheta B C r₂)
        (1 / (2 * Real.sqrt (chordX3 B C r₂ r)) *
          ((chordY3 B C r₂ r / yCoord B C r) * (2 * r))) r :=
      ((hasDerivAt_real_sqrt hx3_pos).comp r hdx3).congr_of_eventuallyEq hcongr
    have hcomp := (hasDerivAt_ellPhi hB hC r₃).comp r hd_th
    refine hcomp.congr_deriv ?_
    have hr3_eq : r₃ = Real.sqrt (chordX3 B C r₂ r) := by
      simp [r₃, addTheta, addP_eq_chord hreq hnegn, theta, hy3_pos.le]
    simp only [ellIntegrand]
    have hdy3 : Real.sqrt (chordX3 B C r₂ r) * Real.sqrt (r₃ ^ 4 + B * r₃ ^ 2 + C) =
        chordY3 B C r₂ r := by rw [← hr3_eq, hr3_y]
    rw [← hdy3]
    dsimp only [yCoord]
    field_simp [hsqx1, hrad3, hsqx3, hr0]

/-- Asymptotics as `|r| → ∞`: `Φ(r) + Φ(r₂) → Φ(r₂)`. -/
lemma tendsto_addTheta_atTop_or_atBot {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r₂ : ℝ)
    (l : Filter ℝ) (hl : Filter.Tendsto (fun r : ℝ => |r|) l Filter.atTop) :
    Filter.Tendsto (addTheta B C r₂) l (nhds r₂) := by
  have hinv_abs : Filter.Tendsto (fun r : ℝ => |r|⁻¹) l (nhds 0) :=
    tendsto_inv_atTop_zero.comp hl
  have hinv_r : Filter.Tendsto (fun r : ℝ => r⁻¹) l (nhds 0) :=
    squeeze_zero_norm (fun r => by simp) hinv_abs
  have hinv_r2 : Filter.Tendsto (fun r : ℝ => (r ^ 2)⁻¹) l (nhds 0) := by
    have : (fun r : ℝ => (r ^ 2)⁻¹) = fun r => r⁻¹ * r⁻¹ := by
      funext r; rw [sq, mul_inv]
    rw [this]; simpa using hinv_r.mul hinv_r
  have hinv_r4 : Filter.Tendsto (fun r : ℝ => (r ^ 4)⁻¹) l (nhds 0) := by
    have : (fun r : ℝ => (r ^ 4)⁻¹) = fun r => (r ^ 2)⁻¹ * (r ^ 2)⁻¹ := by
      funext r; have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      rw [this, mul_inv]
    rw [this]; simpa using hinv_r2.mul hinv_r2
  have hev_big : ∀ᶠ r in l, |r₂| + 1 < |r| :=
    hl.eventually (Filter.eventually_gt_atTop (|r₂| + 1))
  have hC2 := yCoord_sq hB hC r₂
  set x₂ := xCoord r₂
  set y₂ := yCoord B C r₂
  have hrad_lim : Filter.Tendsto (fun r : ℝ => Real.sqrt (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹))
      l (nhds 1) := by
    have h1 : Filter.Tendsto (fun r : ℝ => 1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) l (nhds 1) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_r2)).add
        (tendsto_const_nhds.mul hinv_r4)
    have h2 : Filter.Tendsto (fun r : ℝ => Real.sqrt (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹))
        l (nhds (Real.sqrt 1)) := Real.continuous_sqrt.continuousAt.tendsto.comp h1
    simpa using h2
  have hden1_lim : Filter.Tendsto (fun r : ℝ => 1 - x₂ * (r ^ 2)⁻¹) l (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_r2)
  have hden_lim : Filter.Tendsto (fun r : ℝ => (1 - x₂ * (r ^ 2)⁻¹) ^ 2) l (nhds 1) := by
    simpa using hden1_lim.pow 2
  have hy1_r4 : Filter.Tendsto (fun r => yCoord B C r / r ^ 4) l (nhds 0) := by
    have hnorm : Filter.Tendsto (fun r => |r|⁻¹ * Real.sqrt (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹))
        l (nhds 0) := by simpa using hinv_abs.mul hrad_lim
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [hev_big] with r hr
    have hr0 : r ≠ 0 := by intro h0; rw [h0, abs_zero] at hr; linarith [abs_nonneg r₂]
    have habs_pos : 0 < |r| := abs_pos.mpr hr0
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
    have hrad : r ^ 4 + B * r ^ 2 + C = r ^ 4 * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) := by
      field_simp [hr0]
    simp only [yCoord, Real.norm_eq_abs, abs_div, abs_mul]
    rw [hrad, Real.sqrt_mul (by positivity)]
    have hsq4 : Real.sqrt (r ^ 4) = r ^ 2 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq hr2_pos.le]
    rw [hsq4, abs_mul, abs_of_pos hr2_pos, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
    have hle : |r| * (r ^ 2 * Real.sqrt (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹)) / |r| ^ 4 =
        |r|⁻¹ * Real.sqrt (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) := by
      have hr2_abs : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      rw [hr2_abs]
      field_simp [habs_pos.ne']
    exact le_of_eq hle
  have hx3_lim : Filter.Tendsto (fun r => chordX3 B C r₂ r) l (nhds x₂) := by
    have heq : (fun r => chordX3 B C r₂ r - x₂) =ᶠ[l]
        fun r => (-2 * y₂ * (yCoord B C r / r ^ 4) +
          (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (r ^ 2)⁻¹ +
          (C * x₂ - x₂ ^ 3) * (r ^ 4)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹) ^ 2 := by
      filter_upwards [hev_big] with r hr
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hr; linarith [abs_nonneg r₂]
      have hxne : r ^ 2 - r₂ ^ 2 ≠ 0 := by
        intro h
        have habs : |r| = |r₂| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, sub_eq_zero.mp h]
        linarith
      have h1_sub : 1 - r₂ ^ 2 * (r ^ 2)⁻¹ ≠ 0 := by
        have : 1 - r₂ ^ 2 * (r ^ 2)⁻¹ = (r ^ 2 - r₂ ^ 2) / r ^ 2 := by field_simp [hr0]
        rw [this]; exact div_ne_zero hxne (pow_ne_zero 2 hr0)
      have hC1 : (yCoord B C r) ^ 2 = (r ^ 2) ^ 3 + B * (r ^ 2) ^ 2 + C * r ^ 2 := by
        simpa [xCoord] using yCoord_sq hB hC r
      have hC2' : y₂ ^ 2 = (r₂ ^ 2) ^ 3 + B * (r₂ ^ 2) ^ 2 + C * r₂ ^ 2 := hC2
      simp only [chordX3, chordLam, x₂, xCoord]
      field_simp [hxne, hr0, h1_sub]
      ring_nf
      rw [hC1, hC2']
      ring
    have hnum_lim : Filter.Tendsto (fun r =>
        -2 * y₂ * (yCoord B C r / r ^ 4) +
          (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (r ^ 2)⁻¹ +
          (C * x₂ - x₂ ^ 3) * (r ^ 4)⁻¹) l (nhds 0) := by
      have h1 : Filter.Tendsto (fun r => -2 * y₂ * (yCoord B C r / r ^ 4)) l (nhds 0) := by
        simpa using (tendsto_const_nhds (x := -2 * y₂)).mul hy1_r4
      have h2 : Filter.Tendsto (fun r => (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (r ^ 2)⁻¹) l (nhds 0) := by
        simpa using (tendsto_const_nhds (x := C + 3 * x₂ ^ 2 + 2 * B * x₂)).mul hinv_r2
      have h3 : Filter.Tendsto (fun r => (C * x₂ - x₂ ^ 3) * (r ^ 4)⁻¹) l (nhds 0) := by
        simpa using (tendsto_const_nhds (x := C * x₂ - x₂ ^ 3)).mul hinv_r4
      simpa using (h1.add h2).add h3
    have hdiv_lim : Filter.Tendsto (fun r =>
        (-2 * y₂ * (yCoord B C r / r ^ 4) +
          (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (r ^ 2)⁻¹ +
          (C * x₂ - x₂ ^ 3) * (r ^ 4)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹) ^ 2) l (nhds 0) := by
      have hq := hnum_lim.div hden_lim one_ne_zero
      rw [zero_div] at hq
      exact hq
    have hsub_lim : Filter.Tendsto (fun r => chordX3 B C r₂ r - x₂) l (nhds 0) :=
      hdiv_lim.congr' heq.symm
    simpa using hsub_lim.add_const x₂
  have hy3_lim : Filter.Tendsto (fun r => chordY3 B C r₂ r) l (nhds y₂) := by
    have heq : (fun r => chordY3 B C r₂ r) =ᶠ[l]
        fun r =>
          (2 * y₂ * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) -
            (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (yCoord B C r / r ^ 4) -
            (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4) * (r ^ 2)⁻¹) /
            (1 - x₂ * (r ^ 2)⁻¹) ^ 3 -
          y₂ * (1 - chordX3 B C r₂ r * (r ^ 2)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹) := by
      filter_upwards [hev_big] with r hr
      have hr0 : r ≠ 0 := by intro h0; rw [h0, abs_zero] at hr; linarith [abs_nonneg r₂]
      have hxne : r ^ 2 - r₂ ^ 2 ≠ 0 := by
        intro h
        have habs : |r| = |r₂| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, sub_eq_zero.mp h]
        linarith
      have h1_sub : 1 - r₂ ^ 2 * (r ^ 2)⁻¹ ≠ 0 := by
        have : 1 - r₂ ^ 2 * (r ^ 2)⁻¹ = (r ^ 2 - r₂ ^ 2) / r ^ 2 := by field_simp [hr0]
        rw [this]; exact div_ne_zero hxne (pow_ne_zero 2 hr0)
      have hC1 : (yCoord B C r) ^ 2 = (r ^ 2) ^ 3 + B * (r ^ 2) ^ 2 + C * r ^ 2 := by
        simpa [xCoord] using yCoord_sq hB hC r
      have hC2' : y₂ ^ 2 = (r₂ ^ 2) ^ 3 + B * (r₂ ^ 2) ^ 2 + C * r₂ ^ 2 := hC2
      have hsplit : chordY3 B C r₂ r =
          yCoord B C r * (x₂ - chordX3 B C r₂ r) / (r ^ 2 - r₂ ^ 2) -
          y₂ * (r ^ 2 - chordX3 B C r₂ r) / (r ^ 2 - r₂ ^ 2) := by
        simp only [chordY3, chordLam, x₂, xCoord]
        change (yCoord B C r - y₂) / (r ^ 2 - r₂ ^ 2) * (r ^ 2 - chordX3 B C r₂ r) -
          yCoord B C r = _
        field_simp [hxne]
        ring
      have hdiffX : chordX3 B C r₂ r - x₂ =
          (-2 * y₂ * (yCoord B C r / r ^ 4) +
            (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (r ^ 2)⁻¹ +
            (C * x₂ - x₂ ^ 3) * (r ^ 4)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹) ^ 2 := by
        simp only [chordX3, chordLam, x₂, xCoord]
        field_simp [hxne, hr0, h1_sub]
        ring_nf
        rw [hC1, hC2']
        ring
      have hterm1 : yCoord B C r * (x₂ - chordX3 B C r₂ r) / (r ^ 2 - r₂ ^ 2) =
          (2 * y₂ * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) -
            (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (yCoord B C r / r ^ 4) -
            (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4) * (r ^ 2)⁻¹) /
            (1 - x₂ * (r ^ 2)⁻¹) ^ 3 := by
        have hneg : x₂ - chordX3 B C r₂ r = -(chordX3 B C r₂ r - x₂) := by ring
        rw [hneg, hdiffX]
        simp only [x₂, xCoord]
        field_simp [hxne, hr0, h1_sub]
        ring_nf
        rw [hC1]
        ring
      have hterm2 : y₂ * (r ^ 2 - chordX3 B C r₂ r) / (r ^ 2 - r₂ ^ 2) =
          y₂ * (1 - chordX3 B C r₂ r * (r ^ 2)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹) := by
        simp only [x₂, xCoord]
        field_simp [hxne, hr0, h1_sub]
      rw [hsplit, hterm1, hterm2]
    have ht1 : Filter.Tendsto (fun r =>
        (2 * y₂ * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) -
          (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (yCoord B C r / r ^ 4) -
          (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4) * (r ^ 2)⁻¹) /
          (1 - x₂ * (r ^ 2)⁻¹) ^ 3) l (nhds (2 * y₂)) := by
      have ha : Filter.Tendsto (fun r => 2 * y₂ * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹))
          l (nhds (2 * y₂)) := by
        have h1 : Filter.Tendsto (fun r : ℝ => 1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) l (nhds 1) := by
          simpa using (tendsto_const_nhds.add ((tendsto_const_nhds (x := B)).mul hinv_r2)).add
            ((tendsto_const_nhds (x := C)).mul hinv_r4)
        simpa using (tendsto_const_nhds (x := 2 * y₂)).mul h1
      have hb : Filter.Tendsto (fun r => (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (yCoord B C r / r ^ 4))
          l (nhds 0) := by
        simpa using (tendsto_const_nhds (x := C + 3 * x₂ ^ 2 + 2 * B * x₂)).mul hy1_r4
      have hc : Filter.Tendsto (fun r => (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4) * (r ^ 2)⁻¹)
          l (nhds 0) := by
        have h1 : Filter.Tendsto (fun r => (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4)) l (nhds 0) := by
          simpa using (tendsto_const_nhds (x := C * x₂ - x₂ ^ 3)).mul hy1_r4
        simpa using h1.mul hinv_r2
      have hnum : Filter.Tendsto (fun r =>
          2 * y₂ * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) -
          (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (yCoord B C r / r ^ 4) -
          (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4) * (r ^ 2)⁻¹) l (nhds (2 * y₂)) := by
        simpa using (ha.sub hb).sub hc
      have hden3 : Filter.Tendsto (fun r => (1 - x₂ * (r ^ 2)⁻¹) ^ 3) l (nhds 1) := by
        simpa using hden1_lim.pow 3
      have hq := hnum.div hden3 one_ne_zero
      rw [div_one] at hq
      exact hq
    have ht2 : Filter.Tendsto (fun r =>
        y₂ * (1 - chordX3 B C r₂ r * (r ^ 2)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹)) l (nhds y₂) := by
      have hprod : Filter.Tendsto (fun r => chordX3 B C r₂ r * (r ^ 2)⁻¹) l (nhds 0) := by
        simpa using hx3_lim.mul hinv_r2
      have h1 : Filter.Tendsto (fun r => y₂ * (1 - chordX3 B C r₂ r * (r ^ 2)⁻¹)) l (nhds y₂) := by
        simpa using (tendsto_const_nhds (x := y₂)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod)
      have hq := h1.div hden1_lim one_ne_zero
      rw [div_one] at hq
      exact hq
    have hdiff : Filter.Tendsto (fun r =>
        (2 * y₂ * (1 + B * (r ^ 2)⁻¹ + C * (r ^ 4)⁻¹) -
          (C + 3 * x₂ ^ 2 + 2 * B * x₂) * (yCoord B C r / r ^ 4) -
          (C * x₂ - x₂ ^ 3) * (yCoord B C r / r ^ 4) * (r ^ 2)⁻¹) /
          (1 - x₂ * (r ^ 2)⁻¹) ^ 3 -
        y₂ * (1 - chordX3 B C r₂ r * (r ^ 2)⁻¹) / (1 - x₂ * (r ^ 2)⁻¹)) l (nhds y₂) := by
      have h := ht1.sub ht2
      have h2y : 2 * y₂ - y₂ = y₂ := by ring
      rwa [h2y] at h
    exact hdiff.congr' heq.symm
  -- Deduce `addTheta B C r₂ → r₂` from `chordX3 → x₂` and `chordY3 → y₂`:
  have hcongr : addTheta B C r₂ =ᶠ[l] fun r => theta (.affine (chordX3 B C r₂ r) (chordY3 B C r₂ r)) := by
    filter_upwards [hev_big] with r hr
    have h1 : r ≠ r₂ := fun h => by rw [h] at hr; linarith
    have h2 : r ≠ -r₂ := fun h => by rw [h, abs_neg] at hr; linarith
    simp only [addTheta, addP_eq_chord h1 h2]
  have htheta_r2 : theta (.affine x₂ y₂) = r₂ := by
    simpa [Phi, x₂, y₂, xCoord, yCoord] using theta_phi hB hC r₂
  suffices h : Filter.Tendsto (fun r => theta (.affine (chordX3 B C r₂ r) (chordY3 B C r₂ r)))
      l (nhds (theta (.affine x₂ y₂))) by
    rw [htheta_r2] at h
    exact h.congr' hcongr.symm
  by_cases hy0 : y₂ = 0
  · have hr2_0 : r₂ = 0 := by
      by_contra h
      exact yCoord_ne_zero hB hC h hy0
    have hx0 : x₂ = 0 := by simp [x₂, xCoord, hr2_0]
    have hval : theta (.affine x₂ y₂) = 0 := by simp [theta, hy0, hx0]
    rw [hval]
    have hsq : Filter.Tendsto (fun r => Real.sqrt (chordX3 B C r₂ r)) l (nhds 0) := by
      have h1 : Filter.Tendsto (fun r => Real.sqrt (chordX3 B C r₂ r)) l (nhds (Real.sqrt x₂)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hx3_lim
      simpa [hx0] using h1
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [hev_big] with r _
    by_cases h : 0 ≤ chordY3 B C r₂ r
    · rw [theta, if_pos h, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [theta, if_neg h, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hev : ∀ᶠ r in l, chordY3 B C r₂ r < 0 := hy3_lim.eventually (gt_mem_nhds hlt)
      have hc : (fun r => -Real.sqrt (chordX3 B C r₂ r)) =ᶠ[l]
          (fun r => theta (.affine (chordX3 B C r₂ r) (chordY3 B C r₂ r))) := by
        filter_upwards [hev] with r hr
        simp [theta, not_le.mpr hr]
      have hval : theta (.affine x₂ y₂) = -Real.sqrt x₂ := by simp [theta, not_le.mpr hlt]
      rw [hval]
      have hsq : Filter.Tendsto (fun r => -Real.sqrt (chordX3 B C r₂ r)) l (nhds (-Real.sqrt x₂)) :=
        Filter.Tendsto.neg
          (show Filter.Tendsto (fun r => Real.sqrt (chordX3 B C r₂ r)) l (nhds (Real.sqrt x₂)) from
            Real.continuous_sqrt.continuousAt.tendsto.comp hx3_lim)
      exact hsq.congr' hc
    · have hev : ∀ᶠ r in l, 0 < chordY3 B C r₂ r := hy3_lim.eventually (lt_mem_nhds hgt)
      have hc : (fun r => Real.sqrt (chordX3 B C r₂ r)) =ᶠ[l]
          (fun r => theta (.affine (chordX3 B C r₂ r) (chordY3 B C r₂ r))) := by
        filter_upwards [hev] with r hr
        simp [theta, hr.le]
      have hval : theta (.affine x₂ y₂) = Real.sqrt x₂ := by simp [theta, hgt.le]
      rw [hval]
      have hsq : Filter.Tendsto (fun r => Real.sqrt (chordX3 B C r₂ r)) l (nhds (Real.sqrt x₂)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hx3_lim
      exact hsq.congr' hc

/-- Euler's addition law in raw elliptic-integral coordinates on `E°`. -/
lemma euler_add_nonzero {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {r₂ r : ℝ}
    (hr₂ : r₂ ≠ 0) (hnegn : r ≠ -r₂) :
    ellPhi B C (addTheta B C r₂ r) - ellPhi B C r =
      if r < -r₂ then ellPhi B C r₂ + ellOmega B C else ellPhi B C r₂ - ellOmega B C := by
  let F : ℝ → ℝ := fun u => ellPhi B C (addTheta B C r₂ u) - ellPhi B C u
  let S : Finset ℝ := {r₂, 0, Real.sqrt C / r₂}
  have hcont : ∀ u : ℝ, u ≠ -r₂ → ContinuousAt F u := fun u hu =>
    ((ellPhi_continuous hB hC).continuousAt.comp (continuousAt_addTheta hB hC hr₂ hu)).sub
      (ellPhi_continuous hB hC).continuousAt
  have hderiv : ∀ u : ℝ, u ≠ -r₂ → u ∉ S → HasDerivAt F 0 u := by
    intro u huneg huS
    have hu1 : u ≠ r₂ := fun h => huS (by simp [S, h])
    have hu2 : u ≠ 0 := fun h => huS (by simp [S, h])
    have hu3 : u ≠ Real.sqrt C / r₂ := fun h => huS (by simp [S, h])
    have h1 := hasDerivAt_ellPhi_addTheta hB hC hr₂ hu2 hu1 huneg hu3
    have h2 := hasDerivAt_ellPhi hB hC u
    refine (h1.sub h2).congr_deriv ?_
    ring
  change F r = _
  by_cases hlt : r < -r₂
  · rw [if_pos hlt]
    have hconst : ∀ L : ℝ, L ≤ r → F L = F r := by
      intro L hLr
      symm
      exact eq_of_continuousOn_deriv_zero_except_finite hLr
        (fun x hx => (hcont x (by linarith [hx.2])).continuousWithinAt)
        S (fun x hx hxS => hderiv x (by linarith [hx.2]) hxS)
    have htend : Filter.Tendsto F Filter.atBot (nhds (ellPhi B C r₂ + ellOmega B C)) := by
      have habs : Filter.Tendsto (fun u : ℝ => |u|) Filter.atBot Filter.atTop := by
        have hneg : Filter.Tendsto (fun u : ℝ => -u) Filter.atBot Filter.atTop :=
          Filter.tendsto_neg_atBot_atTop
        refine hneg.congr' ?_
        filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with u hu
        exact (abs_of_neg hu).symm
      have hth := tendsto_addTheta_atTop_or_atBot hB hC r₂ Filter.atBot habs
      have h1 : Filter.Tendsto (fun u => ellPhi B C (addTheta B C r₂ u))
          Filter.atBot (nhds (ellPhi B C r₂)) :=
        (ellPhi_continuous hB hC).continuousAt.tendsto.comp hth
      have hsub := h1.sub (tendsto_ellPhi_atBot hB hC)
      simpa [F, sub_neg_eq_add] using hsub
    have hconst_ev : F =ᶠ[Filter.atBot] fun _ => F r :=
      Filter.eventually_atBot.mpr ⟨r, hconst⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) htend
  · rw [if_neg hlt]
    have hgt : -r₂ < r := lt_of_le_of_ne (not_lt.mp hlt) hnegn.symm
    have hconst : ∀ R : ℝ, r ≤ R → F R = F r := by
      intro R hrR
      exact eq_of_continuousOn_deriv_zero_except_finite hrR
        (fun x hx => (hcont x (by linarith [hx.1])).continuousWithinAt)
        S (fun x hx hxS => hderiv x (by linarith [hx.1]) hxS)
    have htend : Filter.Tendsto F Filter.atTop (nhds (ellPhi B C r₂ - ellOmega B C)) := by
      have habs : Filter.Tendsto (fun u : ℝ => |u|) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_id.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        exact (abs_of_pos hu).symm
      have hth := tendsto_addTheta_atTop_or_atBot hB hC r₂ Filter.atTop habs
      have h1 : Filter.Tendsto (fun u => ellPhi B C (addTheta B C r₂ u))
          Filter.atTop (nhds (ellPhi B C r₂)) :=
        (ellPhi_continuous hB hC).continuousAt.tendsto.comp hth
      exact h1.sub (tendsto_ellPhi_atTop hB hC)
    have hconst_ev : F =ᶠ[Filter.atTop] fun _ => F r :=
      Filter.eventually_atTop.mpr ⟨r, hconst⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) htend

/-- Normalized elliptic-integral angle `ψ : E° → [0, 1)`. -/
noncomputable def psiNorm (B C : ℝ) : Pt ℝ → ℝ
  | .zero => 0
  | P => (ellOmega B C + ellPhi B C (theta P)) / (2 * ellOmega B C)

lemma psiNorm_zero (B C : ℝ) : psiNorm B C .zero = 0 := rfl

lemma psiNorm_phi {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (r : ℝ) :
    psiNorm B C (Phi B C r) = (ellOmega B C + ellPhi B C r) / (2 * ellOmega B C) := by
  simp only [psiNorm, Phi]
  have hth : theta (Pt.affine (r ^ 2) (r * Real.sqrt (r ^ 4 + B * r ^ 2 + C))) = r :=
    theta_phi hB hC r
  rw [hth]

lemma psiNorm_nonneg {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (P : Pt ℝ) :
    0 ≤ psiNorm B C P := by
  cases P with
  | zero => exact le_refl 0
  | affine x y =>
    simp only [psiNorm]
    have hΩ := ellOmega_pos hB hC
    have hlt := neg_ellOmega_lt_ellPhi hB hC (theta (.affine x y))
    exact div_nonneg (by linarith) (by linarith)

lemma psiNorm_lt_one {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (P : Pt ℝ) :
    psiNorm B C P < 1 := by
  cases P with
  | zero => exact zero_lt_one
  | affine x y =>
    simp only [psiNorm]
    have hΩ := ellOmega_pos hB hC
    have hlt := ellPhi_lt_ellOmega hB hC (theta (.affine x y))
    rw [div_lt_one (by linarith)]
    linarith

lemma psiNorm_pos_of_ne_zero {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P : Pt ℝ} (h : P ≠ .zero) :
    0 < psiNorm B C P := by
  cases P with
  | zero => exact (h rfl).elim
  | affine x y =>
    simp only [psiNorm]
    have hΩ := ellOmega_pos hB hC
    have hlt := neg_ellOmega_lt_ellPhi hB hC (theta (.affine x y))
    exact div_pos (by linarith) (by linarith)

lemma psiNorm_eq_zero_iff {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (P : Pt ℝ) :
    psiNorm B C P = 0 ↔ P = .zero := by
  constructor
  · intro h
    by_contra hne
    linarith [psiNorm_pos_of_ne_zero hB hC hne]
  · rintro rfl; rfl

lemma psiNorm_inj {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P Q : Pt ℝ}
    (hP : InIdComp B C P) (hQ : InIdComp B C Q) (heq : psiNorm B C P = psiNorm B C Q) :
    P = Q := by
  by_cases hP0 : P = .zero
  · subst hP0
    symm
    exact (psiNorm_eq_zero_iff hB hC Q).mp heq.symm
  · by_cases hQ0 : Q = .zero
    · subst hQ0
      exact (psiNorm_eq_zero_iff hB hC P).mp heq
    · have hΩ := ellOmega_pos hB hC
      rw [← phi_theta hB hC hP hP0, ← phi_theta hB hC hQ hQ0] at heq ⊢
      rw [psiNorm_phi hB hC, psiNorm_phi hB hC] at heq
      have h2Ω : 2 * ellOmega B C ≠ 0 := by linarith
      have hphi : ellPhi B C (theta P) = ellPhi B C (theta Q) := by
        have h1 := (div_left_inj' h2Ω).mp heq
        linarith
      rw [(ellPhi_strictMono hB hC).injective hphi]

/-- Main homomorphism theorem: `ψ(P₁ + P₂) = Int.fract (ψ(P₁) + ψ(P₂))` on `E°`. -/
lemma psiNorm_addP {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P₁ P₂ : Pt ℝ}
    (hP₁ : InIdComp B C P₁) (hP₂ : InIdComp B C P₂) :
    psiNorm B C (addP B C P₁ P₂) = Int.fract (psiNorm B C P₁ + psiNorm B C P₂) := by
  have hΩ := ellOmega_pos hB hC
  have h2Ω : 2 * ellOmega B C ≠ 0 := by linarith
  by_cases h1 : P₁ = .zero
  · subst h1
    rw [zero_addP, psiNorm_zero, zero_add]
    exact (Int.fract_eq_self.mpr ⟨psiNorm_nonneg hB hC P₂, psiNorm_lt_one hB hC P₂⟩).symm
  · by_cases h2 : P₂ = .zero
    · subst h2
      rw [addP_zero, psiNorm_zero, add_zero]
      exact (Int.fract_eq_self.mpr ⟨psiNorm_nonneg hB hC P₁, psiNorm_lt_one hB hC P₁⟩).symm
    · rw [← phi_theta hB hC hP₁ h1, ← phi_theta hB hC hP₂ h2]
      set r₁ := theta P₁
      set r₂ := theta P₂
      by_cases hneg : r₁ = -r₂
      · have hsum0 : addP B C (Phi B C r₁) (Phi B C r₂) = .zero := by
          rw [hneg]
          simp only [addP, Phi]
          have hsq : (-r₂) ^ 2 = r₂ ^ 2 := by ring
          have h4 : (-r₂) ^ 4 = r₂ ^ 4 := by ring
          rw [hsq, h4, if_pos rfl, neg_mul, if_pos rfl]
        rw [hsum0, psiNorm_zero, psiNorm_phi hB hC, psiNorm_phi hB hC, hneg, ellPhi_neg hB hC]
        have h1eq : (ellOmega B C + -ellPhi B C r₂) / (2 * ellOmega B C) +
            (ellOmega B C + ellPhi B C r₂) / (2 * ellOmega B C) = (1 : ℤ) := by
          field_simp [h2Ω]; ring
        rw [h1eq, Int.fract_intCast]
      · have hadd_ne : addP B C (Phi B C r₁) (Phi B C r₂) ≠ .zero := by
          intro h0
          simp only [addP, Phi] at h0
          split_ifs at h0 with hx hy
          · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with heq' | hneg'
            · rw [heq'] at hy
              have hy0 : r₂ * Real.sqrt (r₂ ^ 4 + B * r₂ ^ 2 + C) = 0 := by linarith
              have hr0 : r₂ = 0 :=
                (mul_eq_zero.mp hy0).resolve_right (Real.sqrt_pos.mpr (rad_pos hB hC r₂)).ne'
              exact hneg (by rw [heq', hr0, neg_zero])
            · exact hneg hneg'
        have hin := inIdComp_addP hB hC (phi_inIdComp hB hC r₁) (phi_inIdComp hB hC r₂)
        have hpsi_lhs : psiNorm B C (addP B C (Phi B C r₁) (Phi B C r₂)) =
            (ellOmega B C + ellPhi B C (addTheta B C r₂ r₁)) / (2 * ellOmega B C) := by
          conv_lhs => rw [← phi_theta hB hC hin hadd_ne]
          exact psiNorm_phi hB hC _
        rw [hpsi_lhs, psiNorm_phi hB hC, psiNorm_phi hB hC]
        have heuler : ellPhi B C (addTheta B C r₂ r₁) - ellPhi B C r₁ =
            if r₁ < -r₂ then ellPhi B C r₂ + ellOmega B C
            else ellPhi B C r₂ - ellOmega B C := by
          by_cases hr2 : r₂ = 0
          · rw [hr2]
            have hr1_ne : r₁ ≠ 0 := by rw [hr2, neg_zero] at hneg; exact hneg
            simpa [ellPhi_zero] using euler_add_zero_right hB hC hr1_ne
          · exact euler_add_nonzero hB hC hr2 hneg
        have hlt_iff : r₁ < -r₂ ↔
            (ellOmega B C + ellPhi B C r₁) / (2 * ellOmega B C) +
              (ellOmega B C + ellPhi B C r₂) / (2 * ellOmega B C) < 1 := by
          have hsum_eq : (ellOmega B C + ellPhi B C r₁) / (2 * ellOmega B C) +
              (ellOmega B C + ellPhi B C r₂) / (2 * ellOmega B C) =
              1 + (ellPhi B C r₁ + ellPhi B C r₂) / (2 * ellOmega B C) := by
            field_simp [h2Ω]; ring
          rw [hsum_eq]
          constructor
          · intro hlt
            have h1' : ellPhi B C r₁ < ellPhi B C (-r₂) := ellPhi_strictMono hB hC hlt
            rw [ellPhi_neg hB hC] at h1'
            have hdiv : (ellPhi B C r₁ + ellPhi B C r₂) / (2 * ellOmega B C) < 0 :=
              div_neg_of_neg_of_pos (by linarith) (by linarith)
            linarith
          · intro hlt
            have hdiv : (ellPhi B C r₁ + ellPhi B C r₂) / (2 * ellOmega B C) < 0 := by linarith
            have hneg_sum : ellPhi B C r₁ + ellPhi B C r₂ < 0 :=
              (div_neg_iff.mp hdiv).elim (fun ⟨_, h⟩ => by linarith) (fun ⟨h, _⟩ => h)
            have h1' : ellPhi B C r₁ < ellPhi B C (-r₂) := by
              rw [ellPhi_neg hB hC]; linarith
            exact (ellPhi_strictMono hB hC).lt_iff_lt.mp h1'
        symm
        rw [Int.fract_eq_iff]
        refine ⟨?_, ?_, ?_⟩
        · have := neg_ellOmega_lt_ellPhi hB hC (addTheta B C r₂ r₁)
          exact div_nonneg (by linarith) (by linarith)
        · have := ellPhi_lt_ellOmega hB hC (addTheta B C r₂ r₁)
          rw [div_lt_one (by linarith)]; linarith
        · by_cases hlt : r₁ < -r₂
          · rw [if_pos hlt] at heuler
            refine ⟨0, ?_⟩
            push_cast
            field_simp [h2Ω]
            linarith
          · rw [if_neg hlt] at heuler
            refine ⟨1, ?_⟩
            push_cast
            field_simp [h2Ω]
            linarith

lemma psiNorm_nsmulP {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P : Pt ℝ}
    (hP : InIdComp B C P) (k : ℕ) :
    psiNorm B C (nsmulP B C k P) = Int.fract ((k : ℝ) * psiNorm B C P) := by
  induction k with
  | zero => simp [nsmulP, psiNorm_zero]
  | succ k ih =>
    simp only [nsmulP]
    rw [psiNorm_addP hB hC (inIdComp_nsmulP hB hC hP k) hP, ih]
    have hfract : ∀ x y : ℝ, Int.fract (Int.fract x + y) = Int.fract (x + y) := by
      intro x y
      have : Int.fract x + y = (x + y) + ((-⌊x⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      rw [this, Int.fract_add_intCast]
    rw [hfract]
    congr 1
    push_cast; ring

/-- Associativity of `addP` on the real identity component `E°`. -/
lemma addP_assoc_inIdComp {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P₁ P₂ P₃ : Pt ℝ}
    (h1 : InIdComp B C P₁) (h2 : InIdComp B C P₂) (h3 : InIdComp B C P₃) :
    addP B C (addP B C P₁ P₂) P₃ = addP B C P₁ (addP B C P₂ P₃) := by
  apply psiNorm_inj hB hC (inIdComp_addP hB hC (inIdComp_addP hB hC h1 h2) h3)
    (inIdComp_addP hB hC h1 (inIdComp_addP hB hC h2 h3))
  rw [psiNorm_addP hB hC (inIdComp_addP hB hC h1 h2) h3,
    psiNorm_addP hB hC h1 h2,
    psiNorm_addP hB hC h1 (inIdComp_addP hB hC h2 h3),
    psiNorm_addP hB hC h2 h3]
  have hf1 : ∀ x y : ℝ, Int.fract (Int.fract x + y) = Int.fract (x + y) := fun x y => by
    have : Int.fract x + y = (x + y) + ((-⌊x⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
    rw [this, Int.fract_add_intCast]
  have hf2 : ∀ x y : ℝ, Int.fract (x + Int.fract y) = Int.fract (x + y) := fun x y => by
    have : x + Int.fract y = (x + y) + ((-⌊y⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
    rw [this, Int.fract_add_intCast]
  rw [hf1, hf2, add_assoc]

lemma nsmulP_add_inIdComp {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P : Pt ℝ}
    (hP : InIdComp B C P) (a b : ℕ) :
    nsmulP B C (a + b) P = addP B C (nsmulP B C a P) (nsmulP B C b P) := by
  induction b with
  | zero => simp [nsmulP, addP_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, nsmulP, ih, nsmulP]
    exact addP_assoc_inIdComp hB hC (inIdComp_nsmulP hB hC hP a) (inIdComp_nsmulP hB hC hP b) hP

lemma nsmulP_mul_inIdComp {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {P : Pt ℝ}
    (hP : InIdComp B C P) (a b : ℕ) :
    nsmulP B C (a * b) P = nsmulP B C a (nsmulP B C b P) := by
  induction a with
  | zero => simp [nsmulP]
  | succ a ih =>
    rw [Nat.succ_mul, nsmulP_add_inIdComp hB hC hP (a * b) b, ih, nsmulP]

/-- 1D Kronecker density on `(0, 1)`: if `Int.fract (N * α) ≠ 0` for all `N ≥ 1`,
    then `{Int.fract (N * α) | N ≥ 1}` intersects every non-empty open subinterval `(u, v) ⊆ (0, 1)`. -/
lemma kronecker_density_open {α u v : ℝ}
    (hirr : ∀ N : ℕ, 0 < N → Int.fract ((N : ℝ) * α) ≠ 0)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ N : ℕ, 0 < N ∧ u < Int.fract ((N : ℝ) * α) ∧ Int.fract ((N : ℝ) * α) < v := by
  set ε : ℝ := min ((v - u) / 2) (min u (1 - v))
  have hε : 0 < ε := by
    simp only [ε, lt_min_iff]
    exact ⟨by linarith, hu, by linarith⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0] at hM
    have : 0 < 1 / ε := div_pos one_pos hε
    linarith
  have hMinv : (1 : ℝ) / (M : ℝ) < ε := by
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
    rw [div_lt_iff₀ hMp]
    have h1 := (div_lt_iff₀ hε).mp hM
    linarith
  -- Pigeonhole on `k ↦ ⌊M * fract (k * α)⌋` for `k ∈ Fin (M + 1)` into `Fin M`:
  let bucket : Fin (M + 1) → Fin M := fun k =>
    ⟨Int.toNat ⌊(M : ℝ) * Int.fract ((k.val : ℝ) * α)⌋, by
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
      have hlt : (M : ℝ) * Int.fract ((k.val : ℝ) * α) < M := by
        nlinarith [Int.fract_lt_one ((k.val : ℝ) * α)]
      have hfl : ⌊(M : ℝ) * Int.fract ((k.val : ℝ) * α)⌋ < (M : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega⟩
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  -- WLOG `i.val < j.val`:
  have hpair : ∃ a b : ℕ, a < b ∧
      |Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)| < (1 : ℝ) / (M : ℝ) := by
    have hstep : ∀ x y : Fin (M + 1), x.val < y.val → bucket x = bucket y →
        |Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α)| < (1 : ℝ) / (M : ℝ) := by
      intro x y _ hxy
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
      have hnnx : 0 ≤ (M : ℝ) * Int.fract ((x.val : ℝ) * α) :=
        mul_nonneg hMp.le (Int.fract_nonneg _)
      have hnny : 0 ≤ (M : ℝ) * Int.fract ((y.val : ℝ) * α) :=
        mul_nonneg hMp.le (Int.fract_nonneg _)
      have hfl_eq : ⌊(M : ℝ) * Int.fract ((x.val : ℝ) * α)⌋ =
          ⌊(M : ℝ) * Int.fract ((y.val : ℝ) * α)⌋ := by
        have hval := congrArg Fin.val hxy
        dsimp [bucket] at hval
        have hfx : 0 ≤ ⌊(M : ℝ) * Int.fract ((x.val : ℝ) * α)⌋ := Int.floor_nonneg.mpr hnnx
        have hfy : 0 ≤ ⌊(M : ℝ) * Int.fract ((y.val : ℝ) * α)⌋ := Int.floor_nonneg.mpr hnny
        omega
      have hx1 := Int.floor_le ((M : ℝ) * Int.fract ((x.val : ℝ) * α))
      have hx2 := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((x.val : ℝ) * α))
      have hy1 := Int.floor_le ((M : ℝ) * Int.fract ((y.val : ℝ) * α))
      have hy2 := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((y.val : ℝ) * α))
      rw [← hfl_eq] at hy1 hy2
      have hdiff : |(M : ℝ) * Int.fract ((y.val : ℝ) * α) -
          (M : ℝ) * Int.fract ((x.val : ℝ) * α)| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have hfact : |(M : ℝ) * (Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α))| < 1 := by
        simpa [mul_sub] using hdiff
      rw [abs_mul, abs_of_pos hMp] at hfact
      rw [lt_div_iff₀ hMp]
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, hstep i j hlt hbuck⟩
    · exact ⟨j.val, i.val, hgt, hstep j i hgt hbuck.symm⟩
  obtain ⟨a, b, hab, hdist⟩ := hpair
  set d : ℕ := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  set δ : ℝ := Int.fract ((d : ℝ) * α)
  have hδ_pos : 0 < δ := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (hirr d hd_pos))
  have hδ_lt1 : δ < 1 := Int.fract_lt_one _
  have hδ_small : δ < (1 : ℝ) / (M : ℝ) ∨ 1 - (1 : ℝ) / (M : ℝ) < δ := by
    have hdiff_eq : (d : ℝ) * α = (Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)) +
        ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) := by
      have hba : (d : ℝ) = (b : ℝ) - (a : ℝ) := by
        dsimp [d]; rw [Nat.cast_sub hab.le]
      rw [hba, Int.fract, Int.fract]
      push_cast
      ring
    have hfr : δ = Int.fract (Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)) := by
      dsimp [δ]
      rw [hdiff_eq, Int.fract_add_intCast]
    have hbounds := abs_lt.mp hdist
    have h1M_lt1 : (1 : ℝ) / (M : ℝ) < 1 := by
      have : ε ≤ u := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    by_cases hnn : 0 ≤ Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)
    · left
      rw [hfr, Int.fract_eq_self.mpr ⟨hnn, by linarith⟩]
      exact hbounds.2
    · right
      push Not at hnn
      have hadd1 : Int.fract (Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)) =
          Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α) + 1 := by
        have h1 : Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α) =
            (Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α) + 1) + ((-1 : ℤ) : ℝ) := by
          push_cast; ring
        conv_lhs => rw [h1]
        rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr, hadd1]
      linarith
  have hε_le : ε ≤ (v - u) / 2 := min_le_left _ _
  rcases hδ_small with hδ_lt | hδ_gt
  · -- Step forward by `δ < ε ≤ (v - u)/2`
    set m : ℕ := Int.toNat ⌊u / δ⌋ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_cast : (m : ℝ) = (⌊u / δ⌋ : ℝ) + 1 := by
      have hu_nn : 0 ≤ u / δ := div_nonneg hu.le hδ_pos.le
      have hfl_nn : 0 ≤ ⌊u / δ⌋ := Int.floor_nonneg.mpr hu_nn
      have h1 : ((Int.toNat ⌊u / δ⌋ : ℕ) : ℝ) = (⌊u / δ⌋ : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
      dsimp [m]; push_cast; rw [h1]
    have hm_gt : u < (m : ℝ) * δ := by
      rw [hm_cast]
      have := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (u / δ))
      linarith
    have hm_lt : (m : ℝ) * δ < v := by
      rw [hm_cast]
      have hle : (⌊u / δ⌋ : ℝ) * δ ≤ u := (le_div_iff₀ hδ_pos).mp (Int.floor_le (u / δ))
      linarith
    refine ⟨m * d, Nat.mul_pos hm_pos hd_pos, ?_⟩
    have hfr_eq : Int.fract (((m * d : ℕ) : ℝ) * α) = (m : ℝ) * δ := by
      have h1 : (((m * d : ℕ) : ℝ) * α) = (m : ℝ) * δ + (((m : ℤ) * ⌊(d : ℝ) * α⌋ : ℤ) : ℝ) := by
        dsimp [δ]; rw [Int.fract]; push_cast; ring
      rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩]
    rw [hfr_eq]
    exact ⟨hm_gt, hm_lt⟩
  · -- Step backward by `δ' = 1 - δ < ε ≤ (v - u)/2`
    set δ' : ℝ := 1 - δ
    have hδ'_pos : 0 < δ' := by linarith
    have hδ'_lt : δ' < (1 : ℝ) / (M : ℝ) := by linarith
    set m : ℕ := Int.toNat ⌊(1 - v) / δ'⌋ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have h1v_pos : 0 < 1 - v := by linarith
    have hm_cast : (m : ℝ) = (⌊(1 - v) / δ'⌋ : ℝ) + 1 := by
      have hfl_nn : 0 ≤ ⌊(1 - v) / δ'⌋ := Int.floor_nonneg.mpr (div_nonneg h1v_pos.le hδ'_pos.le)
      have h1 : ((Int.toNat ⌊(1 - v) / δ'⌋ : ℕ) : ℝ) = (⌊(1 - v) / δ'⌋ : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
      dsimp [m]; push_cast; rw [h1]
    have hm_gt : 1 - v < (m : ℝ) * δ' := by
      rw [hm_cast]
      have := (div_lt_iff₀ hδ'_pos).mp (Int.lt_floor_add_one ((1 - v) / δ'))
      linarith
    have hm_lt : (m : ℝ) * δ' < 1 - u := by
      rw [hm_cast]
      have hle : (⌊(1 - v) / δ'⌋ : ℝ) * δ' ≤ 1 - v :=
        (le_div_iff₀ hδ'_pos).mp (Int.floor_le ((1 - v) / δ'))
      linarith
    refine ⟨m * d, Nat.mul_pos hm_pos hd_pos, ?_⟩
    have hfr_eq : Int.fract (((m * d : ℕ) : ℝ) * α) = 1 - (m : ℝ) * δ' := by
      have h1 : (((m * d : ℕ) : ℝ) * α) =
          (1 - (m : ℝ) * δ') + (((m : ℤ) * (⌊(d : ℝ) * α⌋ + 1) - 1 : ℤ) : ℝ) := by
        dsimp [δ', δ]; rw [Int.fract]; push_cast; ring
      rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfr_eq]
    exact ⟨by linarith, by linarith⟩

/-- Density of `{N • Q | N ≥ 1}` on the parameter line `ℝ` of `E°`. -/
lemma dense_orbit_param {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {Q : Pt ℝ}
    (hQ : InIdComp B C Q) (hinf : ∀ N : ℕ, 0 < N → nsmulP B C N Q ≠ .zero)
    (r_target η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∃ r : ℝ, nsmulP B C N Q = Phi B C r ∧ |r - r_target| < η := by
  have hΩ := ellOmega_pos hB hC
  have h2Ω : 0 < 2 * ellOmega B C := by linarith
  set u := (ellOmega B C + ellPhi B C (r_target - η)) / (2 * ellOmega B C)
  set v := (ellOmega B C + ellPhi B C (r_target + η)) / (2 * ellOmega B C)
  have hu : 0 < u := div_pos (by linarith [neg_ellOmega_lt_ellPhi hB hC (r_target - η)]) h2Ω
  have hv : v < 1 := by
    rw [div_lt_one h2Ω]; linarith [ellPhi_lt_ellOmega hB hC (r_target + η)]
  have huv : u < v := by
    refine div_lt_div_of_pos_right ?_ h2Ω
    linarith [ellPhi_strictMono hB hC (by linarith : r_target - η < r_target + η)]
  have hirr : ∀ N : ℕ, 0 < N → Int.fract ((N : ℝ) * psiNorm B C Q) ≠ 0 := by
    intro N hN h0
    rw [← psiNorm_nsmulP hB hC hQ N] at h0
    exact hinf N hN ((psiNorm_eq_zero_iff hB hC _).mp h0)
  obtain ⟨N, hN, hgt, hlt⟩ := kronecker_density_open hirr hu huv hv
  rw [← psiNorm_nsmulP hB hC hQ N] at hgt hlt
  have hne : nsmulP B C N Q ≠ .zero := hinf N hN
  have hin := inIdComp_nsmulP hB hC hQ N
  set r := theta (nsmulP B C N Q)
  have hphi : nsmulP B C N Q = Phi B C r := (phi_theta hB hC hin hne).symm
  rw [hphi, psiNorm_phi hB hC r] at hgt hlt
  have hphi_gt : ellPhi B C (r_target - η) < ellPhi B C r := by
    have := (div_lt_div_iff_of_pos_right h2Ω).mp hgt
    linarith
  have hphi_lt : ellPhi B C r < ellPhi B C (r_target + η) := by
    have := (div_lt_div_iff_of_pos_right h2Ω).mp hlt
    linarith
  have hr_gt : r_target - η < r := (ellPhi_strictMono hB hC).lt_iff_lt.mp hphi_gt
  have hr_lt : r < r_target + η := (ellPhi_strictMono hB hC).lt_iff_lt.mp hphi_lt
  exact ⟨N, hN, r, hphi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/- ============================================================================
   Section 3: Elementary 7-adic formal-group filtration (Lutz–Nagell at p = 7)
   ============================================================================ -/

lemma prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `val7Ge n q` means `q = 0` or `v₇(q) ≥ n`. -/
def val7Ge (n : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ n ≤ padicValRat 7 q

lemma val7Ge_zero (n : ℤ) : val7Ge n 0 := Or.inl rfl

lemma val7Ge_mono {m n : ℤ} {q : ℚ} (h : m ≤ n) (hq : val7Ge n q) : val7Ge m q :=
  hq.elim Or.inl (fun hv => Or.inr (le_trans h hv))

lemma val7Ge_neg {n : ℤ} {q : ℚ} (hq : val7Ge n q) : val7Ge n (-q) := by
  rcases hq with rfl | hv
  · exact Or.inl (by simp)
  · exact Or.inr (by rwa [padicValRat.neg])

lemma val7Ge_int (z : ℤ) : val7Ge 0 (z : ℚ) := by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

lemma val7Ge_add {n : ℤ} {a b : ℚ} (ha : val7Ge n a) (hb : val7Ge n b) :
    val7Ge n (a + b) := by
  have : Fact (Nat.Prime 7) := prime_seven
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · rcases ha with rfl | hva
    · simpa using hb
    · rcases hb with rfl | hvb
      · rw [add_zero]; exact Or.inr hva
      · exact Or.inr (le_trans (le_min hva hvb) (padicValRat.min_le_padicValRat_add hab))

lemma val7Ge_sub {n : ℤ} {a b : ℚ} (ha : val7Ge n a) (hb : val7Ge n b) :
    val7Ge n (a - b) := by
  rw [sub_eq_add_neg]
  exact val7Ge_add ha (val7Ge_neg hb)

lemma val7Ge_mul {m n : ℤ} {a b : ℚ} (ha : val7Ge m a) (hb : val7Ge n b) :
    val7Ge (m + n) (a * b) := by
  have : Fact (Nat.Prime 7) := prime_seven
  rcases ha with rfl | hva
  · exact Or.inl (zero_mul b)
  · rcases hb with rfl | hvb
    · exact Or.inl (mul_zero a)
    · by_cases ha0 : a = 0
      · exact Or.inl (by rw [ha0, zero_mul])
      · by_cases hb0 : b = 0
        · exact Or.inl (by rw [hb0, mul_zero])
        · right
          rw [padicValRat.mul ha0 hb0]
          linarith

lemma one_add_unit_val7 {u : ℚ} (hu : val7Ge 1 u) :
    1 + u ≠ 0 ∧ padicValRat 7 (1 + u) = 0 := by
  have : Fact (Nat.Prime 7) := prime_seven
  rcases hu with rfl | hvu
  · simp
  · by_cases hu0 : u = 0
    · simp [hu0]
    · have hv1 : padicValRat 7 (1 : ℚ) = 0 := by simp
      have hne0 : (1 : ℚ) + u ≠ 0 := by
        intro h0
        have hu_eq : u = -1 := by linarith
        rw [hu_eq, padicValRat.neg, hv1] at hvu
        omega
      refine ⟨hne0, ?_⟩
      have hne_val : padicValRat 7 (1 : ℚ) ≠ padicValRat 7 u := by omega
      rw [padicValRat.add_eq_min hne0 one_ne_zero hu0 hne_val, hv1]
      omega

lemma val7Ge_div_one_add {n : ℤ} {a u : ℚ} (ha : val7Ge n a) (hu : val7Ge 1 u) :
    val7Ge n (a / (1 + u)) := by
  have : Fact (Nat.Prime 7) := prime_seven
  obtain ⟨hne, hval⟩ := one_add_unit_val7 hu
  rcases ha with rfl | hva
  · exact Or.inl (zero_div _)
  · by_cases ha0 : a = 0
    · exact Or.inl (by rw [ha0, zero_div])
    · right
      rw [padicValRat.div ha0 hne, hval, sub_zero]
      exact hva

lemma val7_add_dominant {n : ℤ} {q e : ℚ} (hq : q ≠ 0) (hvq : padicValRat 7 q = n)
    (he : val7Ge (n + 1) e) : q + e ≠ 0 ∧ padicValRat 7 (q + e) = n := by
  have : Fact (Nat.Prime 7) := prime_seven
  rcases he with rfl | hve
  · simp [hq, hvq]
  · by_cases he0 : e = 0
    · simp [he0, hq, hvq]
    · have hne0 : q + e ≠ 0 := by
        intro h0
        have heq : e = -q := by linarith
        rw [heq, padicValRat.neg, hvq] at hve
        omega
      refine ⟨hne0, ?_⟩
      have hne_val : padicValRat 7 q ≠ padicValRat 7 e := by omega
      rw [padicValRat.add_eq_min hne0 hq he0 hne_val, hvq]
      omega

/-- Pure polynomial Vieta helpers for a cubic `c₃ t³ + c₂ t² + c₁ t + c₀` (fast, zero `set` unfolding). -/
lemma vieta_cubic_double (c₃ c₂ c₁ c₀ t₁ tp : ℚ)
    (hp1 : c₃ * t₁ ^ 3 + c₂ * t₁ ^ 2 + c₁ * t₁ + c₀ = 0)
    (hd1 : 3 * c₃ * t₁ ^ 2 + 2 * c₂ * t₁ + c₁ = 0)
    (hs1 : c₃ * (t₁ + t₁ + tp) = -c₂) :
    c₃ * (t₁ * t₁ + t₁ * tp + t₁ * tp) = c₁ ∧
      c₃ * (t₁ * t₁ * tp) = -c₀ ∧
      c₃ * tp ^ 3 + c₂ * tp ^ 2 + c₁ * tp + c₀ = 0 := by
  have hs2 : c₃ * (t₁ * t₁ + t₁ * tp + t₁ * tp) = c₁ := by
    linear_combination 2 * t₁ * hs1 - hd1
  have hs3 : c₃ * (t₁ * t₁ * tp) = -c₀ := by
    linear_combination hp1 + t₁ ^ 2 * hs1 - t₁ * hd1
  have hp3 : c₃ * tp ^ 3 + c₂ * tp ^ 2 + c₁ * tp + c₀ = 0 := by
    linear_combination tp ^ 2 * hs1 - tp * hs2 + hs3
  exact ⟨hs2, hs3, hp3⟩

lemma vieta_cubic_distinct (c₃ c₂ c₁ c₀ t₁ t₂ tp : ℚ) (hne : t₁ - t₂ ≠ 0)
    (hp1 : c₃ * t₁ ^ 3 + c₂ * t₁ ^ 2 + c₁ * t₁ + c₀ = 0)
    (hp2 : c₃ * t₂ ^ 3 + c₂ * t₂ ^ 2 + c₁ * t₂ + c₀ = 0)
    (hs1 : c₃ * (t₁ + t₂ + tp) = -c₂) :
    c₃ * (t₁ * t₂ + t₁ * tp + t₂ * tp) = c₁ ∧
      c₃ * (t₁ * t₂ * tp) = -c₀ ∧
      c₃ * tp ^ 3 + c₂ * tp ^ 2 + c₁ * tp + c₀ = 0 := by
  have hdiff : (t₁ - t₂) * (c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + c₂ * (t₁ + t₂) + c₁) = 0 := by
    linear_combination hp1 - hp2
  have hq : c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + c₂ * (t₁ + t₂) + c₁ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hne
  have hs2 : c₃ * (t₁ * t₂ + t₁ * tp + t₂ * tp) = c₁ := by
    linear_combination (t₁ + t₂) * hs1 - hq
  have hs3 : c₃ * (t₁ * t₂ * tp) = -c₀ := by
    linear_combination hp1 + t₁ * t₂ * hs1 - t₁ * hq
  have hp3 : c₃ * tp ^ 3 + c₂ * tp ^ 2 + c₁ * tp + c₀ = 0 := by
    linear_combination tp ^ 2 * hs1 - tp * hs2 + hs3
  exact ⟨hs2, hs3, hp3⟩

/-- Pure polynomial Vieta identity for `x₃` in `(t, w)` coordinates (fast, zero `set` unfolding). -/
lemma vieta_x3_poly (B C α β t₁ t₂ tp : ℚ)
    (hc3_ne : 1 + B * α + C * α ^ 2 ≠ 0)
    (hs1 : (1 + B * α + C * α ^ 2) * (t₁ + t₂ + tp) = -(β * (B + 2 * C * α)))
    (hs2 : (1 + B * α + C * α ^ 2) * (t₁ * t₂ + t₁ * tp + t₂ * tp) = C * β ^ 2 - α)
    (hs3 : (1 + B * α + C * α ^ 2) * (t₁ * t₂ * tp) = β) :
    (α ^ 2 - B * β ^ 2) * (α * t₁ + β) * (α * t₂ + β) * (α * tp + β) -
      β ^ 2 * (t₁ * (α * t₂ + β) * (α * tp + β) +
        t₂ * (α * t₁ + β) * (α * tp + β) +
        tp * (α * t₁ + β) * (α * t₂ + β)) = 0 := by
  have hsym :
      (α ^ 2 - B * β ^ 2) * (α * t₁ + β) * (α * t₂ + β) * (α * tp + β) -
        β ^ 2 * (t₁ * (α * t₂ + β) * (α * tp + β) +
          t₂ * (α * t₁ + β) * (α * tp + β) +
          tp * (α * t₁ + β) * (α * t₂ + β)) =
      ((α ^ 2 - B * β ^ 2) * α ^ 3 - 3 * α ^ 2 * β ^ 2) * (t₁ * t₂ * tp) +
      ((α ^ 2 - B * β ^ 2) * α ^ 2 * β - 2 * α * β ^ 3) * (t₁ * t₂ + t₁ * tp + t₂ * tp) +
      ((α ^ 2 - B * β ^ 2) * α * β ^ 2 - β ^ 4) * (t₁ + t₂ + tp) +
      (α ^ 2 - B * β ^ 2) * β ^ 3 := by ring
  have hmul : (1 + B * α + C * α ^ 2) *
      (((α ^ 2 - B * β ^ 2) * α ^ 3 - 3 * α ^ 2 * β ^ 2) * (t₁ * t₂ * tp) +
      ((α ^ 2 - B * β ^ 2) * α ^ 2 * β - 2 * α * β ^ 3) * (t₁ * t₂ + t₁ * tp + t₂ * tp) +
      ((α ^ 2 - B * β ^ 2) * α * β ^ 2 - β ^ 4) * (t₁ + t₂ + tp) +
      (α ^ 2 - B * β ^ 2) * β ^ 3) = 0 := by
    linear_combination
      ((α ^ 2 - B * β ^ 2) * α ^ 3 - 3 * α ^ 2 * β ^ 2) * hs3 +
      ((α ^ 2 - B * β ^ 2) * α ^ 2 * β - 2 * α * β ^ 3) * hs2 +
      ((α ^ 2 - B * β ^ 2) * α * β ^ 2 - β ^ 4) * hs1
  rw [hsym]
  exact (mul_eq_zero.mp hmul).resolve_left hc3_ne

/-- Pure algebraic coordinate identification for chord-and-tangent addition in `(t, w)` coordinates
    (no nested `set`s so Lean verifies in `< 10k` heartbeats). -/
lemma formal_group_add_coords (B C x₁ y₁ x₂ y₂ t₁ w₁ t₂ w₂ α β t₃ w₃ : ℚ)
    (hC1 : OnCurve B C (.affine x₁ y₁)) (hC2 : OnCurve B C (.affine x₂ y₂))
    (hinv : ¬ (x₁ = x₂ ∧ y₁ = -y₂))
    (hw1_ne : w₁ ≠ 0) (hw2_ne : w₂ ≠ 0) (hβ_ne : β ≠ 0)
    (hx1 : x₁ = t₁ / w₁) (hy1 : y₁ = -1 / w₁) (hx2 : x₂ = t₂ / w₂) (hy2 : y₂ = -1 / w₂)
    (heq1 : w₁ = t₁ ^ 3 + B * t₁ ^ 2 * w₁ + C * t₁ * w₁ ^ 2)
    (heq2 : w₂ = t₂ ^ 3 + B * t₂ ^ 2 * w₂ + C * t₂ * w₂ ^ 2)
    (hα_mul : α * (1 - (B * t₁ ^ 2 + C * t₁ * (w₁ + w₂))) =
      t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + B * (t₁ + t₂) * w₂ + C * w₂ ^ 2)
    (hline1 : w₁ = α * t₁ + β) (hline2 : w₂ = α * t₂ + β)
    (hc3_ne : 1 + B * α + C * α ^ 2 ≠ 0)
    (ht3 : t₃ = t₁ + t₂ + β * (B + 2 * C * α) / (1 + B * α + C * α ^ 2))
    (hw3 : w₃ = α * t₃ - β) :
    w₃ ≠ 0 ∧ addP B C (.affine x₁ y₁) (.affine x₂ y₂) = .affine (t₃ / w₃) (-1 / w₃) := by
  have hp1 : (1 + B * α + C * α ^ 2) * t₁ ^ 3 + (β * (B + 2 * C * α)) * t₁ ^ 2 +
      (C * β ^ 2 - α) * t₁ + (-β) = 0 := by
    have h := heq1; rw [hline1] at h; linarith
  have hp2 : (1 + B * α + C * α ^ 2) * t₂ ^ 3 + (β * (B + 2 * C * α)) * t₂ ^ 2 +
      (C * β ^ 2 - α) * t₂ + (-β) = 0 := by
    have h := heq2; rw [hline2] at h; linarith
  have hs1 : (1 + B * α + C * α ^ 2) * (t₁ + t₂ + (-t₃)) = -(β * (B + 2 * C * α)) := by
    rw [ht3]
    have hsimp : t₁ + t₂ + -(t₁ + t₂ + β * (B + 2 * C * α) / (1 + B * α + C * α ^ 2)) =
        -(β * (B + 2 * C * α)) / (1 + B * α + C * α ^ 2) := by ring
    rw [hsimp, mul_div_cancel₀ _ hc3_ne]
  have hvieta : (1 + B * α + C * α ^ 2) * (t₁ * t₂ + t₁ * (-t₃) + t₂ * (-t₃)) = C * β ^ 2 - α ∧
      (1 + B * α + C * α ^ 2) * (t₁ * t₂ * (-t₃)) = β ∧
      (1 + B * α + C * α ^ 2) * (-t₃) ^ 3 + (β * (B + 2 * C * α)) * (-t₃) ^ 2 +
        (C * β ^ 2 - α) * (-t₃) + (-β) = 0 := by
    by_cases ht12 : t₁ = t₂
    · have hw12 : w₁ = w₂ := by rw [hline1, hline2, ht12]
      have hd1 : 3 * (1 + B * α + C * α ^ 2) * t₁ ^ 2 + 2 * (β * (B + 2 * C * α)) * t₁ +
          (C * β ^ 2 - α) = 0 := by
        rw [← ht12, ← hw12, hline1] at hα_mul
        linarith
      have hv := vieta_cubic_double (1 + B * α + C * α ^ 2) (β * (B + 2 * C * α))
        (C * β ^ 2 - α) (-β) t₁ (-t₃) hp1 hd1 (by rw [← ht12] at hs1; exact hs1)
      rw [← ht12]
      exact ⟨hv.1, by linarith [hv.2.1], hv.2.2⟩
    · have hv := vieta_cubic_distinct (1 + B * α + C * α ^ 2) (β * (B + 2 * C * α))
        (C * β ^ 2 - α) (-β) t₁ t₂ (-t₃) (sub_ne_zero.mpr ht12) hp1 hp2 hs1
      exact ⟨hv.1, by linarith [hv.2.1], hv.2.2⟩
  obtain ⟨hs2, hs3, hcub⟩ := hvieta
  have hwp_eq : α * (-t₃) + β = -w₃ := by rw [hw3]; ring
  have heqp : (-w₃) = (-t₃) ^ 3 + B * (-t₃) ^ 2 * (-w₃) + C * (-t₃) * (-w₃) ^ 2 := by
    rw [← hwp_eq]; linarith
  have hw3_ne : w₃ ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at heqp hwp_eq
    have htp0 : -t₃ = 0 := eq_zero_of_pow_eq_zero (by linarith : (-t₃) ^ 3 = 0)
    rw [htp0] at hwp_eq
    exact hβ_ne (by linarith)
  have hlam_eq : (if x₁ = x₂ then (3 * x₁ ^ 2 + 2 * B * x₁ + C) / (2 * y₁)
      else (y₁ - y₂) / (x₁ - x₂)) = α / β := by
    by_cases hx : x₁ = x₂
    · rw [if_pos hx]
      have hy2_eq' : y₁ ^ 2 = y₂ ^ 2 := by simp only [OnCurve] at hC1 hC2; rw [hC1, hC2, hx]
      have hy_eq : y₁ = y₂ :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp hy2_eq').resolve_right (fun h => hinv ⟨hx, h⟩)
      have hw_eq : w₁ = w₂ := by
        have h1 : -1 / w₁ = -1 / w₂ := by rw [← hy1, ← hy2, hy_eq]
        field_simp [hw1_ne, hw2_ne] at h1
        linarith
      have ht_eq : t₁ = t₂ := by
        have h1 : t₁ / w₁ = t₂ / w₂ := by rw [← hx1, ← hx2, hx]
        rw [hw_eq] at h1
        exact (div_left_inj' hw2_ne).mp h1
      rw [← ht_eq, ← hw_eq] at hα_mul
      rw [hx1, hy1]
      field_simp [hw1_ne, hβ_ne]
      have hβ_def : β = w₁ - α * t₁ := by linarith
      rw [hβ_def]
      linear_combination w₁ * hα_mul - 3 * α * heq1
    · rw [if_neg hx]
      have hne_x : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have htw_ne : w₂ * t₁ - w₁ * t₂ ≠ 0 := by
        intro h0; apply hne_x; rw [hx1, hx2]; field_simp [hw1_ne, hw2_ne]; linarith
      rw [hx1, hy1, hx2, hy2]
      field_simp [hw1_ne, hw2_ne, htw_ne, hβ_ne]
      have hwb : (w₁ - w₂) * β = α * (t₁ * w₂ - t₂ * w₁) := by rw [hline1, hline2]; ring
      linarith
  have hx3_eq : (α / β) ^ 2 - B - x₁ - x₂ = t₃ / w₃ := by
    have htp_eq : t₃ / w₃ = (-t₃) / (-w₃) := by field_simp [hw3_ne]
    rw [htp_eq, ← hwp_eq, hx1, hx2]
    have hwp_ne : -(α * t₃) + β ≠ 0 := by
      intro h; apply hw3_ne; linarith [hwp_eq]
    field_simp [hβ_ne, hw1_ne, hw2_ne, hwp_ne]
    rw [hline1, hline2]
    have hpoly := vieta_x3_poly B C α β t₁ t₂ (-t₃) hc3_ne hs1 hs2 hs3
    linarith
  have hy3_eq : (α / β) * (x₁ - t₃ / w₃) - y₁ = -1 / w₃ := by
    rw [hx1, hy1]
    field_simp [hβ_ne, hw1_ne, hw3_ne]
    rw [hline1, hw3]
    ring
  refine ⟨hw3_ne, ?_⟩
  simp only [addP]
  by_cases hx : x₁ = x₂
  · have hny : y₁ ≠ -y₂ := fun h => hinv ⟨hx, h⟩
    rw [if_pos hx, if_neg hny]
    rw [if_pos hx] at hlam_eq
    rw [hlam_eq]
    have hx3' : (α / β) ^ 2 - B - 2 * x₁ = t₃ / w₃ := by rw [← hx3_eq, hx]; ring
    rw [hx3', hy3_eq]
  · rw [if_neg hx]
    rw [if_neg hx] at hlam_eq
    rw [hlam_eq, hx3_eq, hy3_eq]

/-- Formal-group `t`-coordinate `t(P) = -x / y` (`t(O) = 0`). -/
def tCoord : Pt ℚ → ℚ
  | .zero => 0
  | .affine x y => -x / y

/-- 7-adic formal-group filtration `E_7(r)` on `E(ℚ)` (`B, C : ℤ`). -/
def InE7 (B C : ℤ) (r : ℕ) : Pt ℚ → Prop
  | .zero => True
  | .affine x y =>
    OnCurve (B : ℚ) (C : ℚ) (.affine x y) ∧
      y ≠ 0 ∧ val7Ge (r : ℤ) (-x / y) ∧ val7Ge (3 * (r : ℤ)) (-1 / y)

/-- Fundamental formal-group congruence: for `P₁, P₂ ∈ E_7(r)` (`r ≥ 1`),
    `P₁ + P₂ ∈ E_7(r)` and `v₇(t(P₁ + P₂) - (t(P₁) + t(P₂))) ≥ 3 r`. -/
lemma inE7_addP {B C : ℤ} {r : ℕ} (hr : 1 ≤ r) {P₁ P₂ : Pt ℚ}
    (h1 : InE7 B C r P₁) (h2 : InE7 B C r P₂) :
    InE7 B C r (addP (B : ℚ) (C : ℚ) P₁ P₂) ∧
      val7Ge (3 * (r : ℤ)) (tCoord (addP (B : ℚ) (C : ℚ) P₁ P₂) - (tCoord P₁ + tCoord P₂)) := by
  cases P₁ with
  | zero =>
    simp only [zero_addP, tCoord, zero_add, sub_self]
    exact ⟨h2, val7Ge_zero _⟩
  | affine x₁ y₁ =>
    cases P₂ with
    | zero =>
      simp only [addP_zero, tCoord, add_zero, sub_self]
      exact ⟨h1, val7Ge_zero _⟩
    | affine x₂ y₂ =>
      obtain ⟨hC1, hy1, ht1, hw1⟩ := h1
      obtain ⟨hC2, hy2, ht2, hw2⟩ := h2
      by_cases hinv : x₁ = x₂ ∧ y₁ = -y₂
      · obtain ⟨rfl, rfl⟩ := hinv
        have hadd0 : addP (B : ℚ) (C : ℚ) (.affine x₁ (-y₂)) (.affine x₁ y₂) = .zero := by
          simp [addP]
        rw [hadd0]
        refine ⟨trivial, ?_⟩
        have hsum0 : tCoord (.zero) - (tCoord (.affine x₁ (-y₂)) + tCoord (.affine x₁ y₂)) = 0 := by
          simp only [tCoord]
          field_simp [hy2]
          ring
        rw [hsum0]
        exact val7Ge_zero _
      · set t₁ : ℚ := -x₁ / y₁
        set w₁ : ℚ := -1 / y₁
        set t₂ : ℚ := -x₂ / y₂
        set w₂ : ℚ := -1 / y₂
        have hw1_ne : w₁ ≠ 0 := div_ne_zero (by norm_num) hy1
        have hw2_ne : w₂ ≠ 0 := div_ne_zero (by norm_num) hy2
        have hx1_eq : x₁ = t₁ / w₁ := by dsimp [t₁, w₁]; field_simp [hy1]
        have hy1_eq : y₁ = -1 / w₁ := by dsimp [w₁]; field_simp [hy1]
        have hx2_eq : x₂ = t₂ / w₂ := by dsimp [t₂, w₂]; field_simp [hy2]
        have hy2_eq : y₂ = -1 / w₂ := by dsimp [w₂]; field_simp [hy2]
        have heq1 : w₁ = t₁ ^ 3 + (B : ℚ) * t₁ ^ 2 * w₁ + (C : ℚ) * t₁ * w₁ ^ 2 := by
          simp only [OnCurve] at hC1
          rw [hx1_eq, hy1_eq] at hC1
          field_simp [hw1_ne] at hC1
          linarith
        have heq2 : w₂ = t₂ ^ 3 + (B : ℚ) * t₂ ^ 2 * w₂ + (C : ℚ) * t₂ * w₂ ^ 2 := by
          simp only [OnCurve] at hC2
          rw [hx2_eq, hy2_eq] at hC2
          field_simp [hw2_ne] at hC2
          linarith
        have ht1_sq : val7Ge (2 * (r : ℤ)) (t₁ ^ 2) := by
          rw [sq]; exact val7Ge_mono (by omega) (val7Ge_mul ht1 ht1)
        have ht2_sq : val7Ge (2 * (r : ℤ)) (t₂ ^ 2) := by
          rw [sq]; exact val7Ge_mono (by omega) (val7Ge_mul ht2 ht2)
        have hw2_sq : val7Ge (2 * (r : ℤ)) (w₂ ^ 2) := by
          rw [sq]; exact val7Ge_mono (by omega) (val7Ge_mul hw2 hw2)
        set u_den : ℚ := -((B : ℚ) * t₁ ^ 2 + (C : ℚ) * t₁ * (w₁ + w₂))
        have hu_den : val7Ge 1 u_den := by
          apply val7Ge_mono (by omega : (1 : ℤ) ≤ 2 * (r : ℤ))
          apply val7Ge_neg
          refine val7Ge_add ?_ ?_
          · exact val7Ge_mono (by omega) (val7Ge_mul (val7Ge_int B) ht1_sq)
          · have h1 := val7Ge_mul (val7Ge_mul (val7Ge_int C) ht1) (val7Ge_add hw1 hw2)
            exact val7Ge_mono (by omega) h1
        have hden_ne : 1 + u_den ≠ 0 := (one_add_unit_val7 hu_den).1
        set num_a : ℚ := t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + (B : ℚ) * (t₁ + t₂) * w₂ + (C : ℚ) * w₂ ^ 2
        have hnum_a : val7Ge (2 * (r : ℤ)) num_a := by
          refine val7Ge_add (val7Ge_add (val7Ge_add (val7Ge_add ht1_sq ?_) ht2_sq) ?_) ?_
          · exact val7Ge_mono (by omega) (val7Ge_mul ht1 ht2)
          · have h1 := val7Ge_mul (val7Ge_mul (val7Ge_int B) (val7Ge_add ht1 ht2)) hw2
            exact val7Ge_mono (by omega) h1
          · exact val7Ge_mono (by omega) (val7Ge_mul (val7Ge_int C) hw2_sq)
        set α : ℚ := num_a / (1 + u_den)
        set β : ℚ := w₁ - α * t₁
        have hα_val : val7Ge (2 * (r : ℤ)) α := val7Ge_div_one_add hnum_a hu_den
        have hβ_val : val7Ge (3 * (r : ℤ)) β :=
          val7Ge_sub hw1 (val7Ge_mono (by omega) (val7Ge_mul hα_val ht1))
        have hline1 : w₁ = α * t₁ + β := by dsimp [β]; ring
        have hline2 : w₂ = α * t₂ + β := by
          have hchord : (w₁ - w₂) * (1 + u_den) = (t₁ - t₂) * num_a := by
            dsimp [u_den, num_a]
            linear_combination heq1 - heq2
          have hwa : w₁ - w₂ = α * (t₁ - t₂) := by
            dsimp [α]; field_simp [hden_ne]; linarith
          dsimp [β]; linarith
        have hβ_ne : β ≠ 0 := by
          intro hβ0
          have hw1a : w₁ = α * t₁ := by linarith
          have hw2a : w₂ = α * t₂ := by linarith
          have hα_ne : α ≠ 0 := by intro h0; rw [h0, zero_mul] at hw1a; exact hw1_ne hw1a
          have hx_eq : x₁ = x₂ := by
            rw [hx1_eq, hx2_eq, hw1a, hw2a]
            have ht1_ne : t₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hw1a; exact hw1_ne hw1a
            have ht2_ne : t₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hw2a; exact hw2_ne hw2a
            field_simp [hα_ne, ht1_ne, ht2_ne]
          have hy2_eq' : y₁ ^ 2 = y₂ ^ 2 := by
            simp only [OnCurve] at hC1 hC2; rw [hC1, hC2, hx_eq]
          have hy_eq : y₁ = y₂ :=
            (sq_eq_sq_iff_eq_or_eq_neg.mp hy2_eq').resolve_right (fun h => hinv ⟨hx_eq, h⟩)
          have ht_eq : t₁ = t₂ := by dsimp [t₁, t₂]; rw [hx_eq, hy_eq]
          have hw_eq : w₁ = w₂ := by dsimp [w₁, w₂]; rw [hy_eq]
          have h2w : w₁ * (1 + u_den) - t₁ * num_a = -2 * w₁ := by
            dsimp [u_den, num_a]
            rw [← ht_eq, ← hw_eq]
            linear_combination 3 * heq1
          have hzero : w₁ * (1 + u_den) - t₁ * num_a = 0 := by
            have h1 : α * (1 + u_den) = num_a := by dsimp [α]; field_simp [hden_ne]
            calc w₁ * (1 + u_den) - t₁ * num_a
                = (α * t₁) * (1 + u_den) - t₁ * (α * (1 + u_den)) := by rw [hw1a, h1]
              _ = 0 := by ring
          have : -2 * w₁ = 0 := by linarith
          exact hw1_ne (by linarith)
        set u_c3 : ℚ := (B : ℚ) * α + (C : ℚ) * α ^ 2
        have hα_sq : val7Ge (2 * (r : ℤ)) (α ^ 2) := by
          rw [sq]; exact val7Ge_mono (by omega) (val7Ge_mul hα_val hα_val)
        have hu_c3 : val7Ge 1 u_c3 := by
          apply val7Ge_mono (by omega : (1 : ℤ) ≤ 2 * (r : ℤ))
          refine val7Ge_add ?_ ?_
          · exact val7Ge_mono (by omega) (val7Ge_mul (val7Ge_int B) hα_val)
          · exact val7Ge_mono (by omega) (val7Ge_mul (val7Ge_int C) hα_sq)
        have hc3_ne : 1 + u_c3 ≠ 0 := (one_add_unit_val7 hu_c3).1
        set c₃ : ℚ := 1 + u_c3
        set err : ℚ := β * ((B : ℚ) + 2 * (C : ℚ) * α) / c₃
        have herr_val : val7Ge (3 * (r : ℤ)) err := by
          refine val7Ge_div_one_add ?_ hu_c3
          have hfac : val7Ge 0 ((B : ℚ) + 2 * (C : ℚ) * α) := by
            refine val7Ge_add (val7Ge_int B) ?_
            have h1 := val7Ge_mul (val7Ge_mul (val7Ge_int 2) (val7Ge_int C)) hα_val
            exact val7Ge_mono (by omega) h1
          exact val7Ge_mono (by omega) (val7Ge_mul hβ_val hfac)
        set t₃ : ℚ := t₁ + t₂ + err
        set w₃ : ℚ := α * t₃ - β
        have ht3_val : val7Ge (r : ℤ) t₃ :=
          val7Ge_add (val7Ge_add ht1 ht2) (val7Ge_mono (by omega) herr_val)
        have hw3_val : val7Ge (3 * (r : ℤ)) w₃ :=
          val7Ge_sub (val7Ge_mono (by omega) (val7Ge_mul hα_val ht3_val)) hβ_val
        have hα_mul : α * (1 - ((B : ℚ) * t₁ ^ 2 + (C : ℚ) * t₁ * (w₁ + w₂))) =
            t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + (B : ℚ) * (t₁ + t₂) * w₂ + (C : ℚ) * w₂ ^ 2 := by
          have h1 : α * (1 + u_den) = num_a := by dsimp [α]; field_simp [hden_ne]
          simpa [u_den, num_a, sub_eq_add_neg] using h1
        have hc3_ne' : 1 + (B : ℚ) * α + (C : ℚ) * α ^ 2 ≠ 0 := by
          simpa [u_c3, add_assoc] using hc3_ne
        have ht3_eq : t₃ = t₁ + t₂ + β * ((B : ℚ) + 2 * (C : ℚ) * α) /
            (1 + (B : ℚ) * α + (C : ℚ) * α ^ 2) := by
          simp only [t₃, err, c₃, u_c3, add_assoc]
        obtain ⟨hw3_ne, hadd_eq⟩ := formal_group_add_coords (B : ℚ) (C : ℚ)
          x₁ y₁ x₂ y₂ t₁ w₁ t₂ w₂ α β t₃ w₃ hC1 hC2 hinv hw1_ne hw2_ne hβ_ne
          hx1_eq hy1_eq hx2_eq hy2_eq heq1 heq2 hα_mul hline1 hline2 hc3_ne' ht3_eq rfl
        rw [hadd_eq]
        have hy3_ne : (-1 / w₃ : ℚ) ≠ 0 := div_ne_zero (by norm_num) hw3_ne
        have ht_res : -(t₃ / w₃) / (-1 / w₃) = t₃ := by field_simp [hw3_ne]
        have hw_res : -1 / (-1 / w₃) = w₃ := by field_simp [hw3_ne]
        refine ⟨⟨?_, hy3_ne, ?_, ?_⟩, ?_⟩
        · rw [← hadd_eq]
          exact onCurve_addP hC1 hC2
        · rwa [ht_res]
        · rwa [hw_res]
        · simp only [tCoord]
          rw [ht_res]
          have hsub : t₃ - (t₁ + t₂) = err := by dsimp [t₃]; ring
          rwa [hsub]

lemma inE7_nsmulP {B C : ℤ} {r : ℕ} (hr : 1 ≤ r) {P : Pt ℚ} (hP : InE7 B C r P) (k : ℕ) :
    InE7 B C r (nsmulP (B : ℚ) (C : ℚ) k P) ∧
      val7Ge (3 * (r : ℤ)) (tCoord (nsmulP (B : ℚ) (C : ℚ) k P) - (k : ℚ) * tCoord P) := by
  induction k with
  | zero =>
    simp only [nsmulP, tCoord, Nat.cast_zero, zero_mul, sub_self]
    exact ⟨trivial, val7Ge_zero _⟩
  | succ k ih =>
    obtain ⟨hkin, hkerr⟩ := ih
    obtain ⟨hadd_in, hadd_err⟩ := inE7_addP hr hkin hP
    refine ⟨hadd_in, ?_⟩
    have hsplit : tCoord (addP (B : ℚ) (C : ℚ) (nsmulP (B : ℚ) (C : ℚ) k P) P) -
        ((k + 1 : ℕ) : ℚ) * tCoord P =
        (tCoord (addP (B : ℚ) (C : ℚ) (nsmulP (B : ℚ) (C : ℚ) k P) P) -
          (tCoord (nsmulP (B : ℚ) (C : ℚ) k P) + tCoord P)) +
        (tCoord (nsmulP (B : ℚ) (C : ℚ) k P) - (k : ℚ) * tCoord P) := by
      push_cast; ring
    rw [nsmulP, hsplit]
    exact val7Ge_add hadd_err hkerr

/-- Exact 7-adic valuation of `t(k • P)` for `7 ∤ k`. -/
lemma nsmulP_coprime_ne_zero {B C : ℤ} {r : ℕ} (hr : 1 ≤ r) {P : Pt ℚ}
    (hP : InE7 B C r P) (ht_ne : tCoord P ≠ 0) (ht_val : padicValRat 7 (tCoord P) = (r : ℤ))
    {k : ℕ} (hk : ¬ (7 ∣ k)) :
    nsmulP (B : ℚ) (C : ℚ) k P ≠ .zero := by
  have : Fact (Nat.Prime 7) := prime_seven
  have hk_ne : (k : ℚ) ≠ 0 := by
    intro h0
    have hk0 : k = 0 := Nat.cast_eq_zero.mp h0
    exact hk (hk0 ▸ dvd_zero 7)
  have hvk : padicValRat 7 (k : ℚ) = 0 := by
    have h1 : (k : ℚ) = ((k : ℤ) : ℚ) := by push_cast; rfl
    rw [h1, padicValRat.of_int]
    have hndvd : ¬ ((7 : ℤ) ∣ (k : ℤ)) := fun h => hk (Int.ofNat_dvd.mp h)
    rw [padicValInt.eq_zero_of_not_dvd hndvd]
    rfl
  obtain ⟨_, herr⟩ := inE7_nsmulP hr hP k
  have hmain_ne : (k : ℚ) * tCoord P ≠ 0 := mul_ne_zero hk_ne ht_ne
  have hmain_val : padicValRat 7 ((k : ℚ) * tCoord P) = (r : ℤ) := by
    rw [padicValRat.mul hk_ne ht_ne, hvk, ht_val, zero_add]
  have herr' : val7Ge ((r : ℤ) + 1) (tCoord (nsmulP (B : ℚ) (C : ℚ) k P) - (k : ℚ) * tCoord P) :=
    val7Ge_mono (by omega) herr
  have hdom := (val7_add_dominant hmain_ne hmain_val herr').1
  have hts : (k : ℚ) * tCoord P + (tCoord (nsmulP (B : ℚ) (C : ℚ) k P) - (k : ℚ) * tCoord P) =
      tCoord (nsmulP (B : ℚ) (C : ℚ) k P) := by ring
  rw [hts] at hdom
  intro h0
  rw [h0] at hdom
  exact hdom rfl

/-- Exact 7-adic valuation jump on `7 • P`: increases filtration level `r → r + 1`. -/
lemma inE7_seven_smul {B C : ℤ} {r : ℕ} (hr : 1 ≤ r) {P : Pt ℚ}
    (hP : InE7 B C r P) (ht_ne : tCoord P ≠ 0) (ht_val : padicValRat 7 (tCoord P) = (r : ℤ)) :
    InE7 B C (r + 1) (nsmulP (B : ℚ) (C : ℚ) 7 P) ∧
      tCoord (nsmulP (B : ℚ) (C : ℚ) 7 P) ≠ 0 ∧
      padicValRat 7 (tCoord (nsmulP (B : ℚ) (C : ℚ) 7 P)) = ((r + 1 : ℕ) : ℤ) := by
  have : Fact (Nat.Prime 7) := prime_seven
  obtain ⟨h7in, herr⟩ := inE7_nsmulP hr hP 7
  have h7ne : ((7 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h7val : padicValRat 7 ((7 : ℕ) : ℚ) = 1 := by
    simpa using padicValRat.self (p := 7) (by norm_num)
  have hmain_ne : ((7 : ℕ) : ℚ) * tCoord P ≠ 0 := mul_ne_zero h7ne ht_ne
  have hmain_val : padicValRat 7 (((7 : ℕ) : ℚ) * tCoord P) = ((r + 1 : ℕ) : ℤ) := by
    rw [padicValRat.mul h7ne ht_ne, h7val, ht_val]
    push_cast; ring
  have herr' : val7Ge (((r + 1 : ℕ) : ℤ) + 1)
      (tCoord (nsmulP (B : ℚ) (C : ℚ) 7 P) - ((7 : ℕ) : ℚ) * tCoord P) :=
    val7Ge_mono (by omega) herr
  obtain ⟨ht7_ne, ht7_val⟩ := val7_add_dominant hmain_ne hmain_val herr'
  have hts : ((7 : ℕ) : ℚ) * tCoord P +
      (tCoord (nsmulP (B : ℚ) (C : ℚ) 7 P) - ((7 : ℕ) : ℚ) * tCoord P) =
      tCoord (nsmulP (B : ℚ) (C : ℚ) 7 P) := by ring
  rw [hts] at ht7_ne ht7_val
  cases hP7 : nsmulP (B : ℚ) (C : ℚ) 7 P with
  | zero =>
    rw [hP7] at ht7_ne
    exact (ht7_ne rfl).elim
  | affine x y =>
    rw [hP7] at h7in ht7_ne ht7_val
    obtain ⟨hC, hy, _, hw_old⟩ := h7in
    -- From `w = t³ / (1 - B t² - C t w)`, we get `v₇(w) ≥ 3(r + 1)`!
    set t : ℚ := -x / y
    set w : ℚ := -1 / y
    have hw_ne : w ≠ 0 := div_ne_zero (by norm_num) hy
    have heqw : w = t ^ 3 + (B : ℚ) * t ^ 2 * w + (C : ℚ) * t * w ^ 2 := by
      have hx_eq : x = t / w := by dsimp [t, w]; field_simp [hy]
      have hy_eq : y = -1 / w := by dsimp [w]; field_simp [hy]
      simp only [OnCurve] at hC
      rw [hx_eq, hy_eq] at hC
      field_simp [hw_ne] at hC
      linarith
    have ht_ge : val7Ge ((r + 1 : ℕ) : ℤ) t := Or.inr (le_of_eq ht7_val.symm)
    have ht_sq : val7Ge (2 * ((r + 1 : ℕ) : ℤ)) (t ^ 2) := by
      rw [sq]; exact val7Ge_mono (by omega) (val7Ge_mul ht_ge ht_ge)
    have hu_val : val7Ge 1 (-((B : ℚ) * t ^ 2 + (C : ℚ) * t * w)) := by
      apply val7Ge_mono (by omega : (1 : ℤ) ≤ 2 * ((r + 1 : ℕ) : ℤ))
      apply val7Ge_neg
      refine val7Ge_add ?_ ?_
      · exact val7Ge_mono (by omega) (val7Ge_mul (val7Ge_int B) ht_sq)
      · have h1 := val7Ge_mul (val7Ge_mul (val7Ge_int C) ht_ge) hw_old
        exact val7Ge_mono (by omega) h1
    have hden_ne : 1 + (-((B : ℚ) * t ^ 2 + (C : ℚ) * t * w)) ≠ 0 :=
      (one_add_unit_val7 hu_val).1
    have hw_div : w = t ^ 3 / (1 + (-((B : ℚ) * t ^ 2 + (C : ℚ) * t * w))) := by
      rw [eq_div_iff hden_ne]
      linear_combination heqw
    have hw_new : val7Ge (3 * ((r + 1 : ℕ) : ℤ)) w := by
      rw [hw_div]
      refine val7Ge_div_one_add ?_ hu_val
      have ht3 : val7Ge (3 * ((r + 1 : ℕ) : ℤ)) (t ^ 3) := by
        have : t ^ 3 = t * (t * t) := by ring
        rw [this]
        exact val7Ge_mono (by omega) (val7Ge_mul ht_ge (val7Ge_mul ht_ge ht_ge))
      exact ht3
    exact ⟨⟨hC, hy, ht_ge, hw_new⟩, ht7_ne, ht7_val⟩

/-- Infinite order theorem: if `Q ∈ E_7(1)` lies in `E°(ℝ)` with `v₇(t(Q)) = 1`,
    then `N • Q ≠ O` for all `N ≥ 1`. -/
lemma infinite_order_of_inE7 {B C : ℤ} (hB : (0 : ℝ) < (B : ℝ)) (hC : (0 : ℝ) < (C : ℝ))
    {Q : Pt ℚ} (hQ_id : InIdComp (B : ℝ) (C : ℝ) (mapQtoR Q))
    (hQ7 : InE7 B C 1 Q) (ht_ne : tCoord Q ≠ 0) (ht_val : padicValRat 7 (tCoord Q) = 1) :
    ∀ N : ℕ, 0 < N → nsmulP (B : ℝ) (C : ℝ) N (mapQtoR Q) ≠ .zero := by
  have hmulQ : ∀ a b : ℕ, nsmulP (B : ℚ) (C : ℚ) (a * b) Q =
      nsmulP (B : ℚ) (C : ℚ) a (nsmulP (B : ℚ) (C : ℚ) b Q) := by
    intro a b
    apply mapQtoR_injective
    have hB' : ((B : ℚ) : ℝ) = (B : ℝ) := by norm_cast
    have hC' : ((C : ℚ) : ℝ) = (C : ℝ) := by norm_cast
    rw [mapQtoR_nsmulP, mapQtoR_nsmulP, mapQtoR_nsmulP, hB', hC']
    exact nsmulP_mul_inIdComp hB hC hQ_id a b
  have hpow7 : ∀ e : ℕ,
      InE7 B C (1 + e) (nsmulP (B : ℚ) (C : ℚ) (7 ^ e) Q) ∧
      tCoord (nsmulP (B : ℚ) (C : ℚ) (7 ^ e) Q) ≠ 0 ∧
      padicValRat 7 (tCoord (nsmulP (B : ℚ) (C : ℚ) (7 ^ e) Q)) = ((1 + e : ℕ) : ℤ) := by
    intro e
    induction e with
    | zero =>
      have h1 : nsmulP (B : ℚ) (C : ℚ) 1 Q = Q := by simp [nsmulP, zero_addP]
      simpa [h1] using And.intro hQ7 (And.intro ht_ne ht_val)
    | succ e ih =>
      obtain ⟨hin, hne, hv⟩ := ih
      have hpow : 7 ^ (e + 1) = 7 * 7 ^ e := by ring
      rw [hpow, hmulQ 7 (7 ^ e)]
      simpa [Nat.add_assoc] using inE7_seven_smul (by omega : 1 ≤ 1 + e) hin hne hv
  -- Factor any `N ≥ 1` as `k * 7 ^ e` with `¬ (7 ∣ k)`:
  have hfactor : ∀ N : ℕ, 0 < N → ∃ k e : ℕ, ¬ (7 ∣ k) ∧ N = k * 7 ^ e := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN
      by_cases hd : 7 ∣ N
      · obtain ⟨M, rfl⟩ := hd
        have hM : 0 < M := by omega
        have hMlt : M < 7 * M := by omega
        obtain ⟨k, e, hkd, rfl⟩ := ih M hMlt hM
        exact ⟨k, e + 1, hkd, by ring⟩
      · exact ⟨N, 0, hd, by ring⟩
  intro N hN
  obtain ⟨k, e, hkd, rfl⟩ := hfactor N hN
  have hQ_ne : nsmulP (B : ℚ) (C : ℚ) (k * 7 ^ e) Q ≠ .zero := by
    rw [hmulQ k (7 ^ e)]
    obtain ⟨hin, hne, hv⟩ := hpow7 e
    exact nsmulP_coprime_ne_zero (by omega) hin hne hv hkd
  intro h0
  apply hQ_ne
  apply mapQtoR_injective
  have hB' : ((B : ℚ) : ℝ) = (B : ℝ) := by norm_cast
  have hC' : ((C : ℚ) : ℝ) = (C : ℝ) := by norm_cast
  rw [mapQtoR_nsmulP, hB', hC', h0]
  rfl

/- ============================================================================
   Section 4: The 3-4-5 right triangle birational family and density in ℝ²
   ============================================================================ -/

def B_int (m n : ℤ) : ℤ :=
  25 * m ^ 4 + 48 * m ^ 3 * n + 50 * m ^ 2 * n ^ 2 - 48 * m * n ^ 3 + 25 * n ^ 4

def C_int (m n : ℤ) : ℤ :=
  576 * m ^ 2 * n ^ 2 * (m - n) ^ 2 * (m + n) ^ 2

def XQ (m n : ℤ) : ℚ :=
  144 * ((m ^ 2 - 2 * m * n - n ^ 2 : ℤ) : ℚ) ^ 2 / 49

def YQ (m n : ℤ) : ℚ :=
  144 * ((m ^ 2 - 2 * m * n - n ^ 2 : ℤ) : ℚ) *
    ((37 * m ^ 4 - 50 * m ^ 3 * n + 74 * m ^ 2 * n ^ 2 +
      50 * m * n ^ 3 + 37 * n ^ 4 : ℤ) : ℚ) / 343

lemma B_int_pos {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) : (0 : ℝ) < (B_int m n : ℝ) := by
  have hid : (25 : ℝ) * (B_int m n : ℝ) =
      (25 * (m : ℝ) ^ 2 + 24 * (m : ℝ) * (n : ℝ) - 25 * (n : ℝ) ^ 2) ^ 2 +
      1924 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    simp only [B_int]; push_cast; ring
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h2 : 0 < 1924 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
  nlinarith [sq_nonneg (25 * (m : ℝ) ^ 2 + 24 * (m : ℝ) * (n : ℝ) - 25 * (n : ℝ) ^ 2)]

lemma C_int_pos {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) (hmnp : m ≠ -n) :
    (0 : ℝ) < (C_int m n : ℝ) := by
  simp only [C_int]; push_cast
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h1 : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  have h2 : (m : ℝ) + (n : ℝ) ≠ 0 := by
    intro h0; apply hmnp; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  positivity

lemma Q_onCurve (m n : ℤ) :
    OnCurve (B_int m n : ℚ) (C_int m n : ℚ) (.affine (XQ m n) (YQ m n)) := by
  simp only [OnCurve, B_int, C_int, XQ, YQ]
  push_cast
  ring

lemma Q_inIdComp (m n : ℤ) :
    InIdComp (B_int m n : ℝ) (C_int m n : ℝ) (mapQtoR (.affine (XQ m n) (YQ m n))) := by
  refine ⟨?_, ?_⟩
  · have h := mapQtoR_onCurve (Q_onCurve m n)
    simpa only [Rat.cast_intCast] using h
  · simp only [mapQtoR, XQ]
    push_cast
    positivity

/-- For `m = 7 j + 1`, `n = 7 k`, `Q` lies in `E_7(1)` with `v₇(t(Q)) = 1`. -/
lemma Q_inE7_val1 (j : ℤ) (k : ℕ) :
    let m : ℤ := 7 * j + 1
    let n : ℤ := 7 * (k : ℤ)
    InE7 (B_int m n) (C_int m n) 1 (.affine (XQ m n) (YQ m n)) ∧
      tCoord (.affine (XQ m n) (YQ m n)) ≠ 0 ∧
      padicValRat 7 (tCoord (.affine (XQ m n) (YQ m n))) = 1 := by
  have : Fact (Nat.Prime 7) := prime_seven
  intro m n
  set U : ℤ := m ^ 2 - 2 * m * n - n ^ 2
  set V : ℤ := 37 * m ^ 4 - 50 * m ^ 3 * n + 74 * m ^ 2 * n ^ 2 + 50 * m * n ^ 3 + 37 * n ^ 4
  have hU_ndvd : ¬ ((7 : ℤ) ∣ U) := by
    intro ⟨q, hq⟩
    have hmod : U % 7 = 1 := by
      have : U = 7 * (7 * j ^ 2 + 2 * j - 14 * j * k - 2 * k - 7 * (k : ℤ) ^ 2) + 1 := by
        dsimp [U, m, n]; ring
      omega
    omega
  have hV_ndvd : ¬ ((7 : ℤ) ∣ V) := by
    intro ⟨q, hq⟩
    have hmod : V % 7 = 2 := by
      have : V = 7 * (37 * (343 * j ^ 4 + 196 * j ^ 3 + 42 * j ^ 2 + 4 * j) -
        50 * m ^ 3 * (k : ℤ) + 74 * m ^ 2 * 7 * (k : ℤ) ^ 2 +
        50 * m * 49 * (k : ℤ) ^ 3 + 37 * 343 * (k : ℤ) ^ 4 + 5) + 2 := by
        dsimp [V, m, n]; ring
      omega
    omega
  have h144_ndvd : ¬ ((7 : ℤ) ∣ (144 : ℤ)) := by decide
  have hU_ne : (U : ℚ) ≠ 0 := by
    intro h0; exact hU_ndvd (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero 7)
  have hV_ne : (V : ℚ) ≠ 0 := by
    intro h0; exact hV_ndvd (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero 7)
  have hY_eq : YQ m n = 144 * (U : ℚ) * (V : ℚ) / 343 := by
    simp only [YQ, U, V]
  have hX_eq : XQ m n = 144 * (U : ℚ) ^ 2 / 49 := by
    simp only [XQ, U]
  have hY_ne : YQ m n ≠ 0 := by
    rw [hY_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hU_ne) hV_ne) (by norm_num)
  have hval_int : ∀ z : ℤ, ¬ ((7 : ℤ) ∣ z) → padicValRat 7 (z : ℚ) = 0 := by
    intro z hz
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hz]
    rfl
  have h7val : padicValRat 7 (7 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 7) (by norm_num)
  have ht_eq : -XQ m n / YQ m n = -7 * (U : ℚ) / (V : ℚ) := by
    rw [hX_eq, hY_eq]
    field_simp [hU_ne, hV_ne]
    ring
  have ht_ne : -XQ m n / YQ m n ≠ 0 := by
    rw [ht_eq]
    exact div_ne_zero (mul_ne_zero (by norm_num) hU_ne) hV_ne
  have ht_val : padicValRat 7 (-XQ m n / YQ m n) = 1 := by
    rw [ht_eq, padicValRat.div (mul_ne_zero (by norm_num) hU_ne) hV_ne,
      padicValRat.mul (by norm_num) hU_ne, padicValRat.neg, h7val,
      hval_int U hU_ndvd, hval_int V hV_ndvd]
    ring
  have hw_eq : -1 / YQ m n = -(7 : ℚ) * (7 * 7) / ((144 : ℚ) * (U : ℚ) * (V : ℚ)) := by
    rw [hY_eq]
    field_simp [hU_ne, hV_ne]
    ring
  have h144_val : padicValRat 7 (144 : ℚ) = 0 := by
    have : (144 : ℚ) = ((144 : ℤ) : ℚ) := by norm_num
    rw [this]; exact hval_int 144 h144_ndvd
  have hw_val : padicValRat 7 (-1 / YQ m n) = 3 := by
    have hnum_ne : -(7 : ℚ) * (7 * 7) ≠ 0 := by norm_num
    have hden_ne : (144 : ℚ) * (U : ℚ) * (V : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hU_ne) hV_ne
    rw [hw_eq, padicValRat.div hnum_ne hden_ne,
      padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.neg, padicValRat.mul (by norm_num) (by norm_num), h7val,
      padicValRat.mul (mul_ne_zero (by norm_num) hU_ne) hV_ne,
      padicValRat.mul (by norm_num) hU_ne,
      h144_val, hval_int U hU_ndvd, hval_int V hV_ndvd]
    ring
  refine ⟨⟨Q_onCurve m n, hY_ne, Or.inr (le_of_eq ht_val.symm),
    Or.inr (by rw [hw_val]; norm_num)⟩, ht_ne, ht_val⟩

/-- Polymorphic birational inverse map `(X, Y) ↦ (W, T, Z, s, Yq, u)` over any field `K`. -/
def W_den {K : Type*} [Field K] (m n X : K) : K :=
  48 * m ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2)

def W_num {K : Type*} [Field K] (m n X Y : K) : K :=
  -4 * X * m ^ 2 + 6 * X * m * n - 4 * X * n ^ 2 + Y -
    72 * m ^ 6 + 144 * m ^ 4 * n ^ 2 - 72 * m ^ 2 * n ^ 4

def W_inv {K : Type*} [Field K] (m n X Y : K) : K :=
  W_num m n X Y / W_den m n X

def T_inv {K : Type*} [Field K] (m n X : K) : K :=
  -(X + 48 * m ^ 3 * n) / (24 * m ^ 2 * (m ^ 2 + n ^ 2))

def Z_inv {K : Type*} [Field K] (m n X Y : K) : K :=
  (48 * m ^ 2 / (m ^ 2 + n ^ 2)) * (W_inv m n X Y) ^ 2 +
  (4 * (2 * m ^ 2 - 3 * m * n + 2 * n ^ 2) / (m ^ 2 + n ^ 2)) * W_inv m n X Y +
  T_inv m n X

def s_inv {K : Type*} [Field K] (m n X Y : K) : K :=
  3 + (W_inv m n X Y)⁻¹

def Yq_inv {K : Type*} [Field K] (m n X Y : K) : K :=
  Z_inv m n X Y / (W_inv m n X Y) ^ 2

def ft_val {K : Type*} [Field K] (m n s : K) : K :=
  let D := m ^ 2 + n ^ 2
  let a := 3 * (n ^ 2 - m ^ 2) / D
  let b := 8 * m * n / D
  (s ^ 2 - 9) ^ 2 - 4 * b * (s ^ 2 - 9) * (s - a) + 64 * (s - a) ^ 2

def u_inv {K : Type*} [Field K] (m n X Y : K) : K :=
  let a := 3 * (n ^ 2 - m ^ 2) / (m ^ 2 + n ^ 2)
  ((s_inv m n X Y) ^ 2 - 9) / (2 * (s_inv m n X Y - a))

/-- Forward map `(s, Yq) ↦ (X_fwd, Y_fwd)`. -/
def X_fwd {K : Type*} [Field K] (m n s Yq : K) : K :=
  let D := m ^ 2 + n ^ 2
  let W := (s - 3)⁻¹
  let T := Yq * W ^ 2 - (48 * m ^ 2 / D) * W ^ 2 -
    (4 * (2 * m ^ 2 - 3 * m * n + 2 * n ^ 2) / D) * W
  (-24) * m ^ 2 * D * T - 48 * m ^ 3 * n

def Y_fwd {K : Type*} [Field K] (m n s Yq : K) : K :=
  let X := X_fwd m n s Yq
  let W := (s - 3)⁻¹
  W * (48 * m ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2)) +
    4 * X * m ^ 2 - 6 * X * m * n + 4 * X * n ^ 2 +
    72 * m ^ 6 - 144 * m ^ 4 * n ^ 2 + 72 * m ^ 2 * n ^ 4

/-- Master algebraic identity connecting the elliptic curve `Y² = X³ + B X² + C X`
    and the quartic `Z² = W⁴ f_t(3 + W⁻¹)` in one shot! -/
lemma master_birational_identity {K : Type*} [Field K] (m n W Z : K)
    (hD : m ^ 2 + n ^ 2 ≠ 0) (hW : W ≠ 0) :
    let D := m ^ 2 + n ^ 2
    let B := 25 * m ^ 4 + 48 * m ^ 3 * n + 50 * m ^ 2 * n ^ 2 - 48 * m * n ^ 3 + 25 * n ^ 4
    let C := 576 * m ^ 2 * n ^ 2 * (m - n) ^ 2 * (m + n) ^ 2
    let T := Z - (48 * m ^ 2 / D) * W ^ 2 - (4 * (2 * m ^ 2 - 3 * m * n + 2 * n ^ 2) / D) * W
    let X := (-24) * m ^ 2 * D * T - 48 * m ^ 3 * n
    let Y := W * (48 * m ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2)) +
      4 * X * m ^ 2 - 6 * X * m * n + 4 * X * n ^ 2 +
      72 * m ^ 6 - 144 * m ^ 4 * n ^ 2 + 72 * m ^ 2 * n ^ 4
    Y ^ 2 - (X ^ 3 + B * X ^ 2 + C * X) =
      (-576) * m ^ 4 * D ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2) *
        (Z ^ 2 - W ^ 4 * ft_val m n (3 + W⁻¹)) := by
  dsimp only [ft_val]
  field_simp [hD, hW]
  ring

/-- Inverse direction: any rational point `(X, Y)` on `E_{m, n}` with `W_den ≠ 0, W_inv ≠ 0`
    satisfies `Yq_inv² = ft_val m n s_inv`. -/
lemma Yq_inv_sq {K : Type*} [Field K] [CharZero K] {m n X Y : K}
    (hm : m ≠ 0) (hD : m ^ 2 + n ^ 2 ≠ 0)
    (hXden : X + 9 * (m ^ 2 - n ^ 2) ^ 2 ≠ 0)
    (hW : W_inv m n X Y ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 +
      (25 * m ^ 4 + 48 * m ^ 3 * n + 50 * m ^ 2 * n ^ 2 - 48 * m * n ^ 3 + 25 * n ^ 4) * X ^ 2 +
      (576 * m ^ 2 * n ^ 2 * (m - n) ^ 2 * (m + n) ^ 2) * X) :
    (Yq_inv m n X Y) ^ 2 = ft_val m n (s_inv m n X Y) := by
  set W := W_inv m n X Y
  set Z := Z_inv m n X Y
  have hWden_ne : W_den m n X ≠ 0 := by
    dsimp [W_den]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm)) hXden
  have hT_eq : Z - (48 * m ^ 2 / (m ^ 2 + n ^ 2)) * W ^ 2 -
      (4 * (2 * m ^ 2 - 3 * m * n + 2 * n ^ 2) / (m ^ 2 + n ^ 2)) * W = T_inv m n X := by
    dsimp [Z, Z_inv, W]; ring
  have hX_eq : (-24) * m ^ 2 * (m ^ 2 + n ^ 2) * T_inv m n X - 48 * m ^ 3 * n = X := by
    dsimp [T_inv]; field_simp [hm, hD]; ring
  have hY_eq : W * (48 * m ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2)) +
      4 * X * m ^ 2 - 6 * X * m * n + 4 * X * n ^ 2 +
      72 * m ^ 6 - 144 * m ^ 4 * n ^ 2 + 72 * m ^ 2 * n ^ 4 = Y := by
    have h1 : W * W_den m n X = W_num m n X Y := by
      dsimp [W, W_inv]; field_simp [hWden_ne]
    dsimp [W_den, W_num] at h1
    linear_combination h1
  have hmaster := master_birational_identity m n W Z hD hW
  dsimp only at hmaster
  rw [hT_eq, hX_eq, hY_eq] at hmaster
  have hlhs0 : Y ^ 2 - (X ^ 3 +
      (25 * m ^ 4 + 48 * m ^ 3 * n + 50 * m ^ 2 * n ^ 2 - 48 * m * n ^ 3 + 25 * n ^ 4) * X ^ 2 +
      (576 * m ^ 2 * n ^ 2 * (m - n) ^ 2 * (m + n) ^ 2) * X) = 0 := sub_eq_zero.mpr hcurve
  rw [hlhs0] at hmaster
  have hpref : (-576) * m ^ 4 * (m ^ 2 + n ^ 2) ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hm)) (pow_ne_zero 2 hD)) hXden
  have hZ2 : Z ^ 2 - W ^ 4 * ft_val m n (3 + W⁻¹) = 0 :=
    (mul_eq_zero.mp hmaster.symm).resolve_left hpref
  simp only [Yq_inv, s_inv]
  change (Z / W ^ 2) ^ 2 = ft_val m n (3 + W⁻¹)
  have hW4 : (W ^ 2) ^ 2 = W ^ 4 := by ring
  rw [div_pow, hW4, div_eq_iff (pow_ne_zero 4 hW)]
  linear_combination hZ2

/-- Forward map lands on `E°` and is a right-inverse to `(W_inv, s_inv, Yq_inv)`! -/
lemma fwd_on_idComp_and_roundtrip {m n s : ℝ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m ≠ n) (hmnp : m ≠ -n) (hs3 : s ≠ 3) :
    let Yq := -Real.sqrt (ft_val m n s)
    let X := X_fwd m n s Yq
    let Y := Y_fwd m n s Yq
    InIdComp (25 * m ^ 4 + 48 * m ^ 3 * n + 50 * m ^ 2 * n ^ 2 - 48 * m * n ^ 3 + 25 * n ^ 4)
      (576 * m ^ 2 * n ^ 2 * (m - n) ^ 2 * (m + n) ^ 2) (.affine X Y) ∧
    W_inv m n X Y = (s - 3)⁻¹ ∧ s_inv m n X Y = s ∧ Yq_inv m n X Y = Yq := by
  set D : ℝ := m ^ 2 + n ^ 2
  have hD : 0 < D := by positivity
  have hmn_ne : (m - n) * (m + n) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hmn) (fun h => hmnp (by linarith))
  have hsne : s - 3 ≠ 0 := sub_ne_zero.mpr hs3
  set L : ℝ := -(8 * m ^ 2 * s + 24 * m ^ 2 - 2 * m * n * s ^ 2 + 18 * m * n +
    8 * n ^ 2 * s - 24 * n ^ 2)
  have hid : D ^ 2 * ft_val m n s = L ^ 2 + ((m - n) * (m + n) * (s - 3) * (s + 3)) ^ 2 := by
    dsimp [ft_val, D, L]
    field_simp [hD.ne']
    ring
  have hft_pos : 0 < ft_val m n s := by
    by_cases hs_m3 : s + 3 = 0
    · have hs_eq : s = -3 := by linarith
      have hLval : L = 48 * n ^ 2 := by dsimp [L]; rw [hs_eq]; ring
      have hpos : 0 < D ^ 2 * ft_val m n s := by
        rw [hid, hLval]; positivity
      exact pos_of_mul_pos_right hpos (sq_nonneg D)
    · have hne : (m - n) * (m + n) * (s - 3) * (s + 3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hmn_ne hsne) hs_m3
      have hpos : 0 < D ^ 2 * ft_val m n s := by
        rw [hid]; nlinarith [sq_nonneg L, sq_pos_of_ne_zero hne]
      exact pos_of_mul_pos_right hpos (sq_nonneg D)
  set Yq : ℝ := -Real.sqrt (ft_val m n s)
  set X : ℝ := X_fwd m n s Yq
  set Y : ℝ := Y_fwd m n s Yq
  have hX_nonneg : 0 ≤ X := by
    have hXeq : X = 24 * m ^ 2 * (D * Real.sqrt (ft_val m n s) - L) / (s - 3) ^ 2 := by
      dsimp [X, X_fwd, Yq, D, L]
      field_simp [hD.ne', hsne]
      ring
    rw [hXeq]
    have hDL : L ≤ D * Real.sqrt (ft_val m n s) := by
      have hsq : L ^ 2 ≤ (D * Real.sqrt (ft_val m n s)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hft_pos.le, hid]
        nlinarith [sq_nonneg ((m - n) * (m + n) * (s - 3) * (s + 3))]
      have hnn : 0 ≤ D * Real.sqrt (ft_val m n s) := mul_nonneg hD.le (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (D * Real.sqrt (ft_val m n s) - L),
        sq_nonneg (D * Real.sqrt (ft_val m n s) + L)]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hDL)) (sq_nonneg _)
  set W : ℝ := (s - 3)⁻¹
  set Z : ℝ := Yq * W ^ 2
  have hW_ne : W ≠ 0 := inv_ne_zero hsne
  have h3W : 3 + W⁻¹ = s := by dsimp [W]; rw [inv_inv]; ring
  have hZ_eq : Z ^ 2 - W ^ 4 * ft_val m n (3 + W⁻¹) = 0 := by
    rw [h3W]
    dsimp [Z, Yq]
    rw [mul_pow, neg_sq, Real.sq_sqrt hft_pos.le]
    ring
  have hmaster := master_birational_identity m n W Z hD.ne' hW_ne
  have hcurve : OnCurve
      (25 * m ^ 4 + 48 * m ^ 3 * n + 50 * m ^ 2 * n ^ 2 - 48 * m * n ^ 3 + 25 * n ^ 4)
      (576 * m ^ 2 * n ^ 2 * (m - n) ^ 2 * (m + n) ^ 2) (.affine X Y) := by
    simp only [OnCurve]
    dsimp only at hmaster
    rw [hZ_eq, mul_zero] at hmaster
    have hX_def : (-24) * m ^ 2 * (m ^ 2 + n ^ 2) *
        (Z - 48 * m ^ 2 / (m ^ 2 + n ^ 2) * W ^ 2 -
          4 * (2 * m ^ 2 - 3 * m * n + 2 * n ^ 2) / (m ^ 2 + n ^ 2) * W) -
        48 * m ^ 3 * n = X := rfl
    have hY_def : W * (48 * m ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2)) +
        4 * X * m ^ 2 - 6 * X * m * n + 4 * X * n ^ 2 +
        72 * m ^ 6 - 144 * m ^ 4 * n ^ 2 + 72 * m ^ 2 * n ^ 4 = Y := rfl
    rw [hX_def, hY_def] at hmaster
    exact sub_eq_zero.mp hmaster
  have hXden : 0 < X + 9 * (m ^ 2 - n ^ 2) ^ 2 := by
    have hmn2 : m ^ 2 - n ^ 2 ≠ 0 := by
      have : m ^ 2 - n ^ 2 = (m - n) * (m + n) := by ring
      rw [this]; exact hmn_ne
    have hpos : 0 < 9 * (m ^ 2 - n ^ 2) ^ 2 := by positivity
    linarith
  have hWden : W_den m n X ≠ 0 := by
    dsimp [W_den]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm)) hXden.ne'
  have hW_rt : W_inv m n X Y = W := by
    simp only [W_inv, W_num, W_den]
    have hnum : -4 * X * m ^ 2 + 6 * X * m * n - 4 * X * n ^ 2 + Y -
        72 * m ^ 6 + 144 * m ^ 4 * n ^ 2 - 72 * m ^ 2 * n ^ 4 =
        W * (48 * m ^ 2 * (X + 9 * (m ^ 2 - n ^ 2) ^ 2)) := by
      dsimp [Y, Y_fwd, W]; ring
    rw [hnum]
    dsimp [W_den] at hWden
    field_simp [hWden]
  have hs_rt : s_inv m n X Y = s := by
    simp only [s_inv, hW_rt]; exact h3W
  have hYq_rt : Yq_inv m n X Y = Yq := by
    have hT_rt : T_inv m n X = Z - (48 * m ^ 2 / D) * W ^ 2 -
        (4 * (2 * m ^ 2 - 3 * m * n + 2 * n ^ 2) / D) * W := by
      dsimp [T_inv, X, X_fwd, Z, W, D]
      field_simp [hm, hD.ne']
      ring
    have hZ_rt : Z_inv m n X Y = Z := by
      simp only [Z_inv, hW_rt, hT_rt]
      dsimp [D]; ring
    simp only [Yq_inv, hW_rt, hZ_rt]
    dsimp [Z]
    field_simp [hW_ne]
  exact ⟨⟨hcurve, hX_nonneg⟩, hW_rt, hs_rt, hYq_rt⟩

/-- Point on the line of direction `((n² - m²)/D, 2 m n / D)` at parameter `u`. -/
noncomputable def linePt (m n u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let D := m ^ 2 + n ^ 2
  WithLp.toLp 2 ![u * (n ^ 2 - m ^ 2) / D, u * (2 * m * n) / D]

/-- Distance helper in `EuclideanSpace ℝ (Fin 2)`. -/
lemma dist_toLp2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₂, y₂]) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Rational-distance verification for any rational point `(X, Y) ∈ E_{m, n}(ℚ)` with
    `X ≥ 0`, `W_inv ≠ 0`, `s_inv ≠ a`. -/
lemma rational_distances_of_rat_point {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m ≠ n) (hmnp : m ≠ -n) {X Y : ℚ}
    (hcurve : OnCurve (B_int m n : ℚ) (C_int m n : ℚ) (.affine X Y))
    (hXnn : (0 : ℝ) ≤ (X : ℝ))
    (hW : W_inv (m : ℚ) (n : ℚ) X Y ≠ 0)
    (hsa : s_inv (m : ℚ) (n : ℚ) X Y - 3 * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) ≠ 0) :
    let u := u_inv (m : ℚ) (n : ℚ) X Y
    let p := linePt (m : ℝ) (n : ℝ) (u : ℝ)
    ∀ q ∈ ({(0, 0), (3, 0), (0, 4)} : Finset (ℚ × ℚ)),
      ∃ r : ℚ, dist p (WithLp.toLp 2 ![(q.1 : ℝ), Real.sqrt ((1 : ℚ) : ℝ) * (q.2 : ℝ)]) = (r : ℝ) := by
  intro u p q hq
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hDR : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2).ne'
  have hDQ : (m : ℚ) ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by
    intro h0; apply hDR; exact_mod_cast h0
  have hXdenQ : X + 9 * ((m : ℚ) ^ 2 - (n : ℚ) ^ 2) ^ 2 ≠ 0 := by
    intro h0
    have hR : (X : ℝ) + 9 * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ^ 2 = 0 := by exact_mod_cast h0
    have hmnR : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := by
      have : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 = ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ)) := by ring
      rw [this]
      refine mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hmn)) ?_
      intro h; apply hmnp; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
    have hpos : 0 < 9 * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ^ 2 := by positivity
    linarith
  have hYq2 : (Yq_inv (m : ℚ) (n : ℚ) X Y) ^ 2 =
      ft_val (m : ℚ) (n : ℚ) (s_inv (m : ℚ) (n : ℚ) X Y) := by
    apply Yq_inv_sq hmQ hDQ hXdenQ hW
    simpa only [OnCurve, B_int, C_int, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] using hcurve
  set s := s_inv (m : ℚ) (n : ℚ) X Y
  set Yq := Yq_inv (m : ℚ) (n : ℚ) X Y
  set a := 3 * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2)
  set b := 8 * (m : ℚ) * (n : ℚ) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2)
  have hu_def : u = (s ^ 2 - 9) / (2 * (s - a)) := rfl
  have hsqrt1 : Real.sqrt ((1 : ℚ) : ℝ) = 1 := by simp
  have hmem : q = (0, 0) ∨ q = (3, 0) ∨ q = (0, 4) := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hq
  rcases hmem with rfl | rfl | rfl
  · -- Vertex `(0, 0)`: distance is `|u|`
    refine ⟨|u|, ?_⟩
    dsimp [p, linePt]
    rw [hsqrt1, dist_toLp2]
    simp only [Rat.cast_zero, mul_zero, sub_zero]
    have hid : ((u : ℝ) * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ^ 2 +
        ((u : ℝ) * (2 * (m : ℝ) * (n : ℝ)) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ^ 2 =
        (u : ℝ) ^ 2 := by
      field_simp [hDR]; ring
    rw [hid, Real.sqrt_sq_eq_abs]
    push_cast; rfl
  · -- Vertex `(3, 0)`: distance is `|u - s|`
    refine ⟨|u - s|, ?_⟩
    dsimp [p, linePt]
    rw [hsqrt1, dist_toLp2]
    simp only [Rat.cast_ofNat, Rat.cast_zero, mul_zero, sub_zero]
    have hidQ : (u * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) - 3) ^ 2 +
        (u * (2 * (m : ℚ) * (n : ℚ)) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2)) ^ 2 = (u - s) ^ 2 := by
      rw [hu_def]
      dsimp [a] at hsa ⊢
      have hnum_sa : s * ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) - 3 * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) ≠ 0 := by
        intro h0; apply hsa; field_simp [hDQ]; linarith
      field_simp [hDQ, hnum_sa]
      ring
    have hidR : ((u : ℝ) * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - 3) ^ 2 +
        ((u : ℝ) * (2 * (m : ℝ) * (n : ℝ)) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ^ 2 =
        ((u : ℝ) - (s : ℝ)) ^ 2 := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hidQ
      push_cast at hcast
      exact hcast
    rw [hidR, Real.sqrt_sq_eq_abs]
    push_cast; rfl
  · -- Vertex `(0, 4)`: distance is `|Yq / (2 * (s - a))|`
    refine ⟨|Yq / (2 * (s - a))|, ?_⟩
    dsimp [p, linePt]
    rw [hsqrt1, dist_toLp2]
    simp only [Rat.cast_zero, Rat.cast_ofNat, sub_zero, one_mul]
    have hidQ : (u * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2)) ^ 2 +
        (u * (2 * (m : ℚ) * (n : ℚ)) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) - 4) ^ 2 =
        (Yq / (2 * (s - a))) ^ 2 := by
      have hdiv : (Yq / (2 * (s - a))) ^ 2 = Yq ^ 2 / (2 * (s - a)) ^ 2 := div_pow _ _ 2
      rw [hdiv, hYq2, hu_def]
      dsimp [ft_val, a, b] at hsa ⊢
      have hnum_sa : s * ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) - 3 * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) ≠ 0 := by
        intro h0; apply hsa; field_simp [hDQ]; linarith
      field_simp [hDQ, hnum_sa]
      ring
    have hidR : ((u : ℝ) * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ^ 2 +
        ((u : ℝ) * (2 * (m : ℝ) * (n : ℝ)) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - 4) ^ 2 =
        ((Yq / (2 * (s - a)) : ℚ) : ℝ) ^ 2 := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hidQ
      push_cast at hcast
      simpa using hcast
    rw [hidR, Real.sqrt_sq_eq_abs]
    push_cast; rfl

/-- Density of rational-distance points along any line `m = 7 j + 1`, `n = 7 k` (`k ≥ 1`). -/
lemma dense_on_line (j : ℤ) {k : ℕ} (hk : 0 < k) {u₀ ε : ℝ} (hu₀ : 0 < u₀) (hε : 0 < ε) :
    let m : ℤ := 7 * j + 1
    let n : ℤ := 7 * (k : ℤ)
    ∃ p : EuclideanSpace ℝ (Fin 2),
      dist p (linePt (m : ℝ) (n : ℝ) u₀) < ε ∧
      ∀ q ∈ ({(0, 0), (3, 0), (0, 4)} : Finset (ℚ × ℚ)),
        ∃ r : ℚ, dist p (WithLp.toLp 2 ![(q.1 : ℝ), Real.sqrt ((1 : ℚ) : ℝ) * (q.2 : ℝ)]) = (r : ℝ) := by
  intro m n
  have hm : m ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  have hmn : m ≠ n := by omega
  have hmnp : m ≠ -n := by omega
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmnR : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hmn
  have hmnpR : (m : ℝ) ≠ -(n : ℝ) := by
    intro h; apply hmnp; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have hB : (0 : ℝ) < (B_int m n : ℝ) := B_int_pos hm hn
  have hC : (0 : ℝ) < (C_int m n : ℝ) := C_int_pos hm hn hmn hmnp
  set B : ℝ := (B_int m n : ℝ)
  set C : ℝ := (C_int m n : ℝ)
  set D : ℝ := (m : ℝ) ^ 2 + (n : ℝ) ^ 2
  have hD : 0 < D := by positivity
  set a : ℝ := 3 * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / D
  -- Construct `s₀ > a`, `s₀ ≠ 3`, with `(s₀² - 9)/(2(s₀ - a)) = u₀`:
  have ha_abs : a ^ 2 < 9 := by
    have hdiff : 9 - a ^ 2 = 36 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / D ^ 2 := by
      dsimp [a, D]; field_simp [hD.ne']; ring
    have hpos : 0 < 36 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / D ^ 2 := by positivity
    linarith
  have hrad_pos : 0 < u₀ ^ 2 - 2 * a * u₀ + 9 := by nlinarith [sq_nonneg (u₀ - a)]
  set s₀ : ℝ := u₀ + Real.sqrt (u₀ ^ 2 - 2 * a * u₀ + 9)
  have hsa0 : a < s₀ := by
    have h1 : (u₀ - a) ^ 2 < u₀ ^ 2 - 2 * a * u₀ + 9 := by nlinarith
    have h2 : |u₀ - a| < Real.sqrt (u₀ ^ 2 - 2 * a * u₀ + 9) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have h3 : a - u₀ ≤ |u₀ - a| := by
      have : a - u₀ = -(u₀ - a) := by ring
      rw [this]; exact neg_le_abs _
    dsimp [s₀]; linarith
  have hs3 : s₀ ≠ 3 := by
    intro h3
    have hsq : (3 - u₀) ^ 2 = u₀ ^ 2 - 2 * a * u₀ + 9 := by
      have hsr : Real.sqrt (u₀ ^ 2 - 2 * a * u₀ + 9) = 3 - u₀ := by dsimp [s₀] at h3; linarith
      rw [← hsr, Real.sq_sqrt hrad_pos.le]
    have ha_lt3 : a < 3 := by nlinarith
    nlinarith
  have hu0_eq : (s₀ ^ 2 - 9) / (2 * (s₀ - a)) = u₀ := by
    have hsr : (s₀ - u₀) ^ 2 = u₀ ^ 2 - 2 * a * u₀ + 9 := by
      have : s₀ - u₀ = Real.sqrt (u₀ ^ 2 - 2 * a * u₀ + 9) := by dsimp [s₀]; ring
      rw [this, Real.sq_sqrt hrad_pos.le]
    have hne : s₀ - a ≠ 0 := (sub_pos.mpr hsa0).ne'
    field_simp [hne]
    linarith
  -- Target point `P₀ = (X₀, Y₀) ∈ E°` via forward map
  obtain ⟨hP0_id, hW0, hs0, _⟩ := fwd_on_idComp_and_roundtrip hmR hnR hmnR hmnpR hs3
  set Yq₀ : ℝ := -Real.sqrt (ft_val (m : ℝ) (n : ℝ) s₀)
  set X₀ : ℝ := X_fwd (m : ℝ) (n : ℝ) s₀ Yq₀
  set Y₀ : ℝ := Y_fwd (m : ℝ) (n : ℝ) s₀ Yq₀
  have hB_def : B = 25 * (m : ℝ) ^ 4 + 48 * (m : ℝ) ^ 3 * (n : ℝ) +
      50 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 - 48 * (m : ℝ) * (n : ℝ) ^ 3 + 25 * (n : ℝ) ^ 4 := by
    simp only [B, B_int]; push_cast; ring
  have hC_def : C = 576 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 *
      ((m : ℝ) - (n : ℝ)) ^ 2 * ((m : ℝ) + (n : ℝ)) ^ 2 := by
    simp only [C, C_int]; push_cast; ring
  have hP0_id' : InIdComp B C (.affine X₀ Y₀) := by rwa [hB_def, hC_def]
  set r₀ : ℝ := theta (.affine X₀ Y₀)
  have hPhi_r0 : Phi B C r₀ = .affine X₀ Y₀ := phi_theta hB hC hP0_id' (by simp)
  have hx_r0 : r₀ ^ 2 = X₀ := by
    have := congrArg (fun p => match p with | .zero => (0 : ℝ) | .affine x _ => x) hPhi_r0
    simpa [Phi] using this
  have hy_r0 : yCoord B C r₀ = Y₀ := by
    have := congrArg (fun p => match p with | .zero => (0 : ℝ) | .affine _ y => y) hPhi_r0
    simpa [Phi, yCoord] using this
  -- Continuity of `r ↦ W_inv`, `r ↦ s_inv`, `r ↦ u_inv` at `r₀`:
  have hWden_pos : ∀ r : ℝ, W_den (m : ℝ) (n : ℝ) (r ^ 2) ≠ 0 := by
    intro r
    have hmn2 : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := by
      have : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 = ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ)) := by ring
      rw [this]; exact mul_ne_zero (sub_ne_zero.mpr hmnR) (fun h => hmnpR (by linarith))
    have hpos : 0 < 48 * (m : ℝ) ^ 2 * (r ^ 2 + 9 * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ^ 2) := by
      positivity
    exact hpos.ne'
  have hcont_W : Continuous (fun r : ℝ => W_inv (m : ℝ) (n : ℝ) (r ^ 2) (yCoord B C r)) := by
    refine Continuous.div ?_ ?_ hWden_pos
    · have hy := yCoord_continuous B C
      dsimp only [W_num]
      fun_prop
    · dsimp only [W_den]; fun_prop
  have hW_r0_ne : W_inv (m : ℝ) (n : ℝ) (r₀ ^ 2) (yCoord B C r₀) ≠ 0 := by
    rw [hx_r0, hy_r0, hW0]; exact inv_ne_zero (sub_ne_zero.mpr hs3)
  have hcont_s : ContinuousAt (fun r : ℝ => s_inv (m : ℝ) (n : ℝ) (r ^ 2) (yCoord B C r)) r₀ :=
    continuousAt_const.add (hcont_W.continuousAt.inv₀ hW_r0_ne)
  have hsa_r0 : s_inv (m : ℝ) (n : ℝ) (r₀ ^ 2) (yCoord B C r₀) - a ≠ 0 := by
    rw [hx_r0, hy_r0, hs0]; exact (sub_pos.mpr hsa0).ne'
  have hcont_u : ContinuousAt (fun r : ℝ => u_inv (m : ℝ) (n : ℝ) (r ^ 2) (yCoord B C r)) r₀ := by
    refine ContinuousAt.div ?_ ?_ (mul_ne_zero two_ne_zero hsa_r0)
    · exact (hcont_s.pow 2).sub continuousAt_const
    · exact continuousAt_const.mul (hcont_s.sub continuousAt_const)
  have hu_r0 : u_inv (m : ℝ) (n : ℝ) (r₀ ^ 2) (yCoord B C r₀) = u₀ := by
    simp only [u_inv]
    rw [hx_r0, hy_r0, hs0]
    exact hu0_eq
  -- Distance `dist (linePt m n u) (linePt m n u₀) = |u - u₀|`!
  have hdist_line : ∀ u : ℝ, dist (linePt (m : ℝ) (n : ℝ) u) (linePt (m : ℝ) (n : ℝ) u₀) =
      |u - u₀| := by
    intro u
    dsimp [linePt]
    rw [dist_toLp2]
    have hid : (u * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / D - u₀ * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / D) ^ 2 +
        (u * (2 * (m : ℝ) * (n : ℝ)) / D - u₀ * (2 * (m : ℝ) * (n : ℝ)) / D) ^ 2 =
        (u - u₀) ^ 2 := by
      dsimp [D]; field_simp [hD.ne']; ring
    rw [hid, Real.sqrt_sq_eq_abs]
  -- Combine openness of `{W ≠ 0}`, `{s ≠ a}`, and `{|u - u₀| < ε}` near `r₀`:
  have hev_W : ∀ᶠ r in nhds r₀, W_inv (m : ℝ) (n : ℝ) (r ^ 2) (yCoord B C r) ≠ 0 :=
    hcont_W.continuousAt.eventually (isOpen_ne.mem_nhds hW_r0_ne)
  have hev_sa : ∀ᶠ r in nhds r₀, s_inv (m : ℝ) (n : ℝ) (r ^ 2) (yCoord B C r) - a ≠ 0 :=
    (hcont_s.sub continuousAt_const).eventually (isOpen_ne.mem_nhds hsa_r0)
  have hev_u : ∀ᶠ r in nhds r₀, |u_inv (m : ℝ) (n : ℝ) (r ^ 2) (yCoord B C r) - u₀| < ε := by
    have hmem : Metric.ball u₀ ε ∈ nhds u₀ := Metric.ball_mem_nhds u₀ hε
    have h1 := hcont_u.eventually (hu_r0.symm ▸ hmem)
    filter_upwards [h1] with r hr
    rw [Real.dist_eq, hu_r0] at hr
    exact hr
  have hev_all := hev_W.and (hev_sa.and hev_u)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp hev_all
  -- Use Kronecker density of `{N • Q}` on `E°`!
  obtain ⟨hQ7, ht_ne, ht_val⟩ := Q_inE7_val1 j k
  have hinf := infinite_order_of_inE7 hB hC (Q_inIdComp m n) hQ7 ht_ne ht_val
  obtain ⟨N, _, rN, hPN, hrN⟩ := dense_orbit_param hB hC (Q_inIdComp m n) hinf r₀ η hη_pos
  have hres := hη_sub (y := rN) (by simpa [Real.dist_eq] using hrN)
  obtain ⟨hWN_R, hsaN_R, huN_R⟩ := hres
  -- Extract rational coordinates `(XN, YN)` of `nsmulP N Q`!
  have hQ_cast : mapQtoR (nsmulP (B_int m n : ℚ) (C_int m n : ℚ) N (.affine (XQ m n) (YQ m n))) =
      Phi B C rN := by
    rw [mapQtoR_nsmulP]
    have hB' : ((B_int m n : ℚ) : ℝ) = B := by simp [B]
    have hC' : ((C_int m n : ℚ) : ℝ) = C := by simp [C]
    rw [hB', hC']
    exact hPN
  cases hPQ : nsmulP (B_int m n : ℚ) (C_int m n : ℚ) N (.affine (XQ m n) (YQ m n)) with
  | zero =>
    rw [hPQ] at hQ_cast
    exact (phi_ne_zero B C rN hQ_cast.symm).elim
  | affine XN YN =>
    rw [hPQ] at hQ_cast
    simp only [mapQtoR, Phi] at hQ_cast
    have hXN_eq : (XN : ℝ) = rN ^ 2 := by
      injection hQ_cast
    have hYN_eq : (YN : ℝ) = yCoord B C rN := by
      injection hQ_cast
    have hcurveN : OnCurve (B_int m n : ℚ) (C_int m n : ℚ) (.affine XN YN) := by
      rw [← hPQ]; exact onCurve_nsmulP (Q_onCurve m n) N
    have hXnn : (0 : ℝ) ≤ (XN : ℝ) := by rw [hXN_eq]; exact sq_nonneg rN
    have hWN_cast : ((W_inv (m : ℚ) (n : ℚ) XN YN : ℚ) : ℝ) =
        W_inv (m : ℝ) (n : ℝ) (rN ^ 2) (yCoord B C rN) := by
      simp only [W_inv, W_num, W_den]
      push_cast
      rw [hXN_eq, hYN_eq]
    have hWN_Q : W_inv (m : ℚ) (n : ℚ) XN YN ≠ 0 := by
      intro h0; apply hWN_R; rw [← hWN_cast, h0, Rat.cast_zero]
    have hsaN_cast : (((s_inv (m : ℚ) (n : ℚ) XN YN -
        3 * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2)) : ℚ) : ℝ) =
        s_inv (m : ℝ) (n : ℝ) (rN ^ 2) (yCoord B C rN) - a := by
      simp only [s_inv, a, D]
      push_cast
      rw [hWN_cast]
    have hsaN_Q : s_inv (m : ℚ) (n : ℚ) XN YN -
        3 * ((n : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) ≠ 0 := by
      intro h0; apply hsaN_R; rw [← hsaN_cast, h0, Rat.cast_zero]
    have huN_cast : ((u_inv (m : ℚ) (n : ℚ) XN YN : ℚ) : ℝ) =
        u_inv (m : ℝ) (n : ℝ) (rN ^ 2) (yCoord B C rN) := by
      simp only [u_inv, s_inv]
      push_cast
      rw [hWN_cast]
    refine ⟨linePt (m : ℝ) (n : ℝ) ((u_inv (m : ℚ) (n : ℚ) XN YN : ℚ) : ℝ), ?_,
      rational_distances_of_rat_point hm hn hmn hmnp hcurveN hXnn hWN_Q hsaN_Q⟩
    rw [hdist_line, huN_cast]
    exact huN_R

/-- Density in `ℝ²` of points at rational distances from `(0, 0), (3, 0), (0, 4)`. -/
theorem dense_rational_distance_right_triangle :
    Dense {p : EuclideanSpace ℝ (Fin 2) |
      ∀ q ∈ ({(0, 0), (3, 0), (0, 4)} : Finset (ℚ × ℚ)),
        ∃ r : ℚ, dist p (WithLp.toLp 2 ![(q.1 : ℝ), Real.sqrt ((1 : ℚ) : ℝ) * (q.2 : ℝ)]) = (r : ℝ)} := by
  rw [Metric.dense_iff]
  intro p₀ ε hε
  set x₀ : ℝ := p₀ 0
  set y₀ : ℝ := p₀ 1
  -- Perturb `p₀` slightly if `y₀ = 0` so `y₁ ≠ 0` (hence `r₁ = √(x₁² + y₁²) > 0` and `x₁ + r₁ > 0`):
  set y₁ : ℝ := if y₀ = 0 then ε / 4 else y₀
  set p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, y₁]
  have hy1_ne : y₁ ≠ 0 := by
    dsimp [y₁]
    split_ifs with h
    · linarith
    · exact h
  have hp1_dist : dist p₁ p₀ < ε / 2 := by
    have hp0_eq : p₀ = WithLp.toLp 2 ![x₀, y₀] := by
      ext i; fin_cases i <;> rfl
    rw [hp0_eq, dist_toLp2]
    dsimp [y₁]
    split_ifs with h
    · rw [h]
      have hval : (x₀ - x₀) ^ 2 + (ε / 4 - 0) ^ 2 = (ε / 4) ^ 2 := by ring
      rw [hval, Real.sqrt_sq (by linarith)]
      linarith
    · have hval : (x₀ - x₀) ^ 2 + (y₀ - y₀) ^ 2 = 0 := by ring
      rw [hval, Real.sqrt_zero]
      linarith
  set r₁ : ℝ := Real.sqrt (x₀ ^ 2 + y₁ ^ 2)
  have hr1_pos : 0 < r₁ := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x₀, sq_pos_of_ne_zero hy1_ne])
  have hxr_pos : 0 < x₀ + r₁ := by
    have hlt : |x₀| < r₁ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x₀) (by nlinarith [sq_pos_of_ne_zero hy1_ne])
    have : -x₀ ≤ |x₀| := neg_le_abs x₀
    linarith
  set t₁ : ℝ := y₁ / (x₀ + r₁)
  -- Stereographic parameterization `dir(t) = (r₁*(1 - t²)/(1 + t²), r₁*(2 t)/(1 + t²))` hits `p₁` at `t₁`:
  let dir : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    WithLp.toLp 2 ![r₁ * (1 - t ^ 2) / (1 + t ^ 2), r₁ * (2 * t) / (1 + t ^ 2)]
  have hdir_t1 : dir t₁ = p₁ := by
    have hr1_sq : r₁ ^ 2 = x₀ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
    have h1t : 1 + t₁ ^ 2 = 2 * r₁ / (x₀ + r₁) := by
      dsimp [t₁]; field_simp [hxr_pos.ne']; linear_combination -hr1_sq
    have h1mt : 1 - t₁ ^ 2 = 2 * x₀ / (x₀ + r₁) := by
      dsimp [t₁]; field_simp [hxr_pos.ne']; linear_combination hr1_sq
    ext i
    fin_cases i
    · dsimp [dir, p₁]
      rw [h1t, h1mt]
      field_simp [hxr_pos.ne', hr1_pos.ne']
    · dsimp [dir, p₁]
      rw [h1t]
      dsimp [t₁]
      field_simp [hxr_pos.ne', hr1_pos.ne']
  -- Continuity of `dir` at `t₁` directly via `dist_toLp2`:
  have hδt_ex : ∃ δt : ℝ, 0 < δt ∧ ∀ t : ℝ, |t - t₁| < δt → dist (dir t) (dir t₁) < ε / 4 := by
    have h0 : ContinuousAt (fun t : ℝ => r₁ * (1 - t ^ 2) / (1 + t ^ 2)) t₁ :=
      ((by fun_prop : Continuous fun t : ℝ => r₁ * (1 - t ^ 2)).div
        (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2) (fun t => by positivity)).continuousAt
    have h1 : ContinuousAt (fun t : ℝ => r₁ * (2 * t) / (1 + t ^ 2)) t₁ :=
      ((by fun_prop : Continuous fun t : ℝ => r₁ * (2 * t)).div
        (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2) (fun t => by positivity)).continuousAt
    obtain ⟨δ₀, hδ₀, h0'⟩ := Metric.continuousAt_iff.mp h0 (ε / 8) (by linarith)
    obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.continuousAt_iff.mp h1 (ε / 8) (by linarith)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht => ?_⟩
    have hx := h0' (by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _))
    have hy := h1' (by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _))
    rw [Real.dist_eq] at hx hy
    dsimp [dir]
    rw [dist_toLp2]
    have hsq_lt : (r₁ * (1 - t ^ 2) / (1 + t ^ 2) - r₁ * (1 - t₁ ^ 2) / (1 + t₁ ^ 2)) ^ 2 +
        (r₁ * (2 * t) / (1 + t ^ 2) - r₁ * (2 * t₁) / (1 + t₁ ^ 2)) ^ 2 < (ε / 4) ^ 2 := by
      have hx2 : (r₁ * (1 - t ^ 2) / (1 + t ^ 2) - r₁ * (1 - t₁ ^ 2) / (1 + t₁ ^ 2)) ^ 2 < (ε / 8) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (r₁ * (1 - t ^ 2) / (1 + t ^ 2) - r₁ * (1 - t₁ ^ 2) / (1 + t₁ ^ 2))]) hx
      have hy2 : (r₁ * (2 * t) / (1 + t ^ 2) - r₁ * (2 * t₁) / (1 + t₁ ^ 2)) ^ 2 < (ε / 8) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (r₁ * (2 * t) / (1 + t ^ 2) - r₁ * (2 * t₁) / (1 + t₁ ^ 2))]) hy
      nlinarith
    calc Real.sqrt _ < Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = ε / 4 := Real.sqrt_sq (by linarith)
  obtain ⟨δt, hδt_pos, hδt⟩ := hδt_ex
  -- Pick `k ≥ 1` with `1 / k < δt` and `j = ⌊k * t₁⌋`, so `t = (7 j + 1)/(7 k)` has `|t - t₁| < δt`!
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / δt)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0] at hk_gt
    linarith [div_pos one_pos hδt_pos]
  set j : ℤ := ⌊(k : ℝ) * t₁⌋
  set m : ℤ := 7 * j + 1
  set n : ℤ := 7 * (k : ℤ)
  have ht_dist : |((m : ℝ) / (n : ℝ)) - t₁| < δt := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have h7k : (0 : ℝ) < 7 * (k : ℝ) := by linarith
    have hfl1 : (j : ℝ) ≤ (k : ℝ) * t₁ := Int.floor_le _
    have hfl2 : (k : ℝ) * t₁ < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hnum : |((m : ℝ) - (n : ℝ) * t₁)| < 7 := by
      dsimp [m, n]; push_cast
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiv : |((m : ℝ) / (n : ℝ)) - t₁| = |((m : ℝ) - (n : ℝ) * t₁)| / (7 * (k : ℝ)) := by
      have hn_eq : (n : ℝ) = 7 * (k : ℝ) := by dsimp [n]; push_cast; ring
      have h1 : (m : ℝ) / (n : ℝ) - t₁ = ((m : ℝ) - (n : ℝ) * t₁) / (7 * (k : ℝ)) := by
        rw [hn_eq]; field_simp [h7k.ne']
      rw [h1, abs_div, abs_of_pos h7k]
    rw [hdiv]
    have hlt1 : |((m : ℝ) - (n : ℝ) * t₁)| / (7 * (k : ℝ)) < 7 / (7 * (k : ℝ)) :=
      div_lt_div_of_pos_right hnum h7k
    have h7cancel : 7 / (7 * (k : ℝ)) = 1 / (k : ℝ) := by field_simp [hkR.ne']
    have h1k : 1 / (k : ℝ) < δt := by
      rw [div_lt_iff₀ hkR]
      have := (div_lt_iff₀ hδt_pos).mp hk_gt
      linarith
    linarith
  have hp2_dist : dist (linePt (m : ℝ) (n : ℝ) r₁) p₁ < ε / 4 := by
    have hdir_eq : dir ((m : ℝ) / (n : ℝ)) = linePt (m : ℝ) (n : ℝ) r₁ := by
      have hnR : (n : ℝ) ≠ 0 := by
        dsimp [n]; exact Int.cast_ne_zero.mpr (by omega)
      have hD : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by
        have : 0 < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
        exact this.ne'
      have h1t : 1 + ((m : ℝ) / (n : ℝ)) ^ 2 ≠ 0 := by positivity
      ext i
      fin_cases i
      · dsimp [dir, linePt]
        field_simp [hnR, hD, h1t]
        ring
      · dsimp [dir, linePt]
        field_simp [hnR, hD, h1t]
        ring
    rw [← hdir_eq, ← hdir_t1]
    exact hδt _ ht_dist
  obtain ⟨p, hp_dist, hp_rat⟩ := dense_on_line j hk_pos hr1_pos (by linarith : (0 : ℝ) < ε / 4)
  refine ⟨p, ?_, hp_rat⟩
  rw [Metric.mem_ball]
  calc dist p p₀ ≤ dist p (linePt (m : ℝ) (n : ℝ) r₁) + dist (linePt (m : ℝ) (n : ℝ) r₁) p₀ :=
      dist_triangle _ _ _
    _ ≤ dist p (linePt (m : ℝ) (n : ℝ) r₁) +
        (dist (linePt (m : ℝ) (n : ℝ) r₁) p₁ + dist p₁ p₀) := by
      linarith [dist_triangle (linePt (m : ℝ) (n : ℝ) r₁) p₁ p₀]
    _ < ε / 4 + (ε / 4 + ε / 2) := by linarith
    _ = ε := by ring

end DenseRatDistRightTriangleH1

theorem OMA.solution : OMA.R_opg_dense_rational_distance_sets_in_the_plane_R1.H1 :=
  DenseRatDistRightTriangleH1.dense_rational_distance_right_triangle


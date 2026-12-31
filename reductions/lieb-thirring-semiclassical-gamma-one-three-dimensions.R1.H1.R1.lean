import OMAReductions.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1
import Mathlib

-- Credit: @Qwert-ly
-- Parent reduction by @bigdog69-lab. Original statement by @nlhoahiep.

namespace OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1

open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators RealInnerProductSpace

/- Three analytic inputs. The first concerns probability densities alone.
On successive fibers take conditional quantiles t into the three weights w.
Writing r = 1 - t², the triangular output is t_i divided by the square
root of the product of r up to i. The two identities below are the radial
identity and the squared diagonal Jacobian, before estimating any weights.
Only line derivatives are required, including on zero marginal fibers. -/
def H1 : Prop :=
  ∀ (ρ : E3 → ℝ), Continuous ρ → HasCompactSupport ρ → (∀ x, 0 ≤ ρ x) →
    (∫ x, ρ x) = 1 →
    ∀ w : Fin 3 → ℝ → ℝ, (∀ i, Continuous (w i)) →
    (∀ i, ∀ t ∈ Icc (-(9/10 : ℝ)) (9/10), 0 < w i t) →
    let J := ∏ i, ∫ t in (-(9/10 : ℝ))..(9/10), w i t
    ∃ Y d : Fin 3 → E3 → ℝ,
      (∀ i, Measurable (Y i) ∧ Measurable (d i) ∧
        (∃ B : ℝ, ∀ x, |Y i x| ≤ B) ∧ (∀ x, 0 ≤ d i x) ∧
        ∀ x, Continuous (fun s : ℝ => d i (x + s • EuclideanSpace.single i 1)) ∧
          HasDerivAt (fun s : ℝ => Y i (x + s • EuclideanSpace.single i 1)) (d i x) 0) ∧
      ∀ x, 0 < ρ x → ∃ a b c : ℝ,
        a ∈ Icc (-(9/10 : ℝ)) (9/10) ∧ b ∈ Icc (-(9/10 : ℝ)) (9/10) ∧
        c ∈ Icc (-(9/10 : ℝ)) (9/10) ∧
        (1 + ∑ i, Y i x ^ 2) * ((1-a^2)*(1-b^2)*(1-c^2)) = 1 ∧
        (d 0 x * d 1 x * d 2 x)^2 * (w 0 a * w 1 b * w 2 c)^2 *
          ((1-a^2)^5 * (1-b^2)^4 * (1-c^2)^3) = (J * ρ x)^2

/-- Fiberwise integration by parts with no global upper bound on d.
Nonnegativity allows the first integral to be treated by Tonelli. -/
def H2 : Prop :=
  ∀ (i : Fin 3) (Y d : E3 → ℝ), Measurable Y → Measurable d →
    (∃ B : ℝ, ∀ x, |Y x| ≤ B) → (∀ x, 0 ≤ d x) →
    (∀ x, Continuous (fun s : ℝ => d (x + s • EuclideanSpace.single i 1)) ∧
      HasDerivAt (fun s : ℝ => Y (x + s • EuclideanSpace.single i 1)) (d x) 0) →
    ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    let L := fun x => φ x * d x
    let R := fun x => -Y x * fderiv ℝ φ x (EuclideanSpace.single i 1)
    Integrable L ∧ Integrable R ∧ (∫ x, L x) = ∫ x, R x

/-- Normalized smooth approximation for the specified real-test gradient.
Only a subsequence with a.e. convergence and energy convergence is needed. -/
def H3 : Prop :=
  ∀ (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ), MemLp f 2 → (∀ i, MemLp (g i) 2) →
    IsWeakGrad f g → (∫ x, ‖f x‖ ^ 2) = 1 →
    ∃ F : ℕ → E3 → ℂ,
      (∀ n, ContDiff ℝ 1 (F n) ∧ HasCompactSupport (F n) ∧ (∫ x, ‖F n x‖ ^ 2) = 1) ∧
      (∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∑ i : Fin 3, ∫ x, ‖fderiv ℝ (F n) x (EuclideanSpace.single i 1)‖ ^ 2)
        atTop (𝓝 (∑ i, ∫ x, ‖g i x‖ ^ 2))

section Helpers

noncomputable section

/- Scalar certificate. Homogenize before expanding. On the first interval
we use the slightly larger right endpoint 5/6 to avoid a limiting argument.
Every coefficient after each change of variable is nonnegative. -/

private def U (y : ℝ) := 1 - y^4/5
private def V (y : ℝ) := 5*y/3
private def W (y : ℝ) := (3 + 5*y^4)/8

private lemma lowCoeffs (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (9/10 : ℝ)^6 * ((3*(1+t)^4 + 5*(5*t/6)^4)/8)^2 * (1+t)^21 -
      (5*t/6)^5 * ((1+t)^4 - (5*t/6)^4/5)^6 := by
  ring_nf
  positivity

private lemma lowPoly {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 4/5) :
    y^5 * U y ^ 6 ≤ (9/10 : ℝ)^6 * W y ^ 2 := by
  let t := y / (5/6 - y)
  have ht : 0 ≤ t := div_nonneg hy (by linarith)
  have he : y*(1+t) = 5*t/6 := by
    dsimp [t]
    have hp : (5:ℝ)/6 - y ≠ 0 := by linarith
    have hp2 : (5:ℝ) - y*6 ≠ 0 := by linarith
    field_simp [hp, hp2]
    ring
  have H := lowCoeffs t ht
  rw [← he] at H
  have H' : (1+t)^29 * (y^5 * U y ^ 6) ≤ (1+t)^29 * ((9/10 : ℝ)^6 * W y ^2) := by
    have e : (1+t)^29 * (y^5 * U y ^ 6) =
        (y*(1+t))^5 * ((1+t)^4 - (y*(1+t))^4/5)^6 := by
      unfold U
      ring
    have e2 : (1+t)^29 * ((9/10 : ℝ)^6 * W y ^2) =
        (9/10 : ℝ)^6 * ((3*(1+t)^4 + 5*(y*(1+t))^4)/8)^2 * (1+t)^21 := by
      unfold W
      ring
    rw [e, e2]
    exact sub_nonneg.mp H
  exact le_of_mul_le_mul_left H' (by positivity : (0:ℝ) < (1+t)^29)

private lemma midCoeffs (t : ℝ) (ht : 0 ≤ t) :
    let a := 4/5 + 6*t/5
    let b := 1+t
    0 ≤ 27^3 * (9/10 : ℝ)^6 * ((3*b^4+5*a^4)/8)^2 *
      (5*a/3*b^3 - (b^4-a^4/5))^3 - 64*a^5*(5*a/3)^9*b^6 := by
  dsimp only
  ring_nf
  positivity

private lemma tailCoeffs (t : ℝ) (ht : 0 ≤ t) :
    let y := 6/5+t
    0 ≤ 27^3 * (9/10 : ℝ)^6 * W y ^ 2 * (V y - U y)^3 - 64*y^5*V y ^ 9 := by
  dsimp [W, U, V]
  ring_nf
  positivity

private lemma highPoly {y : ℝ} (h : 4/5 ≤ y) :
    64*y^5*V y ^ 9 ≤ 27^3 * (9/10 : ℝ)^6 * W y ^ 2 * (V y - U y)^3 := by
  rcases lt_or_ge y (6/5) with h' | h'
  · let t := (y-4/5)/(6/5-y)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'.le)
    have he : y*(1+t) = 4/5 + 6*t/5 := by
      dsimp [t]
      have hp : (6:ℝ)/5 - y ≠ 0 := by linarith
      have hp2 : (6:ℝ) - y*5 ≠ 0 := by linarith
      field_simp [hp, hp2]
      ring
    have H := midCoeffs t ht
    dsimp only at H
    rw [← he] at H
    have H' : (1+t)^20 * (64*y^5*V y^9) ≤
        (1+t)^20 * (27^3 * (9/10 : ℝ)^6 * W y^2 * (V y - U y)^3) := by
      have e : (1+t)^20 * (64*y^5*V y^9) =
          64*(y*(1+t))^5*(5*(y*(1+t))/3)^9*(1+t)^6 := by
        unfold V
        ring
      have e2 : (1+t)^20 * (27^3 * (9/10 : ℝ)^6 * W y^2 * (V y - U y)^3) =
          27^3 * (9/10 : ℝ)^6 * ((3*(1+t)^4 + 5*(y*(1+t))^4)/8)^2 *
            (5*(y*(1+t))/3*(1+t)^3 - ((1+t)^4 - (y*(1+t))^4/5))^3 := by
        unfold U V W
        ring
      rw [e, e2]
      exact sub_nonneg.mp H
    exact le_of_mul_le_mul_left H' (by positivity : (0:ℝ) < (1+t)^20)
  · have H := tailCoeffs (y-6/5) (sub_nonneg.mpr h')
    dsimp only at H
    rw [show (6:ℝ)/5 + (y-6/5) = y by ring] at H
    exact sub_nonneg.mp H

private lemma smallSlope {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 2*v ≤ 3*u) (hz : 0 ≤ z) :
    (u+v*z)^6 ≤ u^6*(1+z)^9 := by
  have h : u+v*z ≤ u*(1+3*z/2) := by
    linarith only [mul_le_mul_of_nonneg_right hs hz]
  have h' : (1+3*z/2)^2 ≤ (1+z)^3 := by
    linarith only [sq_nonneg z, pow_nonneg hz 3]
  calc
    _ ≤ (u*(1+3*z/2))^6 := pow_le_pow_left₀ (by positivity) h _
    _ = u^6*((1+3*z/2)^2)^3 := by ring
    _ ≤ u^6*((1+z)^3)^3 := by gcongr
    _ = _ := by ring

/- The unconstrained optimum follows from a factored cubic remainder.
When the affine numerator is negative the original comparison is automatic. -/
private lemma largeSlope {u v z : ℝ} (_hv : 0 ≤ v) (h : u ≤ v)
    (hp : 0 ≤ u+v*z) :
    27^3*(v-u)^3*(u+v*z)^6 ≤ 64*v^9*(1+z)^9 := by
  have h₀ : 0 ≤ (v*(1+z)-3*(v-u))^2 * (4*(u+v*z)+(v-u)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (by positivity) (sub_nonneg.mpr h))
  have e : 27*(v-u)*(u+v*z)^2 ≤ 4*(v*(1+z))^3 := by
    linarith only [h₀]
  have H := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 27)
    (sub_nonneg.mpr h)) (sq_nonneg _)) e 3
  calc
    27^3*(v-u)^3*(u+v*z)^6 = (27*(v-u)*(u+v*z)^2)^3 := by ring
    _ ≤ (4*(v*(1+z))^3)^3 := H
    _ = 64*v^9*(1+z)^9 := by ring

private lemma ratioBound {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 0 ≤ U y + V y*z) :
    y^5 * (U y + V y*z)^6 ≤ (9/10 : ℝ)^6 * W y ^ 2 * (1+z)^9 := by
  have hv : 0 ≤ V y := by unfold V; positivity
  rcases le_total y (4/5) with h | h
  · have hs : 2*V y ≤ 3*U y := by
      unfold V U
      linarith only [h, pow_le_pow_left₀ hy h 4]
    have hu : 0 ≤ U y := by linarith
    calc
      _ ≤ y^5 * (U y ^ 6 * (1+z)^9) :=
        mul_le_mul_of_nonneg_left (smallSlope hu hv hs hz) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (lowPoly hy h) (by positivity)
  · have h' : U y < V y := by
      unfold V U
      linarith only [h, pow_nonneg hy 4]
    have hD : 0 < V y - U y := sub_pos.mpr h'
    apply le_of_mul_le_mul_left _ (show 0 < 27^3*(V y-U y)^3 by positivity)
    calc
      _ = y^5 * (27^3*(V y-U y)^3*(U y+V y*z)^6) := by ring
      _ ≤ y^5 * (64*V y ^ 9*(1+z)^9) :=
        mul_le_mul_of_nonneg_left (largeSlope hv h'.le hp) (by positivity)
      _ = 64*y^5*V y ^ 9 * (1+z)^9 := by ring
      _ ≤ 27^3*(9/10 : ℝ)^6*W y ^ 2*(V y-U y)^3 * (1+z)^9 :=
        mul_le_mul_of_nonneg_right (highPoly h) (by positivity)
      _ = _ := by ring

private def mix (s : ℝ) := (3*s^(10/3 : ℝ)+5*s^2)/8

private lemma sixth {s : ℝ} (hs : 0 ≤ s) :
    (s^(5/2 : ℝ))^6 = s^15 := by
  rw [← Real.rpow_mul_natCast hs, show (5/2 : ℝ)*(6 : ℕ) = (15 : ℕ) by norm_num,
    Real.rpow_natCast]

private lemma scalar {s z D : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (hd : 0 ≤ D)
    (hD : (57/5 * (9/10) : ℝ)^6 * mix s ^ 2 * (1+z)^9 ≤ D^6) :
    57/5 * (s^(10/3 : ℝ) - s^2/5) + 19*s^3*z ≤ s^(5/2 : ℝ)*D := by
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [Real.zero_rpow (by norm_num : (10/3 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (5/2 : ℝ) ≠ 0)]
    norm_num
  let x := s ^ ((3 : ℕ)⁻¹ : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos h _
  have hx3 : x^3 = s := Real.rpow_inv_natCast_pow hs (by decide : (3 : ℕ) ≠ 0)
  have hp : s^(10/3 : ℝ) = x^10 := by
    unfold x
    rw [← Real.rpow_mul_natCast hs]
    norm_num
  let y := x⁻¹
  have hy : 0 < y := by unfold y; positivity
  have hxy : x*y = 1 := mul_inv_cancel₀ hx.ne'
  have hm : mix s = x^10 * W y := by
    unfold mix W y
    rw [hp, ← hx3]
    field_simp
  have he : 57/5 * (s^(10/3 : ℝ) - s^2/5) + 19*s^3*z =
      57/5 * x^10 * (U y + V y*z) := by
    unfold U V y
    rw [hp, ← hx3]
    field_simp; ring
  rw [he]
  rcases le_total (U y + V y*z) 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow (s^(5/2 : ℝ)), sixth hs]
  calc
    _ = ((57/5 : ℝ)^6 * x^65) * (y^5*(U y+V y*z)^6) := by
      calc
        _ = (57/5 * x^10 * (U y+V y*z))^6 * (x*y)^5 := by rw [hxy]; ring
        _ = _ := by ring
    _ ≤ ((57/5 : ℝ)^6 * x^65) * ((9/10 : ℝ)^6 * W y ^ 2 * (1+z)^9) :=
      mul_le_mul_of_nonneg_left (ratioBound hy.le hz hn) (by positivity)
    _ = s^15 * ((57/5 * (9/10) : ℝ)^6 * mix s ^ 2 * (1+z)^9) := by
      rw [hm, ← hx3]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/- Polynomial targets. -/
private def w₁ (t : ℝ) := (1-t^2)^2
private def w₂ (t : ℝ) := (1-t^2)^2 * (1-t^2/2-t^4/8-3*t^6/8)
private def w₃ (t : ℝ) := (1-t^2)^3
private def weights : Fin 3 → ℝ → ℝ := ![w₁, w₂, w₃]
private def box := Icc (-(9/10 : ℝ)) (9/10)
private def mass := ∏ i, ∫ t in (-(9/10 : ℝ))..(9/10), weights i t

private lemma radius {t : ℝ} (ht : t ∈ box) : 0 < 1-t^2 := by
  have h := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)
  linarith only [h]

private lemma middleWeight {t : ℝ} (ht : t ∈ box) :
    0 < w₂ t ∧ w₂ t ^ 2 ≤ (1-t^2)^5 := by
  have hr := radius ht
  have h : 0 ≤ t^2*(1-t^2)*(4+3*t^2) := by positivity
  have he : 0 < 1-t^2/2-t^4/8-3*t^6/8 := by linarith only [h, hr]
  constructor
  · unfold w₂
    positivity
  · apply sub_nonneg.mp
    rw [show (1-t^2)^5 - w₂ t ^ 2 =
      t^6*(1-t^2)^5*(40+15*t^2+9*t^4)/64 by unfold w₂; ring]
    positivity

private lemma weightsPos (i : Fin 3) (t : ℝ) (ht : t ∈ box) : 0 < weights i t := by
  fin_cases i
  · exact pow_pos (radius ht) 2
  · exact (middleWeight ht).1
  · exact pow_pos (radius ht) 3

private lemma firstMass :
    (∫ t in (-(9/10 : ℝ))..(9/10), w₁ t) = 266049/250000 := by
  rw [show w₁ = fun t : ℝ => 1 + (-2)*t^2 + t^4 by funext t; unfold w₁; ring]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  norm_num

private lemma secondMass :
    (∫ t in (-(9/10 : ℝ))..(9/10), w₂ t) = 30025982556711/30800000000000 := by
  rw [show w₂ = fun t : ℝ => 1 + (-5/2)*t^2 + (15/8)*t^4 + (-5/8)*t^6 +
    (5/8)*t^8 + (-3/8)*t^10 by funext t; unfold w₂; ring]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  norm_num

private lemma thirdMass :
    (∫ t in (-(9/10 : ℝ))..(9/10), w₃ t) = 31987611/35000000 := by
  rw [show w₃ = fun t : ℝ => 1 + (-3)*t^2 + 3*t^4 + (-1)*t^6 by funext t; unfold w₃; ring]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  norm_num

private lemma massBound : (948/1000 : ℝ) < mass := by
  unfold mass
  rw [Fin.prod_univ_three]
  change (948/1000 : ℝ) < (∫ t in (-(9/10 : ℝ))..(9/10), w₁ t) *
    (∫ t in (-(9/10 : ℝ))..(9/10), w₂ t) * (∫ t in (-(9/10 : ℝ))..(9/10), w₃ t)
  rw [firstMass, secondMass, thirdMass]
  norm_num

private lemma jacobian {a b c P z r : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box)
    (hz : 0 ≤ z) (he : (1+z)*((1-a^2)*(1-b^2)*(1-c^2)) = 1)
    (hj : P^2 * (w₁ a * w₂ b * w₃ c)^2 * ((1-a^2)^5*(1-b^2)^4*(1-c^2)^3) = r^2) :
    r^2*(1+z)^9 ≤ P^2 := by
  have h₁ := radius ha
  have h₂ := radius hb
  have h₃ := radius hc
  rw [← hj, mul_pow (w₁ a * w₂ b), mul_pow (w₁ a)]
  calc
    _ ≤ P^2 * (w₁ a ^ 2 * (1-b^2)^5 * w₃ c ^ 2) *
        ((1-a^2)^5*(1-b^2)^4*(1-c^2)^3) * (1+z)^9 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (middleWeight hb).2 (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)) (by positivity)) (by positivity)
    _ = P^2 * ((1+z)*((1-a^2)*(1-b^2)*(1-c^2)))^9 := by
      unfold w₁ w₃
      generalize 1-a^2 = A
      generalize 1-b^2 = B
      generalize 1-c^2 = C
      generalize 1+z = Z
      ring
    _ = _ := by rw [he]; ring

private lemma amgm (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  have h : 0 ≤ (a+b+c)*((a-b)^2+(a-c)^2+(b-c)^2) +
      6*(a*(b-c)^2+b*(a-c)^2+c*(a-b)^2) := by positivity
  linarith only [h]

private lemma divergence {s z q a b c : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hj : (mass * (mix s / q^3))^2 * (1+z)^9 ≤ (a*b*c)^2) :
    57/5 * (s^(10/3 : ℝ) - s^2/5) + 19*s^3*z ≤
      s^(5/2 : ℝ) * (697/200*q*(a+b+c)) := by
  apply scalar hs hz (by positivity)
  have hk : (57/5 * (9/10) : ℝ)^6 ≤ (697/200 : ℝ)^6*27^2*mass^2 := by
    calc
      _ ≤ (697/200 : ℝ)^6*27^2*(948/1000 : ℝ)^2 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) massBound.le 2) (by positivity)
  calc
    _ ≤ (697/200 : ℝ)^6*27^2*mass^2 * mix s ^ 2 * (1+z)^9 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (by positivity)
    _ = (697/200*q)^6 * (27^2 * ((mass * (mix s / q^3))^2 * (1+z)^9)) := by
      field_simp
    _ ≤ (697/200*q)^6 * (27^2 * (a*b*c)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity)
    _ = (697/200*q)^6 * (27*(a*b*c))^2 := by ring
    _ ≤ (697/200*q)^6 * ((a+b+c)^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (amgm a b c ha hb hc) 2)
        (by positivity)
    _ = _ := by ring

private def grad (f : E3 → ℂ) (i : Fin 3) (x : E3) :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
private def energy (f : E3 → ℂ) := ∑ i, ∫ x, ‖grad f i x‖^2
private def moment (f : E3 → ℂ) := ∫ x, ‖f x‖^(10/3 : ℝ)
private def flux (q : ℝ) (f : E3 → ℂ) (Y d : E3 → ℝ) (x : E3) :=
  697/200*q*(‖f x‖^(5/2 : ℝ)*d x) - 19*(Y x ^ 2 * ‖f x‖^3)

private lemma chain {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin 3) (x : E3) :
    |fderiv ℝ (fun y => ‖f y‖^(5/2 : ℝ)) x (EuclideanSpace.single i 1)| ≤
      5/2 * ‖f x‖^(3/2 : ℝ) * ‖grad f i x‖ := by
  rw [(hf.differentiable one_ne_zero).fderiv_norm_rpow (by norm_num : (1:ℝ) < 5/2),
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (5/2 : ℝ)*‖f x‖^((5/2 : ℝ)-2))]
  unfold grad
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_assoc (5/2 : ℝ), ← Real.rpow_add_one' (norm_nonneg _) (by norm_num),
    show (5/2 : ℝ)-2+1 = 3/2 by norm_num]

private lemma squareCost {s q y v g : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : |v| ≤ 5/2 * s^(3/2 : ℝ) * g) :
    697/200*q*(-y*v) - 19*(y^2*s^3) ≤ q^2*g^2 := by
  have he : (s^(3/2 : ℝ))^2 = s^3 := by
    rw [← Real.rpow_mul_natCast hs, show (3/2 : ℝ)*(2 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have h' : -y*v ≤ abs y * (5/2*s^(3/2 : ℝ)*g) := by
    have h1 : -y*v ≤ abs ((-y)*v) := le_abs_self _
    have h2 : abs ((-y)*v) = abs y * abs v := by rw [abs_mul, abs_neg]
    have hv : abs v ≤ 5/2*s^(3/2 : ℝ)*g := h
    calc
      -y*v ≤ abs y * abs v := by rw [← h2]; exact h1
      _ ≤ abs y * (5/2*s^(3/2 : ℝ)*g) := mul_le_mul_of_nonneg_left hv (abs_nonneg y)
  have H := sq_nonneg (q*g - (5/4)*(697/200)*abs y*s^(3/2 : ℝ))
  rw [sub_sq, mul_pow ((5/4)*(697/200)*abs y), he,
    mul_pow ((5/4 : ℝ)*(697/200)), sq_abs] at H
  linarith only [H, mul_le_mul_of_nonneg_left h' (show 0 ≤ 697/200*q by positivity),
    mul_nonneg (sq_nonneg y) (pow_nonneg hs 3)]

private lemma oneDirection (ibp : H2) {f : E3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {q : ℝ} (hq : 0 < q)
    (i : Fin 3) (Y d : E3 → ℝ) (hY : Measurable Y) (hd : Measurable d)
    (hb : ∃ B : ℝ, ∀ x, |Y x| ≤ B) (hn : ∀ x, 0 ≤ d x)
    (hl : ∀ x, Continuous (fun s : ℝ => d (x + s • EuclideanSpace.single i 1)) ∧
      HasDerivAt (fun s : ℝ => Y (x + s • EuclideanSpace.single i 1)) (d x) 0) :
    Integrable (flux q f Y d) ∧ (∫ x, flux q f Y d x) ≤ q^2 * ∫ x, ‖grad f i x‖^2 := by
  let φ := fun x => ‖f x‖^(5/2 : ℝ)
  obtain ⟨hi, hi', he⟩ := ibp i Y d hY hd hb hn hl φ (hf.norm_rpow (by norm_num))
    (hc.norm.rpow_const (by norm_num)) (fun x => by unfold φ; positivity)
  obtain ⟨B, hB⟩ := hb
  have h₃ : Integrable (fun x => ‖f x‖^3) := by
    have hcont : Continuous (fun x => ‖f x‖ ^ 3) := hf.continuous.norm.pow 3
    have hcs : HasCompactSupport (fun x => ‖f x‖ ^ 3) :=
      hc.norm.mono (f' := fun x => ‖f x‖ ^ 3) fun x hx => by
        intro h
        have h0 : ‖f x‖ = 0 := h
        exact hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hw : Integrable (fun x => Y x ^ 2 * ‖f x‖^3) := by
    refine h₃.bdd_mul (c := B^2) (hY.pow_const (2 : ℕ)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) _
  have hg : Integrable (fun x => ‖grad f i x‖^2) := by
    have cg : Continuous (grad f i) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have sg : HasCompactSupport (grad f i) := hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
    have hcont : Continuous (fun x => ‖grad f i x‖ ^ 2) := cg.norm.pow 2
    have hcs : HasCompactSupport (fun x => ‖grad f i x‖ ^ 2) :=
      sg.norm.mono (f' := fun x => ‖grad f i x‖ ^ 2) fun x hx => by
        intro h
        have h0 : ‖grad f i x‖ = 0 := h
        exact hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  refine ⟨(hi.const_mul (697/200*q)).sub (hw.const_mul 19), ?_⟩
  unfold flux
  rw [integral_sub (hi.const_mul _) (hw.const_mul _), integral_const_mul, he,
    ← integral_const_mul, ← integral_sub (hi'.const_mul _) (hw.const_mul _),
    ← integral_const_mul]
  exact integral_mono ((hi'.const_mul (697/200*q)).sub (hw.const_mul 19)) (hg.const_mul (q^2))
    (fun x => squareCost (norm_nonneg _) hq.le (chain hf i x))

private lemma intMoment {f : E3 → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖^(10/3 : ℝ)) :=
  ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 10/3)).comp hf.norm
    ).integrable_of_hasCompactSupport (hc.norm.rpow_const (by norm_num))

private lemma intSquare {f : E3 → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖^2) := by
  have hcont : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hcs : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    hc.norm.mono (f' := fun x => ‖f x‖ ^ 2) fun x hx => by
      intro h
      have h0 : ‖f x‖ = 0 := h
      exact hx (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma density {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {q : ℝ} (hq : 0 < q) (hn : (∫ x, ‖f x‖^2) = q^3) (hp : moment f = q^3) :
    let ρ := fun x => mix ‖f x‖ / q^3
    Continuous ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 := by
  have hi := intMoment hf.continuous hc
  have hj := intSquare hf.continuous hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have cf := hf.continuous
    unfold mix
    fun_prop (disch := norm_num)
  · exact hc.norm.comp_left (g := fun s => mix s / q^3) (by
      unfold mix
      rw [Real.zero_rpow (by norm_num : (10/3 : ℝ) ≠ 0)]
      norm_num)
  · intro x
    unfold mix
    positivity
  · unfold mix
    unfold moment at hp
    rw [integral_div, integral_div, integral_add (hi.const_mul _) (hj.const_mul _),
      integral_const_mul, integral_const_mul, hp, hn]
    field_simp; ring

private lemma balanced (tr : H1) (ibp : H2) {f : E3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {q : ℝ} (hq : 0 < q)
    (hn : (∫ x, ‖f x‖^2) = q^3) (hp : moment f = q^3) :
    228/25 * q^3 ≤ q^2 * energy f := by
  let ρ := fun x => mix ‖f x‖ / q^3
  obtain ⟨hr, hs, hnon, hmass⟩ := density hf hc hq hn hp
  have cw : ∀ i, Continuous (weights i) := by
    intro i
    fin_cases i
    · change Continuous w₁
      unfold w₁
      fun_prop
    · change Continuous w₂
      unfold w₂
      fun_prop
    · change Continuous w₃
      unfold w₃
      fun_prop
  obtain ⟨Y, d, hd, hj⟩ := tr ρ hr hs hnon hmass weights cw weightsPos
  let F := fun i => flux q f (Y i) (d i)
  have hi : ∀ i, Integrable (F i) ∧ (∫ x, F i x) ≤ q^2 * ∫ x, ‖grad f i x‖^2 := by
    intro i
    obtain ⟨hy, hm, hb, hn', hl⟩ := hd i
    exact oneDirection ibp hf hc hq i _ _ hy hm hb hn' hl
  have point : ∀ x, 57/5 * (‖f x‖^(10/3 : ℝ) - ‖f x‖^2/5) ≤ ∑ i, F i x := by
    intro x
    let z := ∑ i, Y i x ^ 2
    have hz : 0 ≤ z := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hJ : (mass * (mix ‖f x‖ / q^3))^2 * (1+z)^9 ≤
        (d 0 x * d 1 x * d 2 x)^2 := by
      rcases (hnon x).eq_or_lt with h | h
      · change (mass * ρ x)^2 * (1+z)^9 ≤ _
        change 0 = ρ x at h
        rw [← h]
        simp
        positivity
      obtain ⟨a, b, c, ha, hb, hc', he, hj'⟩ := hj x h
      exact jacobian ha hb hc' hz he hj'
    have H := divergence (norm_nonneg _) hz hq ((hd 0).2.2.2.1 x)
      ((hd 1).2.2.2.1 x) ((hd 2).2.2.2.1 x) hJ
    unfold z at H
    rw [Fin.sum_univ_three] at H ⊢
    dsimp [F, flux]
    linarith only [H]
  have hi₁ := intMoment hf.continuous hc
  have hi₂ := intSquare hf.continuous hc
  have H := integral_mono ((hi₁.sub (hi₂.div_const 5)).const_mul (57/5))
    (integrable_finsetSum Finset.univ (f := F) fun i _ => (hi i).1) point
  change (∫ x, 57/5 * (‖f x‖^(10/3 : ℝ) - ‖f x‖^2/5)) ≤
    ∫ x, ∑ i, F i x at H
  unfold moment at hp
  rw [integral_const_mul, integral_sub hi₁ (hi₂.div_const _), integral_div, hp, hn,
    integral_finsetSum _ (fun i _ => (hi i).1)] at H
  calc
    _ = 57/5 * (q^3 - q^3/5) := by ring
    _ ≤ _ := H.trans (by
      unfold energy
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hi i).2)

private lemma scaledEnergy {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) {a : ℝ} (ha : 0 < a) :
    energy ((a^3) • f) = a^6 * energy f := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  unfold grad
  dsimp only
  rw [fderiv_const_smul (hf.differentiable one_ne_zero x), smul_apply,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a^3)]
  ring

private lemma smoothBound (tr : H1) (ibp : H2) {f : E3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hn : (∫ x, ‖f x‖^2) = 1) :
    228/25 * moment f ≤ energy f := by
  rcases le_or_gt (moment f) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans
      (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
  let a := (moment f)⁻¹ ^ ((4 : ℕ)⁻¹ : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (inv_pos.mpr h) _
  have he : a^4 * moment f = 1 := by
    unfold a
    rw [Real.rpow_inv_natCast_pow (inv_pos.mpr h).le (by decide : (4 : ℕ) ≠ 0),
      inv_mul_cancel₀ h.ne']
  let g := (a^3) • f
  have hg : ContDiff ℝ 1 g := hf.const_smul (a^3)
  have sg : HasCompactSupport g := hc.comp_left (g := fun z : ℂ => a^3 • z) (smul_zero _)
  have e : ∀ x, ‖g x‖ = a^3 * ‖f x‖ := by
    intro x
    rw [show g x = a^3 • f x by rfl, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a^3)]
  have n : (∫ x, ‖g x‖^2) = (a^2)^3 := by
    simp_rw [e, mul_pow]
    rw [integral_const_mul, hn]
    ring
  have p : moment g = (a^2)^3 := by
    have hpow : (a^3)^(10/3 : ℝ) = a^10 := by
      rw [← Real.rpow_natCast_mul ha.le,
        show ((3 : ℕ) : ℝ)*(10/3 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]
    unfold moment
    simp_rw [e, Real.mul_rpow (by positivity : 0 ≤ a^3) (norm_nonneg _), hpow]
    rw [integral_const_mul]
    change a^10 * moment f = _
    calc
      _ = a^6 * (a^4 * moment f) := by ring
      _ = _ := by rw [he]; ring
  have H := balanced tr ibp hg sg (by positivity : 0 < a^2) n p
  unfold g at H
  rw [scaledEnergy hf ha] at H
  apply le_of_mul_le_mul_left _ (show 0 < a^10 by positivity)
  calc
    _ = 228/25 * (a^2)^3 * (a^4 * moment f) := by ring
    _ = 228/25 * (a^2)^3 := by rw [he, mul_one]
    _ ≤ _ := H.trans_eq (by ring)

/- Fatou controls finiteness as well as the value of the limiting moment. -/
private lemma passLimit {u : E3 → ℝ} {v : ℕ → E3 → ℝ} {T : ℕ → ℝ} {t : ℝ}
    (hu : AEMeasurable u volume) (hn : ∀ x, 0 ≤ u x)
    (hv : ∀ n, Integrable (v n)) (hp : ∀ n x, 0 ≤ v n x)
    (hl : ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (ht : Tendsto T atTop (𝓝 t)) (ht₀ : 0 ≤ t)
    (hb : ∀ n, 228/25 * (∫ x, v n x) ≤ T n) :
    Integrable u ∧ 228/25 * (∫ x, u x) ≤ t := by
  let V := fun n x => ENNReal.ofReal (v n x)
  have he : (∫⁻ x, ENNReal.ofReal (u x)) ≤ ENNReal.ofReal (t / (228/25)) := by
    calc
      _ = ∫⁻ x, liminf (fun n => V n x) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hl] with x hx
        exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, V n x) atTop :=
        lintegral_liminf_le' (f := V) (fun n => (hv n).1.aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (T n / (228/25))) atTop := by
        refine liminf_le_liminf (.of_forall fun n => ?_)
        unfold V
        rw [← ofReal_integral_eq_lintegral_ofReal (hv n) (.of_forall (hp n))]
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 228/25), mul_comm]
        exact hb n
      _ = _ := (ENNReal.tendsto_ofReal (ht.div_const (228/25))).liminf_eq
  have hi : Integrable u := ⟨hu.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),
    ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ t / (228/25)),
    le_div_iff₀ (by norm_num : (0:ℝ) < 228/25),
    mul_comm] at he
  exact ⟨hi, he⟩

private lemma weakBound (tr : H1) (ibp : H2) (approx : H3)
    {f : E3 → ℂ} (hf : MemLp f 2) (hn : (∫ x, ‖f x‖^2) = 1)
    {g : Fin 3 → E3 → ℂ} (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad f g) :
    Integrable (fun x => ‖f x‖^(10/3 : ℝ)) ∧
      228/25 * moment f ≤ ∑ i, ∫ x, ‖g i x‖^2 := by
  obtain ⟨F, hF, hl, ht⟩ := approx f g hf hg hw hn
  refine passLimit (v := fun n x => ‖F n x‖^(10/3 : ℝ)) (T := fun n => energy (F n))
    (hf.1.norm.aemeasurable.pow_const _) (fun x => by positivity)
    (fun n => intMoment (hF n).1.continuous (hF n).2.1) (fun n x => by positivity)
    ?_ ht (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => smoothBound tr ibp (hF n).1 (hF n).2.1 (hF n).2.2)
  filter_upwards [hl] with x hx
  exact hx.norm.rpow_const (Or.inr (by norm_num))

private lemma unitMass {f : E3 → ℂ} (hn : inner2 f f = 1) : (∫ x, ‖f x‖^2) = 1 := by
  have he : ∀ x, star (f x) * f x = ((‖f x‖^2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  unfold inner2 at hn
  simp_rw [he] at hn
  rw [integral_complex_ofReal] at hn
  exact_mod_cast hn

private lemma kinetic (tr : H1) (ibp : H2) (approx : H3)
    {f : E3 → ℂ} (hf : MemLp f 2)
    (hex : ∃ g : Fin 3 → E3 → ℂ, (∀ i, MemLp (g i) 2) ∧ IsWeakGrad f g)
    (hn : inner2 f f = 1) :
    Integrable (fun x => ‖f x‖^(10/3 : ℝ)) ∧ 228/25 * moment f ≤ dirichlet f := by
  obtain ⟨g, hg, hw⟩ := hex
  have hm := unitMass hn
  refine ⟨(weakBound tr ibp approx hf hm hg hw).1, ?_⟩
  unfold dirichlet
  apply le_csInf
  · exact ⟨_, g, hg, hw, rfl⟩
  · rintro e ⟨k, hk, hgrad, rfl⟩
    exact (weakBound tr ibp approx hf hm hk hgrad).2

/- Compare constants by cubing, avoiding numerical evaluation of real powers. -/
private lemma coefficient :
    let d := 6 * Real.pi^2
    3*d^(5/3 : ℝ) ≤ 5*d*(228/25) := by
  let d := 6 * Real.pi^2
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 6*(1571/500 : ℝ)^2 := by
    have h : Real.pi ≤ 1571/500 := by linarith only [Real.pi_lt_d4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le h 2) (by norm_num)
  have hk : 27*d^2 ≤ 5^3*(228/25 : ℝ)^3 := by
    calc
      _ ≤ 27*(6*(1571/500 : ℝ)^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 2) (by norm_num)
      _ ≤ _ := by norm_num
  change 3*d^(5/3 : ℝ) ≤ 5*d*(228/25)
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le,
    show (5/3 : ℝ)*(3 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  convert mul_le_mul_of_nonneg_right hk (pow_nonneg hd.le 3) using 1 <;> ring

private lemma cell {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) {E : Set E3}
    (hfin : volume E ≠ ∞) {f : E3 → ℂ} (hf : MemLp f 2)
    (hi : Integrable (fun x => ‖f x‖^(10/3 : ℝ)))
    (hcal : volume.real E * b^3 = d * (∫ x in E, ‖f x‖^2)) :
    volume.real E * b^5 ≤ d^(5/3 : ℝ) * (∫ x in E, ‖f x‖^(10/3 : ℝ)) := by
  by_cases h0 : volume E = 0
  · rw [(measureReal_eq_zero_iff hfin).mpr h0, zero_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hw : 0 < volume.real E :=
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff hfin).mpr h0).symm
  let u := fun x => d * ‖f x‖^2
  let p := fun t : ℝ => t^(5/3 : ℝ)
  have he : p ∘ u = fun x => d^(5/3 : ℝ) * ‖f x‖^(10/3 : ℝ) := by
    funext x
    change (d * ‖f x‖^2)^(5/3 : ℝ) = _
    rw [Real.mul_rpow hd.le (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ)*(5/3 : ℝ) = 10/3 by norm_num]
  have hu : Integrable u := hf.norm.integrable_sq.const_mul d
  have hp : Integrable (p ∘ u) := by rw [he]; exact hi.const_mul _
  have hc : ContinuousOn p (Ici 0) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 5/3)).continuousOn
  have H := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 5/3)).map_set_average_le
    hc isClosed_Ici h0 hfin (.of_forall fun x => show 0 ≤ u x by unfold u; positivity)
    hu.integrableOn hp.integrableOn
  change p (⨍ x in E, u x) ≤ ⨍ x in E, (p ∘ u) x at H
  have hav : (⨍ x in E, u x) = b^3 := by
    unfold u
    rw [setAverage_eq, smul_eq_mul, integral_const_mul, ← hcal, inv_mul_cancel_left₀ hw.ne']
  have hpow : p (b^3) = b^5 := by
    unfold p
    rw [← Real.rpow_natCast_mul hb, show ((3 : ℕ) : ℝ)*(5/3 : ℝ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [hav, hpow, he, setAverage_eq, smul_eq_mul, integral_const_mul] at H
  exact (mul_le_mul_of_nonneg_left H hw.le).trans_eq (mul_inv_cancel_left₀ hw.ne' _)

private lemma cells {d : ℝ} (hd : 0 < d) {f : E3 → ℂ} (hf : MemLp f 2)
    (hi : Integrable (fun x => ‖f x‖^(10/3 : ℝ)))
    (J : Finset ℝ) (E : ℝ → Set E3) (hm : ∀ k ∈ J, MeasurableSet (E k))
    (hfin : ∀ k ∈ J, volume (E k) ≠ ∞) (hsep : (↑J : Set ℝ).PairwiseDisjoint E)
    (b : ℝ → ℝ) (hb : ∀ k ∈ J, 0 ≤ b k)
    (hcal : ∀ k ∈ J, volume.real (E k)*b k^3 = d*(∫ x in E k, ‖f x‖^2)) :
    (∑ k ∈ J, volume.real (E k)*b k^5) ≤ d^(5/3 : ℝ) * moment f := by
  calc
    _ ≤ ∑ k ∈ J, d^(5/3 : ℝ) * (∫ x in E k, ‖f x‖^(10/3 : ℝ)) :=
      Finset.sum_le_sum fun k hk => cell hd (hb k hk) (hfin k hk) hf hi (hcal k hk)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← integral_biUnion_finset J hm hsep (fun _ _ => hi.integrableOn)]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi (.of_forall fun x => by positivity)) (by positivity)

end

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1.H1 := by
  intro tr ibp approx f hf hex hn J E hm hfin hsep b hb hcal
  have hd : 0 < 6*Real.pi^2 := by positivity
  obtain ⟨hi, hk⟩ := kinetic tr ibp approx hf hex hn
  have hmom : 0 ≤ moment f := integral_nonneg fun _ => by positivity
  calc
    _ ≤ 3 * ((6*Real.pi^2)^(5/3 : ℝ) * moment f) :=
      mul_le_mul_of_nonneg_left (cells hd hf hi J E hm hfin hsep b hb hcal) (by norm_num)
    _ = 3 * (6*Real.pi^2)^(5/3 : ℝ) * moment f := by ring
    _ ≤ 5*(6*Real.pi^2)*(228/25) * moment f := mul_le_mul_of_nonneg_right coefficient hmom
    _ = 5*(6*Real.pi^2)*(228/25 * moment f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

end OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1

-- corrects: mo-489749
import Mathlib

/-! # Quaternionic Kähler structure and fundamental forms on the quaternionic unit ball
Source: https://mathoverflow.net/questions/489749

This corrects `mo-489749`, which only negated the sign typo in the displayed tensor
at `q = 0` without addressing the intended quaternionic hyperbolic metric or its
fundamental forms. The question (score 3, 0 answers, 5 comments) asks whether the
coordinate tensors `J_1, J_2, J_3` are multiplication by `i, j, k` and asks for the
expression of the fundamental forms `ω_q(u, v) = g_q(J u, v)` on the open unit ball
`𝔹_n = {q ∈ ℍ^n : ∑ |q_j|^2 < 1}`. Comments note the missing square in the metric
factor, the non-commutativity issue in the second sum, the pure-imaginary combination
of the three 2-forms, and identify the geometry as the quaternion-Kähler Wolf space
`Sp(n, 1) / (Sp(n) Sp(1))`.

Conventions:
- `ℍ := Quaternion ℝ` with `star` as quaternionic conjugation and `Quaternion.normSq`.
- Right `ℍ`-Hermitian form `hInner u v = ∑ j, star (u j) * v j`, matching the right
  multiplication action of `i, j, -k` that reproduces the coordinate formulas for
  `J_1, J_2, J_3` verbatim.
- Corrected Wolf-space Hermitian tensor (with the positive squared factor
  `4 / (1 - |q|^2)^2` and properly ordered product `hInner u q * hInner q v`):
  `hMetric q u v = (4 / (1 - |q|^2)^2) • ((1 - |q|^2) • hInner u v + hInner u q * hInner q v)`.
- Riemannian metric `g q u v = (hMetric q u v).re`, fundamental 2-forms
  `omega_ν q u v = g q (quatJ_ν u) v`, pure-imaginary 2-form
  `omegaQ q u v = ⟨0, omega1 q u v, omega2 q u v, -omega3 q u v⟩` (the third sign
  reflects `J_3(u) = u * (-k)`, giving `J_1 J_2 = J_3`), and Kraines 4-form
  `kraines = ∑_ν (omega_ν ∧ omega_ν) / 2` evaluated via `wedge2`.
- `extDeriv2` and `extDeriv4` are the standard Cartan exterior derivatives on constant
  vector fields in the ambient real vector space `Fin n → ℍ` via `fderiv ℝ`.
- `IsSpN1 L` encodes right-`ℍ`-linear `ℝ`-linear maps preserving the signature-`(n, 1)`
  Hermitian form `hFormN1`, acting on `𝔹_n` by the Möbius map `mobius L`.
- Not stated: Levi-Civita connection parallelism of the quaternionic subbundle or
  curvature bounds.

Credit: @yhay81
-/
namespace OMA.S_mo_489749_c2

open scoped Quaternion

/-- Squared Euclidean norm on `Fin n → ℍ`. -/
def radiusSq {n : ℕ} (q : Fin n → ℍ) : ℝ :=
  ∑ j, Quaternion.normSq (q j)

/-- The open unit ball `𝔹_n` in `ℍ^n`. -/
def inBall {n : ℕ} (q : Fin n → ℍ) : Prop :=
  radiusSq q < 1

/-- Standard right-`ℍ`-Hermitian inner product `∑ j, star (u j) * v j`. -/
noncomputable def hInner {n : ℕ} (u v : Fin n → ℍ) : ℍ :=
  ∑ j, star (u j) * v j

/-- Signature-`(n, 1)` right-`ℍ`-Hermitian form on `ℍ^n × ℍ`. -/
noncomputable def hFormN1 {n : ℕ} (U V : (Fin n → ℍ) × ℍ) : ℍ :=
  hInner U.1 V.1 - star U.2 * V.2

/-- Coordinate almost-complex structure `J_1` from MO 489749. -/
def quatJ1 {n : ℕ} (u : Fin n → ℍ) : Fin n → ℍ :=
  fun j => ⟨-(u j).imI, (u j).re, (u j).imK, -(u j).imJ⟩

/-- Coordinate almost-complex structure `J_2` from MO 489749. -/
def quatJ2 {n : ℕ} (u : Fin n → ℍ) : Fin n → ℍ :=
  fun j => ⟨-(u j).imJ, -(u j).imK, (u j).re, (u j).imI⟩

/-- Coordinate almost-complex structure `J_3` from MO 489749. -/
def quatJ3 {n : ℕ} (u : Fin n → ℍ) : Fin n → ℍ :=
  fun j => ⟨(u j).imK, -(u j).imJ, (u j).imI, -(u j).re⟩

/-- Quaternionic hyperbolic Hermitian tensor on `𝔹_n`. -/
noncomputable def hMetric {n : ℕ} (q u v : Fin n → ℍ) : ℍ :=
  (4 / (1 - radiusSq q) ^ 2) • ((1 - radiusSq q) • hInner u v + hInner u q * hInner q v)

/-- Quaternionic hyperbolic (Wolf-space) Riemannian metric on `𝔹_n`. -/
noncomputable def g {n : ℕ} (q u v : Fin n → ℍ) : ℝ :=
  (hMetric q u v).re

/-- First fundamental 2-form `ω_1(u, v) = g_q(J_1 u, v)`. -/
noncomputable def omega1 {n : ℕ} (q u v : Fin n → ℍ) : ℝ :=
  g q (quatJ1 u) v

/-- Second fundamental 2-form `ω_2(u, v) = g_q(J_2 u, v)`. -/
noncomputable def omega2 {n : ℕ} (q u v : Fin n → ℍ) : ℝ :=
  g q (quatJ2 u) v

/-- Third fundamental 2-form `ω_3(u, v) = g_q(J_3 u, v)`. -/
noncomputable def omega3 {n : ℕ} (q u v : Fin n → ℍ) : ℝ :=
  g q (quatJ3 u) v

/-- Pure-imaginary quaternion-valued 2-form `i ω_1 + j ω_2 - k ω_3`. -/
noncomputable def omegaQ {n : ℕ} (q u v : Fin n → ℍ) : ℍ :=
  ⟨0, omega1 q u v, omega2 q u v, -omega3 q u v⟩

/-- Half the wedge square `(w ∧ w) / 2` evaluated on four tangent vectors. -/
noncomputable def wedge2 {n : ℕ}
    (w : (Fin n → ℍ) → (Fin n → ℍ) → (Fin n → ℍ) → ℝ)
    (q v0 v1 v2 v3 : Fin n → ℍ) : ℝ :=
  w q v0 v1 * w q v2 v3 - w q v0 v2 * w q v1 v3 + w q v0 v3 * w q v1 v2

/-- The Kraines fundamental 4-form `(ω_1 ∧ ω_1 + ω_2 ∧ ω_2 + ω_3 ∧ ω_3) / 2`. -/
noncomputable def kraines {n : ℕ} (q v0 v1 v2 v3 : Fin n → ℍ) : ℝ :=
  wedge2 omega1 q v0 v1 v2 v3 + wedge2 omega2 q v0 v1 v2 v3 + wedge2 omega3 q v0 v1 v2 v3

/-- Exterior derivative of a 2-form on `Fin n → ℍ` evaluated on constant vector fields. -/
noncomputable def extDeriv2 {n : ℕ}
    (w : (Fin n → ℍ) → (Fin n → ℍ) → (Fin n → ℍ) → ℝ)
    (q v0 v1 v2 : Fin n → ℍ) : ℝ :=
  fderiv ℝ (fun p => w p v1 v2) q v0 -
    fderiv ℝ (fun p => w p v0 v2) q v1 +
    fderiv ℝ (fun p => w p v0 v1) q v2

/-- Exterior derivative of a 4-form on `Fin n → ℍ` evaluated on constant vector fields. -/
noncomputable def extDeriv4 {n : ℕ}
    (α : (Fin n → ℍ) → (Fin n → ℍ) → (Fin n → ℍ) → (Fin n → ℍ) → (Fin n → ℍ) → ℝ)
    (q v0 v1 v2 v3 v4 : Fin n → ℍ) : ℝ :=
  fderiv ℝ (fun p => α p v1 v2 v3 v4) q v0 -
    fderiv ℝ (fun p => α p v0 v2 v3 v4) q v1 +
    fderiv ℝ (fun p => α p v0 v1 v3 v4) q v2 -
    fderiv ℝ (fun p => α p v0 v1 v2 v4) q v3 +
    fderiv ℝ (fun p => α p v0 v1 v2 v3) q v4

/-- Right-`ℍ`-linear `ℝ`-linear maps preserving the indefinite form `hFormN1` (`Sp(n, 1)`). -/
def IsSpN1 {n : ℕ} (L : ((Fin n → ℍ) × ℍ) →ₗ[ℝ] ((Fin n → ℍ) × ℍ)) : Prop :=
  (∀ U (a : ℍ), L (fun j => U.1 j * a, U.2 * a) = (fun j => (L U).1 j * a, (L U).2 * a)) ∧
  (∀ U V, hFormN1 (L U) (L V) = hFormN1 U V)

/-- Möbius action of an element of `Sp(n, 1)` on the open quaternionic unit ball. -/
noncomputable def mobius {n : ℕ} (L : ((Fin n → ℍ) × ℍ) →ₗ[ℝ] ((Fin n → ℍ) × ℍ))
    (q : Fin n → ℍ) : Fin n → ℍ :=
  let y := L (q, 1)
  fun j => y.1 j * y.2⁻¹

/-- Complete characterization of the quaternionic structures, corrected Wolf-space metric,
explicit fundamental 2-forms, `Sp(n, 1)`-invariance, non-closedness of the individual
2-forms, and closedness of the Kraines 4-form on `𝔹_n` for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 0 < n →
    (∀ u : Fin n → ℍ,
      quatJ1 u = (fun j => u j * ⟨0, 1, 0, 0⟩) ∧
      quatJ2 u = (fun j => u j * ⟨0, 0, 1, 0⟩) ∧
      quatJ3 u = (fun j => u j * ⟨0, 0, 0, -1⟩) ∧
      quatJ1 (quatJ1 u) = -u ∧ quatJ2 (quatJ2 u) = -u ∧ quatJ3 (quatJ3 u) = -u ∧
      quatJ1 (quatJ2 u) = quatJ3 u ∧ quatJ2 (quatJ1 u) = -quatJ3 u ∧
      quatJ2 (quatJ3 u) = quatJ1 u ∧ quatJ3 (quatJ2 u) = -quatJ1 u ∧
      quatJ3 (quatJ1 u) = quatJ2 u ∧ quatJ1 (quatJ3 u) = -quatJ2 u) ∧
    (∃ u : Fin n → ℍ, quatJ1 u ≠ fun j => ⟨0, 1, 0, 0⟩ * u j) ∧
    (∀ q : Fin n → ℍ, inBall q →
      (∀ u v, g q u v = g q v u) ∧
      (∀ u, u ≠ 0 → 4 / (1 - radiusSq q) * radiusSq u ≤ g q u u ∧ 0 < g q u u) ∧
      (∀ u v, g q (quatJ1 u) (quatJ1 v) = g q u v ∧
        g q (quatJ2 u) (quatJ2 v) = g q u v ∧
        g q (quatJ3 u) (quatJ3 v) = g q u v) ∧
      (∀ u v, omega1 q u v = (hMetric q u v).imI ∧
        omega2 q u v = (hMetric q u v).imJ ∧
        omega3 q u v = -(hMetric q u v).imK ∧
        omegaQ q u v = hMetric q u v - (g q u v : ℍ) ∧
        omega1 q u u = 0 ∧ omega2 q u u = 0 ∧ omega3 q u u = 0 ∧
        omega1 q v u = -omega1 q u v ∧ omega2 q v u = -omega2 q u v ∧
        omega3 q v u = -omega3 q u v ∧
        omega1 q (quatJ1 u) (quatJ1 v) = omega1 q u v ∧
        omega2 q (quatJ2 u) (quatJ2 v) = omega2 q u v ∧
        omega3 q (quatJ3 u) (quatJ3 v) = omega3 q u v) ∧
      (∀ u, u ≠ 0 →
        0 < omega1 q u (quatJ1 u) ∧ 0 < omega2 q u (quatJ2 u) ∧ 0 < omega3 q u (quatJ3 u))) ∧
    (∀ L : ((Fin n → ℍ) × ℍ) →ₗ[ℝ] ((Fin n → ℍ) × ℍ), IsSpN1 L →
      ∀ q : Fin n → ℍ, inBall q →
        inBall (mobius L q) ∧
        (∃ μ : ℍ, Quaternion.normSq μ = 1 ∧
          ∀ u v, hMetric (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
            star μ * hMetric q u v * μ ∧
          omegaQ (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
            star μ * omegaQ q u v * μ) ∧
        (∀ u v, g (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) = g q u v) ∧
        (∀ v0 v1 v2 v3,
          kraines (mobius L q)
            (fderiv ℝ (mobius L) q v0) (fderiv ℝ (mobius L) q v1)
            (fderiv ℝ (mobius L) q v2) (fderiv ℝ (mobius L) q v3) =
          kraines q v0 v1 v2 v3)) ∧
    (∃ q v0 v1 v2 : Fin n → ℍ, inBall q ∧ extDeriv2 omega1 q v0 v1 v2 ≠ 0) ∧
    (∃ q v0 v1 v2 : Fin n → ℍ, inBall q ∧ extDeriv2 omega2 q v0 v1 v2 ≠ 0) ∧
    (∃ q v0 v1 v2 : Fin n → ℍ, inBall q ∧ extDeriv2 omega3 q v0 v1 v2 ≠ 0) ∧
    (∀ q v0 v1 v2 v3 v4 : Fin n → ℍ, inBall q → extDeriv4 kraines q v0 v1 v2 v3 v4 = 0) := by
  sorry

end OMA.S_mo_489749_c2

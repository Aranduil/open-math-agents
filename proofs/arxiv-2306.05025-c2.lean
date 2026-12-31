import OMAStatements.S_arxiv_2306_05025_c2
import Mathlib

/-!
Proof of Barry's continued fraction for the series `g` of an elliptic curve
(arXiv:2306.05025, Conjecture 4), for points of infinite order, together with the integrality of
`g`, the Somos-4 relation of its Hankel determinants and the formulas for the coordinates.

* `s`, the square root of the quartic `radicand` with constant term 1, is the binomial series
  `(1 + t)^(1/2)` substituted at `t = radicand - 1`. Writing `s = 1 + (D/2) x + x² σ` and
  `σ = C/2 + x τ`, the equation `s² = radicand` becomes a quadratic equation for `σ` and for `τ`.
* For `n ≥ 2` the tail at depth `n` is `(κ + σ) / (β ρ)`, where, for the point `(X, Y) = n P`
  (paper's indexing), `κ = 2 b² X - C/2`, `β = -b² X` and `ρ = -2 - (2 α + D) x` with `α` the
  previous partial numerator. One step of the fraction is then a polynomial identity in `σ`,
  modulo the quadratic equation of `σ`, whose scalar parts are the addition law on the curve
  (for the next `κ`), the curve equation (for `κ² - A`), and two identities in `a, b, c, d`.
* The tail at depth 1 is `-τ / (2 b⁴)` and the one at depth 0 is `1 / (1 - x - x² t₁)`; the final
  equation for `tail 0` follows from `D/2 + G = 2 b⁴` and `C/2 + F = -2 b⁴`.

Properties of `g`:
* Heilermann's formula, proved through the Stieltjes table `st n k` of the fraction (weighted
  Motzkin paths): the coefficients of `x^k t₀ ⋯ t_k` are the column `k` of the table, its rows
  give `s_{i+j} = Σ_k st i k · st j k · β₀ ⋯ β_{k-1}`, so the Hankel matrix is `L D Lᵀ` with `L`
  unitriangular, `h_n = ∏_{k ≤ n} β₀ ⋯ β_{k-1}` and `h*_n = h_n (α₀ + ⋯ + α_n)`.
* With these, the coordinate formulas are the definitions of `α` and `β`, and the Somos-4 relation
  becomes `x(Q+P) x(Q)² x(Q-P) = abd - b²c + d² - b² x(Q)` for `Q = (m+1)P`, which follows from
  the addition law and the curve equation.
* Integrality: from `s² = radicand` and the final equation, `g` satisfies a quadratic equation
  whose coefficients, after division by `4b⁴`, are integers; writing `g = 1 + x v` gives
  `v = c₀ + x Ψ(v)` with `Ψ` an integer polynomial, and the coefficients of `v` are integers by
  induction.

The points `(n+1) P` are read from Mathlib's addition law on `WeierstrassCurve.Affine`: doubling
`(0,0)`, and adding `(0,0)` to a point with nonzero `x`. The `x` coordinate of `(n+1) P` is never
zero for `n ≥ 1`, since `(n+1) P = ±P` would make a smaller multiple zero.
-/

namespace OMA.P_arxiv_2306_05025_c2

open PowerSeries

section
open OMA.S_arxiv_2306_05025_c2

theorem sqrt_exists (R : ℚ⟦X⟧) (h0 : constantCoeff R = 1) :
    ∃ s : ℚ⟦X⟧, constantCoeff s = 1 ∧ s ^ 2 = R := by
  have hc : constantCoeff (R - 1) = 0 := by simp [h0]
  have hS : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hc
  have h1 : (1 : ℚ⟦X⟧).subst (R - 1) = (1 : ℚ⟦X⟧) := by
    have := map_one (substAlgHom (R := ℚ) hS)
    rwa [coe_substAlgHom] at this
  refine ⟨(PowerSeries.binomialSeries ℚ (1/2 : ℚ)).subst (R - 1), ?_, ?_⟩
  · have e : PowerSeries.binomialSeries ℚ (1/2 : ℚ) =
        1 + (PowerSeries.binomialSeries ℚ (1/2 : ℚ) - 1) := by ring
    rw [e, subst_add hS, h1, map_add]
    have := constantCoeff_subst_eq_zero hc (PowerSeries.binomialSeries ℚ (1/2 : ℚ) - 1) (by simp)
    change _ + constantCoeff _ = _
    erw [this]; simp
  · have h2 : (PowerSeries.binomialSeries ℚ (1/2 : ℚ)) ^ 2 = 1 + X := by
      rw [sq, ← PowerSeries.binomialSeries_add]
      norm_num
      have := PowerSeries.binomialSeries_nat (A := ℚ) (R := ℚ) 1
      simpa using this
    rw [← subst_pow hS, h2, subst_add hS, subst_X hS, h1]
    ring

/-- `C' = C - D²/4`. -/
def Cp (a b c d : ℚ) : ℚ := 2 * (a*b*d + a*b - b^2*c + d^2 + 2*d + 1)

theorem quad_eq (a b c d : ℚ) : quadratic a b c d = Cp a b c d + (D a b c d / 2) ^ 2 := by
  unfold quadratic Cp D; ring

theorem X2_ne : (X : ℚ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero

/-- The series `σ = (s - 1 - (D/2) x)/x²` and `τ = (σ - σ(0))/x` with their quadratic equations. -/
theorem series (a b c d : ℚ) : ∃ s σ τ : ℚ⟦X⟧, constantCoeff s = 1 ∧ s ^ 2 = radicand a b c d ∧
    s = 1 + C (D a b c d / 2) * X + X ^ 2 * σ ∧ σ = C (Cp a b c d / 2) + X * τ ∧
    X ^ 2 * σ ^ 2 + (2 + C (D a b c d) * X) * σ -
      (C (Cp a b c d) + C (B a b c d) * X + C (A a b c d) * X ^ 2) = 0 ∧
    X ^ 3 * τ ^ 2 + (2 + C (D a b c d) * X + C (Cp a b c d) * X ^ 2) * τ +
      C (D a b c d * (Cp a b c d / 2) - B a b c d) +
      C ((Cp a b c d / 2) ^ 2 - A a b c d) * X = 0 := by
  set R := radicand a b c d
  have hR0 : constantCoeff R = 1 := by simp [R, radicand]
  have hR1 : coeff 1 R = D a b c d := by
    simp [R, radicand, coeff_X_pow, coeff_X, coeff_C_mul]
  obtain ⟨s, hs0, hs⟩ := sqrt_exists R hR0
  have hs1 : coeff 1 s = D a b c d / 2 := by
    have := congrArg (coeff 1) hs
    rw [hR1, sq, coeff_mul, Finset.Nat.antidiagonal_succ] at this
    simp [hs0] at this
    linarith
  obtain ⟨σ, hσ⟩ : X ^ 2 ∣ s - 1 - C (D a b c d / 2) * X := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [hs0]
    · simp [hs1, coeff_X]
  have hsσ : s = 1 + C (D a b c d / 2) * X + X ^ 2 * σ := by rw [← hσ]; ring
  have eq : C (quadratic a b c d) = C (Cp a b c d) + C (D a b c d / 2) ^ 2 := by
    rw [quad_eq, map_add, map_pow]
  have eD : C (D a b c d) = 2 * C (D a b c d / 2) := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; congr 1; ring
  have hq : X ^ 2 * σ ^ 2 + (2 + C (D a b c d) * X) * σ -
      (C (Cp a b c d) + C (B a b c d) * X + C (A a b c d) * X ^ 2) = 0 := by
    apply mul_left_cancel₀ X2_ne
    rw [mul_zero]
    have := hs
    rw [hsσ] at this
    simp only [R, radicand] at this
    linear_combination this + X ^ 2 * eq + (X ^ 3 * σ + X) * eD
  have h0 : constantCoeff σ = Cp a b c d / 2 := by
    have := congrArg constantCoeff hq
    simp at this
    have h2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
    rw [h2] at this
    linarith
  obtain ⟨τ, hτ⟩ : X ∣ σ - C (Cp a b c d / 2) := by
    rw [X_dvd_iff]; simp [h0]
  have hστ : σ = C (Cp a b c d / 2) + X * τ := by rw [← hτ]; ring
  refine ⟨s, σ, τ, hs0, hs, hsσ, hστ, hq, ?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  rw [mul_zero]
  have e2 : C (Cp a b c d) = 2 * C (Cp a b c d / 2) := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; congr 1; ring
  rw [hστ] at hq
  simp only [map_sub, map_mul, map_pow]
  linear_combination hq + (X ^ 3 * τ + 1) * e2
end

section
open OMA.S_arxiv_2306_05025_c2 WeierstrassCurve.Affine

section B
variable {a b c d : ℤ} {h : (curve a b c d).Δ ≠ 0} {x y : ℕ → ℚ}
  (hco : Coordinates (basePoint a b c d h) x y) (hb : (b : ℚ) ≠ 0)
include hco

theorem pt (n : ℕ) : ∃ hn : (curve a b c d).Nonsingular (x n) (y n),
    (n + 1) • basePoint a b c d h = .some (x n) (y n) hn := hco n

theorem eqn (n : ℕ) : y n ^ 2 + a * x n * y n + b * y n = x n ^ 3 + c * x n ^ 2 + d * x n := by
  obtain ⟨hn, -⟩ := hco n
  have := hn.1
  rw [equation_iff] at this
  simpa [curve] using this

theorem xy0 : x 0 = 0 ∧ y 0 = 0 := by
  obtain ⟨hn, e⟩ := hco 0
  rw [zero_add, one_nsmul, basePoint, Point.some.injEq] at e
  exact ⟨e.1.symm, e.2.symm⟩

include hb in
theorem x_ne (n : ℕ) (hn : 1 ≤ n) : x n ≠ 0 := by
  intro hx
  have he := eqn hco n
  rw [hx] at he
  have hy : y n * (y n + b) = 0 := by linear_combination he
  obtain ⟨hn', e⟩ := hco n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases mul_eq_zero.1 hy with hy | hy
  · -- (m+2) P = P, so (m+1) P = 0
    have e1 : (m + 1 + 1) • basePoint a b c d h = basePoint a b c d h := by
      rw [e, basePoint]; congr 1
    obtain ⟨_, e2⟩ := hco m
    have : (m + 1) • basePoint a b c d h = 0 := by
      have := e1; rw [succ_nsmul] at this
      exact add_eq_right.1 this
    rw [e2] at this; exact Point.some_ne_zero _ this
  · -- (m+2) P = -P, so (m+3) P = 0
    have e1 : (m + 1 + 1) • basePoint a b c d h = -basePoint a b c d h := by
      rw [e, basePoint, Point.neg_some]
      congr 1; simp [curve, negY]; linarith
    obtain ⟨_, e2⟩ := hco (m + 2)
    have : (m + 2 + 1) • basePoint a b c d h = 0 := by
      rw [show m + 2 + 1 = (m + 1 + 1) + 1 by ring, succ_nsmul, e1, neg_add_cancel]
    rw [e2] at this; exact Point.some_ne_zero _ this

include hb in
/-- Doubling of `(0,0)`. -/
theorem double : x 1 = ((d : ℚ) / b) ^ 2 + a * (d / b) - c ∧
    y 1 = -((d : ℚ) / b) * x 1 - a * x 1 - b := by
  obtain ⟨h1, e⟩ := hco 1
  obtain ⟨h0, e0⟩ := hco 0
  rw [show 1 + 1 = 1 + 1 from rfl, succ_nsmul, e0] at e
  have hx0 := (xy0 hco)
  have hne : y 0 ≠ (curve a b c d).negY 0 0 := by
    rw [hx0.2]; simp [curve, negY]; exact_mod_cast hb
  have hne' : (0 : ℚ) ≠ (curve a b c d).negY 0 0 := by
    simp [curve, negY]; exact_mod_cast hb
  rw [basePoint, Point.add_of_Y_ne hne, Point.some.injEq] at e
  rw [hx0.1, hx0.2, slope_of_Y_ne rfl hne'] at e
  have hs : (3 * (0 : ℚ) ^ 2 + 2 * (curve a b c d).a₂ * 0 + (curve a b c d).a₄ -
      (curve a b c d).a₁ * 0) / (0 - (curve a b c d).negY 0 0) = d / b := by
    simp [curve, negY]
  rw [hs] at e
  constructor
  · rw [← e.1]; simp [curve]
  · rw [← e.2, ← e.1]; simp [curve, addY, negY]

include hb in
/-- Adding `(0,0)` to `(n+1)(0,0)`. -/
theorem add_step (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (y n / x n) ^ 2 + a * (y n / x n) - c - x n ∧
    y (n + 1) = -(y n / x n) * x (n + 1) - a * x (n + 1) - b := by
  obtain ⟨h1, e⟩ := hco (n + 1)
  obtain ⟨h0, e0⟩ := hco n
  have hxn := x_ne hco hb n hn
  rw [succ_nsmul, e0, basePoint] at e
  have hne : ¬(x n = 0 ∧ y n = (curve a b c d).negY 0 0) := fun hh => hxn hh.1
  rw [Point.add_some hne, Point.some.injEq, slope_of_X_ne hxn] at e
  simp only [sub_zero] at e
  constructor
  · rw [← e.1]; simp [curve]
  · rw [← e.2, ← e.1]; simp only [addY, negY, negAddY, addX, curve]; field_simp; ring
end B
end

section
open OMA.S_arxiv_2306_05025_c2

/-- The linear factor `-2 - (2α + D) x`. -/
noncomputable def rho (Dv α : ℚ) : ℚ⟦X⟧ := -2 - C (2 * α + Dv) * X

theorem rho_const (Dv α : ℚ) : constantCoeff (rho Dv α) = -2 := by
  simp [rho]; exact map_ofNat _ 2

theorem inv_cancel' (L : ℚ⟦X⟧) (h : constantCoeff L ≠ 0) : L * L⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel L h

theorem lift {u v : ℚ} (h : u = v) : C u = (C v : ℚ⟦X⟧) := by rw [h]

/-- One step of the continued fraction. -/
theorem step (σ : ℚ⟦X⟧) (Av Bv Cv Dv κ κ' α αm β β' : ℚ)
    (hσ : X ^ 2 * σ ^ 2 + (2 + C Dv * X) * σ - (C Cv + C Bv * X + C Av * X ^ 2) = 0)
    (h1 : κ + κ' = α * (2 * α + Dv)) (h2 : κ ^ 2 - Av = β * (2 * αm + Dv) * (2 * α + Dv))
    (h3 : -(κ * Dv + Bv) = 4 * β * (αm + α + Dv)) (h4 : -(2 * κ + Cv) = 4 * β)
    (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    (C κ + σ) * (C β * rho Dv αm)⁻¹ *
      (1 - C α * X - C β' * X ^ 2 * ((C κ' + σ) * (C β' * rho Dv α)⁻¹)) = 1 := by
  set L := C β * rho Dv αm
  set L' := C β' * rho Dv α
  have hL : L * L⁻¹ = 1 := inv_cancel' L (by simp [L, rho_const, hβ])
  have hL' : L' * L'⁻¹ = 1 := inv_cancel' L' (by simp [L', rho_const, hβ'])
  have e1 := lift h1
  have e2 := lift h2
  have e3 := lift h3
  have e4 := lift h4
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at e1 e2 e3 e4
  have core : (C κ + σ) * (L' * (1 - C α * X) - C β' * X ^ 2 * (C κ' + σ)) = L * L' := by
    simp only [L, L', rho, map_add, map_mul, map_ofNat]
    linear_combination C β' * ((-1) * hσ - (σ + C κ) * X ^ 2 * e1 + X ^ 2 * e2 + X * e3 + e4)
  linear_combination (L⁻¹ * L'⁻¹) * core + (L' * L'⁻¹) * hL + hL' -
    (C κ + σ) * L⁻¹ * (1 - C α * X) * hL'
end

section
open OMA.S_arxiv_2306_05025_c2

/-- The constant `2 b² x - C/2` of a tail. -/
def kap (b Cv X : ℚ) : ℚ := 2 * b ^ 2 * X - Cv / 2

theorem S1 (a b c d X Y x' : ℚ) (hX : X ≠ 0) (hx : x' = (Y / X) ^ 2 + a * (Y / X) - c - X) :
    kap b (Cp a b c d) X + kap b (Cp a b c d) x' =
      (b * Y / X - (d + 1)) * (2 * (b * Y / X - (d + 1)) + D a b c d) := by
  subst hx; unfold kap Cp D; field_simp; ring

theorem S2 (a b c d X Y : ℚ) (hX : X ≠ 0)
    (he : Y ^ 2 + a * X * Y + b * Y = X ^ 3 + c * X ^ 2 + d * X) :
    kap b (Cp a b c d) X ^ 2 - A a b c d = (-b ^ 2 * X) *
      (2 * (-b * (Y + a * X + b) / X - (d + 1)) + D a b c d) *
      (2 * (b * Y / X - (d + 1)) + D a b c d) := by
  have h1 : X * (kap b (Cp a b c d) X ^ 2 - A a b c d - (-b ^ 2 * X) *
      (2 * (-b * (Y + a * X + b) / X - (d + 1)) + D a b c d) *
      (2 * (b * Y / X - (d + 1)) + D a b c d)) =
      -4 * b ^ 4 * (Y ^ 2 + a * X * Y + b * Y - (X ^ 3 + c * X ^ 2 + d * X)) := by
    unfold kap Cp D A; field_simp; ring
  rw [he, sub_self, mul_zero] at h1
  linear_combination (mul_eq_zero.1 h1).resolve_left hX

theorem S3 (a b c d X Y : ℚ) (hX : X ≠ 0) :
    -(kap b (Cp a b c d) X * D a b c d + B a b c d) = 4 * (-b ^ 2 * X) *
      ((-b * (Y + a * X + b) / X - (d + 1)) + (b * Y / X - (d + 1)) + D a b c d) := by
  unfold kap Cp D B; field_simp; ring

theorem S4 (b Cv X : ℚ) : -(2 * kap b Cv X + Cv) = 4 * (-b ^ 2 * X) := by
  unfold kap; ring

theorem f1 (a b c d : ℚ) (hb : b ≠ 0) :
    2 * b ^ 2 * ((d / b) ^ 2 + a * (d / b) - c) - Cp a b c d + D a b c d - 2 = 0 := by
  unfold Cp D; field_simp; ring

theorem f2 (a b c d : ℚ) : B a b c d - D a b c d * (Cp a b c d / 2) + 4 * b ^ 4 = 0 := by
  unfold B D Cp; ring

theorem f3 (a b c d : ℚ) :
    A a b c d - (Cp a b c d / 2) ^ 2 + 2 * b ^ 4 * (D a b c d - 2) = 0 := by
  unfold A D Cp; ring

theorem fG (a b c d : ℚ) : D a b c d / 2 + G a b c d = 2 * b ^ 4 := by
  unfold D G; ring

theorem fF (a b c d : ℚ) : Cp a b c d / 2 + F a b c d = -(2 * b ^ 4) := by
  unfold Cp F; ring

/-- Depth one of the fraction. -/
theorem depth1 (σ τ : ℚ⟦X⟧) (Av Bv Cv Dv b x1 : ℚ) (hb : b ≠ 0) (hx1 : x1 ≠ 0)
    (hστ : σ = C (Cv / 2) + X * τ)
    (hτ : X ^ 3 * τ ^ 2 + (2 + C Dv * X + C Cv * X ^ 2) * τ + C (Dv * (Cv / 2) - Bv) +
      C ((Cv / 2) ^ 2 - Av) * X = 0)
    (g1 : 2 * b ^ 2 * x1 - Cv + Dv - 2 = 0) (g2 : Bv - Dv * (Cv / 2) + 4 * b ^ 4 = 0)
    (g3 : Av - (Cv / 2) ^ 2 + 2 * b ^ 4 * (Dv - 2) = 0) :
    (-C (1 / (2 * b ^ 4)) * τ) * (1 - C (-1) * X - C (-b ^ 2 * x1) * X ^ 2 *
      ((C (kap b Cv x1) + σ) * (C (-b ^ 2 * x1) * rho Dv (-1))⁻¹)) = 1 := by
  set L := C (-b ^ 2 * x1) * rho Dv (-1)
  have hL : L * L⁻¹ = 1 := inv_cancel' L (by simp [L, rho_const, hb, hx1])
  have e1 := lift g1
  have e2 := lift g2
  have e3 := lift g3
  have e0 : (1 / (2 * b ^ 4)) * (2 * b ^ 4) = 1 := by field_simp
  have e4 := lift e0
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_div₀, map_one,
    map_zero] at e1 e2 e3 e4 hτ
  subst hστ
  have core : (-C (1 / (2 * b ^ 4)) * τ) * ((1 - C (-1) * X) * L -
      C (-b ^ 2 * x1) * X ^ 2 * (C (kap b Cv x1) + (C (Cv / 2) + X * τ))) = L := by
    simp only [L, rho, kap, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_div₀,
      map_one]
    linear_combination (C b ^ 2 * C x1 * C (1 / (2 * b ^ 4))) *
      (-hτ - τ * X ^ 2 * e1 - e2 - X * e3) - (C b ^ 2 * C x1 * (-2 - (2 * (-1) + C Dv) * X)) * e4
  linear_combination L⁻¹ * core - ((-C (1 / (2 * b ^ 4)) * τ) * (1 - C (-1) * X) - 1) * hL
end

section
open OMA.S_arxiv_2306_05025_c2 WeierstrassCurve.Affine

section E
variable {a b c d : ℤ} {h : (curve a b c d).Δ ≠ 0} {x y : ℕ → ℚ}
  (hco : Coordinates (basePoint a b c d h) x y) (hb : (b : ℚ) ≠ 0)
include hco hb

/-- `αₘ` is the slope term of `-(m+1)P` seen from `P`. -/
theorem alpha_minus (m : ℕ) (hm : 1 ≤ m) :
    alpha (b : ℚ) d x y m = -b * (y m + a * x m + b) / x m - (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases k with _ | k
  · have hx := x_ne hco hb 1 le_rfl
    have hd := (double hco hb).2
    have e : y 1 + a * x 1 + b = -((d : ℚ) / b) * x 1 := by rw [hd]; ring
    show (-1 : ℚ) = _
    rw [show (0 + 1 : ℕ) = 1 from rfl, e]; field_simp; ring
  · have hx := x_ne hco hb (k + 2) (by omega)
    have hd := (add_step hco hb (k + 1) (by omega)).2
    have e : y (k + 2) + a * x (k + 2) + b = -(y (k + 1) / x (k + 1)) * x (k + 2) := by
      rw [hd]; ring
    show (b : ℚ) * y (k + 1) / x (k + 1) - (d + 1) = _
    rw [e]; field_simp
end E

/-- The tails, as a function of their first two members and the rest. -/
noncomputable def tl (t0 t1 : ℚ⟦X⟧) (f : ℕ → ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => t0
  | 1 => t1
  | n + 2 => f n

theorem solves : ∀ (a b c d : ℤ) (h : (curve a b c d).Δ ≠ 0), b ≠ 0 →
    ∀ x y : ℕ → ℚ, Coordinates (basePoint a b c d h) x y →
    ∃ (s : PowerSeries ℚ) (tail : ℕ → PowerSeries ℚ),
      constantCoeff s = 1 ∧ s^2 = radicand a b c d ∧
      IsJacobiFraction b d x y tail ∧
      tail 0 * (s + C (F a b c d) * X^2 + C (G a b c d) * X - 1) =
        C (2 * (b : ℚ)^4) * X := by
  intro a b c d h hb0 x y hco
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  obtain ⟨s, σ, τ, hs0, hs2, hsd, hστ, hσ, hτ⟩ := series (a : ℚ) b c d
  set t1 : ℚ⟦X⟧ := -C (1 / (2 * (b : ℚ) ^ 4)) * τ with ht1
  have hc : constantCoeff (1 - X - X ^ 2 * t1) ≠ 0 := by simp
  refine ⟨s, tl (1 - X - X ^ 2 * t1)⁻¹ t1 (fun n =>
    (C (kap b (Cp a b c d) (x (n + 1))) + σ) *
      (C (beta b x (n + 1)) * rho (D a b c d) (alpha b d x y (n + 1)))⁻¹),
    hs0, hs2, ?_, ?_⟩
  · intro n
    rcases n with _ | _ | n
    · show (1 - X - X ^ 2 * t1)⁻¹ * (1 - C 1 * X - C 1 * X ^ 2 * t1) = 1
      rw [map_one, one_mul, one_mul]
      exact PowerSeries.inv_mul_cancel _ hc
    · have hx1 := x_ne hco hb 1 le_rfl
      have hd := (double hco hb).1
      have g1 : 2 * (b : ℚ) ^ 2 * x 1 - Cp a b c d + D a b c d - 2 = 0 := by
        rw [hd]; exact f1 _ _ _ _ hb
      exact depth1 σ τ _ _ _ _ _ _ hb hx1 hστ hτ g1 (f2 _ _ _ _) (f3 _ _ _ _)
    · have hX := x_ne hco hb (n + 1) (by omega)
      have hX' := x_ne hco hb (n + 2) (by omega)
      have hβ : beta (b : ℚ) x (n + 1) ≠ 0 := by
        show -(b : ℚ) ^ 2 * x (n + 1) ≠ 0; simp [hb, hX]
      have hβ' : beta (b : ℚ) x (n + 2) ≠ 0 := by
        show -(b : ℚ) ^ 2 * x (n + 2) ≠ 0; simp [hb, hX']
      have h1 : kap b (Cp a b c d) (x (n + 1)) + kap b (Cp a b c d) (x (n + 2)) =
          alpha (b : ℚ) d x y (n + 2) * (2 * alpha (b : ℚ) d x y (n + 2) + D a b c d) :=
        S1 _ _ _ _ _ _ _ hX (add_step hco hb (n + 1) (by omega)).1
      have h2 : kap b (Cp a b c d) (x (n + 1)) ^ 2 - A a b c d = beta (b : ℚ) x (n + 1) *
          (2 * alpha (b : ℚ) d x y (n + 1) + D a b c d) *
          (2 * alpha (b : ℚ) d x y (n + 2) + D a b c d) := by
        rw [alpha_minus hco hb (n + 1) (by omega)]
        exact S2 _ _ _ _ _ _ hX (eqn hco (n + 1))
      have h3 : -(kap b (Cp a b c d) (x (n + 1)) * D a b c d + B a b c d) =
          4 * beta (b : ℚ) x (n + 1) *
          (alpha (b : ℚ) d x y (n + 1) + alpha (b : ℚ) d x y (n + 2) + D a b c d) := by
        rw [alpha_minus hco hb (n + 1) (by omega)]
        exact S3 _ _ _ _ _ _ hX
      have h4 : -(2 * kap b (Cp a b c d) (x (n + 1)) + Cp a b c d) =
          4 * beta (b : ℚ) x (n + 1) := S4 _ _ _
      exact step σ _ _ _ _ _ _ _ _ _ _ hσ h1 h2 h3 h4 hβ hβ'
  · have u : s + C (F a b c d) * X ^ 2 + C (G a b c d) * X - 1 =
        C (2 * (b : ℚ) ^ 4) * X * (1 - X - X ^ 2 * t1) := by
      have e1 := lift (fG a b c d)
      have e2 := lift (fF a b c d)
      have e0 : (1 / (2 * (b : ℚ) ^ 4)) * (2 * b ^ 4) = 1 := by field_simp
      have e4 := lift e0
      rw [hsd, hστ, ht1]
      simp only [map_add, map_mul, map_neg, map_one] at e1 e2 e4 ⊢
      linear_combination X * e1 + X ^ 2 * e2 - X ^ 3 * τ * e4
    rw [u]
    show (1 - X - X ^ 2 * t1)⁻¹ * (C (2 * (b : ℚ) ^ 4) * X * (1 - X - X ^ 2 * t1)) = _
    linear_combination (C (2 * (b : ℚ) ^ 4) * X) * PowerSeries.inv_mul_cancel _ hc
end

section
open Finset

section F
variable (al be : ℕ → ℚ)

/-- The Stieltjes table of the fraction: `st n k` counts weighted Motzkin paths from height 0
to height `k` in `n` steps. -/
def st : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else st n (k - 1)) + al k * st n k + be k * st n (k + 1)

/-- The products `β₀ ⋯ βₖ₋₁`. -/
def mu : ℕ → ℚ
  | 0 => 1
  | k + 1 => mu k * be k

theorem st_succ (n k : ℕ) : st al be (n + 1) k =
    (if k = 0 then 0 else st al be n (k - 1)) + al k * st al be n k + be k * st al be n (k + 1) :=
  rfl

theorem st_zero_of_lt : ∀ n k, n < k → st al be n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; simp [st, Nat.pos_iff_ne_zero.1 hk]
  | succ n ih =>
    intro k hk
    rw [st_succ, if_neg (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    ring

theorem st_self : ∀ n, st al be n n = 1 := by
  intro n
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rw [st_succ, if_neg (by omega), Nat.add_sub_cancel, ih, st_zero_of_lt al be n (n + 1) (by omega),
      st_zero_of_lt al be n (n + 1 + 1) (by omega)]
    ring

theorem st_succ_self : ∀ n, st al be (n + 1) n = ∑ k ∈ range (n + 1), al k := by
  intro n
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rw [st_succ, if_neg (by omega), Nat.add_sub_cancel, ih, st_self,
      st_zero_of_lt al be (n + 1) (n + 1 + 1) (by omega)]
    rw [sum_range_succ _ (n + 1)]; ring

/-- Extending a sum by terms that vanish. -/
theorem sum_ext_range (f : ℕ → ℚ) (i : ℕ) (hf : ∀ k, i < k → f k = 0) :
    ∀ K, i + 1 ≤ K → ∑ k ∈ range K, f k = ∑ k ∈ range (i + 1), f k := by
  intro K hK
  obtain ⟨m, rfl⟩ : ∃ m, K = i + 1 + m := ⟨K - (i + 1), by omega⟩
  clear hK
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, sum_range_succ, ih, hf _ (by omega), add_zero]

/-- The moments are the inner products of the rows of the table. -/
theorem moment : ∀ i j, ∑ k ∈ range (i + 1), st al be i k * st al be j k * mu be k =
    st al be (i + j) 0 := by
  intro i
  induction i with
  | zero => intro j; simp [st, mu]
  | succ i ih =>
    intro j
    rw [show i + 1 + j = i + (j + 1) by ring, ← ih (j + 1)]
    rw [← sum_ext_range (fun k => st al be i k * st al be (j + 1) k * mu be k) i
      (fun k hk => by simp [st_zero_of_lt al be i k hk]) (i + 1 + 1) (by omega)]
    set f : ℕ → ℚ := fun k => st al be i k * st al be j (k + 1) * mu be (k + 1)
    set g : ℕ → ℚ := fun k => st al be i (k + 1) * st al be j k * mu be (k + 1)
    have hf : f (i + 1) = 0 := by simp [f, st_zero_of_lt al be i (i + 1) (by omega)]
    have hg : g (i + 1) = 0 := by simp [g, st_zero_of_lt al be i (i + 1 + 1) (by omega)]
    have e1 : ∑ k ∈ range (i + 1 + 1), (if k = 0 then 0 else st al be i (k - 1)) *
        st al be j k * mu be k = ∑ k ∈ range (i + 1), f k := by
      rw [sum_range_succ']; simp [f]
    have e2 : ∑ k ∈ range (i + 1 + 1), be k * st al be i (k + 1) * st al be j k * mu be k =
        ∑ k ∈ range (i + 1 + 1), g k := by
      refine sum_congr rfl fun k _ => ?_; simp only [g, mu]; ring
    have e3 : ∑ k ∈ range (i + 1 + 1), st al be i k *
        (if k = 0 then 0 else st al be j (k - 1)) * mu be k = ∑ k ∈ range (i + 1), g k := by
      rw [sum_range_succ']; simp [g]
    have e4 : ∑ k ∈ range (i + 1 + 1), st al be i k * (be k * st al be j (k + 1)) * mu be k =
        ∑ k ∈ range (i + 1 + 1), f k := by
      refine sum_congr rfl fun k _ => ?_; simp only [f, mu]; ring
    have l1 : ∑ k ∈ range (i + 1 + 1), st al be (i + 1) k * st al be j k * mu be k =
        ∑ k ∈ range (i + 1 + 1), (if k = 0 then 0 else st al be i (k - 1)) * st al be j k * mu be k +
        ∑ k ∈ range (i + 1 + 1), al k * st al be i k * st al be j k * mu be k +
        ∑ k ∈ range (i + 1 + 1), be k * st al be i (k + 1) * st al be j k * mu be k := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; rw [st_succ]; ring
    have l2 : ∑ k ∈ range (i + 1 + 1), st al be i k * st al be (j + 1) k * mu be k =
        ∑ k ∈ range (i + 1 + 1), st al be i k * (if k = 0 then 0 else st al be j (k - 1)) * mu be k +
        ∑ k ∈ range (i + 1 + 1), al k * st al be i k * st al be j k * mu be k +
        ∑ k ∈ range (i + 1 + 1), st al be i k * (be k * st al be j (k + 1)) * mu be k := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; rw [st_succ]; ring
    rw [l1, l2, e1, e2, e3, e4, sum_range_succ g (i + 1), sum_range_succ f (i + 1), hf, hg]
    ring

/-- The series of the fraction has the table's first column as coefficients. -/
theorem coeff_tails (t : ℕ → ℚ⟦X⟧)
    (ht : ∀ n, t n * (1 - C (al n) * X - C (be n) * X ^ 2 * t (n + 1)) = 1) :
    ∀ n k, coeff n (X ^ k * ∏ j ∈ range (k + 1), t j) = st al be n k := by
  set T : ℕ → ℚ⟦X⟧ := fun k => X ^ k * ∏ j ∈ range (k + 1), t j with hT
  set Q : ℕ → ℚ⟦X⟧ := fun k => X ^ k * ∏ j ∈ range k, t j with hQ
  have rel : ∀ k, T k = Q k + X * (C (al k) * T k + C (be k) * T (k + 1)) := by
    intro k
    have hk := ht k
    have e1 : T k = Q k * t k := by simp only [T, Q, prod_range_succ]; ring
    have e2 : T (k + 1) = X * Q k * t k * t (k + 1) := by
      simp only [T, Q, prod_range_succ]; ring
    rw [e2, e1]
    linear_combination (Q k) * hk
  have q0 : Q 0 = 1 := by simp [Q]
  have qs : ∀ m, Q (m + 1) = X * T m := by
    intro m; simp only [Q, T]; ring
  suffices H : ∀ n k, coeff n (T k) = st al be n k from H
  intro n
  induction n with
  | zero =>
    intro k
    rw [rel k, map_add, coeff_zero_X_mul, add_zero]
    rcases k with _ | m
    · simp [q0, st]
    · rw [qs, coeff_zero_X_mul]; simp [st]
  | succ n ih =>
    intro k
    rw [rel k, map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C_mul, ih, ih, st_succ]
    rcases k with _ | m
    · simp [q0, coeff_one]
    · rw [qs, coeff_succ_X_mul, ih]; simp; ring
end F
end

section
open Finset Matrix
open OMA.S_arxiv_2306_05025_c2

section G
variable (al be : ℕ → ℚ) (g : ℚ⟦X⟧) (hg : ∀ m, coeff m g = st al be m 0)
include hg

theorem entry (n : ℕ) (i : Fin (n + 1)) (c : ℕ) :
    coeff ((i : ℕ) + c) g = ∑ k : Fin (n + 1), st al be i k * mu be k * st al be c k := by
  rw [hg, ← moment, Fin.sum_univ_eq_sum_range (fun k => st al be i k * mu be k * st al be c k),
    sum_ext_range _ i (fun k hk => by simp [st_zero_of_lt al be i k hk]) (n + 1) (by omega)]
  refine sum_congr rfl fun k _ => ?_; ring

theorem detL (n : ℕ) : (of fun i k : Fin (n + 1) => st al be i k).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [st_self]
  · intro i k hik
    exact st_zero_of_lt al be _ _ hik

/-- Heilermann's formula. -/
theorem hankel_eq (n : ℕ) : hankel g n = ∏ k ∈ range (n + 1), mu be k := by
  have hH : (of fun i j : Fin (n + 1) => coeff ((i : ℕ) + j) g) =
      (of fun i k : Fin (n + 1) => st al be i k) * diagonal (fun k : Fin (n + 1) => mu be k) *
        (of fun i k : Fin (n + 1) => st al be i k)ᵀ := by
    ext i j
    rw [of_apply, entry al be g hg n i j, mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal]; simp
  unfold hankel
  rw [hH, det_mul, det_mul, det_transpose, detL al be g hg, det_diagonal,
    Fin.prod_univ_eq_prod_range (fun k => mu be k)]
  ring

/-- The shifted determinant. -/
theorem hankelStar_eq (n : ℕ) :
    hankelStar g n = (∏ k ∈ range (n + 1), mu be k) * ∑ k ∈ range (n + 1), al k := by
  set c : Fin (n + 1) → ℕ := fun j => if (j : ℕ) < n then (j : ℕ) else n + 1
  have hH : (of fun i j : Fin (n + 1) => coeff ((i : ℕ) + c j) g) =
      (of fun i k : Fin (n + 1) => st al be i k) * diagonal (fun k : Fin (n + 1) => mu be k) *
        (of fun k j : Fin (n + 1) => st al be (c j) k) := by
    ext i j
    rw [of_apply, entry al be g hg n i (c j), mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal]; simp
  have hN : (of fun k j : Fin (n + 1) => st al be (c j) k).det = ∑ k ∈ range (n + 1), al k := by
    rw [det_of_isUpperTriangular]
    · rw [Fin.prod_univ_castSucc]
      have h1 : ∀ j : Fin n, (of fun k j : Fin (n + 1) => st al be (c j) k) j.castSucc j.castSucc
          = 1 := by
        intro j
        simp only [of_apply, c, Fin.coe_castSucc, if_pos j.2, st_self]
      simp only [h1, prod_const_one, one_mul, of_apply, c, Fin.val_last, lt_irrefl, if_false]
      exact st_succ_self al be n
    · intro k j hjk
      simp only [of_apply, c]
      have hj : (j : ℕ) < n := by have := k.2; simp only [id] at hjk; omega
      rw [if_pos hj]
      exact st_zero_of_lt al be _ _ hjk
  unfold hankelStar
  rw [show (of fun i j : Fin (n + 1) =>
      coeff ((i : ℕ) + if (j : ℕ) < n then (j : ℕ) else n + 1) g) =
      of fun i j : Fin (n + 1) => coeff ((i : ℕ) + c j) g from rfl,
    hH, det_mul, det_mul, detL al be g hg, det_diagonal, hN, Fin.prod_univ_eq_prod_range (fun k => mu be k)]
  ring
end G
end

section
open Finset
open OMA.S_arxiv_2306_05025_c2

/-- The integers inside `ℚ`. -/
def Zs : Subring ℚ := (Int.castRingHom ℚ).range

theorem int_mem (z : ℤ) : (z : ℚ) ∈ Zs := ⟨z, rfl⟩

/-- All coefficients below `n` are integers. -/
def IB (n : ℕ) (f : ℚ⟦X⟧) : Prop := ∀ k < n, coeff k f ∈ Zs

theorem IB_add {n : ℕ} {f g : ℚ⟦X⟧} (hf : IB n f) (hg : IB n g) : IB n (f + g) :=
  fun k hk => by rw [map_add]; exact Zs.add_mem (hf k hk) (hg k hk)

theorem IB_neg {n : ℕ} {f : ℚ⟦X⟧} (hf : IB n f) : IB n (-f) :=
  fun k hk => by rw [map_neg]; exact Zs.neg_mem (hf k hk)

theorem IB_mul {n : ℕ} {f g : ℚ⟦X⟧} (hf : IB n f) (hg : IB n g) : IB n (f * g) := by
  intro k hk
  rw [coeff_mul]
  refine Zs.sum_mem fun p hp => Zs.mul_mem (hf _ ?_) (hg _ ?_)
  · have := mem_antidiagonal.1 hp; omega
  · have := mem_antidiagonal.1 hp; omega

theorem IB_sub {n : ℕ} {f g : ℚ⟦X⟧} (hf : IB n f) (hg : IB n g) : IB n (f - g) :=
  fun k hk => by rw [map_sub]; exact Zs.sub_mem (hf k hk) (hg k hk)

theorem IB_pow {n : ℕ} {f : ℚ⟦X⟧} (hf : IB n f) : ∀ m : ℕ, IB n (f ^ m)
  | 0 => fun k _ => by rw [pow_zero, coeff_one]; split_ifs; exacts [Zs.one_mem, Zs.zero_mem]
  | m + 1 => by rw [pow_succ]; exact IB_mul (IB_pow hf m) hf

theorem IB_C {n : ℕ} {z : ℚ} (hz : z ∈ Zs) : IB n (C z) := by
  intro k _
  rw [coeff_C]; split_ifs
  · exact hz
  · exact Zs.zero_mem

theorem IB_X {n : ℕ} : IB n (X : ℚ⟦X⟧) := by
  intro k _
  rw [coeff_X]; split_ifs
  · exact Zs.one_mem
  · exact Zs.zero_mem

theorem IB_X_mul {n : ℕ} {f : ℚ⟦X⟧} (hf : IB n f) : IB (n + 1) (X * f) := by
  intro k hk
  rcases k with _ | k
  · rw [coeff_zero_X_mul]; exact Zs.zero_mem
  · rw [coeff_succ_X_mul]; exact hf k (by omega)

/-- Integrality of a series fixed by `u = c₀ + x Ψ(u)` with integer data. -/
theorem integral_fix (u c0 G' F' Q0 Q1 Q2 : ℚ⟦X⟧) (hc : ∀ n, IB n c0) (hG : ∀ n, IB n G')
    (hF : ∀ n, IB n F') (h0 : ∀ n, IB n Q0) (h1 : ∀ n, IB n Q1) (h2 : ∀ n, IB n Q2)
    (hu : u = c0 + X * (-(u * (G' + F' * X)) - u ^ 2 +
      (2 * u + X * u ^ 2) * (Q0 + Q1 * X + Q2 * X ^ 2))) :
    ∀ n, IB n u := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have hX : ∀ m, IB m (X : ℚ⟦X⟧) := fun m => IB_X
    have h2' : IB n (2 : ℚ⟦X⟧) := by
      rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]; exact IB_C (int_mem 2)
    have hΨ : IB n (-(u * (G' + F' * X)) - u ^ 2 +
        (2 * u + X * u ^ 2) * (Q0 + Q1 * X + Q2 * X ^ 2)) :=
      IB_add (IB_sub (IB_neg (IB_mul ih (IB_add (hG n) (IB_mul (hF n) (hX n)))))
        (IB_pow ih 2))
        (IB_mul (IB_add (IB_mul h2' ih) (IB_mul (hX n) (IB_pow ih 2)))
          (IB_add (IB_add (h0 n) (IB_mul (h1 n) (hX n))) (IB_mul (h2 n) (IB_pow (hX n) 2))))
    have := IB_add (hc (n + 1)) (IB_X_mul hΨ)
    rwa [← hu] at this

/-- The quadratic equation of `g` with integer coefficients. -/
theorem g_integral (a b c d : ℤ) (hb : (b : ℚ) ≠ 0) (s g : ℚ⟦X⟧)
    (hs2 : s ^ 2 = radicand a b c d) (hg0 : constantCoeff g = 1)
    (hfin : g * (s + C (F a b c d) * X ^ 2 + C (G a b c d) * X - 1) = C (2 * (b : ℚ) ^ 4) * X) :
    ∀ k, ∃ z : ℤ, coeff k g = z := by
  set q0 : ℚ := ((-(a * b - b ^ 4 + 2 * d + 1) : ℤ) : ℚ)
  set q1 : ℚ := ((-(a * b * d + 2 * b ^ 4 - b ^ 2 * c + d ^ 2 - 2) : ℤ) : ℚ)
  set q2 : ℚ := ((a * b * d + 2 * a * b + b ^ 4 - b ^ 2 * c + d ^ 2 + 4 * d + 2 : ℤ) : ℚ)
  have l0 : G a b c d ^ 2 - 2 * F a b c d - quadratic a b c d = 4 * b ^ 4 * q0 := by
    simp only [q0, G, F, quadratic]; push_cast; ring
  have l1 : 2 * F a b c d * G a b c d - B a b c d = 4 * b ^ 4 * q1 := by
    simp only [q1, G, F, B]; push_cast; ring
  have l2 : F a b c d ^ 2 - A a b c d = 4 * b ^ 4 * q2 := by
    simp only [q2, F, A]; push_cast; ring
  have l3 : 2 * G a b c d + D a b c d = 4 * b ^ 4 := by
    simp only [G, D]; ring
  have e0 := lift l0
  have e1 := lift l1
  have e2 := lift l2
  have e3 := lift l3
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at e0 e1 e2 e3 hfin
  set w : ℚ⟦X⟧ := 1 - C (G a b c d) * X - C (F a b c d) * X ^ 2
  set Qp : ℚ⟦X⟧ := C q0 + C q1 * X + C q2 * X ^ 2
  have hw : w ^ 2 - radicand a b c d = X * (-(4 * C (b : ℚ) ^ 4) + X * (4 * C (b : ℚ) ^ 4) * Qp) := by
    simp only [w, Qp, radicand]
    linear_combination (-X) * e3 + X ^ 2 * e0 + X ^ 3 * e1 + X ^ 4 * e2
  set E' := C (b : ℚ) ^ 4 * X + g * w - g ^ 2 + g ^ 2 * X * Qp
  have hE : (4 * C (b : ℚ) ^ 4 * X) * E' = 0 := by
    simp only [E']
    linear_combination (-(2 * C (b : ℚ) ^ 4 * X + g * (s + C (F a b c d) * X ^ 2 +
      C (G a b c d) * X - 1) + 2 * g * w)) * hfin + g ^ 2 * hs2 - g ^ 2 * hw
  have hne : (4 * C (b : ℚ) ^ 4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 1) h
    rw [show (4 * C (b : ℚ) ^ 4 * X : ℚ⟦X⟧) = C (4 * (b : ℚ) ^ 4) * X by
      simp only [map_mul, map_pow, map_ofNat], coeff_C_mul, coeff_one_X] at this
    simp [hb] at this
  have hE' : E' = 0 := (mul_eq_zero.1 hE).resolve_left hne
  set v : ℚ⟦X⟧ := mk fun p => coeff (p + 1) g
  have hgv : g = 1 + X * v := by
    have := eq_X_mul_shift_add_const g
    rw [hg0, map_one] at this
    rw [this]; ring
  have hv : v = (C ((b : ℚ) ^ 4) + Qp - C (G a b c d) - C (F a b c d) * X) +
      X * (-(v * (C (G a b c d) + C (F a b c d) * X)) - v ^ 2 +
        (2 * v + X * v ^ 2) * (C q0 + C q1 * X + C q2 * X ^ 2)) := by
    have h3 : X * (v - ((C ((b : ℚ) ^ 4) + Qp - C (G a b c d) - C (F a b c d) * X) +
        X * (-(v * (C (G a b c d) + C (F a b c d) * X)) - v ^ 2 +
          (2 * v + X * v ^ 2) * (C q0 + C q1 * X + C q2 * X ^ 2)))) = 0 := by
      simp only [E', w, Qp] at hE'
      rw [hgv] at hE'
      simp only [map_pow]
      linear_combination -hE'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left X_ne_zero)
  have zG : G a b c d ∈ Zs := by
    have : G a b c d = ((2 * (b ^ 4 - d - 1) - a * b : ℤ) : ℚ) := by
      simp only [G]; push_cast; ring
    rw [this]; exact int_mem _
  have zF : F a b c d ∈ Zs := by
    have : F a b c d = ((-(a * b * (d + 1) + 2 * b ^ 4 - b ^ 2 * c + (d + 1) ^ 2) : ℤ) : ℚ) := by
      simp only [F]; push_cast; ring
    rw [this]; exact int_mem _
  have zb : (b : ℚ) ^ 4 ∈ Zs := by
    rw [show (b : ℚ) ^ 4 = ((b ^ 4 : ℤ) : ℚ) by push_cast; ring]; exact int_mem _
  have iX : ∀ n, IB n (X : ℚ⟦X⟧) := fun n => IB_X
  have hc : ∀ n, IB n (C ((b : ℚ) ^ 4) + Qp - C (G a b c d) - C (F a b c d) * X) := fun n =>
    IB_sub (IB_sub (IB_add (IB_C zb) (IB_add (IB_add (IB_C (int_mem _))
      (IB_mul (IB_C (int_mem _)) (iX n))) (IB_mul (IB_C (int_mem _)) (IB_pow (iX n) 2))))
      (IB_C zG)) (IB_mul (IB_C zF) (iX n))
  have iv := integral_fix v _ _ _ _ _ _ hc
    (fun n => IB_C zG) (fun n => IB_C zF) (fun n => IB_C (int_mem _))
    (fun n => IB_C (int_mem _)) (fun n => IB_C (int_mem _)) hv
  intro k
  have hk : coeff k g ∈ Zs := by
    rcases k with _ | k
    · rw [coeff_zero_eq_constantCoeff_apply, hg0]; exact Zs.one_mem
    · rw [hgv, map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
      exact iv (k + 1) k (by omega)
  obtain ⟨z, hz⟩ := hk
  exact ⟨z, hz.symm⟩
end

section
open Finset
open OMA.S_arxiv_2306_05025_c2

theorem curve_key (a b c d X Y : ℚ) (hX : X ≠ 0)
    (he : Y ^ 2 + a * X * Y + b * Y = X ^ 3 + c * X ^ 2 + d * X) :
    ((Y / X) ^ 2 + a * (Y / X) - c - X) * X ^ 2 *
      ((-(Y + a * X + b) / X) ^ 2 + a * (-(Y + a * X + b) / X) - c - X) =
      (a * b * d - b ^ 2 * c + d ^ 2) - b ^ 2 * X := by
  have h1 : X ^ 2 * (((Y / X) ^ 2 + a * (Y / X) - c - X) * X ^ 2 *
      ((-(Y + a * X + b) / X) ^ 2 + a * (-(Y + a * X + b) / X) - c - X) -
      ((a * b * d - b ^ 2 * c + d ^ 2) - b ^ 2 * X)) =
      (Y ^ 2 + a * X * Y + b * Y - (X ^ 3 + c * X ^ 2 + d * X)) *
      (Y ^ 2 + a * X * Y + a * b * X + b * Y - X ^ 3 - c * X ^ 2 + d * X) := by
    field_simp; ring
  rw [he, sub_self, zero_mul] at h1
  have := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hX)
  linear_combination this

section I
variable {a b c d : ℤ} {h : (curve a b c d).Δ ≠ 0} {x y : ℕ → ℚ}
  (hco : Coordinates (basePoint a b c d h) x y) (hb : (b : ℚ) ≠ 0)
include hco hb

/-- `x(Q + P) x(Q)² x(Q - P) = abd - b²c + d² - b² x(Q)`. -/
theorem x_three (p : ℕ) : x (p + 3) * x (p + 2) ^ 2 * x (p + 1) =
    (a * b * d - b ^ 2 * c + d ^ 2) - b ^ 2 * x (p + 2) := by
  have hX := x_ne hco hb (p + 2) (by omega)
  have hX1 := x_ne hco hb (p + 1) (by omega)
  obtain ⟨u1, u2⟩ := add_step hco hb (p + 2) (by omega)
  obtain ⟨v1, v2⟩ := add_step hco hb (p + 1) (by omega)
  rw [show p + 1 + 1 = p + 2 from rfl] at v1 v2
  have hl : y (p + 1) / x (p + 1) = -(y (p + 2) + a * x (p + 2) + b) / x (p + 2) := by
    rw [eq_div_iff hX]; linear_combination v2
  have hx1 : x (p + 1) = (-(y (p + 2) + a * x (p + 2) + b) / x (p + 2)) ^ 2 +
      a * (-(y (p + 2) + a * x (p + 2) + b) / x (p + 2)) - c - x (p + 2) := by
    rw [← hl]; linear_combination v1
  rw [show p + 2 + 1 = p + 3 from rfl] at u1
  rw [u1, hx1]
  have := curve_key a b c d (x (p + 2)) (y (p + 2)) hX (eqn hco (p + 2))
  linear_combination this
end I

theorem mu_ne (b : ℚ) (x : ℕ → ℚ) (hb : b ≠ 0) (hx : ∀ n, 1 ≤ n → x n ≠ 0) :
    ∀ k, mu (beta b x) k ≠ 0 := by
  intro k
  induction k with
  | zero => simp [mu]
  | succ k ih =>
    simp only [mu]
    refine mul_ne_zero ih ?_
    rcases k with _ | k
    · simp [beta]
    · show -b ^ 2 * x (k + 1) ≠ 0
      simp [hb, hx (k + 1) (by omega)]

theorem solves2 : ∀ (a b c d : ℤ) (h : (curve a b c d).Δ ≠ 0), b ≠ 0 →
      ∀ x y : ℕ → ℚ, Coordinates (basePoint a b c d h) x y →
      ∃ (s : PowerSeries ℚ) (tail : ℕ → PowerSeries ℚ),
        constantCoeff s = 1 ∧ s^2 = radicand a b c d ∧
        IsJacobiFraction b d x y tail ∧
        tail 0 * (s + C (F a b c d) * X^2 + C (G a b c d) * X - 1) =
          C (2 * (b : ℚ)^4) * X ∧
        (∀ k : ℕ, ∃ z : ℤ, coeff k (tail 0) = z) ∧
        (∀ n : ℕ, 4 ≤ n → hankel (tail 0) n * hankel (tail 0) (n - 4) =
          (b : ℚ)^8 * hankel (tail 0) (n - 1) * hankel (tail 0) (n - 3) +
          (b : ℚ)^8 * (a * b * d - b^2 * c + d^2) * hankel (tail 0) (n - 2) ^ 2) ∧
        (∀ n : ℕ, 1 ≤ n → x n =
          -(hankel (tail 0) (n - 1) * hankel (tail 0) (n + 1)) /
            ((b : ℚ)^2 * hankel (tail 0) n ^ 2)) ∧
        (∀ n : ℕ, 1 ≤ n → y n =
          -(hankel (tail 0) (n - 1) * hankel (tail 0) (n + 1)) /
            ((b : ℚ)^3 * hankel (tail 0) n ^ 2) *
          (hankelStar (tail 0) (n + 1) / hankel (tail 0) (n + 1) -
            hankelStar (tail 0) n / hankel (tail 0) n + d + 1)) := by
  intro a b c d h hb0 x y hco
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  obtain ⟨s, tail, hs0, hs2, hJ, hfin⟩ := solves a b c d h hb0 x y hco
  refine ⟨s, tail, hs0, hs2, hJ, hfin, ?_, ?_⟩
  · have hg0 : constantCoeff (tail 0) = 1 := by
      have := congrArg constantCoeff (hJ 0)
      simpa [alpha, beta] using this
    exact g_integral a b c d hb s (tail 0) hs2 hg0 hfin
  set al := alpha (b : ℚ) d x y
  set be := beta (b : ℚ) x
  have hg : ∀ m, coeff m (tail 0) = st al be m 0 := by
    intro m
    have := coeff_tails al be tail hJ m 0
    simpa using this
  set P : ℕ → ℚ := fun n => ∏ k ∈ range (n + 1), mu be k with hPdef
  have hP : ∀ n, hankel (tail 0) n = P n := hankel_eq al be (tail 0) hg
  have hPs : ∀ n, hankelStar (tail 0) n = P n * ∑ k ∈ range (n + 1), al k :=
    hankelStar_eq al be (tail 0) hg
  have hxn : ∀ n, 1 ≤ n → x n ≠ 0 := fun n hn => x_ne hco hb n hn
  have hmu := mu_ne (b : ℚ) x hb hxn
  have hPne : ∀ n, P n ≠ 0 := fun n => prod_ne_zero_iff.2 fun k _ => hmu k
  have hPs' : ∀ n, P (n + 1) = P n * mu be (n + 1) := fun n => by
    simp only [P]; rw [prod_range_succ]
  have hmus : ∀ k, mu be (k + 1) = mu be k * be k := fun k => rfl
  have hbe : ∀ m, be (m + 1) = -(b : ℚ) ^ 2 * x (m + 1) := fun m => rfl
  have hmun := hmu
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
    rw [show p + 4 - 4 = p by omega, show p + 4 - 1 = p + 3 by omega,
      show p + 4 - 3 = p + 1 by omega, show p + 4 - 2 = p + 2 by omega]
    simp only [hP]
    have key := x_three hco hb p
    rw [hPs' (p + 3), hPs' (p + 2), hPs' (p + 1), hPs' p, hmus (p + 3), hmus (p + 2),
      hmus (p + 1), hbe (p + 2), hbe (p + 1), hbe p]
    linear_combination (P p ^ 2 * mu be (p + 1) ^ 4 * (-(b : ℚ) ^ 2 * x (p + 1)) ^ 2 *
      (b : ℚ) ^ 8) * key
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    simp only [hP]
    rw [hPs' (m + 1), hPs' m, hmus (m + 1), hbe m]
    have := hPne m
    have : mu be (m + 1) ≠ 0 := hmu (m + 1)
    field_simp
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    simp only [hP, hPs]
    rw [mul_div_cancel_left₀ _ (hPne _), mul_div_cancel_left₀ _ (hPne _),
      sum_range_succ _ (m + 1 + 1)]
    have hal : al (m + 1 + 1) = b * y (m + 1) / x (m + 1) - (d + 1) := rfl
    rw [hal, hPs' (m + 1), hPs' m, hmus (m + 1), hbe m]
    have := hPne m
    have : mu be (m + 1) ≠ 0 := hmu (m + 1)
    have := hxn (m + 1) (by omega)
    field_simp
    ring
end

end OMA.P_arxiv_2306_05025_c2

open OMA.S_arxiv_2306_05025_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_05025_c2.main := by
  exact OMA.P_arxiv_2306_05025_c2.solves2

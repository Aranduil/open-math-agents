import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
-- Credit: @bigdegenenergy
import Mathlib
/-!
由 Zeta23 的窗口估计和素数侧积分界推出相应的渐近估计。
Zeta23 — a Lean 4 formalization of critical-line zero-proportion theorems
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes software derived from PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
(source file, upstream commit, original copyright line) and a description of the local modifications.
Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set — fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 Marc Huisinga). None of these dependencies is included in this repository.
-/

-- Zeta23.Defs
section
open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))
def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))
def ell1 (T : ℝ) : ℝ := l T + 2 * Real.log 2 - 1
def D0 (T : ℝ) : ℝ := Real.sqrt T
def Iwin (T : ℝ) : Set ℝ := Icc T (2 * T)
def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I
def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ
structure ZeroConfig where
  carrier : Set ℂ
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite
namespace ZeroConfig
variable (Z : ZeroConfig)
def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}
def onLine : Set ℂ := {ρ | ρ.re = 1 / 2}
def simple : Set ℂ := {ρ | Z.mult ρ = 1}
def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ
def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT f (gammaOf ρ) * (starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))
def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ
end ZeroConfig
structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1
structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ
structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w
namespace Params
variable (P : Params) (T : ℝ)
def L : ℝ := P.lam * l T
def X : ℝ := Real.exp (P.L T)
def hgrid : ℝ := 2 * Real.pi / P.L T
def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊
def tau (k : ℤ) : ℝ := T + k * P.hgrid T
def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)
def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2
def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4
def phiHat (z : ℂ) : ℂ := paperFT (fun u => (P.phi T u : ℂ)) z
def phiHatR (r : ℝ) : ℝ := (P.phiHat T (r : ℂ)).re
def Phi (z : ℂ) : ℂ := paperFT (fun u => (((P.phi T u) ^ 2 : ℝ) : ℂ)) z
def PhiR (r : ℝ) : ℝ := (P.Phi T (r : ℂ)).re
def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)
def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y
def Aphi (y : ℝ) : ℝ := autocorr (P.phi T) y
def crho : ℝ :=
  4 * (⨆ x : ℝ, |deriv P.ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv P.ϱ) x|
def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w * r ^ 2)))
end Params
namespace ZeroConfig
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)
def S1 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ Z.simple
def S2 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ {ρ | 2 ≤ Z.mult ρ}
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}
def s1 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S1 T).ncard
def s2 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S2 T).ncard
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2
end ZeroConfig
end Zeta23
end
end

-- Zeta23.PrimeSideTemp
section
noncomputable section
open Real
namespace Zeta23
def EvBound (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |f T| ≤ C * g T
namespace Params
variable (P : Params) (T : ℝ)
end Params
end Zeta23
end
end

-- Zeta23.PrimeSideB
section
noncomputable section
open Real Filter Asymptotics Topology
namespace Zeta23
namespace EvBound
lemma of_eventually_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in atTop, |f T| ≤ c * g T) : EvBound f g := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  exact ⟨c, hc, T₀, hT₀⟩
lemma eventually_le {f g : ℝ → ℝ} (h : EvBound f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, |f T| ≤ C * g T := by
  obtain ⟨C, hC, T₀, hT⟩ := h
  exact ⟨C, hC, eventually_atTop.mpr ⟨T₀, hT⟩⟩
lemma add {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T + f₂ T) g := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁.eventually_le
  obtain ⟨C₂, hC₂, h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁, h₂] with T a b
  calc |f₁ T + f₂ T| ≤ |f₁ T| + |f₂ T| := abs_add_le _ _
    _ ≤ C₁ * g T + C₂ * g T := add_le_add a b
    _ = (C₁ + C₂) * g T := by ring
lemma sub {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T - f₂ T) g := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁.eventually_le
  obtain ⟨C₂, hC₂, h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁, h₂] with T a b
  calc |f₁ T - f₂ T| ≤ |f₁ T| + |f₂ T| := abs_sub _ _
    _ ≤ C₁ * g T + C₂ * g T := add_le_add a b
    _ = (C₁ + C₂) * g T := by ring
lemma const_mul {f g : ℝ → ℝ} (h : EvBound f g) (c : ℝ) :
    EvBound (fun T => c * f T) g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  refine of_eventually_le (mul_pos (by positivity : (0:ℝ) < |c| + 1) hC) ?_
  filter_upwards [h, h.mono (fun T hT => (abs_nonneg _).trans hT)] with T a b
  rw [abs_mul, mul_assoc]
  calc |c| * |f T| ≤ |c| * (C * g T) := mul_le_mul_of_nonneg_left a (abs_nonneg c)
    _ ≤ (|c| + 1) * (C * g T) := by nlinarith
end EvBound
namespace PaperParams
lemma l_tendsto_atTop : Tendsto l atTop atTop := by
  unfold l
  exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
variable (P : Params)
lemma X_pos (T : ℝ) : 0 < P.X T := Real.exp_pos _
lemma L_tendsto_atTop (hP : 0 < P.lam) : Tendsto P.L atTop atTop := by
  unfold Params.L
  exact l_tendsto_atTop.const_mul_atTop hP
lemma log_l_tendsto_atTop : Tendsto (fun T => Real.log (l T)) atTop atTop :=
  Real.tendsto_log_atTop.comp l_tendsto_atTop
lemma eventually_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ l T := l_tendsto_atTop.eventually_ge_atTop c
lemma eventually_log_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ Real.log (l T) :=
  log_l_tendsto_atTop.eventually_ge_atTop c
lemma eventually_L_ge (hlam : 0 < P.lam) (c : ℝ) : ∀ᶠ T in atTop, c ≤ P.L T :=
  (L_tendsto_atTop P hlam).eventually_ge_atTop c
lemma eventually_one_le_X (hlam : 0 < P.lam) : ∀ᶠ T in atTop, 1 ≤ P.X T := by
  filter_upwards [eventually_L_ge P hlam 0] with T hL
  simpa [Params.X] using Real.one_le_exp hL
variable {P}
end PaperParams
end Zeta23
end
end

-- Zeta23.Hypotheses
section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤ C * Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * Real.log x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C * Real.log x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C * Real.log x ^ 2
end Zeta23
end
end

-- Zeta23.Assembly
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace Zeta23
namespace Assembly
section MatrixLevel
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end MatrixLevel
section Frob
open scoped Matrix.Norms.Frobenius
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n]
end Frob
section MatrixLevel2
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end MatrixLevel2
section HF
open Real
def c₀ : ℝ := 2 * Real.log 2 - 1
end HF
section FixedT
end FixedT
section Units
open Complex
variable {m : Type*} [Fintype m]
variable (P : Params) (T : ℝ)
end Units
section TraceInputs
end TraceInputs
section Asymptotic
open Filter Asymptotics Topology
end Asymptotic
section Growth
open Filter Asymptotics Topology Real
end Growth
section Windows
open Set
variable (Z : ZeroConfig)
variable (T : ℝ)
variable {T}
end Windows
section FixedTConcrete
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
variable {Z P T}
end FixedTConcrete
section Main
open Filter Asymptotics Topology
end Main
section MainBC
open Filter Asymptotics Topology
variable {m : Type*} [Fintype m]
end MainBC
section CalE
open Filter Topology Real
end CalE
end Assembly
end Zeta23
end
end

-- Zeta23.ThmD.Functional
section
noncomputable section
open Real intervalIntegral
namespace Zeta23
namespace ThmD
def theta (lam : ℝ) : ℝ := lam / Real.sqrt 2
def vStar (lam : ℝ) (s : ℝ) : ℝ := Real.cos (Real.sqrt 2 * lam * s)
def bStar (lam : ℝ) : ℝ := ∫ s in (-(1:ℝ)/2)..(1/2), vStar lam s ^ 2
theorem theta_pos {lam : ℝ} (h : 0 < lam) : 0 < theta lam := by
  unfold theta; positivity
theorem theta_le {lam : ℝ} (h : lam ≤ 1) (_h0 : 0 ≤ lam) : theta lam ≤ (Real.sqrt 2)⁻¹ := by
  unfold theta
  rw [div_le_iff₀ (by positivity), inv_mul_cancel₀ (by positivity)]
  exact h
theorem sqrt2_mul_half {lam : ℝ} : Real.sqrt 2 * lam * (1 / 2) = theta lam := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold theta
  rw [eq_div_iff hs2.ne']
  ring_nf
  rw [hsq]
  ring
theorem sqrt2_mul_neg_half {lam : ℝ} : Real.sqrt 2 * lam * (-(1:ℝ) / 2) = -theta lam := by
  have h := sqrt2_mul_half (lam := lam)
  ring_nf at h ⊢
  linarith
theorem bStar_eq {lam : ℝ} (h0 : 0 < lam) :
    bStar lam = 1 / 2 + Real.sin (2 * theta lam) / (4 * theta lam) := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have hc : Real.sqrt 2 * lam ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hθ : 0 < theta lam := theta_pos h0
  unfold bStar vStar
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc, integral_cos_sq,
    smul_eq_mul, sqrt2_mul_half, sqrt2_mul_neg_half, Real.sin_neg, Real.cos_neg,
    Real.sin_two_mul]
  have h2θ : Real.sqrt 2 * lam = 2 * theta lam := by
    have := sqrt2_mul_half (lam := lam)
    linarith
  rw [h2θ]
  have hne : (2:ℝ) * theta lam ≠ 0 := by positivity
  field_simp
  ring
end ThmD
end Zeta23
end
end

-- Zeta23.PrimeSideA.Defs
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace PrimeSide
structure Setting where
  T : ℝ
  lam : ℝ
  w : ℝ
namespace Setting
variable (p : Setting)
abbrev l : ℝ := Zeta23.l p.T
abbrev ell1 : ℝ := Zeta23.ell1 p.T
def L : ℝ := p.lam * Zeta23.l p.T
def X : ℝ := Real.exp p.L
def h : ℝ := 2 * Real.pi / p.L
def d : ℕ := ⌊p.L * p.T / (2 * Real.pi)⌋₊
def tau (k : ℤ) : ℝ := p.T + k * p.h
abbrev I : Set ℝ := Zeta23.Iwin p.T
end Setting
structure LocalFun where
  phiHat : ℝ → ℝ
  Phi : ℝ → ℝ
  Aphi : ℝ → ℝ
  g : ℝ → ℝ
  a : ℝ
  b : ℝ
variable (p : Setting) (F : LocalFun)
def Mform (Φ : ℝ → ℝ) (T : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ q in (Set.Icc T (2 * T)) ×ˢ (Set.Icc T (2 * T)), (Φ (q.1 - q.2)) ^ 2 * u₁ q.1 * u₂ q.2
end PrimeSide
end Zeta23
end
end

-- Zeta23.PrimeSideA.Basic
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace PrimeSide
def psiA (cϱ : ℝ) (p : Setting) (r : ℝ) : ℝ :=
  if r = 0 then p.L else min p.L (min (2 / |r|) (cϱ / (p.w * r ^ 2)))
structure LocalHyps (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  four_le_cϱ : 4 ≤ cϱ
  lam_pos : 0 < p.lam
  lam_le_one : p.lam ≤ 1
  one_le_w : 1 ≤ p.w
  w_le : p.w ≤ p.L / 8
  one_le_l : 1 ≤ p.l
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r, F.phiHat (-r) = F.phiHat r
  phiHat_le_L : ∀ r, |F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r, |F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r, |F.phiHat r| * r ^ 2 ≤ cϱ / p.w
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2 * |r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r, F.phiHat r ^ 2 * |r| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2 * r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r, F.phiHat r ^ 2 * r ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  phiHat_sq_integral : ∫ r, F.phiHat r ^ 2 = 2 * π * F.a * p.L
  phiHat_sq_fourier : ∀ y, ∫ r, F.phiHat r ^ 2 * Real.cos (r * y) = 2 * π * F.Aphi y
  g_lower : ∀ y, max (p.L - 2 * p.w - |y|) 0 ≤ F.g y
  g_le_Aphi : ∀ y, F.g y ≤ F.Aphi y
  Aphi_le : ∀ y, F.Aphi y ≤ max (p.L - |y|) 0
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r, F.Phi (-r) = F.Phi r
  Phi_le_L : ∀ r, |F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r, |F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r, |F.Phi r| * r ^ 2 ≤ cϱ / p.w
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2 * |x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x, F.Phi x ^ 2 * |x| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2 * x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x, F.Phi x ^ 2 * x ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  Phi_zero : F.Phi 0 = F.a * p.L
  Phi_sq_integral : ∫ x, F.Phi x ^ 2 = 2 * π * F.b * p.L
  Phi_sq_fourier : ∀ y, ∫ x, F.Phi x ^ 2 * Real.cos (x * y) = 2 * π * F.g y
  poisson : ∀ τ τ', HasSum (fun k : ℤ => F.phiHat (τ - p.tau k) * F.phiHat (τ' - p.tau k))
    (p.L * F.Phi (τ - τ'))
  b_lower : 1 - 2 * p.w / p.L ≤ F.b
  b_le_a : F.b ≤ F.a
  a_le_one : F.a ≤ 1
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0, psiA cϱ p r ≤ 4 + 2 * Real.log (cϱ * p.L / (4 * p.w))
  integral_psi_sq_le : ∫ r, psiA cϱ p r ^ 2 ≤ 8 * p.L
  phiHat_le_psi : ∀ r, |F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r, |F.Phi r| ≤ psiA cϱ p r
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ, |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / (1 + |τ|)
section MformLemmas
variable {Φ : ℝ → ℝ} {T : ℝ}
lemma Mform_integrableOn (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    IntegrableOn (fun q : ℝ × ℝ => (Φ (q.1 - q.2)) ^ 2 * u q.1 * v q.2)
      ((Set.Icc T (2 * T)) ×ˢ (Set.Icc T (2 * T))) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply Continuous.continuousOn
  fun_prop
lemma Mform_add_left (hΦ : Continuous Φ) {u v w : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) :
    Mform Φ T (u + v) w = Mform Φ T u w + Mform Φ T v w := by
  unfold Mform
  rw [← integral_add (Mform_integrableOn hΦ hu hw) (Mform_integrableOn hΦ hv hw)]
  congr 1; funext q; simp only [Pi.add_apply]; ring
lemma Mform_add_right (hΦ : Continuous Φ) {u v w : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) :
    Mform Φ T w (u + v) = Mform Φ T w u + Mform Φ T w v := by
  unfold Mform
  rw [← integral_add (Mform_integrableOn hΦ hw hu) (Mform_integrableOn hΦ hw hv)]
  congr 1; funext q; simp only [Pi.add_apply]; ring
lemma Mform_comm (hΦe : ∀ r, Φ (-r) = Φ r) (u v : ℝ → ℝ) :
    Mform Φ T u v = Mform Φ T v u := by
  unfold Mform
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  conv_rhs => rw [← integral_prod_swap]
  congr 1; funext q
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show q.2 - q.1 = -(q.1 - q.2) by ring, hΦe]; ring
end MformLemmas
section SupBound
variable {Φ : ℝ → ℝ} {T : ℝ}
end SupBound
section Regime
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma Setting.X_pos (p : Setting) : 0 < p.X := Real.exp_pos _
lemma Setting.le_l_of_T {p : Setting} {l₀ : ℝ} (hT : 2 * π * Real.exp l₀ ≤ p.T) : l₀ ≤ p.l := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h : Real.exp l₀ ≤ p.T / (2 * π) := by rw [le_div_iff₀ h2π]; linarith
  calc l₀ = Real.log (Real.exp l₀) := (Real.log_exp _).symm
    _ ≤ Real.log (p.T / (2 * π)) := Real.log_le_log (Real.exp_pos _) h
    _ = p.l := rfl
lemma Setting.twopi_le_T {p : Setting} {l₀ : ℝ} (hl₀ : 0 ≤ l₀) (hT : 2 * π * Real.exp l₀ ≤ p.T) :
    2 * π ≤ p.T := by
  have : (1:ℝ) ≤ Real.exp l₀ := Real.one_le_exp hl₀
  nlinarith [Real.pi_pos]
lemma Setting.one_le_T {p : Setting} {l₀ : ℝ} (hl₀ : 0 ≤ l₀) (hT : 2 * π * Real.exp l₀ ≤ p.T) :
    1 ≤ p.T := by
  have := Setting.twopi_le_T hl₀ hT; linarith [Real.pi_gt_three]
lemma Setting.le_X_of_T {p : Setting} (hlam : 0 < p.lam) {x₀ : ℝ}
    (hT : 2 * π * Real.exp (|x₀| / p.lam) ≤ p.T) : x₀ ≤ p.X := by
  have hl : |x₀| / p.lam ≤ p.l := Setting.le_l_of_T hT
  have h1 : |x₀| ≤ p.lam * p.l := by rwa [div_le_iff₀' hlam] at hl
  calc x₀ ≤ |x₀| := le_abs_self _
    _ ≤ p.lam * p.l := h1
    _ ≤ Real.exp (p.lam * p.l) := by linarith [Real.add_one_le_exp (p.lam * p.l)]
    _ = p.X := rfl
lemma LocalHyps.eight_le_L (hF : LocalHyps cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]
lemma LocalHyps.L_pos (hF : LocalHyps cϱ p F) : 0 < p.L := by linarith [hF.eight_le_L]
lemma LocalHyps.integral_Phi_sq_le (hF : LocalHyps cϱ p F) : ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := by
  rw [hF.Phi_sq_integral]
  have hb1 : F.b ≤ 1 := hF.b_le_a.trans hF.a_le_one
  have hL := hF.L_pos
  calc 2 * π * F.b * p.L = (2 * π * p.L) * F.b := by ring
    _ ≤ (2 * π * p.L) * 1 := by gcongr
    _ = 2 * π * p.L := mul_one _
structure LocalHypsCore (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  four_le_cϱ : 4 ≤ cϱ
  lam_pos : 0 < p.lam
  lam_le_one : p.lam ≤ 1
  one_le_w : 1 ≤ p.w
  w_le : p.w ≤ p.L / 8
  one_le_l : 1 ≤ p.l
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r, F.phiHat (-r) = F.phiHat r
  phiHat_le_L : ∀ r, |F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r, |F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r, |F.phiHat r| * r ^ 2 ≤ cϱ / p.w
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2 * |r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r, F.phiHat r ^ 2 * |r| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2 * r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r, F.phiHat r ^ 2 * r ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  phiHat_sq_integral : ∫ r, F.phiHat r ^ 2 = 2 * π * F.a * p.L
  phiHat_sq_fourier : ∀ y, ∫ r, F.phiHat r ^ 2 * Real.cos (r * y) = 2 * π * F.Aphi y
  g_nonneg : ∀ y, 0 ≤ F.g y
  g_le_Aphi : ∀ y, F.g y ≤ F.Aphi y
  Aphi_le : ∀ y, F.Aphi y ≤ max (p.L - |y|) 0
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r, F.Phi (-r) = F.Phi r
  Phi_le_L : ∀ r, |F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r, |F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r, |F.Phi r| * r ^ 2 ≤ cϱ / p.w
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2 * |x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x, F.Phi x ^ 2 * |x| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2 * x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x, F.Phi x ^ 2 * x ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  Phi_zero : F.Phi 0 = F.a * p.L
  Phi_sq_integral : ∫ x, F.Phi x ^ 2 = 2 * π * F.b * p.L
  Phi_sq_fourier : ∀ y, ∫ x, F.Phi x ^ 2 * Real.cos (x * y) = 2 * π * F.g y
  poisson : ∀ τ τ', HasSum (fun k : ℤ => F.phiHat (τ - p.tau k) * F.phiHat (τ' - p.tau k))
    (p.L * F.Phi (τ - τ'))
  b_ge_half : 1 / 2 ≤ F.b
  b_le_a : F.b ≤ F.a
  a_le_one : F.a ≤ 1
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0, psiA cϱ p r ≤ 4 + 2 * Real.log (cϱ * p.L / (4 * p.w))
  integral_psi_sq_le : ∫ r, psiA cϱ p r ^ 2 ≤ 8 * p.L
  phiHat_le_psi : ∀ r, |F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r, |F.Phi r| ≤ psiA cϱ p r
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ, |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / (1 + |τ|)
def EventuallyAtCore (cϱ lam : ℝ) (P : Setting → LocalFun → Prop) : Prop :=
  ∃ T₀ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T → LocalHypsCore cϱ p F → P p F
lemma LocalHypsCore.eight_le_L (hF : LocalHypsCore cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]
lemma LocalHypsCore.L_pos (hF : LocalHypsCore cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]
lemma LocalHypsCore.integral_Phi_sq_le (hF : LocalHypsCore cϱ p F) :
    ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := by
  rw [hF.Phi_sq_integral]
  have hb1 : F.b ≤ 1 := hF.b_le_a.trans hF.a_le_one
  have hL := hF.L_pos
  calc 2 * π * F.b * p.L = (2 * π * p.L) * F.b := by ring
    _ ≤ (2 * π * p.L) * 1 := by gcongr
    _ = 2 * π * p.L := mul_one _
structure LocalHypsCoreW (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  four_le_cϱ : 4 ≤ cϱ
  lam_pos : 0 < p.lam
  one_le_w : 1 ≤ p.w
  w_le : p.w ≤ p.L / 8
  one_le_l : 1 ≤ p.l
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r, F.phiHat (-r) = F.phiHat r
  phiHat_le_L : ∀ r, |F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r, |F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r, |F.phiHat r| * r ^ 2 ≤ cϱ / p.w
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2 * |r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r, F.phiHat r ^ 2 * |r| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2 * r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r, F.phiHat r ^ 2 * r ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  phiHat_sq_integral : ∫ r, F.phiHat r ^ 2 = 2 * π * F.a * p.L
  phiHat_sq_fourier : ∀ y, ∫ r, F.phiHat r ^ 2 * Real.cos (r * y) = 2 * π * F.Aphi y
  g_nonneg : ∀ y, 0 ≤ F.g y
  g_le_Aphi : ∀ y, F.g y ≤ F.Aphi y
  Aphi_le : ∀ y, F.Aphi y ≤ max (p.L - |y|) 0
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r, F.Phi (-r) = F.Phi r
  Phi_le_L : ∀ r, |F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r, |F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r, |F.Phi r| * r ^ 2 ≤ cϱ / p.w
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2 * |x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x, F.Phi x ^ 2 * |x| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2 * x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x, F.Phi x ^ 2 * x ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  Phi_zero : F.Phi 0 = F.a * p.L
  Phi_sq_integral : ∫ x, F.Phi x ^ 2 = 2 * π * F.b * p.L
  Phi_sq_fourier : ∀ y, ∫ x, F.Phi x ^ 2 * Real.cos (x * y) = 2 * π * F.g y
  poisson : ∀ τ τ', HasSum (fun k : ℤ => F.phiHat (τ - p.tau k) * F.phiHat (τ' - p.tau k))
    (p.L * F.Phi (τ - τ'))
  b_ge_half : 1 / 2 ≤ F.b
  b_le_a : F.b ≤ F.a
  a_le_one : F.a ≤ 1
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0, psiA cϱ p r ≤ 4 + 2 * Real.log (cϱ * p.L / (4 * p.w))
  integral_psi_sq_le : ∫ r, psiA cϱ p r ^ 2 ≤ 8 * p.L
  phiHat_le_psi : ∀ r, |F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r, |F.Phi r| ≤ psiA cϱ p r
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ, |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / (1 + |τ|)
lemma LocalHypsCoreW.eight_le_L {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]
lemma LocalHypsCoreW.L_pos {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]
lemma LocalHypsCoreW.integral_Phi_sq_le {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := by
  rw [hF.Phi_sq_integral]
  have hb1 : F.b ≤ 1 := hF.b_le_a.trans hF.a_le_one
  have hL := hF.L_pos
  calc 2 * π * F.b * p.L = (2 * π * p.L) * F.b := by ring
    _ ≤ (2 * π * p.L) * 1 := by gcongr
    _ = 2 * π * p.L := mul_one _
end Regime
section TraceLemmas
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end TraceLemmas
section TraceAnalytic
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end TraceAnalytic
end PrimeSide
end Zeta23
end
end

-- Zeta23.PrimeSideB.PPKernel
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction ComplexConjugate
namespace Zeta23
namespace PrimeSide
section Basics
end Basics
section Shear
variable {Φ : ℝ → ℝ} {T : ℝ}
def shearHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
lemma measurePreserving_shear :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) volume volume := by
  have := measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
  rwa [← Measure.volume_eq_prod] at this
def Ix (T x : ℝ) : Set ℝ := Icc (max (T - x) T) (min (2 * T - x) (2 * T))
lemma measurableSet_Ix (T x : ℝ) : MeasurableSet (Ix T x) := by
  unfold Ix; exact measurableSet_Icc
lemma mem_Ix {T x τ' : ℝ} : τ' ∈ Ix T x ↔ x + τ' ∈ Icc T (2 * T) ∧ τ' ∈ Icc T (2 * T) := by
  simp only [Ix, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h2, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, h3⟩, by linarith, h4⟩
lemma sqIntegral_shear (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ q in Icc T (2 * T) ×ˢ Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * G q
      = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
  set S := Icc T (2 * T) with hS
  have hSm : MeasurableSet (S ×ˢ S) := measurableSet_Icc.prod measurableSet_Icc
  set f : ℝ × ℝ → ℝ := fun q => Φ (q.1 - q.2) ^ 2 * G q with hf
  have hfint : IntegrableOn f (S ×ˢ S) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn; fun_prop
  have hind : Integrable ((S ×ˢ S).indicator f) := (integrable_indicator_iff hSm).mpr hfint
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) :=
    shearHomeo.measurableEmbedding
  have hcomp : Integrable (fun z : ℝ × ℝ => (S ×ˢ S).indicator f (z.1 + z.2, z.2))
      (volume.prod volume) := by
    have := (measurePreserving_shear.integrable_comp_emb hemb).mpr hind
    rwa [Measure.volume_eq_prod] at this
  have hpt : ∀ x τ', (S ×ˢ S).indicator f (x + τ', τ')
      = (Ix T x).indicator (fun τ' => Φ x ^ 2 * G (x + τ', τ')) τ' := by
    intro x τ'
    by_cases h : τ' ∈ Ix T x
    · have h' : (x + τ', τ') ∈ S ×ˢ S := Set.mk_mem_prod (mem_Ix.mp h).1 (mem_Ix.mp h).2
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h, hf]
      simp
    · have h' : (x + τ', τ') ∉ S ×ˢ S := fun hh => h (mem_Ix.mpr ⟨hh.1, hh.2⟩)
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  calc ∫ q in S ×ˢ S, f q
      = ∫ q, (S ×ˢ S).indicator f q := (integral_indicator hSm).symm
    _ = ∫ z : ℝ × ℝ, (S ×ˢ S).indicator f (z.1 + z.2, z.2) :=
        (measurePreserving_shear.integral_comp hemb _).symm
    _ = ∫ x, ∫ τ', (S ×ˢ S).indicator f (x + τ', τ') := by
        rw [Measure.volume_eq_prod, integral_prod _ hcomp]
    _ = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp_rw [hpt x]
        rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]
lemma integrable_sq_mul_inner (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun x => Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ')) := by
  set S := Icc T (2 * T) with hS
  have hSm : MeasurableSet (S ×ˢ S) := measurableSet_Icc.prod measurableSet_Icc
  set f : ℝ × ℝ → ℝ := fun q => Φ (q.1 - q.2) ^ 2 * G q with hf
  have hfint : IntegrableOn f (S ×ˢ S) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn; fun_prop
  have hind : Integrable ((S ×ˢ S).indicator f) := (integrable_indicator_iff hSm).mpr hfint
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) :=
    shearHomeo.measurableEmbedding
  have hcomp : Integrable (fun z : ℝ × ℝ => (S ×ˢ S).indicator f (z.1 + z.2, z.2))
      (volume.prod volume) := by
    have := (measurePreserving_shear.integrable_comp_emb hemb).mpr hind
    rwa [Measure.volume_eq_prod] at this
  have hpt : ∀ x τ', (S ×ˢ S).indicator f (x + τ', τ')
      = (Ix T x).indicator (fun τ' => Φ x ^ 2 * G (x + τ', τ')) τ' := by
    intro x τ'
    by_cases h : τ' ∈ Ix T x
    · have h' : (x + τ', τ') ∈ S ×ˢ S := Set.mk_mem_prod (mem_Ix.mp h).1 (mem_Ix.mp h).2
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h, hf]
      simp
    · have h' : (x + τ', τ') ∉ S ×ˢ S := fun hh => h (mem_Ix.mpr ⟨hh.1, hh.2⟩)
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  have := hcomp.integral_prod_left
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  simp_rw [hpt x]
  rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]
lemma Ix_eq_empty (_hT : 0 ≤ T) {x : ℝ} (hx : T < |x|) : Ix T x = ∅ := by
  unfold Ix
  apply Set.Icc_eq_empty
  intro hle
  have h1 : T - x ≤ 2 * T := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
  have h2 : T ≤ 2 * T - x := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx; linarith
  · rw [abs_of_neg h] at hx; linarith
lemma Ix_le (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) :
    max (T - x) T ≤ min (2 * T - x) (2 * T) := by
  rw [abs_le] at hx
  simp only [max_le_iff, le_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma Ix_length {x : ℝ} :
    min (2 * T - x) (2 * T) - max (T - x) T = T - |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_neg h, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
end Shear
section CosIntegral
variable {T : ℝ}
end CosIntegral
section PairDecomp
variable {Φ : ℝ → ℝ} {T : ℝ}
end PairDecomp
section MVapply
variable {C : ℝ}
end MVapply
end PrimeSide
end Zeta23
end
end

-- Zeta23.Poisson.PaperFT
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
theorem paperFT_def (f : ℝ → ℂ) (z : ℂ) : paperFT f z = ∫ u : ℝ, f u * cexp (I * z * u) := rfl
theorem integral_const_mul_C (r : ℂ) (f : ℝ → ℂ) : (∫ a, r * f a) = r * ∫ a, f a :=
  integral_const_mul r f
theorem integral_mul_const_C (r : ℂ) (f : ℝ → ℂ) : (∫ a, f a * r) = (∫ a, f a) * r :=
  integral_mul_const r f
theorem paperFT_ofReal_eq_fourier (f : ℝ → ℂ) (s : ℝ) :
    paperFT f s = 𝓕 f (-s / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold paperFT
  congr 1 with u
  rw [smul_eq_mul, mul_comm (f u)]
  congr 1
  congr 1
  push_cast
  field_simp
theorem fourier_eq_paperFT (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = paperFT f (-(2 * π * w)) := by
  have := paperFT_ofReal_eq_fourier f (-(2 * π * w))
  push_cast at this ⊢
  rw [this]
  field_simp
theorem norm_cexp_I_mul (z : ℂ) (u : ℝ) : ‖cexp (I * z * u)‖ = Real.exp (-(z.im * u)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
theorem norm_cexp_I_mul_le {z : ℂ} {u Λ : ℝ} (hu : |u| ≤ Λ) :
    ‖cexp (I * z * u)‖ ≤ Real.exp (|z.im| * Λ) := by
  rw [norm_cexp_I_mul, Real.exp_le_exp]
  calc -(z.im * u) ≤ |z.im * u| := neg_le_abs _
    _ = |z.im| * |u| := abs_mul _ _
    _ ≤ |z.im| * Λ := by gcongr
theorem norm_paperFT_le {f : ℝ → ℂ} {Λ : ℝ} (hfi : Integrable f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖f u‖ := by
  rw [paperFT_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  by_cases hu : f u = 0
  · simp [hu]
  · rw [mul_comm]
    gcongr
    exact norm_cexp_I_mul_le (hsupp u hu)
theorem paperFT_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℂ) :
    paperFT (deriv f) z = -(I * z) * paperFT f z := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfd : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => cexp (I * z * u)) (I * z * cexp (I * z * x)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => I * z * u) (I * z * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul (I * z)
    simpa [mul_comm] using h1.cexp
  have hcv : Continuous (fun u : ℝ => cexp (I * z * u)) := by fun_prop
  have hcv' : Continuous (fun u : ℝ => I * z * cexp (I * z * u)) := by fun_prop
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f)
    (v := fun u : ℝ => cexp (I * z * u)) (u' := deriv f)
    (v' := fun x : ℝ => I * z * cexp (I * z * x))
    (fun x _ => hfd x) (fun x _ => hv x)
    ((hf.continuous.mul hcv').integrable_of_hasCompactSupport hsupp.mul_right)
    ((hf'.mul hcv).integrable_of_hasCompactSupport hsupp.deriv.mul_right)
    ((hf.continuous.mul hcv).integrable_of_hasCompactSupport hsupp.mul_right)
  have : (fun u : ℝ => f u * (I * z * cexp (I * z * u))) = fun u => (I * z) * (f u * cexp (I * z * u)) := by
    funext u; ring
  rw [this, integral_const_mul] at key
  have key' : I * z * paperFT f z = -paperFT (deriv f) z := by
    rw [paperFT_def, paperFT_def]; exact key
  linear_combination key'
theorem paperFT_deriv_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (z : ℂ) : paperFT (deriv (deriv f)) z = -z ^ 2 * paperFT f z := by
  have h1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rw [paperFT_deriv h1 hsupp.deriv, paperFT_deriv (hf.of_le (by norm_num)) hsupp]
  ring_nf
  rw [I_sq]
  ring
theorem hasCompactSupport_of_support_subset_abs {E : Type*} [Zero E] {f : ℝ → E} {Λ : ℝ}
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Λ) (b := Λ)) ?_
  intro u hu
  exact abs_le.mp (hsupp u hu)
theorem tsupport_subset_of_support_subset_abs {E : Type*} [Zero E] {f : ℝ → E} {Λ : ℝ}
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) : tsupport f ⊆ Icc (-Λ) Λ :=
  closure_minimal (fun u hu => abs_le.mp (hsupp u hu)) isClosed_Icc
theorem norm_paperFT_mul_sq_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv (deriv f) u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp2 : ∀ u, deriv (deriv f) u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f :=
      tsupport_deriv_subset (support_deriv_subset (Function.mem_support.mpr hu))
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv (deriv f)) :=
    (hf.deriv'.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv.deriv
  have := norm_paperFT_le hint hsupp2 z
  rw [paperFT_deriv_deriv hf hcs, norm_mul, norm_neg, norm_pow, mul_comm] at this
  exact this
end Zeta23
end

-- Zeta23.Taper.Basic
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
theorem TaperProfile.nonneg {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) (x : ℝ) : 0 ≤ ϱ x := by
  rw [← hϱ.eq_zero 0 le_rfl]
  rcases le_total 0 x with h | h
  · exact hϱ.monotone h
  · rw [hϱ.eq_zero x h, hϱ.eq_zero 0 le_rfl]
theorem TaperProfile.le_one {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) (x : ℝ) : ϱ x ≤ 1 := by
  rw [← hϱ.eq_one 1 le_rfl]
  rcases le_total x 1 with h | h
  · exact hϱ.monotone h
  · rw [hϱ.eq_one x h, hϱ.eq_one 1 le_rfl]
theorem TaperProfile.continuous {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) : Continuous ϱ :=
  hϱ.contDiff.continuous
namespace Taper
noncomputable def supDeriv (ϱ : ℝ → ℝ) : ℝ := ⨆ x : ℝ, |deriv ϱ x|
noncomputable def l1Deriv2 (ϱ : ℝ → ℝ) : ℝ := ∫ x : ℝ, |deriv (deriv ϱ) x|
noncomputable def cRho (ϱ : ℝ → ℝ) : ℝ :=
  4 * (⨆ x : ℝ, |deriv ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv ϱ) x|
theorem cRho_eq (ϱ : ℝ → ℝ) : cRho ϱ = 4 * supDeriv ϱ + 4 * l1Deriv2 ϱ := rfl
variable (ϱ : ℝ → ℝ) (L w : ℝ)
noncomputable def phi (u : ℝ) : ℝ := ϱ ((L / 2 - |u|) / w)
noncomputable def aConst : ℝ := L⁻¹ * ∫ u : ℝ, (phi ϱ L w u) ^ 2
noncomputable def bConst : ℝ := L⁻¹ * ∫ u : ℝ, (phi ϱ L w u) ^ 4
noncomputable def phiHat (z : ℂ) : ℂ := paperFT (fun u => (phi ϱ L w u : ℂ)) z
noncomputable def phiHatR (r : ℝ) : ℝ := (phiHat ϱ L w (r : ℂ)).re
noncomputable def Phi (z : ℂ) : ℂ := paperFT (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) z
noncomputable def PhiR (r : ℝ) : ℝ := (Phi ϱ L w (r : ℂ)).re
noncomputable def g (y : ℝ) : ℝ := Params.autocorr (fun u => (phi ϱ L w u) ^ 2) y
noncomputable def Aphi (y : ℝ) : ℝ := Params.autocorr (phi ϱ L w) y
noncomputable def psi (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (cRho ϱ / (w * r ^ 2)))
section Basic
variable {ϱ L w}
theorem phi_even (u : ℝ) : phi ϱ L w (-u) = phi ϱ L w u := by
  simp [phi, abs_neg]
theorem phi_nonneg (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phi ϱ L w u := hϱ.nonneg _
theorem phi_le_one (hϱ : TaperProfile ϱ) (u : ℝ) : phi ϱ L w u ≤ 1 := hϱ.le_one _
theorem phi_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phi ϱ L w u = 0 := by
  unfold phi
  apply hϱ.eq_zero
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith
theorem phi_eq_one (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : |u| ≤ L / 2 - w) :
    phi ϱ L w u = 1 := by
  unfold phi
  apply hϱ.eq_one
  rw [ge_iff_le, le_div_iff₀ hw]
  linarith
theorem phi_support_subset (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    Function.support (phi ϱ L w) ⊆ Icc (-(L / 2)) (L / 2) := by
  intro u hu
  rw [Function.mem_support] at hu
  by_contra h
  apply hu (phi_eq_zero hϱ hw _)
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact le_trans (by linarith) (neg_le_abs u)
  · exact le_trans (by linarith) (le_abs_self u)
theorem phi_hasCompactSupport (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    HasCompactSupport (phi ϱ L w) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (phi_support_subset hϱ hw)
theorem phi_eq_mul (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (u : ℝ) :
    phi ϱ L w u = ϱ ((L / 2 - u) / w) * ϱ ((L / 2 + u) / w) := by
  unfold phi
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, hϱ.eq_one ((L / 2 + u) / w), mul_one]
    rw [ge_iff_le, le_div_iff₀ hw]; linarith
  · rw [abs_of_nonpos h, hϱ.eq_one ((L / 2 - u) / w), one_mul]
    · ring_nf
    rw [ge_iff_le, le_div_iff₀ hw]; linarith
theorem phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 3 (phi ϱ L w) := by
  have : phi ϱ L w = fun u => ϱ ((L / 2 - u) / w) * ϱ ((L / 2 + u) / w) :=
    funext (phi_eq_mul hϱ hw hwL)
  rw [this]
  apply ContDiff.mul
  · exact hϱ.contDiff.comp (by fun_prop)
  · exact hϱ.contDiff.comp (by fun_prop)
theorem phi_continuous (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (phi ϱ L w) :=
  (phi_contDiff hϱ hw hwL).continuous
end Basic
end Taper
end Zeta23
end

-- Zeta23.Taper.Norms
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Taper
section Norms
variable {ϱ : ℝ → ℝ} {L w : ℝ}
private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {y : ℝ}
    (hd : DifferentiableAt ℝ f y) : 0 ≤ deriv f y := by
  have h := hd.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases lt_or_gt_of_ne (hx : x ≠ y) with hlt | hgt
  · rw [slope_def_field]
    have h := div_nonneg (show (0 : ℝ) ≤ f y - f x by linarith [hf hlt.le])
      (show (0 : ℝ) ≤ y - x by linarith)
    rwa [show (f y - f x) / (y - x) = (f x - f y) / (x - y) by
      rw [← neg_sub (f x) (f y), ← neg_sub x y, neg_div_neg_eq]] at h
  · rw [slope_def_field]
    exact div_nonneg (by linarith [hf hgt.le]) (by linarith)
private lemma rho_differentiable (hϱ : TaperProfile ϱ) : Differentiable ℝ ϱ :=
  hϱ.contDiff.differentiable (by norm_num)
private lemma deriv_phi_pos (hϱ : TaperProfile ϱ) (_hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (phi ϱ L w) u = -(deriv ϱ ((L / 2 - u) / w) / w) := by
  have hev : phi ϱ L w =ᶠ[nhds u] (fun v => ϱ ((L / 2 - v) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    unfold phi
    rw [abs_of_pos hv]
  rw [hev.deriv_eq]
  have hg : HasDerivAt (fun v : ℝ => (L / 2 - v) / w) (-1 / w) u := by
    have h1 : HasDerivAt (fun v : ℝ => L / 2 - v) (-1) u := (hasDerivAt_id u).const_sub (L / 2)
    exact h1.div_const w
  have hϱd : HasDerivAt ϱ (deriv ϱ ((L / 2 - u) / w)) ((L / 2 - u) / w) :=
    (rho_differentiable hϱ _).hasDerivAt
  have hcomp : HasDerivAt (fun v : ℝ => ϱ ((L / 2 - v) / w))
      (deriv ϱ ((L / 2 - u) / w) * (-1 / w)) u := hϱd.comp u hg
  rw [hcomp.deriv]
  ring
private lemma integral_abs_deriv_eq_two {F : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : ContDiff ℝ 1 F) (heven : ∀ u, F (-u) = F u)
    (hnonpos : ∀ u : ℝ, 0 < u → deriv F u ≤ 0)
    (hsupp : ∀ u : ℝ, L / 2 ≤ |u| → F u = 0) (hF0 : F 0 = 1) :
    ∫ u, |deriv F u| = 2 := by
  have hdcont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hodd : ∀ u : ℝ, deriv F (-u) = -(deriv F u) := by
    intro u
    have h1 : deriv (fun x : ℝ => F (-x)) u = -deriv F (-u) := deriv_comp_neg F u
    have h2 : (fun x : ℝ => F (-x)) = F := funext heven
    rw [h2] at h1
    linarith
  have hzero_out : ∀ u : ℝ, L / 2 < |u| → deriv F u = 0 := by
    intro u hu
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : F =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact hsupp v (le_of_lt hv)
    rw [hev.deriv_eq]
    simp
  have heqIcc : ∫ u, |deriv F u| = ∫ u in Icc (-(L / 2)) (L / 2), |deriv F u| := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have : L / 2 < |u| := by
      rcases hu with h | h
      · calc L / 2 < -u := by linarith
          _ ≤ |u| := neg_le_abs u
      · calc L / 2 < u := h
          _ ≤ |u| := le_abs_self u
    rw [hzero_out u this, abs_zero]
  have hIccIoc : ∫ u in Icc (-(L / 2)) (L / 2), |deriv F u|
      = ∫ u in (-(L / 2))..(L / 2), |deriv F u| := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u => |deriv F u|) MeasureTheory.volume a b :=
    fun a b => (hdcont.abs).intervalIntegrable a b
  have hsplit : ∫ u in (-(L / 2))..(L / 2), |deriv F u|
      = (∫ u in (-(L / 2))..(0 : ℝ), |deriv F u|) + ∫ u in (0 : ℝ)..(L / 2), |deriv F u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hright : ∫ u in (0 : ℝ)..(L / 2), |deriv F u| = 1 := by
    have habs : ∫ u in (0 : ℝ)..(L / 2), |deriv F u|
        = ∫ u in (0 : ℝ)..(L / 2), -(deriv F u) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
        (by linarith)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      exact abs_of_nonpos (hnonpos u hu.1)
    rw [habs, intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hF.differentiable (by norm_num)).differentiableAt) (hdcont.intervalIntegrable _ _)]
    rw [hsupp (L / 2) (by rw [abs_of_pos (by linarith)]), hF0]
    ring
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ), |deriv F u|
      = ∫ u in (0 : ℝ)..(L / 2), |deriv F u| := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |deriv F u|)
    have h2 : (∫ x in (0 : ℝ)..(L / 2), |deriv F (-x)|)
        = ∫ x in (0 : ℝ)..(L / 2), |deriv F x| := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hodd, abs_neg]
    rw [← h2, h1]
    norm_num
  rw [heqIcc, hIccIoc, hsplit, hleft, hright]
  ring
theorem integral_abs_deriv_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (phi ϱ L w) u| = 2 := by
  refine integral_abs_deriv_eq_two (by linarith) ((phi_contDiff hϱ hw hwL).of_le (by norm_num))
    phi_even (fun u hu => ?_) (fun u hu => phi_eq_zero hϱ hw hu) (phi_eq_one hϱ hw (by
      rw [abs_zero]; linarith))
  rw [deriv_phi_pos hϱ hw hu]
  have h1 : 0 ≤ deriv ϱ ((L / 2 - u) / w) :=
    deriv_nonneg_of_monotone hϱ.monotone (rho_differentiable hϱ _)
  have h2 : 0 ≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg h1 hw.le
  linarith
theorem integral_abs_deriv_phi_sq (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (fun u => phi ϱ L w u ^ 2) u| = 2 := by
  have hφ1 : ContDiff ℝ 1 (phi ϱ L w) := (phi_contDiff hϱ hw hwL).of_le (by norm_num)
  have hderiv_sq : ∀ u : ℝ, deriv (fun u => phi ϱ L w u ^ 2) u
      = 2 * phi ϱ L w u * deriv (phi ϱ L w) u := by
    intro u
    have hd : HasDerivAt (phi ϱ L w) (deriv (phi ϱ L w) u) u :=
      ((hφ1.differentiable (by norm_num)) u).hasDerivAt
    have hpow : HasDerivAt (fun v => phi ϱ L w v ^ 2)
        ((2 : ℕ) * phi ϱ L w u ^ (2 - 1) * deriv (phi ϱ L w) u) u := hd.pow 2
    rw [hpow.deriv]
    norm_num
  refine integral_abs_deriv_eq_two (L := L) (by linarith) (hφ1.pow 2)
    (fun u => by rw [phi_even]) (fun u hu => ?_) (fun u hu => by
      rw [phi_eq_zero hϱ hw hu]; ring) (by
      rw [phi_eq_one hϱ hw (by rw [abs_zero]; linarith)]; ring)
  rw [hderiv_sq u]
  have h1 : 0 ≤ phi ϱ L w u := phi_nonneg hϱ u
  have h2 : deriv (phi ϱ L w) u ≤ 0 := by
    rw [deriv_phi_pos hϱ hw hu]
    have := deriv_nonneg_of_monotone hϱ.monotone
      (rho_differentiable hϱ ((L / 2 - u) / w))
    have h3 : 0 ≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg this hw.le
    linarith
  nlinarith
private lemma derivRho_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact hϱ.eq_zero v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp
private lemma derivRho_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact hϱ.eq_one v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp
private lemma derivRho2_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact derivRho_zero_left hϱ hv
  rw [hev.deriv_eq]
  simp
private lemma derivRho2_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact derivRho_zero_right hϱ hv
  rw [hev.deriv_eq]
  simp
private lemma derivRho_continuous (hϱ : TaperProfile ϱ) : Continuous (deriv ϱ) :=
  hϱ.contDiff.continuous_deriv (by norm_num)
private lemma bddAbove_abs_derivRho (hϱ : TaperProfile ϱ) :
    BddAbove (Set.range fun x => |deriv ϱ x|) := by
  have hcs : HasCompactSupport (deriv ϱ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hx (derivRho_zero_left hϱ h)
    · exact hx (derivRho_zero_right hϱ h)
  exact (derivRho_continuous hϱ).abs.bddAbove_range_of_hasCompactSupport
    (hcs.comp_left (g := fun t => |t|) abs_zero)
private lemma abs_derivRho_le (hϱ : TaperProfile ϱ) (y : ℝ) : |deriv ϱ y| ≤ supDeriv ϱ :=
  le_ciSup (bddAbove_abs_derivRho hϱ) y
private lemma supDeriv_nonneg (hϱ : TaperProfile ϱ) : 0 ≤ supDeriv ϱ :=
  le_trans (abs_nonneg _) (abs_derivRho_le hϱ 0)
private lemma l1Deriv2_nonneg (ϱ : ℝ → ℝ) : 0 ≤ l1Deriv2 ϱ :=
  MeasureTheory.integral_nonneg fun _ => abs_nonneg _
private lemma deriv_phi_odd (_hϱ : TaperProfile ϱ) (v : ℝ) :
    deriv (phi ϱ L w) (-v) = -(deriv (phi ϱ L w) v) := by
  have h1 : deriv (fun x : ℝ => phi ϱ L w (-x)) v = -deriv (phi ϱ L w) (-v) :=
    deriv_comp_neg _ _
  have h2 : (fun x : ℝ => phi ϱ L w (-x)) = phi ϱ L w := funext fun x => phi_even x
  rw [h2] at h1
  linarith
theorem abs_deriv_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) (u : ℝ) :
    |deriv (phi ϱ L w) u| ≤ supDeriv ϱ / w := by
  have key : ∀ v : ℝ, 0 < v → |deriv (phi ϱ L w) v| ≤ supDeriv ϱ / w := by
    intro v hv
    rw [deriv_phi_pos hϱ hw hv, abs_neg, abs_div, abs_of_pos hw]
    gcongr
    exact abs_derivRho_le hϱ _
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have heq : deriv (phi ϱ L w) u = -(deriv (phi ϱ L w) (-u)) := by
      have := deriv_phi_odd hϱ (L := L) (w := w) (-u)
      rwa [neg_neg] at this
    rw [heq, abs_neg]
    exact key (-u) (by linarith)
  · subst hu
    have h0 : deriv (phi ϱ L w) 0 = 0 := by
      have := deriv_phi_odd hϱ (L := L) (w := w) 0
      rw [neg_zero] at this
      linarith
    rw [h0, abs_zero]
    have := supDeriv_nonneg hϱ
    positivity
  · exact key u hu
private lemma deriv2_phi_pos (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (phi ϱ L w)) u = deriv (deriv ϱ) ((L / 2 - u) / w) / w ^ 2 := by
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun v => -(deriv ϱ ((L / 2 - v) / w) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact deriv_phi_pos hϱ hw hv
  rw [hev.deriv_eq]
  have hg : HasDerivAt (fun v : ℝ => (L / 2 - v) / w) (-1 / w) u := by
    have h1 : HasDerivAt (fun v : ℝ => L / 2 - v) (-1) u := (hasDerivAt_id u).const_sub (L / 2)
    exact h1.div_const w
  have hd2 : HasDerivAt (deriv ϱ) (deriv (deriv ϱ) ((L / 2 - u) / w)) ((L / 2 - u) / w) :=
    ((hϱ.contDiff.deriv' (n := 2)).differentiable (by norm_num) _).hasDerivAt
  have hcomp0 : HasDerivAt ((deriv ϱ) ∘ fun v : ℝ => (L / 2 - v) / w)
      (deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w)) u := hd2.comp u hg
  have hcomp : HasDerivAt (fun v : ℝ => deriv ϱ ((L / 2 - v) / w))
      (deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w)) u := hcomp0
  have hneg : HasDerivAt (fun v : ℝ => -(deriv ϱ ((L / 2 - v) / w) / w))
      (-(deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w) / w)) u := (hcomp.div_const w).neg
  rw [hneg.deriv]
  field_simp
private lemma integral_abs_eq_two_mul {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hcont : Continuous G)
    (habs_even : ∀ u, |G (-u)| = |G u|) (hzero : ∀ u : ℝ, L / 2 < |u| → G u = 0) :
    ∫ u, |G u| = 2 * ∫ u in (0 : ℝ)..(L / 2), |G u| := by
  have heqIcc : ∫ u, |G u| = ∫ u in Icc (-(L / 2)) (L / 2), |G u| := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L / 2 < |u| := by
      rcases hu with h | h
      · calc L / 2 < -u := by linarith
          _ ≤ |u| := neg_le_abs u
      · calc L / 2 < u := h
          _ ≤ |u| := le_abs_self u
    rw [hzero u habs, abs_zero]
  have hIccIoc : ∫ u in Icc (-(L / 2)) (L / 2), |G u|
      = ∫ u in (-(L / 2))..(L / 2), |G u| := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u => |G u|) MeasureTheory.volume a b :=
    fun a b => (hcont.abs).intervalIntegrable a b
  have hsplit : ∫ u in (-(L / 2))..(L / 2), |G u|
      = (∫ u in (-(L / 2))..(0 : ℝ), |G u|) + ∫ u in (0 : ℝ)..(L / 2), |G u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ), |G u| = ∫ u in (0 : ℝ)..(L / 2), |G u| := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |G u|)
    have h2 : (∫ x in (0 : ℝ)..(L / 2), |G (-x)|) = ∫ x in (0 : ℝ)..(L / 2), |G x| :=
      intervalIntegral.integral_congr fun x _ => habs_even x
    rw [← h2, h1]
    norm_num
  rw [heqIcc, hIccIoc, hsplit, hleft]
  ring
private lemma deriv_phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (deriv (phi ϱ L w)) :=
  (phi_contDiff hϱ hw hwL).deriv' (n := 2)
private lemma deriv2_phi_even (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (v : ℝ) :
    deriv (deriv (phi ϱ L w)) (-v) = deriv (deriv (phi ϱ L w)) v := by
  have h1 : deriv (fun x : ℝ => deriv (phi ϱ L w) (-x)) v
      = -deriv (deriv (phi ϱ L w)) (-v) := deriv_comp_neg _ _
  have h2 : (fun x : ℝ => deriv (phi ϱ L w) (-x)) = fun x => -(deriv (phi ϱ L w) x) :=
    funext (deriv_phi_odd hϱ)
  rw [h2] at h1
  have h3 : deriv (fun x : ℝ => -(deriv (phi ϱ L w) x)) v
      = -(deriv (deriv (phi ϱ L w)) v) :=
    ((((deriv_phi_contDiff hϱ hw hwL).differentiable (by norm_num)) v).hasDerivAt.neg).deriv
  rw [h3] at h1
  linarith
private lemma deriv2_phi_zero_out (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ}
    (hu : L / 2 < |u|) : deriv (deriv (phi ϱ L w)) u = 0 := by
  have hopen : IsOpen {v : ℝ | L / 2 < |v|} := isOpen_lt continuous_const continuous_abs
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    have hφ0 : phi ϱ L w =ᶠ[nhds v] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hv] with x hx
      exact phi_eq_zero hϱ hw (le_of_lt hx)
    rw [hφ0.deriv_eq]
    simp
  rw [hev.deriv_eq]
  simp
theorem integral_abs_deriv2_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (phi ϱ L w)) u| = 2 * l1Deriv2 ϱ / w := by
  have hL : (0 : ℝ) < L := by linarith
  have hcont2 : Continuous (deriv (deriv (phi ϱ L w))) :=
    (deriv_phi_contDiff hϱ hw hwL).continuous_deriv (by norm_num)
  rw [integral_abs_eq_two_mul hL hcont2
    (fun u => by rw [deriv2_phi_even hϱ hw hwL]) (fun u hu => deriv2_phi_zero_out hϱ hw hu)]
  have hcongr : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv (phi ϱ L w)) u|
      = ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
      (by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [deriv2_phi_pos hϱ hw hu.1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
  rw [hcongr]
  have hsub1 : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2
      = ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)| / w ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := L / 2)
      (fun y => |deriv (deriv ϱ) (y / w)| / w ^ 2) (L / 2)
    simpa using h
  rw [hsub1]
  have hdiv : ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)| / w ^ 2
      = (∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)|) / w ^ 2 :=
    intervalIntegral.integral_div _ _
  rw [hdiv]
  have hsub2 : ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)|
      = w * ∫ y in (0 : ℝ)..(L / (2 * w)), |deriv (deriv ϱ) y| := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := L / 2)
      (f := fun y => |deriv (deriv ϱ) y|) (ne_of_gt hw)
    rw [h, smul_eq_mul]
    norm_num [div_div]
  rw [hsub2]
  have hfull : ∫ y in (0 : ℝ)..(L / (2 * w)), |deriv (deriv ϱ) y| = l1Deriv2 ϱ := by
    have hone : (1 : ℝ) ≤ L / (2 * w) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    unfold l1Deriv2
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm.symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [derivRho2_zero_left hϱ h, abs_zero]
    · rw [derivRho2_zero_right hϱ (by linarith), abs_zero]
  rw [hfull]
  field_simp
theorem integral_abs_deriv2_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u| ≤ cRho ϱ / w := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hφ := phi_contDiff hϱ hw0 hwL
  have hφd : Differentiable ℝ (phi ϱ L w) := hφ.differentiable (by norm_num)
  have hφ'c : ContDiff ℝ 2 (deriv (phi ϱ L w)) := deriv_phi_contDiff hϱ hw0 hwL
  have hφ'd : Differentiable ℝ (deriv (phi ϱ L w)) := hφ'c.differentiable (by norm_num)
  have hφ'cont : Continuous (deriv (phi ϱ L w)) := hφ'c.continuous
  have hφ''cont : Continuous (deriv (deriv (phi ϱ L w))) := hφ'c.continuous_deriv (by norm_num)
  have hφcs := phi_hasCompactSupport hϱ (L := L) hw0
  have hφ'cs : HasCompactSupport (deriv (phi ϱ L w)) := hφcs.deriv
  have hφ''cs : HasCompactSupport (deriv (deriv (phi ϱ L w))) := hφ'cs.deriv
  have hsq1 : deriv (fun v => phi ϱ L w v ^ 2)
      = fun v => 2 * phi ϱ L w v * deriv (phi ϱ L w) v := by
    funext v
    have hd : HasDerivAt (phi ϱ L w) (deriv (phi ϱ L w) v) v := (hφd v).hasDerivAt
    have hpow : HasDerivAt (fun x => phi ϱ L w x ^ 2)
        ((2 : ℕ) * phi ϱ L w v ^ (2 - 1) * deriv (phi ϱ L w) v) v := hd.pow 2
    rw [hpow.deriv]
    norm_num
  have hid : ∀ u : ℝ, deriv (deriv (fun v => phi ϱ L w v ^ 2)) u
      = 2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u
        + 2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u := by
    intro u
    rw [hsq1]
    have h1 : HasDerivAt (fun v => 2 * phi ϱ L w v) (2 * deriv (phi ϱ L w) u) u :=
      (hφd u).hasDerivAt.const_mul 2
    have h2 : HasDerivAt (deriv (phi ϱ L w)) (deriv (deriv (phi ϱ L w)) u) u :=
      (hφ'd u).hasDerivAt
    have h3 : HasDerivAt (fun v => 2 * phi ϱ L w v * deriv (phi ϱ L w) v)
        (2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u
          + 2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u) u := by
      exact h1.mul h2
    rw [h3.deriv]
  have hint_absphi' : MeasureTheory.Integrable (fun u => |deriv (phi ϱ L w) u|) :=
    (hφ'cont.abs).integrable_of_hasCompactSupport
      (hφ'cs.comp_left (g := fun t => |t|) abs_zero)
  have hint_absphi'' : MeasureTheory.Integrable (fun u => |deriv (deriv (phi ϱ L w)) u|) :=
    (hφ''cont.abs).integrable_of_hasCompactSupport
      (hφ''cs.comp_left (g := fun t => |t|) abs_zero)
  have hφsqc : ContDiff ℝ 3 (fun v => phi ϱ L w v ^ 2) := hφ.pow 2
  have hφsq''cont : Continuous (deriv (deriv (fun v => phi ϱ L w v ^ 2))) :=
    (hφsqc.deriv' (n := 2)).continuous_deriv (by norm_num)
  have hφsqcs : HasCompactSupport (fun v => phi ϱ L w v ^ 2) :=
    hφcs.comp_left (g := fun t => t ^ 2) (by norm_num)
  have hφsq''cs : HasCompactSupport (deriv (deriv (fun v => phi ϱ L w v ^ 2))) :=
    hφsqcs.deriv.deriv
  have hint_lhs : MeasureTheory.Integrable
      (fun u => |deriv (deriv (fun v => phi ϱ L w v ^ 2)) u|) :=
    (hφsq''cont.abs).integrable_of_hasCompactSupport
      (hφsq''cs.comp_left (g := fun t => |t|) abs_zero)
  have hmaj : MeasureTheory.Integrable
      (fun u => 2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u|
        + 2 * |deriv (deriv (phi ϱ L w)) u|) :=
    (hint_absphi'.const_mul _).add (hint_absphi''.const_mul 2)
  calc ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u|
      ≤ ∫ u, (2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u|
          + 2 * |deriv (deriv (phi ϱ L w)) u|) := by
        refine MeasureTheory.integral_mono hint_lhs hmaj fun u => ?_
        rw [hid u]
        have hsup := abs_deriv_phi_le hϱ hw0 hwL u
        have h1 : |2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u|
            ≤ 2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u| := by
          rw [abs_mul, abs_mul]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          have habs0 : (0 : ℝ) ≤ |deriv (phi ϱ L w) u| := abs_nonneg _
          have := mul_le_mul_of_nonneg_right hsup habs0
          nlinarith
        have h2 : |2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u|
            ≤ 2 * |deriv (deriv (phi ϱ L w)) u| := by
          rw [abs_mul, abs_mul]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          have hφ01 : |phi ϱ L w u| ≤ 1 := by
            rw [abs_of_nonneg (phi_nonneg hϱ u)]
            exact phi_le_one hϱ u
          have habs0 : (0 : ℝ) ≤ |deriv (deriv (phi ϱ L w)) u| := abs_nonneg _
          nlinarith
        exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    _ = 2 * (supDeriv ϱ / w) * (∫ u, |deriv (phi ϱ L w) u|)
        + 2 * ∫ u, |deriv (deriv (phi ϱ L w)) u| := by
        rw [MeasureTheory.integral_add (hint_absphi'.const_mul _) (hint_absphi''.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = 2 * (supDeriv ϱ / w) * 2 + 2 * (2 * l1Deriv2 ϱ / w) := by
        rw [integral_abs_deriv_phi hϱ hw0 hwL, integral_abs_deriv2_phi hϱ hw0 hwL]
    _ = cRho ϱ / w := by
        rw [cRho_eq]
        field_simp
        ring
theorem four_le_cRho (hϱ : TaperProfile ϱ) : 4 ≤ cRho ϱ := by
  have hl1 := l1Deriv2_nonneg ϱ
  have hftc : ∫ y in (0 : ℝ)..1, deriv ϱ y = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => rho_differentiable hϱ x)
      ((derivRho_continuous hϱ).intervalIntegrable _ _)]
    rw [hϱ.eq_one 1 le_rfl, hϱ.eq_zero 0 le_rfl]
    ring
  have hone : (1 : ℝ) ≤ supDeriv ϱ := by
    have hle : ∫ y in (0 : ℝ)..1, deriv ϱ y ≤ ∫ y in (0 : ℝ)..1, supDeriv ϱ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((derivRho_continuous hϱ).intervalIntegrable _ _) intervalIntegrable_const
        fun x _ => ?_
      exact le_trans (le_abs_self _) (abs_derivRho_le hϱ x)
    rw [hftc] at hle
    simpa using hle
  rw [cRho_eq]
  linarith
end Norms
section AB
variable {ϱ : ℝ → ℝ} {L w : ℝ}
private lemma L_pos (hw : 0 < w) (hwL : 2 * w ≤ L) : (0 : ℝ) < L := by linarith
private lemma integrable_phi_pow (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun u => phi ϱ L w u ^ n) :=
  ((phi_continuous hϱ hw hwL).pow n).integrable_of_hasCompactSupport
    ((phi_hasCompactSupport hϱ hw).comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))
theorem bConst_le_aConst (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    bConst ϱ L w ≤ aConst ϱ L w := by
  have hL := L_pos hw hwL
  unfold bConst aConst
  have hmono : ∫ u : ℝ, phi ϱ L w u ^ 4 ≤ ∫ u : ℝ, phi ϱ L w u ^ 2 := by
    refine MeasureTheory.integral_mono (integrable_phi_pow hϱ hw hwL (by norm_num))
      (integrable_phi_pow hϱ hw hwL (by norm_num)) fun u => ?_
    have h0 := phi_nonneg hϱ (L := L) (w := w) u
    have h1 := phi_le_one hϱ (L := L) (w := w) u
    have hp2 : phi ϱ L w u ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have hp2n : (0 : ℝ) ≤ phi ϱ L w u ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hp2 hp2n]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)
theorem aConst_le_one (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    aConst ϱ L w ≤ 1 := by
  have hL := L_pos hw hwL
  unfold aConst
  have hsupp : ∀ u ∉ Icc (-(L / 2)) (L / 2), phi ϱ L w u ^ 2 = 0 := by
    intro u hu
    have : phi ϱ L w u = 0 := by
      apply phi_eq_zero hϱ hw
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · calc L / 2 ≤ -u := by linarith
          _ ≤ |u| := neg_le_abs u
      · calc L / 2 ≤ u := by linarith
          _ ≤ |u| := le_abs_self u
    rw [this]
    ring
  have heq : ∫ u : ℝ, phi ϱ L w u ^ 2 = ∫ u in Icc (-(L / 2)) (L / 2), phi ϱ L w u ^ 2 :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hle : ∫ u in Icc (-(L / 2)) (L / 2), phi ϱ L w u ^ 2
      ≤ ∫ u in Icc (-(L / 2)) (L / 2), (1 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on
      ((integrable_phi_pow hϱ hw hwL (by norm_num)).integrableOn)
      (MeasureTheory.integrableOn_const (by simp)) measurableSet_Icc fun u _ => ?_
    have h0 := phi_nonneg hϱ (L := L) (w := w) u
    have h1 := phi_le_one hϱ (L := L) (w := w) u
    nlinarith
  have hvol : ∫ u in Icc (-(L / 2)) (L / 2), (1 : ℝ) = L := by
    rw [MeasureTheory.setIntegral_const]
    rw [MeasureTheory.measureReal_def, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    rw [smul_eq_mul, mul_one]
    ring
  calc L⁻¹ * ∫ u : ℝ, phi ϱ L w u ^ 2 ≤ L⁻¹ * L := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (le_trans hle (le_of_eq hvol)) (by positivity)
    _ = 1 := inv_mul_cancel₀ hL.ne'
end AB
end Taper
end Zeta23
end

-- Zeta23.Taper.Strip
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Taper
section HfPhi
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun u => (f u : ℂ)) = fun u => ((deriv f u : ℝ) : ℂ) := by
  funext u
  exact ((hf u).hasDerivAt.ofReal_comp).deriv
end HfPhi
end Taper
end Zeta23
end

-- Zeta23.Taper.Decay
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Taper
section GBounds
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem volume_Icc_inter_shift (M y : ℝ) :
    (volume (Icc (-M) M ∩ Icc (-M - y) (M - y))).toReal = max (2 * M - |y|) 0 := by
  rw [Icc_inter_Icc, Real.volume_Icc, ENNReal.toReal_ofReal']
  congr 1
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
theorem integrable_indicator_Icc_inter (M y : ℝ) :
    Integrable ((Icc (-M) M ∩ Icc (-M - y) (M - y)).indicator (1 : ℝ → ℝ)) := by
  rw [Icc_inter_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((integrableOn_const_iff).mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
theorem autocorr_le_of_support (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u, 0 ≤ v u) (h1 : ∀ u, v u ≤ 1)
    (hz : ∀ u, M ≤ |u| → v u = 0) (y : ℝ) :
    Params.autocorr v y ≤ max (2 * M - |y|) 0 := by
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u, v u * v (u + y) ≤ S.indicator 1 u := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply]
      exact mul_le_one₀ (h1 u) (h0 _) (h1 _)
    · rw [indicator_of_notMem hu]
      simp only [hS, mem_inter_iff, mem_Icc, not_and_or, not_le] at hu
      rcases hu with (hu | hu) | (hu | hu)
      · rw [hz u (by linarith [neg_le_abs u]), zero_mul]
      · rw [hz u (by linarith [le_abs_self u]), zero_mul]
      · rw [hz (u + y) (by linarith [neg_le_abs (u + y)]), mul_zero]
      · rw [hz (u + y) (by linarith [le_abs_self (u + y)]), mul_zero]
  calc ∫ u, v u * v (u + y) ≤ ∫ u, S.indicator 1 u :=
        integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (h0 _) (h0 _))
          (integrable_indicator_Icc_inter M y) (ae_of_all _ hle)
    _ = (volume S).toReal := integral_indicator_one hSm
    _ = max (2 * M - |y|) 0 := volume_Icc_inter_shift M y
theorem le_autocorr_of_plateau (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u, 0 ≤ v u)
    (hp : ∀ u, |u| ≤ M → v u = 1) {y : ℝ} (hint : Integrable fun u => v u * v (u + y)) :
    max (2 * M - |y|) 0 ≤ Params.autocorr v y := by
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u, S.indicator 1 u ≤ v u * v (u + y) := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply]
      simp only [hS, mem_inter_iff, mem_Icc] at hu
      rw [hp u (abs_le.mpr ⟨hu.1.1, hu.1.2⟩), hp (u + y) (abs_le.mpr ⟨by linarith, by linarith⟩),
        mul_one]
    · rw [indicator_of_notMem hu]
      exact mul_nonneg (h0 _) (h0 _)
  calc max (2 * M - |y|) 0 = (volume S).toReal := (volume_Icc_inter_shift M y).symm
    _ = ∫ u, S.indicator 1 u := (integral_indicator_one hSm).symm
    _ ≤ ∫ u, v u * v (u + y) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u)
          hint (ae_of_all _ hle)
theorem phi_sq_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) (hu : L / 2 ≤ |u|) :
    phi ϱ L w u ^ 2 = 0 := by
  rw [phi_eq_zero hϱ hw hu, zero_pow two_ne_zero]
theorem integrable_phi_mul_shift (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    Integrable fun u => phi ϱ L w u * phi ϱ L w (u + y) := by
  have hc := phi_continuous hϱ hw hwL
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  rw [phi_eq_zero hϱ hw ?_, zero_mul]
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]
theorem integrable_phi_sq_mul_shift (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    Integrable fun u => phi ϱ L w u ^ 2 * phi ϱ L w (u + y) ^ 2 := by
  have hc := phi_continuous hϱ hw hwL
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  rw [phi_sq_eq_zero hϱ hw u ?_, zero_mul]
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]
theorem g_ge (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    max (L - 2 * w - |y|) 0 ≤ g ϱ L w y := by
  have h := le_autocorr_of_plateau (fun u => phi ϱ L w u ^ 2) (M := L / 2 - w)
    (fun u => sq_nonneg _) (fun u hu => by rw [phi_eq_one hϱ hw hu, one_pow])
    (integrable_phi_sq_mul_shift hϱ hw hwL y)
  rw [show 2 * (L / 2 - w) = L - 2 * w by ring] at h
  exact h
theorem g_le_Aphi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    g ϱ L w y ≤ Aphi ϱ L w y := by
  unfold g Aphi Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integrable_phi_mul_shift hϱ hw hwL y) (ae_of_all _ fun u => ?_)
  have h0 := phi_nonneg (L := L) (w := w) hϱ
  have h1 := phi_le_one (L := L) (w := w) hϱ
  exact mul_le_mul (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero)
    (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero) (sq_nonneg _) (h0 _)
theorem Aphi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) (y : ℝ) :
    Aphi ϱ L w y ≤ max (L - |y|) 0 := by
  have h := autocorr_le_of_support (phi ϱ L w) (M := L / 2) (phi_nonneg hϱ) (phi_le_one hϱ)
    (fun u hu => phi_eq_zero hϱ hw hu) y
  rw [show 2 * (L / 2) = L by ring] at h
  exact h
theorem g_nonneg (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    0 ≤ g ϱ L w y :=
  le_trans (le_max_right _ _) (g_ge hϱ hw hwL y)
end GBounds
section Psi
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem norm_paperFT_mul_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv f u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp1 : ∀ u, deriv f u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f := support_deriv_subset (Function.mem_support.mpr hu)
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv
  have := norm_paperFT_le hint hsupp1 z
  rw [paperFT_deriv hf hcs, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    mul_comm] at this
  exact this
theorem psi_nonneg (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    0 ≤ psi ϱ L w r := by
  have hL : 0 ≤ L := by linarith
  have hc : 0 ≤ cRho ϱ := le_trans (by norm_num) (four_le_cRho hϱ)
  unfold psi
  split_ifs with hr
  · exact hL
  · exact le_min hL (le_min (by positivity) (by positivity))
theorem psi_le_L (_hϱ : TaperProfile ϱ) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r ≤ L := by
  unfold psi
  split_ifs with hr
  · exact le_rfl
  · exact min_le_left _ _
theorem psi_mul_abs_le (_hϱ : TaperProfile ϱ) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r * |r| ≤ 2 := by
  unfold psi
  split_ifs with hr
  · simp [hr]
  · have hra : 0 < |r| := abs_pos.mpr hr
    rw [← le_div_iff₀ hra]
    exact (min_le_right _ _).trans (min_le_left _ _)
theorem psi_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r * r ^ 2 ≤ cRho ϱ / w := by
  have hw0 : 0 < w := by linarith
  have hc : 0 ≤ cRho ϱ := le_trans (by norm_num) (four_le_cRho hϱ)
  unfold psi
  split_ifs with hr
  · simp [hr]; positivity
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [← le_div_iff₀ hr2, div_div, mul_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)
theorem psi_abs (r : ℝ) : psi ϱ L w |r| = psi ϱ L w r := by
  unfold psi
  simp only [abs_eq_zero, abs_abs, sq_abs]
theorem psi_measurable : Measurable (psi ϱ L w) := by
  have h1 : Measurable (fun r : ℝ => min L (min (2 / |r|) (cRho ϱ / (w * r ^ 2)))) :=
    measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  have : psi ϱ L w = Set.piecewise {(0:ℝ)} (fun _ => L) (fun r => min L (min (2 / |r|) (cRho ϱ / (w * r ^ 2)))) := by
    funext r
    unfold psi
    by_cases hr : r = 0
    · rw [if_pos hr, Set.piecewise_eq_of_mem _ _ _ (by simp [hr])]
    · rw [if_neg hr, Set.piecewise_eq_of_notMem _ _ _ (by simp [hr])]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const h1
theorem psi_le_rpow_neg_two (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psi ϱ L w r ≤ cRho ϱ / w * r ^ (-2:ℝ) := by
  have h := psi_mul_sq_le hϱ hw hwL r
  rw [Real.rpow_neg hr.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h
private noncomputable def plateauMaj (a b : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => a) r
    + b * ((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))
private theorem tail_indicator_integrable :
    Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
private theorem plateauMaj_integrable (a b : ℝ) : Integrable (plateauMaj a b) :=
  ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))).add
    ((tail_indicator_integrable.add tail_indicator_integrable.comp_neg).const_mul _)
private theorem integral_plateauMaj (a b : ℝ) : ∫ r, plateauMaj a b r = 2 * a + 2 * b := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => a)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 := tail_indicator_integrable
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.comp_neg
  have e1 : ∫ r, (Icc (-1:ℝ) 1).indicator (fun _ => a) r = 2 * a := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have e2 : ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r = 1 := by
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have e3 : ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r) = 1 := by
    rw [MeasureTheory.integral_neg_eq_self ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) volume]
    exact e2
  have h23 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.add h3
  unfold plateauMaj
  calc ∫ r, ((Icc (-1:ℝ) 1).indicator (fun _ => a) r
        + b * ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)))
      = (∫ r, (Icc (-1:ℝ) 1).indicator (fun _ => a) r)
        + ∫ r, b * ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
        integral_add h1 (h23.const_mul _)
    _ = 2 * a + b * ((∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r)
          + ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := by
        rw [e1, integral_const_mul]
        congr 2
        exact integral_add h2 h3
    _ = 2 * a + 2 * b := by rw [e2, e3]; ring
private noncomputable abbrev psiMaj (ϱ : ℝ → ℝ) (L w : ℝ) : ℝ → ℝ := plateauMaj L (cRho ϱ / w)
private theorem psiMaj_integrable : Integrable (psiMaj ϱ L w) := plateauMaj_integrable _ _
private theorem psi_le_psiMaj (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r ≤ psiMaj ϱ L w r := by
  have hw0 : 0 < w := by linarith
  have hc : 0 ≤ cRho ϱ := le_trans (by norm_num) (four_le_cRho hϱ)
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  unfold psiMaj plateauMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have := psi_le_L hϱ hw hwL r
    nlinarith [hind r, hind (-r), div_nonneg hc hw0.le]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    ·
      have hr : 0 < -r := by linarith
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith), zero_add]
      have := psi_le_rpow_neg_two hϱ hw hwL hr
      rw [← psi_abs, abs_of_neg (by linarith)]
      exact this
    ·
      have hr : 0 < r := by linarith
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith), add_zero]
      exact psi_le_rpow_neg_two hϱ hw hwL hr
private theorem psiints_consts (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    0 < 2 / L ∧ 0 < cRho ϱ / (2 * w) ∧ 2 / L ≤ cRho ϱ / (2 * w) ∧
    (cRho ϱ / (2 * w)) / (2 / L) = cRho ϱ * L / (4 * w) := by
  have hc := four_le_cRho hϱ
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hL (by positivity)]; nlinarith
  · field_simp; ring
private theorem indicator_psi_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) (r : ℝ) :
    (Ioi (0:ℝ)).indicator (psi ϱ L w) r
      ≤ (Ioc 0 (2 / L)).indicator (fun _ => L) r
        + (Ioc (2 / L) (cRho ϱ / (2 * w))).indicator (fun x => 2 * x⁻¹) r
        + (Ioi (cRho ϱ / (2 * w))).indicator (fun x => cRho ϱ / w * x ^ (-2:ℝ)) r := by
  obtain ⟨hA, hB, hAB, -⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  by_cases hr : r ∈ Ioi (0:ℝ)
  · have hr0 : 0 < r := hr
    rw [indicator_of_mem hr]
    by_cases h1 : r ≤ 2 / L
    · rw [indicator_of_mem (show r ∈ Ioc 0 (2 / L) from ⟨hr0, h1⟩),
        indicator_of_notMem (show r ∉ Ioc (2 / L) (cRho ϱ / (2 * w)) from
          fun h => not_lt.mpr h1 h.1),
        indicator_of_notMem (show r ∉ Ioi (cRho ϱ / (2 * w)) from
          fun h => not_lt.mpr (h1.trans hAB) h), add_zero, add_zero]
      exact psi_le_L hϱ hw hwL' r
    · rw [not_le] at h1
      by_cases h2 : r ≤ cRho ϱ / (2 * w)
      · rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_mem (show r ∈ Ioc (2 / L) (cRho ϱ / (2 * w)) from ⟨h1, h2⟩),
          indicator_of_notMem (show r ∉ Ioi (cRho ϱ / (2 * w)) from fun h => not_lt.mpr h2 h),
          zero_add, add_zero]
        have := psi_mul_abs_le hϱ hw hwL' r
        rw [abs_of_pos hr0] at this
        rw [← div_eq_mul_inv, le_div_iff₀ hr0]
        exact this
      · rw [not_le] at h2
        rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_notMem (show r ∉ Ioc (2 / L) (cRho ϱ / (2 * w)) from
            fun h => not_le.mpr h2 h.2),
          indicator_of_mem (show r ∈ Ioi (cRho ϱ / (2 * w)) from h2), zero_add, zero_add]
        exact psi_le_rpow_neg_two hϱ hw hwL' hr0
  · rw [indicator_of_notMem hr]
    have hr0 : r ≤ 0 := not_lt.mp hr
    rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => hr h.1),
      indicator_of_notMem (show r ∉ Ioc (2 / L) (cRho ϱ / (2 * w)) from
        fun h => hr (lt_trans hA h.1)),
      indicator_of_notMem (show r ∉ Ioi (cRho ϱ / (2 * w)) from fun h => hr (lt_trans hB h)),
      add_zero, add_zero]
theorem integral_psi_Ioi_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r in Ioi 0, psi ϱ L w r ≤ 4 + 2 * Real.log (cRho ϱ * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < cRho ϱ := lt_of_lt_of_le (by norm_num) (four_le_cRho hϱ)
  set A := 2 / L with hAdef
  set B := cRho ϱ / (2 * w) with hBdef
  have i1 : IntegrableOn (fun _ : ℝ => L) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 2 * x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => cRho ϱ / w * x ^ (-2:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have e1 : ∫ r, (Ioc 0 A).indicator (fun _ => L) r = 2 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]
    field_simp
  have e2 : ∫ r, (Ioc A B).indicator (fun x => 2 * x⁻¹) r = 2 * Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul, integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1, h.2]
  have e3 : ∫ r, (Ioi B).indicator (fun x => cRho ϱ / w * x ^ (-2:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [Real.rpow_neg_one, hBdef]
    field_simp
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ => L) r
      + (Ioc A B).indicator (fun x => 2 * x⁻¹) r) := I1.add I2
  calc ∫ r in Ioi 0, psi ϱ L w r
      = ∫ r, (Ioi (0:ℝ)).indicator (psi ϱ L w) r := (integral_indicator measurableSet_Ioi).symm
    _ ≤ ∫ r, ((Ioc 0 A).indicator (fun _ => L) r
          + (Ioc A B).indicator (fun x => 2 * x⁻¹) r
          + (Ioi B).indicator (fun x => cRho ϱ / w * x ^ (-2:ℝ)) r) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) ((I1.add I2).add I3)
          (Eventually.of_forall fun r => indicator_psi_le hϱ hw hwL r)
        exact Set.indicator_nonneg (fun x _ => psi_nonneg hϱ hw hwL' x) _
    _ = (∫ r, ((Ioc 0 A).indicator (fun _ => L) r + (Ioc A B).indicator (fun x => 2 * x⁻¹) r))
          + ∫ r, (Ioi B).indicator (fun x => cRho ϱ / w * x ^ (-2:ℝ)) r := integral_add I12 I3
    _ = ((∫ r, (Ioc 0 A).indicator (fun _ => L) r) + ∫ r, (Ioc A B).indicator (fun x => 2 * x⁻¹) r)
          + ∫ r, (Ioi B).indicator (fun x => cRho ϱ / w * x ^ (-2:ℝ)) r := by
        rw [integral_add I1 I2]
    _ = 2 + 2 * Real.log (B / A) + 2 := by rw [e1, e2, e3]
    _ = 4 + 2 * Real.log (cRho ϱ * L / (4 * w)) := by rw [hBA]; ring
theorem integral_psi_sq_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psi ϱ L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < cRho ϱ := lt_of_lt_of_le (by norm_num) (four_le_cRho hϱ)
  set A := 2 / L with hAdef
  set B := cRho ϱ / (2 * w) with hBdef
  have hred : ∫ r, psi ϱ L w r ^ 2 * |r| = 2 * ∫ r in Ioi 0, psi ϱ L w r ^ 2 * r := by
    have h := integral_comp_abs (f := fun x => psi ϱ L w x ^ 2 * x)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun x : ℝ => L ^ 2 * x) (Ioc 0 A) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.mul continuousOn_id)
  have i2 : IntegrableOn (fun x : ℝ => 4 * x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => (cRho ϱ / w) ^ 2 * x ^ (-3:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
      + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r) := I1.add I2
  have I123 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
      + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
      + (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2 * x ^ (-3:ℝ)) r) := I12.add I3
  have hpt : ∀ r, (Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2 * x) r
      ≤ (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
        + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
        + (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2 * x ^ (-3:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hϱ hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1⟩),
          indicator_of_notMem (show r ∉ Ioc A B from fun h => not_lt.mpr h1 h.1),
          indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr (h1.trans hAB) h),
          add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (psi_le_L hϱ hw hwL' r) 2) hr.le
      · have h1' : A < r := not_le.mp h1
        by_cases h2 : r ≤ B
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_mem (show r ∈ Ioc A B from ⟨h1', h2⟩),
            indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr h2 h), zero_add, add_zero]
          have h := psi_mul_abs_le hϱ hw hwL' r
          rw [abs_of_pos hr] at h
          have h3 : psi ϱ L w r ≤ 2 * r⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
          calc psi ϱ L w r ^ 2 * r = (psi ϱ L w r * r) * psi ϱ L w r := by ring
            _ ≤ 2 * (2 * r⁻¹) := mul_le_mul h h3 h0 (by norm_num)
            _ = 4 * r⁻¹ := by ring
        · have h2' : B < r := not_le.mp h2
          rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_notMem (show r ∉ Ioc A B from fun h => h2 h.2),
            indicator_of_mem (show r ∈ Ioi B from h2'), zero_add, zero_add]
          have h := psi_le_rpow_neg_two hϱ hw hwL' hr
          have hcw : 0 ≤ cRho ϱ / w * r ^ (-2:ℝ) := by positivity
          calc psi ϱ L w r ^ 2 * r ≤ (cRho ϱ / w * r ^ (-2:ℝ)) ^ 2 * r := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hr.le
            _ = (cRho ϱ / w) ^ 2 * r ^ (-3:ℝ) := by
                have hr' : r ≠ 0 := hr.ne'
                rw [mul_pow, ← Real.rpow_natCast (r ^ (-2:ℝ)) 2, ← Real.rpow_mul hr.le]
                norm_num
                field_simp
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioc A B from fun h => hr (lt_trans hA h.1)),
        indicator_of_notMem (show r ∉ Ioi B from fun h => hr (lt_trans hB h)), add_zero, add_zero]
  have e1 : ∫ r, (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r = 2 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hA.le,
      intervalIntegral.integral_const_mul, integral_id, hAdef]
    field_simp
    ring
  have e2 : ∫ r, (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r = 4 * Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul, integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1, h.2]
  have e3 : ∫ r, (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2 * x ^ (-3:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [hBdef]
    field_simp
  calc 2 * ∫ r in Ioi 0, psi ϱ L w r ^ 2 * r
      = 2 * ∫ r, (Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2 * x) r := by
        rw [integral_indicator measurableSet_Ioi]
    _ ≤ 2 * ∫ r, ((Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
          + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
          + (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2 * x ^ (-3:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun r =>
            Set.indicator_nonneg (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt hx)) _) I123
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2 * (2 + 4 * Real.log (B / A) + 2) := by rw [integral_add I12 I3, integral_add I1 I2, e1, e2, e3]
    _ = 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) := by rw [hBA]; ring
theorem integral_psi_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psi ϱ L w r ^ 2 ≤ 8 * L := by
  obtain ⟨hA, -, -, -⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  set A := 2 / L with hAdef
  have hred : ∫ r, psi ϱ L w r ^ 2 = 2 * ∫ r in Ioi 0, psi ϱ L w r ^ 2 := by
    have h := integral_comp_abs (f := fun x => psi ϱ L w x ^ 2)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 4 * x ^ (-2:ℝ)) (Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hA).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
      + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r) := I1.add I2
  have hpt : ∀ r, (Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2) r
      ≤ (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hϱ hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1⟩),
          indicator_of_notMem (show r ∉ Ioi A from fun h => not_lt.mpr h1 h), add_zero]
        exact pow_le_pow_left₀ h0 (psi_le_L hϱ hw hwL' r) 2
      · have h1' : A < r := not_le.mp h1
        rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
          indicator_of_mem (show r ∈ Ioi A from h1'), zero_add]
        have h := psi_mul_abs_le hϱ hw hwL' r
        rw [abs_of_pos hr] at h
        have h2 : psi ϱ L w r ≤ 2 * r⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
        calc psi ϱ L w r ^ 2 ≤ (2 * r⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
          _ = 4 * r ^ (-2:ℝ) := by
              rw [Real.rpow_neg hr.le, Real.rpow_two]; ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioi A from fun h => hr (lt_trans hA h)), add_zero]
  have e1 : ∫ r, (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r = 2 * L := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]
    field_simp
  have e2 : ∫ r, (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r = 2 * L := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one, hAdef]
    field_simp
    ring
  calc 2 * ∫ r in Ioi 0, psi ϱ L w r ^ 2
      = 2 * ∫ r, (Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2) r := by
        rw [integral_indicator measurableSet_Ioi]
    _ ≤ 2 * ∫ r, ((Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
          + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun r => Set.indicator_nonneg (fun x _ => sq_nonneg _) _) I12
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2 * (2 * L + 2 * L) := by rw [integral_add I1 I2, e1, e2]
    _ = 8 * L := by ring
theorem psi_integrable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (psi ϱ L w) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine (psiMaj_integrable (ϱ := ϱ) (L := L) (w := w)).mono'
    psi_measurable.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg hϱ hw hwL' r)]
  exact psi_le_psiMaj hϱ hw hwL' r
theorem psi_sq_integrable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psi ϱ L w r ^ 2) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hϱ hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hϱ hw hwL' r
  have h1 := psi_le_L hϱ hw hwL' r
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith
theorem psi_sq_mul_abs_integrable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psi ϱ L w r ^ 2 * |r|) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hϱ hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hϱ hw hwL' r
  have h1 := psi_mul_abs_le hϱ hw hwL' r
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith
private theorem integral_sq_mul_abs_le_of_le_psi (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) {F : ℝ → ℝ} (hF : ∀ r, |F r| ≤ psi ϱ L w r) :
    ∫ r, F r ^ 2 * |r| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (psi_sq_mul_abs_integrable hϱ hw hwL) (Eventually.of_forall fun r => ?_))
    (integral_psi_sq_mul_abs_le hϱ hw hwL)
  have h : F r ^ 2 ≤ psi ϱ L w r ^ 2 := by
    rw [← sq_abs (F r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF r) 2
  exact mul_le_mul_of_nonneg_right h (abs_nonneg r)
private noncomputable abbrev momMaj (C : ℝ) : ℝ → ℝ := plateauMaj 4 (C ^ 2)
private theorem momMaj_integrable (C : ℝ) : Integrable (momMaj C) := plateauMaj_integrable _ _
private theorem integral_momMaj (C : ℝ) : ∫ r, momMaj C r = 8 + 2 * C ^ 2 := by
  rw [integral_plateauMaj]; ring
private theorem sq_mul_sq_le_momMaj {F : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) (r : ℝ) :
    F r ^ 2 * r ^ 2 ≤ momMaj C r := by
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  have hsq : ∀ s : ℝ, 1 < s → F r ^ 2 * s ^ 2 * s ^ 2 ≤ C ^ 2 → F r ^ 2 * s ^ 2 ≤ C ^ 2 * s ^ (-2:ℝ) := by
    intro s hs h
    have hs0 : 0 < s := by linarith
    rw [Real.rpow_neg hs0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h
  unfold momMaj plateauMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have hb : F r ^ 2 * r ^ 2 ≤ 4 := by
      have := h1 r
      have h0 : 0 ≤ |F r| * |r| := by positivity
      calc F r ^ 2 * r ^ 2 = (|F r| * |r|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = 4 := by norm_num
    nlinarith [hind r, hind (-r), sq_nonneg C]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    have hFsq : F r ^ 2 * r ^ 2 * r ^ 2 ≤ C ^ 2 := by
      have := h2 r
      have h0 : 0 ≤ |F r| * r ^ 2 := by positivity
      calc F r ^ 2 * r ^ 2 * r ^ 2 = (|F r| * r ^ 2) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ C ^ 2 := pow_le_pow_left₀ h0 this 2
    rcases h with h | h
    ·
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith), zero_add]
      have := hsq (-r) (by linarith) (by simpa using hFsq)
      simpa using this
    ·
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith), add_zero]
      exact hsq r h hFsq
private theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    Integrable (fun r => F r ^ 2 * r ^ 2) := by
  refine (momMaj_integrable C).mono' (by fun_prop) (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_sq_le_momMaj hC h1 h2 r
private theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    ∫ r, F r ^ 2 * r ^ 2 ≤ 8 + 2 * C ^ 2 := by
  rw [← integral_momMaj C]
  exact integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (momMaj_integrable C) (Eventually.of_forall fun r => sq_mul_sq_le_momMaj hC h1 h2 r)
end Psi
end Taper
end Zeta23
end

-- Zeta23.ThmD.Window
section
noncomputable section
open Real Set MeasureTheory
namespace Zeta23
namespace ThmD
def phiD (ϱ : ℝ → ℝ) (lam L w : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (vStar lam (u / L)) * Taper.phi ϱ L w u
variable {ϱ : ℝ → ℝ} {lam L w : ℝ}
theorem phiD_even (u : ℝ) : phiD ϱ lam L w (-u) = phiD ϱ lam L w u := by
  unfold phiD vStar
  rw [Taper.phi_even]
  norm_num [neg_div, mul_neg, Real.cos_neg]
theorem phiD_nonneg (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phiD ϱ lam L w u :=
  mul_nonneg (Real.sqrt_nonneg _) (Taper.phi_nonneg hϱ u)
theorem phiD_le_one (hϱ : TaperProfile ϱ) (u : ℝ) : phiD ϱ lam L w u ≤ 1 := by
  unfold phiD
  calc Real.sqrt (vStar lam (u / L)) * Taper.phi ϱ L w u
      ≤ 1 * 1 := by
        refine mul_le_mul ?_ (Taper.phi_le_one hϱ u) (Taper.phi_nonneg hϱ u) zero_le_one
        rw [show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
        exact Real.sqrt_le_sqrt (by unfold vStar; exact Real.cos_le_one _)
    _ = 1 := mul_one 1
theorem phiD_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiD ϱ lam L w u = 0 := by
  unfold phiD
  rw [Taper.phi_eq_zero hϱ hw hu, mul_zero]
theorem cos_factor_ge (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) {u : ℝ}
    (hu : |u| ≤ L / 2) : 3 / 4 ≤ vStar lam (u / L) := by
  unfold vStar
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 2 * lam * (u / L))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu2 : u ^ 2 ≤ (L / 2) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hlam2 : lam ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have hq0 : 0 ≤ u ^ 2 / L ^ 2 := by positivity
  have hq : u ^ 2 / L ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have harg : (Real.sqrt 2 * lam * (u / L)) ^ 2 ≤ 1 / 2 := by
    rw [mul_pow, mul_pow, div_pow, hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlam2) hq0]
  linarith
theorem phiD_contDiff (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ContDiff ℝ 2 (phiD ϱ lam L w) := by
  have hL : 0 < L := by linarith
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge |u| (2 * L / 3) with hu | hu
  ·
    unfold phiD
    apply ContDiffAt.mul ?_
      (((Taper.phi_contDiff hϱ hw hwL).of_le (by norm_num)).contDiffAt)
    apply ContDiffAt.sqrt ?_ ?_
    · exact ((Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ 2
        (fun u : ℝ => Real.sqrt 2 * lam * (u / L)))).contDiffAt)
    ·
      have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have harg : |Real.sqrt 2 * lam * (u / L)| < π / 2 := by
        rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt 2 * lam),
          abs_of_pos hL]
        have h1' : Real.sqrt 2 * lam ≤ 3 / 2 := by
          calc Real.sqrt 2 * lam ≤ (3/2) * 1 := by
                apply mul_le_mul hs32 h1 h0.le (by norm_num)
            _ = 3 / 2 := mul_one _
        have h2' : |u| / L < 2 / 3 := by
          rw [div_lt_iff₀ hL]
          linarith
        calc Real.sqrt 2 * lam * (|u| / L) ≤ (3/2) * (|u| / L) := by
              apply mul_le_mul_of_nonneg_right h1' (by positivity)
          _ < (3/2) * (2/3) := by
              apply mul_lt_mul_of_pos_left h2' (by norm_num)
          _ = 1 := by norm_num
          _ < π / 2 := by nlinarith [Real.pi_gt_three]
      apply ne_of_gt
      unfold vStar
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [neg_abs_le (Real.sqrt 2 * lam * (u / L)), harg]
      · linarith [le_abs_self (Real.sqrt 2 * lam * (u / L))]
  ·
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := by
      have : {v : ℝ | L / 2 < |v|} = (fun v : ℝ => |v|) ⁻¹' Set.Ioi (L / 2) := rfl
      rw [this]
      exact (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hmem : u ∈ {v : ℝ | L / 2 < |v|} := by
      simp only [Set.mem_setOf_eq]
      calc L / 2 < 2 * L / 3 := by linarith
        _ ≤ |u| := hu
    apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0))
    filter_upwards [hopen.mem_nhds hmem] with v hv
    exact phiD_eq_zero hϱ hw (le_of_lt hv)
theorem phiD_antitoneOn (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : AntitoneOn (phiD ϱ lam L w) (Set.Ici 0) := by
  have hL : 0 < L := by linarith
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rcases le_or_gt (L / 2) y with hYL | hYL
  · rw [phiD_eq_zero hϱ hw (by rwa [abs_of_nonneg hy])]
    exact phiD_nonneg hϱ x
  · unfold phiD
    have hcosx : 0 ≤ vStar lam (x / L) := by
      have := cos_factor_ge (u := x) h0 h1 hL (by rw [abs_of_nonneg hx]; linarith)
      linarith
    have hdiv : x / L ≤ y / L := by gcongr
    have hargle : Real.sqrt 2 * lam * (x / L) ≤ Real.sqrt 2 * lam * (y / L) := by
      apply mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hypi : Real.sqrt 2 * lam * (y / L) ≤ π := by
      have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hyd : y / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hL]
        linarith
      calc Real.sqrt 2 * lam * (y / L) ≤ (3 / 2) * 1 * (1 / 2) := by
            apply mul_le_mul (mul_le_mul hs32 h1 h0.le (by norm_num)) hyd (by positivity)
              (by norm_num)
        _ ≤ π := by nlinarith [Real.pi_gt_three]
    refine mul_le_mul ?_ ?_ (Taper.phi_nonneg hϱ y) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      unfold vStar
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hypi hargle
    · unfold Taper.phi
      apply hϱ.monotone
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      gcongr
private theorem integral_abs_deriv_le_two {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf : ContDiff ℝ 1 f) (heven : ∀ x, f (-x) = f x) (hanti : AntitoneOn f (Set.Ici 0))
    (h1 : ∀ x, f x ≤ 1) (hsupp : ∀ x, M ≤ |x| → f x = 0) :
    ∫ u, |deriv f u| ≤ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hderiv0 : ∀ x : ℝ, M < |x| → deriv f x = 0 := by
    intro x hx
    have hopen : IsOpen {v : ℝ | M < |v|} :=
      (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : f =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with v hv
      exact hsupp v (le_of_lt hv)
    rw [hEq.deriv_eq, deriv_const]
  have hodd : ∀ x : ℝ, |deriv f (-x)| = |deriv f x| := by
    intro x
    have hfe : (fun y : ℝ => f (-y)) = f := funext heven
    have h := deriv_comp_neg (f := f) (x := x)
    rw [hfe] at h
    have h' : deriv f (-x) = -deriv f x := by linarith
    rw [h', abs_neg]
  have habs : (fun u : ℝ => |deriv f u|) = fun u => (fun t => |deriv f t|) |u| := by
    funext u
    show |deriv f u| = |deriv f (|u|)|
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hodd]
  have hhalf : ∫ u, |deriv f u| = 2 * ∫ u in Set.Ioi 0, |deriv f u| := by
    conv_lhs => rw [habs]
    exact integral_comp_abs (f := fun t => |deriv f t|)
  have hcs : HasCompactSupport (deriv f) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    apply hderiv0
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hint : Integrable (fun u => |deriv f u|) :=
    (hd'.integrable_of_hasCompactSupport hcs).abs
  have hsplit : ∫ u in Set.Ioi 0, |deriv f u|
      = (∫ u in Set.Ioc 0 M, |deriv f u|) + ∫ u in Set.Ioi M, |deriv f u| := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hM.le]
  have hfar : ∫ u in Set.Ioi M, |deriv f u| = 0 := by
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hderiv0 x (by rw [abs_of_pos (lt_trans hM hx)]; exact hx), abs_zero]
  have hneg : ∀ x ∈ Set.Ioc 0 M, |deriv f x| = -deriv f x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hle : deriv f x ≤ 0 := by
      have hmem : Set.Ici (0:ℝ) ∈ nhds x := Ici_mem_nhds hx0
      rw [← derivWithin_of_mem_nhds hmem]
      exact hanti.derivWithin_nonpos
    rw [abs_of_nonpos hle]
  have hFTC : ∫ u in (0:ℝ)..M, deriv f u = f M - f 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
      ((hd'.intervalIntegrable) 0 M)
  have hnear : ∫ u in Set.Ioc 0 M, |deriv f u| = f 0 - f M := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hneg]
    rw [← intervalIntegral.integral_of_le hM.le] at *
    rw [intervalIntegral.integral_neg, hFTC]
    ring
  have hfM : f M = 0 := hsupp M (by rw [abs_of_pos hM])
  have hf0 : f 0 ≤ 1 := h1 0
  rw [hhalf, hsplit, hfar, hnear, hfM]
  linarith
theorem integral_abs_deriv_phiD_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : 0 < w) (hwL : 2 * w ≤ L) : ∫ u, |deriv (phiD ϱ lam L w) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  exact integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    ((phiD_contDiff hϱ h0 h1 hw hwL).of_le (by norm_num)) phiD_even
    (phiD_antitoneOn hϱ h0 h1 hw hwL) (phiD_le_one hϱ)
    (fun x hx => phiD_eq_zero hϱ hw hx)
theorem integral_abs_deriv_phiD_sq_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (fun u => phiD ϱ lam L w u ^ 2) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  refine integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    (((phiD_contDiff hϱ h0 h1 hw hwL).pow 2).of_le (by norm_num)) ?_ ?_ ?_ ?_
  · intro x
    rw [phiD_even]
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (phiD_nonneg hϱ y)
      (phiD_antitoneOn hϱ h0 h1 hw hwL hx hy hxy) 2
  · intro x
    calc phiD ϱ lam L w x ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (phiD_nonneg hϱ x) (phiD_le_one hϱ x) 2
      _ = 1 := one_pow 2
  · intro x hx
    rw [phiD_eq_zero hϱ hw hx, zero_pow two_ne_zero]
def cDT (ϱ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  64 * (Taper.cRho ϱ + 1) * (1 + lam ^ 2)
theorem phiD_sq_eq (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 0 < w)
    (hwL : 2 * w ≤ L) :
    (fun u => phiD ϱ lam L w u ^ 2)
      = fun u => vStar lam (u / L) * Taper.phi ϱ L w u ^ 2 := by
  have hL : 0 < L := by linarith
  funext u
  unfold phiD
  rcases le_or_gt (L / 2) |u| with hu | hu
  · rw [Taper.phi_eq_zero hϱ hw hu]
    ring
  · have hv : 0 ≤ vStar lam (u / L) := by
      have := cos_factor_ge h0 h1 hL hu.le
      linarith
    rw [mul_pow, Real.sq_sqrt hv]
private theorem hasDerivAt_cosFactor (u : ℝ) :
    HasDerivAt (fun u : ℝ => vStar lam (u / L))
      (-(Real.sqrt 2 * lam * (1 / L)) * Real.sin (Real.sqrt 2 * lam * (u / L))) u := by
  have hlin : HasDerivAt (fun u : ℝ => Real.sqrt 2 * lam * (u / L))
      (Real.sqrt 2 * lam * (1 / L)) u := by
    simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2 * lam)
  have h := (Real.hasDerivAt_cos (Real.sqrt 2 * lam * (u / L))).comp u hlin
  unfold vStar
  exact h.congr_deriv (by ring)
private theorem hasDerivAt_cosFactor' (u : ℝ) :
    HasDerivAt (fun u : ℝ => -(Real.sqrt 2 * lam * (1 / L))
        * Real.sin (Real.sqrt 2 * lam * (u / L)))
      (-(Real.sqrt 2 * lam * (1 / L)) ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) u := by
  have hlin : HasDerivAt (fun u : ℝ => Real.sqrt 2 * lam * (u / L))
      (Real.sqrt 2 * lam * (1 / L)) u := by
    simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2 * lam)
  have h := ((Real.hasDerivAt_sin (Real.sqrt 2 * lam * (u / L))).comp u hlin).const_mul
    (-(Real.sqrt 2 * lam * (1 / L)))
  exact h.congr_deriv (by ring)
private theorem integral_abs_eq_setIntegral {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x : ℝ, M < |x| → g x = 0) :
    ∫ u, |g u| = ∫ u in Set.Icc (-M) M, |g u| := by
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have hMx : M < |x| := by
    rcases hx with h | h
    · rw [abs_of_neg (by linarith : x < 0)]
      linarith
    · rw [abs_of_pos (by linarith : 0 < x)]
      linarith
  rw [h0 x hMx, abs_zero]
private theorem deriv2_eq_zero_outside {f : ℝ → ℝ} {M : ℝ}
    (hsupp : ∀ x : ℝ, M ≤ |x| → f x = 0) {x : ℝ} (hx : M < |x|) :
    deriv (deriv f) x = 0 := by
  have hopen : IsOpen {v : ℝ | M < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
  have h1 : deriv f =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
    have hmem := hopen.mem_nhds hx
    filter_upwards [eventually_eventually_nhds.mpr hmem] with v hv
    have hEq : f =ᶠ[nhds v] (fun _ => (0:ℝ)) := by
      filter_upwards [hv] with t ht
      exact hsupp t (le_of_lt ht)
    rw [hEq.deriv_eq, deriv_const]
  rw [h1.deriv_eq, deriv_const]
theorem integral_abs_deriv2_phiD_sq_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ u, |deriv (deriv (fun u => phiD ϱ lam L w u ^ 2)) u| ≤ cDT ϱ lam / w := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  set ω : ℝ := Real.sqrt 2 * lam * (1 / L) with hωdef
  have hω0 : 0 ≤ ω := by positivity
  have hωle : ω ≤ 2 / L := by
    rw [hωdef]
    rw [div_eq_mul_one_div 2 L]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  set c : ℝ → ℝ := fun u => vStar lam (u / L) with hcdef
  set g : ℝ → ℝ := fun u => Taper.phi ϱ L w u ^ 2 with hgdef
  have hgC : ContDiff ℝ 3 g := (Taper.phi_contDiff hϱ hw0 hwL').pow 2
  have hgd : Differentiable ℝ g := hgC.differentiable (by norm_num)
  have hg1C : ContDiff ℝ 2 (deriv g) := hgC.deriv'
  have hg1d : Differentiable ℝ (deriv g) := hg1C.differentiable (by norm_num)
  have hg1 : ∀ u, HasDerivAt g (deriv g u) u := fun u => (hgd u).hasDerivAt
  have hg2 : ∀ u, HasDerivAt (deriv g) (deriv (deriv g) u) u := fun u => (hg1d u).hasDerivAt
  have hF1 : deriv (fun u => c u * g u) = fun u => (-ω * Real.sin (Real.sqrt 2 * lam * (u / L)))
      * g u + c u * deriv g u := by
    funext u
    exact ((hasDerivAt_cosFactor u).mul (hg1 u)).deriv
  have hF2 : ∀ u, deriv (deriv (fun u => c u * g u)) u
      = (-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u
        + 2 * ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u)
        + c u * deriv (deriv g) u := by
    intro u
    rw [hF1]
    have hstep : HasDerivAt (fun u => (-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * g u
        + c u * deriv g u)
        ((-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u
          + (-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u
          + ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u
            + c u * deriv (deriv g) u)) u :=
      (((hasDerivAt_cosFactor' u).mul (hg1 u)).add ((hasDerivAt_cosFactor u).mul (hg2 u)))
    rw [hstep.deriv]
    ring
  rw [show (fun u => phiD ϱ lam L w u ^ 2) = fun u => c u * g u from
    phiD_sq_eq hϱ h0 h1 hw0 hwL']
  have hsupp : ∀ x : ℝ, L / 2 ≤ |x| → c x * g x = 0 := by
    intro x hx
    rw [hgdef]
    simp only
    rw [Taper.phi_eq_zero hϱ hw0 hx]
    ring
  have hrestr : ∫ u, |deriv (deriv (fun u => c u * g u)) u|
      = ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv (fun u => c u * g u)) u| :=
    integral_abs_eq_setIntegral (by positivity) (fun x hx => deriv2_eq_zero_outside hsupp hx)
  rw [hrestr]
  have hgle : ∀ u, g u ≤ 1 := by
    intro u
    rw [hgdef]
    simp only
    calc Taper.phi ϱ L w u ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 2
      _ = 1 := one_pow 2
  have hg0 : ∀ u, 0 ≤ g u := fun u => sq_nonneg _
  have hcle : ∀ u, |c u| ≤ 1 := fun u => Real.abs_cos_le_one _
  have hpt : ∀ u, |deriv (deriv (fun u => c u * g u)) u|
      ≤ ω ^ 2 + 2 * ω * |deriv g u| + |deriv (deriv g) u| := by
    intro u
    rw [hF2 u]
    have e1 : |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u| ≤ ω ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_of_nonneg hω0]
      calc ω ^ 2 * |Real.cos (Real.sqrt 2 * lam * (u / L))| * |g u|
          ≤ ω ^ 2 * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              (by rw [abs_of_nonneg (hg0 u)]; exact hgle u) (abs_nonneg _) (by positivity)
        _ = ω ^ 2 := by ring
    have e2 : |2 * ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u)|
        ≤ 2 * ω * |deriv g u| := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hω0]
      rw [show |(2:ℝ)| = 2 from abs_of_pos two_pos]
      calc 2 * (ω * |Real.sin (Real.sqrt 2 * lam * (u / L))| * |deriv g u|)
          ≤ 2 * (ω * 1 * |deriv g u|) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω0
        _ = 2 * ω * |deriv g u| := by ring
    have e3 : |c u * deriv (deriv g) u| ≤ |deriv (deriv g) u| := by
      rw [abs_mul]
      calc |c u| * |deriv (deriv g) u| ≤ 1 * |deriv (deriv g) u| :=
            mul_le_mul_of_nonneg_right (hcle u) (abs_nonneg _)
        _ = _ := one_mul _
    calc |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u
          + 2 * ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u)
          + c u * deriv (deriv g) u|
        ≤ |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u
            + 2 * ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u)|
          + |c u * deriv (deriv g) u| := abs_add_le _ _
      _ ≤ |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u|
          + |2 * ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u)|
          + |c u * deriv (deriv g) u| := by
            linarith [abs_add_le ((-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * g u)
              (2 * ((-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * deriv g u))]
      _ ≤ _ := by linarith [e1, e2, e3]
  have hg1cont : Continuous (deriv g) := hg1C.continuous
  have hg2cont : Continuous (deriv (deriv g)) := hg1C.continuous_deriv (by norm_num)
  have iconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (ω ^ 2 : ℝ))
      (Set.Icc (-(L/2)) (L/2)) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have iabs1 : MeasureTheory.IntegrableOn (fun u => 2 * ω * |deriv g u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((hg1cont.abs.continuousOn).integrableOn_compact isCompact_Icc).const_mul _
  have iabs2 : MeasureTheory.IntegrableOn (fun u => |deriv (deriv g) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    (hg2cont.abs.continuousOn).integrableOn_compact isCompact_Icc
  have isum : MeasureTheory.IntegrableOn (fun u => ω ^ 2 + 2 * ω * |deriv g u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ => ω ^ 2 + 2 * ω * |deriv g u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmajint : MeasureTheory.IntegrableOn
      (fun u => ω ^ 2 + 2 * ω * |deriv g u| + |deriv (deriv g) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ =>
      ω ^ 2 + 2 * ω * |deriv g u| + |deriv (deriv g) u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmono : ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv (fun u => c u * g u)) u|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2),
          (ω ^ 2 + 2 * ω * |deriv g u| + |deriv (deriv g) u|) := by
    apply MeasureTheory.integral_mono_of_nonneg
      (MeasureTheory.ae_of_all _ fun u => abs_nonneg _) hmajint
      (MeasureTheory.ae_of_all _ fun u => hpt u)
  refine le_trans hmono ?_
  have hIg1 : Integrable (fun u => |deriv g u|) := by
    apply hg1cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : g =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds this] with v hv
      rw [hgdef]
      simp only
      rw [Taper.phi_eq_zero hϱ hw0 (le_of_lt hv), zero_pow two_ne_zero]
    rw [hEq.deriv_eq, deriv_const]
  have hIg2 : Integrable (fun u => |deriv (deriv g) u|) := by
    apply hg2cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have hgt : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact deriv2_eq_zero_outside (fun t ht => by
      rw [hgdef]; simp only; rw [Taper.phi_eq_zero hϱ hw0 ht, zero_pow two_ne_zero]) hgt
  have hsplit2 : ∫ u in Set.Icc (-(L/2)) (L/2),
      (ω ^ 2 + 2 * ω * |deriv g u| + |deriv (deriv g) u|)
      ≤ ω ^ 2 * L + 2 * ω * 2 + Taper.cRho ϱ / w := by
    have ea : ∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 + 2 * ω * |deriv g u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 : ℝ))
          + ∫ u in Set.Icc (-(L/2)) (L/2), (2 * ω * |deriv g u|) :=
      MeasureTheory.integral_add iconst iabs1
    have eb : ∫ u in Set.Icc (-(L/2)) (L/2), (2 * ω * |deriv g u|)
        = 2 * ω * ∫ u in Set.Icc (-(L/2)) (L/2), |deriv g u| :=
      MeasureTheory.integral_const_mul _ _
    have e1 : ∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 + 2 * ω * |deriv g u|
        + |deriv (deriv g) u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 : ℝ))
          + 2 * ω * (∫ u in Set.Icc (-(L/2)) (L/2), |deriv g u|)
          + ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv g) u| := by
      calc ∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 + 2 * ω * |deriv g u| + |deriv (deriv g) u|)
          = (∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 + 2 * ω * |deriv g u|))
            + ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv g) u| :=
            MeasureTheory.integral_add isum iabs2
        _ = _ := by rw [ea, eb]
    rw [e1]
    have c1 : ∫ u in Set.Icc (-(L/2)) (L/2), (ω ^ 2 : ℝ) ≤ ω ^ 2 * L := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      nlinarith [sq_nonneg ω]
    have c2 : ∫ u in Set.Icc (-(L/2)) (L/2), |deriv g u| ≤ 2 := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg1
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hgdef]
      exact le_of_eq (Taper.integral_abs_deriv_phi_sq hϱ hw0 hwL')
    have c3 : ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv g) u| ≤ Taper.cRho ϱ / w := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg2
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hgdef]
      exact Taper.integral_abs_deriv2_phi_sq_le hϱ hw hwL'
    have hω0' : (0:ℝ) ≤ 2 * ω := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c2 hω0']
  refine le_trans hsplit2 ?_
  have hcr := Taper.cRho_eq ϱ
  have hc4 : (0:ℝ) ≤ Taper.cRho ϱ := by
    have := Taper.four_le_cRho hϱ
    linarith
  have hωL : ω ^ 2 * L ≤ 4 / L := by
    calc ω ^ 2 * L ≤ (2/L) ^ 2 * L := by
          apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω0 hωle 2) hL.le
      _ = 4 / L := by field_simp; ring
  have hLw : 1 / L ≤ 1 / (8 * w) := by
    apply one_div_le_one_div_of_le (by positivity) hwL
  have hfin : 4 / L + 2 * ω * 2 + Taper.cRho ϱ / w ≤ cDT ϱ lam / w := by
    have h4L : 4 / L ≤ 1 / w := by
      rw [div_le_div_iff₀ hL hw0]
      linarith
    have h2ω : 2 * ω * 2 ≤ 1 / w := by
      have h8 : 8 / L ≤ 1 / w := by
        rw [div_le_div_iff₀ hL hw0]
        linarith
      have h4ω : 2 * ω * 2 ≤ 8 / L := by
        have := hωle
        have e : (8:ℝ) / L = 4 * (2 / L) := by ring
        rw [e]
        linarith
      linarith
    have hcdt : (2 + Taper.cRho ϱ) / w ≤ cDT ϱ lam / w := by
      apply div_le_div_of_nonneg_right ?_ hw0.le
      unfold cDT
      nlinarith [hc4, sq_nonneg lam]
    have : 4 / L + 2 * ω * 2 + Taper.cRho ϱ / w ≤ (2 + Taper.cRho ϱ) / w := by
      have expand : (2 + Taper.cRho ϱ) / w = 1 / w + 1 / w + Taper.cRho ϱ / w := by
        field_simp
        ring
      rw [expand]
      linarith [h4L, h2ω]
    linarith [hcdt]
  linarith [hωL, hfin]
set_option maxHeartbeats 1000000 in
theorem integral_abs_deriv2_phiD_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ u, |deriv (deriv (phiD ϱ lam L w)) u| ≤ cDT ϱ lam / w := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  set ω : ℝ := Real.sqrt 2 * lam * (1 / L) with hωdef
  have hω0 : 0 ≤ ω := by positivity
  have hωle : ω ≤ 2 / L := by
    rw [hωdef, div_eq_mul_one_div 2 L]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  set c : ℝ → ℝ := fun u => vStar lam (u / L) with hcdef
  set U : Set ℝ := {v : ℝ | |v| < 2 * L / 3} with hUdef
  have hUopen : IsOpen U := (continuous_abs).isOpen_preimage _ isOpen_Iio
  have hIccU : Set.Icc (-(L/2)) (L/2) ⊆ U := by
    intro x hx
    show |x| < 2 * L / 3
    have : |x| ≤ L / 2 := abs_le.mpr ⟨hx.1, hx.2⟩
    linarith
  have hUc : ∀ u ∈ U, 1 / 2 < c u := by
    intro u hu
    have hu' : |u| < 2 * L / 3 := hu
    have h1' : Real.sqrt 2 * lam ≤ 3 / 2 := by
      calc Real.sqrt 2 * lam ≤ (3/2) * 1 := mul_le_mul hs32 h1 h0.le (by norm_num)
        _ = 3 / 2 := mul_one _
    have h2' : |u| / L < 2 / 3 := by
      rw [div_lt_iff₀ hL]
      linarith
    have habs : |Real.sqrt 2 * lam * (u / L)| < 1 := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt 2 * lam),
        abs_of_pos hL]
      calc Real.sqrt 2 * lam * (|u| / L) ≤ (3/2) * (|u| / L) :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
        _ < (3/2) * (2/3) := mul_lt_mul_of_pos_left h2' (by norm_num)
        _ = 1 := by norm_num
    have harg2 : (Real.sqrt 2 * lam * (u / L)) ^ 2 < 1 := by
      calc (Real.sqrt 2 * lam * (u / L)) ^ 2 = |Real.sqrt 2 * lam * (u / L)| ^ 2 :=
            (sq_abs _).symm
        _ < 1 ^ 2 := by
            apply pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
        _ = 1 := one_pow 2
    have := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 2 * lam * (u / L))
    rw [hcdef]
    simp only
    unfold vStar
    linarith
  have hUc0 : ∀ u ∈ U, c u ≠ 0 := fun u hu => by linarith [hUc u hu]
  have hsqrtc : ∀ u ∈ U, 1 / 2 ≤ Real.sqrt (c u) := by
    intro u hu
    rw [show (1:ℝ)/2 = Real.sqrt ((1/2)^2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith [hUc u hu]
  have hsqrtc1 : ∀ u : ℝ, Real.sqrt (c u) ≤ 1 := by
    intro u
    rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    rw [hcdef]
    simp only
    unfold vStar
    exact Real.cos_le_one _
  have hc1 : ∀ u : ℝ, HasDerivAt c (-ω * Real.sin (Real.sqrt 2 * lam * (u / L))) u := by
    intro u
    have h := hasDerivAt_cosFactor (lam := lam) (L := L) u
    rw [hcdef]
    convert h using 1
  set c1 : ℝ → ℝ := fun u => -ω * Real.sin (Real.sqrt 2 * lam * (u / L)) with hc1def
  have hc2 : ∀ u : ℝ, HasDerivAt c1 (-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) u := by
    intro u
    have h := hasDerivAt_cosFactor' (lam := lam) (L := L) u
    have e : c1 = fun u : ℝ => -(Real.sqrt 2 * lam * (1 / L))
        * Real.sin (Real.sqrt 2 * lam * (u / L)) := by
      rw [hc1def, hωdef]
    rw [e]
    convert h using 1
  have hc1abs : ∀ u : ℝ, |c1 u| ≤ ω := by
    intro u
    rw [hc1def]
    simp only
    rw [abs_mul, abs_neg, abs_of_nonneg hω0]
    calc ω * |Real.sin (Real.sqrt 2 * lam * (u / L))| ≤ ω * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω0
      _ = ω := mul_one _
  have hc2abs : ∀ u : ℝ, |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L)))| ≤ ω ^ 2 := by
    intro u
    rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg hω0]
    calc ω ^ 2 * |Real.cos (Real.sqrt 2 * lam * (u / L))| ≤ ω ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = ω ^ 2 := mul_one _
  set q : ℝ → ℝ := fun u => Real.sqrt (c u) with hqdef
  set q1 : ℝ → ℝ := fun u => c1 u / (2 * Real.sqrt (c u)) with hq1def
  have hq1 : ∀ u ∈ U, HasDerivAt q (q1 u) u := fun u hu => (hc1 u).sqrt (hUc0 u hu)
  have hq1abs : ∀ u ∈ U, |q1 u| ≤ ω := by
    intro u hu
    rw [hq1def]
    simp only
    rw [abs_div]
    have hden : (1:ℝ) ≤ |2 * Real.sqrt (c u)| := by
      rw [abs_of_pos (by nlinarith [hsqrtc u hu] : (0:ℝ) < 2 * Real.sqrt (c u))]
      nlinarith [hsqrtc u hu]
    calc |c1 u| / |2 * Real.sqrt (c u)| ≤ |c1 u| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hden
      _ = |c1 u| := div_one _
      _ ≤ ω := hc1abs u
  set q2 : ℝ → ℝ := fun u => ((-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L)))
      * (2 * Real.sqrt (c u)) - c1 u * (2 * q1 u)) / (2 * Real.sqrt (c u)) ^ 2 with hq2def
  have hq2 : ∀ u ∈ U, HasDerivAt q1 (q2 u) u := by
    intro u hu
    have hden : (2 : ℝ) * Real.sqrt (c u) ≠ 0 := by nlinarith [hsqrtc u hu]
    have h2q : HasDerivAt (fun y => 2 * Real.sqrt (c y)) (2 * q1 u) u := (hq1 u hu).const_mul 2
    exact (hc2 u).div h2q hden
  have hq2abs : ∀ u ∈ U, |q2 u| ≤ 4 * ω ^ 2 := by
    intro u hu
    rw [hq2def]
    simp only
    rw [abs_div]
    have hs05 := hsqrtc u hu
    have hs1 := hsqrtc1 u
    have hdenge : (1:ℝ) ≤ |(2 * Real.sqrt (c u)) ^ 2| := by
      rw [abs_of_pos (by nlinarith : (0:ℝ) < (2 * Real.sqrt (c u)) ^ 2)]
      nlinarith
    have hnum : |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * Real.sqrt (c u))
        - c1 u * (2 * q1 u)| ≤ 4 * ω ^ 2 := by
      have e1 : |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * Real.sqrt (c u))|
          ≤ 2 * ω ^ 2 := by
        rw [abs_mul]
        calc |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L)))| * |2 * Real.sqrt (c u)|
            ≤ ω ^ 2 * 2 := by
              apply mul_le_mul (hc2abs u) ?_ (abs_nonneg _) (by positivity)
              rw [abs_of_pos (by nlinarith : (0:ℝ) < 2 * Real.sqrt (c u))]
              nlinarith
          _ = 2 * ω ^ 2 := by ring
      have e2 : |c1 u * (2 * q1 u)| ≤ 2 * ω ^ 2 := by
        rw [abs_mul]
        have h2q : |2 * q1 u| ≤ 2 * ω := by
          rw [abs_mul, show |(2:ℝ)| = 2 from abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left (hq1abs u hu) (by norm_num)
        calc |c1 u| * |2 * q1 u| ≤ ω * (2 * ω) :=
              mul_le_mul (hc1abs u) h2q (abs_nonneg _) hω0
          _ = 2 * ω ^ 2 := by ring
      calc |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * Real.sqrt (c u))
          - c1 u * (2 * q1 u)|
          ≤ |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * Real.sqrt (c u))|
            + |c1 u * (2 * q1 u)| := abs_sub _ _
        _ ≤ 4 * ω ^ 2 := by linarith
    calc |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * Real.sqrt (c u))
        - c1 u * (2 * q1 u)| / |(2 * Real.sqrt (c u)) ^ 2|
        ≤ |(-ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * Real.sqrt (c u))
            - c1 u * (2 * q1 u)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hdenge
      _ ≤ 4 * ω ^ 2 := by rw [div_one]; exact hnum
  set φf : ℝ → ℝ := Taper.phi ϱ L w with hφdef
  have hφC : ContDiff ℝ 3 φf := Taper.phi_contDiff hϱ hw0 hwL'
  have hφd : Differentiable ℝ φf := hφC.differentiable (by norm_num)
  have hφ1C : ContDiff ℝ 2 (deriv φf) := hφC.deriv'
  have hφ1d : Differentiable ℝ (deriv φf) := hφ1C.differentiable (by norm_num)
  have hφ1 : ∀ u, HasDerivAt φf (deriv φf u) u := fun u => (hφd u).hasDerivAt
  have hφ2 : ∀ u, HasDerivAt (deriv φf) (deriv (deriv φf) u) u := fun u => (hφ1d u).hasDerivAt
  have hφ1cont : Continuous (deriv φf) := hφ1C.continuous
  have hφ2cont : Continuous (deriv (deriv φf)) := hφ1C.continuous_deriv (by norm_num)
  have hD1 : ∀ u ∈ U, HasDerivAt (phiD ϱ lam L w) (q1 u * φf u + q u * deriv φf u) u := by
    intro u hu
    have h := (hq1 u hu).mul (hφ1 u)
    exact h
  have hder1 : ∀ u ∈ U, deriv (phiD ϱ lam L w) u = q1 u * φf u + q u * deriv φf u :=
    fun u hu => (hD1 u hu).deriv
  have hdd : ∀ x ∈ U, deriv (deriv (phiD ϱ lam L w)) x
      = q2 x * φf x + 2 * (q1 x * deriv φf x) + q x * deriv (deriv φf) x := by
    intro x hx
    have hEq : deriv (phiD ϱ lam L w) =ᶠ[nhds x]
        (fun u => q1 u * φf u + q u * deriv φf u) := by
      filter_upwards [hUopen.mem_nhds hx] with v hv
      exact hder1 v hv
    rw [hEq.deriv_eq]
    have hstep : HasDerivAt (fun u => q1 u * φf u + q u * deriv φf u)
        (q2 x * φf x + q1 x * deriv φf x + (q1 x * deriv φf x + q x * deriv (deriv φf) x)) x :=
      ((hq2 x hx).mul (hφ1 x)).add ((hq1 x hx).mul (hφ2 x))
    rw [hstep.deriv]
    ring
  have hsuppD : ∀ x : ℝ, L / 2 ≤ |x| → phiD ϱ lam L w x = 0 := fun x hx =>
    phiD_eq_zero hϱ hw0 hx
  have hrestr : ∫ u, |deriv (deriv (phiD ϱ lam L w)) u|
      = ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv (phiD ϱ lam L w)) u| :=
    integral_abs_eq_setIntegral (by positivity)
      (fun x hx => deriv2_eq_zero_outside hsuppD hx)
  rw [hrestr]
  have hpt : ∀ u ∈ Set.Icc (-(L/2)) (L/2), |deriv (deriv (phiD ϱ lam L w)) u|
      ≤ 4 * ω ^ 2 + 2 * ω * |deriv φf u| + |deriv (deriv φf) u| := by
    intro u hu
    have huU := hIccU hu
    rw [hdd u huU]
    have e1 : |q2 u * φf u| ≤ 4 * ω ^ 2 := by
      rw [abs_mul]
      calc |q2 u| * |φf u| ≤ (4 * ω ^ 2) * 1 := by
            apply mul_le_mul (hq2abs u huU) ?_ (abs_nonneg _) (by positivity)
            rw [hφdef, abs_of_nonneg (Taper.phi_nonneg hϱ u)]
            exact Taper.phi_le_one hϱ u
        _ = 4 * ω ^ 2 := mul_one _
    have e2 : |2 * (q1 u * deriv φf u)| ≤ 2 * ω * |deriv φf u| := by
      rw [abs_mul, abs_mul, show |(2:ℝ)| = 2 from abs_of_pos two_pos]
      calc 2 * (|q1 u| * |deriv φf u|) ≤ 2 * (ω * |deriv φf u|) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (hq1abs u huU) (abs_nonneg _)
        _ = 2 * ω * |deriv φf u| := by ring
    have e3 : |q u * deriv (deriv φf) u| ≤ |deriv (deriv φf) u| := by
      rw [abs_mul]
      have : |q u| ≤ 1 := by
        rw [hqdef, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hsqrtc1 u
      calc |q u| * |deriv (deriv φf) u| ≤ 1 * |deriv (deriv φf) u| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = _ := one_mul _
    calc |q2 u * φf u + 2 * (q1 u * deriv φf u) + q u * deriv (deriv φf) u|
        ≤ |q2 u * φf u + 2 * (q1 u * deriv φf u)| + |q u * deriv (deriv φf) u| := abs_add_le _ _
      _ ≤ |q2 u * φf u| + |2 * (q1 u * deriv φf u)| + |q u * deriv (deriv φf) u| := by
          linarith [abs_add_le (q2 u * φf u) (2 * (q1 u * deriv φf u))]
      _ ≤ _ := by linarith
  have iconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (4 * ω ^ 2 : ℝ))
      (Set.Icc (-(L/2)) (L/2)) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have iabs1 : MeasureTheory.IntegrableOn (fun u => 2 * ω * |deriv φf u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((hφ1cont.abs.continuousOn).integrableOn_compact isCompact_Icc).const_mul _
  have iabs2 : MeasureTheory.IntegrableOn (fun u => |deriv (deriv φf) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    (hφ2cont.abs.continuousOn).integrableOn_compact isCompact_Icc
  have isum : MeasureTheory.IntegrableOn (fun u => 4 * ω ^ 2 + 2 * ω * |deriv φf u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ => 4 * ω ^ 2 + 2 * ω * |deriv φf u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmajint : MeasureTheory.IntegrableOn
      (fun u => 4 * ω ^ 2 + 2 * ω * |deriv φf u| + |deriv (deriv φf) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ =>
      4 * ω ^ 2 + 2 * ω * |deriv φf u| + |deriv (deriv φf) u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hIφD : MeasureTheory.IntegrableOn (fun u => |deriv (deriv (phiD ϱ lam L w)) u|)
      (Set.Icc (-(L/2)) (L/2)) := by
    have hd1C : ContDiff ℝ 1 (deriv (phiD ϱ lam L w)) :=
      (phiD_contDiff hϱ h0 h1 hw0 hwL').deriv'
    have hcont2 : Continuous (deriv (deriv (phiD ϱ lam L w))) :=
      hd1C.continuous_deriv (by norm_num)
    exact (hcont2.abs.continuousOn).integrableOn_compact isCompact_Icc
  have hmono : ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv (phiD ϱ lam L w)) u|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2),
          (4 * ω ^ 2 + 2 * ω * |deriv φf u| + |deriv (deriv φf) u|) :=
    MeasureTheory.setIntegral_mono_on hIφD hmajint measurableSet_Icc hpt
  refine le_trans hmono ?_
  have hIg1 : Integrable (fun u => |deriv φf u|) := by
    apply hφ1cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have hgt : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : φf =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds hgt] with v hv
      rw [hφdef]
      exact Taper.phi_eq_zero hϱ hw0 (le_of_lt hv)
    rw [hEq.deriv_eq, deriv_const]
  have hIg2 : Integrable (fun u => |deriv (deriv φf) u|) := by
    apply hφ2cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have hgt : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    exact deriv2_eq_zero_outside (fun t ht => by
      rw [hφdef]; exact Taper.phi_eq_zero hϱ hw0 ht) hgt
  have hsplit2 : ∫ u in Set.Icc (-(L/2)) (L/2),
      (4 * ω ^ 2 + 2 * ω * |deriv φf u| + |deriv (deriv φf) u|)
      ≤ 4 * ω ^ 2 * L + 2 * ω * 2 + Taper.cRho ϱ / (2 * w) := by
    have ea : ∫ u in Set.Icc (-(L/2)) (L/2), (4 * ω ^ 2 + 2 * ω * |deriv φf u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2), (4 * ω ^ 2 : ℝ))
          + ∫ u in Set.Icc (-(L/2)) (L/2), (2 * ω * |deriv φf u|) :=
      MeasureTheory.integral_add iconst iabs1
    have eb : ∫ u in Set.Icc (-(L/2)) (L/2), (2 * ω * |deriv φf u|)
        = 2 * ω * ∫ u in Set.Icc (-(L/2)) (L/2), |deriv φf u| :=
      MeasureTheory.integral_const_mul _ _
    have e1 : ∫ u in Set.Icc (-(L/2)) (L/2), (4 * ω ^ 2 + 2 * ω * |deriv φf u|
        + |deriv (deriv φf) u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2), (4 * ω ^ 2 : ℝ))
          + 2 * ω * (∫ u in Set.Icc (-(L/2)) (L/2), |deriv φf u|)
          + ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv φf) u| := by
      calc ∫ u in Set.Icc (-(L/2)) (L/2),
            (4 * ω ^ 2 + 2 * ω * |deriv φf u| + |deriv (deriv φf) u|)
          = (∫ u in Set.Icc (-(L/2)) (L/2), (4 * ω ^ 2 + 2 * ω * |deriv φf u|))
            + ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv φf) u| :=
            MeasureTheory.integral_add isum iabs2
        _ = _ := by rw [ea, eb]
    rw [e1]
    have c1b : ∫ u in Set.Icc (-(L/2)) (L/2), (4 * ω ^ 2 : ℝ) ≤ 4 * ω ^ 2 * L := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      nlinarith [sq_nonneg ω]
    have c2b : ∫ u in Set.Icc (-(L/2)) (L/2), |deriv φf u| ≤ 2 := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg1
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hφdef]
      exact le_of_eq (Taper.integral_abs_deriv_phi hϱ hw0 hwL')
    have c3b : ∫ u in Set.Icc (-(L/2)) (L/2), |deriv (deriv φf) u|
        ≤ Taper.cRho ϱ / (2 * w) := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg2
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hφdef]
      rw [Taper.integral_abs_deriv2_phi hϱ hw0 hwL']
      rw [div_le_div_iff₀ hw0 (by positivity)]
      have hcr := Taper.cRho_eq ϱ
      have hsup0 : 0 ≤ Taper.supDeriv ϱ := Real.iSup_nonneg fun x => abs_nonneg _
      nlinarith [mul_nonneg hsup0 hw0.le]
    have hω0' : (0:ℝ) ≤ 2 * ω := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c2b hω0']
  refine le_trans hsplit2 ?_
  have hc4 : (0:ℝ) ≤ Taper.cRho ϱ := by linarith [Taper.four_le_cRho hϱ]
  have hωL : 4 * ω ^ 2 * L ≤ 16 / L := by
    calc 4 * ω ^ 2 * L ≤ 4 * (2/L) ^ 2 * L := by
          apply mul_le_mul_of_nonneg_right _ hL.le
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω0 hωle 2) (by norm_num)
      _ = 16 / L := by field_simp; ring
  have h4L : 16 / L ≤ 2 / w := by
    rw [div_le_div_iff₀ hL hw0]
    linarith
  have h2ω : 2 * ω * 2 ≤ 1 / w := by
    have h8 : 8 / L ≤ 1 / w := by
      rw [div_le_div_iff₀ hL hw0]
      linarith
    have h4ω : 2 * ω * 2 ≤ 8 / L := by
      have e : (8:ℝ) / L = 4 * (2 / L) := by ring
      rw [e]
      linarith
    linarith
  have hcrw : Taper.cRho ϱ / (2 * w) ≤ Taper.cRho ϱ / w := by
    apply div_le_div_of_nonneg_left hc4 hw0
    linarith
  have hcdt : (3 + Taper.cRho ϱ) / w ≤ cDT ϱ lam / w := by
    apply div_le_div_of_nonneg_right ?_ hw0.le
    unfold cDT
    nlinarith [hc4, sq_nonneg lam]
  calc 4 * ω ^ 2 * L + 2 * ω * 2 + Taper.cRho ϱ / (2 * w)
      ≤ 2 / w + 1 / w + Taper.cRho ϱ / w := by linarith [hωL, h4L, h2ω, hcrw]
    _ = (3 + Taper.cRho ϱ) / w := by
        field_simp
        ring
    _ ≤ cDT ϱ lam / w := hcdt
private theorem edge_estimate {h p : ℝ → ℝ} {L w : ℝ} (_hL : 0 < L) (hw0 : 0 < w)
    (hwL : 2 * w ≤ L) (hh : ∀ u, |h u| ≤ 1) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    (hpl : ∀ u : ℝ, |u| ≤ L/2 - w → p u = 1) (hsupp : ∀ u : ℝ, L/2 ≤ |u| → p u = 0)
    (hpc : Continuous p) (hhc : Continuous h) :
    |(∫ u, h u * p u) - ∫ u in Set.Icc (-(L/2)) (L/2), h u| ≤ 2 * w := by
  have hrestr : ∫ u, h u * p u = ∫ u in Set.Icc (-(L/2)) (L/2), h u * p u := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have : L / 2 ≤ |x| := by
      rcases hx with hc | hc
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    rw [hsupp x this, mul_zero]
  have hIhp : MeasureTheory.IntegrableOn (fun u => h u * p u) (Set.Icc (-(L/2)) (L/2)) :=
    ((hhc.mul hpc).continuousOn).integrableOn_compact isCompact_Icc
  have hIh : MeasureTheory.IntegrableOn h (Set.Icc (-(L/2)) (L/2)) :=
    (hhc.continuousOn).integrableOn_compact isCompact_Icc
  have hsub : (∫ u, h u * p u) - ∫ u in Set.Icc (-(L/2)) (L/2), h u
      = ∫ u in Set.Icc (-(L/2)) (L/2), (h u * p u - h u) := by
    rw [hrestr, ← MeasureTheory.integral_sub hIhp hIh]
  rw [hsub]
  set maj : ℝ → ℝ := fun u => (Set.Icc (-(L/2)) (-(L/2) + w)).indicator (1 : ℝ → ℝ) u
      + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u with hmaj
  have hImaj : Integrable maj := by
    apply Integrable.add
    · exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hind0 : ∀ (s : Set ℝ) (u : ℝ), 0 ≤ s.indicator (1 : ℝ → ℝ) u := fun s u =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hptw : ∀ u ∈ Set.Icc (-(L/2)) (L/2), |h u * p u - h u| ≤ maj u := by
    intro u hu
    have hmaj0 : 0 ≤ maj u := by
      rw [hmaj]
      exact add_nonneg (hind0 _ u) (hind0 _ u)
    rcases le_or_gt |u| (L/2 - w) with hpl' | hedge
    · rw [hpl u hpl', mul_one, sub_self, abs_zero]
      exact hmaj0
    · have hbound : |h u * p u - h u| ≤ 1 := by
        have e : h u * p u - h u = h u * (p u - 1) := by ring
        rw [e, abs_mul]
        calc |h u| * |p u - 1| ≤ 1 * 1 := by
              apply mul_le_mul (hh u) ?_ (abs_nonneg _) zero_le_one
              rw [abs_le]
              exact ⟨by linarith [hp0 u], by linarith [hp1 u]⟩
          _ = 1 := mul_one 1
      have hone : (1:ℝ) ≤ maj u := by
        rw [hmaj]
        show (1:ℝ) ≤ (Set.Icc (-(L/2)) (-(L/2) + w)).indicator (1 : ℝ → ℝ) u
          + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u
        rcases le_or_gt u 0 with hneg | hpos
        · have hu1 : u ∈ Set.Icc (-(L/2)) (-(L/2) + w) := by
            refine ⟨hu.1, ?_⟩
            have habs : |u| = -u := abs_of_nonpos hneg
            rw [habs] at hedge
            linarith
          have := hind0 (Set.Icc (L/2 - w) (L/2)) u
          rw [Set.indicator_of_mem hu1, Pi.one_apply]
          linarith
        · have hu1 : u ∈ Set.Icc (L/2 - w) (L/2) := by
            refine ⟨?_, hu.2⟩
            have habs : |u| = u := abs_of_pos hpos
            rw [habs] at hedge
            linarith
          have := hind0 (Set.Icc (-(L/2)) (-(L/2) + w)) u
          rw [Set.indicator_of_mem hu1, Pi.one_apply]
          linarith
      linarith
  calc |∫ u in Set.Icc (-(L/2)) (L/2), (h u * p u - h u)|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2), |h u * p u - h u| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.Icc (-(L/2)) (L/2), maj u := by
        apply MeasureTheory.setIntegral_mono_on
          (((hhc.mul hpc).sub hhc).abs.continuousOn.integrableOn_compact isCompact_Icc)
          hImaj.integrableOn measurableSet_Icc hptw
    _ ≤ ∫ u, maj u :=
        MeasureTheory.setIntegral_le_integral hImaj
          (MeasureTheory.ae_of_all _ fun u => by
            rw [hmaj]
            apply add_nonneg <;> exact Set.indicator_nonneg (fun _ _ => zero_le_one) u)
    _ = 2 * w := by
        rw [hmaj]
        rw [MeasureTheory.integral_add
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))]
        rw [MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
          Real.volume_Icc, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring
private theorem integral_scale {v : ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    ∫ u in (-(L/2))..(L/2), v (u / L) = L * ∫ s in (-(1:ℝ)/2)..(1/2), v s := by
  rw [intervalIntegral.integral_comp_div (f := v) hL.ne', smul_eq_mul,
    show -(L/2) / L = -(1:ℝ)/2 by field_simp; try ring,
    show L/2 / L = (1:ℝ)/2 by rw [div_div]; rw [div_eq_div_iff (by positivity) (by norm_num)]; ring]
theorem bD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiD ϱ lam L w u ^ 4) - bStar lam| ≤ 4 * w / L := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hsub : bStar lam = L⁻¹ * ∫ u in Set.Icc (-(L/2)) (L/2), vStar lam (u / L) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(L/2) ≤ L/2),
      integral_scale (v := fun s => vStar lam s ^ 2) hL]
    unfold bStar
    field_simp
  have hwin : ∫ u, phiD ϱ lam L w u ^ 4
      = ∫ u, vStar lam (u / L) ^ 2 * Taper.phi ϱ L w u ^ 4 := by
    have e : (fun u => phiD ϱ lam L w u ^ 4)
        = fun u => vStar lam (u / L) ^ 2 * Taper.phi ϱ L w u ^ 4 := by
      have h2 := phiD_sq_eq hϱ h0 h1 hw0 hwL'
      funext u
      have := congrFun h2 u
      calc phiD ϱ lam L w u ^ 4 = (phiD ϱ lam L w u ^ 2) ^ 2 := by ring
        _ = (vStar lam (u / L) * Taper.phi ϱ L w u ^ 2) ^ 2 := by rw [this]
        _ = vStar lam (u / L) ^ 2 * Taper.phi ϱ L w u ^ 4 := by ring
    rw [e]
  rw [hwin, hsub]
  have hcore := edge_estimate (h := fun u => vStar lam (u / L) ^ 2)
    (p := fun u => Taper.phi ϱ L w u ^ 4) hL hw0 hwL'
    (fun u => by
      rw [abs_pow]
      calc |vStar lam (u / L)| ^ 2 ≤ 1 ^ 2 := by
            apply pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            unfold vStar
            exact Real.abs_cos_le_one _
        _ = 1 := one_pow 2)
    (fun u => by positivity)
    (fun u => by
      calc Taper.phi ϱ L w u ^ 4 ≤ 1 ^ 4 :=
            pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 4
        _ = 1 := one_pow 4)
    (fun u hu => by
      show Taper.phi ϱ L w u ^ 4 = 1
      rw [Taper.phi_eq_one hϱ hw0 hu, one_pow])
    (fun u hu => by
      show Taper.phi ϱ L w u ^ 4 = 0
      rw [Taper.phi_eq_zero hϱ hw0 hu, zero_pow (by norm_num : (4:ℕ) ≠ 0)])
    ((Taper.phi_continuous hϱ hw0 hwL').pow 4)
    (by
      unfold vStar
      fun_prop)
  have e : L⁻¹ * (∫ u, vStar lam (u / L) ^ 2 * Taper.phi ϱ L w u ^ 4)
      - L⁻¹ * ∫ u in Set.Icc (-(L/2)) (L/2), vStar lam (u / L) ^ 2
      = L⁻¹ * ((∫ u, vStar lam (u / L) ^ 2 * Taper.phi ϱ L w u ^ 4)
        - ∫ u in Set.Icc (-(L/2)) (L/2), vStar lam (u / L) ^ 2) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < L⁻¹)]
  calc L⁻¹ * |(∫ u, vStar lam (u / L) ^ 2 * Taper.phi ϱ L w u ^ 4)
      - ∫ u in Set.Icc (-(L/2)) (L/2), vStar lam (u / L) ^ 2|
      ≤ L⁻¹ * (2 * w) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ ≤ 4 * w / L := by
        rw [div_eq_mul_inv]
        nlinarith [hw0.le, inv_pos.mpr hL]
section JMoment
end JMoment
section AutocorrC1
open scoped Convolution
variable {h : ℝ → ℝ}
end AutocorrC1
end ThmD
end Zeta23
end
end

-- Zeta23.ThmE.Hypotheses
section
open scoped BigOperators ArithmeticFunction ComplexConjugate
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
namespace ThmE
def ell1q (q : ℕ) (T : ℝ) : ℝ := Real.log (q * T / (2 * Real.pi)) + 2 * Real.log 2 - 1
def muq (κ : ℕ) (q : ℕ) (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (Real.log (q / Real.pi) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * τ / 2)).re)
def PXc (c : ℕ → ℂ) (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
    ((Λ n : ℝ) : ℂ) * c n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * τ)).re
def nuXc (κ q : ℕ) (c : ℕ → ℂ) (X : ℝ) (τ : ℝ) : ℝ := muq κ q τ + PXc c X τ
structure CoeffOK (q : ℕ) (c : ℕ → ℂ) : Prop where
  norm_le : ∀ n, ‖c n‖ ≤ 1
  vanish : ∀ n, ¬ Nat.Coprime n q → c n = 0
structure CoeffUnimodular (q : ℕ) (c : ℕ → ℂ) : Prop extends CoeffOK q c where
  norm_eq : ∀ n, 0 < n → Nat.Coprime n q → ‖c n‖ = 1
structure GammaFactsChi (κ q : ℕ) : Prop where
  even : ∀ τ : ℝ, muq κ q (-τ) = muq κ q τ
  smooth : ContDiff ℝ ⊤ (muq κ q)
  monotoneOn : MonotoneOn (muq κ q) (Ici 0)
  mu_zero_le : ∀ τ : ℝ, muq κ q 0 ≤ muq κ q τ
  neg_one_lt_mu_zero : -1 < muq κ q 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv (muq κ q) τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2
section PXcUnfold
lemma natCast_cpow_neg_half_sub_I_mul {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    (n : ℂ) ^ (-(1/2 : ℂ) - Complex.I * τ)
      = (((n : ℝ) ^ (-(1/2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ * Real.log n))) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show ((n : ℂ)) = (((n : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [hlog, show ((Real.log n : ℝ) : ℂ) * (-(1/2 : ℂ) - Complex.I * τ)
      = ((-(Real.log n) / 2 : ℝ) : ℂ) + -(Complex.I * (τ * Real.log n)) by push_cast; ring,
    Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_exp]
  norm_cast
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
  ring_nf
lemma exp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ)))
      = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, show ((-θ : ℝ) : ℂ) = -((θ : ℝ) : ℂ) by push_cast; ring,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring
lemma PXc_eq_sum_cos_sin (c : ℕ → ℂ) (X τ : ℝ) :
    PXc c X τ = -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      (Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) *
        ((c n).re * Real.cos (τ * Real.log n) + (c n).im * Real.sin (τ * Real.log n)) := by
  unfold PXc
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  rw [natCast_cpow_neg_half_sub_I_mul hn0,
    show -(Complex.I * ((τ : ℂ) * ((Real.log n : ℝ) : ℂ)))
      = -(Complex.I * ((τ * Real.log n : ℝ) : ℂ)) by push_cast; ring,
    exp_neg_I_mul_ofReal]
  have e1 : ((Λ n : ℝ) : ℂ) * c n * ((((n : ℝ) ^ (-(1/2 : ℝ)) : ℝ) : ℂ)
      * (((Real.cos (τ * Real.log n) : ℝ) : ℂ) - ((Real.sin (τ * Real.log n) : ℝ) : ℂ) * Complex.I))
      = ((((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ)
        * (c n * (((Real.cos (τ * Real.log n) : ℝ) : ℂ)
            - ((Real.sin (τ * Real.log n) : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [e1, Complex.re_ofReal_mul]
  have hw : (c n * (((Real.cos (τ * Real.log n) : ℝ) : ℂ)
      - ((Real.sin (τ * Real.log n) : ℝ) : ℂ) * Complex.I)).re
      = (c n).re * Real.cos (τ * Real.log n) + (c n).im * Real.sin (τ * Real.log n) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hw]
end PXcUnfold
end ThmE
end Zeta23
end
end

-- Zeta23.Chebyshev
section
namespace Zeta23
namespace Cheb
open Real Finset Chebyshev
open ArithmeticFunction hiding log
section Cheb2
theorem chebyshevMertens : ChebyshevMertens where
  cheb1a := ⟨Real.log 4 + 4, fun x hx => sum_vonMangoldt_le (by linarith)⟩
  cheb1b := sum_vonMangoldt_div_sqrt_le_three
  cheb1c := ⟨4 * Real.log 4 + 40, fun x hx => sum_vonMangoldt_div_sqrt_mul_log_le hx⟩
  cheb1d := ⟨Real.log 4 + 4, fun x hx => sum_vonMangoldt_sq_le (by linarith)⟩
  cheb2a := by
    obtain ⟨C, _, h⟩ := sum_vonMangoldt_sq_div_eq
    exact ⟨C, fun x hx => h x hx⟩
  cheb2b := by
    obtain ⟨C, _, h⟩ := sum_vonMangoldt_sq_div_mul_log_sub_eq
    exact ⟨C, fun x hx => h x hx⟩
end Cheb2
end Cheb
end Zeta23
end

-- Zeta23.PiFacts
section
namespace Zeta23
open Real
theorem PiX_abs_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    |PiX X τ| ≤ 3 * Real.sqrt X / (1 + |τ|) := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ0 : (0 : ℝ) < Real.pi := by linarith
  have hu : (0 : ℝ) < 1 + |τ| := by positivity
  have hu1 : (1 : ℝ) ≤ 1 + |τ| := by
    have := abs_nonneg τ
    linarith
  have hv : (0 : ℝ) < 1 / 4 + τ ^ 2 := by positivity
  have hq : (1 + |τ|) ^ 2 ≤ 5 * (1 / 4 + τ ^ 2) := by
    nlinarith [sq_nonneg (2 * |τ| - 1 / 2), sq_abs τ, abs_nonneg τ]
  have hsX : (1 : ℝ) ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hX
  have hsX0 : (0 : ℝ) < Real.sqrt X := by linarith
  have hsqrt5 : Real.sqrt 5 ≤ 9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    norm_num
  have hsqrt5nn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  set s : ℂ := 1 / 2 + Complex.I * (τ : ℂ) with hs
  have hsre : s.re = 1 / 2 := by simp [hs]
  have hsim : s.im = τ := by simp [hs]
  have hnormsq : ‖s‖ ^ 2 = 1 / 4 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]
    ring
  have hspos : (0 : ℝ) < ‖s‖ := by
    nlinarith [norm_nonneg s, hnormsq, hv]
  have hW : ‖(X : ℂ) ^ s - 1‖ ≤ 2 * Real.sqrt X := by
    have hcpow : ‖(X : ℂ) ^ s‖ = Real.sqrt X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, hsre, Real.sqrt_eq_rpow]
    calc ‖(X : ℂ) ^ s - 1‖ ≤ ‖(X : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.sqrt X + 1 := by rw [hcpow, norm_one]
      _ ≤ 2 * Real.sqrt X := by linarith
  have husqrt : 1 + |τ| ≤ Real.sqrt 5 * ‖s‖ := by
    have hsq : (1 + |τ|) ^ 2 ≤ (Real.sqrt 5 * ‖s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hnormsq]
      exact hq
    nlinarith [hsq, hu.le, mul_nonneg hsqrt5nn hspos.le]
  have hPiX : PiX X τ = 1 / (2 * Real.pi * (1 / 4 + τ ^ 2))
      + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re := by
    simp only [PiX, hs]
  have hAu : |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))| * (1 + |τ|) ≤ 5 / (2 * Real.pi) := by
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hu5v : 1 + |τ| ≤ 5 * (1 / 4 + τ ^ 2) := by nlinarith [hq, hu1]
    nlinarith [mul_nonneg hπ0.le (sub_nonneg.mpr hu5v)]
  have hBu : |(1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
      ≤ 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by
    have hrew : |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := by
      calc |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖((X : ℂ) ^ s - 1) / s‖ :=
            Complex.abs_re_le_norm _
        _ = ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := norm_div _ _
    have hcore : |(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
        ≤ 2 * Real.sqrt X * Real.sqrt 5 := by
      calc |(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
          ≤ (‖(X : ℂ) ^ s - 1‖ / ‖s‖) * (1 + |τ|) :=
            mul_le_mul_of_nonneg_right hrew hu.le
        _ ≤ (‖(X : ℂ) ^ s - 1‖ / ‖s‖) * (Real.sqrt 5 * ‖s‖) := by
            have hfrac : (0 : ℝ) ≤ ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := by positivity
            exact mul_le_mul_of_nonneg_left husqrt hfrac
        _ = ‖(X : ℂ) ^ s - 1‖ * Real.sqrt 5 := by
            field_simp
        _ ≤ (2 * Real.sqrt X) * Real.sqrt 5 :=
            mul_le_mul_of_nonneg_right hW hsqrt5nn
        _ = 2 * Real.sqrt X * Real.sqrt 5 := by ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi), mul_assoc]
    calc 1 / Real.pi * (|(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|))
        ≤ 1 / Real.pi * (2 * Real.sqrt X * Real.sqrt 5) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by ring
  have hconst : 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi
      ≤ 3 * Real.sqrt X := by
    have hinv : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ0.ne'
    have hinvpos : (0 : ℝ) < Real.pi⁻¹ := by positivity
    have hinv3 : Real.pi⁻¹ ≤ 1 / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      nlinarith [hinv, hπ]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e2 : (2 * Real.pi)⁻¹ = 2⁻¹ * Real.pi⁻¹ := by
      rw [mul_inv]
    rw [e2]
    nlinarith [hsqrt5, hsX, hinv3, hinvpos, hsX0,
      mul_nonneg hinvpos.le hsX0.le, mul_le_mul_of_nonneg_right hinv3 hsX0.le]
  rw [le_div_iff₀ hu, hPiX]
  calc |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))
        + 1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
      ≤ (|1 / (2 * Real.pi * (1 / 4 + τ ^ 2))|
        + |1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re|) * (1 + |τ|) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hu.le
    _ = |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))| * (1 + |τ|)
        + |1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|) := by ring
    _ ≤ 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := add_le_add hAu hBu
    _ ≤ 3 * Real.sqrt X := hconst
theorem PiX_bound :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ τ : ℝ, |PiX X τ| ≤ 3 * Real.sqrt X / (1 + |τ|) :=
  ⟨1, le_rfl, fun _ hX τ => PiX_abs_le hX τ⟩
theorem PiX_continuous {X : ℝ} (hX : 0 < X) : Continuous (PiX X) := by
  have hXc0 : (X : ℂ) ≠ 0 := by
    exact_mod_cast hX.ne'
  have hscont : Continuous fun τ : ℝ => (1 / 2 + Complex.I * (τ : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hsne : ∀ τ : ℝ, (1 / 2 + Complex.I * (τ : ℂ)) ≠ 0 := by
    intro τ h
    have hre := congrArg Complex.re h
    simp at hre
  unfold PiX
  simp only []
  refine Continuous.add ?_ ?_
  · refine Continuous.div continuous_const ?_ fun τ => ?_
    · exact continuous_const.mul (continuous_const.add (continuous_pow 2))
    · positivity
  · refine continuous_const.mul (Complex.continuous_re.comp ?_)
    refine Continuous.div ?_ hscont hsne
    exact (hscont.const_cpow (Or.inl hXc0)).sub continuous_const
section NuBound
end NuBound
end Zeta23
end

-- Zeta23.PrimeSideA.EndsCore
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators
namespace Zeta23
namespace PrimeSide
def NuBound (p : Setting) (B : ℝ) (ν : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, |ν τ| ≤ B + max (Real.log (|τ| / (4 * p.T))) 0
variable {cϱ : ℝ} (p : Setting) (F : LocalFun) (ν : ℝ → ℝ)
def rho (τ : ℝ) : ℝ := F.a * p.L ^ 2 - ∑ k : Fin p.d, F.phiHat (τ - p.tau k) ^ 2
variable {p F ν}
section Structure
variable {B : ℝ}
end Structure
section PsiToolkit
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end PsiToolkit
section Kbounds
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end Kbounds
end PrimeSide
end Zeta23
end
end

-- Zeta23.ThmE.PrimeSideChi
section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace Zeta23
namespace ThmE
open Zeta23.PrimeSide
variable (κ q : ℕ) (c : ℕ → ℂ)
def MtotalChiA (p : Setting) (F : LocalFun) : ℝ :=
  Mform F.Phi p.T (nuXc κ q c p.X) (nuXc κ q c p.X)
variable {cϱ lam : ℝ}
section RegimeChi
lemma muq_abs_le (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ p : Setting, T₀ ≤ p.T →
      ∀ τ ∈ Set.Icc p.T (2 * p.T), |muq κ q τ| ≤ C * Zeta23.l p.T := by
  obtain ⟨Cs, hCs⟩ := hΓq.stirling
  refine ⟨Real.log q + Real.log 2 + 1 + |Cs|, 2 * π * Real.exp 1, ?_, ?_⟩
  · have h1 : (0:ℝ) ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
    positivity
  intro p hT τ hτ
  have hπ : (0:ℝ) < π := Real.pi_pos
  have he1 : (1:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hT0 : 2 * π ≤ p.T := by nlinarith
  have hl1 : 1 ≤ Zeta23.l p.T := by
    rw [Zeta23.l, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hτpos : (0:ℝ) < τ := by nlinarith [hτ.1, Real.pi_gt_three]
  have hτ1 : 1 ≤ |τ| := by
    rw [abs_of_pos hτpos]
    nlinarith [hτ.1, Real.pi_gt_three]
  have hst := hCs τ hτ1
  have hq0 : (0:ℝ) < q := by exact_mod_cast lt_of_lt_of_le zero_lt_one hq
  have hx1 : (1:ℝ) ≤ (q:ℝ) * |τ| / (2 * π) := by
    rw [le_div_iff₀ (by positivity), abs_of_pos hτpos]
    have h2 : 2 * π ≤ τ := le_trans hT0 hτ.1
    have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    nlinarith
  have hlog0 : 0 ≤ Real.log ((q:ℝ) * |τ| / (2 * π)) := Real.log_nonneg hx1
  have hlogup : Real.log ((q:ℝ) * |τ| / (2 * π)) ≤ Real.log q + Real.log 2 + Zeta23.l p.T := by
    have hτT : |τ| ≤ 2 * p.T := by
      rw [abs_of_pos hτpos]
      exact hτ.2
    calc Real.log ((q:ℝ) * |τ| / (2 * π)) ≤ Real.log ((q:ℝ) * (2 * p.T) / (2 * π)) := by
          apply Real.log_le_log (by positivity)
          gcongr
      _ = Real.log q + Real.log 2 + Zeta23.l p.T := by
          have hTpos : (0:ℝ) < p.T := by nlinarith
          rw [show (q:ℝ) * (2 * p.T) / (2 * π) = (q:ℝ) * (2 * (p.T / (2 * π))) by ring,
            Real.log_mul (ne_of_gt hq0) (by positivity),
            Real.log_mul (by norm_num) (ne_of_gt (by positivity : (0:ℝ) < p.T / (2 * π))), Zeta23.l]
          ring
  have hCsb : Cs / τ ^ 2 ≤ |Cs| := by
    calc Cs / τ ^ 2 ≤ |Cs| / τ ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |Cs| / 1 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
          nlinarith [sq_abs τ]
      _ = |Cs| := div_one _
  have h2π : (1:ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
  calc |muq κ q τ|
      = |(muq κ q τ - (1 / (2 * π)) * Real.log ((q:ℝ) * |τ| / (2 * π)))
          + (1 / (2 * π)) * Real.log ((q:ℝ) * |τ| / (2 * π))| := by ring_nf
    _ ≤ |muq κ q τ - (1 / (2 * π)) * Real.log ((q:ℝ) * |τ| / (2 * π))|
          + |(1 / (2 * π)) * Real.log ((q:ℝ) * |τ| / (2 * π))| := abs_add_le _ _
    _ ≤ |Cs| + (Real.log q + Real.log 2 + Zeta23.l p.T) := by
        have e1 : |(1 / (2 * π)) * Real.log ((q:ℝ) * |τ| / (2 * π))|
            ≤ Real.log q + Real.log 2 + Zeta23.l p.T := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π)), abs_of_nonneg hlog0]
          calc 1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))
              ≤ 1 * Real.log ((q:ℝ) * |τ| / (2 * π)) := by
                apply mul_le_mul_of_nonneg_right _ hlog0
                rw [div_le_one (by positivity)]
                exact h2π
            _ = Real.log ((q:ℝ) * |τ| / (2 * π)) := one_mul _
            _ ≤ Real.log q + Real.log 2 + Zeta23.l p.T := hlogup
        linarith [hst.trans hCsb]
    _ ≤ (Real.log q + Real.log 2 + 1 + |Cs|) * Zeta23.l p.T := by
        have hlq : (0:ℝ) ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
        have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
        nlinarith [abs_nonneg Cs]
end RegimeChi
section PPartChi
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end PPartChi
section MuqAnalytic
variable {κ q : ℕ}
lemma muq_linear_bound (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ, |muq κ q τ| ≤ M + |τ| := by
  obtain ⟨C, hC⟩ := hΓq.stirling
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΓq.smooth.continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hlq : (0:ℝ) ≤ Real.log q := Real.log_nonneg hq1
  refine ⟨max M₁ (1 + Real.log q + |C|), le_max_of_le_right (by positivity), fun τ => ?_⟩
  rcases le_or_gt 1 |τ| with h1 | h1
  · have hst := hC τ h1
    have hq0 : (0:ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
    have hx : 0 < (q:ℝ) * |τ| / (2 * π) := by positivity
    have hπ3 := Real.pi_gt_three
    have hlog : |Real.log ((q:ℝ) * |τ| / (2 * π))| ≤ Real.log q + |τ| + 2 * π := by
      rw [abs_le]
      constructor
      · have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
        rw [Real.log_inv] at h2
        have h3 : ((q:ℝ) * |τ| / (2 * π))⁻¹ ≤ 2 * π := by
          rw [inv_div, div_le_iff₀ (by positivity : (0:ℝ) < (q:ℝ) * |τ|)]
          nlinarith [mul_le_mul hq1 h1 zero_le_one (le_trans zero_le_one hq1), Real.pi_pos]
        nlinarith
      · have h2 : Real.log ((q:ℝ) * |τ| / (2 * π)) ≤ Real.log ((q:ℝ) * |τ|) := by
          apply Real.log_le_log hx
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (le_trans zero_le_one hq1) (abs_nonneg τ), Real.pi_gt_three]
        have h3 : Real.log ((q:ℝ) * |τ|) = Real.log q + Real.log |τ| :=
          Real.log_mul (by positivity) (by positivity)
        have h4 : Real.log |τ| ≤ |τ| - 1 := by
          have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h1)
          linarith
        nlinarith
    have hCτ : C / τ ^ 2 ≤ |C| := by
      calc C / τ ^ 2 ≤ |C| / τ ^ 2 := by gcongr; exact le_abs_self _
        _ ≤ |C| / 1 := by
            apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
            nlinarith [sq_abs τ]
        _ = |C| := div_one _
    have h2 : |1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))| ≤ Real.log q + 1 + |τ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]
      have h2π1 : (1:ℝ) ≤ 2 * π := by nlinarith
      have e1 : 1 / (2 * π) * |Real.log ((q:ℝ) * |τ| / (2 * π))|
          ≤ 1 / (2 * π) * (Real.log q + |τ| + 2 * π) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have e2 : 1 / (2 * π) * (Real.log q + |τ| + 2 * π)
          = (Real.log q + |τ|) / (2 * π) + 1 := by field_simp
      have e3 : (Real.log q + |τ|) / (2 * π) ≤ Real.log q + |τ| := by
        apply div_le_self (by positivity)
        exact h2π1
      linarith
    calc |muq κ q τ|
        = |(muq κ q τ - 1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π)))
            + 1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))| := by ring_nf
      _ ≤ |muq κ q τ - 1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))|
            + |1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))| := abs_add_le _ _
      _ ≤ |C| + (Real.log q + 1 + |τ|) := add_le_add (hst.trans hCτ) h2
      _ ≤ max M₁ (1 + Real.log q + |C|) + |τ| := by
          linarith [le_max_right M₁ (1 + Real.log q + |C|)]
  · have := hM₁ τ ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
    simp only [Real.norm_eq_abs] at this
    linarith [le_max_left M₁ (1 + Real.log q + |C|), abs_nonneg τ]
lemma muq_increment_bound (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |muq κ q (t + r) - muq κ q t| ≤ K * (|r| + r ^ 2) / t := by
  obtain ⟨C₁, hC₁⟩ := hΓq.deriv_bound
  obtain ⟨M, hM0, hM⟩ := muq_linear_bound hΓq hq
  refine ⟨max (2 * |C₁|) (18 * M + 18), le_max_of_le_right (by positivity), fun t ht r => ?_⟩
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ ht0]
  rcases le_or_gt |r| (t / 2) with hr | hr
  · have hmvt : ‖muq κ q (t + r) - muq κ q t‖ ≤ (2 * |C₁| / t) * ‖(t + r) - t‖ := by
      apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (t / 2) (3 * t / 2))
      · intro x _
        exact hΓq.smooth.contDiffAt.differentiableAt (by simp)
      · intro x hx
        have hx1 : 1 ≤ |x| := by
          rw [abs_of_pos (by linarith [hx.1])]
          linarith [hx.1]
        calc ‖deriv (muq κ q) x‖ = |deriv (muq κ q) x| := Real.norm_eq_abs _
          _ ≤ C₁ / |x| := hC₁ x hx1
          _ ≤ |C₁| / |x| := by gcongr; exact le_abs_self _
          _ ≤ |C₁| / (t / 2) := by
              apply div_le_div_of_nonneg_left (abs_nonneg _) (by linarith)
              rw [abs_of_pos (by linarith [hx.1])]
              exact hx.1
          _ = 2 * |C₁| / t := by field_simp
      · exact convex_Icc _ _
      · constructor <;> linarith
      · constructor <;> linarith [le_abs_self r, neg_abs_le r]
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
    calc |muq κ q (t + r) - muq κ q t| * t ≤ (2 * |C₁| / t * |r|) * t := by gcongr
      _ = 2 * |C₁| * |r| := by field_simp
      _ ≤ max (2 * |C₁|) (18 * M + 18) * (|r| + r ^ 2) := by
          nlinarith [le_max_left (2 * |C₁|) (18 * M + 18), abs_nonneg r, sq_nonneg r,
            le_max_right (2 * |C₁|) (18 * M + 18)]
  · have h1 : |muq κ q (t + r) - muq κ q t| ≤ 2 * M + 2 + 7 * |r| := by
      calc |muq κ q (t + r) - muq κ q t| ≤ |muq κ q (t + r)| + |muq κ q t| := abs_sub _ _
        _ ≤ (M + |t + r|) + (M + |t|) := add_le_add (hM _) (hM _)
        _ ≤ (M + (|t| + |r|)) + (M + |t|) := by linarith [abs_add_le t r]
        _ = 2 * M + 2 * |t| + |r| := by ring
        _ ≤ 2 * M + 2 + 7 * |r| := by
            rw [abs_of_pos ht0]
            nlinarith
    calc |muq κ q (t + r) - muq κ q t| * t ≤ (2 * M + 2 + 7 * |r|) * t := by gcongr
      _ ≤ (2 * M + 2 + 7 * |r|) * (2 * |r|) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4 * M + 4) * |r| + 14 * |r| ^ 2 := by ring
      _ = (4 * M + 4) * |r| + 14 * r ^ 2 := by rw [sq_abs]
      _ ≤ max (2 * |C₁|) (18 * M + 18) * (|r| + r ^ 2) := by
          nlinarith [le_max_right (2 * |C₁|) (18 * M + 18), abs_nonneg r, sq_nonneg r, hM0]
end MuqAnalytic
section KernelChi
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end KernelChi
lemma PXc_continuous (_hX : 0 < X) : Continuous (PXc c X) := by
  unfold PXc
  apply Continuous.mul continuous_const
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  apply Continuous.mul continuous_const
  apply Continuous.const_cpow ?_ (Or.inl hnC)
  fun_prop
section TraceChi
variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {κ q : ℕ} {c : ℕ → ℂ}
end TraceChi
theorem eq_Msplit_chi (hΓq : GammaFactsChi κ q) (hc : CoeffOK q c)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ T₀ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F →
      MtotalChiA κ q c p F
        = Mform F.Phi p.T (muq κ q) (muq κ q)
          + Mform F.Phi p.T (PXc c p.X) (PXc c p.X)
          + 2 * Mform F.Phi p.T (muq κ q) (PXc c p.X) := by
  refine ⟨1, fun p F hplam hT hF => ?_⟩
  have hμc : Continuous (muq κ q) := hΓq.smooth.continuous
  have hPc : Continuous (PXc c p.X) := PXc_continuous c p.X_pos
  have hΦ : Continuous F.Phi := hF.Phi_contDiff.continuous
  have hΦe : ∀ r, F.Phi (-r) = F.Phi r := hF.Phi_even
  have hsum : Continuous (muq κ q + PXc c p.X) := hμc.add hPc
  have he : MtotalChiA κ q c p F = Mform F.Phi p.T (muq κ q + PXc c p.X) (muq κ q + PXc c p.X) := by
    unfold MtotalChiA nuXc
    rfl
  rw [he, Mform_add_left hΦ hμc hPc hsum, Mform_add_right hΦ hμc hPc hμc,
    Mform_add_right hΦ hμc hPc hPc, Mform_comm hΦe (PXc c p.X) (muq κ q)]
  ring
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.MuMuChi
section
noncomputable section
open MeasureTheory Real Set
open scoped BigOperators
namespace Zeta23
namespace ThmE
open Zeta23.PrimeSide
variable {cϱ : ℝ} {κ : ℕ} {q : ℕ}
section Core
variable {p : Setting} {F : LocalFun}
theorem abs_inner_sub_le_chi (hΓq : GammaFactsChi κ q) (hT2 : 2 ≤ p.T)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hμl : ∀ τ ∈ Icc p.T (2 * p.T), |muq κ q τ| ≤ A)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hKinc : ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |muq κ q (t + r) - muq κ q t| ≤ K * (|r| + r ^ 2) / t)
    (x : ℝ) :
    |(∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ')
        - ∫ τ' in Icc p.T (2 * p.T), muq κ q τ' ^ 2|
      ≤ (A ^ 2 + A * K) * |x| + A * K * x ^ 2 := by
  have hμc : Continuous (muq κ q) := hΓq.smooth.continuous
  have hT0 : (0 : ℝ) < p.T := by linarith
  have hcnn : 0 ≤ ∫ τ' in Icc p.T (2 * p.T), muq κ q τ' ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun τ' _ => sq_nonneg _
  have hsq_bound : ∀ τ' ∈ Icc p.T (2 * p.T), ‖muq κ q τ' ^ 2‖ ≤ A ^ 2 := by
    intro τ' hτ'
    have h := hμl τ' hτ'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (muq κ q τ'), sq_abs (muq κ q τ')]
  have hcle : ∫ τ' in Icc p.T (2 * p.T), muq κ q τ' ^ 2 ≤ A ^ 2 * p.T := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc p.T (2 * p.T))
      (f := fun τ' => muq κ q τ' ^ 2)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hsq_bound
    rw [Real.norm_eq_abs, abs_of_nonneg hcnn, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show 2 * p.T - p.T = p.T by ring] at h
    exact h
  rcases le_or_gt |x| p.T with hx | hx
  · have hIle : max (p.T - x) p.T ≤ min (2 * p.T - x) (2 * p.T) := Ix_le hT0.le hx
    have hlen : min (2 * p.T - x) (2 * p.T) - max (p.T - x) p.T = p.T - |x| :=
      Ix_length
    have hIxI : Ix p.T x ⊆ Icc p.T (2 * p.T) := fun τ' hτ' => (mem_Ix.mp hτ').2
    have hIxcompact : IsCompact (Ix p.T x) := by unfold Ix; exact isCompact_Icc
    have hIxmeas : MeasurableSet (Ix p.T x) := measurableSet_Ix p.T x
    have hIxfin : volume (Ix p.T x) ≠ ⊤ := by
      unfold Ix; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hIxvol : (volume : Measure ℝ).real (Ix p.T x) = p.T - |x| := by
      unfold Ix
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      linarith
    have hIxInt1 : IntegrableOn (fun τ' => muq κ q (x + τ') * muq κ q τ') (Ix p.T x) :=
      ContinuousOn.integrableOn_compact hIxcompact (by fun_prop)
    have hIxInt2 : IntegrableOn (fun τ' => muq κ q τ' ^ 2) (Ix p.T x) :=
      ContinuousOn.integrableOn_compact hIxcompact (by fun_prop)
    have hIInt2 : IntegrableOn (fun τ' => muq κ q τ' ^ 2) (Icc p.T (2 * p.T)) :=
      ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
    have hlip : |(∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ')
        - ∫ τ' in Ix p.T x, muq κ q τ' ^ 2| ≤ A * (K * (|x| + x ^ 2)) := by
      rw [← integral_sub hIxInt1 hIxInt2]
      have hb : ∀ τ' ∈ Ix p.T x,
          ‖muq κ q (x + τ') * muq κ q τ' - muq κ q τ' ^ 2‖
            ≤ K * (|x| + x ^ 2) / p.T * A := by
        intro τ' hτ'
        obtain ⟨_, hmem2⟩ := mem_Ix.mp hτ'
        have hτT : p.T ≤ τ' := hmem2.1
        have h2τ : 2 ≤ τ' := by linarith
        have hinc := hKinc τ' h2τ x
        rw [show τ' + x = x + τ' by ring] at hinc
        have hμτ : |muq κ q τ'| ≤ A := hμl τ' hmem2
        have hqd : K * (|x| + x ^ 2) / τ' ≤ K * (|x| + x ^ 2) / p.T := by
          gcongr
        calc ‖muq κ q (x + τ') * muq κ q τ' - muq κ q τ' ^ 2‖
            = |muq κ q (x + τ') - muq κ q τ'| * |muq κ q τ'| := by
              rw [Real.norm_eq_abs, ← abs_mul]; congr 1; ring
          _ ≤ K * (|x| + x ^ 2) / p.T * A :=
              mul_le_mul (hinc.trans hqd) hμτ (abs_nonneg _) (by positivity)
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ix p.T x)
        (f := fun τ' => muq κ q (x + τ') * muq κ q τ' - muq κ q τ' ^ 2)
        (lt_of_le_of_ne (le_top) hIxfin) hb
      rw [Real.norm_eq_abs, hIxvol] at h
      refine h.trans ?_
      have hfrac : (p.T - |x|) / p.T ≤ 1 := by
        rw [div_le_one hT0]; linarith [abs_nonneg x]
      have hnum : (0 : ℝ) ≤ K * (|x| + x ^ 2) := by positivity
      calc K * (|x| + x ^ 2) / p.T * A * (p.T - |x|)
          = A * (K * (|x| + x ^ 2)) * ((p.T - |x|) / p.T) := by ring
        _ ≤ A * (K * (|x| + x ^ 2)) * 1 := by
            have : (0 : ℝ) ≤ A * (K * (|x| + x ^ 2)) := by positivity
            exact mul_le_mul_of_nonneg_left hfrac this
        _ = A * (K * (|x| + x ^ 2)) := mul_one _
    have hcomp : |(∫ τ' in Ix p.T x, muq κ q τ' ^ 2)
        - ∫ τ' in Icc p.T (2 * p.T), muq κ q τ' ^ 2| ≤ A ^ 2 * |x| := by
      rw [abs_sub_comm, ← setIntegral_sdiff hIxmeas hIInt2 hIxI]
      have hdvol : (volume : Measure ℝ).real (Icc p.T (2 * p.T) \ Ix p.T x) = |x| := by
        have hsub : volume (Icc p.T (2 * p.T) \ Ix p.T x)
            = volume (Icc p.T (2 * p.T)) - volume (Ix p.T x) :=
          measure_sdiff hIxI hIxmeas.nullMeasurableSet hIxfin
        rw [measureReal_def, hsub]
        unfold Ix
        rw [Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_sub _ (by linarith :
            (0 : ℝ) ≤ min (2 * p.T - x) (2 * p.T) - max (p.T - x) p.T),
          ENNReal.toReal_ofReal (by linarith [abs_nonneg x])]
        linarith
      have hb : ∀ τ' ∈ Icc p.T (2 * p.T) \ Ix p.T x, ‖muq κ q τ' ^ 2‖ ≤ A ^ 2 :=
        fun τ' hτ' => hsq_bound τ' hτ'.1
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Icc p.T (2 * p.T) \ Ix p.T x) (f := fun τ' => muq κ q τ' ^ 2)
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)) hb
      rw [Real.norm_eq_abs, hdvol] at h
      exact h
    refine (abs_sub_le _ (∫ τ' in Ix p.T x, muq κ q τ' ^ 2) _).trans ?_
    refine (add_le_add hlip hcomp).trans ?_
    nlinarith [abs_nonneg x, sq_nonneg x, mul_nonneg (mul_nonneg hA0 hK0) (abs_nonneg x)]
  · rw [Ix_eq_empty hT0.le hx, Measure.restrict_empty, integral_zero_measure, zero_sub,
      abs_neg, abs_of_nonneg hcnn]
    refine hcle.trans ?_
    nlinarith [mul_nonneg (sq_nonneg A) (by linarith : (0 : ℝ) ≤ |x| - p.T),
      mul_nonneg (mul_nonneg hA0 hK0) (abs_nonneg x),
      mul_nonneg (mul_nonneg hA0 hK0) (sq_nonneg x)]
theorem mumu_core_chi (hΓq : GammaFactsChi κ q) (hF : LocalHypsCore cϱ p F) (hT2 : 2 ≤ p.T)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hμl : ∀ τ ∈ Icc p.T (2 * p.T), |muq κ q τ| ≤ A)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hKinc : ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |muq κ q (t + r) - muq κ q t| ≤ K * (|r| + r ^ 2) / t) :
    |Mform F.Phi p.T (muq κ q) (muq κ q)
        - 2 * π * F.b * p.L * ∫ τ in p.T..(2 * p.T), muq κ q τ ^ 2|
      ≤ (A ^ 2 + A * K) * (∫ x, F.Phi x ^ 2 * |x|)
        + A * K * ∫ x, F.Phi x ^ 2 * x ^ 2 := by
  have hμc : Continuous (muq κ q) := hΓq.smooth.continuous
  have hΦc : Continuous F.Phi := hF.Phi_contDiff.continuous
  have hGc : Continuous fun qq : ℝ × ℝ => muq κ q qq.1 * muq κ q qq.2 := by fun_prop
  set c : ℝ := ∫ τ' in Icc p.T (2 * p.T), muq κ q τ' ^ 2 with hc
  have hc' : ∫ τ in p.T..(2 * p.T), muq κ q τ ^ 2 = c := by
    rw [intervalIntegral.integral_of_le (by linarith), hc, integral_Icc_eq_integral_Ioc]
  have hshear : Mform F.Phi p.T (muq κ q) (muq κ q)
      = ∫ x, F.Phi x ^ 2 * ∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ' := by
    unfold Mform
    simp only [mul_assoc]
    exact sqIntegral_shear hΦc hGc
  have hfInt : Integrable (fun x => F.Phi x ^ 2 * ∫ τ' in Ix p.T x,
      muq κ q (x + τ') * muq κ q τ') := integrable_sq_mul_inner hΦc hGc
  have hgInt : Integrable (fun x => F.Phi x ^ 2 * c) := hF.Phi_sq_integrable.mul_const c
  have hmain : 2 * π * F.b * p.L * c = ∫ x, F.Phi x ^ 2 * c := by
    rw [integral_mul_const c (fun x => F.Phi x ^ 2), hF.Phi_sq_integral]
  rw [hc', hshear, hmain, ← integral_sub hfInt hgInt]
  have hpt : ∀ x : ℝ, |F.Phi x ^ 2 * (∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ')
      - F.Phi x ^ 2 * c|
      ≤ (A ^ 2 + A * K) * (F.Phi x ^ 2 * |x|) + A * K * (F.Phi x ^ 2 * x ^ 2) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (F.Phi x))]
    have hinner := abs_inner_sub_le_chi hΓq hT2 hA0 hμl hK0 hKinc x
    rw [← hc] at hinner
    calc F.Phi x ^ 2 * |(∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ') - c|
        ≤ F.Phi x ^ 2 * ((A ^ 2 + A * K) * |x| + A * K * x ^ 2) := by
          gcongr
      _ = (A ^ 2 + A * K) * (F.Phi x ^ 2 * |x|) + A * K * (F.Phi x ^ 2 * x ^ 2) := by ring
  calc |∫ x, (F.Phi x ^ 2 * (∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ')
        - F.Phi x ^ 2 * c)|
      ≤ ∫ x, |F.Phi x ^ 2 * (∫ τ' in Ix p.T x, muq κ q (x + τ') * muq κ q τ')
        - F.Phi x ^ 2 * c| := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        simp_rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ((A ^ 2 + A * K) * (F.Phi x ^ 2 * |x|) + A * K * (F.Phi x ^ 2 * x ^ 2)) :=
        integral_mono (hfInt.sub hgInt).abs
          ((hF.Phi_sq_mul_abs_integrable.const_mul _).add
            (hF.Phi_sq_mul_sq_integrable.const_mul _)) hpt
    _ = (A ^ 2 + A * K) * (∫ x, F.Phi x ^ 2 * |x|)
        + A * K * ∫ x, F.Phi x ^ 2 * x ^ 2 := by
        rw [integral_add (hF.Phi_sq_mul_abs_integrable.const_mul _)
          (hF.Phi_sq_mul_sq_integrable.const_mul _),
          integral_const_mul, integral_const_mul]
end Core
variable (cϱ lam : ℝ)
set_option maxHeartbeats 1000000 in
theorem prop_mumu_chi {κ q : ℕ} {c : ℕ → ℂ} (hΓq : GammaFactsChi κ q) (hc : CoeffOK q c)
    (hq : 1 ≤ q) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (muq κ q) (muq κ q)
          - 2 * π * F.b * p.L * ∫ τ in p.T..(2 * p.T), muq κ q τ ^ 2|
        ≤ C * (Zeta23.l p.T ^ 2 * Real.log p.L)) := by
  obtain ⟨K, hK0, hKinc⟩ := muq_increment_bound hΓq hq
  obtain ⟨Ca, T₀a, hCa0, hT₀a⟩ := muq_abs_le κ q hΓq hq
  refine ⟨(Ca ^ 2 + Ca * K) * (12 + 4 * max 0 (Real.log cϱ))
      + (Ca ^ 2 + Ca * K) * (8 + 2 * cϱ ^ 2),
    max T₀a 2, fun p F hplam hT hF => ?_⟩
  have hT2 : 2 ≤ p.T := le_trans (le_max_right _ _) hT
  have hμl := hT₀a p (le_trans (le_max_left _ _) hT)
  have hl1 : 1 ≤ p.l := hF.one_le_l
  have hl0 : (0 : ℝ) ≤ p.l := by linarith
  have hA0 : (0 : ℝ) ≤ Ca * p.l := by positivity
  have hcore := mumu_core_chi hΓq hF hT2 hA0 hμl hK0 hKinc
  have hI1 := hF.integral_Phi_sq_mul_abs_le
  have hI2 := hF.integral_Phi_sq_mul_sq_le
  have hL8 : 8 ≤ p.L := hF.eight_le_L
  have hlog2 : 2 ≤ Real.log p.L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 := Real.exp_one_lt_d9
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ ≤ 2.7182818286 * 2.7182818286 := by nlinarith [Real.exp_pos 1]
      _ ≤ 8 := by norm_num
      _ ≤ p.L := hL8
  have hlogpos : 0 < Real.log p.L := by linarith
  have hcϱ4 : 4 ≤ cϱ := hF.four_le_cϱ
  have hw1 : 1 ≤ p.w := hF.one_le_w
  have hm0 : 0 ≤ max 0 (Real.log cϱ) := le_max_left _ _
  have hA : ∫ x, F.Phi x ^ 2 * |x| ≤ (12 + 4 * max 0 (Real.log cϱ)) * Real.log p.L := by
    refine hI1.trans ?_
    have hlogbound : Real.log (cϱ * p.L / (4 * p.w)) ≤ max 0 (Real.log cϱ) + Real.log p.L := by
      calc Real.log (cϱ * p.L / (4 * p.w)) ≤ Real.log (cϱ * p.L) := by
            apply Real.log_le_log (by positivity)
            apply div_le_self (by positivity)
            linarith
        _ = Real.log cϱ + Real.log p.L := Real.log_mul (by positivity) (by positivity)
        _ ≤ max 0 (Real.log cϱ) + Real.log p.L := by
            have := le_max_right (0 : ℝ) (Real.log cϱ)
            linarith
    have h8 : 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
        ≤ 8 + 8 * (max 0 (Real.log cϱ) + Real.log p.L) := by linarith
    refine h8.trans ?_
    nlinarith [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ Real.log p.L - 2)]
  have hB : ∫ x, F.Phi x ^ 2 * x ^ 2 ≤ 8 + 2 * cϱ ^ 2 := by
    refine hI2.trans ?_
    have hdiv : cϱ / p.w ≤ cϱ := div_le_self (by linarith) hw1
    have hdivnn : 0 ≤ cϱ / p.w := by positivity
    nlinarith
  have hI1nn : 0 ≤ ∫ x, F.Phi x ^ 2 * |x| := integral_nonneg fun x => by positivity
  have hI2nn : 0 ≤ ∫ x, F.Phi x ^ 2 * x ^ 2 := integral_nonneg fun x => by positivity
  refine hcore.trans ?_
  have hAK0 : (0 : ℝ) ≤ (Ca * p.l) ^ 2 + (Ca * p.l) * K := by positivity
  have hstep : ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * (∫ x, F.Phi x ^ 2 * |x|)
        + (Ca * p.l) * K * (∫ x, F.Phi x ^ 2 * x ^ 2)
      ≤ ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * ((12 + 4 * max 0 (Real.log cϱ)) * Real.log p.L)
        + ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * (8 + 2 * cϱ ^ 2) := by
    have h1 : ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * (∫ x, F.Phi x ^ 2 * |x|)
        ≤ ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * ((12 + 4 * max 0 (Real.log cϱ)) * Real.log p.L) :=
      mul_le_mul_of_nonneg_left hA hAK0
    have h2 : (Ca * p.l) * K * (∫ x, F.Phi x ^ 2 * x ^ 2)
        ≤ ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * (8 + 2 * cϱ ^ 2) := by
      have h3 : (Ca * p.l) * K * (∫ x, F.Phi x ^ 2 * x ^ 2)
          ≤ (Ca * p.l) * K * (8 + 2 * cϱ ^ 2) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      refine h3.trans ?_
      have : (0 : ℝ) ≤ (Ca * p.l) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (Ca * p.l), mul_nonneg (by positivity : (0:ℝ) ≤ 8 + 2 * cϱ ^ 2)
        (sq_nonneg (Ca * p.l))]
    linarith
  refine hstep.trans ?_
  have hleq : p.l = Zeta23.l p.T := rfl
  have hl2 : (1 : ℝ) ≤ p.l ^ 2 := by nlinarith
  have hKCa : (0:ℝ) ≤ Ca * K := by positivity
  have hCK : ((Ca * p.l) ^ 2 + (Ca * p.l) * K)
      ≤ (Ca ^ 2 + Ca * K) * p.l ^ 2 := by
    have : (Ca * p.l) * K ≤ Ca * K * p.l ^ 2 := by
      nlinarith [mul_nonneg hKCa (by nlinarith : (0:ℝ) ≤ p.l ^ 2 - p.l)]
    nlinarith [sq_nonneg (Ca * p.l)]
  have hCK0 : (0:ℝ) ≤ Ca ^ 2 + Ca * K := by positivity
  have h12m : (0 : ℝ) ≤ 12 + 4 * max 0 (Real.log cϱ) := by positivity
  have h82 : (0 : ℝ) ≤ 8 + 2 * cϱ ^ 2 := by positivity
  rw [← hleq]
  calc ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * ((12 + 4 * max 0 (Real.log cϱ)) * Real.log p.L)
        + ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * (8 + 2 * cϱ ^ 2)
      ≤ (Ca ^ 2 + Ca * K) * p.l ^ 2 * ((12 + 4 * max 0 (Real.log cϱ)) * Real.log p.L)
        + (Ca ^ 2 + Ca * K) * p.l ^ 2 * ((8 + 2 * cϱ ^ 2) * Real.log p.L) := by
        have ha := mul_le_mul_of_nonneg_right hCK
          (by positivity : (0:ℝ) ≤ (12 + 4 * max 0 (Real.log cϱ)) * Real.log p.L)
        have hb2 : ((Ca * p.l) ^ 2 + (Ca * p.l) * K) * (8 + 2 * cϱ ^ 2)
            ≤ (Ca ^ 2 + Ca * K) * p.l ^ 2 * ((8 + 2 * cϱ ^ 2) * Real.log p.L) := by
          have h1 := mul_le_mul_of_nonneg_right hCK h82
          refine h1.trans ?_
          have h2 : (1:ℝ) ≤ Real.log p.L := by linarith
          calc (Ca ^ 2 + Ca * K) * p.l ^ 2 * (8 + 2 * cϱ ^ 2)
              ≤ (Ca ^ 2 + Ca * K) * p.l ^ 2 * (8 + 2 * cϱ ^ 2) * Real.log p.L :=
                le_mul_of_one_le_right (by positivity) h2
            _ = (Ca ^ 2 + Ca * K) * p.l ^ 2 * ((8 + 2 * cϱ ^ 2) * Real.log p.L) := by ring
        linarith
    _ = ((Ca ^ 2 + Ca * K) * (12 + 4 * max 0 (Real.log cϱ))
          + (Ca ^ 2 + Ca * K) * (8 + 2 * cϱ ^ 2)) * (p.l ^ 2 * Real.log p.L) := by
        ring
end ThmE
end Zeta23
end
end

-- Zeta23.PrimeSideA.CrossMuPCore
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators
namespace Zeta23
namespace PrimeSide
section CrossMuPCore
variable {Φ : ℝ → ℝ} {T : ℝ}
lemma Mform_integrableOn' (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    IntegrableOn (fun q : ℝ × ℝ => (Φ (q.1 - q.2)) ^ 2 * u q.1 * v q.2)
      ((Set.Icc T (2 * T)) ×ˢ (Set.Icc T (2 * T))) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply Continuous.continuousOn
  fun_prop
lemma setIntegral_sq_shift_le_left (hΦint : Integrable (fun x => Φ x ^ 2)) (S : Set ℝ) (x : ℝ) :
    ∫ y in S, Φ (x - y) ^ 2 ≤ ∫ y, Φ y ^ 2 := by
  calc ∫ y in S, Φ (x - y) ^ 2 ≤ ∫ y, Φ (x - y) ^ 2 :=
        setIntegral_le_integral (hΦint.comp_sub_left x)
          (Filter.Eventually.of_forall fun y => sq_nonneg _)
    _ = ∫ y, Φ y ^ 2 := integral_sub_left_eq_self (fun y => Φ y ^ 2) volume x
lemma setIntegral_Icc_eq_intervalIntegral (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ x in Icc T (2 * T), f x = ∫ x in T..(2 * T), f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
lemma Mform_eq_iter (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Mform Φ T u v
      = ∫ τ in Icc T (2 * T), u τ * ∫ τ' in Icc T (2 * T), Φ (τ - τ') ^ 2 * v τ' := by
  unfold Mform
  rw [Measure.volume_eq_prod, setIntegral_prod _ (Mform_integrableOn' hΦ hu hv)]
  refine setIntegral_congr_fun measurableSet_Icc fun τ _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ' => by ring)
lemma setIntegral_sq_shift_le' (hΦint : Integrable (fun x => Φ x ^ 2)) (S : Set ℝ) (c : ℝ) :
    ∫ y in S, Φ (y - c) ^ 2 ≤ ∫ y, Φ y ^ 2 := by
  calc ∫ y in S, Φ (y - c) ^ 2 ≤ ∫ y, Φ (y - c) ^ 2 :=
        setIntegral_le_integral (hΦint.comp_sub_right c)
          (Filter.Eventually.of_forall fun y => sq_nonneg _)
    _ = ∫ y, Φ y ^ 2 := integral_sub_right_eq_self (fun y => Φ y ^ 2) c
lemma outer_ibp (hΦ : ContDiff ℝ 1 Φ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ' : ℝ) :
    ∫ τ in T..(2 * T), u τ * deriv (fun x => Φ x ^ 2) (τ - τ')
      = u (2 * T) * Φ (2 * T - τ') ^ 2 - u T * Φ (T - τ') ^ 2
        - ∫ τ in T..(2 * T), deriv u τ * Φ (τ - τ') ^ 2 := by
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2 with hΨdef
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΨd : ∀ x, HasDerivAt Ψ (deriv Ψ x) x := fun x =>
    (hΨ.differentiable one_ne_zero x).hasDerivAt
  have hΨ'c : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hud : ∀ x ∈ uIcc T (2 * T), HasDerivAt u (deriv u x) x := fun x _ =>
    (hu.differentiable one_ne_zero x).hasDerivAt
  have hu'c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hv : ∀ x ∈ uIcc T (2 * T), HasDerivAt (fun τ => Ψ (τ - τ')) (deriv Ψ (x - τ')) x := by
    intro x _
    have h := (hΨd (x - τ')).comp x ((hasDerivAt_id x).sub_const τ')
    simpa [Function.comp_def] using h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hv
    (hu'c.intervalIntegrable _ _)
    ((hΨ'c.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
  simp only [hΨdef] at hibp ⊢
  rw [hibp]
lemma inner_ibp_phase (hΦ : ContDiff ℝ 1 Φ) {y : ℝ} (hy : y ≠ 0) (θ τ : ℝ) :
    ∫ τ' in T..(2 * T), Φ (τ - τ') ^ 2 * Real.cos (τ' * y + θ)
      = (Φ (τ - 2 * T) ^ 2 * Real.sin (2 * T * y + θ) - Φ (τ - T) ^ 2 * Real.sin (T * y + θ)) / y
        + y⁻¹ * ∫ τ' in T..(2 * T), deriv (fun x => Φ x ^ 2) (τ - τ') * Real.sin (τ' * y + θ) := by
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2 with hΨdef
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΨd : ∀ x, HasDerivAt Ψ (deriv Ψ x) x := fun x =>
    (hΨ.differentiable one_ne_zero x).hasDerivAt
  have hΨ'c : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hu : ∀ x ∈ Set.uIcc T (2 * T), HasDerivAt (fun τ' => Ψ (τ - τ')) (-deriv Ψ (τ - x)) x := by
    intro x _
    have h := (hΨd (τ - x)).comp x ((hasDerivAt_id x).const_sub τ)
    simpa [Function.comp_def] using h
  have hv : ∀ x ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun τ' => Real.sin (τ' * y + θ) / y) (Real.cos (x * y + θ)) x := by
    intro x _
    have h := ((((hasDerivAt_id x).mul_const y).add_const θ).sin).div_const y
    simpa [mul_div_assoc, div_self hy] using h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((hΨ'c.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
    ((Real.continuous_cos.comp ((continuous_id.mul continuous_const).add
      continuous_const)).intervalIntegrable _ _)
  simp only [hΨdef] at hibp ⊢
  rw [hibp]
  have e : ∫ x in T..(2 * T), -deriv (fun x => Φ x ^ 2) (τ - x) * (Real.sin (x * y + θ) / y)
      = -(y⁻¹ * ∫ x in T..(2 * T), deriv (fun x => Φ x ^ 2) (τ - x) * Real.sin (x * y + θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext x; field_simp
  rw [e]
  field_simp
  ring
theorem abs_Mform_cos_phase_le (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ)
    (hΦint : Integrable (fun x => Φ x ^ 2)) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {B D : ℝ}
    (hB : ∀ τ ∈ Set.Icc T (2 * T), |u τ| ≤ B) (hD : ∀ τ ∈ Set.Icc T (2 * T), |deriv u τ| ≤ D)
    {y : ℝ} (hy : y ≠ 0) (θ : ℝ) :
    |Mform Φ T u (fun t => Real.cos (t * y + θ))| ≤ (4 * B + D * T) * (∫ x, Φ x ^ 2) / |y| := by
  set S : ℝ := ∫ x, Φ x ^ 2 with hS
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2 with hΨdef
  set ψ : ℝ → ℝ := deriv Ψ with hψdef
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΦc : Continuous Φ := hΦ.continuous
  have hΨc : Continuous Ψ := hΨ.continuous
  have hψc : Continuous ψ := hΨ.continuous_deriv le_rfl
  have huc : Continuous u := hu.continuous
  have hu'c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hIm : MeasurableSet (Icc T (2 * T)) := measurableSet_Icc
  have hTI : T ∈ Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB T hTI)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD T hTI)
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  have hΨnn : ∀ x, 0 ≤ Ψ x := fun x => sq_nonneg _
  have hvol : volume.real (Icc T (2 * T)) = T := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  set A : ℝ → ℝ := fun τ => Ψ (τ - 2 * T) * Real.sin (2 * T * y + θ) - Ψ (τ - T) * Real.sin (T * y + θ)
    with hAdef
  set F : ℝ → ℝ → ℝ := fun τ τ' => u τ * ψ (τ - τ') * Real.sin (τ' * y + θ) with hFdef
  have hFc : Continuous (Function.uncurry F) := by
    show Continuous (fun q : ℝ × ℝ => u q.1 * ψ (q.1 - q.2) * Real.sin (q.2 * y + θ))
    fun_prop
  have hFint : Integrable (Function.uncurry F) ((volume.restrict (Icc T (2 * T))).prod (volume.restrict (Icc T (2 * T)))) := by
    rw [Measure.prod_restrict]
    exact (hFc.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have step1 : Mform Φ T u (fun t => Real.cos (t * y + θ))
      = y⁻¹ * ((∫ τ in Icc T (2 * T), u τ * A τ) + ∫ τ in Icc T (2 * T), ∫ τ' in Icc T (2 * T), F τ τ') := by
    rw [Mform_eq_iter hΦc huc (by fun_prop)]
    have hinner : ∀ τ, ∫ τ' in Icc T (2 * T), Φ (τ - τ') ^ 2 * Real.cos (τ' * y + θ)
        = A τ / y + y⁻¹ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ) := by
      intro τ
      rw [setIntegral_Icc_eq_intervalIntegral hT, setIntegral_Icc_eq_intervalIntegral hT,
        inner_ibp_phase hΦ hy θ τ]
    simp_rw [hinner]
    have hint1 : IntegrableOn (fun τ => u τ * A τ) (Icc T (2 * T)) := by
      apply Continuous.integrableOn_Icc; simp only [hAdef]; fun_prop
    have hint2 : IntegrableOn (fun τ => ∫ τ' in Icc T (2 * T), F τ τ') (Icc T (2 * T)) := by
      have := hFint.integral_prod_left
      simpa [IntegrableOn, Function.uncurry_def] using this
    have e : ∀ τ, u τ * (A τ / y + y⁻¹ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ))
        = y⁻¹ * (u τ * A τ) + y⁻¹ * ∫ τ' in Icc T (2 * T), F τ τ' := by
      intro τ
      have hF' : ∫ τ' in Icc T (2 * T), F τ τ'
          = u τ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ) := by
        rw [← integral_const_mul]
        congr 1; ext τ'; simp only [hFdef]; ring
      rw [hF']; field_simp
    simp_rw [e]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul]
    ring
  have step2 : ∫ τ in Icc T (2 * T), ∫ τ' in Icc T (2 * T), F τ τ'
      = ∫ τ' in Icc T (2 * T), Real.sin (τ' * y + θ) * (u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
          - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')) := by
    rw [integral_integral_swap hFint]
    refine setIntegral_congr_fun hIm fun τ' _ => ?_
    have : (fun τ => F τ τ') = fun τ => Real.sin (τ' * y + θ) * (u τ * ψ (τ - τ')) := by
      ext τ; simp only [hFdef]; ring
    rw [this, integral_const_mul]
    congr 1
    rw [setIntegral_Icc_eq_intervalIntegral hT, setIntegral_Icc_eq_intervalIntegral hT]
    exact outer_ibp hΦ hu τ'
  have bd1 : |∫ τ in Icc T (2 * T), u τ * A τ| ≤ 2 * B * S := by
    have hg : IntegrableOn (fun τ => B * (Ψ (τ - 2 * T) + Ψ (τ - T))) (Icc T (2 * T)) := by
      apply Continuous.integrableOn_Icc; fun_prop
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg ?_).trans ?_
    · refine ae_restrict_of_forall_mem hIm fun τ hτ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hB τ hτ) ?_ (abs_nonneg _) hB0
      simp only [hAdef]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hΨnn _), abs_of_nonneg (hΨnn _)]
      nlinarith [Real.abs_sin_le_one (2 * T * y + θ), Real.abs_sin_le_one (T * y + θ), hΨnn (τ - 2 * T),
        hΨnn (τ - T), abs_nonneg (Real.sin (2 * T * y + θ)), abs_nonneg (Real.sin (T * y + θ))]
    · have i1 : IntegrableOn (fun τ => Ψ (τ - 2 * T)) (Icc T (2 * T)) := by
        apply Continuous.integrableOn_Icc; fun_prop
      have i2 : IntegrableOn (fun τ => Ψ (τ - T)) (Icc T (2 * T)) := by
        apply Continuous.integrableOn_Icc; fun_prop
      rw [integral_const_mul, integral_add i1 i2]
      have h1 := setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) (2 * T)
      have h2 := setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) T
      simp only [hΨdef] at h1 h2 ⊢
      nlinarith
  have bd2 : |∫ τ' in Icc T (2 * T), Real.sin (τ' * y + θ) * (u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
          - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ'))| ≤ 2 * B * S + D * S * T := by
    have h2T : (2 * T) ∈ Icc T (2 * T) := ⟨by linarith, le_rfl⟩
    have hg : IntegrableOn (fun τ' => B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S) (Icc T (2 * T)) := by
      apply Continuous.integrableOn_Icc; fun_prop
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg ?_).trans ?_
    · refine ae_restrict_of_forall_mem hIm fun τ' hτ' => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hsin := Real.abs_sin_le_one (τ' * y + θ)
      have hin : |∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')| ≤ D * S := by
        have hg' : IntegrableOn (fun τ => D * Ψ (τ - τ')) (Icc T (2 * T)) := by
          apply Continuous.integrableOn_Icc; fun_prop
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg' ?_).trans ?_
        · refine ae_restrict_of_forall_mem hIm fun τ hτ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΨnn _)]
          exact mul_le_mul_of_nonneg_right (hD τ hτ) (hΨnn _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) τ') hD0
      have hmain : |u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ') - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')|
          ≤ B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hin)
        · rw [abs_mul, abs_of_nonneg (hΨnn _)]
          exact mul_le_mul_of_nonneg_right (hB _ h2T) (hΨnn _)
        · rw [abs_mul, abs_of_nonneg (hΨnn _)]
          exact mul_le_mul_of_nonneg_right (hB _ hTI) (hΨnn _)
      calc |Real.sin (τ' * y + θ)| * |u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
              - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')|
          ≤ 1 * (B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S) :=
            mul_le_mul hsin hmain (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [integral_add, integral_add, integral_const_mul, integral_const_mul, setIntegral_const,
        hvol, smul_eq_mul]
      · have h1 := setIntegral_sq_shift_le_left hΦint (Icc T (2 * T)) (2 * T)
        have h2 := setIntegral_sq_shift_le_left hΦint (Icc T (2 * T)) T
        simp only [hΨdef] at h1 h2 ⊢
        nlinarith
      all_goals { apply Continuous.integrableOn_Icc; fun_prop }
  rw [step1, step2, abs_mul, abs_inv]
  rw [div_eq_mul_inv, mul_comm ((4 * B + D * T) * S) |y|⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg _))
  refine (abs_add_le _ _).trans ?_
  nlinarith [bd1, bd2]
theorem abs_Mform_cos_le (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ)
    (hΦint : Integrable (fun x => Φ x ^ 2)) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {B D : ℝ}
    (hB : ∀ τ ∈ Icc T (2 * T), |u τ| ≤ B) (hD : ∀ τ ∈ Icc T (2 * T), |deriv u τ| ≤ D)
    {y : ℝ} (hy : y ≠ 0) :
    |Mform Φ T u (fun t => Real.cos (t * y))| ≤ (4 * B + D * T) * (∫ x, Φ x ^ 2) / |y| := by
  simpa only [add_zero] using abs_Mform_cos_phase_le hT hΦ hΦint hu hB hD hy 0
end CrossMuPCore
end PrimeSide
end Zeta23
end
end

-- Zeta23.ThmE.CrossMuPChi
section
noncomputable section
open MeasureTheory Real Set Finset Complex
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace ThmE
open Zeta23.PrimeSide
open Zeta23.PrimeSide in
lemma Mform_mu_PXc_eq {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {u : ℝ → ℝ} (hu : Continuous u)
    (c : ℕ → ℂ) (X T : ℝ) :
    Mform Φ T u (PXc c X)
      = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (-(1 / Real.pi) * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ))))
          * ((c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
             + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n))) := by
  unfold Mform
  have h1 : (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * u q.1 * PXc c X q.2)
      = fun q => ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (-(1 / Real.pi) * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ))))
          * ((c n).re * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.cos (q.2 * Real.log n))
             + (c n).im * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.sin (q.2 * Real.log n))) := by
    funext q
    rw [PXc_eq_sum_cos_sin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [h1, integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
    congr 1
    have i1 := (Mform_integrableOn' (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.cos (t * Real.log n) by fun_prop)).const_mul ((c n).re)
    have i2 := (Mform_integrableOn' (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.sin (t * Real.log n) by fun_prop)).const_mul ((c n).im)
    beta_reduce at i1 i2
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  · intro n _
    have i1 := (Mform_integrableOn' (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.cos (t * Real.log n) by fun_prop)).const_mul ((c n).re)
    have i2 := (Mform_integrableOn' (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.sin (t * Real.log n) by fun_prop)).const_mul ((c n).im)
    beta_reduce at i1 i2
    exact (i1.add i2).const_mul _
open Zeta23.PrimeSide in
theorem prop_cross_muP_chi_proved {κ q : ℕ} {c : ℕ → ℂ} {cϱ lam : ℝ}
    (hΓq : GammaFactsChi κ q) (hcheb : ChebyshevMertens) (hc : CoeffOK q c) (hq : 1 ≤ q)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (muq κ q) (PXc c p.X)| ≤ C * (Zeta23.l p.T * Real.sqrt p.X)) := by
  obtain ⟨Cμ, T₁, hCμ, hT₁⟩ := muq_abs_le κ q hΓq hq
  obtain ⟨Cd, hCd⟩ := hΓq.deriv_bound
  obtain ⟨Cc, hCc⟩ := hcheb.cheb1c
  have hμ : ContDiff ℝ 1 (muq κ q) := hΓq.smooth.of_le (by exact_mod_cast le_top)
  refine ⟨4 * (4 * Cμ + |Cd|) * |Cc|, max T₁ (2 * π * Real.exp (|(2:ℝ)| / lam)), ?_⟩
  intro p F hplam hT hF
  have hT₁' : T₁ ≤ p.T := (le_max_left _ _).trans hT
  have hT2 : 2 * π * Real.exp (|(2:ℝ)| / p.lam) ≤ p.T := by
    rw [hplam]; exact (le_max_right _ _).trans hT
  have hlam0 : 0 < p.lam := hplam ▸ hlam.1
  have hT1 : 1 ≤ p.T := Setting.one_le_T (div_nonneg (abs_nonneg _) hlam0.le) hT2
  have hT0 : 0 ≤ p.T := by linarith
  have hl1 : 1 ≤ p.l := hF.one_le_l
  have hL := hF.L_pos
  have hX2 : 2 ≤ p.X := Setting.le_X_of_T hlam0 hT2
  have hlogX : Real.log p.X = p.L := by simp [Setting.X]
  have hB : ∀ τ ∈ Set.Icc p.T (2 * p.T), |muq κ q τ| ≤ Cμ * p.l := hT₁ p hT₁'
  have hD : ∀ τ ∈ Set.Icc p.T (2 * p.T), |deriv (muq κ q) τ| ≤ |Cd| / p.T := by
    intro τ hτ
    have hτ1 : 1 ≤ |τ| := by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1]
    refine (hCd τ hτ1).trans ?_
    rw [abs_of_nonneg (by linarith [hτ.1])]
    calc Cd / τ ≤ |Cd| / τ := div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hτ.1])
      _ ≤ |Cd| / p.T := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hτ.1
  set S : ℝ := ∫ x, F.Phi x ^ 2 with hSdef
  have hS : S ≤ 2 * π * p.L := hF.integral_Phi_sq_le
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  set K : ℝ := (4 * (Cμ * p.l) + |Cd| / p.T * p.T) * S with hKdef
  have hKeq : K = (4 * Cμ * p.l + |Cd|) * S := by
    have hTne : p.T ≠ 0 := by linarith
    rw [hKdef, div_mul_cancel₀ _ hTne]
    ring
  have hK0 : 0 ≤ K := by rw [hKeq]; positivity
  have hren : ∀ n : ℕ, 2 ≤ n → (0:ℝ) < Real.log n := fun n h2 =>
    Real.log_pos (by exact_mod_cast h2)
  have hosc : ∀ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
      |(-(1 / Real.pi) * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ))))
          * ((c n).re * Mform F.Phi p.T (muq κ q) (fun t => Real.cos (t * Real.log n))
             + (c n).im * Mform F.Phi p.T (muq κ q) (fun t => Real.sin (t * Real.log n)))|
        ≤ (1 / Real.pi) * (2 * K) * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) / Real.log n) := by
    intro n hn
    have ha0 : (0:ℝ) ≤ (Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by
        have : 0 < n := (Finset.mem_Ioc.mp hn).1
        omega
      subst hn1
      simp
    · have hy : 0 < Real.log n := hren n h2
      have hMc := abs_Mform_cos_le hT0 hF.Phi_contDiff hF.Phi_sq_integrable hμ hB hD hy.ne'
      rw [abs_of_pos hy] at hMc
      have hsin_eq : Mform F.Phi p.T (muq κ q) (fun t => Real.sin (t * Real.log n))
          = Mform F.Phi p.T (muq κ q) (fun t => Real.cos (t * Real.log n + -(π / 2))) := by
        unfold Mform
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only []
        rw [show z.2 * Real.log n + -(π / 2) = z.2 * Real.log n - π / 2 by ring,
          Real.cos_sub_pi_div_two]
      have hMs := abs_Mform_cos_phase_le hT0 hF.Phi_contDiff hF.Phi_sq_integrable hμ hB hD
        hy.ne' (-(π / 2))
      rw [abs_of_pos hy] at hMs
      rw [← hsin_eq] at hMs
      have hre : |(c n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hc.norm_le n)
      have him : |(c n).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hc.norm_le n)
      have hKb : (4 * (Cμ * p.l) + |Cd| / p.T * p.T) * S / Real.log n = K / Real.log n := by
        rw [hKdef]
      rw [abs_mul]
      have h1 : |(c n).re * Mform F.Phi p.T (muq κ q) (fun t => Real.cos (t * Real.log n))
          + (c n).im * Mform F.Phi p.T (muq κ q) (fun t => Real.sin (t * Real.log n))|
          ≤ 2 * (K / Real.log n) := by
        calc |(c n).re * Mform F.Phi p.T (muq κ q) (fun t => Real.cos (t * Real.log n))
            + (c n).im * Mform F.Phi p.T (muq κ q) (fun t => Real.sin (t * Real.log n))|
            ≤ |(c n).re| * |Mform F.Phi p.T (muq κ q) (fun t => Real.cos (t * Real.log n))|
              + |(c n).im| * |Mform F.Phi p.T (muq κ q) (fun t => Real.sin (t * Real.log n))| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
          _ ≤ 1 * (K / Real.log n) + 1 * (K / Real.log n) := by
              refine add_le_add (mul_le_mul hre (hMc.trans (le_of_eq hKb)) (abs_nonneg _)
                zero_le_one) (mul_le_mul him (hMs.trans (le_of_eq hKb)) (abs_nonneg _) zero_le_one)
          _ = 2 * (K / Real.log n) := by ring
      calc |(-(1 / Real.pi) * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ))))| * |_|
          ≤ (1 / Real.pi * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)))) * (2 * (K / Real.log n)) := by
            rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi),
              abs_of_nonneg ha0]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / Real.pi * (2 * K) * ((Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) / Real.log n) := by
            field_simp
  rw [Mform_mu_PXc_eq hF.Phi_contDiff.continuous hμ.continuous]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hosc).trans ?_)
  rw [← Finset.mul_sum]
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) / Real.log n
      ≤ |Cc| * Real.sqrt p.X / p.L := by
    have h := hCc p.X hX2
    rw [hlogX] at h
    have e : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) / Real.log n
        = ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) / (Real.sqrt n * Real.log n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      rcases eq_or_lt_of_le hn1 with h1 | h2
      · rw [← h1]
        simp
      · have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
        have hs : (0:ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn0
        have hlg : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast h2)
        rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
        field_simp
    rw [e]
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self Cc) (Real.sqrt_nonneg _)) hL.le)
  have hsum0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) / Real.log n :=
    Finset.sum_nonneg fun n _ => div_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (Real.log_natCast_nonneg _)
  calc 1 / Real.pi * (2 * K) * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
        (Λ n : ℝ) * (n : ℝ) ^ (-(1/2 : ℝ)) / Real.log n
      ≤ 1 / Real.pi * (2 * ((4 * Cμ * p.l + |Cd|) * (2 * π * p.L)))
          * (|Cc| * Real.sqrt p.X / p.L) := by
        rw [hKeq]
        gcongr
    _ = 4 * (4 * Cμ * p.l + |Cd|) * |Cc| * Real.sqrt p.X := by field_simp; ring
    _ ≤ 4 * ((4 * Cμ + |Cd|) * p.l) * |Cc| * Real.sqrt p.X := by
        gcongr
        nlinarith [abs_nonneg Cd, hCμ]
    _ = 4 * (4 * Cμ + |Cd|) * |Cc| * (Zeta23.l p.T * Real.sqrt p.X) := by ring
end ThmE
end Zeta23
end
end

-- Zeta23.PrimeSideB.Concrete
section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
def toSetting : PrimeSide.Setting := ⟨T, P.lam, P.w⟩
def localFun : PrimeSide.LocalFun := ⟨P.phiHatR T, P.PhiR T, P.Aphi T, P.g T, P.a T, P.b T⟩
end Params
namespace PrimeSide
variable (P : Params) (T : ℝ)
variable {P}
end PrimeSide
end Zeta23
end
end

-- Zeta23.Taper.Params
section
open Complex MeasureTheory Real Set Filter Topology
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
variable {P T}
theorem w_pos (hP : P.Valid) : 0 < P.w := lt_of_lt_of_le one_pos hP.one_le_w
theorem two_w_le (hwL : 8 * P.w ≤ P.L T) (hP : P.Valid) : 2 * P.w ≤ P.L T := by
  linarith [hP.one_le_w]
section
variable (hP : P.Valid)
include hP
theorem phi_nonneg (u : ℝ) : 0 ≤ P.phi T u := Taper.phi_nonneg hP.taper u
theorem phi_le_one (u : ℝ) : P.phi T u ≤ 1 := Taper.phi_le_one hP.taper u
theorem phi_eq_zero {u : ℝ} (hu : P.L T / 2 ≤ |u|) : P.phi T u = 0 :=
  Taper.phi_eq_zero hP.taper (w_pos hP) hu
theorem phi_eq_one {u : ℝ} (hu : |u| ≤ P.L T / 2 - P.w) : P.phi T u = 1 :=
  Taper.phi_eq_one hP.taper (w_pos hP) hu
theorem phi_hasCompactSupport : HasCompactSupport (P.phi T) :=
  Taper.phi_hasCompactSupport hP.taper (w_pos hP)
theorem phi_support_subset : Function.support (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2) :=
  Taper.phi_support_subset hP.taper (w_pos hP)
end
section
variable (hP : P.Valid) (hwL : 8 * P.w ≤ P.L T)
include hP hwL
theorem phi_contDiff : ContDiff ℝ 3 (P.phi T) :=
  Taper.phi_contDiff hP.taper (w_pos hP) (two_w_le hwL hP)
theorem phi_continuous : Continuous (P.phi T) :=
  Taper.phi_continuous hP.taper (w_pos hP) (two_w_le hwL hP)
theorem b_le_a : P.b T ≤ P.a T := Taper.bConst_le_aConst hP.taper (w_pos hP) (two_w_le hwL hP)
theorem a_le_one : P.a T ≤ 1 := Taper.aConst_le_one hP.taper (w_pos hP) (two_w_le hwL hP)
end
end Params
end Zeta23
end

-- Zeta23.Taper.Fourier
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform ComplexConjugate
namespace Zeta23
theorem integral_ofReal_C (f : ℝ → ℝ) : ∫ x, (f x : ℂ) = ((∫ x, f x : ℝ) : ℂ) := integral_ofReal
theorem integral_conj_C (f : ℝ → ℂ) : ∫ x, conj (f x) = conj (∫ x, f x) := integral_conj
theorem integral_re_C {f : ℝ → ℂ} (hf : Integrable f) : ∫ x, (f x).re = (∫ x, f x).re :=
  integral_re hf
namespace Taper
section Generic
variable {v : ℝ → ℝ}
theorem conj_paperFT_ofReal (v : ℝ → ℝ) (z : ℂ) :
    conj (paperFT (fun u => (v u : ℂ)) z) = paperFT (fun u => (v u : ℂ)) (-conj z) := by
  rw [paperFT_def, paperFT_def, ← integral_conj_C]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring
theorem paperFT_neg_of_even (hv : ∀ u, v (-u) = v u) (z : ℂ) :
    paperFT (fun u => (v u : ℂ)) (-z) = paperFT (fun u => (v u : ℂ)) z := by
  rw [paperFT_def, paperFT_def]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1 with u
  rw [hv]
  congr 1
  push_cast
  ring_nf
theorem paperFT_ofReal_eq_re (hv : ∀ u, v (-u) = v u) (r : ℝ) :
    paperFT (fun u => (v u : ℂ)) r = ((paperFT (fun u => (v u : ℂ)) r).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [conj_paperFT_ofReal, Complex.conj_ofReal, paperFT_neg_of_even hv]
theorem contDiff_paperFT_ofReal {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ∞) : ContDiff ℝ n (fun r : ℝ => paperFT f r) := by
  have h1 : ContDiff ℝ n (𝓕 f) := by
    apply Real.contDiff_fourier
    intro k _
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact hs.norm.mul_left
  have h2 : (fun r : ℝ => paperFT f r) = fun r => 𝓕 f (-r / (2 * π)) :=
    funext (paperFT_ofReal_eq_fourier f)
  rw [h2]
  exact h1.comp (by fun_prop)
theorem contDiff_re_paperFT_ofReal {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ∞) : ContDiff ℝ n (fun r : ℝ => (paperFT f r).re) :=
  Complex.reCLM.contDiff.comp (contDiff_paperFT_ofReal hf hs n)
theorem integrable_of_abs_mul_one_add_sq_le {h : ℝ → ℝ} (hc : Continuous h) {K : ℝ}
    (hK : ∀ r, |h r| * (1 + r ^ 2) ≤ K) : Integrable h := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun r => ?_
  have hpos : 0 < 1 + r ^ 2 := by positivity
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hK r
theorem integrable_re_paperFT_sq_and {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) :
    Integrable (fun r : ℝ => (paperFT f r).re ^ 2) ∧
      Integrable (fun r : ℝ => (paperFT f r).re ^ 2 * |r|) := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcs
  set C₀ : ℝ := ∫ u, ‖f u‖
  set C₂ : ℝ := ∫ u, ‖deriv (deriv f) u‖
  set K : ℝ := C₀ + C₂
  have hG : ∀ r : ℝ, ‖paperFT f r‖ ≤ C₀ := by
    intro r
    simpa using norm_paperFT_le hfi hsupp (r : ℂ)
  have hG2 : ∀ r : ℝ, ‖paperFT f r‖ * r ^ 2 ≤ C₂ := by
    intro r
    have := norm_paperFT_mul_sq_le hf hsupp (r : ℂ)
    simpa [sq_abs] using this
  have hGK : ∀ r : ℝ, ‖paperFT f r‖ * (1 + r ^ 2) ≤ K := by
    intro r
    have := hG r; have := hG2 r
    simp only [K]; nlinarith
  have hGr : ∀ r : ℝ, ‖paperFT f r‖ * |r| ≤ K := by
    intro r
    refine le_trans ?_ (hGK r)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [abs_nonneg r, sq_abs r]
  have hre : ∀ r : ℝ, (paperFT f r).re ^ 2 ≤ ‖paperFT f r‖ ^ 2 := fun r =>
    sq_le_sq' (by linarith [abs_le.mp (Complex.abs_re_le_norm (paperFT f r))])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hcont : Continuous fun r : ℝ => (paperFT f r).re :=
    (contDiff_re_paperFT_ofReal hf.continuous hcs 0).continuous
  constructor
  · apply integrable_of_abs_mul_one_add_sq_le (by fun_prop) (K := C₀ * K)
    intro r
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (paperFT f r).re ^ 2 * (1 + r ^ 2)
        ≤ ‖paperFT f r‖ ^ 2 * (1 + r ^ 2) := mul_le_mul_of_nonneg_right (hre r) (by positivity)
      _ = ‖paperFT f r‖ * (‖paperFT f r‖ * (1 + r ^ 2)) := by ring
      _ ≤ C₀ * K := mul_le_mul (hG r) (hGK r) (by positivity) hC₀
  · apply integrable_of_abs_mul_one_add_sq_le (by fun_prop) (K := K * K)
    intro r
    rw [abs_of_nonneg (by positivity)]
    calc (paperFT f r).re ^ 2 * |r| * (1 + r ^ 2)
        ≤ ‖paperFT f r‖ ^ 2 * |r| * (1 + r ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hre r) (abs_nonneg r))
            (by positivity)
      _ = (‖paperFT f r‖ * |r|) * (‖paperFT f r‖ * (1 + r ^ 2)) := by ring
      _ ≤ K * K := mul_le_mul (hGr r) (hGK r) (by positivity) (le_trans (by positivity) (hGr r))
theorem ofReal_autocorr_eq_convolution (hv : ∀ u, v (-u) = v u) :
    (fun y => (Params.autocorr v y : ℂ)) =
      convolution (fun u => (v u : ℂ)) (fun u => (v u : ℂ)) (ContinuousLinearMap.mul ℂ ℂ)
        volume := by
  funext y
  rw [convolution_def, Params.autocorr, ← integral_ofReal_C, ← integral_neg_eq_self]
  congr 1 with t
  rw [hv, ContinuousLinearMap.mul_apply', neg_add_eq_sub]
  push_cast
  ring
theorem autocorr_continuous_of_even (hv : ∀ u, v (-u) = v u) (hc : Continuous v)
    (hs : HasCompactSupport v) : Continuous (Params.autocorr v) := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have : Continuous (fun y => (Params.autocorr v y : ℂ)) := by
    rw [ofReal_autocorr_eq_convolution hv]
    exact hsC.continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
      (hcC.locallyIntegrable) hcC
  simpa [Function.comp_def] using Complex.continuous_re.comp this
theorem autocorr_integrable_of_even (hv : ∀ u, v (-u) = v u) (hc : Continuous v)
    (hs : HasCompactSupport v) : Integrable (Params.autocorr v) := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable (fun u => (v u : ℂ)) := hcC.integrable_of_hasCompactSupport hsC
  have : Integrable (fun y => (Params.autocorr v y : ℂ)) := by
    rw [ofReal_autocorr_eq_convolution hv]
    exact hiC.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hiC
  simpa using this.re
theorem paperFT_autocorr (hv : ∀ u, v (-u) = v u) (hc : Continuous v) (hs : HasCompactSupport v)
    (r : ℝ) :
    paperFT (fun y => (Params.autocorr v y : ℂ)) r = (paperFT (fun u => (v u : ℂ)) r) ^ 2 := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable (fun u => (v u : ℂ)) := hcC.integrable_of_hasCompactSupport hsC
  rw [ofReal_autocorr_eq_convolution hv, paperFT_ofReal_eq_fourier, paperFT_ofReal_eq_fourier,
    Real.fourier_mul_convolution_eq hiC hiC, sq]
theorem integral_mul_cos_of_paperFT_eq {A G : ℝ → ℝ} (hA : Continuous A) (hAi : Integrable A)
    (hG : Integrable G) (hFT : ∀ r : ℝ, paperFT (fun u => (A u : ℂ)) r = (G r : ℂ)) (y : ℝ) :
    ∫ r, G r * Real.cos (r * y) = 2 * π * A y := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  set Ac : ℝ → ℂ := fun u => (A u : ℂ) with hAc
  have hF' : ∀ ξ : ℝ, 𝓕 Ac ξ = (G (-(2 * π) * ξ) : ℂ) := by
    intro ξ
    rw [fourier_eq_paperFT, ← hFT]
    congr 1
    push_cast
    ring
  have hF : 𝓕 Ac = fun ξ : ℝ => (G (-(2 * π) * ξ) : ℂ) := funext hF'
  have hFi : Integrable (𝓕 Ac) := by
    rw [hF]
    exact (hG.comp_mul_left' (by linarith : -(2 * π) ≠ 0)).ofReal
  have e1 : 𝓕⁻ (𝓕 Ac) y = Ac y :=
    hAi.ofReal.fourierInv_fourier_eq hFi (Complex.continuous_ofReal.comp hA).continuousAt
  set g : ℝ → ℂ := fun r => (G r : ℂ) * cexp ((-(y * r) : ℝ) * I) with hg
  have hgc : Continuous fun r : ℝ => cexp ((-(y * r) : ℝ) * I) := by fun_prop
  have hgi : Integrable g := by
    refine (hG.ofReal (𝕜 := ℂ)).norm.mono'
      ((hG.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hgc.aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    simp only [hg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_rfl
  have e2 : 𝓕⁻ (𝓕 Ac) y = ∫ ξ, g (-(2 * π) * ξ) := by
    rw [fourierInv_eq_fourier_neg, fourier_eq_paperFT, paperFT_def]
    congr 1 with ξ
    rw [hF']
    simp only [hg]
    congr 2
    push_cast
    ring
  have e3 : (∫ r, g r).re = ∫ r, G r * Real.cos (r * y) := by
    rw [← integral_re_C hgi]
    congr 1 with r
    simp only [hg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm y r]
  have habs : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos hπ]
  have e2b : (∫ ξ, g (-(2 * π) * ξ)) = ((2 * π)⁻¹ : ℝ) • ∫ r, g r := by
    have := Measure.integral_comp_mul_left g (-(2 * π))
    rw [habs] at this
    exact this
  have e4 : A y = (2 * π)⁻¹ * ∫ r, G r * Real.cos (r * y) := by
    have := congrArg Complex.re (e1.symm.trans (e2.trans e2b))
    rw [Complex.smul_re, smul_eq_mul, e3] at this
    simpa [hAc] using this
  rw [e4, ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
end Generic
section PhigA
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem paperFT_ofReal_zero (f : ℝ → ℝ) :
    paperFT (fun u => (f u : ℂ)) 0 = ((∫ u, f u : ℝ) : ℂ) := by
  simp only [paperFT, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact integral_complex_ofReal
end PhigA
end Taper
end Zeta23
end

-- Zeta23.Taper
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Params
variable {P : Params} {T : ℝ}
section
variable (hP : P.Valid) (hwL : 8 * P.w ≤ P.L T)
include hP hwL
theorem g_ge (y : ℝ) : max (P.L T - 2 * P.w - |y|) 0 ≤ P.g T y :=
  Taper.g_ge hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem g_le_Aphi (y : ℝ) : P.g T y ≤ P.Aphi T y :=
  Taper.g_le_Aphi hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem Aphi_le (y : ℝ) : P.Aphi T y ≤ max (P.L T - |y|) 0 :=
  Taper.Aphi_le hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem g_nonneg (y : ℝ) : 0 ≤ P.g T y := Taper.g_nonneg hP.taper (w_pos hP) (two_w_le hwL hP) y
end
end Params
end Zeta23
end

-- Zeta23.Poisson
section
open Complex MeasureTheory Real Set Filter Topology Asymptotics
open scoped FourierTransform
namespace Zeta23
namespace Poisson
theorem isBigO_of_decay {g : ℝ → ℂ} {c h C : ℝ} (hh : h ≠ 0)
    (hg : ∀ w, ‖g w‖ * (1 + (c - w * h) ^ 2) ≤ C) :
    g =O[cocompact ℝ] fun w : ℝ => |w| ^ (-2 : ℝ) := by
  have hC : 0 ≤ C := le_trans (by positivity) (hg 0)
  refine IsBigO.of_bound (4 * C / h ^ 2) ?_
  have hev : ∀ᶠ w : ℝ in cocompact ℝ, max 1 (2 * |c| / |h|) ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with w hw
  rw [Real.norm_eq_abs] at hw
  have hw1 : 1 ≤ |w| := le_trans (le_max_left _ _) hw
  have hw2 : 2 * |c| / |h| ≤ |w| := le_trans (le_max_right _ _) hw
  have hhpos : 0 < |h| := abs_pos.mpr hh
  have h1 : |w| * |h| / 2 ≤ |c - w * h| := by
    have h3 : |w * h| - |c| ≤ |c - w * h| := by
      have := abs_sub_abs_le_abs_sub (w * h) c
      rw [abs_sub_comm] at this
      exact this
    rw [abs_mul] at h3
    rw [div_le_iff₀ hhpos] at hw2
    linarith
  have h2 : (|w| * |h| / 2) ^ 2 ≤ 1 + (c - w * h) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs] at this
    linarith
  have hnorm : ‖(|w| ^ (-2 : ℝ) : ℝ)‖ = (w ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _),
      Real.rpow_two, sq_abs]
  rw [hnorm]
  have hden : 0 < 1 + (c - w * h) ^ 2 := by positivity
  have hq : 0 < (|w| * |h| / 2) ^ 2 := by positivity
  have hw0 : w ≠ 0 := by intro h0; rw [h0, abs_zero] at hw1; linarith
  calc ‖g w‖ ≤ C / (1 + (c - w * h) ^ 2) := by rw [le_div_iff₀ hden]; exact hg w
    _ ≤ C / ((|w| * |h| / 2) ^ 2) := by gcongr
    _ = 4 * C / h ^ 2 * (w ^ 2)⁻¹ := by
      rw [div_pow, mul_pow, sq_abs, sq_abs]
      field_simp
      ring
variable (φ : ℝ → ℝ) (L T τ τ' : ℝ)
noncomputable def gInt (ξ u : ℝ) : ℂ :=
  (L : ℂ) * ((φ u : ℂ) * (φ (L * ξ - u) : ℂ) *
    cexp (I * (τ * u + τ' * (L * ξ - u) - T * L * ξ)))
noncomputable def Gaux (ξ : ℝ) : ℂ := ∫ u, gInt φ L T τ τ' ξ u
variable {φ L T τ τ'}
theorem gInt_eq_zero_of_not_mem (hL : 0 < L) (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0)
    {ξ u : ℝ} (h : ¬ (|ξ| < 1 ∧ |u| < L / 2)) : gInt φ L T τ τ' ξ u = 0 := by
  unfold gInt
  by_cases hu : |u| < L / 2
  · have hξ : 1 ≤ |ξ| := by
      by_contra h'
      exact h ⟨not_le.mp h', hu⟩
    have : L / 2 ≤ |L * ξ - u| := by
      have h4 : |L * ξ| - |u| ≤ |L * ξ - u| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos hL] at h4
      nlinarith
    rw [hsupp _ this]
    simp
  · rw [hsupp u (not_lt.mp hu)]
    simp
theorem gInt_continuous (hφc : Continuous φ) :
    Continuous (Function.uncurry (gInt φ L T τ τ')) := by
  unfold gInt Function.uncurry
  fun_prop
theorem gInt_hasCompactSupport (hL : 0 < L) (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) :
    HasCompactSupport (Function.uncurry (gInt φ L T τ τ')) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(L / 2)) (b := L / 2))) ?_
  rintro ⟨ξ, u⟩ hne
  rw [Function.mem_support, Function.uncurry_apply_pair] at hne
  by_contra hmem
  apply hne (gInt_eq_zero_of_not_mem hL hsupp _)
  rintro ⟨h1, h2⟩
  apply hmem
  rw [mem_prod, mem_Icc, mem_Icc]
  exact ⟨⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩,
    ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩⟩
theorem Gaux_continuous (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) : Continuous (Gaux φ L T τ τ') := by
  have : Gaux φ L T τ τ' = fun ξ => ∫ u in Icc (-(L / 2)) (L / 2), gInt φ L T τ τ' ξ u := by
    funext ξ
    unfold Gaux
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    apply gInt_eq_zero_of_not_mem hL hsupp
    rintro ⟨-, h2⟩
    apply hu
    rw [mem_Icc]
    exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  rw [this]
  exact continuous_parametric_integral_of_continuous (gInt_continuous hφc) isCompact_Icc
theorem Gaux_eq_zero (hL : 0 < L) (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) {ξ : ℝ}
    (hξ : 1 ≤ |ξ|) : Gaux φ L T τ τ' ξ = 0 := by
  unfold Gaux
  rw [← integral_zero]
  congr 1 with u
  apply gInt_eq_zero_of_not_mem hL hsupp
  rintro ⟨h1, -⟩
  linarith
theorem Gaux_zero (heven : ∀ u, φ (-u) = φ u) :
    Gaux φ L T τ τ' 0 = L * paperFT (fun u => ((φ u ^ 2 : ℝ) : ℂ)) ((τ - τ' : ℝ) : ℂ) := by
  unfold Gaux gInt
  rw [paperFT_def, integral_const_mul_C]
  congr 1
  congr 1 with u
  simp only [mul_zero, zero_sub, heven]
  push_cast
  ring_nf
theorem cexp_bookkeeping (hL : L ≠ 0) (ξ u w : ℝ) :
    cexp (I * (τ * u + τ' * (L * ξ - u) - T * L * ξ)) * cexp (↑(-2 * π * ξ * w) * I)
      = cexp (I * ↑(τ - (T + w * (2 * π / L))) * u)
        * cexp (I * ↑(τ' - (T + w * (2 * π / L))) * ↑(L * ξ - u)) := by
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring
theorem fourier_Gaux (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) (w : ℝ) :
    𝓕 (Gaux φ L T τ τ') w
      = paperFT (fun u => (φ u : ℂ)) ((τ - (T + w * (2 * π / L)) : ℝ) : ℂ)
        * paperFT (fun u => (φ u : ℂ)) ((τ' - (T + w * (2 * π / L)) : ℝ) : ℂ) := by
  set α : ℝ := τ - (T + w * (2 * π / L)) with hα
  set β : ℝ := τ' - (T + w * (2 * π / L)) with hβ
  set J : ℝ → ℝ → ℂ := fun ξ u => cexp (↑(-2 * π * ξ * w) * I) * gInt φ L T τ τ' ξ u with hJ
  have hJint : Integrable (Function.uncurry J) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry J) := by
      have := gInt_continuous (L := L) (T := T) (τ := τ) (τ' := τ') hφc
      simp only [hJ]
      apply Continuous.mul _ this
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply (gInt_hasCompactSupport (T := T) (τ := τ) (τ' := τ') hL hsupp).mono
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    simp only [hJ, Function.uncurry] at h0 ⊢
    rw [show p = (p.1, p.2) from rfl] at h0
    simp only at h0
    rw [h0, mul_zero]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have step1 : (fun ξ : ℝ => cexp (↑(-2 * π * ξ * w) * I) • Gaux φ L T τ τ' ξ)
      = fun ξ => ∫ u, J ξ u := by
    funext ξ
    rw [smul_eq_mul, Gaux, hJ]
    beta_reduce
    rw [integral_const_mul_C]
  rw [step1]
  rw [integral_integral_swap hJint]
  have step3 : ∀ u : ℝ, ∫ ξ, J ξ u
      = (φ u : ℂ) * cexp (I * α * u) * paperFT (fun v => (φ v : ℂ)) β := by
    intro u
    set F0 : ℝ → ℂ := fun v => (φ v : ℂ) * cexp (I * β * (v : ℂ)) with hF0
    have hpt : ∀ ξ : ℝ, J ξ u = (φ u : ℂ) * cexp (I * α * u)
        * ((L : ℂ) * ((fun y : ℝ => F0 (y - u)) (L * ξ))) := by
      intro ξ
      simp only [hJ, gInt, hF0]
      have := cexp_bookkeeping (T := T) (τ := τ) (τ' := τ') hL.ne' ξ u w
      rw [← hα, ← hβ] at this
      calc cexp (↑(-2 * π * ξ * w) * I) * (↑L * (↑(φ u) * ↑(φ (L * ξ - u))
              * cexp (I * (↑τ * ↑u + ↑τ' * (↑L * ↑ξ - ↑u) - ↑T * ↑L * ↑ξ))))
          = ↑L * ↑(φ u) * ↑(φ (L * ξ - u)) * (cexp (I * (↑τ * ↑u + ↑τ' * (↑L * ↑ξ - ↑u)
              - ↑T * ↑L * ↑ξ)) * cexp (↑(-2 * π * ξ * w) * I)) := by ring
        _ = ↑L * ↑(φ u) * ↑(φ (L * ξ - u)) * (cexp (I * ↑α * ↑u) * cexp (I * ↑β * ↑(L * ξ - u))) := by
              rw [this]
        _ = _ := by push_cast; ring
    have hint : ∫ ξ, J ξ u = ∫ ξ, (φ u : ℂ) * cexp (I * α * u)
        * ((L : ℂ) * ((fun y : ℝ => F0 (y - u)) (L * ξ))) := by
      congr 1 with ξ; exact hpt ξ
    rw [hint, integral_const_mul_C, integral_const_mul_C,
      Measure.integral_comp_mul_left (fun y : ℝ => F0 (y - u)) L,
      integral_sub_right_eq_self F0 u, paperFT_def, abs_of_pos (inv_pos.mpr hL)]
    congr 1
    rw [← Complex.coe_smul, smul_eq_mul, ← mul_assoc, ofReal_inv,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hL.ne'), one_mul]
  simp_rw [step3]
  rw [integral_mul_const_C, paperFT_def, paperFT_def]
theorem hasSum_paperFT_mul_paperFT {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u, L / 2 ≤ |u| → φ u = 0) (heven : ∀ u, φ (-u) = φ u)
    (hdecay : ∃ C, ∀ s : ℝ, ‖paperFT (fun u => (φ u : ℂ)) s‖ * (1 + s ^ 2) ≤ C)
    (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => paperFT (fun u => (φ u : ℂ)) ((τ - (T + k * (2 * π / L)) : ℝ) : ℂ)
                        * paperFT (fun u => (φ u : ℂ)) ((τ' - (T + k * (2 * π / L)) : ℝ) : ℂ))
      (L * paperFT (fun u => ((φ u ^ 2 : ℝ) : ℂ)) ((τ - τ' : ℝ) : ℂ)) := by
  obtain ⟨C, hC⟩ := hdecay
  set G := Gaux φ L T τ τ' with hG
  have hGc : Continuous G := Gaux_continuous hL hφc hsupp
  have hGO : G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 0 ?_
    have hev : ∀ᶠ x : ℝ in cocompact ℝ, (1 : ℝ) ≤ ‖x‖ :=
      tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hev] with x hx
    rw [hG, Gaux_eq_zero hL hsupp (by simpa using hx)]
    simp
  have hφhat_bdd : ∀ s : ℝ, ‖paperFT (fun u => (φ u : ℂ)) s‖ ≤ C := by
    intro s
    have := hC s
    have h1 : ‖paperFT (fun u => (φ u : ℂ)) s‖ * 1 ≤ ‖paperFT (fun u => (φ u : ℂ)) s‖ * (1 + s ^ 2) := by
      gcongr; nlinarith
    linarith
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hφhat_bdd 0)
  have hFO : 𝓕 G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    apply isBigO_of_decay (c := τ - T) (h := 2 * π / L) (C := C * C) (by positivity)
    intro w
    rw [hG, fourier_Gaux hL hφc hsupp w, norm_mul]
    have e1 : τ - T - w * (2 * π / L) = τ - (T + w * (2 * π / L)) := by ring
    rw [e1]
    calc ‖paperFT (fun u => (φ u : ℂ)) ↑(τ - (T + w * (2 * π / L)))‖
          * ‖paperFT (fun u => (φ u : ℂ)) ↑(τ' - (T + w * (2 * π / L)))‖
          * (1 + (τ - (T + w * (2 * π / L))) ^ 2)
        = (‖paperFT (fun u => (φ u : ℂ)) ↑(τ - (T + w * (2 * π / L)))‖
            * (1 + (τ - (T + w * (2 * π / L))) ^ 2))
          * ‖paperFT (fun u => (φ u : ℂ)) ↑(τ' - (T + w * (2 * π / L)))‖ := by ring
      _ ≤ C * C := by
        apply mul_le_mul (hC _) (hφhat_bdd _) (norm_nonneg _) hC0
  have hsum : Summable fun n : ℤ => 𝓕 G n :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hFO.comp_tendsto Int.tendsto_coe_cofinite)
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hGc one_lt_two hGO hsum 0
  have lhs : ∑' n : ℤ, G (0 + n) = G 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_add, hG, Gaux_eq_zero hL hsupp]
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
  have rhs : ∑' n : ℤ, 𝓕 G n * fourier n ((0 : ℝ) : UnitAddCircle) = ∑' n : ℤ, 𝓕 G n := by
    congr 1 with n
    rw [fourier_coe_apply]
    simp
  rw [lhs, rhs] at key
  have hs : HasSum (fun n : ℤ => 𝓕 G n) (G 0) := by
    rw [key]; exact hsum.hasSum
  rw [hG, Gaux_zero heven] at hs
  convert hs using 1
  funext k
  rw [fourier_Gaux hL hφc hsupp]
end Poisson
namespace Taper
variable {ϱ : ℝ → ℝ} {L w : ℝ}
end Taper
namespace Params
variable {P : Params} {T : ℝ}
variable (hP : P.Valid) (hwL : 8 * P.w ≤ P.L T)
include hP hwL
end Params
end Zeta23
end

-- Zeta23.ThmD.WindowCore
section
noncomputable section
open Complex MeasureTheory Real Set Filter Topology
namespace Zeta23
structure AdmWindow (v : ℝ → ℝ) (L w c : ℝ) : Prop where
  one_le_w : 1 ≤ w
  w8 : 8 * w ≤ L
  four_le_c : 4 ≤ c
  even : ∀ u, v (-u) = v u
  nonneg : ∀ u, 0 ≤ v u
  le_one : ∀ u, v u ≤ 1
  contDiff : ContDiff ℝ 2 v
  support : ∀ u, L / 2 ≤ |u| → v u = 0
  l1_deriv : ∫ u, |deriv v u| ≤ 2
  l1_deriv_sq : ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2
  l1_deriv2 : ∫ u, |deriv (deriv v) u| ≤ c / w
  l1_deriv2_sq : ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c / w
namespace AdmWindow
section Defs
variable (v : ℝ → ℝ) (L : ℝ)
def vHat (z : ℂ) : ℂ := paperFT (fun u => (v u : ℂ)) z
def vHatR (r : ℝ) : ℝ := (vHat v r).re
def VPhi (z : ℂ) : ℂ := paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) z
def VPhiR (r : ℝ) : ℝ := (VPhi v r).re
def Av (y : ℝ) : ℝ := Params.autocorr v y
def gv (y : ℝ) : ℝ := Params.autocorr (fun u => v u ^ 2) y
def av : ℝ := L⁻¹ * ∫ u, v u ^ 2
def bv : ℝ := L⁻¹ * ∫ u, v u ^ 4
def localFun : PrimeSide.LocalFun := ⟨vHatR v, VPhiR v, Av v, gv v, av v L, bv v L⟩
end Defs
variable {v : ℝ → ℝ} {L w c : ℝ}
section Basic
variable (hW : AdmWindow v L w c)
include hW
lemma w_pos : 0 < w := lt_of_lt_of_le one_pos hW.one_le_w
lemma L_pos : 0 < L := by linarith [hW.one_le_w, hW.w8]
lemma two_w_le : 2 * w ≤ L := by linarith [hW.one_le_w, hW.w8]
lemma c_nonneg : 0 ≤ c := le_trans (by norm_num) hW.four_le_c
lemma continuous : Continuous v := hW.contDiff.continuous
lemma eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : v u = 0 := by
  apply hW.support
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]
lemma hasCompactSupport : HasCompactSupport v :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => hW.eq_zero_of_not_mem hu
lemma integrable : Integrable v := hW.continuous.integrable_of_hasCompactSupport hW.hasCompactSupport
lemma sq_even (u : ℝ) : v (-u) ^ 2 = v u ^ 2 := by rw [hW.even]
lemma sq_hasCompactSupport : HasCompactSupport (fun u => v u ^ 2) :=
  hW.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
lemma sq_continuous : Continuous (fun u => v u ^ 2) := hW.continuous.pow 2
lemma integrable_pow {n : ℕ} (hn : 0 < n) : Integrable (fun u => v u ^ n) :=
  (hW.continuous.pow n).integrable_of_hasCompactSupport
    (hW.hasCompactSupport.comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))
lemma vC_continuous : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hW.continuous
lemma vC_hasCompactSupport : HasCompactSupport (fun u => (v u : ℂ)) :=
  hW.hasCompactSupport.comp_left Complex.ofReal_zero
lemma vC_contDiff : ContDiff ℝ 2 (fun u => (v u : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp hW.contDiff
  simpa [Function.comp_def] using this
lemma vC_supp : ∀ u, (v u : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  by_contra h
  exact hu (by rw [hW.support u (le_of_lt (not_le.mp h)), ofReal_zero])
lemma vSqC_continuous : Continuous (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp hW.sq_continuous
lemma vSqC_hasCompactSupport : HasCompactSupport (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
  hW.hasCompactSupport.comp_left (g := fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (by simp)
lemma vSqC_contDiff : ContDiff ℝ 2 (fun u => (((v u) ^ 2 : ℝ) : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp (hW.contDiff.pow 2)
  simpa [Function.comp_def] using this
lemma vSqC_supp : ∀ u, (((v u) ^ 2 : ℝ) : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  apply hW.vC_supp u
  intro h
  apply hu
  rw [Complex.ofReal_eq_zero] at h
  simp [h]
lemma integral_le : ∫ u, v u ≤ L := by
  have hL : 0 ≤ L := hW.L_pos.le
  have hle : ∀ u, v u ≤ (Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
    · rw [indicator_of_mem hu]; exact hW.le_one u
    · rw [indicator_of_notMem hu, hW.eq_zero_of_not_mem hu]
  calc ∫ u, v u ≤ ∫ u, (Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := by
        apply integral_mono hW.integrable _ hle
        exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    _ = L := by
        rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
        ring
lemma sq_le_self (u : ℝ) : v u ^ 2 ≤ v u := by
  have h0 := hW.nonneg u; have h1 := hW.le_one u; nlinarith
lemma integral_sq_le : ∫ u, v u ^ 2 ≤ L :=
  le_trans (integral_mono (hW.integrable_pow two_pos) hW.integrable hW.sq_le_self) hW.integral_le
end Basic
section Bounds
variable (hW : AdmWindow v L w c)
include hW
lemma norm_vHat_le (z : ℂ) : ‖vHat v z‖ ≤ Real.exp (|z.im| * (L / 2)) * L := by
  have hint : Integrable (fun u => (v u : ℂ)) :=
    hW.vC_continuous.integrable_of_hasCompactSupport hW.vC_hasCompactSupport
  have h := norm_paperFT_le hint hW.vC_supp z
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  refine le_trans h ?_
  gcongr
  calc ∫ u, |v u| = ∫ u, v u := by congr 1 with u; exact abs_of_nonneg (hW.nonneg u)
    _ ≤ L := hW.integral_le
lemma norm_vHat_mul_sq_le (z : ℂ) :
    ‖vHat v z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (L / 2)) * ∫ u, |deriv (deriv v) u| := by
  have h := norm_paperFT_mul_sq_le hW.vC_contDiff hW.vC_supp z
  have hd1 : Differentiable ℝ v := hW.contDiff.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv v) := (hW.contDiff.deriv' (n := 1)).differentiable (by norm_num)
  rw [Taper.deriv_ofReal_comp hd1, Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h
lemma abs_vHatR_le_norm (r : ℝ) : |vHatR v r| ≤ ‖vHat v r‖ := Complex.abs_re_le_norm _
lemma abs_VPhiR_le_norm (r : ℝ) : |VPhiR v r| ≤ ‖VPhi v r‖ := Complex.abs_re_le_norm _
lemma abs_vHatR_le_L (r : ℝ) : |vHatR v r| ≤ L := by
  refine (hW.abs_vHatR_le_norm r).trans ?_
  simpa using hW.norm_vHat_le (r : ℂ)
lemma abs_vHatR_mul_abs_le (r : ℝ) : |vHatR v r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hW.vC_contDiff.of_le (by norm_num)) hW.vC_supp (r : ℂ)
  rw [Taper.deriv_ofReal_comp (hW.contDiff.differentiable (by norm_num))] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  calc |vHatR v r| * |r| ≤ ‖vHat v r‖ * |r| :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (abs_nonneg r)
    _ ≤ ∫ u, |deriv v u| := h
    _ ≤ 2 := hW.l1_deriv
lemma abs_vHatR_mul_sq_le (r : ℝ) : |vHatR v r| * r ^ 2 ≤ c / w := by
  have h := hW.norm_vHat_mul_sq_le (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |vHatR v r| * r ^ 2 ≤ ‖vHat v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv v) u| := h
    _ ≤ c / w := hW.l1_deriv2
lemma abs_VPhiR_le_L (r : ℝ) : |VPhiR v r| ≤ L := by
  refine (hW.abs_VPhiR_le_norm r).trans ?_
  have hint : Integrable (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
    hW.vSqC_continuous.integrable_of_hasCompactSupport hW.vSqC_hasCompactSupport
  have h := norm_paperFT_le hint hW.vSqC_supp (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  refine h.trans ?_
  calc ∫ u, |v u ^ 2| = ∫ u, v u ^ 2 := by congr 1 with u; exact abs_of_nonneg (sq_nonneg _)
    _ ≤ L := hW.integral_sq_le
lemma abs_VPhiR_mul_abs_le (r : ℝ) : |VPhiR v r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hW.vSqC_contDiff.of_le (by norm_num)) hW.vSqC_supp (r : ℂ)
  have hd1 : Differentiable ℝ (fun u => v u ^ 2) := (hW.contDiff.differentiable (by norm_num)).pow 2
  rw [Taper.deriv_ofReal_comp hd1] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  calc |VPhiR v r| * |r| ≤ ‖VPhi v r‖ * |r| :=
        mul_le_mul_of_nonneg_right (hW.abs_VPhiR_le_norm r) (abs_nonneg r)
    _ ≤ ∫ u, |deriv (fun u => v u ^ 2) u| := h
    _ ≤ 2 := hW.l1_deriv_sq
lemma abs_VPhiR_mul_sq_le (r : ℝ) : |VPhiR v r| * r ^ 2 ≤ c / w := by
  have h := norm_paperFT_mul_sq_le hW.vSqC_contDiff hW.vSqC_supp (r : ℂ)
  have hd1 : Differentiable ℝ (fun u => v u ^ 2) := (hW.contDiff.differentiable (by norm_num)).pow 2
  have hd2 : Differentiable ℝ (deriv (fun u => v u ^ 2)) :=
    (((hW.contDiff.pow 2).deriv' (n := 1)).differentiable (by norm_num))
  rw [Taper.deriv_ofReal_comp hd1, Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |VPhiR v r| * r ^ 2 ≤ ‖VPhi v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_VPhiR_le_norm r) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv fun u => v u ^ 2) u| := h
    _ ≤ c / w := hW.l1_deriv2_sq
lemma abs_vHatR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |vHatR v r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL, hw]
  split_ifs with hr
  · exact hW.abs_vHatR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hW.abs_vHatR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hW.abs_vHatR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hW.w_pos; positivity), show w * r ^ 2 = r ^ 2 * w by ring,
        ← mul_assoc, ← le_div_iff₀ hW.w_pos]
      exact hW.abs_vHatR_mul_sq_le r
lemma abs_VPhiR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |VPhiR v r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL, hw]
  split_ifs with hr
  · exact hW.abs_VPhiR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hW.abs_VPhiR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hW.abs_VPhiR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hW.w_pos; positivity), show w * r ^ 2 = r ^ 2 * w by ring,
        ← mul_assoc, ← le_div_iff₀ hW.w_pos]
      exact hW.abs_VPhiR_mul_sq_le r
end Bounds
section Fourier
variable (hW : AdmWindow v L w c)
include hW
omit hW in
lemma vHat_ofReal (heven : ∀ u, v (-u) = v u) (r : ℝ) : vHat v r = (vHatR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := v) heven r
lemma vHat_ofReal' (r : ℝ) : vHat v r = (vHatR v r : ℂ) := vHat_ofReal hW.even r
lemma VPhi_ofReal (r : ℝ) : VPhi v r = (VPhiR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := fun u => v u ^ 2) hW.sq_even r
lemma vHatR_even (r : ℝ) : vHatR v (-r) = vHatR v r := by
  simp only [vHatR, vHat, Complex.ofReal_neg, Taper.paperFT_neg_of_even hW.even]
lemma VPhiR_even (r : ℝ) : VPhiR v (-r) = VPhiR v r := by
  simp only [VPhiR, VPhi, Complex.ofReal_neg]
  rw [Taper.paperFT_neg_of_even (v := fun u => v u ^ 2) hW.sq_even]
lemma vHatR_continuous : Continuous (vHatR v) :=
  (Taper.contDiff_re_paperFT_ofReal hW.vC_continuous hW.vC_hasCompactSupport 0).continuous
lemma VPhiR_continuous : Continuous (VPhiR v) :=
  (Taper.contDiff_re_paperFT_ofReal hW.vSqC_continuous hW.vSqC_hasCompactSupport 0).continuous
lemma VPhiR_contDiff_one : ContDiff ℝ 1 (VPhiR v) :=
  Taper.contDiff_re_paperFT_ofReal hW.vSqC_continuous hW.vSqC_hasCompactSupport 1
lemma VPhiR_zero : VPhiR v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [VPhiR, VPhi, Complex.ofReal_zero, Taper.paperFT_ofReal_zero, Complex.ofReal_re, av,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
lemma gv_zero : gv v 0 = bv v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [gv, Params.autocorr, bv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  congr 1; funext u; rw [add_zero]; ring
lemma Av_zero : Av v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [Av, Params.autocorr, av, mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  congr 1; funext u; rw [add_zero, sq]
lemma vHatR_sq_eq (r : ℝ) : ((vHatR v r) ^ 2 : ℂ) = paperFT (fun u => (Av v u : ℂ)) r := by
  have h := Taper.paperFT_autocorr (v := v) hW.even hW.continuous hW.hasCompactSupport r
  have h2 : paperFT (fun u => (v u : ℂ)) r = (vHatR v r : ℂ) := hW.vHat_ofReal' r
  rw [h2] at h
  exact h.symm
lemma VPhiR_sq_eq (r : ℝ) : ((VPhiR v r) ^ 2 : ℂ) = paperFT (fun u => (gv v u : ℂ)) r := by
  have h := Taper.paperFT_autocorr (v := fun u => v u ^ 2) hW.sq_even hW.sq_continuous
    hW.sq_hasCompactSupport r
  have h2 : paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) r = (VPhiR v r : ℂ) := hW.VPhi_ofReal r
  beta_reduce at h
  rw [h2] at h
  exact h.symm
lemma integrable_vHatR_sq : Integrable (fun r => vHatR v r ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hW.vC_contDiff hW.vC_supp).1
lemma integrable_vHatR_sq_mul_abs : Integrable (fun r => vHatR v r ^ 2 * |r|) :=
  (Taper.integrable_re_paperFT_sq_and hW.vC_contDiff hW.vC_supp).2
lemma integrable_VPhiR_sq : Integrable (fun x => VPhiR v x ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hW.vSqC_contDiff hW.vSqC_supp).1
lemma integrable_VPhiR_sq_mul_abs : Integrable (fun x => VPhiR v x ^ 2 * |x|) :=
  (Taper.integrable_re_paperFT_sq_and hW.vSqC_contDiff hW.vSqC_supp).2
lemma integrable_mul_shift (y : ℝ) : Integrable fun u => v u * v (u + y) := by
  have hc := hW.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => by
    rw [hW.eq_zero_of_not_mem hu, zero_mul]
lemma gv_nonneg (y : ℝ) : 0 ≤ gv v y :=
  integral_nonneg fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)
lemma gv_le_Av (y : ℝ) : gv v y ≤ Av v y := by
  unfold gv Av Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hW.integrable_mul_shift y) (ae_of_all _ fun u => ?_)
  exact mul_le_mul (hW.sq_le_self _) (hW.sq_le_self _) (sq_nonneg _) (hW.nonneg _)
lemma Av_le (y : ℝ) : Av v y ≤ max (L - |y|) 0 := by
  have h := Taper.autocorr_le_of_support v (M := L / 2) hW.nonneg hW.le_one hW.support y
  rw [show 2 * (L / 2) = L by ring] at h
  exact h
lemma integral_vHatR_sq_mul_cos (y : ℝ) :
    ∫ r, vHatR v r ^ 2 * Real.cos (r * y) = 2 * π * Av v y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := Av v) (G := fun r => vHatR v r ^ 2)
    (Taper.autocorr_continuous_of_even hW.even hW.continuous hW.hasCompactSupport)
    (Taper.autocorr_integrable_of_even hW.even hW.continuous hW.hasCompactSupport)
    hW.integrable_vHatR_sq
    (fun r => by rw [← hW.vHatR_sq_eq r]; push_cast; ring) y
lemma integral_VPhiR_sq_mul_cos (y : ℝ) :
    ∫ x, VPhiR v x ^ 2 * Real.cos (x * y) = 2 * π * gv v y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := gv v) (G := fun r => VPhiR v r ^ 2)
    (Taper.autocorr_continuous_of_even hW.sq_even hW.sq_continuous hW.sq_hasCompactSupport)
    (Taper.autocorr_integrable_of_even hW.sq_even hW.sq_continuous hW.sq_hasCompactSupport)
    hW.integrable_VPhiR_sq
    (fun r => by rw [← hW.VPhiR_sq_eq r]; push_cast; ring) y
lemma integral_vHatR_sq : ∫ r, vHatR v r ^ 2 = 2 * π * av v L * L := by
  have h := hW.integral_vHatR_sq_mul_cos 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  rw [h, hW.Av_zero]
  ring
lemma integral_VPhiR_sq : ∫ r, VPhiR v r ^ 2 = 2 * π * bv v L * L := by
  have h := hW.integral_VPhiR_sq_mul_cos 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  rw [h, hW.gv_zero]
  ring
end Fourier
section Poisson
variable (hW : AdmWindow v L w c)
include hW
lemma vHat_decay : ∃ C, ∀ s : ℝ, ‖paperFT (fun u => (v u : ℂ)) s‖ * (1 + s ^ 2) ≤ C := by
  refine ⟨L + ∫ u, |deriv (deriv v) u|, fun s => ?_⟩
  have h0 := hW.norm_vHat_le s
  have h2 := hW.norm_vHat_mul_sq_le s
  simp only [ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, norm_real,
    Real.norm_eq_abs, sq_abs] at h0 h2
  unfold vHat at h0 h2
  linarith
theorem hasSum_vHatR_mul (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => vHatR v (τ - (T + k * (2 * π / L))) * vHatR v (τ' - (T + k * (2 * π / L))))
      (L * VPhiR v (τ - τ')) := by
  have h := Poisson.hasSum_paperFT_mul_paperFT hW.L_pos hW.continuous hW.support hW.even
    hW.vHat_decay T τ τ'
  have h2 := (Complex.reCLM.hasSum h)
  convert h2 using 1
  · funext k
    simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (v u : ℂ)) = vHat v from rfl, hW.vHat_ofReal', hW.vHat_ofReal']
    norm_cast
  · simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) = VPhi v from rfl, hW.VPhi_ofReal]
    norm_cast
end Poisson
section AB
variable (hW : AdmWindow v L w c)
include hW
lemma bv_le_av : bv v L ≤ av v L := by
  unfold bv av
  have hmono : ∫ u : ℝ, v u ^ 4 ≤ ∫ u : ℝ, v u ^ 2 := by
    refine integral_mono (hW.integrable_pow (by norm_num)) (hW.integrable_pow (by norm_num)) fun u => ?_
    have hp2 : v u ^ 2 ≤ 1 := pow_le_one₀ (hW.nonneg u) (hW.le_one u)
    have hp2n : (0 : ℝ) ≤ v u ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hp2 hp2n]
  exact mul_le_mul_of_nonneg_left hmono (by have := hW.L_pos; positivity)
lemma av_le_one : av v L ≤ 1 := by
  unfold av
  calc L⁻¹ * ∫ u : ℝ, v u ^ 2 ≤ L⁻¹ * L :=
        mul_le_mul_of_nonneg_left hW.integral_sq_le (by have := hW.L_pos; positivity)
    _ = 1 := inv_mul_cancel₀ hW.L_pos.ne'
end AB
end AdmWindow
end Zeta23
end
end

-- Zeta23.ThmD.PsiC
section
noncomputable section
open Complex MeasureTheory Real Set Filter Topology
namespace Zeta23
namespace PsiC
variable {c L w : ℝ}
def psiC (c L w : ℝ) (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (c / (w * r ^ 2)))
lemma psiC_eq_psiA (c : ℝ) (p : PrimeSide.Setting) : psiC c p.L p.w = PrimeSide.psiA c p := by
  funext r; rfl
theorem psi_nonneg (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    0 ≤ psiC c L w r := by
  have hL : 0 ≤ L := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · exact hL
  · exact le_min hL (le_min (by positivity) (by positivity))
theorem psi_le_L (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r ≤ L := by
  unfold psiC
  split_ifs with hr
  · exact le_rfl
  · exact min_le_left _ _
theorem psi_mul_abs_le (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * |r| ≤ 2 := by
  unfold psiC
  split_ifs with hr
  · simp [hr]
  · have hra : 0 < |r| := abs_pos.mpr hr
    rw [← le_div_iff₀ hra]
    exact (min_le_right _ _).trans (min_le_left _ _)
theorem psi_mul_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * r ^ 2 ≤ c / w := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · simp [hr]; positivity
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [← le_div_iff₀ hr2, div_div, mul_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)
theorem psi_abs (r : ℝ) : psiC c L w |r| = psiC c L w r := by
  unfold psiC
  simp only [abs_eq_zero, abs_abs, sq_abs]
theorem psi_measurable : Measurable (psiC c L w) := by
  have h1 : Measurable (fun r : ℝ => min L (min (2 / |r|) (c / (w * r ^ 2)))) :=
    measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  have : psiC c L w = Set.piecewise {(0:ℝ)} (fun _ => L) (fun r => min L (min (2 / |r|) (c / (w * r ^ 2)))) := by
    funext r
    unfold psiC
    by_cases hr : r = 0
    · rw [if_pos hr, Set.piecewise_eq_of_mem _ _ _ (by simp [hr])]
    · rw [if_neg hr, Set.piecewise_eq_of_notMem _ _ _ (by simp [hr])]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const h1
theorem psi_le_rpow_neg_two (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psiC c L w r ≤ c / w * r ^ (-2:ℝ) := by
  have h := psi_mul_sq_le hc hw hwL r
  rw [Real.rpow_neg hr.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h
noncomputable def psiMaj (c L w : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => L) r
    + c / w * ((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))
theorem psiMaj_integrable : Integrable (psiMaj c L w) := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => L)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  exact h1.add ((h2.add h3).const_mul _)
theorem psi_le_psiMaj (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r ≤ psiMaj c L w r := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  unfold psiMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have := psi_le_L hc hw hwL r
    nlinarith [hind r, hind (-r), div_nonneg hc0 hw0.le]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    ·
      have hr : 0 < -r := by linarith
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith), zero_add]
      have := psi_le_rpow_neg_two hc hw hwL hr
      rw [← psi_abs, abs_of_neg (by linarith)]
      exact this
    ·
      have hr : 0 < r := by linarith
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith), add_zero]
      exact psi_le_rpow_neg_two hc hw hwL hr
theorem psiints_consts (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    0 < 2 / L ∧ 0 < c / (2 * w) ∧ 2 / L ≤ c / (2 * w) ∧
    (c / (2 * w)) / (2 / L) = c * L / (4 * w) := by
  have hc := hc
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hL (by positivity)]; nlinarith
  · field_simp; ring
theorem indicator_psi_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) (r : ℝ) :
    (Ioi (0:ℝ)).indicator (psiC c L w) r
      ≤ (Ioc 0 (2 / L)).indicator (fun _ => L) r
        + (Ioc (2 / L) (c / (2 * w))).indicator (fun x => 2 * x⁻¹) r
        + (Ioi (c / (2 * w))).indicator (fun x => c / w * x ^ (-2:ℝ)) r := by
  obtain ⟨hA, hB, hAB, -⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  by_cases hr : r ∈ Ioi (0:ℝ)
  · have hr0 : 0 < r := hr
    rw [indicator_of_mem hr]
    by_cases h1 : r ≤ 2 / L
    · rw [indicator_of_mem (show r ∈ Ioc 0 (2 / L) from ⟨hr0, h1⟩),
        indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2 * w)) from
          fun h => not_lt.mpr h1 h.1),
        indicator_of_notMem (show r ∉ Ioi (c / (2 * w)) from
          fun h => not_lt.mpr (h1.trans hAB) h), add_zero, add_zero]
      exact psi_le_L hc hw hwL' r
    · rw [not_le] at h1
      by_cases h2 : r ≤ c / (2 * w)
      · rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_mem (show r ∈ Ioc (2 / L) (c / (2 * w)) from ⟨h1, h2⟩),
          indicator_of_notMem (show r ∉ Ioi (c / (2 * w)) from fun h => not_lt.mpr h2 h),
          zero_add, add_zero]
        have := psi_mul_abs_le hc hw hwL' r
        rw [abs_of_pos hr0] at this
        rw [← div_eq_mul_inv, le_div_iff₀ hr0]
        exact this
      · rw [not_le] at h2
        rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2 * w)) from
            fun h => not_le.mpr h2 h.2),
          indicator_of_mem (show r ∈ Ioi (c / (2 * w)) from h2), zero_add, zero_add]
        exact psi_le_rpow_neg_two hc hw hwL' hr0
  · rw [indicator_of_notMem hr]
    have hr0 : r ≤ 0 := not_lt.mp hr
    rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => hr h.1),
      indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2 * w)) from
        fun h => hr (lt_trans hA h.1)),
      indicator_of_notMem (show r ∉ Ioi (c / (2 * w)) from fun h => hr (lt_trans hB h)),
      add_zero, add_zero]
theorem integral_psi_Ioi_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r in Ioi 0, psiC c L w r ≤ 4 + 2 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (hc)
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef
  have i1 : IntegrableOn (fun _ : ℝ => L) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 2 * x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => c / w * x ^ (-2:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have e1 : ∫ r, (Ioc 0 A).indicator (fun _ => L) r = 2 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]
    field_simp
  have e2 : ∫ r, (Ioc A B).indicator (fun x => 2 * x⁻¹) r = 2 * Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul, integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1, h.2]
  have e3 : ∫ r, (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [Real.rpow_neg_one, hBdef]
    field_simp
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ => L) r
      + (Ioc A B).indicator (fun x => 2 * x⁻¹) r) := I1.add I2
  calc ∫ r in Ioi 0, psiC c L w r
      = ∫ r, (Ioi (0:ℝ)).indicator (psiC c L w) r := (integral_indicator measurableSet_Ioi).symm
    _ ≤ ∫ r, ((Ioc 0 A).indicator (fun _ => L) r
          + (Ioc A B).indicator (fun x => 2 * x⁻¹) r
          + (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) ((I1.add I2).add I3)
          (Eventually.of_forall fun r => indicator_psi_le hc hw hwL r)
        exact Set.indicator_nonneg (fun x _ => psi_nonneg hc hw hwL' x) _
    _ = (∫ r, ((Ioc 0 A).indicator (fun _ => L) r + (Ioc A B).indicator (fun x => 2 * x⁻¹) r))
          + ∫ r, (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r := integral_add I12 I3
    _ = ((∫ r, (Ioc 0 A).indicator (fun _ => L) r) + ∫ r, (Ioc A B).indicator (fun x => 2 * x⁻¹) r)
          + ∫ r, (Ioi B).indicator (fun x => c / w * x ^ (-2:ℝ)) r := by
        rw [integral_add I1 I2]
    _ = 2 + 2 * Real.log (B / A) + 2 := by rw [e1, e2, e3]
    _ = 4 + 2 * Real.log (c * L / (4 * w)) := by rw [hBA]; ring
theorem integral_psi_sq_mul_abs_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (hc)
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef
  have hred : ∫ r, psiC c L w r ^ 2 * |r| = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 * r := by
    have h := integral_comp_abs (f := fun x => psiC c L w x ^ 2 * x)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun x : ℝ => L ^ 2 * x) (Ioc 0 A) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.mul continuousOn_id)
  have i2 : IntegrableOn (fun x : ℝ => 4 * x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
      + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r) := I1.add I2
  have I123 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
      + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
      + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r) := I12.add I3
  have hpt : ∀ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2 * x) r
      ≤ (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
        + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
        + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hc hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1⟩),
          indicator_of_notMem (show r ∉ Ioc A B from fun h => not_lt.mpr h1 h.1),
          indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr (h1.trans hAB) h),
          add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (psi_le_L hc hw hwL' r) 2) hr.le
      · have h1' : A < r := not_le.mp h1
        by_cases h2 : r ≤ B
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_mem (show r ∈ Ioc A B from ⟨h1', h2⟩),
            indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr h2 h), zero_add, add_zero]
          have h := psi_mul_abs_le hc hw hwL' r
          rw [abs_of_pos hr] at h
          have h3 : psiC c L w r ≤ 2 * r⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
          calc psiC c L w r ^ 2 * r = (psiC c L w r * r) * psiC c L w r := by ring
            _ ≤ 2 * (2 * r⁻¹) := mul_le_mul h h3 h0 (by norm_num)
            _ = 4 * r⁻¹ := by ring
        · have h2' : B < r := not_le.mp h2
          rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_notMem (show r ∉ Ioc A B from fun h => h2 h.2),
            indicator_of_mem (show r ∈ Ioi B from h2'), zero_add, zero_add]
          have h := psi_le_rpow_neg_two hc hw hwL' hr
          have hcw : 0 ≤ c / w * r ^ (-2:ℝ) := by positivity
          calc psiC c L w r ^ 2 * r ≤ (c / w * r ^ (-2:ℝ)) ^ 2 * r := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hr.le
            _ = (c / w) ^ 2 * r ^ (-3:ℝ) := by
                have hr' : r ≠ 0 := hr.ne'
                rw [mul_pow, ← Real.rpow_natCast (r ^ (-2:ℝ)) 2, ← Real.rpow_mul hr.le]
                norm_num
                field_simp
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioc A B from fun h => hr (lt_trans hA h.1)),
        indicator_of_notMem (show r ∉ Ioi B from fun h => hr (lt_trans hB h)), add_zero, add_zero]
  have e1 : ∫ r, (Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r = 2 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hA.le,
      intervalIntegral.integral_const_mul, integral_id, hAdef]
    field_simp
    ring
  have e2 : ∫ r, (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r = 4 * Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul, integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1, h.2]
  have e3 : ∫ r, (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [hBdef]
    field_simp
  calc 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 * r
      = 2 * ∫ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2 * x) r := by
        rw [integral_indicator measurableSet_Ioi]
    _ ≤ 2 * ∫ r, ((Ioc 0 A).indicator (fun x : ℝ => L ^ 2 * x) r
          + (Ioc A B).indicator (fun x : ℝ => 4 * x⁻¹) r
          + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2 * x ^ (-3:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun r =>
            Set.indicator_nonneg (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt hx)) _) I123
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2 * (2 + 4 * Real.log (B / A) + 2) := by rw [integral_add I12 I3, integral_add I1 I2, e1, e2, e3]
    _ = 8 + 8 * Real.log (c * L / (4 * w)) := by rw [hBA]; ring
theorem integral_psi_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 ≤ 8 * L := by
  obtain ⟨hA, -, -, -⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  set A := 2 / L with hAdef
  have hred : ∫ r, psiC c L w r ^ 2 = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 := by
    have h := integral_comp_abs (f := fun x => psiC c L w x ^ 2)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 4 * x ^ (-2:ℝ)) (Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hA).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
      + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r) := I1.add I2
  have hpt : ∀ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2) r
      ≤ (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hc hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1⟩),
          indicator_of_notMem (show r ∉ Ioi A from fun h => not_lt.mpr h1 h), add_zero]
        exact pow_le_pow_left₀ h0 (psi_le_L hc hw hwL' r) 2
      · have h1' : A < r := not_le.mp h1
        rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
          indicator_of_mem (show r ∈ Ioi A from h1'), zero_add]
        have h := psi_mul_abs_le hc hw hwL' r
        rw [abs_of_pos hr] at h
        have h2 : psiC c L w r ≤ 2 * r⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
        calc psiC c L w r ^ 2 ≤ (2 * r⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
          _ = 4 * r ^ (-2:ℝ) := by
              rw [Real.rpow_neg hr.le, Real.rpow_two]; ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioi A from fun h => hr (lt_trans hA h)), add_zero]
  have e1 : ∫ r, (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r = 2 * L := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]
    field_simp
  have e2 : ∫ r, (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r = 2 * L := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one, hAdef]
    field_simp
    ring
  calc 2 * ∫ r in Ioi 0, psiC c L w r ^ 2
      = 2 * ∫ r, (Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2) r := by
        rw [integral_indicator measurableSet_Ioi]
    _ ≤ 2 * ∫ r, ((Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
          + (Ioi A).indicator (fun x : ℝ => 4 * x ^ (-2:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun r => Set.indicator_nonneg (fun x _ => sq_nonneg _) _) I12
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2 * (2 * L + 2 * L) := by rw [integral_add I1 I2, e1, e2]
    _ = 8 * L := by ring
theorem psi_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (psiC c L w) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine (psiMaj_integrable (c := c) (L := L) (w := w)).mono'
    psi_measurable.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg hc hw hwL' r)]
  exact psi_le_psiMaj hc hw hwL' r
theorem psi_sq_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hc hw hwL' r
  have h1 := psi_le_L hc hw hwL' r
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith
theorem psi_sq_mul_abs_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2 * |r|) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hc hw hwL' r
  have h1 := psi_mul_abs_le hc hw hwL' r
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith
theorem integral_sq_mul_abs_le_of_le_psi (hc : 4 ≤ c) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) {F : ℝ → ℝ} (hF : ∀ r, |F r| ≤ psiC c L w r) :
    ∫ r, F r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (psi_sq_mul_abs_integrable hc hw hwL) (Eventually.of_forall fun r => ?_))
    (integral_psi_sq_mul_abs_le hc hw hwL)
  have h : F r ^ 2 ≤ psiC c L w r ^ 2 := by
    rw [← sq_abs (F r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF r) 2
  exact mul_le_mul_of_nonneg_right h (abs_nonneg r)
noncomputable def momMaj (C : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r
    + C ^ 2 * ((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))
theorem momMaj_integrable (C : ℝ) : Integrable (momMaj C) := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  exact h1.add ((h2.add h3).const_mul _)
theorem integral_momMaj (C : ℝ) : ∫ r, momMaj C r = 8 + 2 * C ^ 2 := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  have e1 : ∫ r, (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r = 8 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have e2 : ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r = 1 := by
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have e3 : ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r) = 1 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) volume
    rw [hneg]
    exact e2
  have h23 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.add h3
  unfold momMaj
  calc ∫ r, ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r
        + C ^ 2 * ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)))
      = (∫ r, (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r)
        + ∫ r, C ^ 2 * ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
        integral_add h1 (h23.const_mul _)
    _ = 8 + C ^ 2 * ((∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r)
          + ∫ r, (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := by
        rw [e1, integral_const_mul]
        congr 2
        exact integral_add h2 h3
    _ = 8 + 2 * C ^ 2 := by rw [e2, e3]; ring
theorem sq_mul_sq_le_momMaj {F : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) (r : ℝ) :
    F r ^ 2 * r ^ 2 ≤ momMaj C r := by
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  have hsq : ∀ s : ℝ, 1 < s → F r ^ 2 * s ^ 2 * s ^ 2 ≤ C ^ 2 → F r ^ 2 * s ^ 2 ≤ C ^ 2 * s ^ (-2:ℝ) := by
    intro s hs h
    have hs0 : 0 < s := by linarith
    rw [Real.rpow_neg hs0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h
  unfold momMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have hb : F r ^ 2 * r ^ 2 ≤ 4 := by
      have := h1 r
      have h0 : 0 ≤ |F r| * |r| := by positivity
      calc F r ^ 2 * r ^ 2 = (|F r| * |r|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = 4 := by norm_num
    nlinarith [hind r, hind (-r), sq_nonneg C]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    have hFsq : F r ^ 2 * r ^ 2 * r ^ 2 ≤ C ^ 2 := by
      have := h2 r
      have h0 : 0 ≤ |F r| * r ^ 2 := by positivity
      calc F r ^ 2 * r ^ 2 * r ^ 2 = (|F r| * r ^ 2) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ C ^ 2 := pow_le_pow_left₀ h0 this 2
    rcases h with h | h
    ·
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith), zero_add]
      have := hsq (-r) (by linarith) (by simpa using hFsq)
      simpa using this
    ·
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith), add_zero]
      exact hsq r h hFsq
theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    Integrable (fun r => F r ^ 2 * r ^ 2) := by
  refine (momMaj_integrable C).mono' (by fun_prop) (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_sq_le_momMaj hC h1 h2 r
theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    ∫ r, F r ^ 2 * r ^ 2 ≤ 8 + 2 * C ^ 2 := by
  rw [← integral_momMaj C]
  exact integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (momMaj_integrable C) (Eventually.of_forall fun r => sq_mul_sq_le_momMaj hC h1 h2 r)
end PsiC
end Zeta23
end
end

-- Zeta23.ThmD.WindowLocalHyps
section
noncomputable section
open Real Set MeasureTheory
namespace Zeta23
namespace AdmWindow
theorem localHypsCore {v : ℝ → ℝ} {c : ℝ} (p : PrimeSide.Setting) (hW : AdmWindow v p.L p.w c)
    (hlam : 0 < p.lam) (hlam1 : p.lam ≤ 1) (hl : 1 ≤ p.l) (hX : 1 ≤ p.X)
    (hb : 1 / 2 ≤ bv v p.L) :
    PrimeSide.LocalHypsCore c p (localFun v p.L) := by
  have hc := hW.four_le_c
  have hw := hW.one_le_w
  have hwL := hW.w8
  have hcw : 0 ≤ c / p.w := div_nonneg hW.c_nonneg hW.w_pos.le
  have hψ1 : ∀ r, |vHatR v r| ≤ PsiC.psiC c p.L p.w r := fun r => by
    rw [PsiC.psiC_eq_psiA]; exact hW.abs_vHatR_le_psiA p rfl rfl r
  have hψ2 : ∀ r, |VPhiR v r| ≤ PsiC.psiC c p.L p.w r := fun r => by
    rw [PsiC.psiC_eq_psiA]; exact hW.abs_VPhiR_le_psiA p rfl rfl r
  exact {
    four_le_cϱ := hc
    lam_pos := hlam
    lam_le_one := hlam1
    one_le_w := hw
    w_le := by linarith
    one_le_l := hl
    phiHat_cont := hW.vHatR_continuous
    phiHat_even := hW.vHatR_even
    phiHat_le_L := hW.abs_vHatR_le_L
    phiHat_le_inv := hW.abs_vHatR_mul_abs_le
    phiHat_le_sq := hW.abs_vHatR_mul_sq_le
    phiHat_sq_integrable := hW.integrable_vHatR_sq
    phiHat_sq_mul_abs_integrable := hW.integrable_vHatR_sq_mul_abs
    integral_phiHat_sq_mul_abs_le := PsiC.integral_sq_mul_abs_le_of_le_psi hc hw hwL hψ1
    phiHat_sq_mul_sq_integrable :=
      PsiC.integrable_sq_mul_sq_of_bounds hW.vHatR_continuous hcw hW.abs_vHatR_mul_abs_le
        hW.abs_vHatR_mul_sq_le
    integral_phiHat_sq_mul_sq_le :=
      PsiC.integral_sq_mul_sq_le_of_bounds hcw hW.abs_vHatR_mul_abs_le hW.abs_vHatR_mul_sq_le
    phiHat_sq_integral := hW.integral_vHatR_sq
    phiHat_sq_fourier := hW.integral_vHatR_sq_mul_cos
    g_nonneg := hW.gv_nonneg
    g_le_Aphi := hW.gv_le_Av
    Aphi_le := hW.Av_le
    Phi_contDiff := hW.VPhiR_contDiff_one
    Phi_even := hW.VPhiR_even
    Phi_le_L := hW.abs_VPhiR_le_L
    Phi_le_inv := hW.abs_VPhiR_mul_abs_le
    Phi_le_sq := hW.abs_VPhiR_mul_sq_le
    Phi_sq_integrable := hW.integrable_VPhiR_sq
    Phi_sq_mul_abs_integrable := hW.integrable_VPhiR_sq_mul_abs
    integral_Phi_sq_mul_abs_le := PsiC.integral_sq_mul_abs_le_of_le_psi hc hw hwL hψ2
    Phi_sq_mul_sq_integrable :=
      PsiC.integrable_sq_mul_sq_of_bounds hW.VPhiR_continuous hcw hW.abs_VPhiR_mul_abs_le
        hW.abs_VPhiR_mul_sq_le
    integral_Phi_sq_mul_sq_le :=
      PsiC.integral_sq_mul_sq_le_of_bounds hcw hW.abs_VPhiR_mul_abs_le hW.abs_VPhiR_mul_sq_le
    Phi_zero := hW.VPhiR_zero
    Phi_sq_integral := hW.integral_VPhiR_sq
    Phi_sq_fourier := hW.integral_VPhiR_sq_mul_cos
    poisson := fun τ τ' => hW.hasSum_vHatR_mul p.T τ τ'
    b_ge_half := hb
    b_le_a := hW.bv_le_av
    a_le_one := hW.av_le_one
    psi_integrable := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.psi_integrable hc hw hwL
    psi_sq_integrable := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.psi_sq_integrable hc hw hwL
    integral_psi_Ioi_le := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.integral_psi_Ioi_le hc hw hwL
    integral_psi_sq_le := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.integral_psi_sq_le hc hw hwL
    phiHat_le_psi := hW.abs_vHatR_le_psiA p rfl rfl
    Phi_le_psi := hW.abs_VPhiR_le_psiA p rfl rfl
    PiX_cont := PiX_continuous p.X_pos
    PiX_bound := PiX_abs_le hX }
end AdmWindow
end Zeta23
end
end

-- Zeta23.ThmD.BridgeD
section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Zeta23
namespace ThmD
variable {ϱ : ℝ → ℝ} {lam L w : ℝ}
lemma four_le_cDT (hϱ : TaperProfile ϱ) (lam : ℝ) : 4 ≤ cDT ϱ lam := by
  unfold cDT
  have h := Taper.four_le_cRho hϱ
  nlinarith [sq_nonneg lam]
theorem admWindow_phiD (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) : AdmWindow (phiD ϱ lam L w) L w (cDT ϱ lam) where
  one_le_w := hw
  w8 := hwL
  four_le_c := four_le_cDT hϱ lam
  even := phiD_even
  nonneg := phiD_nonneg hϱ
  le_one := phiD_le_one hϱ
  contDiff := phiD_contDiff hϱ h0 h1 (by linarith) (by linarith)
  support := fun _ hu => phiD_eq_zero hϱ (by linarith) hu
  l1_deriv := integral_abs_deriv_phiD_le hϱ h0 h1 (by linarith) (by linarith)
  l1_deriv_sq := integral_abs_deriv_phiD_sq_le hϱ h0 h1 (by linarith) (by linarith)
  l1_deriv2 := integral_abs_deriv2_phiD_le hϱ h0 h1 hw hwL
  l1_deriv2_sq := integral_abs_deriv2_phiD_sq_le hϱ h0 h1 hw hwL
def _root_.Zeta23.Params.phiD (P : Params) (T : ℝ) : ℝ → ℝ := Zeta23.ThmD.phiD P.ϱ P.lam (P.L T) P.w
def _root_.Zeta23.Params.localFunD (P : Params) (T : ℝ) : PrimeSide.LocalFun :=
  AdmWindow.localFun (P.phiD T) (P.L T)
theorem admWindow_params {P : Params} (hP : P.Valid) {T : ℝ} (hwL : 8 * P.w ≤ P.L T) :
    AdmWindow (P.phiD T) (P.L T) P.w (cDT P.ϱ P.lam) :=
  admWindow_phiD hP.taper hP.lam_pos hP.lam_le_one hP.one_le_w hwL
lemma bStar_ge (h0 : 0 < lam) (h1 : lam ≤ 1) : 1 / 2 + 1 / π ≤ bStar lam := by
  rw [bStar_eq h0]
  have hθ := theta_pos h0
  have hθle : theta lam ≤ (Real.sqrt 2)⁻¹ := theta_le h1 h0.le
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have h2θ : 2 * theta lam ≤ π / 2 := by
    have e : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      rw [← div_eq_mul_inv, div_eq_iff hs2pos.ne']
      have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); nlinarith
    have := Real.pi_gt_three
    nlinarith
  have hsin : 2 / π * (2 * theta lam) ≤ Real.sin (2 * theta lam) :=
    Real.mul_le_sin (by positivity) h2θ
  have hπ := Real.pi_pos
  have e : (1 : ℝ) / π = 2 / π * (2 * theta lam) / (4 * theta lam) := by
    field_simp; ring
  rw [e]
  gcongr
lemma bv_phiD_ge_half (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) (hLw : 4 * π * w ≤ L) :
    1 / 2 ≤ AdmWindow.bv (phiD ϱ lam L w) L := by
  have hL : 0 < L := by linarith
  have h := bD_close hϱ h0 h1 hw hwL
  have hb := bStar_ge h0 h1
  have hπ := Real.pi_pos
  have h4 : 4 * w / L ≤ 1 / π := by
    rw [div_le_div_iff₀ hL hπ]; linarith
  unfold AdmWindow.bv
  linarith [(abs_le.mp h).1]
theorem localHypsCoreD_eventually {P : Params} (hP : P.Valid) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      PrimeSide.LocalHypsCore (cDT P.ϱ P.lam) (P.toSetting T) (P.localFunD T) := by
  have hl : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hL : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  have hX : ∀ᶠ T in atTop, 1 ≤ P.X T := by
    filter_upwards [hL.eventually_ge_atTop 0] with T h
    simpa [Params.X] using Real.one_le_exp h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hl.eventually_ge_atTop 1).and
    ((hL.eventually_ge_atTop (8 * P.w)).and ((hL.eventually_ge_atTop (4 * π * P.w)).and hX)))
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨h1, h8, h4π, hX1⟩ := hT₀ T hT
  exact AdmWindow.localHypsCore (P.toSetting T) (admWindow_params hP h8) hP.lam_pos hP.lam_le_one
    h1 hX1 (bv_phiD_ge_half hP.taper hP.lam_pos hP.lam_le_one hP.one_le_w h8 h4π)
end ThmD
end Zeta23
end
end

-- Zeta23.ThmD.Concrete
section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace ThmD
open PrimeSide PaperParams
variable {P : Params}
def LocalHypsCoreDEventually (P : Params) : Prop :=
  ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    PrimeSide.LocalHypsCore (cDT P.ϱ P.lam) (P.toSetting T) (P.localFunD T)
lemma evBound_of_eventuallyAtCoreD (hLoc : LocalHypsCoreDEventually P)
    {f g : Setting → LocalFun → ℝ}
    (h : ∃ C : ℝ, EventuallyAtCore (cDT P.ϱ P.lam) P.lam (fun p F => |f p F| ≤ C * g p F))
    (hg : ∀ᶠ T in atTop, 0 ≤ g (P.toSetting T) (P.localFunD T)) :
    EvBound (fun T => f (P.toSetting T) (P.localFunD T))
      (fun T => g (P.toSetting T) (P.localFunD T)) := by
  obtain ⟨T₀, hT₀⟩ := hLoc
  obtain ⟨C, T₁, hT₁⟩ := h
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hg
  refine ⟨max C 1, by positivity, max T₀ (max T₁ T₂), fun T hT => ?_⟩
  have h0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have h1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have := hT₁ (P.toSetting T) (P.localFunD T) rfl h1 (hT₀ T h0)
  calc |f (P.toSetting T) (P.localFunD T)| ≤ C * g (P.toSetting T) (P.localFunD T) := this
    _ ≤ max C 1 * g (P.toSetting T) (P.localFunD T) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hT₂ T h2)
end ThmD
end Zeta23
end
end

-- Zeta23.ThmD.ParamsD
section
noncomputable section
open Real
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
def atD : Params := ⟨fun x => P.phiD T (P.L T / 2 - P.w * x), P.lam, P.w⟩
@[simp] theorem atD_lam : (P.atD T).lam = P.lam := rfl
@[simp] theorem atD_w : (P.atD T).w = P.w := rfl
@[simp] theorem atD_L : (P.atD T).L = P.L := rfl
@[simp] theorem atD_X : (P.atD T).X = P.X := rfl
@[simp] theorem atD_hgrid : (P.atD T).hgrid = P.hgrid := rfl
@[simp] theorem atD_d : (P.atD T).d = P.d := rfl
@[simp] theorem atD_tau : (P.atD T).tau = P.tau := rfl
variable {P}
end Params
end Zeta23
end
end

-- Zeta23.Defs.Profile
section
noncomputable section
namespace Zeta23
theorem taperProfile_smoothTransition : TaperProfile Real.smoothTransition where
  contDiff := Real.smoothTransition.contDiff
  monotone := Real.smoothTransition.monotone
  eq_zero := fun _ hx => Real.smoothTransition.zero_of_nonpos hx
  eq_one := fun _ hx => Real.smoothTransition.one_of_one_le hx
def stdProfile : ℝ → ℝ := Real.smoothTransition
theorem taperProfile_stdProfile : TaperProfile stdProfile := taperProfile_smoothTransition
end Zeta23
end
end

-- Zeta23.ExplicitFormula
section
open MeasureTheory Complex Filter Set
open scoped Real FourierTransform Convolution ComplexConjugate ArithmeticFunction
noncomputable section
namespace Zeta23
namespace EF
end EF
namespace EF
theorem paperFT_ofReal_eq_fourier (k : ℝ → ℂ) (τ : ℝ) :
    paperFT k τ = 𝓕 k (-τ / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold paperFT
  congr 1; ext u
  rw [smul_eq_mul, mul_comm (k u)]
  congr 1
  have : (-2 * π * u * (-τ / (2 * π))) = τ * u := by
    field_simp
  rw [this]
  push_cast
  ring_nf
end EF
end Zeta23
end
end

-- Zeta23.Main
section
noncomputable section
namespace Zeta23
def paramsOf (ϱ : ℝ → ℝ) (lam : ℝ) : Params := ⟨ϱ, lam, 1⟩
lemma paramsOf_valid {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (paramsOf ϱ lam).Valid := ⟨hϱ, h0, h1, le_rfl⟩
end Zeta23
end
end

-- Zeta23.ThmE.Statement
section
open scoped BigOperators ComplexConjugate
open Complex Set
noncomputable section
namespace Zeta23
namespace ThmE
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def IsNontrivialZeroL (ρ : ℂ) : Prop := χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
def zeroMultL (ρ : ℂ) : ℕ := (analyticOrderAt χ.LFunction ρ).toNat
structure LSeam : Prop where
  one_le_mult : ∀ ρ, IsNontrivialZeroL χ ρ → 1 ≤ zeroMultL χ ρ
  reflect_zero : ∀ ρ, IsNontrivialZeroL χ ρ → IsNontrivialZeroL χ (reflect ρ)
  mult_reflect : ∀ ρ, IsNontrivialZeroL χ ρ → zeroMultL χ (reflect ρ) = zeroMultL χ ρ
  finite_window : ∀ T₁ T₂ : ℝ,
    ({ρ | IsNontrivialZeroL χ ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite
variable {χ}
section seam_rfl
variable (hs : LSeam χ) (T₁ T₂ : ℝ)
end seam_rfl
variable (χ)
open scoped Classical in
def parity : ℕ := if χ.Even then 0 else 1
def coeff : ℕ → ℂ := fun n => χ (n : ZMod q)
end ThmE
end Zeta23
end
end

-- Zeta23.GammaFacts
section
namespace Zeta23
open Complex
open scoped ContDiff
theorem digamma_conj (z : ℂ) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w
    simp only [Function.comp_apply]
    rw [Complex.Gamma_conj]
    exact Complex.conj_conj _
  have hd : deriv Complex.Gamma ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (deriv Complex.Gamma z) := by
    conv_lhs => rw [← hG, deriv_conj_conj]
    simp only [Function.comp_apply, Complex.conj_conj]
  simp only [Complex.digamma_def, logDeriv_apply]
  rw [hd, Complex.Gamma_conj, ← map_div₀]
theorem mu_even (τ : ℝ) : mu (-τ) = mu τ := by
  unfold mu
  have harg : (1 / 4 + Complex.I * ((-τ : ℝ) : ℂ) / 2 : ℂ)
      = (starRingEnd ℂ) (1 / 4 + Complex.I * (τ : ℂ) / 2) := by
    apply Complex.ext <;> simp [map_ofNat]
  rw [show ((-τ : ℝ) : ℂ) = -(τ : ℂ) by push_cast; ring] at harg ⊢
  rw [harg, digamma_conj]
  simp
private lemma gamma_ne_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
end Zeta23
end

-- Zeta23.GammaFacts.Mu
section
noncomputable section
namespace Zeta23
namespace MuFields
open Complex Filter Topology
variable {a : ℝ}
lemma abscissa_mem (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ((a : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  simp at hre
  have h0 : (0 : ℤ) < k := by
    have h : (0 : ℝ) < (k : ℝ) := by rw [hre]; exact ha0
    exact_mod_cast h
  have h1 : k < 1 := by
    have h : (k : ℝ) < 1 := by rw [hre]; exact ha1
    exact_mod_cast h
  omega
lemma re_term_eq (t : ℝ) (n : ℕ) :
    ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((a : ℂ) + Complex.I * t) + n + 1)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2) := by
  rw [Complex.sub_re]
  congr 1
  · rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) by
        push_cast
        ring]
    exact Complex.ofReal_re _
  · rw [one_div, Complex.inv_re]
    have hre : (((a : ℂ) + Complex.I * t) + n + 1).re = (n : ℝ) + 1 + a := by
      simp
      ring
    have him : (((a : ℂ) + Complex.I * t) + n + 1).im = t := by simp
    rw [hre, Complex.normSq_apply, hre, him]
    ring
lemma re_inv_eq (t : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + Complex.I * t)).re = a / (a ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re]
  have hre : ((a : ℂ) + Complex.I * t).re = a := by simp
  have him : ((a : ℂ) + Complex.I * t).im = t := by simp
  rw [hre, Complex.normSq_apply, hre, him]
  ring
lemma summable_re_terms (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    Summable (fun n : ℕ =>
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hs := Zeta23.DigammaSeries.summable_digamma_series (abscissa_mem ha0 ha1 t)
  have hmap := hs.map Complex.reCLM Complex.continuous_re
  refine hmap.congr fun n => ?_
  exact re_term_eq t n
theorem re_digamma_vertical (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * t)).re
      = -Real.eulerMascheroniConstant - a / (a ^ 2 + t ^ 2)
        + ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hmem := abscissa_mem ha0 ha1 t
  have h := Zeta23.DigammaSeries.digamma_series hmem
  have hre := congrArg Complex.re h
  rw [hre]
  rw [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  congr 1
  · congr 1
    exact re_inv_eq t
  ·
    have hs := Zeta23.DigammaSeries.summable_digamma_series hmem
    have hmap := Complex.reCLM.map_tsum hs
    rw [show (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))).re
      = Complex.reCLM (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))) from rfl, hmap]
    congr 1
    funext n
    exact re_term_eq t n
theorem re_digamma_mono (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ) + Complex.I * t)).re)
      (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only
  rw [re_digamma_vertical ha0 ha1, re_digamma_vertical ha0 ha1]
  have ht1 : (0 : ℝ) ≤ t₁ := h₁
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hmono1 : a / (a ^ 2 + t₂ ^ 2) ≤ a / (a ^ 2 + t₁ ^ 2) :=
    div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2))
        ≤ 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2) := by
    intro n
    have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have h2 : ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2)
        ≤ ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2) :=
      div_le_div_of_nonneg_left hna.le (by positivity) (by linarith)
    linarith
  have hsum := (summable_re_terms ha0 ha1 t₁).tsum_le_tsum hterm
    (summable_re_terms ha0 ha1 t₂)
  linarith
lemma mu_eq (τ : ℝ) :
    Zeta23.mu τ = (1 / (2 * Real.pi))
        * (Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      - Real.log Real.pi / (2 * Real.pi) := by
  unfold Zeta23.mu
  congr 3
  push_cast
  ring
theorem mu_monotoneOn : MonotoneOn Zeta23.mu (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  rw [mu_eq, mu_eq]
  have hmono := re_digamma_mono (a := 1 / 4) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₁] : (0 : ℝ) ≤ t₁ / 2))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₂] : (0 : ℝ) ≤ t₂ / 2))
    (by linarith)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left hmono h2π
  linarith
theorem mu_zero_le (τ : ℝ) : Zeta23.mu 0 ≤ Zeta23.mu τ := by
  have heven := Zeta23.mu_even
  rcases le_total 0 τ with h | h
  · exact mu_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · have h1 : Zeta23.mu τ = Zeta23.mu (-τ) := (heven τ).symm
    rw [h1]
    exact mu_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
theorem neg_one_lt_mu_zero : (-1 : ℝ) < Zeta23.mu 0 := by
  rw [mu_eq]
  rw [show ((0 : ℝ) / 2 : ℝ) = (0 : ℝ) by norm_num]
  have hre := re_digamma_vertical (a := 1 / 4) (by norm_num) (by norm_num) 0
  rw [hre]
  have hS : (0 : ℝ) ≤ ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2)) := by
    refine tsum_nonneg fun n => ?_
    have hna : (0 : ℝ) < (n : ℝ) + 1 + 1 / 4 := by positivity
    have h1 : ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2)
        = 1 / ((n : ℝ) + 1 + 1 / 4) := by
      rw [show (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2) = ((n : ℝ) + 1 + 1 / 4) ^ 2 by ring]
      rw [sq]
      rw [div_mul_eq_div_div]
      rw [div_self hna.ne']
    rw [h1]
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1 + 1 / 4) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le h2 (by linarith)
    linarith
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  have hlogπ : Real.log Real.pi < 1.4 := by
    have h1 : Real.log Real.pi < Real.log 4 := Real.log_lt_log Real.pi_pos hπ4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h3 := Real.log_two_lt_d9
    nlinarith
  have hquarter : (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 4 := by norm_num
  rw [hquarter]
  set S : ℝ := ∑' n : ℕ,
    (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2))
    with hSdef
  have hform : 1 / (2 * Real.pi) * (-Real.eulerMascheroniConstant - 4 + S)
        - Real.log Real.pi / (2 * Real.pi)
      = (-Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi) * (1 / (2 * Real.pi)) := by
    ring
  rw [hform]
  have hX : -(2 * Real.pi)
      < -Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi := by
    have hnorm : (1.4 : ℝ) = 14 / 10 := by norm_num
    linarith
  calc (-1 : ℝ) = -(2 * Real.pi) * (1 / (2 * Real.pi)) := by
        field_simp
    _ < (-Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi) * (1 / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_right hX (by positivity)
lemma trigamma_tail_le {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹ ≤ 12 / |t| := by
  have ht0 : (0 : ℝ) < |t| := by linarith
  have htsq : (0 : ℝ) < t ^ 2 := by
    have := sq_abs t
    nlinarith
  set N : ℕ := ⌈|t|⌉₊ + 2 with hN
  have hNt : |t| ≤ (N : ℝ) := by
    calc |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by
          rw [hN]
          push_cast
          linarith
  have hNle : (N : ℝ) ≤ |t| + 3 := by
    rw [hN]
    push_cast
    have := Nat.ceil_lt_add_one (abs_nonneg t)
    linarith
  have hsummable : Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
    · have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at h3
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      nlinarith
  rw [← hsummable.sum_add_tsum_nat_add N]
  have hhead : ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
      ≤ (N : ℝ) * (t ^ 2)⁻¹ := by
    have h1 : ∀ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by
      intro i _
      gcongr
      nlinarith [sq_nonneg ((1 / 4 : ℝ) + i)]
    calc ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ _i ∈ Finset.range N, (t ^ 2)⁻¹ := Finset.sum_le_sum h1
      _ = (N : ℝ) * (t ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
  have htail : ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
      ≤ ((N : ℝ) - 1)⁻¹ := by
    have hN2 : (2 : ℕ) ≤ N := by
      rw [hN]
      omega
    push_cast
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun K => ?_
    have hterm : ∀ i : ℕ, (((1 / 4 : ℝ) + (i + N)) ^ 2 + t ^ 2)⁻¹
        ≤ ((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹ := by
      intro i
      have hiN1 : (1 : ℝ) ≤ (i : ℝ) + N - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have := Nat.cast_nonneg (α := ℝ) i
        linarith
      have hpos1 : (0 : ℝ) < (i : ℝ) + N - 1 := by linarith
      have hpos2 : (0 : ℝ) < (i : ℝ) + N := by linarith
      have hsub : ((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹
          = (((i : ℝ) + N - 1) * ((i : ℝ) + N))⁻¹ := by
        rw [inv_sub_inv hpos1.ne' hpos2.ne']
        ring_nf
      rw [hsub]
      have hd1 : (0 : ℝ) < ((i : ℝ) + N - 1) * ((i : ℝ) + N) := mul_pos hpos1 hpos2
      have hd2 : ((i : ℝ) + N - 1) * ((i : ℝ) + N)
          ≤ ((1 / 4 : ℝ) + ((i : ℝ) + (N : ℝ))) ^ 2 + t ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) i, sq_nonneg t]
      have h3 := one_div_le_one_div_of_le hd1 hd2
      simpa [one_div] using h3
    calc ∑ i ∈ Finset.range K, (((1 / 4 : ℝ) + (i + N)) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range K, (((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((N : ℝ) - 1)⁻¹ - ((K : ℝ) + N - 1)⁻¹ := by
          have htel := Finset.sum_range_sub' (f := fun i : ℕ => ((i : ℝ) + N - 1)⁻¹) K
          simp only [Nat.cast_zero, zero_add] at htel
          rw [← htel]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hx : (((i + 1 : ℕ) : ℝ) + N - 1)⁻¹ = ((i : ℝ) + N)⁻¹ := by
            push_cast
            ring_nf
          rw [hx]
      _ ≤ ((N : ℝ) - 1)⁻¹ := by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          have : (0 : ℝ) < (K : ℝ) + N - 1 := by
            have := Nat.cast_nonneg (α := ℝ) K
            linarith
          have : (0 : ℝ) ≤ ((K : ℝ) + N - 1)⁻¹ := by positivity
          linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℕ) ≤ N := by
      rw [hN]
      omega
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  have hNm1 : |t| ≤ (N : ℝ) - 1 := by
    rw [hN]
    push_cast
    have := Nat.le_ceil |t|
    linarith
  have htail2 : ((N : ℝ) - 1)⁻¹ ≤ |t|⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le ht0 hNm1
  have hhead2 : (N : ℝ) * (t ^ 2)⁻¹ ≤ 10 / |t| := by
    have hts : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [hts]
    rw [div_eq_mul_inv]
    have h1 : (N : ℝ) ≤ 7 * |t| := by linarith
    calc (N : ℝ) * ((|t| ^ 2)⁻¹) ≤ 7 * |t| * ((|t| ^ 2)⁻¹) := by
          gcongr
      _ = 7 * |t|⁻¹ := by
          field_simp
      _ ≤ 10 * |t|⁻¹ := by
          have : (0 : ℝ) ≤ |t|⁻¹ := by positivity
          linarith
  calc (∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹)
        + ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
      ≤ (N : ℝ) * (t ^ 2)⁻¹ + ((N : ℝ) - 1)⁻¹ := add_le_add hhead htail
    _ ≤ 10 / |t| + |t|⁻¹ := add_le_add hhead2 htail2
    _ ≤ 12 / |t| := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have : (0 : ℝ) ≤ |t|⁻¹ := by positivity
        linarith
lemma summable_quarter_line (t : ℝ) :
    Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
  · have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
      funext n
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq] at h3
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    nlinarith
end MuFields
end Zeta23
end
end

-- Zeta23.GammaFacts.IntMu
section
noncomputable section
namespace Zeta23
namespace MuInts
open MeasureTheory intervalIntegral
lemma integral_main_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
      = T * ell1 T / (2 * Real.pi) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ => (1 / (2 * Real.pi)) * (x * Real.log (x / (2 * Real.pi)) - x))
        ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) τ :=
      (hasDerivAt_id τ).div_const _
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)))
        (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) τ := by
      have h3 := (Real.hasDerivAt_log (by positivity : τ / (2 * Real.pi) ≠ 0)).comp τ h1
      have heq : 1 / (2 * Real.pi) / (τ / (2 * Real.pi))
          = (τ / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) := by ring
      rw [heq]
      exact h3
    have h4 : HasDerivAt (fun x : ℝ => x * Real.log (x / (2 * Real.pi)))
        (Real.log (τ / (2 * Real.pi)) + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi)))) τ := by
      have h4a := (hasDerivAt_id τ).mul h2
      have heq : Real.log (τ / (2 * Real.pi)) + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi)))
          = 1 * Real.log (τ / (2 * Real.pi))
            + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) := by ring
      rw [heq]
      exact h4a
    have h5 := (h4.sub (hasDerivAt_id τ)).const_mul (1 / (2 * Real.pi))
    have hτne : τ ≠ 0 := hτ0.ne'
    have heq : (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
        = 1 / (2 * Real.pi) * (Real.log (τ / (2 * Real.pi))
            + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) - 1) := by
      have hmul : τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) = 1 := by
        field_simp
      rw [hmul]
      ring
    rw [heq]
    exact h5
  have hcont : IntervalIntegrable
      (fun τ : ℝ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hcont]
  have h2T : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log (T / (2 * Real.pi)) := by
    rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  rw [h2T]
  unfold ell1 l
  field_simp
  ring
lemma integral_main_sq_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), Real.log (τ / (2 * Real.pi)) ^ 2
      = T * (ell1 T ^ 2 + 1 - 2 * Real.log 2 ^ 2) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ =>
          x * (Real.log (x / (2 * Real.pi)) ^ 2 - 2 * Real.log (x / (2 * Real.pi)) + 2))
        (Real.log (τ / (2 * Real.pi)) ^ 2) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) τ :=
      (hasDerivAt_id τ).div_const _
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) (1 / τ) τ := by
      have h3 := (Real.hasDerivAt_log (by positivity : τ / (2 * Real.pi) ≠ 0)).comp τ h1
      have heq : 1 / τ = (τ / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) := by
        rw [inv_div]
        field_simp
      rw [heq]
      exact h3
    have h4 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)) ^ 2)
        (2 * Real.log (τ / (2 * Real.pi)) * (1 / τ)) τ := by
      have h5 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)) ^ 2)
          ((2 : ℕ) * Real.log (τ / (2 * Real.pi)) ^ (2 - 1) * (1 / τ)) τ := h2.pow 2
      convert h5 using 1
      norm_num
    have h6 : HasDerivAt (fun x : ℝ =>
        Real.log (x / (2 * Real.pi)) ^ 2 - 2 * Real.log (x / (2 * Real.pi)) + 2)
        (2 * Real.log (τ / (2 * Real.pi)) * (1 / τ) - 2 * (1 / τ)) τ := by
      have h7 := (h4.sub (h2.const_mul 2)).add_const 2
      exact h7
    have h8 := (hasDerivAt_id τ).mul h6
    have hτne : τ ≠ 0 := hτ0.ne'
    have heq : Real.log (τ / (2 * Real.pi)) ^ 2
        = 1 * (Real.log (τ / (2 * Real.pi)) ^ 2 - 2 * Real.log (τ / (2 * Real.pi)) + 2)
          + τ * (2 * Real.log (τ / (2 * Real.pi)) * (1 / τ) - 2 * (1 / τ)) := by
      field_simp
      ring
    rw [heq]
    exact h8
  have hcont : IntervalIntegrable
      (fun τ : ℝ => Real.log (τ / (2 * Real.pi)) ^ 2) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact (((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).pow 2).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hcont]
  have h2T : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log (T / (2 * Real.pi)) := by
    rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  rw [h2T]
  unfold ell1 l
  ring
end MuInts
end Zeta23
end
end

-- Zeta23.WeilEF.GammaRBracket
section
noncomputable section
namespace Zeta23
namespace WeilEF
open Complex
theorem digamma_conj {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma (starRingEnd ℂ z) = starRingEnd ℂ (Complex.digamma z) := by
  have hz' : starRingEnd ℂ z ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    apply hz
    refine ⟨k, ?_⟩
    have := congrArg (starRingEnd ℂ) hk
    simpa using this
  have h1 := Zeta23.DigammaSeries.hasSum_digamma_series hz
  have h2 := Zeta23.DigammaSeries.hasSum_digamma_series hz'
  have h1c : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (starRingEnd ℂ z + n + 1))
      (starRingEnd ℂ (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z)) := by
    have := (Complex.hasSum_conj' ).mpr h1
    refine this.congr_fun fun n => ?_
    simp only [map_sub, map_div₀, map_one, map_add, map_natCast]
  have huniq := h2.unique h1c
  have e : starRingEnd ℂ (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z)
      = starRingEnd ℂ (Complex.digamma z) + (Real.eulerMascheroniConstant : ℂ)
        + 1 / starRingEnd ℂ z := by
    simp only [map_add, map_div₀, map_one, Complex.conj_ofReal]
  rw [e] at huniq
  linear_combination huniq
end WeilEF
end Zeta23
end
end

-- Zeta23.ThmE.IntMuChi
section
noncomputable section
namespace Zeta23
namespace ThmE
namespace IntMuChi
open MeasureTheory intervalIntegral
section Generic
variable {g : ℝ → ℝ}
theorem int_g_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : 1 ≤ T) :
    |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T := by
  have hC0 : 0 ≤ C := by
    have h := hC 1 (by norm_num)
    have := abs_nonneg (g 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))
    nlinarith
  have hμcont : Continuous g := hcont
  have hT0 : (0 : ℝ) < T := by linarith
  have hint_mu : IntervalIntegrable g volume T (2 * T) :=
    hμcont.intervalIntegrable _ _
  have hint_main : IntervalIntegrable
      (fun τ : ℝ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).continuousWithinAt
  have hsplit : (∫ τ in T..(2 * T), g τ)
      = (∫ τ in T..(2 * T), (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
        + ∫ τ in T..(2 * T),
            (g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) := by
    rw [← intervalIntegral.integral_add hint_main (hint_mu.sub hint_main)]
    congr 1
    funext τ
    ring
  rw [hsplit, MuInts.integral_main_eq hT0]
  rw [add_sub_cancel_left]
  have herr_int : IntervalIntegrable
      (fun τ : ℝ => g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
      volume T (2 * T) := hint_mu.sub hint_main
  have hbound : ∀ τ ∈ Set.Icc T (2 * T),
      |g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_trans hT hτ.1
    have habs : |τ| = τ := abs_of_pos (by linarith)
    have h := hC τ (by rwa [habs])
    rwa [habs] at h
  have hCtau : IntervalIntegrable (fun τ : ℝ => C / τ ^ 2) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact (continuousAt_const.div (continuousAt_pow _ _) (by positivity)).continuousWithinAt
  have hCint : ∫ τ in T..(2 * T), C / τ ^ 2 = C / (2 * T) := by
    have hftc2 : ∀ τ ∈ Set.uIcc T (2 * T),
        HasDerivAt (fun x : ℝ => -C / x) (C / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / τ ^ 2) τ := (hasDerivAt_id τ).inv hτ0.ne'
      have h1 := hinv.const_mul (-C)
      have h3 : (fun x : ℝ => -C * x⁻¹) = fun x : ℝ => -C / x := by
        funext x
        ring
      rw [h3] at h1
      have heq : -C * (-1 / τ ^ 2) = C / τ ^ 2 := by ring
      rw [heq] at h1
      exact h1
    rw [integral_eq_sub_of_hasDerivAt hftc2 hCtau]
    field_simp
    ring
  calc |∫ τ in T..(2 * T),
        (g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))|
      ≤ ∫ τ in T..(2 * T),
          |g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ τ in T..(2 * T), C / τ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) herr_int.abs hCtau ?_
        intro τ hτ
        exact hbound τ hτ
    _ = C / (2 * T) := hCint
    _ ≤ C / T := by
        have h2 : (0 : ℝ) < 2 * T := by linarith
        rw [div_le_div_iff₀ h2 hT0]
        nlinarith
set_option maxHeartbeats 1600000 in
theorem int_g_sq_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * (C * (1 + C) + 1)) ≤ T) :
    |(∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ (8 * (1 + 2 * Real.log 2 ^ 2) + 1) * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  have hC0 : 0 ≤ C := by
    have h := hC 1 (by norm_num)
    have := abs_nonneg (g 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))
    nlinarith
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hμcont : Continuous g := hcont
  set C₂ : ℝ := C * (1 + C) + 1 with hC₂
  have hC₂0 : (0 : ℝ) < C₂ := by nlinarith
  set m : ℝ := Real.log 2 with hm
  have hm0 : (0 : ℝ) < m := Real.log_pos (by norm_num)
  have hm1 : m < 1 := by
    rw [hm]
    have := Real.log_two_lt_d9
    linarith
  have hT1 : 2 * Real.pi * Real.exp 4 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 32 * Real.pi ^ 2 * C₂ ≤ T := le_trans (le_max_right _ _) hT
  have hexp1 : (1 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ)]
  have hL4 : (4 : ℝ) ≤ l T := by
    unfold l
    rw [show (4 : ℝ) = Real.log (Real.exp 4) from (Real.log_exp 4).symm]
    apply Real.log_le_log (Real.exp_pos 4)
    rw [le_div_iff₀ (by positivity)]
    linarith
  set L : ℝ := l T with hLdef
  have hL0 : (0 : ℝ) < L := by linarith
  have hL_le_T : L ≤ T := by
    rw [hLdef]
    unfold l
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2 * Real.pi))
    have h2 : T / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    linarith
  have hell : ell1 T = L + 2 * m - 1 := by
    unfold ell1
    rw [← hLdef, ← hm]
  have hell_pos : (0 : ℝ) < ell1 T := by
    rw [hell]
    nlinarith
  have hell_ge : L / 2 ≤ ell1 T := by
    rw [hell]
    nlinarith
  have hell2 : L ^ 2 / 4 ≤ ell1 T ^ 2 := by
    nlinarith [hell_ge, hL0, hell_pos]
  have hmain_bound : ∀ τ ∈ Set.Icc T (2 * T),
      |(1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| ≤ (L + m) / (2 * Real.pi) := by
    intro τ hτ
    have hτT : T ≤ τ := hτ.1
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτT
    have hlog_nonneg : (0 : ℝ) ≤ Real.log (τ / (2 * Real.pi)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hlog_le : Real.log (τ / (2 * Real.pi)) ≤ L + m := by
      have h1 : Real.log (τ / (2 * Real.pi)) ≤ Real.log (2 * T / (2 * Real.pi)) := by
        apply Real.log_le_log (by positivity)
        gcongr
        exact hτ.2
      have h2 : Real.log (2 * T / (2 * Real.pi)) = m + L := by
        rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
          Real.log_mul (by norm_num) (by positivity), hm, hLdef]
        rfl
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)),
      abs_of_nonneg hlog_nonneg]
    rw [one_div, div_eq_mul_inv (L + m), mul_comm (L + m)]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have herr_bound : ∀ τ ∈ Set.Icc T (2 * T),
      |g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2|
        ≤ C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C) := by
    intro τ hτ
    have hτT : T ≤ τ := hτ.1
    have hτ1 : (1 : ℝ) ≤ τ := by nlinarith
    have habs : |τ| = τ := abs_of_pos (by linarith)
    have herr := hC τ (by rwa [habs])
    rw [habs] at herr
    have hmb := hmain_bound τ hτ
    have hsq : g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2
        = (g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
          * (g τ + (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) := by
      ring
    rw [hsq, abs_mul]
    have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
    have hCτ : C / τ ^ 2 ≤ C := by
      rw [div_le_iff₀ hτ2]
      have hτsq1 : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
      nlinarith
    have hsum_bound : |g τ + (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))|
        ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by
      have h4 := abs_sub_abs_le_abs_sub (g τ)
        ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
      have h5 : |g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| ≤ C :=
        le_trans herr hCτ
      have h3 : |g τ| ≤ (L + m) / (2 * Real.pi) + C := by linarith
      calc |g τ + (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))|
          ≤ |g τ| + |(1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| :=
            abs_add_le _ _
        _ ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by linarith
    exact mul_le_mul herr hsum_bound (abs_nonneg _) (by positivity)
  have hint_mu2 : IntervalIntegrable (fun τ : ℝ => g τ ^ 2) volume T (2 * T) :=
    (hμcont.pow 2).intervalIntegrable _ _
  have hint_main2 : IntervalIntegrable
      (fun τ : ℝ => ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)
      volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _))).pow 2).continuousWithinAt
  have hCtau2 : IntervalIntegrable
      (fun τ : ℝ => C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C)) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((continuousAt_const.div (continuousAt_pow _ _) (by positivity)).mul
      continuousAt_const).continuousWithinAt
  have hmain2 : ∫ τ in T..(2 * T), ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2
      = (1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2)) := by
    rw [show (fun τ : ℝ => ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)
        = fun τ : ℝ => (1 / (4 * Real.pi ^ 2)) * Real.log (τ / (2 * Real.pi)) ^ 2
      from funext fun τ => by field_simp; ring]
    rw [intervalIntegral.integral_const_mul, MuInts.integral_main_sq_eq hT0, hm]
  have hsplit : (∫ τ in T..(2 * T), g τ ^ 2)
      = (∫ τ in T..(2 * T), ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)
        + ∫ τ in T..(2 * T),
            (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2) := by
    rw [← intervalIntegral.integral_add hint_main2 (hint_mu2.sub hint_main2)]
    congr 1
    funext τ
    ring
  have hCint : ∫ τ in T..(2 * T), C / τ ^ 2 = C / (2 * T) := by
    have hftc2 : ∀ τ ∈ Set.uIcc T (2 * T),
        HasDerivAt (fun x : ℝ => -C / x) (C / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / τ ^ 2) τ :=
        (hasDerivAt_id τ).inv hτ0.ne'
      have h1 := hinv.const_mul (-C)
      have h3 : (fun x : ℝ => -C * x⁻¹) = fun x : ℝ => -C / x := by
        funext x
        ring
      rw [h3] at h1
      have heq : -C * (-1 / τ ^ 2) = C / τ ^ 2 := by ring
      rw [heq] at h1
      exact h1
    have hCtau : IntervalIntegrable (fun τ : ℝ => C / τ ^ 2) volume T (2 * T) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      intro τ hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      exact (continuousAt_const.div (continuousAt_pow _ _)
        (by positivity)).continuousWithinAt
    rw [integral_eq_sub_of_hasDerivAt hftc2 hCtau]
    field_simp
    ring
  have herrI : |∫ τ in T..(2 * T),
      (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)|
      ≤ (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) := by
    have hCint2 : ∫ τ in T..(2 * T), C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C)
        = (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) := by
      rw [show (fun τ : ℝ => C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C))
          = fun τ : ℝ => (2 * ((L + m) / (2 * Real.pi)) + C) * (C / τ ^ 2)
        from funext fun τ => by ring]
      rw [intervalIntegral.integral_const_mul, hCint]
      ring
    calc |∫ τ in T..(2 * T),
          (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)|
        ≤ ∫ τ in T..(2 * T),
            |g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ τ in T..(2 * T), C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_mu2.sub hint_main2).abs hCtau2 ?_
          intro τ hτ
          exact herr_bound τ hτ
      _ = (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) := hCint2
  rw [hsplit, hmain2]
  set X : ℝ := T * ell1 T ^ 2 / (4 * Real.pi ^ 2) / L ^ 2 with hX
  have hX1 : T / (16 * Real.pi ^ 2) ≤ X := by
    rw [hX, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hell2, hT0.le, sq_nonneg L, mul_pos hT0 (mul_pos hπ hπ)]
  have hX0 : (0 : ℝ) < X := by
    rw [hX]
    positivity
  have htri : |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
      + (∫ τ in T..(2 * T),
          (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
      - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
          - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        + |∫ τ in T..(2 * T),
            (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)| := by
    have h1 := abs_add_le
      ((1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        - T * ell1 T ^ 2 / (4 * Real.pi ^ 2))
      (∫ τ in T..(2 * T),
        (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
    calc |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        + (∫ τ in T..(2 * T),
            (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
        - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        = |((1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
            - T * ell1 T ^ 2 / (4 * Real.pi ^ 2))
          + ∫ τ in T..(2 * T),
              (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)| := by
          congr 1
          ring
      _ ≤ _ := h1
  have hmain_dev : |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
      - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ 8 * (1 + 2 * m ^ 2) * X := by
    have h1 : (1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        - T * ell1 T ^ 2 / (4 * Real.pi ^ 2) = T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) := by
      ring
    rw [h1, abs_div, abs_mul, abs_of_pos hT0,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
    have habs1 : |1 - 2 * m ^ 2| ≤ 1 + 2 * m ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg m]
    calc T * |1 - 2 * m ^ 2| / (4 * Real.pi ^ 2)
        ≤ T * (1 + 2 * m ^ 2) / (4 * Real.pi ^ 2) := by gcongr
      _ = 4 * (1 + 2 * m ^ 2) * (T / (16 * Real.pi ^ 2)) := by ring
      _ ≤ 4 * (1 + 2 * m ^ 2) * X := by
          gcongr
      _ ≤ 8 * (1 + 2 * m ^ 2) * X := by nlinarith [hX0, sq_nonneg m]
  have herr_final : (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) ≤ 1 * X := by
    have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hb1 : 2 * ((L + m) / (2 * Real.pi)) ≤ L := by
      have h2a : (L + m) / (2 * Real.pi) ≤ (L + 1) / (2 * Real.pi) := by
        gcongr
      have h2b : (L + 1) / (2 * Real.pi) ≤ (L + 1) / 6 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
      have h3 : (L + 1) / 6 ≤ L / 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith
      linarith
    have hb2 : 2 * ((L + m) / (2 * Real.pi)) + C ≤ (1 + C) * L := by
      have h4 : C ≤ C * L := by nlinarith
      nlinarith
    have hb3 : (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) ≤ C₂ * L / T := by
      have h5 : (0 : ℝ) ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by positivity
      have h6 : (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C)
          ≤ (C / (2 * T)) * ((1 + C) * L) := by
        apply mul_le_mul_of_nonneg_left hb2 (by positivity)
      calc (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C)
          ≤ (C / (2 * T)) * ((1 + C) * L) := h6
        _ = (C * (1 + C)) * L / (2 * T) := by ring
        _ ≤ C₂ * L / T := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            have h7 : (0 : ℝ) ≤ C * (1 + C) := by nlinarith
            nlinarith [mul_nonneg (mul_nonneg h7 hL0.le) hT0.le, hL0.le, hT0.le]
    have hb4 : C₂ * L / T ≤ C₂ := by
      rw [div_le_iff₀ hT0]
      nlinarith
    have hb5 : C₂ ≤ T / (32 * Real.pi ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb6 : T / (32 * Real.pi ^ 2) ≤ T / (16 * Real.pi ^ 2) := by
      apply div_le_div_of_nonneg_left hT0.le (by positivity)
      nlinarith
    rw [one_mul]
    calc (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C)
        ≤ C₂ * L / T := hb3
      _ ≤ C₂ := hb4
      _ ≤ T / (32 * Real.pi ^ 2) := hb5
      _ ≤ T / (16 * Real.pi ^ 2) := hb6
      _ ≤ X := hX1
  calc |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
      + (∫ τ in T..(2 * T),
          (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
      - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
          - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        + |∫ τ in T..(2 * T),
            (g τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)| := htri
    _ ≤ 8 * (1 + 2 * m ^ 2) * X + 1 * X := by
        have := le_trans herrI herr_final
        linarith [hmain_dev]
    _ = (8 * (1 + 2 * m ^ 2) + 1) * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / L ^ 2 := by
        rw [hX]
        ring
end Generic
variable {κ q : ℕ}
lemma ell1q_eq (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) : ell1q q T = ell1 T + Real.log q := by
  unfold ell1q ell1 l
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (q : ℝ) * T / (2 * Real.pi) = q * (T / (2 * Real.pi)) by ring,
    Real.log_mul hq0.ne' (by positivity)]
  ring
theorem int_muq_uniform (C : ℝ) : ∀ (κ q : ℕ), 1 ≤ q → Continuous (muq κ q) →
    (∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) →
    ∀ T : ℝ, 1 ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T := by
  intro κ q hq hcont hst T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hT0 : 0 < T := by linarith
  set c₀ : ℝ := Real.log q / (2 * Real.pi) with hc₀
  set g : ℝ → ℝ := fun τ => muq κ q τ - c₀ with hg
  have hgcont : Continuous g := hcont.sub continuous_const
  have hgst : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ0 : 0 < |τ| := by linarith
    have e : g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
        = muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi)) := by
      rw [hg, hc₀]
      simp only
      rw [show (q : ℝ) * |τ| / (2 * Real.pi) = q * (|τ| / (2 * Real.pi)) by ring,
        Real.log_mul hq0.ne' (by positivity)]
      ring
    rw [e]
    exact hst τ hτ
  have hmain := int_g_explicit hgcont hgst hT
  have hgi : IntervalIntegrable g volume T (2 * T) := hgcont.intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ => c₀) volume T (2 * T) := _root_.intervalIntegrable_const
  have hsplit : (∫ τ in T..(2 * T), muq κ q τ) = (∫ τ in T..(2 * T), g τ) + c₀ * T := by
    have e1 : (∫ τ in T..(2 * T), muq κ q τ) = ∫ τ in T..(2 * T), (g τ + c₀) := by
      apply intervalIntegral.integral_congr
      intro τ _
      rw [hg]
      ring
    rw [e1, intervalIntegral.integral_add hgi hci, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit, ell1q_eq hq hT0]
  have e2 : (∫ τ in T..(2 * T), g τ) + c₀ * T - T * (ell1 T + Real.log q) / (2 * Real.pi)
      = (∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi) := by
    rw [hc₀]; ring
  rw [e2]
  exact hmain
set_option maxHeartbeats 800000 in
theorem int_muq_sq_uniform (C : ℝ) : ∀ (κ q : ℕ), 1 ≤ q → Continuous (muq κ q) →
    (∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) →
    ∀ T : ℝ, max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * (C * (1 + C) + 1)) ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ (8 * (1 + 2 * Real.log 2 ^ 2) + 1 + 4 * Real.pi * |C|)
          * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  intro κ q hq hcont hst T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set c₀ : ℝ := Real.log q / (2 * Real.pi) with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (by positivity)
  set g : ℝ → ℝ := fun τ => muq κ q τ - c₀ with hg
  have hgcont : Continuous g := hcont.sub continuous_const
  have hgst : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ0 : 0 < |τ| := by linarith
    have e : g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
        = muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi)) := by
      rw [hg, hc₀]
      simp only
      rw [show (q : ℝ) * |τ| / (2 * Real.pi) = q * (|τ| / (2 * Real.pi)) by ring,
        Real.log_mul hq0.ne' (by positivity)]
      ring
    rw [e]
    exact hst τ hτ
  have hC0 : 0 ≤ C := by
    have h := hst 1 (by norm_num)
    have := abs_nonneg (muq κ q 1 - 1 / (2 * Real.pi) * Real.log (q * |1| / (2 * Real.pi)))
    nlinarith
  have hTe4 : 2 * Real.pi * Real.exp 4 ≤ T := le_trans (le_max_left _ _) hT
  have hexp1 : (1 : ℝ) ≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ), Real.pi_gt_three]
  have hT1 : (1 : ℝ) ≤ T := by nlinarith [Real.pi_gt_three]
  have hl2 : (2 : ℝ) ≤ l T := by
    have h1 : Real.exp 4 ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := Real.log_le_log (Real.exp_pos 4) h1
    rw [Real.log_exp] at h2
    unfold l
    linarith
  have hm : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hell1 : (1 : ℝ) ≤ ell1 T := by unfold ell1; nlinarith
  have hellq : ell1q q T = ell1 T + Real.log q := ell1q_eq hq hT0
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hell_le : ell1 T ≤ ell1q q T := by rw [hellq]; linarith
  have hellq1 : (1 : ℝ) ≤ ell1q q T := le_trans hell1 hell_le
  have hellq_c₀ : 2 * Real.pi * c₀ ≤ ell1q q T := by
    rw [hellq, hc₀]; field_simp; linarith
  set X : ℝ := T * ell1 T ^ 2 / (4 * Real.pi ^ 2) with hX
  set Xq : ℝ := T * ell1q q T ^ 2 / (4 * Real.pi ^ 2) with hXq
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ Xq := by
    rw [hX, hXq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hT0.le
    nlinarith
  have hlpos : 0 < l T := by linarith
  have hl2' : 0 < l T ^ 2 := by positivity
  have hlT : l T ≤ T := by
    unfold l
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2 * Real.pi))
    have h2 : T / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  have hkey : 2 * c₀ * (C / T) ≤ (4 * Real.pi * C) * Xq / l T ^ 2 := by
    rw [hXq]
    rw [show 2 * c₀ * (C / T) = (2 * c₀ * C) / T by ring, div_le_div_iff₀ hT0 hl2']
    have e : (4 * Real.pi * C) * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) * T
        = (C / Real.pi) * (T ^ 2 * ell1q q T ^ 2) := by field_simp
    rw [e]
    have h1 : 2 * Real.pi * c₀ ≤ ell1q q T ^ 2 := by nlinarith [hellq_c₀, hellq1]
    have h2 : l T ^ 2 ≤ T ^ 2 := by nlinarith
    have h3 : 2 * c₀ * C * l T ^ 2 ≤ 2 * c₀ * C * T ^ 2 := by
      apply mul_le_mul_of_nonneg_left h2; positivity
    have h4 : 2 * c₀ * C * T ^ 2 = (C / Real.pi) * (T ^ 2 * (2 * Real.pi * c₀)) := by field_simp
    have h5 : (C / Real.pi) * (T ^ 2 * (2 * Real.pi * c₀)) ≤ (C / Real.pi) * (T ^ 2 * ell1q q T ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have E₁ := int_g_sq_explicit hgcont hgst hT
  have E₂ := int_g_explicit hgcont hgst hT1
  have hgi : IntervalIntegrable g volume T (2 * T) := hgcont.intervalIntegrable _ _
  have hg2i : IntervalIntegrable (fun τ => g τ ^ 2) volume T (2 * T) :=
    (hgcont.pow 2).intervalIntegrable _ _
  have hli : IntervalIntegrable (fun τ => (2 * c₀) * g τ) volume T (2 * T) := hgi.const_mul _
  have hci : IntervalIntegrable (fun _ : ℝ => c₀ ^ 2) volume T (2 * T) :=
    _root_.intervalIntegrable_const
  have hsplit : (∫ τ in T..(2 * T), muq κ q τ ^ 2)
      = (∫ τ in T..(2 * T), g τ ^ 2) + 2 * c₀ * (∫ τ in T..(2 * T), g τ) + c₀ ^ 2 * T := by
    have e1 : (∫ τ in T..(2 * T), muq κ q τ ^ 2)
        = ∫ τ in T..(2 * T), (g τ ^ 2 + ((2 * c₀) * g τ + c₀ ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro τ _
      rw [hg]
      ring
    rw [e1, intervalIntegral.integral_add hg2i (hli.add hci), intervalIntegral.integral_add hli hci,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have htarget : Xq = X + 2 * c₀ * (T * ell1 T / (2 * Real.pi)) + c₀ ^ 2 * T := by
    rw [hXq, hX, hellq, hc₀]; field_simp; ring
  rw [hsplit]
  have ediff : (∫ τ in T..(2 * T), g τ ^ 2) + 2 * c₀ * (∫ τ in T..(2 * T), g τ) + c₀ ^ 2 * T - Xq
      = ((∫ τ in T..(2 * T), g τ ^ 2) - X)
        + 2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)) := by
    rw [htarget]; ring
  rw [ediff]
  set K₁ : ℝ := 8 * (1 + 2 * Real.log 2 ^ 2) + 1 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have b1 : |(∫ τ in T..(2 * T), g τ ^ 2) - X| ≤ K₁ * Xq / l T ^ 2 := by
    calc |(∫ τ in T..(2 * T), g τ ^ 2) - X| ≤ K₁ * X / l T ^ 2 := E₁
      _ ≤ K₁ * Xq / l T ^ 2 := by
          apply div_le_div_of_nonneg_right _ hl2'.le
          exact mul_le_mul_of_nonneg_left hXle hK₁0
  have b2 : |2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi))|
      ≤ (4 * Real.pi * C) * Xq / l T ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * c₀)]
    calc 2 * c₀ * |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)|
        ≤ 2 * c₀ * (C / T) := mul_le_mul_of_nonneg_left E₂ (by positivity)
      _ ≤ (4 * Real.pi * C) * Xq / l T ^ 2 := hkey
  have hCabs : 4 * Real.pi * C ≤ 4 * Real.pi * |C| := by
    apply mul_le_mul_of_nonneg_left (le_abs_self C); positivity
  have hXq0 : 0 ≤ Xq / l T ^ 2 := by positivity
  calc |((∫ τ in T..(2 * T), g τ ^ 2) - X)
        + 2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi))|
      ≤ |(∫ τ in T..(2 * T), g τ ^ 2) - X|
        + |2 * c₀ * ((∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi))| := abs_add_le _ _
    _ ≤ K₁ * Xq / l T ^ 2 + (4 * Real.pi * C) * Xq / l T ^ 2 := add_le_add b1 b2
    _ = (K₁ + 4 * Real.pi * C) * (Xq / l T ^ 2) := by ring
    _ ≤ (K₁ + 4 * Real.pi * |C|) * (Xq / l T ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hXq0; linarith
    _ = (K₁ + 4 * Real.pi * |C|) * Xq / l T ^ 2 := by ring
theorem int_muq_of_stirling (hq : 1 ≤ q) (hcont : Continuous (muq κ q))
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T := by
  obtain ⟨C, hC⟩ := hst
  exact ⟨C, 1, fun T hT => int_muq_uniform C κ q hq hcont hC T hT⟩
theorem int_muq_sq_of_stirling (hq : 1 ≤ q) (hcont : Continuous (muq κ q))
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  obtain ⟨C, hC⟩ := hst
  exact ⟨_, _, fun T hT => int_muq_sq_uniform C κ q hq hcont hC T hT⟩
end IntMuChi
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.GammaFactsChiProof
section
noncomputable section
namespace Zeta23
namespace ThmE
namespace GammaChi
open Complex MeasureTheory intervalIntegral
variable {κ q : ℕ}
def absc (κ : ℕ) : ℝ := 1 / 4 + (κ : ℝ) / 2
theorem absc_pos (κ : ℕ) : 0 < absc κ := by unfold absc; positivity
theorem absc_lt_one (hκ : κ ≤ 1) : absc κ < 1 := by
  unfold absc
  have : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  linarith
theorem quarter_le_absc (κ : ℕ) : 1 / 4 ≤ absc κ := by
  unfold absc; have : (0:ℝ) ≤ (κ : ℝ) / 2 := by positivity
  linarith
theorem muq_eq (κ q : ℕ) (τ : ℝ) :
    muq κ q τ = (1 / (2 * Real.pi))
        * (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      + (1 / (2 * Real.pi)) * Real.log (q / Real.pi) := by
  unfold muq absc
  have e : (1 : ℂ) / 4 + (κ : ℂ) / 2 + Complex.I * τ / 2
      = (((1 / 4 + (κ : ℝ) / 2 : ℝ)) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]; ring
theorem arg_mem (hκ : κ ≤ 1) (t : ℝ) :
    ((absc κ : ℝ) : ℂ) + Complex.I * (t : ℂ) ∈ Complex.integerComplement :=
  MuFields.abscissa_mem (absc_pos κ) (absc_lt_one hκ) t
theorem muq_even (hκ : κ ≤ 1) (τ : ℝ) : muq κ q (-τ) = muq κ q τ := by
  rw [muq_eq, muq_eq]
  congr 2
  have hconj : ((absc κ : ℝ) : ℂ) + Complex.I * (((-τ) / 2 : ℝ) : ℂ)
      = starRingEnd ℂ (((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ)) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [hconj, Zeta23.WeilEF.digamma_conj (arg_mem hκ _), Complex.conj_re]
theorem muq_monotoneOn (hκ : κ ≤ 1) : MonotoneOn (muq κ q) (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  rw [muq_eq, muq_eq]
  have hmono := MuFields.re_digamma_mono (a := absc κ) (absc_pos κ) (absc_lt_one hκ)
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₁] : (0 : ℝ) ≤ t₁ / 2))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₂] : (0 : ℝ) ≤ t₂ / 2))
    (by linarith)
  have h2π : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left hmono h2π
  linarith
theorem muq_zero_le (hκ : κ ≤ 1) (τ : ℝ) : muq κ q 0 ≤ muq κ q τ := by
  rcases le_total 0 τ with h | h
  · exact muq_monotoneOn hκ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · rw [← muq_even hκ τ]
    exact muq_monotoneOn hκ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
theorem muq_stirling_const (hκ : κ ≤ 1) (hq : 1 ≤ q) (τ : ℝ) (hτ : 1 ≤ |τ|) :
    |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))|
      ≤ (20 / (2 * Real.pi)) / τ ^ 2 := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have ht : 1 / 2 ≤ |τ / 2| := by rw [abs_div, abs_two]; linarith
  have ha1 : absc κ ≤ 1 := (absc_lt_one hκ).le
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a := absc κ) (absc_pos κ) ha1 ht
  have hτ0 : 0 < |τ| := by linarith
  set D : ℝ := (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  have hlogs : Real.log (q * |τ| / (2 * Real.pi))
      = Real.log |τ / 2| + Real.log (q / Real.pi) := by
    rw [abs_div, abs_two, show (q : ℝ) * |τ| / (2 * Real.pi) = (|τ| / 2) * (q / Real.pi) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
  have key : muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * D := by
    rw [muq_eq, hlogs, hD]; ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |D| ≤ 1 / (2 * Real.pi) * (5 / (τ / 2) ^ 2) := by gcongr
    _ = 20 / (2 * Real.pi) / τ ^ 2 := by field_simp; ring
theorem muq_stirling (hκ : κ ≤ 1) (hq : 1 ≤ q) : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2 :=
  ⟨20 / (2 * Real.pi), muq_stirling_const hκ hq⟩
theorem neg_one_lt_muq_zero (hκ : κ ≤ 1) (hq : 1 ≤ q) : (-1 : ℝ) < muq κ q 0 := by
  rw [muq_eq, show ((0 : ℝ) / 2 : ℝ) = (0 : ℝ) by norm_num]
  have ha0 := absc_pos κ
  have ha1 := absc_lt_one hκ
  have ha4 := quarter_le_absc κ
  rw [MuFields.re_digamma_vertical ha0 ha1 0]
  have hS : (0 : ℝ) ≤ ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + absc κ) / (((n : ℝ) + 1 + absc κ) ^ 2 + (0 : ℝ) ^ 2)) := by
    refine tsum_nonneg fun n => ?_
    have hna : (0 : ℝ) < (n : ℝ) + 1 + absc κ := by positivity
    have h1 : ((n : ℝ) + 1 + absc κ) / (((n : ℝ) + 1 + absc κ) ^ 2 + (0 : ℝ) ^ 2)
        = 1 / ((n : ℝ) + 1 + absc κ) := by
      rw [show ((n : ℝ) + 1 + absc κ) ^ 2 + (0 : ℝ) ^ 2 = ((n : ℝ) + 1 + absc κ) * ((n : ℝ) + 1 + absc κ) by ring,
        div_mul_eq_div_div, div_self hna.ne']
    rw [h1]
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1 + absc κ) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le h2 (by linarith)
    linarith
  have hinv : absc κ / (absc κ ^ 2 + (0:ℝ) ^ 2) ≤ 4 := by
    rw [show absc κ ^ 2 + (0:ℝ) ^ 2 = absc κ * absc κ by ring, div_mul_eq_div_div, div_self ha0.ne']
    rw [div_le_iff₀ ha0]; linarith
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  have hlogπ : Real.log Real.pi < 1.4 := by
    have h1 : Real.log Real.pi < Real.log 4 := Real.log_lt_log Real.pi_pos hπ4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have h3 := Real.log_two_lt_d9
    nlinarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have hlogq : -Real.log Real.pi ≤ Real.log (q / Real.pi) := by
    rw [Real.log_div hq0.ne' Real.pi_pos.ne']
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    linarith
  set S := ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + absc κ) / (((n : ℝ) + 1 + absc κ) ^ 2 + (0 : ℝ) ^ 2))
  have h2π : 0 < 2 * Real.pi := by positivity
  have hsum : -6.07 ≤ -Real.eulerMascheroniConstant - absc κ / (absc κ ^ 2 + (0:ℝ) ^ 2) + S
      + Real.log (q / Real.pi) := by linarith
  have : -1 < (1 / (2 * Real.pi)) * (-6.07) := by
    have h607 : (1 / (2 * Real.pi)) * 6.07 < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one h2π]; nlinarith
    linarith
  calc (-1 : ℝ) < (1 / (2 * Real.pi)) * (-6.07) := this
    _ ≤ (1 / (2 * Real.pi)) * (-Real.eulerMascheroniConstant - absc κ / (absc κ ^ 2 + (0:ℝ) ^ 2) + S)
        + (1 / (2 * Real.pi)) * Real.log (q / Real.pi) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
private lemma gamma_ne_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
theorem analyticAt_digamma' {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.digamma z := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamD : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw =>
    (Complex.differentiableAt_Gamma w (gamma_ne_neg_nat hw)).differentiableWithinAt
  have hGamA := hGamD.analyticOnNhd hU
  have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := (hGamA z hz).deriv
  have h2 : AnalyticAt ℂ Complex.Gamma z := hGamA z hz
  have h3 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (gamma_ne_neg_nat hz)
  have h4 := h1.div h2 h3
  exact h4.congr (by
    filter_upwards with w
    rw [Complex.digamma_def, logDeriv_apply]
    rfl)
theorem muq_smooth (κ q : ℕ) : ContDiff ℝ ⊤ (muq κ q) := by
  have hfun : muq κ q = fun τ : ℝ => (1 / (2 * Real.pi))
        * (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2)).re
      + (1 / (2 * Real.pi)) * Real.log (q / Real.pi) := by
    funext τ; rw [muq_eq]; congr 3; push_cast; ring
  rw [hfun]
  have hc : ContDiff ℝ ⊤ (fun τ : ℝ => (((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2 : ℂ)) := by
    have h1 : ContDiff ℝ ⊤ (fun τ : ℝ => (τ : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ⊤ (fun τ : ℝ => Complex.I * (τ : ℂ)) := contDiff_const.mul h1
    have h3 : ContDiff ℝ ⊤ (fun τ : ℝ => Complex.I * (τ : ℂ) / 2) := by
      simpa [div_eq_mul_inv] using h2.mul contDiff_const
    exact contDiff_const.add h3
  refine contDiff_iff_contDiffAt.mpr fun τ => ?_
  have hz : (0 : ℝ) < ((((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2 : ℂ)).re := by
    simp; exact absc_pos κ
  have h4' : AnalyticAt ℝ Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2) :=
    AnalyticAt.restrictScalars (analyticAt_digamma' hz)
  have h4 : ContDiffAt ℝ ⊤ Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2) :=
    h4'.contDiffAt
  have h5 : ContDiffAt ℝ ⊤
      (fun τ : ℝ => Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2)) τ :=
    h4.comp τ hc.contDiffAt
  have h6 : ContDiffAt ℝ ⊤
      (fun τ : ℝ => (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * (τ : ℂ) / 2)).re) τ :=
    (Complex.reCLM.contDiff.contDiffAt).comp τ h5
  have h7 := (contDiffAt_const (c := (1 / (2 * Real.pi) : ℝ))).mul h6
  exact h7.add contDiffAt_const
theorem muq_deriv_bound_const (hκ : κ ≤ 1) (τ : ℝ) (hτ : 1 ≤ |τ|) :
    |deriv (muq κ q) τ| ≤ (24 / Real.pi) / |τ| := by
  have hτ0 : (0 : ℝ) < |τ| := by linarith
  set zA : ℂ := ((absc κ : ℝ) : ℂ) + (Complex.I / 2) * (τ : ℂ) with hzA
  have hzA_eq : zA = ((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by
    rw [hzA]
    push_cast
    ring
  have hmem : zA ∈ Complex.integerComplement := by
    rw [hzA_eq]
    exact arg_mem hκ (τ / 2)
  have hψd : DifferentiableAt ℂ Complex.digamma zA :=
    Zeta23.Stirling.differentiableAt_digamma hmem
  have hginner : HasDerivAt (fun x : ℝ => ((absc κ : ℝ) : ℂ) + (Complex.I / 2) * (x : ℂ))
      (Complex.I / 2) τ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.const_mul (Complex.I / 2)).const_add (((absc κ : ℝ) : ℂ))
    simpa using h2
  have hcompd : HasDerivAt
      (fun x : ℝ => Complex.digamma (((absc κ : ℝ) : ℂ) + (Complex.I / 2) * (x : ℂ)))
      ((Complex.I / 2) • deriv Complex.digamma zA) τ := by
    have h3 := HasDerivAt.scomp τ hψd.hasDerivAt hginner
    exact h3
  have hre : HasDerivAt
      (fun x : ℝ => (Complex.digamma (((absc κ : ℝ) : ℂ) + (Complex.I / 2) * (x : ℂ))).re)
      (((Complex.I / 2) • deriv Complex.digamma zA).re) τ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcompd)
  have hmuD : HasDerivAt (muq κ q)
      (1 / (2 * Real.pi) * (((Complex.I / 2) • deriv Complex.digamma zA).re)) τ := by
    have h4 := (hre.const_mul (1 / (2 * Real.pi))).add_const ((1 / (2 * Real.pi)) * Real.log (q / Real.pi))
    have h5 : muq κ q = fun x : ℝ =>
        1 / (2 * Real.pi) * (Complex.digamma (((absc κ : ℝ) : ℂ) + (Complex.I / 2) * (x : ℂ))).re
          + (1 / (2 * Real.pi)) * Real.log (q / Real.pi) := by
      funext x
      rw [muq_eq]
      congr 3
      push_cast; ring
    rw [h5]
    exact h4
  rw [hmuD.deriv]
  have htri := Zeta23.Stirling.hasSum_trigamma hmem
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖
      = (((absc κ : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
    intro n
    have hre2 : (zA + n).re = (absc κ : ℝ) + n := by
      rw [hzA_eq]
      simp
    have him2 : (zA + n).im = τ / 2 := by
      rw [hzA_eq]
      simp
    rw [norm_div, norm_one, norm_pow, one_div]
    congr 1
    rw [show ‖zA + (n : ℂ)‖ ^ 2 = Complex.normSq (zA + n) from Complex.sq_norm _,
      Complex.normSq_apply, hre2, him2]
    ring
  have hcmp : ∀ n : ℕ, (((absc κ : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹
      ≤ (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
    intro n
    have ha := quarter_le_absc κ
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsummable_a : Summable (fun n : ℕ => (((absc κ : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hcmp (MuFields.summable_quarter_line (τ / 2))
  have hsummable_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (zA + n) ^ 2‖) := by
    refine hsummable_a.congr fun n => ?_
    exact (hnorm_term n).symm
  have hψ'bound : ‖deriv Complex.digamma zA‖ ≤ 24 / |τ| := by
    have h6 : deriv Complex.digamma zA = ∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2 := htri.tsum_eq.symm
    rw [h6]
    calc ‖∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2‖ ≤ ∑' n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖ :=
          norm_tsum_le_tsum_norm hsummable_norm
      _ = ∑' n : ℕ, (((absc κ : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
          congr 1
          funext n
          exact hnorm_term n
      _ ≤ ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ :=
          Summable.tsum_le_tsum hcmp hsummable_a (MuFields.summable_quarter_line (τ / 2))
      _ ≤ 12 / |τ / 2| := MuFields.trigamma_tail_le (by
          rw [abs_div]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          linarith)
      _ = 24 / |τ| := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          field_simp
          norm_num
  have hval : |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ ‖deriv Complex.digamma zA‖ / 2 := by
    calc |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
        ≤ ‖(Complex.I / 2) • deriv Complex.digamma zA‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.I / 2‖ * ‖deriv Complex.digamma zA‖ := norm_smul _ _
      _ = ‖deriv Complex.digamma zA‖ / 2 := by
          rw [norm_div, Complex.norm_I]
          rw [show ‖(2 : ℂ)‖ = 2 from by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by norm_num)]]
          ring
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ 1 / (2 * Real.pi) * (‖deriv Complex.digamma zA‖ / 2) := by
        gcongr
    _ ≤ 1 / (2 * Real.pi) * ((24 / |τ|) / 2) := by
        gcongr
    _ ≤ (24 / Real.pi) / |τ| := by
        rw [div_div, div_mul_eq_mul_div, one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        ring_nf
        have e1 : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ.ne'
        have e2 : |τ| * |τ|⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
        nlinarith [e1, e2]
theorem muq_deriv_bound (hκ : κ ≤ 1) : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv (muq κ q) τ| ≤ C / |τ| :=
  ⟨24 / Real.pi, muq_deriv_bound_const hκ⟩
theorem gammaFactsChi_of_int (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (hint : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T)
    (hint2 : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2) :
    GammaFactsChi κ q :=
  ⟨muq_even hκ, muq_smooth κ q, muq_monotoneOn hκ, muq_zero_le hκ, neg_one_lt_muq_zero hκ hq,
    muq_stirling hκ hq, muq_deriv_bound hκ, hint, hint2⟩
theorem gammaFactsChi (hκ : κ ≤ 1) (hq : 1 ≤ q) : GammaFactsChi κ q :=
  gammaFactsChi_of_int hκ hq
    (IntMuChi.int_muq_of_stirling hq (muq_smooth κ q).continuous (muq_stirling hκ hq))
    (IntMuChi.int_muq_sq_of_stirling hq (muq_smooth κ q).continuous (muq_stirling hκ hq))
end GammaChi
end ThmE
end Zeta23
end
end

-- Zeta23.Coeff
section
namespace Zeta23.ThmE
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
omit [NeZero q] in
lemma coeffUnimodular_of_primitive (_hq : 1 < q) (_hprim : χ.IsPrimitive) :
    CoeffUnimodular q (coeff χ) where
  norm_le := fun n => χ.norm_le_one _
  vanish := fun n hn => by
    have : ¬ IsUnit ((n : ZMod q)) := by
      rwa [ZMod.isUnit_iff_coprime]
    exact χ.map_nonunit this
  norm_eq := fun n _ hn => by
    have hu : IsUnit ((n : ZMod q)) := by
      rwa [ZMod.isUnit_iff_coprime]
    simpa [coeff] using χ.unit_norm_eq_one hu.unit
omit [NeZero q] in
lemma parity_le_one : parity χ ≤ 1 := by
  unfold parity
  split <;> omega
end Zeta23.ThmE
end

-- Own.c3
section
noncomputable section
open Filter Real ZetaZeros Zeta23 Zeta23.ThmD Zeta23.PrimeSide Zeta23.PaperParams
open Zeta23.ThmE
set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro q _ χ hχ f hq0 band hb0 hb1
  let P := paramsOf stdProfile band
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile hb0 hb1.le
  have hLoc : LocalHypsCoreDEventually P := localHypsCoreD_eventually hP
  have hq := NeZero.pos q
  have hcheb := Cheb.chebyshevMertens
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  let κ := parity χ
  let c := coeff χ
  have hcu : CoeffUnimodular q c := coeffUnimodular_of_primitive hq0 hχ
  have hc := hcu.toCoeffOK
  have hΓq : GammaFactsChi κ q := GammaChi.gammaFactsChi parity_le_one hq
  set cϱD := cDT P.ϱ P.lam with hcD
  have hreg : ∀ᶠ T in atTop, 0 ≤ T ∧ 0 ≤ l T ∧ 0 ≤ Real.log (l T) ∧ 0 ≤ P.L T ∧ 0 ≤ P.X T := by
    filter_upwards [eventually_ge_atTop 1, eventually_l_ge 1, eventually_log_l_ge 1,
      eventually_L_ge P hP.lam_pos 1, eventually_one_le_X P hP.lam_pos] with T h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨T₀, hT₀⟩ := id hLoc
  have e_mumu := ThmD.evBound_of_eventuallyAtCoreD hLoc
    (prop_mumu_chi (cϱ := cϱD) (lam := P.lam) hΓq hc hq hlam) (by
    filter_upwards [hreg, eventually_L_ge P hP.lam_pos 1] with T ⟨hT, hl, hlog, hL, hX⟩ hL1
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hL1))
  have e_muP := ThmD.evBound_of_eventuallyAtCoreD hLoc
    (prop_cross_muP_chi_proved (cϱ := cϱD) (lam := P.lam) hΓq hcheb hc hq hlam) (by
    filter_upwards [hreg] with T ⟨hT, hl, hlog, hL, hX⟩
    exact mul_nonneg hl (Real.sqrt_nonneg _))
  refine ⟨?muints2,?Msplit,e_mumu,e_muP⟩
  case muints2 =>
    obtain ⟨C, T₁, hC⟩ := hΓq.int_mu_sq
    refine ⟨max C 1, by positivity, max T₁ 0, fun T hT =>
      (hC T ((le_max_left _ _).trans hT)).trans ?_⟩
    have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
    exact div_nonneg (div_nonneg (mul_nonneg hT0 (sq_nonneg _)) (by positivity)) (sq_nonneg _)
  case Msplit =>
    obtain ⟨T₁, hT₁⟩ := eq_Msplit_chi (κ := κ) (q := q) (c := c) (cϱ := cϱD) (lam := P.lam)
      hΓq hc hlam
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop T₁] with T h0 h1
    exact hT₁ (P.toSetting T) (P.localFunD T) rfl h1 (hT₀ T h0)
end
end

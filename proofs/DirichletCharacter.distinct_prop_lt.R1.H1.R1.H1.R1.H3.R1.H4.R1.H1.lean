import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
根据 Zeta23 v1.0 中的尾项估计证明矩阵截断的误差界。将误差用任意正数控制。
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
Zeta23Bridge — Ainta's seven-point simple-zero bound, assembled in Lean 4
Copyright (c) 2026 Zeta Lab (Thomas Lince)

This package is released under the MIT License, the licence of the repository
that contains it; see LICENSE at the repository root.

This package depends on, but does not include, anthropics/zeta-23-lean
('Zeta23'), Copyright 2026 Anthropic, PBC, licensed under the Apache License,
Version 2.0, fetched by the build tool from its public repository at the
revision pinned in lake-manifest.json
(3635e74826a4c1fcece7d1cd2b6fa75e43a00510). Every counting function, analytic
input, window calculus and linear-algebra fact this development consumes comes
from there by import; none of it is copied into this repository.

One file adapts code from that dependency rather than merely importing it:

  Zeta23Ext/Bridge/Helpers_S8.lean
    transcribes Zeta23.Assembly.seamA_mult2 (Zeta23/Assembly/SeamMult.lean) and
    Zeta23.ThmD.thmD_mult2_abstract (Zeta23/ThmD/Mult.lean), Copyright (c) 2026
    Anthropic, PBC, Apache License, Version 2.0, carrying one extra nonnegative
    real through every inequality. The proof bodies are theirs and remain under
    their licence; the changes, marked `-- [S8]`, are this laboratory's. The
    file carries the same notice in its header.

This package also depends on, but does not include, Lean 4
(https://github.com/leanprover/lean4) and mathlib4 with its standard dependency
set, at the revisions pinned in lake-manifest.json.
MIT License

Copyright (c) 2026 Thomas Lince

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Zeta23.Defs
section
open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))
def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))
def D0 (T : ℝ) : ℝ := Real.sqrt T
def Iwin (T : ℝ) : Set ℝ := Icc T (2 * T)
def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re
def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)
def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ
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
def fk (k : ℤ) (u : ℝ) : ℂ := (P.phi T u : ℂ) * Complex.exp (-(Complex.I * P.tau T k * u))
def tilde {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.L T)⁻¹ : ℂ) • M
def hat {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.a T * P.L T ^ 2)⁻¹ : ℂ) • M
end Params
namespace ZeroConfig
def Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ) (k l : ℤ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * P.phiHat T (gammaOf ρ - P.tau T k) * P.phiHat T (gammaOf ρ - P.tau T l)
def Gz (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑' ρ : Z.carrier, Z.Gsummand P T k l ρ
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)
def Az (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ
def Ez (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  Z.Gz P T - Z.Az P T
def S1 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ Z.simple
def S2 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ {ρ | 2 ≤ Z.mult ρ}
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}
def s1 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S1 T).ncard
def s2 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S2 T).ncard
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2
def NIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N (T - D0 T) (2 * T + D0 T)
end ZeroConfig
end Zeta23
end
end

-- Zeta23.Poisson.PaperFT
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
theorem paperFT_def (f : ℝ → ℂ) (z : ℂ) : paperFT f z = ∫ u : ℝ, f u * cexp (I * z * u) := rfl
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
end Psi
end Taper
end Zeta23
end

-- Zeta23.Taper.Fourier
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform ComplexConjugate
namespace Zeta23
theorem integral_conj_C (f : ℝ → ℂ) : ∫ x, conj (f x) = conj (∫ x, f x) := integral_conj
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
end Generic
section PhigA
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem phiHat_conj (z : ℂ) : phiHat ϱ L w (starRingEnd ℂ z) = starRingEnd ℂ (phiHat ϱ L w z) := by
  unfold phiHat
  rw [conj_paperFT_ofReal, paperFT_neg_of_even phi_even]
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
theorem phiHat_conj (z : ℂ) : P.phiHat T (starRingEnd ℂ z) = starRingEnd ℂ (P.phiHat T z) :=
  Taper.phiHat_conj z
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

-- Zeta23.Hypotheses
section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
def ExplicitFormulaPaper (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)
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
end MformLemmas
section SupBound
variable {Φ : ℝ → ℝ} {T : ℝ}
end SupBound
section Regime
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma LocalHyps.eight_le_L (hF : LocalHyps cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]
lemma LocalHyps.L_pos (hF : LocalHyps cϱ p F) : 0 < p.L := by linarith [hF.eight_le_L]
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
lemma LocalHypsCore.eight_le_L (hF : LocalHypsCore cϱ p F) : 8 ≤ p.L := by
  linarith [hF.one_le_w, hF.w_le]
lemma LocalHypsCore.L_pos (hF : LocalHypsCore cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]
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
end Regime
section TraceLemmas
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
end TraceLemmas
section TraceAnalytic
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma Setting.d_le (p : Setting) (h : 0 ≤ p.L * p.T) : (p.d : ℝ) ≤ p.L * p.T / (2 * π) :=
  Nat.floor_le (by positivity)
lemma Setting.tau_natCast (p : Setting) (k : ℕ) : p.tau k = p.T + k * p.h := by
  simp [Setting.tau]
lemma Setting.tau_mem (p : Setting) (hL : 0 < p.L) (hT : 0 ≤ p.T) {k : ℕ} (hk : k ∈ Finset.range p.d) :
    p.T ≤ p.tau k ∧ p.tau k ≤ 2 * p.T := by
  rw [Setting.tau_natCast]
  have hh : 0 < p.h := by simp only [Setting.h]; positivity
  have hk' : (k : ℝ) + 1 ≤ p.d := by exact_mod_cast Finset.mem_range.1 hk
  have hd : (p.d : ℝ) * p.h ≤ p.T := by
    have := p.d_le (by positivity)
    simp only [Setting.h]
    rw [le_div_iff₀ (by positivity)] at this
    calc (p.d : ℝ) * (2 * π / p.L) = (p.d * (2 * π)) / p.L := by ring
      _ ≤ (p.L * p.T) / p.L := by gcongr
      _ = p.T := by field_simp
  constructor
  · nlinarith
  · nlinarith
end TraceAnalytic
end PrimeSide
end Zeta23
end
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
section NuBound
end NuBound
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
lemma integrable_pow {n : ℕ} (hn : 0 < n) : Integrable (fun u => v u ^ n) :=
  (hW.continuous.pow n).integrable_of_hasCompactSupport
    (hW.hasCompactSupport.comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))
lemma vC_contDiff : ContDiff ℝ 2 (fun u => (v u : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp hW.contDiff
  simpa [Function.comp_def] using this
lemma vC_supp : ∀ u, (v u : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  by_contra h
  exact hu (by rw [hW.support u (le_of_lt (not_le.mp h)), ofReal_zero])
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
lemma norm_vHat_mul_sq_le (z : ℂ) :
    ‖vHat v z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (L / 2)) * ∫ u, |deriv (deriv v) u| := by
  have h := norm_paperFT_mul_sq_le hW.vC_contDiff hW.vC_supp z
  have hd1 : Differentiable ℝ v := hW.contDiff.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv v) := (hW.contDiff.deriv' (n := 1)).differentiable (by norm_num)
  rw [Taper.deriv_ofReal_comp hd1, Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h
end Bounds
section Fourier
variable (hW : AdmWindow v L w c)
include hW
end Fourier
section Poisson
variable (hW : AdmWindow v L w c)
include hW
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
end PsiC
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
theorem theta_nonneg {lam : ℝ} (h : 0 ≤ lam) : 0 ≤ theta lam := by
  unfold theta; positivity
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

-- Zeta23.PrimeSideB.Concrete
section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
def localFun : PrimeSide.LocalFun := ⟨P.phiHatR T, P.PhiR T, P.Aphi T, P.g T, P.a T, P.b T⟩
end Params
namespace PrimeSide
variable (P : Params) (T : ℝ)
variable {P}
end PrimeSide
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
variable {P}
theorem atD_phi (hw : P.w ≠ 0) : (P.atD T).phi T = P.phiD T := by
  funext u
  show P.phiD T (P.L T / 2 - P.w * ((P.lam * l T / 2 - |u|) / P.w)) = P.phiD T u
  have e : P.L T / 2 - P.w * ((P.lam * l T / 2 - |u|) / P.w) = |u| := by
    simp only [Params.L]; field_simp; ring
  rw [e]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu]
    exact ThmD.phiD_even u
theorem atD_phi_valid (hP : P.Valid) : (P.atD T).phi T = P.phiD T :=
  atD_phi T (by linarith [hP.one_le_w])
theorem localFun_eq_admWindow (Q : Params) (T : ℝ) :
    Q.localFun T = AdmWindow.localFun (Q.phi T) (Q.L T) := rfl
theorem atD_localFun (hP : P.Valid) : (P.atD T).localFun T = P.localFunD T := by
  rw [localFun_eq_admWindow, atD_phi_valid T hP]
  rfl
theorem atD_a (hP : P.Valid) : (P.atD T).a T = (P.localFunD T).a := by
  rw [← atD_localFun T hP]; rfl
end Params
end Zeta23
end
end

-- Zeta23.LinAlg.PosIndex
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
def rtrace (A : Matrix n n 𝕜) : ℝ := RCLike.re A.trace
def frobSq (A : Matrix n n 𝕜) : ℝ := RCLike.re (Aᴴ * A).trace
lemma rtrace_eq_sum_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    rtrace A = ∑ i, hA.eigenvalues i := by
  unfold rtrace
  rw [hA.trace_eq_sum_eigenvalues]
  simp
section Reindex
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
end Reindex
open Unitary in
lemma frobSq_hermitian_eq_sum_sq_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    frobSq A = ∑ i, (hA.eigenvalues i) ^ 2 := by
  unfold frobSq
  rw [hA.eq]
  conv_lhs => rw [hA.spectral_theorem, ← map_mul, conjStarAlgAut_apply,
    trace_mul_cycle, coe_star_mul_self, one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp [sq]
end RHLinalg
end
end

-- Zeta23.LinAlg.HermitianPosPart
section
noncomputable section
open Matrix Finset Unitary
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
def specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
    (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)))
lemma hermForm_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (specMap hA f *ᵥ x))
      = ∑ i, f (hA.eigenvalues i) *
          ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2 := by
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  unfold specMap
  rw [conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) U, hsc, ← hc_def,
    show star c ⬝ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)) *ᵥ c)
      = ∑ i, (f (hA.eigenvalues i) : 𝕜) * (starRingEnd 𝕜 (c i) * c i) by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      exact sum_congr rfl fun i _ => by ring]
  simp only [RCLike.conj_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((f (hA.eigenvalues i) : 𝕜) * (‖c i‖ : 𝕜) ^ 2 : 𝕜)
      = ((f (hA.eigenvalues i) * ‖c i‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring,
    RCLike.ofReal_re]
section PosNegPart
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
end PosNegPart
end RHLinalg
end
end

-- Zeta23.LinAlg.Sylvester
section
noncomputable section
open Matrix Finset Submodule
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
def hermForm (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ (A *ᵥ x))
lemma hermForm_one (x : n → 𝕜) :
    hermForm (1 : Matrix n n 𝕜) x = ∑ i, ‖x i‖ ^ 2 := by
  unfold hermForm
  simp only [one_mulVec, dotProduct, Pi.star_apply, RCLike.star_def, map_sum,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
lemma sum_normSq_unitary_mulVec {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n → 𝕜) :
    ∑ i, ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2
      = ∑ i, ‖x i‖ ^ 2 := by
  have h := hermForm_specMap hA 1 x
  simp only [Pi.one_apply, one_mul] at h
  rw [← h, ← hermForm_one x]
  unfold hermForm
  rw [show specMap hA 1 = (1 : Matrix n n 𝕜) by unfold specMap; simp]
end RHLinalg
end
end

-- Zeta23.LinAlg.RankTrace
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
section Elementary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Elementary
omit [DecidableEq n] in
lemma rtrace_sub (A B : Matrix n n 𝕜) : rtrace (A - B) = rtrace A - rtrace B := by
  simp [rtrace, trace_sub, map_sub]
end RHLinalg
end
end

-- Zeta23.Assembly.Inputs
section
noncomputable section
open Matrix RHLinalg
open scoped ComplexOrder
namespace Zeta23
namespace Assembly
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
def NII : ℕ := Z.N (T - D0 T) T + Z.N (2 * T) (2 * T + D0 T)
structure TailInputs (θ₀ : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ₀
  tilde : ∃ hEt : (P.tilde T (Z.Ez P T)).IsHermitian, ∀ i, |hEt.eigenvalues i| ≤ θ₀
  hat : ∃ B : ℝ, 0 ≤ B ∧ |rtrace (P.hat T (Z.Ez P T))| ≤ B ∧
      frobSq (P.hat T (Z.Ez P T)) ≤ B ^ 2 ∧ B ≤ θ₀ / (P.a T * P.L T)
end Assembly
end Zeta23
end
end

-- Zeta23.Hypotheses.GzGp
section
open scoped ComplexConjugate
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
namespace GzGp
variable (P : Params) (T : ℝ)
lemma integral_comp_neg_real (g : ℝ → ℂ) : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
  have h := Measure.integral_comp_mul_left g (-1)
  simp only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  exact h
lemma phi_neg (u : ℝ) : P.phi T (-u) = P.phi T u := by simp [Params.phi, abs_neg]
lemma paperFT_fk (k : ℤ) (z : ℂ) : paperFT (P.fk T k) z = P.phiHat T (z - P.tau T k) := by
  unfold paperFT Params.phiHat Params.fk paperFT
  congr 1
  ext u
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring
lemma phiHat_conj (z : ℂ) : P.phiHat T (conj z) = conj (P.phiHat T z) := by
  show (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = conj (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * z * (u : ℂ)))
  calc (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = ∫ u : ℝ, (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ)))) (-u) := by
        congr 1
        ext u
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
          phi_neg, Complex.ofReal_neg, map_neg]
        congr 2
        ring
    _ = ∫ v : ℝ, conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) :=
        integral_comp_neg_real (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))))
    _ = conj (∫ v : ℝ, (P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) := integral_conj
lemma fk_contDiff (hφC2 : ContDiff ℝ 2 (fun u => (P.phi T u : ℂ))) (k : ℤ) :
    ContDiff ℝ 2 (P.fk T k) := by
  unfold Params.fk
  apply hφC2.mul
  apply Complex.contDiff_exp.comp
  apply ContDiff.neg
  apply ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff
lemma fk_tsupport (hφsupp : tsupport (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2)) (k : ℤ) :
    tsupport (P.fk T k) ⊆ Icc (-(P.L T / 2)) (P.L T / 2) := by
  refine (tsupport_mul_subset_left).trans (subset_trans (le_of_eq ?_) hφsupp)
  show tsupport (Complex.ofReal ∘ P.phi T) = tsupport (P.phi T)
  simp only [tsupport, Function.support_comp_eq Complex.ofReal (by simp) (P.phi T)]
end GzGp
theorem ZeroConfig.summable_Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ)
    (hEF : ExplicitFormulaPaper Z) (hL : 0 < P.L T)
    (hφC2 : ContDiff ℝ 2 (fun u => (P.phi T u : ℂ)))
    (hφsupp : tsupport (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2)) (k l : Fin (P.d T)) :
    Summable (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) := by
  obtain ⟨hS, -, -⟩ := hEF (P.L T) hL (P.fk T k) (P.fk T l) (GzGp.fk_contDiff P T hφC2 k)
    (GzGp.fk_contDiff P T hφC2 l) (GzGp.fk_tsupport P T hφsupp k) (GzGp.fk_tsupport P T hφsupp l)
  refine hS.congr fun ρ => ?_
  unfold ZeroConfig.Gsummand ZeroConfig.Wsummand
  rw [GzGp.paperFT_fk, GzGp.paperFT_fk, ← Complex.conj_ofReal (P.tau T l), ← map_sub,
    GzGp.phiHat_conj, Complex.conj_conj, Complex.conj_ofReal]
end Zeta23
end
end

-- Zeta23.ZeroSide
section
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
namespace Zeta23.ZeroSide
section Generic
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end Generic
section Block
variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
structure ZeroBlockData (ι d : Type*) where
  m : ι → ℕ
  one_le_m : ∀ z, 1 ≤ m z
  v : ι → d → ℂ
  σ : ι → ι
  σ_invol : Function.Involutive σ
  m_σ : ∀ z, m (σ z) = m z
  v_σ : ∀ z, v (σ z) = star (v z)
namespace ZeroBlockData
variable (D : ZeroBlockData ι d)
def onLine : Finset ι := {z | D.σ z = z}
structure PairReps where
  R : Finset ι
  off : ∀ z ∈ R, D.σ z ≠ z
  σ_not_mem : ∀ z ∈ R, D.σ z ∉ R
  cover : ∀ z, D.σ z ≠ z → z ∈ R ∨ D.σ z ∈ R
variable {D}
def PairReps.p (P : D.PairReps) : ℕ := #P.R
variable (D) (P : D.PairReps)
omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
lemma isHermitian_real_smul {A : Matrix d d ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian :=
  hA.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
end ZeroBlockData
end Block
section Inst
open Zeta23 Classical
variable (Z : ZeroConfig) (T : ℝ)
lemma ZIprime_finite : (Z.ZIprime T).Finite := Z.finite_window _ _
def ZI : Finset ℂ := (ZIprime_finite Z T).toFinset
lemma mem_ZI {ρ : ℂ} : ρ ∈ ZI Z T ↔ ρ ∈ Z.ZIprime T := Set.Finite.mem_toFinset _
lemma mem_ZIprime_iff {ρ : ℂ} :
    ρ ∈ Z.ZIprime T ↔ ρ ∈ Z.carrier ∧ T - D0 T < ρ.im ∧ ρ.im ≤ 2 * T + D0 T := by
  simp [ZeroConfig.ZIprime, ZeroConfig.window]
omit Z T in
lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by simp [reflect]
omit Z T in
lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]
omit Z T in
lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = starRingEnd ℂ (gammaOf ρ) := by
  simp only [gammaOf, reflect, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_I]
  field_simp
  ring
lemma reflect_mem_ZI {ρ : ℂ} (h : ρ ∈ ZI Z T) : reflect ρ ∈ ZI Z T := by
  rw [mem_ZI, mem_ZIprime_iff] at h ⊢
  exact ⟨Z.reflect_mem ρ h.1, by rw [reflect_im]; exact h.2⟩
section mk
variable {d : Type*} [Fintype d] [DecidableEq d] (v : ZI Z T → d → ℂ)
    (hv : ∀ z : ZI Z T, v ⟨reflect z, reflect_mem_ZI Z T z.2⟩ = star (v z))
end mk
variable (P : Params)
variable {Z T P}
variable (Z T P)
end Inst
section Package
open Zeta23
end Package
end Zeta23.ZeroSide
end
end

-- Zeta23.Tail.Basic
section
noncomputable section
namespace Zeta23
namespace Tail
def distI (T γ : ℝ) : ℝ := max 0 (max (T - γ) (γ - 2 * T))
lemma distI_of_le {T γ : ℝ} (hT : 0 ≤ T) (h : γ ≤ T) : distI T γ = T - γ := by
  unfold distI
  have h1 : max (T - γ) (γ - 2 * T) = T - γ := max_eq_left (by linarith)
  rw [h1, max_eq_right (by linarith)]
lemma distI_of_ge {T γ : ℝ} (hT : 0 ≤ T) (h : 2 * T ≤ γ) : distI T γ = γ - 2 * T := by
  unfold distI
  have h1 : max (T - γ) (γ - 2 * T) = γ - 2 * T := max_eq_right (by linarith)
  rw [h1, max_eq_right (by linarith)]
def InTail (T γ : ℝ) : Prop := γ ≤ T - Real.sqrt T ∨ 2 * T + Real.sqrt T < γ
lemma sqrt_le_distI_of_InTail {T γ : ℝ} (hT : 0 ≤ T) (h : InTail T γ) :
    Real.sqrt T ≤ distI T γ := by
  have hs := Real.sqrt_nonneg T
  rcases h with h | h
  · rw [distI_of_le hT (by linarith)]; linarith
  · rw [distI_of_ge hT (by linarith)]; linarith
def T₀ : ℝ := 300
structure LocalCount {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (A₀ : ℝ) : Prop where
  one_le : 1 ≤ A₀
  window : ∀ t : ℝ, ∀ s : Finset ι, (∀ ρ ∈ s, t < γ ρ ∧ γ ρ ≤ t + 1) →
    (∑ ρ ∈ s, (m ρ : ℝ)) ≤ A₀ * Real.log (|t| + 3)
lemma LocalCount.A₀_pos {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ : ℝ}
    (h : LocalCount γ m A₀) : 0 < A₀ := lt_of_lt_of_le one_pos h.one_le
end Tail
end Zeta23
end
end

-- Zeta23.Tail.Grid
section
noncomputable section
open Finset Real
namespace Zeta23
namespace Tail
lemma inv_pow_four_step {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    h * ((a + h) ^ 4)⁻¹ ≤ ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 := by
  have hah : 0 < a + h := by linarith
  rw [← sub_nonneg]
  have key : ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 - h * ((a + h) ^ 4)⁻¹
      = (6 * a ^ 2 * h ^ 2 + 4 * a * h ^ 3 + h ^ 4) / (3 * a ^ 3 * (a + h) ^ 4) := by
    field_simp
    ring
  rw [key]
  positivity
lemma sum_inv_pow_four_le_telescope {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range (d + 1), ((D + k * h) ^ 4)⁻¹
      ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_four_step (a := D + d * h) (h := h) (by positivity) hh
    have hstep' : ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 4)⁻¹
        ≤ (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) := by
      have e : D + ((d + 1 : ℕ) : ℝ) * h = D + d * h + h := by push_cast; ring
      rw [e, le_div_iff₀ (by positivity)]
      calc ((D + d * h + h) ^ 4)⁻¹ * (3 * h) = 3 * (h * ((D + d * h + h) ^ 4)⁻¹) := by ring
        _ ≤ 3 * ((((D + d * h) ^ 3)⁻¹ - ((D + d * h + h) ^ 3)⁻¹) / 3) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = _ := by ring
    calc _ ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h)
            + (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) :=
          add_le_add ih hstep'
      _ = _ := by ring
lemma sum_inv_pow_four_le {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range d, ((D + k * h) ^ 4)⁻¹ ≤ (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) := by
  cases d with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ d =>
    refine (sum_inv_pow_four_le_telescope hD hh d).trans ?_
    have : 0 ≤ ((D + d * h) ^ 3)⁻¹ / (3 * h) := by positivity
    calc (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h)
        = (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) - ((D + d * h) ^ 3)⁻¹ / (3 * h) := by ring
      _ ≤ _ := by linarith
lemma grid_const_bound {D L : ℝ} (hD : 1 ≤ D) (hL : 2 ≤ L) :
    (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L)) ≤ L * (D ^ 3)⁻¹ := by
  have hD0 : 0 < D := by linarith
  have hπ : 2 ≤ π := Real.two_le_pi
  have h1 : (D ^ 4)⁻¹ ≤ (D ^ 3)⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc D ^ 3 = D ^ 3 * 1 := by ring
      _ ≤ D ^ 3 * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = D ^ 4 := by ring
  have h2 : (D ^ 3)⁻¹ / (3 * (2 * π / L)) = (L / (6 * π)) * (D ^ 3)⁻¹ := by
    field_simp
    ring
  rw [h2]
  have h3 : L / (6 * π) ≤ L / 2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hD3 : 0 ≤ (D ^ 3)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 hD3]
theorem grid_sum_le {T L γ : ℝ} {d : ℕ} (hL : 2 ≤ L) (hT : 0 < T)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hD : 1 ≤ distI T γ) :
    ∑ k ∈ range d, (|γ - (T + k * (2 * π / L))| ^ 4)⁻¹ ≤ L * ((distI T γ) ^ 3)⁻¹ := by
  set h := 2 * π / L with hh_def
  have hLpos : 0 < L := by linarith
  have hh : 0 < h := by positivity
  have hside : 1 ≤ T - γ ∨ 1 ≤ γ - 2 * T := by
    unfold distI at hD
    rcases le_max_iff.mp hD with h0 | h1
    · exact absurd h0 (by norm_num)
    · exact le_max_iff.mp h1
  rcases hside with hlt | hgt
  ·
    have hDeq : distI T γ = T - γ := distI_of_le hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hterm : ∀ k ∈ range d,
        (|γ - (T + k * h)| ^ 4)⁻¹ = ((T - γ + k * h) ^ 4)⁻¹ := by
      intro k _
      have hk : 0 ≤ (k : ℝ) * h := by positivity
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [sum_congr rfl hterm]
    exact (sum_inv_pow_four_le (by linarith) hh d).trans (grid_const_bound hD hL)
  ·
    have hDeq : distI T γ = γ - 2 * T := distI_of_ge hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hD0 : 0 < γ - 2 * T := by linarith
    rw [← sum_range_reflect]
    have hterm : ∀ k ∈ range d,
        (|γ - (T + ((d - 1 - k : ℕ) : ℝ) * h)| ^ 4)⁻¹ ≤ ((γ - 2 * T + k * h) ^ 4)⁻¹ := by
      intro k hk
      have hkd : k < d := mem_range.mp hk
      have hcast : ((d - 1 - k : ℕ) : ℝ) = d - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hk0 : 0 ≤ (k : ℝ) * h := by positivity
      have hle : T + ((d : ℝ) - 1 - k) * h ≤ 2 * T - h - k * h := by nlinarith
      have hpos : γ - 2 * T + k * h ≤ γ - (T + ((d : ℝ) - 1 - k) * h) := by linarith
      have hpos' : 0 < γ - 2 * T + k * h := by linarith
      rw [abs_of_pos (by linarith)]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hpos'.le hpos 4
    exact (sum_le_sum hterm).trans
      ((sum_inv_pow_four_le hD0 hh d).trans (grid_const_bound hD hL))
end Tail
end Zeta23
end
end

-- Zeta23.Tail.Count
section
noncomputable section
open Finset Real
namespace Zeta23
namespace Tail
lemma inv_pow_three_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 3)⁻¹ ≤ ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 := by
  rw [← sub_nonneg]
  have key : ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 - ((a + 1) ^ 3)⁻¹
      = (3 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 3) := by
    field_simp; ring
  rw [key]; positivity
lemma inv_pow_two_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 2)⁻¹ ≤ a⁻¹ - (a + 1)⁻¹ := by
  rw [← sub_nonneg]
  have key : a⁻¹ - (a + 1)⁻¹ - ((a + 1) ^ 2)⁻¹ = 1 / (a * (a + 1) ^ 2) := by
    field_simp; ring
  rw [key]; positivity
lemma sum_inv_pow_three_le_telescope {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + n) ^ 2)⁻¹) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_three_step (a := D + n) (by positivity)
    have e : (D + ((n + 1 : ℕ) : ℝ)) = D + n + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + n) ^ 2)⁻¹) / 2
          + (((D + n) ^ 2)⁻¹ - ((D + n + 1) ^ 2)⁻¹) / 2 := add_le_add ih hstep
      _ = _ := by ring
lemma sum_inv_pow_two_le_telescope {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + (D⁻¹ - (D + n)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_two_step (a := D + n) (by positivity)
    have e : (D + ((n + 1 : ℕ) : ℝ)) = D + n + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ (D ^ 2)⁻¹ + (D⁻¹ - (D + n)⁻¹) + ((D + n)⁻¹ - (D + n + 1)⁻¹) :=
          add_le_add ih hstep
      _ = _ := by ring
lemma sum_inv_pow_three_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + (D ^ 2)⁻¹ / 2 := by
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    refine (sum_inv_pow_three_le_telescope hD n).trans ?_
    have : 0 ≤ ((D + n) ^ 2)⁻¹ := by positivity
    linarith
lemma sum_inv_pow_two_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + D⁻¹ := by
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    refine (sum_inv_pow_two_le_telescope hD n).trans ?_
    have : 0 ≤ (D + n)⁻¹ := by positivity
    linarith
lemma log_add_le_log_add_div {B j : ℝ} (hB : 0 < B) (hj : 0 ≤ j) :
    Real.log (B + j) ≤ Real.log B + j / B := by
  have e : B + j = B * (1 + j / B) := by field_simp
  rw [e, Real.log_mul hB.ne' (by positivity)]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + j / B by positivity)
  linarith
lemma sum_window_weights_le (F : Finset ℕ) {B D₀ : ℝ} (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hF : ∀ j ∈ F, D₀ ≤ (j : ℝ) + 1) :
    ∑ j ∈ F, ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)
      ≤ (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D₀ := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  set g : ℕ → ℝ := fun j => ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j) with hg
  have hg_nn : ∀ j, 0 ≤ g j := fun j => by
    have : 1 ≤ B + j := by have := (Nat.cast_nonneg j : (0:ℝ) ≤ j); linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  set J₀ : ℕ := ⌈D₀⌉₊ - 1 with hJ₀
  have hceil : 1 ≤ ⌈D₀⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hJ₀succ : J₀ + 1 = ⌈D₀⌉₊ := Nat.sub_add_cancel hceil
  have hJ₀le : (J₀ : ℝ) ≤ D₀ := by
    have h1 : ((J₀ + 1 : ℕ) : ℝ) = ⌈D₀⌉₊ := by rw [hJ₀succ]
    have h2 : (⌈D₀⌉₊ : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one hD0.le
    push_cast at h1; linarith
  have hJ₀ge : ∀ i : ℕ, D₀ + i ≤ ((J₀ + 1 + i : ℕ) : ℝ) := fun i => by
    rw [hJ₀succ]; push_cast; linarith [Nat.le_ceil D₀]
  set N : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.Ico J₀ N := by
    intro j hj
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    have : ⌈D₀⌉₊ ≤ j + 1 := Nat.ceil_le.mpr (by exact_mod_cast hF j hj)
    omega
  calc ∑ j ∈ F, g j
      ≤ ∑ j ∈ Finset.Ico J₀ N, g j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hg_nn j
    _ = ∑ i ∈ range (N - J₀), g (J₀ + i) := Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ _ := ?_
  rcases Nat.eq_zero_or_eq_succ_pred (N - J₀) with h0 | hsucc
  · rw [h0, sum_range_zero]; positivity
  set n := (N - J₀).pred
  rw [hsucc, sum_range_succ']
  have hfirst : g (J₀ + 0) ≤ (D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B := by
    simp only [hg, add_zero]
    have hmax : max D₀ (J₀ : ℝ) = D₀ := max_eq_left hJ₀le
    rw [hmax]
    have hl : Real.log (B + J₀) ≤ Real.log B + D₀ / B :=
      (log_add_le_log_add_div hB0 (Nat.cast_nonneg _)).trans
        (by gcongr)
    calc (D₀ ^ 3)⁻¹ * Real.log (B + J₀) ≤ (D₀ ^ 3)⁻¹ * (Real.log B + D₀ / B) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  have hrest : ∀ i ∈ range n, g (J₀ + (i + 1))
      ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by
    intro i _
    simp only [hg]
    have hji : D₀ + i ≤ ((J₀ + (i + 1) : ℕ) : ℝ) := by
      have := hJ₀ge i; rw [show J₀ + 1 + i = J₀ + (i + 1) by ring] at this; exact this
    set j : ℝ := ((J₀ + (i + 1) : ℕ) : ℝ) with hj
    have hDi : 0 < D₀ + i := by positivity
    have hjpos : 0 < j := lt_of_lt_of_le hDi hji
    have hmax : max D₀ j = j := max_eq_right (by
      have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith)
    rw [hmax]
    have hl : Real.log (B + j) ≤ Real.log B + j / B :=
      log_add_le_log_add_div hB0 hjpos.le
    calc (j ^ 3)⁻¹ * Real.log (B + j) ≤ (j ^ 3)⁻¹ * (Real.log B + j / B) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (j ^ 3)⁻¹ * Real.log B + (j ^ 2)⁻¹ / B := by field_simp
      _ ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by
          gcongr
  calc ∑ i ∈ range n, g (J₀ + (i + 1)) + g (J₀ + 0)
      ≤ ∑ i ∈ range n, (((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B)
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := add_le_add (sum_le_sum hrest) hfirst
    _ = (∑ i ∈ range n, ((D₀ + i) ^ 3)⁻¹) * Real.log B
        + (∑ i ∈ range n, ((D₀ + i) ^ 2)⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          rw [sum_add_distrib, sum_mul, sum_div]
    _ ≤ ((D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + ((D₀ ^ 2)⁻¹ + D₀⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          gcongr
          · exact sum_inv_pow_three_le hD0 n
          · exact sum_inv_pow_two_le hD0 n
    _ = _ := by ring
lemma one_side_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ℕ) (key : ι → ℕ)
    {A₀ B D₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hx : ∀ ρ ∈ s, D₀ ≤ x ρ) (hkey_le : ∀ ρ ∈ s, (key ρ : ℝ) ≤ x ρ)
    (hkey_ge : ∀ ρ ∈ s, x ρ ≤ key ρ + 1)
    (hcount : ∀ j : ℕ, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ A₀ * Real.log (B + j)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
      ≤ A₀ * ((2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B
          + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B) := by
  have hD0 : 0 < D₀ := by linarith
  rw [← sum_fiberwise_of_maps_to (g := key) (t := s.image key)
    (fun ρ hρ => mem_image_of_mem key hρ)]
  have hfiber : ∀ j ∈ s.image key,
      ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ A₀ * (((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)) := by
    intro j _
    have hM : 0 < max D₀ (j : ℝ) := lt_max_of_lt_left hD0
    calc ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((max D₀ j) ^ 3)⁻¹ := by
          apply sum_le_sum
          intro ρ hρ
          simp only [mem_filter] at hρ
          obtain ⟨hρs, hρj⟩ := hρ
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply inv_anti₀ (pow_pos hM 3)
          apply pow_le_pow_left₀ hM.le
          refine max_le (hx ρ hρs) ?_
          have := hkey_le ρ hρs
          rw [hρj] at this
          exact this
      _ = ((max D₀ j) ^ 3)⁻¹ * ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ((max D₀ j) ^ 3)⁻¹ * (A₀ * Real.log (B + j)) :=
          mul_le_mul_of_nonneg_left (hcount j) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hfiber).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA₀
  apply sum_window_weights_le _ hB hD₀
  intro j hj
  obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hj
  exact (hx ρ hρ).trans (hkey_ge ρ hρ)
lemma one_le_log_four_mul {T : ℝ} (hT : T₀ ≤ T) : 1 ≤ Real.log (4 * T) := by
  have hT' : (300 : ℝ) ≤ T := hT
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
lemma two_sides_numeric {T : ℝ} (hT : T₀ ≤ T) :
    2 * ((2 * (Real.sqrt T ^ 3)⁻¹ + (Real.sqrt T ^ 2)⁻¹ / 2) * Real.log (2 * T + 4)
          + (2 * (Real.sqrt T ^ 2)⁻¹ + (Real.sqrt T)⁻¹) / (2 * T + 4))
      ≤ 4 * Real.log (4 * T) / T := by
  have hT' : (300 : ℝ) ≤ T := hT
  set u := Real.sqrt T with hu
  have hu2 : u ^ 2 = T := Real.sq_sqrt (by linarith)
  have hu17 : 17 ≤ u := by
    rw [hu, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log (4 * T) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log_four_mul hT
  have hℓ' : Real.log (2 * T + 4) ≤ ℓ :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * T + 4) := Real.log_nonneg (by linarith)
  rw [← hu2] at hℓ' ⊢
  have step1 : (2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * Real.log (2 * u ^ 2 + 4)
      ≤ (2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ :=
    mul_le_mul_of_nonneg_left hℓ' (by positivity)
  have step2 : (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2 + 4) ≤ (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have step3 : 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
      ≤ 4 * ℓ / u ^ 2 := by
    rw [← sub_nonneg]
    have key : 4 * ℓ / u ^ 2
        - 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
        = (ℓ * (3 * u ^ 2 - 4 * u) - 2 - u) / u ^ 4 := by
      field_simp
      ring
    rw [key]
    apply div_nonneg _ (by positivity)
    have h34 : 0 ≤ 3 * u ^ 2 - 4 * u := by nlinarith
    have := mul_le_mul_of_nonneg_right hℓ1 h34
    nlinarith
  linarith
theorem tail_count_sum_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι) (hs : ∀ ρ ∈ s, InTail T (γ ρ)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ 4 * A₀ * Real.log (4 * T) / T := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T with hD₀def
  have hD₀ : 17 ≤ D₀ := by
    rw [hD₀def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD₀2 : (2 : ℝ) ≤ D₀ := by linarith
  have hD₀T : D₀ ≤ T := by
    have : D₀ ^ 2 = T := Real.sq_sqrt hT0
    nlinarith
  set B : ℝ := 2 * T + 4 with hBdef
  have hB : (1 : ℝ) ≤ B := by linarith
  set W : ℝ := (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B
  set slo := s.filter (fun ρ => γ ρ ≤ T - D₀) with hslo
  set shi := s.filter (fun ρ => ¬ γ ρ ≤ T - D₀) with hshi
  have hshi_mem : ∀ ρ ∈ shi, 2 * T + D₀ < γ ρ := by
    intro ρ hρ
    rw [hshi, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact absurd h hρ.2
    · exact h
  have hsplit : ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
      = ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        + ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ :=
    (sum_filter_add_sum_filter_not s _ _).symm
  have hlogmono : ∀ (t : ℝ) (j : ℕ), |t| + 3 ≤ B + j →
      A₀ * Real.log (|t| + 3) ≤ A₀ * Real.log (B + j) := fun t j h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem : ∀ ρ ∈ slo, γ ρ ≤ T - D₀ := fun ρ hρ => (mem_filter.mp hρ).2
    have e : ∀ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        = (m ρ : ℝ) * ((T - γ ρ) ^ 3)⁻¹ := fun ρ hρ => by
      rw [distI_of_le hT0 (by linarith [hmem ρ hρ])]
    rw [sum_congr rfl e]
    apply one_side_sum_le slo (fun ρ => T - γ ρ) m (fun ρ => ⌊T - γ ρ⌋₊) hA₀ hB hD₀2
    · intro ρ hρ; linarith [hmem ρ hρ]
    · intro ρ hρ; exact Nat.floor_le (by linarith [hmem ρ hρ])
    · intro ρ hρ; exact (Nat.lt_floor_add_one _).le
    · intro j
      refine (hN.window (T - j - 1) _ ?_).trans (hlogmono _ _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hnn : 0 ≤ T - γ ρ := by linarith [hmem ρ hρs]
        have := (Nat.floor_eq_iff hnn).mp hρj
        constructor <;> linarith [this.1, this.2]
      · have : |T - j - 1| ≤ T + j + 1 := by
          rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        rw [hBdef]; linarith
  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem := hshi_mem
    have e : ∀ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        = (m ρ : ℝ) * ((γ ρ - 2 * T) ^ 3)⁻¹ := fun ρ hρ => by
      rw [distI_of_ge hT0 (by linarith [hmem ρ hρ])]
    rw [sum_congr rfl e]
    have hceil1 : ∀ ρ ∈ shi, 1 ≤ ⌈γ ρ - 2 * T⌉₊ := fun ρ hρ =>
      Nat.one_le_ceil_iff.mpr (by linarith [hmem ρ hρ])
    have hcast : ∀ ρ ∈ shi, (((⌈γ ρ - 2 * T⌉₊ - 1 : ℕ) : ℝ)) = ⌈γ ρ - 2 * T⌉₊ - 1 :=
      fun ρ hρ => by rw [Nat.cast_sub (hceil1 ρ hρ)]; simp
    apply one_side_sum_le shi (fun ρ => γ ρ - 2 * T) m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1)
      hA₀ hB hD₀2
    · intro ρ hρ; linarith [hmem ρ hρ]
    · intro ρ hρ
      rw [hcast ρ hρ]
      have := Nat.ceil_lt_add_one (show 0 ≤ γ ρ - 2 * T by linarith [hmem ρ hρ])
      linarith
    · intro ρ hρ
      rw [hcast ρ hρ]
      have := Nat.le_ceil (γ ρ - 2 * T)
      linarith
    · intro j
      refine (hN.window (2 * T + j) _ ?_).trans (hlogmono _ _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hc : ⌈γ ρ - 2 * T⌉₊ = j + 1 := by have := hceil1 ρ hρs; omega
        have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp hc
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      · rw [abs_of_nonneg (by positivity), hBdef]; linarith
  rw [hsplit]
  have hnum := two_sides_numeric hT
  calc _ ≤ A₀ * W + A₀ * W := add_le_add hlo hhi
    _ = A₀ * (2 * W) := by ring
    _ ≤ A₀ * (4 * Real.log (4 * T) / T) := mul_le_mul_of_nonneg_left hnum hA₀
    _ = _ := by ring
lemma sum_mult_le_of_windows {ι : Type*} (s : Finset ι) (m : ι → ℕ) (key : ι → ℕ) (K : ℕ)
    {C : ℝ} (hkey : ∀ ρ ∈ s, key ρ < K)
    (hcount : ∀ j < K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ C) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ K * C := by
  rw [← sum_fiberwise_of_maps_to (g := key) (t := range K)
    (fun ρ hρ => mem_range.mpr (hkey ρ hρ))]
  calc ∑ j ∈ range K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ)
      ≤ ∑ j ∈ range K, C := sum_le_sum fun j hj => hcount j (mem_range.mp hj)
    _ = K * C := by rw [sum_const, card_range, nsmul_eq_mul]
theorem boundary_count_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι)
    (hs : ∀ ρ ∈ s, (T - Real.sqrt T < γ ρ ∧ γ ρ ≤ T)
      ∨ (2 * T < γ ρ ∧ γ ρ ≤ 2 * T + Real.sqrt T)) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T with hD₀def
  have hD₀ : 17 ≤ D₀ := by
    rw [hD₀def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD₀T : D₀ ^ 2 = T := Real.sq_sqrt hT0
  have hD₀leT : D₀ + 4 ≤ T := by nlinarith
  set K : ℕ := ⌈D₀⌉₊ with hK
  have hKlt : (K : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKge : D₀ ≤ K := Nat.le_ceil D₀
  set C : ℝ := A₀ * Real.log (4 * T) with hCdef
  have hlog1 : 1 ≤ Real.log (4 * T) := one_le_log_four_mul hT
  have hC : 0 ≤ C := by positivity
  have hlogmono : ∀ (t : ℝ), |t| + 3 ≤ 4 * T →
      A₀ * Real.log (|t| + 3) ≤ C := fun t h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  set slo := s.filter (fun ρ => γ ρ ≤ T) with hslo
  set shi := s.filter (fun ρ => ¬ γ ρ ≤ T) with hshi
  have hlo_mem : ∀ ρ ∈ slo, T - D₀ < γ ρ ∧ γ ρ ≤ T := by
    intro ρ hρ
    rw [hslo, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact h
    · exact absurd hρ.2 (by linarith [h.1])
  have hhi_mem : ∀ ρ ∈ shi, 2 * T < γ ρ ∧ γ ρ ≤ 2 * T + D₀ := by
    intro ρ hρ
    rw [hshi, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact absurd h.2 hρ.2
    · exact h
  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) ≤ K * C := by
    apply sum_mult_le_of_windows slo m (fun ρ => ⌊T - γ ρ⌋₊) K
    · intro ρ hρ
      have h := hlo_mem ρ hρ
      have : (⌊T - γ ρ⌋₊ : ℝ) < K :=
        lt_of_le_of_lt (Nat.floor_le (by linarith [h.2])) (by linarith [h.1])
      exact_mod_cast this
    · intro j hj
      refine (hN.window (T - j - 1) _ ?_).trans (hlogmono _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hnn : 0 ≤ T - γ ρ := by linarith [(hlo_mem ρ hρs).2]
        have := (Nat.floor_eq_iff hnn).mp hρj
        constructor <;> linarith [this.1, this.2]
      · have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
        rw [abs_of_nonneg (by linarith)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) ≤ K * C := by
    have hceil1 : ∀ ρ ∈ shi, 1 ≤ ⌈γ ρ - 2 * T⌉₊ := fun ρ hρ =>
      Nat.one_le_ceil_iff.mpr (by linarith [(hhi_mem ρ hρ).1])
    apply sum_mult_le_of_windows shi m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1) K
    · intro ρ hρ
      have h := hhi_mem ρ hρ
      have : ⌈γ ρ - 2 * T⌉₊ ≤ K := by rw [hK]; exact Nat.ceil_mono (by linarith [h.2])
      have := hceil1 ρ hρ
      omega
    · intro j hj
      refine (hN.window (2 * T + j) _ ?_).trans (hlogmono _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hc : ⌈γ ρ - 2 * T⌉₊ = j + 1 := by have := hceil1 ρ hρs; omega
        have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp hc
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      · have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
        rw [abs_of_nonneg (by positivity)]
        linarith
  rw [← sum_filter_add_sum_filter_not s (fun ρ => γ ρ ≤ T)]
  have hK' : (K : ℝ) * C ≤ (D₀ + 1) * C := mul_le_mul_of_nonneg_right hKlt.le hC
  have : (2 : ℝ) * ((D₀ + 1) * C) ≤ 3 * A₀ * D₀ * Real.log (4 * T) := by
    rw [hCdef]
    have : 2 * (D₀ + 1) ≤ 3 * D₀ := by linarith
    have hAl : 0 ≤ A₀ * Real.log (4 * T) := hC
    nlinarith
  linarith
end Tail
end Zeta23
end
end

-- Zeta23.Tail.RankOne
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace Zeta23
namespace Tail
open RHLinalg
variable {n : Type*} [Fintype n] [DecidableEq n]
def traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) : ℝ := ∑ i, |hE.eigenvalues i|
lemma traceNorm_nonneg {E : Matrix n n ℂ} (hE : E.IsHermitian) : 0 ≤ traceNorm hE :=
  sum_nonneg fun _ _ => abs_nonneg _
lemma abs_rtrace_le_traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    |rtrace E| ≤ traceNorm hE := by
  rw [rtrace_eq_sum_eigenvalues hE]
  exact abs_sum_le_sum_abs _ _
lemma frobSq_le_traceNorm_sq {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    frobSq E ≤ (traceNorm hE) ^ 2 := by
  rw [frobSq_hermitian_eq_sum_sq_eigenvalues hE, traceNorm]
  calc ∑ i, hE.eigenvalues i ^ 2 = ∑ i, |hE.eigenvalues i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i, |hE.eigenvalues i|) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
lemma abs_eigenvalues_le_traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) (i : n) :
    |hE.eigenvalues i| ≤ traceNorm hE :=
  single_le_sum (f := fun i => |hE.eigenvalues i|) (fun _ _ => abs_nonneg _) (mem_univ i)
private lemma mul_le_half_sq_add_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]
theorem traceNorm_le_of_hasSum_vecMulVec {ι : Type*} {E : Matrix n n ℂ}
    (hE : E.IsHermitian) (c : ι → ℝ) (hc : ∀ ρ, 0 ≤ c ρ) (u : ι → n → ℂ) {S : ℝ}
    (hS : HasSum (fun ρ => c ρ * ∑ k, ‖u ρ k‖ ^ 2) S)
    (hEsum : HasSum (fun ρ => ((c ρ : ℝ) : ℂ) • vecMulVec (u ρ) (u ρ)) E) :
    traceNorm hE ≤ S := by
  set U : Matrix n n ℂ := (hE.eigenvectorUnitary : Matrix n n ℂ) with hU
  set α : n → ι → ℂ := fun i ρ => (star U *ᵥ u ρ) i with hα
  set β : n → ι → ℂ := fun i ρ => (star U *ᵥ star (u ρ)) i with hβ
  have hEkl : ∀ k l, HasSum (fun ρ => ((c ρ : ℝ) : ℂ) * (u ρ k * u ρ l)) (E k l) := by
    intro k l
    have := (Pi.hasSum.mp (Pi.hasSum.mp hEsum k)) l
    simpa only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] using this
  have hlam : ∀ i, HasSum (fun ρ => ((c ρ : ℝ) : ℂ) * (α i ρ * star (β i ρ)))
      ((hE.eigenvalues i : ℝ) : ℂ) := by
    intro i
    have hv : (fun k => U k i) = (hE.eigenvectorBasis i).ofLp := by
      funext k; exact hE.eigenvectorUnitary_apply k i
    have hEv : E *ᵥ (fun k => U k i) = ((hE.eigenvalues i : ℝ) : ℂ) • (fun k => U k i) := by
      have h := hE.mulVec_eigenvectorBasis i
      rw [← hv] at h
      rw [h]
      funext k
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    have hvv : star (fun k => U k i) ⬝ᵥ (fun k => U k i) = 1 := by
      have h1 := Matrix.UnitaryGroup.star_mul_self hE.eigenvectorUnitary
      have := congrFun (congrFun h1 i) i
      simpa [hU, Matrix.mul_apply, Matrix.star_apply, dotProduct] using this
    have hquad : star (fun k => U k i) ⬝ᵥ (E *ᵥ fun k => U k i)
        = ((hE.eigenvalues i : ℝ) : ℂ) := by
      rw [hEv, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    have hexp : star (fun k => U k i) ⬝ᵥ (E *ᵥ fun k => U k i)
        = ∑ k, star (U k i) * ∑ l, E k l * U l i := by
      simp only [dotProduct, mulVec, Pi.star_apply]
    have h2 : HasSum (fun ρ => ∑ k, star (U k i) *
        ∑ l, (((c ρ : ℝ) : ℂ) * (u ρ k * u ρ l)) * U l i)
        (∑ k, star (U k i) * ∑ l, E k l * U l i) := by
      apply hasSum_sum; intro k _
      apply HasSum.mul_left
      apply hasSum_sum; intro l _
      exact (hEkl k l).mul_right _
    rw [← hexp, hquad] at h2
    convert h2 using 1
    funext ρ
    simp only [hα, hβ, mulVec, dotProduct, Matrix.star_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  set F : n → ι → ℝ := fun i ρ => c ρ * ((‖α i ρ‖ ^ 2 + ‖β i ρ‖ ^ 2) / 2) with hF
  have hF_sum : ∀ ρ, ∑ i, F i ρ = c ρ * ∑ k, ‖u ρ k‖ ^ 2 := by
    intro ρ
    simp only [hF, hα, hβ]
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_normSq_unitary_mulVec hE (u ρ),
      sum_normSq_unitary_mulVec hE (star (u ρ))]
    congr 1
    simp only [Pi.star_apply, norm_star]
    ring
  have hF_nonneg : ∀ i ρ, 0 ≤ F i ρ := fun i ρ => by
    have := hc ρ; simp only [hF]; positivity
  have hF_summable : ∀ i, Summable (F i) := by
    intro i
    refine Summable.of_nonneg_of_le (hF_nonneg i) (fun ρ => ?_) hS.summable
    rw [← hF_sum ρ]
    exact single_le_sum (f := fun j => F j ρ) (fun j _ => hF_nonneg j ρ) (mem_univ i)
  have hbound : ∀ i, |hE.eigenvalues i| ≤ ∑' ρ, F i ρ := by
    intro i
    have h := HasSum.norm_le_of_bounded (hlam i) (hF_summable i).hasSum (fun ρ => ?_)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using h
    · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc ρ)]
      simp only [hF]
      exact mul_le_mul_of_nonneg_left (mul_le_half_sq_add_sq _ _) (hc ρ)
  calc traceNorm hE = ∑ i, |hE.eigenvalues i| := rfl
    _ ≤ ∑ i, ∑' ρ, F i ρ := sum_le_sum fun i _ => hbound i
    _ = ∑' ρ, ∑ i, F i ρ := (Summable.tsum_finsetSum (fun i _ => hF_summable i)).symm
    _ = ∑' ρ, c ρ * ∑ k, ‖u ρ k‖ ^ 2 := tsum_congr hF_sum
    _ = S := hS.tsum_eq
end Tail
end Zeta23
end
end

-- Zeta23.Tail
section
noncomputable section
open Matrix Finset Complex
open scoped ComplexOrder
namespace Zeta23
namespace Tail
open RHLinalg
def theta0 (A₀ K T : ℝ) : ℝ := 4 * A₀ * K ^ 2 * Real.log (4 * T) / T
lemma theta0_nonneg {A₀ K T : ℝ} (hA₀ : 0 ≤ A₀) (hT : T₀ ≤ T) : 0 ≤ theta0 A₀ K T := by
  have hT' : (300:ℝ) ≤ T := hT
  have := one_le_log_four_mul hT
  unfold theta0; positivity
lemma log_four_mul_le_two_mul_l {T : ℝ} (hT : T₀ ≤ T) : Real.log (4 * T) ≤ 2 * l T := by
  have hT' : (300:ℝ) ≤ T := hT
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  unfold l
  have h2π : 0 < T / (2 * Real.pi) := by positivity
  have hsq : (2 * Real.pi) * (2 * Real.pi) ≤ 64 := by nlinarith
  have h : Real.log (4 * T) ≤ Real.log ((T / (2 * Real.pi)) * (T / (2 * Real.pi))) := by
    apply Real.log_le_log (by positivity)
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  rw [Real.log_mul h2π.ne' h2π.ne'] at h
  linarith
theorem theta0_le (P : Params) (hP : P.Valid) {T A₀ C₁ R : ℝ} (hT : T₀ ≤ T) (hA₀ : 0 ≤ A₀)
    (hC₁ : 0 ≤ C₁) (hC₁R : C₁ ≤ 2 * R) :
    theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ≤ 32 * A₀ * R ^ 2 * l T * T ^ (P.lam / 2 - 1) := by
  have hT' : (300:ℝ) ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hlam := hP.lam_pos
  have hexp : Real.exp (P.L T / 4) ^ 2 ≤ T ^ (P.lam / 2) := by
    rw [← Real.exp_nat_mul]; push_cast
    have : (2:ℝ) * (P.L T / 4) = (P.lam / 2) * Real.log (T / (2 * Real.pi)) := by
      unfold Params.L l; ring
    rw [this, ← Real.log_rpow (by positivity), Real.exp_log (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
  have hlog := log_four_mul_le_two_mul_l hT
  have hl0 : 0 ≤ l T := by
    have := one_le_log_four_mul hT; linarith
  have hK2 : (Real.exp (P.L T / 4) * C₁) ^ 2 ≤ T ^ (P.lam / 2) * (4 * R ^ 2) := by
    rw [mul_pow]
    apply mul_le_mul hexp _ (by positivity) (by positivity)
    nlinarith
  unfold theta0
  rw [div_le_iff₀ hT0]
  have hTpow : T ^ (P.lam / 2 - 1) * T = T ^ (P.lam / 2) := by
    rw [Real.rpow_sub hT0, Real.rpow_one, div_mul_cancel₀ _ hT0.ne']
  calc 4 * A₀ * (Real.exp (P.L T / 4) * C₁) ^ 2 * Real.log (4 * T)
      ≤ 4 * A₀ * (T ^ (P.lam / 2) * (4 * R ^ 2)) * (2 * l T) := by
        apply mul_le_mul _ hlog (by linarith [one_le_log_four_mul hT]) (by positivity)
        exact mul_le_mul_of_nonneg_left hK2 (by positivity)
    _ = 32 * A₀ * R ^ 2 * l T * T ^ (P.lam / 2 - 1) * T := by rw [mul_assoc _ _ T, hTpow]; ring
theorem LocalCount.ofWindowCount (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    LocalCount (fun ρ : Z.carrier => (ρ : ℂ).im) (fun ρ : Z.carrier => Z.mult ρ) A₀ where
  one_le := hA₀
  window t s hs := by
    classical
    refine le_trans ?_ (hloc t)
    have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨ρ.2, hs ρ hρ⟩
    have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
    rw [Finset.sum_map] at h
    exact_mod_cast h
section Concrete
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
def uvec (ρ : ℂ) : Fin (P.d T) → ℂ := fun k => P.phiHat T (gammaOf ρ - P.tau T k)
lemma Gsummand_eq (k l : Fin (P.d T)) (ρ : ℂ) :
    Z.Gsummand P T k l ρ = (Z.mult ρ : ℂ) * (uvec P T ρ k * uvec P T ρ l) := by
  unfold ZeroConfig.Gsummand uvec; ring
lemma gammaOf_sub_ofReal (ρ : ℂ) (x : ℝ) :
    gammaOf ρ - x = ((ρ.im - x : ℝ) : ℂ) - I * ((ρ.re - 1 / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [gammaOf]
variable {P T}
lemma tau_fin (k : Fin (P.d T)) : P.tau T k = T + (k : ℕ) * (2 * Real.pi / P.L T) := by
  unfold Params.tau Params.hgrid; push_cast; ring
lemma d_mul_hgrid_le (hL : 0 < P.L T) (hT : 0 ≤ T) :
    (P.d T : ℝ) * (2 * Real.pi / P.L T) ≤ T := by
  have hπ := Real.pi_pos
  have hfl : (P.d T : ℝ) ≤ P.L T * T / (2 * Real.pi) := Nat.floor_le (by positivity)
  calc (P.d T : ℝ) * (2 * Real.pi / P.L T)
      ≤ (P.L T * T / (2 * Real.pi)) * (2 * Real.pi / P.L T) :=
        mul_le_mul_of_nonneg_right hfl (by positivity)
    _ = T := by field_simp
lemma tau_mem (hL : 0 < P.L T) (hT : 0 ≤ T) (k : Fin (P.d T)) :
    T ≤ P.tau T k ∧ P.tau T k < 2 * T := by
  rw [tau_fin]
  have hπ := Real.pi_pos
  have hh : 0 < 2 * Real.pi / P.L T := by positivity
  have hk : ((k : ℕ) : ℝ) + 1 ≤ P.d T := by exact_mod_cast k.2
  have hd := d_mul_hgrid_le hL hT
  constructor
  · have : 0 ≤ ((k : ℕ) : ℝ) * (2 * Real.pi / P.L T) := by positivity
    linarith
  · nlinarith
variable {Z}
lemma norm_uvec_le (hL : 0 < P.L T) (hT : 0 < T) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
        ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (htail : InTail T ρ.im) (k : Fin (P.d T)) :
    ‖uvec P T ρ k‖
      ≤ (Real.exp (P.L T / 4) * C₁) * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 2)⁻¹ := by
  set r : ℝ := ρ.im - P.tau T k with hr
  set y : ℝ := ρ.re - 1 / 2 with hy
  have hstrip := Z.strip ρ hρ
  have hyab : |y| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
  have hτ := tau_mem hL hT.le k
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hr0 : r ≠ 0 := by
    rcases htail with h | h
    · have : r < 0 := by rw [hr]; linarith
      exact this.ne
    · have : 0 < r := by rw [hr]; linarith
      exact this.ne'
  have hz : (r : ℂ) - I * y ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hr0 this
  have hnormz : r ^ 2 ≤ ‖(r : ℂ) - I * y‖ ^ 2 := by
    have h1 : |((r : ℂ) - I * y).re| ≤ ‖(r : ℂ) - I * y‖ := Complex.abs_re_le_norm _
    have h2 : ((r : ℂ) - I * y).re = r := by simp
    rw [h2] at h1
    calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg r) h1 2
  have hrsq : 0 < r ^ 2 := by positivity
  have heq : uvec P T ρ k = P.phiHat T (r - I * y) := by
    unfold uvec; rw [gammaOf_sub_ofReal]
  rw [heq, ← tau_fin, ← hr, sq_abs]
  calc ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2 :=
        hdecay r y hyab hz
    _ ≤ Real.exp (P.L T / 4) * C₁ / r ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hrsq hnormz
    _ = _ := by rw [div_eq_mul_inv]
lemma norm_sq_uvec_le (hT : T₀ ≤ T) (hL : 2 ≤ P.L T) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
        ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (htail : InTail T ρ.im) :
    ∑ k, ‖uvec P T ρ k‖ ^ 2
      ≤ (Real.exp (P.L T / 4) * C₁) ^ 2 * P.L T * ((distI T ρ.im) ^ 3)⁻¹ := by
  have hT' : (300 : ℝ) ≤ T := hT
  have hL0 : 0 < P.L T := by linarith
  set K := Real.exp (P.L T / 4) * C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  have hD : 1 ≤ distI T ρ.im := by
    have h1 := sqrt_le_distI_of_InTail (by linarith) htail
    have h2 : (17 : ℝ) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  calc ∑ k, ‖uvec P T ρ k‖ ^ 2
      ≤ ∑ k : Fin (P.d T),
          K ^ 2 * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹ := by
        refine sum_le_sum fun k _ => ?_
        have h := norm_uvec_le hL0 (by linarith) hC₁ hdecay hρ htail k
        calc ‖uvec P T ρ k‖ ^ 2
            ≤ (K * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 2)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = _ := by rw [mul_pow, inv_pow, ← pow_mul]
    _ = K ^ 2 * ∑ k ∈ range (P.d T),
          (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹ := by
        rw [mul_sum, Fin.sum_univ_eq_sum_range
          (fun k : ℕ => K ^ 2 * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹)]
    _ ≤ K ^ 2 * (P.L T * ((distI T ρ.im) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (grid_sum_le hL (by linarith) (d_mul_hgrid_le hL0 (by linarith)) hD) (sq_nonneg _)
    _ = _ := by ring
end Concrete
section Series
variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}
structure TailHyp (Z : ZeroConfig) (P : Params) (T A₀ C₁ : ℝ) : Prop where
  hT : T₀ ≤ T
  hL : 2 ≤ P.L T
  hA₀ : 1 ≤ A₀
  hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
  hC₁ : 0 ≤ C₁
  hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
    ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2
lemma finite_notTail (Z : ZeroConfig) (T : ℝ) :
    {ρ : Z.carrier | ¬ InTail T (ρ : ℂ).im}.Finite := by
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt] at hρ
  exact ⟨ρ.2, hρ.1, hρ.2⟩
namespace TailHyp
variable (H : TailHyp Z P T A₀ C₁)
include H
lemma L_pos : 0 < P.L T := by linarith [H.hL]
lemma A₀_nonneg : 0 ≤ A₀ := by linarith [H.hA₀]
def sA (_ : TailHyp Z P T A₀ C₁) : Finset Z.carrier := (finite_notTail Z T).toFinset
lemma not_mem_sA_iff (ρ : Z.carrier) : ρ ∉ H.sA ↔ InTail T (ρ : ℂ).im := by
  rw [sA, Set.Finite.mem_toFinset]; simp
def K (_ : TailHyp Z P T A₀ C₁) : ℝ := Real.exp (P.L T / 4) * C₁
lemma partial_sum_le (u : Finset {ρ : Z.carrier // ρ ∉ H.sA}) :
    ∑ x ∈ u, (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
      ≤ P.L T * theta0 A₀ H.K T := by
  classical
  have hLC := LocalCount.ofWindowCount Z H.hA₀ H.hloc
  set s : Finset Z.carrier := u.map (Function.Embedding.subtype _) with hs
  have hs_tail : ∀ ρ ∈ s, InTail T ((fun ρ : Z.carrier => (ρ : ℂ).im) ρ) := by
    intro ρ hρ
    rw [hs, Finset.mem_map] at hρ
    obtain ⟨x, _, rfl⟩ := hρ
    exact (H.not_mem_sA_iff _).mp x.2
  have hcount := tail_count_sum_le hLC H.hT s hs_tail
  have hterm : ∀ x ∈ u,
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
        ≤ H.K ^ 2 * P.L T *
          ((Z.mult (x : Z.carrier) : ℝ) * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) := by
    intro x _
    have hx : InTail T ((x : Z.carrier) : ℂ).im := (H.not_mem_sA_iff _).mp x.2
    have h := norm_sq_uvec_le H.hT H.hL H.hC₁ H.hdecay (x : Z.carrier).2 hx
    have hm : (0:ℝ) ≤ Z.mult (x : Z.carrier) := Nat.cast_nonneg _
    calc _ ≤ (Z.mult (x : Z.carrier) : ℝ) * (H.K ^ 2 * P.L T * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h hm
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ u, H.K ^ 2 * P.L T *
          ((Z.mult (x : Z.carrier) : ℝ) * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) :=
        sum_le_sum hterm
    _ = H.K ^ 2 * P.L T *
          ∑ ρ ∈ s, (Z.mult ρ : ℝ) * ((distI T (ρ : ℂ).im) ^ 3)⁻¹ := by
        rw [← mul_sum, hs, Finset.sum_map]; rfl
    _ ≤ H.K ^ 2 * P.L T * (4 * A₀ * Real.log (4 * T) / T) :=
        mul_le_mul_of_nonneg_left hcount (by have := H.L_pos; positivity)
    _ = P.L T * theta0 A₀ H.K T := by unfold theta0; ring
lemma summable_tail :
    Summable (fun x : {ρ : Z.carrier // ρ ∉ H.sA} =>
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2) :=
  summable_of_sum_le (fun x => by positivity) H.partial_sum_le
lemma tsum_tail_le :
    ∑' x : {ρ : Z.carrier // ρ ∉ H.sA},
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
      ≤ P.L T * theta0 A₀ H.K T :=
  Real.tsum_le_of_sum_le (fun x => by positivity) H.partial_sum_le
lemma summable_Gsummand (k l : Fin (P.d T)) :
    Summable (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) := by
  apply (Finset.summable_compl_iff H.sA).mp
  refine Summable.of_norm_bounded H.summable_tail (fun x => ?_)
  rw [Gsummand_eq, norm_mul, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : ‖uvec P T (x : Z.carrier) k‖ ^ 2 ≤ ∑ j, ‖uvec P T (x : Z.carrier) j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖uvec P T (x : Z.carrier) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  have h2 : ‖uvec P T (x : Z.carrier) l‖ ^ 2 ≤ ∑ j, ‖uvec P T (x : Z.carrier) j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖uvec P T (x : Z.carrier) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ l)
  nlinarith [sq_nonneg (‖uvec P T (x : Z.carrier) k‖ - ‖uvec P T (x : Z.carrier) l‖),
    norm_nonneg (uvec P T (x : Z.carrier) k), norm_nonneg (uvec P T (x : Z.carrier) l)]
lemma Az_eq_sum (k l : Fin (P.d T)) :
    Z.Az P T k l = ∑ x ∈ H.sA, Z.Gsummand P T k l (x : ℂ) := by
  classical
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  show (∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hmap : H.sA.map (Function.Embedding.subtype _) = hfin.toFinset := by
    ext y
    rw [Finset.mem_map, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ¬ InTail T ((x : Z.carrier) : ℂ).im := by
        rw [sA, Set.Finite.mem_toFinset] at hx; exact hx
      simp only [InTail, not_or, not_le, not_lt] at hx'
      exact ⟨x.2, hx'.1, hx'.2⟩
    · rintro ⟨hy, h1, h2⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [sA, Set.Finite.mem_toFinset]
      simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt]
      exact ⟨h1, h2⟩
  rw [← hmap, Finset.sum_map]
  rfl
theorem hasSum_Ez :
    HasSum (fun x : {ρ : Z.carrier // ρ ∉ H.sA} =>
      ((Z.mult (x : Z.carrier) : ℝ) : ℂ) • vecMulVec (uvec P T (x : Z.carrier)) (uvec P T (x : Z.carrier)))
      (Z.Ez P T) := by
  refine Pi.hasSum.mpr fun k => Pi.hasSum.mpr fun l => ?_
  have hG : HasSum (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) (Z.Gz P T k l) :=
    (H.summable_Gsummand k l).hasSum
  have hE : HasSum (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => Z.Gsummand P T k l (x : Z.carrier))
      (Z.Ez P T k l) := by
    apply (Finset.hasSum_compl_iff (f := fun ρ : Z.carrier => Z.Gsummand P T k l ρ) H.sA).mpr
    have : Z.Ez P T k l + ∑ x ∈ H.sA, Z.Gsummand P T k l (x : ℂ) = Z.Gz P T k l := by
      rw [← H.Az_eq_sum]; show (Z.Gz P T - Z.Az P T) k l + _ = _; simp
    rw [this]; exact hG
  simpa only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Complex.ofReal_natCast,
    Gsummand_eq] using hE
theorem traceNorm_smul_Ez_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hM : (((κ : ℝ) : ℂ) • Z.Ez P T).IsHermitian) :
    traceNorm hM ≤ κ * (P.L T * theta0 A₀ H.K T) := by
  have hsum := H.hasSum_Ez
  have hS := H.summable_tail.hasSum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H.tsum_tail_le hκ)
  apply traceNorm_le_of_hasSum_vecMulVec hM
    (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => κ * (Z.mult (x : Z.carrier) : ℝ))
    (fun x => by positivity)
    (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => uvec P T (x : Z.carrier))
  · have := hS.mul_left κ
    simpa only [mul_assoc] using this
  · have := hsum.const_smul ((κ : ℝ) : ℂ)
    simpa only [smul_smul, Complex.ofReal_mul] using this
end TailHyp
theorem prop_tail {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ} (H : TailHyp Z P T A₀ C₁)
    (ha : 0 < P.a T)
    (hEt : (P.tilde T (Z.Ez P T)).IsHermitian) (hEh : (P.hat T (Z.Ez P T)).IsHermitian) :
    (∀ i, |hEt.eigenvalues i| ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) ∧
    traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ∧
    traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by
  have hL := H.L_pos
  have htilde : P.tilde T (Z.Ez P T) = (((P.L T)⁻¹ : ℝ) : ℂ) • Z.Ez P T := by
    unfold Params.tilde; rw [Complex.ofReal_inv]
  have hEt' : ((((P.L T)⁻¹ : ℝ) : ℂ) • Z.Ez P T).IsHermitian := htilde ▸ hEt
  have h1 : traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T := by
    have h := H.traceNorm_smul_Ez_le (κ := (P.L T)⁻¹) (by positivity) hEt'
    have e : (P.L T)⁻¹ * (P.L T * theta0 A₀ H.K T) = theta0 A₀ H.K T := by
      field_simp
    rw [e] at h
    convert h using 2
    rfl
  have hhat : P.hat T (Z.Ez P T) = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez P T := by
    unfold Params.hat; push_cast; rfl
  have hEh' : ((((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez P T).IsHermitian := hhat ▸ hEh
  have h2 : traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by
    have h := H.traceNorm_smul_Ez_le (κ := (P.a T * P.L T ^ 2)⁻¹) (by positivity) hEh'
    have e : (P.a T * P.L T ^ 2)⁻¹ * (P.L T * theta0 A₀ H.K T)
        = theta0 A₀ H.K T / (P.a T * P.L T) := by
      field_simp
    rw [e] at h
    convert h using 2
    rfl
  exact ⟨fun i => (abs_eigenvalues_le_traceNorm hEt i).trans h1, h1, h2⟩
end Series
section Hermitian
lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]
lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by simp [reflect]
lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = (starRingEnd ℂ) (gammaOf ρ) := by
  apply Complex.ext <;> simp [gammaOf, reflect]; ring
variable {P : Params} {T : ℝ}
lemma uvec_reflect
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z))
    (ρ : ℂ) (k : Fin (P.d T)) :
    uvec P T (reflect ρ) k = (starRingEnd ℂ) (uvec P T ρ k) := by
  unfold uvec
  rw [gammaOf_reflect, ← hconj, map_sub, Complex.conj_ofReal]
variable {Z : ZeroConfig} {A₀ C₁ : ℝ}
theorem TailHyp.Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (Z.Ez P T).IsHermitian := by
  classical
  have hrefl : ∀ x : {ρ : Z.carrier // ρ ∉ H.sA},
      (⟨reflect ((x : Z.carrier) : ℂ), Z.reflect_mem _ (x : Z.carrier).2⟩ : Z.carrier) ∉ H.sA := by
    intro x
    rw [H.not_mem_sA_iff]
    simp only [reflect_im]
    exact (H.not_mem_sA_iff _).mp x.2
  set σ : {ρ : Z.carrier // ρ ∉ H.sA} → {ρ : Z.carrier // ρ ∉ H.sA} :=
    fun x => ⟨⟨reflect ((x : Z.carrier) : ℂ), Z.reflect_mem _ (x : Z.carrier).2⟩, hrefl x⟩ with hσdef
  have hσ : Function.Involutive σ := fun x => by
    apply Subtype.ext; apply Subtype.ext
    simp only [hσdef, reflect_reflect]
  set f : {ρ : Z.carrier // ρ ∉ H.sA} → Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
    fun x => ((Z.mult (x : Z.carrier) : ℝ) : ℂ) •
      vecMulVec (uvec P T (x : Z.carrier)) (uvec P T (x : Z.carrier)) with hfdef
  have hf : HasSum f (Z.Ez P T) := H.hasSum_Ez
  have hfH : HasSum (fun x => (f x)ᴴ) (Z.Ez P T)ᴴ := hf.matrix_conjTranspose
  have hfσ : ∀ x, (f x)ᴴ = f (σ x) := by
    intro x
    ext k l
    have hm : Z.mult (reflect ((x : Z.carrier) : ℂ)) = Z.mult ((x : Z.carrier) : ℂ) :=
      Z.mult_reflect _ (x : Z.carrier).2
    simp only [hfdef, hσdef, conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, uvec_reflect hconj, hm]
    ring
  have h2 : HasSum (f ∘ (hσ.toPerm σ)) (Z.Ez P T)ᴴ := by
    have : (f ∘ (hσ.toPerm σ)) = fun x => (f x)ᴴ := by
      funext x; simp [Function.comp, hfσ]
    rw [this]; exact hfH
  rw [Equiv.hasSum_iff] at h2
  exact h2.unique hf
lemma isHermitian_real_smul {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hM.eq]
  simp [Complex.conj_ofReal]
lemma TailHyp.tilde_Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (P.tilde T (Z.Ez P T)).IsHermitian := by
  have h := isHermitian_real_smul (H.Ez_isHermitian hconj) (P.L T)⁻¹
  unfold Params.tilde; rw [← Complex.ofReal_inv]; exact h
lemma TailHyp.hat_Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (P.hat T (Z.Ez P T)).IsHermitian := by
  have h := isHermitian_real_smul (H.Ez_isHermitian hconj) (P.a T * P.L T ^ 2)⁻¹
  unfold Params.hat
  have e : ((P.a T * P.L T ^ 2)⁻¹ : ℂ) = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]; exact h
end Hermitian
section Export
open Filter
variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}
theorem TailHyp.tailInputs (H : TailHyp Z P T A₀ C₁) (ha : 0 < P.a T)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    Assembly.TailInputs Z P T (theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) := by
  have hEt := H.tilde_Ez_isHermitian hconj
  have hEh := H.hat_Ez_isHermitian hconj
  have hp := prop_tail H ha hEt hEh
  exact
    { theta_nonneg := theta0_nonneg H.A₀_nonneg H.hT
      tilde := ⟨hEt, hp.1⟩
      hat := ⟨traceNorm hEh, traceNorm_nonneg _, abs_rtrace_le_traceNorm _,
        frobSq_le_traceNorm_sq _, hp.2.2⟩ }
theorem NII_le (Z : ZeroConfig) {A₀ T : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) (hT : T₀ ≤ T) :
    (Assembly.NII Z T : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300:ℝ) ≤ T := hT
  have hLC := LocalCount.ofWindowCount Z hA₀ hloc
  have hfin1 : (Z.window (T - D0 T) T).Finite := Z.finite_window _ _
  have hfin2 : (Z.window (2 * T) (2 * T + D0 T)).Finite := Z.finite_window _ _
  set s1 : Finset Z.carrier := hfin1.toFinset.subtype (· ∈ Z.carrier) with hs1
  set s2 : Finset Z.carrier := hfin2.toFinset.subtype (· ∈ Z.carrier) with hs2
  have hN1 : (Z.N (T - D0 T) T : ℝ) = ∑ ρ ∈ s1, (Z.mult (ρ : ℂ) : ℝ) := by
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin1, hs1,
      Finset.sum_subtype_of_mem (f := fun ρ : ℂ => (Z.mult ρ : ℝ))]
    · push_cast; rfl
    · intro x hx; exact ((Set.Finite.mem_toFinset _).mp hx).1
  have hN2 : (Z.N (2 * T) (2 * T + D0 T) : ℝ) = ∑ ρ ∈ s2, (Z.mult (ρ : ℂ) : ℝ) := by
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin2, hs2,
      Finset.sum_subtype_of_mem (f := fun ρ : ℂ => (Z.mult ρ : ℝ))]
    · push_cast; rfl
    · intro x hx; exact ((Set.Finite.mem_toFinset _).mp hx).1
  have hmem1 : ∀ ρ ∈ s1, T - Real.sqrt T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T := by
    intro ρ hρ
    rw [hs1, Finset.mem_subtype, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  have hmem2 : ∀ ρ ∈ s2, 2 * T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 2 * T + Real.sqrt T := by
    intro ρ hρ
    rw [hs2, Finset.mem_subtype, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have := (hmem1 ρ h1).2; have := (hmem2 ρ h2).1; linarith
  have hunion : ∀ ρ ∈ s1 ∪ s2, (T - Real.sqrt T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T)
      ∨ (2 * T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 2 * T + Real.sqrt T) := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · exact Or.inl (hmem1 ρ h)
    · exact Or.inr (hmem2 ρ h)
  have h := boundary_count_le hLC hT (s1 ∪ s2) hunion
  rw [Finset.sum_union hdisj] at h
  unfold Assembly.NII
  push_cast
  rw [hN1, hN2]
  exact h
theorem eventually_theta0_le (P : Params) (hP : P.Valid) {A₀ R : ℝ} (hA₀ : 1 ≤ A₀)
    (C₁ : ℝ → ℝ) (hC₁ : ∀ T, 0 ≤ C₁ T) (hC₁R : ∀ᶠ T in atTop, C₁ T ≤ 2 * R) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      theta0 A₀ (Real.exp (P.L T / 4) * C₁ T) T ≤ C * l T * T ^ (P.lam / 2 - 1) := by
  refine ⟨32 * A₀ * R ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, hC₁R] with T hT hR
  exact theta0_le P hP hT (by linarith) (hC₁ T) hR
theorem eventually_NII_le (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ C : ℝ, ∀ᶠ T in atTop, (Assembly.NII Z T : ℝ) ≤ C * Real.sqrt T * l T := by
  refine ⟨6 * A₀, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have h1 := NII_le Z hA₀ hloc hT
  have h2 := log_four_mul_le_two_mul_l hT
  have : 0 ≤ 3 * A₀ * Real.sqrt T := by
    have := Real.sqrt_nonneg T; nlinarith
  nlinarith
end Export
end Tail
end Zeta23
end
end

-- Zeta23.ThmD.ZeroSideD
section
noncomputable section
open Filter Complex Real Set MeasureTheory
namespace Zeta23
namespace ThmD
variable {P : Params}
theorem atD_phiHat (hP : P.Valid) (T : ℝ) :
    (P.atD T).phiHat T = AdmWindow.vHat (P.phiD T) := by
  show AdmWindow.vHat ((P.atD T).phi T) = _
  rw [Params.atD_phi_valid T hP]
theorem atD_a_eq_av (hP : P.Valid) (T : ℝ) :
    (P.atD T).a T = AdmWindow.av (P.phiD T) (P.L T) := by
  rw [Params.atD_a T hP]; rfl
lemma tendsto_L (hP : P.Valid) : Tendsto P.L atTop atTop := by
  have h : Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  exact (h.const_mul_atTop hP.lam_pos).congr fun T => by simp [Params.L, l]
lemma eventually_w8 (hP : P.Valid) : ∀ᶠ T in atTop, 8 * P.w ≤ P.L T :=
  (tendsto_L hP).eventually_ge_atTop _
lemma eventually_w4pi (hP : P.Valid) : ∀ᶠ T in atTop, 4 * π * P.w ≤ P.L T :=
  (tendsto_L hP).eventually_ge_atTop _
theorem aD_range_of (hP : P.Valid) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) (h4π : 4 * π * P.w ≤ P.L T) :
    1 / 2 ≤ (P.atD T).a T ∧ (P.atD T).a T ≤ 1 := by
  have hW := admWindow_params hP h8
  rw [atD_a_eq_av hP]
  refine ⟨?_, hW.av_le_one⟩
  calc (1 : ℝ) / 2 ≤ AdmWindow.bv (P.phiD T) (P.L T) :=
        bv_phiD_ge_half hP.taper hP.lam_pos hP.lam_le_one hP.one_le_w h8 h4π
    _ ≤ AdmWindow.av (P.phiD T) (P.L T) := hW.bv_le_av
theorem eventually_aD_range {P : Params} (hP : P.Valid) :
    ∀ᶠ T in atTop, 1 / 2 ≤ (P.atD T).a T ∧ (P.atD T).a T ≤ 1 := by
  filter_upwards [eventually_w8 hP, eventually_w4pi hP] with T h8 h4π
  exact aD_range_of hP h8 h4π
def C1D (P : Params) (T : ℝ) : ℝ := ∫ u, |deriv (deriv (P.phiD T)) u|
lemma C1D_nonneg (P : Params) (T : ℝ) : 0 ≤ C1D P T :=
  integral_nonneg fun _ => abs_nonneg _
lemma C1D_le (hP : P.Valid) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) : C1D P T ≤ cDT P.ϱ P.lam := by
  have hW := admWindow_params hP h8
  have h1 : C1D P T ≤ cDT P.ϱ P.lam / P.w := hW.l1_deriv2
  have hc : 0 ≤ cDT P.ϱ P.lam := hW.c_nonneg
  have hw := hP.one_le_w
  exact h1.trans (div_le_self hc hw)
theorem hdecayD (hP : P.Valid) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) (r y : ℝ) (hy : |y| ≤ 1 / 2)
    (hz : (r : ℂ) - I * y ≠ 0) :
    ‖(P.atD T).phiHat T (r - I * y)‖
      ≤ Real.exp ((P.atD T).L T / 4) * C1D P T / ‖(r : ℂ) - I * y‖ ^ 2 := by
  have hW := admWindow_params hP h8
  have hL : 0 ≤ P.L T := hW.L_pos.le
  rw [atD_phiHat hP, Params.atD_L, le_div_iff₀ (by positivity)]
  refine le_trans (hW.norm_vHat_mul_sq_le _) ?_
  unfold C1D
  gcongr
  have him : ((r : ℂ) - I * y).im = -y := by simp
  rw [him, abs_neg]
  nlinarith
end ThmD
end Zeta23
end
end

-- Zeta23.Defs.Counting
section
open Set
noncomputable section
namespace Zeta23.ZeroConfig
variable (Z : ZeroConfig) (T₁ T₂ : ℝ)
lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂
end Zeta23.ZeroConfig
end
end

-- Zeta23.Assembly
section
noncomputable section
open Matrix Finset RHLinalg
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
lemma frobSq_eq_sum_norm_sq (A : Matrix n n 𝕜) : frobSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold frobSq
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, map_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
lemma frobSq_eq_norm_sq (A : Matrix n n 𝕜) : frobSq A = ‖A‖ ^ 2 := by
  rw [frobSq_eq_sum_norm_sq, frobenius_norm_def]
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
lemma frobSq_nonneg (A : Matrix n n 𝕜) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum_norm_sq]; positivity
lemma norm_eq_sqrt_frobSq (A : Matrix n n 𝕜) : ‖A‖ = Real.sqrt (frobSq A) := by
  rw [frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
lemma frobSq_sub_le (G E : Matrix n n 𝕜) :
    frobSq (G - E) ≤ (Real.sqrt (frobSq G) + Real.sqrt (frobSq E)) ^ 2 := by
  rw [frobSq_eq_norm_sq, ← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le G E) 2
end Frob
section MatrixLevel2
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end MatrixLevel2
section HF
open Real
def c₀ : ℝ := 2 * Real.log 2 - 1
lemma c₀_pos : 0 < c₀ := by
  have := Real.log_two_gt_d9; unfold c₀; linarith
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
lemma tendsto_l_atTop : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
lemma eventually_l_pos : ∀ᶠ T in atTop, 0 < l T := tendsto_l_atTop.eventually_gt_atTop 0
lemma log_eq_l_add {T : ℝ} (hT : 0 < T) : Real.log T = l T + Real.log (2 * π) := by
  rw [l, Real.log_div hT.ne' (by positivity)]; ring
lemma eventually_log_le_two_l : ∀ᶠ T in atTop, Real.log T ≤ 2 * l T := by
  filter_upwards [tendsto_l_atTop.eventually_ge_atTop (Real.log (2 * π)), eventually_gt_atTop 0]
    with T h1 h2
  rw [log_eq_l_add h2]; linarith
lemma eventually_log_nonneg : ∀ᶠ T in atTop, 0 ≤ Real.log T :=
  Real.tendsto_log_atTop.eventually_ge_atTop 0
lemma tendsto_Tl_atTop : Tendsto (fun T => T * l T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_l_atTop
lemma isLittleO_sqrt_mul_l_Tl : (fun T => Real.sqrt T * l T) =o[atTop] fun T => T * l T := by
  refine (isLittleO_iff).2 fun c hc => ?_
  filter_upwards [eventually_ge_atTop ((c⁻¹) ^ 2), eventually_l_pos, eventually_gt_atTop 0]
    with T hT hl hT0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have hs : c⁻¹ ≤ Real.sqrt T := by
    rw [show c⁻¹ = Real.sqrt ((c⁻¹) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hT
  have h1 : 1 ≤ c * Real.sqrt T := by
    have := mul_le_mul_of_nonneg_left hs hc.le; rwa [mul_inv_cancel₀ hc.ne'] at this
  have h2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h3 : Real.sqrt T ≤ c * T := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg T)]
  calc Real.sqrt T * l T ≤ c * T * l T := mul_le_mul_of_nonneg_right h3 hl.le
    _ = c * (T * l T) := by ring
lemma tendsto_rpow_halflam_sub_one (P : Params) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => T ^ (-(1 - P.lam / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  simpa [neg_sub] using this
lemma tendsto_theta_over_L (P : Params) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_halflam_sub_one P hlam1
  have h2 : (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) =ᶠ[atTop]
      fun T => P.lam⁻¹ * T ^ (P.lam / 2 - 1) := by
    filter_upwards [eventually_l_pos] with T hl
    simp only [Params.L]; field_simp
  rw [tendsto_congr' h2]
  simpa using h1.const_mul P.lam⁻¹
end Growth
section Windows
open Set
variable (Z : ZeroConfig)
lemma window_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.window a c = Z.window a b ∪ Z.window b c := by
  ext ρ
  simp only [ZeroConfig.window, mem_inter_iff, mem_setOf_eq, mem_union]
  constructor
  · rintro ⟨h, h1, h2⟩
    by_cases hb : ρ.im ≤ b
    · exact Or.inl ⟨h, h1, hb⟩
    · exact Or.inr ⟨h, lt_of_not_ge hb, h2⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, h1, h2.trans hbc⟩
    · exact ⟨h, lt_of_le_of_lt hab h1, h2⟩
lemma window_disjoint (a b c : ℝ) : Disjoint (Z.window a b) (Z.window b c) := by
  rw [Set.disjoint_left]
  rintro ρ ⟨_, _, h2⟩ ⟨_, h1, _⟩
  exact absurd h1 (not_lt.2 h2)
theorem N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.N a c = Z.N a b + Z.N b c := by
  unfold ZeroConfig.N
  rw [window_union Z hab hbc, finsum_mem_union (window_disjoint Z a b c)
    (Z.window_finite a b) (Z.window_finite b c)]
variable (T : ℝ)
lemma D0_nonneg : 0 ≤ D0 T := Real.sqrt_nonneg _
variable {T}
theorem NIprime_eq (hT : 0 ≤ T) : Z.NIprime T = Z.N T (2 * T) + NII Z T := by
  unfold ZeroConfig.NIprime NII
  have h0 := D0_nonneg T
  rw [N_add Z (b := T) (by linarith) (by linarith), N_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  ring
end Windows
section FixedTConcrete
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
variable {Z P T}
lemma hat_add {m : Type*} (M N : Matrix m m ℂ) : P.hat T (M + N) = P.hat T M + P.hat T N := by
  simp [Params.hat, smul_add]
end FixedTConcrete
section Main
open Filter Asymptotics Topology
end Main
section MainBC
open Filter Asymptotics Topology
variable {m : Type*} [Fintype m]
lemma d_le (P : Params) {T : ℝ} (h : 0 ≤ P.L T * T / (2 * Real.pi)) :
    (P.d T : ℝ) ≤ P.L T * T / (2 * Real.pi) := Nat.floor_le h
end MainBC
section CalE
open Filter Topology Real
end CalE
end Assembly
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
structure RiemannVonMangoldtChi (q : ℕ) (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
section PXcUnfold
end PXcUnfold
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.AssemblyQ
section
open Filter Asymptotics Topology Real
noncomputable section
namespace Zeta23
namespace ThmE
open Assembly
def cq (q : ℕ) : ℝ := Real.log q + Assembly.c₀
lemma cq_pos {q : ℕ} (hq : 1 ≤ q) : 0 < cq q :=
  add_pos_of_nonneg_of_pos (Real.log_nonneg (by exact_mod_cast hq)) c₀_pos
lemma ell1q_eq {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) : ell1q q T = l T + cq q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  unfold ell1q cq Assembly.c₀ l
  rw [show (q : ℝ) * T / (2 * Real.pi) = (q : ℝ) * (T / (2 * Real.pi)) by ring,
    Real.log_mul hq0.ne' (by positivity)]
  ring
section Lam1q
variable (P : Params) {q : ℕ} {T : ℝ}
end Lam1q
section GrowthQ
variable (q : ℕ) (Z : ZeroConfig)
lemma eventually_N_ge_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ (Z.N T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, h⟩ := hR.main
  filter_upwards [eventually_ge_atTop T₀, eventually_log_le_two_l, eventually_log_nonneg,
    eventually_l_pos, eventually_ge_atTop (16 * π * |C|), eventually_gt_atTop 0]
    with T hT hlog hlog0 hl hTC hT0
  have h1 := (abs_le.mp (h T hT)).1
  have hc := cq_pos hq
  have hℓ : l T ≤ ell1q q T := by rw [ell1q_eq hq hT0]; linarith
  have h2 : -(C * Real.log T) ≥ -(|C| * (2 * l T)) := by
    have : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    nlinarith [abs_nonneg C]
  have h3 : T / (2 * π) * l T ≤ T / (2 * π) * ell1q q T :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h4 : 2 * |C| * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg C, Real.pi_pos]
  have h5 : T / (2 * π) * l T = 2 * (T * l T / (4 * π)) := by ring
  linarith
lemma tendsto_N_atTop_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) :
    Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_N_ge_chi q Z hq hR)
    (tendsto_Tl_atTop.atTop_div_const (by positivity))
lemma isLittleO_N_of_isLittleO_Tl_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun T => T * l T) : f =o[atTop] fun T => (Z.N T (2 * T) : ℝ) := by
  refine hf.trans_isBigO (IsBigO.of_bound (4 * π) ?_)
  filter_upwards [eventually_N_ge_chi q Z hq hR, eventually_ge_atTop 0, eventually_l_pos]
    with T h hT hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4 * π)
  calc T * l T = 4 * π * (T * l T / (4 * π)) := by field_simp
    _ ≤ 4 * π * (Z.N T (2 * T) : ℝ) := this
end GrowthQ
section UnitsChi
open Assembly
variable (P : Params) (κ q : ℕ) (c : ℕ → ℂ)
end UnitsChi
section MainChi
open Assembly Filter Asymptotics Topology
end MainChi
section MainBCChi
open Assembly Filter Asymptotics Topology
end MainBCChi
end ThmE
end Zeta23
end
end

-- Zeta23.ThmDE.ZeroSide
section
noncomputable section
open Filter Complex Real Set MeasureTheory
namespace Zeta23
namespace ThmDE
open ThmD ThmE
variable {P : Params}
theorem eventually_tailPackageD_of_localCount (Z : ZeroConfig) {P : Params} (hP : P.Valid)
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ θ₀ : ℝ → ℝ, (∀ᶠ T in atTop, Assembly.TailInputs Z (P.atD T) T (θ₀ T)) ∧
      ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1) := by
  refine ⟨fun T => Tail.theta0 A₀ (Real.exp (P.L T / 4) * C1D P T) T, ?_, ?_⟩
  · have hL2 : ∀ᶠ T in atTop, 2 ≤ P.L T := (tendsto_L hP).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop Tail.T₀, hL2, eventually_w8 hP, eventually_w4pi hP]
      with T hT hL h8 h4π
    have HT : Tail.TailHyp Z (P.atD T) T A₀ (C1D P T) :=
      { hT := hT, hL := hL, hA₀ := hA₀, hloc := hloc, hC₁ := C1D_nonneg P T,
        hdecay := fun r y hy hz => hdecayD hP h8 r y hy hz }
    have ha : 0 < (P.atD T).a T := by linarith [(aD_range_of hP h8 h4π).1]
    exact HT.tailInputs ha (fun z => GzGp.phiHat_conj _ T z)
  · exact Tail.eventually_theta0_le P hP hA₀ (C1D P) (C1D_nonneg P) (R := cDT P.ϱ P.lam / 2)
      ((eventually_w8 hP).mono fun T h8 => by linarith [C1D_le hP h8])
end ThmDE
end Zeta23
end
end

-- Zeta23.Assembly.SeamMult
section
open RHLinalg
noncomputable section
namespace Zeta23
namespace Assembly
variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
theorem ctr_sub_frobSq_perturb {Ghat Ahat Ehat : Matrix n n 𝕜} (c : ℝ) (hc : 0 ≤ c)
    (hGAE : Ghat = Ahat + Ehat) {B : ℝ} (hB : 0 ≤ B)
    (htrE : |rtrace Ehat| ≤ B) (hfrE : frobSq Ehat ≤ B ^ 2) :
    c * rtrace Ghat - frobSq Ghat - B * (c + 2 * Real.sqrt (frobSq Ghat) + B)
      ≤ c * rtrace Ahat - frobSq Ahat := by
  have hA : Ahat = Ghat - Ehat := by rw [hGAE]; abel
  have htr : rtrace Ahat = rtrace Ghat - rtrace Ehat := by rw [hA, rtrace_sub]
  have hsqE : Real.sqrt (frobSq Ehat) ≤ B := Real.sqrt_le_iff.mpr ⟨hB, hfrE⟩
  have hsqG : 0 ≤ Real.sqrt (frobSq Ghat) := Real.sqrt_nonneg _
  have hfrA : frobSq Ahat ≤ (Real.sqrt (frobSq Ghat) + B) ^ 2 := by
    rw [hA]
    refine (frobSq_sub_le Ghat Ehat).trans ?_
    gcongr
  have habs := abs_le.mp htrE
  have hGsq : Real.sqrt (frobSq Ghat) ^ 2 = frobSq Ghat := Real.sq_sqrt (frobSq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left habs.1 hc, sq_nonneg (Real.sqrt (frobSq Ghat) + B)]
variable {Z : ZeroConfig} {P : Params} {T : ℝ}
end Assembly
end Zeta23
end
end

-- Zeta23.Statement
section
open scoped BigOperators ComplexConjugate
open Complex Set
noncomputable section
namespace Zeta23
def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat
structure ZetaSeam : Prop where
  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ
  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)
  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ
  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite
def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window
section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)
end seam_rfl
lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2
end Zeta23
end
end

-- Zeta23.Statement.Seam
section
open Complex Set Filter Topology
noncomputable section
namespace Zeta23
lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt
lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1
lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top
theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega
lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  ·
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩
theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩
theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩
end Zeta23
end
end

-- Zeta23.ZetaReflect
section
open Complex
open scoped ComplexConjugate
namespace Zeta23
private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp
theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]
private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h
private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2
theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']
theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _
private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)
private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩
private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos
private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3
theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]
theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  ·
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]
end Zeta23
end

-- Zeta23.Statement.SeamClosed
section
noncomputable section
namespace Zeta23
theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect
def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam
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
def LZeros (hs : LSeam χ) : ZeroConfig where
  carrier := {ρ | IsNontrivialZeroL χ ρ}
  mult := zeroMultL χ
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window
section seam_rfl
variable (hs : LSeam χ) (T₁ T₂ : ℝ)
end seam_rfl
variable (χ)
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.SeamL
section
open Complex Set Filter Topology DirichletCharacter
open scoped ComplexConjugate
noncomputable section
namespace Zeta23
namespace ThmE
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
lemma ne_one_of_primitive (hq : 1 < q) (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [DirichletCharacter.IsPrimitive, h, conductor_one] at hprim
  omega
omit [NeZero q] in
lemma inv_ne_one (hχ1 : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  simpa [inv_eq_one] using hχ1
lemma LFunction_two_ne_zero (hχ1 : χ ≠ 1) : χ.LFunction 2 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
lemma LFunction_analyticOnNhd (hχ1 : χ ≠ 1) : AnalyticOnNhd ℂ χ.LFunction univ :=
  (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
private lemma LFunction_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj ((χ⁻¹).LFunction s) = χ.LFunction (conj s) := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ hs']
  unfold LSeries
  calc (starRingEnd ℂ) (∑' n, LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n)
      = ∑' n, star (LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n) := tsum_star
    _ = ∑' n, LSeries.term (fun x : ℕ => χ (x : ZMod q)) ((starRingEnd ℂ) s) n := by
        congr 1
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [LSeries.term]
        · have harg : ((n : ℂ)).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Ne.symm Real.pi_ne_zero
          have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
            have h := Complex.cpow_conj (n : ℂ) s harg
            rwa [Complex.conj_natCast] at h
          have hcoef : star ((χ⁻¹) ((n : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
            have h := MulChar.star_apply' χ ((n : ℕ) : ZMod q)
            have h2 := congrArg star h
            rw [star_star] at h2
            exact h2.symm
          simp only [LSeries.term, hn.ne', if_false, star_div₀]
          rw [hcoef]
          simp only [← starRingEnd_apply]
          rw [hpow]
theorem LFunction_conj (hχ1 : χ ≠ 1) (s : ℂ) :
    χ.LFunction (conj s) = conj ((χ⁻¹).LFunction s) := by
  have hL : AnalyticOnNhd ℂ χ.LFunction univ := LFunction_analyticOnNhd hχ1
  have hLt : AnalyticOnNhd ℂ (fun z => conj ((χ⁻¹).LFunction (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd : DifferentiableAt ℂ (χ⁻¹).LFunction (conj z) :=
      (differentiable_LFunction (inv_ne_one hχ1)) _
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : χ.LFunction =ᶠ[nhds (2 : ℂ)] (fun z => conj ((χ⁻¹).LFunction (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    rw [LFunction_conj_of_one_lt_re (show (1:ℝ) < ((starRingEnd ℂ) z).re by simpa using hz),
      Complex.conj_conj]
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hLt isPreconnected_univ
    (mem_univ (2 : ℂ)) hagree
  have := heq (mem_univ (conj s))
  simpa using this
theorem analyticOrderAt_LFunction_conj (hχ1 : χ ≠ 1) (w : ℂ) :
    analyticOrderAt χ.LFunction (conj w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hcong : (fun z => conj ((χ⁻¹).LFunction (conj z))) =ᶠ[nhds (conj w)] χ.LFunction := by
    filter_upwards with z
    rw [show z = conj (conj z) from (Complex.conj_conj z).symm, LFunction_conj hχ1 (conj z)]
    simp
  calc analyticOrderAt χ.LFunction (conj w)
      = analyticOrderAt (fun z => conj ((χ⁻¹).LFunction (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt (χ⁻¹).LFunction w := Zeta23.analyticOrderAt_conj_conj _ _
omit [NeZero q] in
lemma gammaFactor_analyticAt {w : ℂ} (h0 : 0 < w.re) :
    AnalyticAt ℂ (gammaFactor χ) w ∧ gammaFactor χ w ≠ 0 := by
  have key : ∀ a : ℂ, 0 < (w + a).re → AnalyticAt ℂ (fun z => Gammaℝ (z + a)) w ∧
      Gammaℝ (w + a) ≠ 0 := by
    intro a ha
    constructor
    · have hπ : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + a) / 2)) w := by
        rw [analyticAt_iff_eventually_differentiableAt]
        filter_upwards with z
        exact (((differentiableAt_id.add_const a).neg).div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hΓ : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma ((z + a) / 2)) w := by
        rw [analyticAt_iff_eventually_differentiableAt]
        have hopen : IsOpen {z : ℂ | 0 < (z + a).re} := by
          have : Continuous fun z : ℂ => (z + a).re :=
            Complex.continuous_re.comp (continuous_add_const a)
          exact isOpen_lt continuous_const this
        filter_upwards [hopen.mem_nhds ha] with z hz
        have hd : DifferentiableAt ℂ Complex.Gamma ((z + a) / 2) := by
          refine Complex.differentiableAt_Gamma _ fun m => ?_
          intro h
          have h2 : z + a = -2 * (m : ℂ) := by
            rw [div_eq_iff (two_ne_zero (α := ℂ))] at h
            rw [h]; ring
          have h3 : (z + a).re = -2 * (m : ℝ) := by
            rw [h2]
            simp [Complex.mul_re]
          rw [h3] at hz
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        exact hd.comp z ((differentiableAt_id.add_const a).div_const 2)
      have := hπ.mul hΓ
      refine this.congr ?_
      filter_upwards with z
      simp [Complex.Gammaℝ_def]
    · exact Complex.Gammaℝ_ne_zero_of_re_pos ha
  rcases χ.even_or_odd with he | ho
  · have h := key 0 (by simpa using h0)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [he.gammaFactor_def]
    · simpa [he.gammaFactor_def] using h.2
  · have h := key 1 (by simp only [Complex.add_re, Complex.one_re]; linarith)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [ho.gammaFactor_def]
    · simpa [ho.gammaFactor_def] using h.2
lemma completed_eq_gamma_mul_L (hq : 1 < q) {w : ℂ} (h0 : 0 < w.re) :
    completedLFunction χ =ᶠ[nhds w] gammaFactor χ * χ.LFunction := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds h0] with z hz
  have hγ : gammaFactor χ z ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · simpa [he.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos hz
    · have h1 : 0 < (z + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith [hz]
      simpa [ho.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos h1
  have hL := LFunction_eq_completed_div_gammaFactor χ z (Or.inr (by omega : q ≠ 1))
  show completedLFunction χ z = gammaFactor χ z * χ.LFunction z
  rw [hL]
  field_simp
theorem rootNumber_ne_zero (hq : 1 < q) (hprim : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  intro hW
  have hχ1 := ne_one_of_primitive hq hprim
  have hFE := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [hW] at hFE
  simp only [mul_zero, zero_mul] at hFE
  have h2 : completedLFunction χ 2 = 0 := by
    have : (1 : ℂ) - (-1) = 2 := by ring
    rwa [this] at hFE
  have hγL := (completed_eq_gamma_mul_L (χ := χ) hq
    (show (0:ℝ) < (2:ℂ).re by norm_num)).self_of_nhds
  rw [h2, Pi.mul_apply] at hγL
  have hγ := (gammaFactor_analyticAt (χ := χ) (show (0:ℝ) < (2:ℂ).re by norm_num)).2
  have hL2 := LFunction_two_ne_zero hχ1
  rcases mul_eq_zero.mp hγL.symm with h | h
  · exact hγ h
  · exact hL2 h
theorem analyticOrderAt_LFunction_one_sub (hq : 1 < q) (hprim : χ.IsPrimitive)
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt χ.LFunction (1 - w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hχ1' := inv_ne_one hχ1
  have h0' : 0 < (1 - w).re := by simp [Complex.sub_re]; linarith
  set e : ℂ → ℂ := fun z => (q : ℂ) ^ (z - 1/2) * rootNumber χ with he
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hean : ∀ z : ℂ, AnalyticAt ℂ e z := by
    intro z
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with x
    exact ((differentiableAt_id.sub_const _).const_cpow (Or.inl hqC)).mul_const _
  have hene : ∀ z : ℂ, e z ≠ 0 := fun z => mul_ne_zero
    (by rw [Complex.cpow_def_of_ne_zero hqC]; exact Complex.exp_ne_zero _)
    (rootNumber_ne_zero hq hprim)
  have hLΛ : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ {z : ℂ}, 0 < z.re →
      analyticOrderAt (completedLFunction ψ) z = analyticOrderAt ψ.LFunction z := by
    intro ψ hψ z hz
    rw [analyticOrderAt_congr (completed_eq_gamma_mul_L (χ := ψ) hq hz)]
    obtain ⟨hγan, hγne⟩ := gammaFactor_analyticAt (χ := ψ) hz
    have hLan : AnalyticAt ℂ ψ.LFunction z := (differentiable_LFunction hψ).analyticAt z
    simp only [analyticOrderAt_mul hγan hLan, hγan.analyticOrderAt_eq_zero.mpr hγne, zero_add]
  have hev : (completedLFunction χ ∘ fun z : ℂ => 1 - z) =ᶠ[nhds w]
      e * completedLFunction χ⁻¹ := by
    filter_upwards with z
    show completedLFunction χ (1 - z) = e z * completedLFunction χ⁻¹ z
    rw [hprim.completedLFunction_one_sub z, he]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]; simp
    rw [this]; simp
  have hΛan : AnalyticAt ℂ (completedLFunction χ⁻¹) w :=
    (differentiable_completedLFunction hχ1').analyticAt w
  calc analyticOrderAt χ.LFunction (1 - w)
      = analyticOrderAt (completedLFunction χ) (1 - w) := (hLΛ χ hχ1 h0').symm
    _ = analyticOrderAt (completedLFunction χ ∘ fun z : ℂ => 1 - z) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (e * completedLFunction χ⁻¹) w := analyticOrderAt_congr hev
    _ = analyticOrderAt (completedLFunction χ⁻¹) w := by
        simp only [analyticOrderAt_mul (hean w) hΛan,
          (hean w).analyticOrderAt_eq_zero.mpr (hene w), zero_add]
    _ = analyticOrderAt (χ⁻¹).LFunction w := hLΛ χ⁻¹ hχ1' h0
theorem L_mult_reflect (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → zeroMultL χ (reflect ρ) = zeroMultL χ ρ := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hχ1 := ne_one_of_primitive hq hprim
  have hrefl_eq : reflect ρ = 1 - conj ρ := rfl
  have hc0 : 0 < (conj ρ).re := by rwa [Complex.conj_re]
  have hc1 : (conj ρ).re < 1 := by rwa [Complex.conj_re]
  unfold zeroMultL
  rw [hrefl_eq, analyticOrderAt_LFunction_one_sub hq hprim hc0 hc1,
    analyticOrderAt_LFunction_conj (χ := χ⁻¹) (inv_ne_one hχ1) ρ, inv_inv]
theorem L_reflect_zero (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → IsNontrivialZeroL χ (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hχ1 := ne_one_of_primitive hq hprim
  refine ⟨?_, ?_, ?_⟩
  ·
    have hLconj : (χ⁻¹).LFunction (conj ρ) = 0 := by
      have := LFunction_conj (inv_ne_one hχ1) ρ
      rw [inv_inv] at this
      rw [this, hzero, map_zero]
    have hΛ : completedLFunction χ⁻¹ (conj ρ) = 0 := by
      have hγL := (completed_eq_gamma_mul_L (χ := χ⁻¹) hq
        (show 0 < (conj ρ).re by rwa [Complex.conj_re])).self_of_nhds
      rw [hγL, Pi.mul_apply, hLconj, mul_zero]
    have hFE := hprim.completedLFunction_one_sub (conj ρ)
    rw [hΛ, mul_zero] at hFE
    have hre : 0 < (1 - conj ρ).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    have hγL := (completed_eq_gamma_mul_L (χ := χ) hq hre).self_of_nhds
    rw [hFE, Pi.mul_apply] at hγL
    have hγ := (gammaFactor_analyticAt (χ := χ) hre).2
    have hrefl : reflect ρ = 1 - conj ρ := rfl
    rw [hrefl]
    rcases mul_eq_zero.mp hγL.symm with h | h
    · exact absurd h hγ
    · exact h
  · show 0 < (reflect ρ).re
    simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · show (reflect ρ).re < 1
    simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
theorem LSeam_one_le_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → 1 ≤ zeroMultL χ ρ := by
  intro ρ h
  have hχ1 := ne_one_of_primitive hq hprim
  have han : AnalyticAt ℂ χ.LFunction ρ := LFunction_analyticOnNhd hχ1 ρ (mem_univ ρ)
  have hne0 : analyticOrderAt χ.LFunction ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
    refine (LFunction_analyticOnNhd hχ1).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ (2 : ℂ)) (mem_univ ρ) ?_
    rw [(LFunction_analyticOnNhd hχ1 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
      (LFunction_two_ne_zero hχ1)]
    exact ENat.zero_ne_top
  unfold zeroMultL
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega
theorem LSeam_finite_window (hq : 1 < q) (hprim : χ.IsPrimitive) (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZeroL χ ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hloc : ∀ z : ℂ, ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | χ.LFunction ρ = 0}).Finite := by
    intro z
    rcases (LFunction_analyticOnNhd hχ1).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with hzero | hcod
    · exact absurd (hzero (mem_univ (2 : ℂ))) (LFunction_two_ne_zero hχ1)
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z (mem_univ z)
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs0⟩
      exact ⟨hst, mem_univ s, by simpa using hs0⟩
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using hloc
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | χ.LFunction ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.1⟩
theorem LSeam_of (hq : 1 < q) (hprim : χ.IsPrimitive) : LSeam χ :=
  ⟨LSeam_one_le_mult hq hprim, L_reflect_zero hq hprim, L_mult_reflect hq hprim,
    LSeam_finite_window hq hprim⟩
end ThmE
end Zeta23
end
end


-- Own.TailH1
section
noncomputable section
open Filter Real ZetaZeros Zeta23 Zeta23.ThmD Zeta23.ThmE Zeta23.Assembly
open RHLinalg Topology Asymptotics MeasureTheory
open scoped Classical Matrix ComplexConjugate ArithmeticFunction BigOperators

namespace OMA.P_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1

private lemma gapConfig {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) :
    ∃ Z : ZeroConfig, Z.carrier = {z | χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1} ∧
      Z.mult = analyticOrderNatAt χ.LFunction := by
  rcases Nat.eq_or_lt_of_le (NeZero.pos q) with h | h
  · subst q
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact ⟨zetaZeroConfig, rfl, rfl⟩
  · exact ⟨ThmE.LZeros (ThmE.LSeam_of h hp), rfl, rfl⟩

private lemma phiD_eq_g {band T : ℝ} (hb0 : 0 < band) (hb1 : band < 1) (u : ℝ) :
    let P := paramsOf stdProfile band
    (P.atD T).phi T u = √(cos (√2 * u / log (T / (2 * π)))) *
      smoothTransition (band * log (T / (2 * π)) / 2 - |u|) := by
  intro P
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile hb0 hb1.le
  rw [Params.atD_phi_valid T hP]
  unfold Params.phiD ThmD.phiD Params.L Zeta23.l
  change √(cos (√2 * band * (u / (band * log (T / (2 * π)))))) *
      smoothTransition ((band * log (T / (2 * π)) / 2 - |u|) / 1) = _
  rw [div_one]
  congr 2
  field_simp [hb0.ne']

set_option maxHeartbeats 3000000 in
theorem leafH1 : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro q _ χ hχ f hr band hb0 hb1 ε hε
  obtain ⟨Z, hZ, hM⟩ := gapConfig χ hχ
  have hw (x y : ℝ) : Z.window x y = nontrivialZeros f x y := by
    unfold ZeroConfig.window
    rw [hZ]
    ext z
    simp [nontrivialZeros, f, and_assoc]
  have hn (x y : ℝ) : Z.N x y = N f x y := by
    unfold ZeroConfig.N N Complex.zeroCountOn
    rw [hw, hM]
  have hv : RiemannVonMangoldtChi q Z := by
    constructor
    · simp only [hn]; exact hr.1
    · simp only [hn]; exact hr.2
  have hq : 1 ≤ q := NeZero.pos q
  let P := paramsOf stdProfile band
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile hb0 hb1.le
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  have ha := eventually_aD_range hP
  obtain ⟨A₀, hA₀, hloc⟩ := hv.local_count
  obtain ⟨θ₀, hTail, Cθ, hθ⟩ := ThmDE.eventually_tailPackageD_of_localCount Z hP hA₀ hloc
  set N_fn : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ) with hNdef
  let aT (T : ℝ) := (P.atD T).a T
  set B_fn : ℝ → ℝ := fun T => θ₀ T / (aT T * P.L T) with hBdef
  have hB_tendsto : Tendsto B_fn atTop (𝓝 0) := by
    have hup : Tendsto (fun T => 2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) atTop (𝓝 0) := by
      simpa using (tendsto_theta_over_L P hlam.1 hlam.2).const_mul (2 * |Cθ|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hTail, ha, eventually_l_pos] with T hTl ha2 hl
      have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
      exact div_nonneg hTl.theta_nonneg (by nlinarith [ha2.1])
    · filter_upwards [hTail, ha, eventually_l_pos, hθ, eventually_gt_atTop (0 : ℝ)]
        with T hTl ha2 hl hθT hT0
      have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
      have hapos' : 0 < aT T := by linarith [ha2.1]
      simp only [hBdef]
      rw [div_le_iff₀ (mul_pos hapos' hLpos)]
      calc θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1) := hθT
        _ ≤ |Cθ| * l T * T ^ (P.lam / 2 - 1) := by gcongr; exact le_abs_self _
        _ = |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) * P.L T := by field_simp
        _ ≤ (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (aT T * P.L T) := by
          have : |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) * P.L T =
              (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (1 / 2 * P.L T) := by ring
          rw [this]; gcongr; exact ha2.1
  have hsqrt_eps : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  filter_upwards [hTail, ha, hB_tendsto.eventually (gt_mem_nhds hsqrt_eps),
    (tendsto_N_atTop_chi q Z hq hv).eventually_ge_atTop 1, eventually_l_pos]
    with T hTl ha2 hBsm hN1 hl
  have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
  have hapos : 0 < (P.atD T).a T := by linarith [ha2.1]
  have hphi : (P.atD T).phi T = fun u => √(cos (√2 * u / log (T / (2 * π)))) *
      smoothTransition (band * log (T / (2 * π)) / 2 - |u|) := by
    ext u; exact phiD_eq_g hb0 hb1 u
  have hn2_eq : (band * log (T / (2 * π))) *
      ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2 =
      (P.atD T).a T * (P.atD T).L T ^ 2 := by
    have hphi' : ∀ u : ℝ, √(cos (√2 * u / log (T / (2 * π)))) *
        smoothTransition (band * log (T / (2 * π)) / 2 - |u|) = (P.atD T).phi T u :=
      fun u => (congrFun hphi u).symm
    simp_rw [hphi']
    unfold Params.a
    change P.L T * ∫ u : ℝ, (P.atD T).phi T u ^ 2 = (P.L T)⁻¹ * (∫ u : ℝ, (P.atD T).phi T u ^ 2) * P.L T ^ 2
    field_simp [hLpos.ne']
  refine ⟨by rw [hn2_eq]; positivity, ?_⟩
  obtain ⟨Bc, hBc, _, hfrE, hbE⟩ := hTl.hat
  have hfr_le : RHLinalg.frobSq ((P.atD T).hat T (Z.Ez (P.atD T) T)) ≤ B_fn T ^ 2 :=
    hfrE.trans (pow_le_pow_left₀ hBc hbE 2)
  have hB0 : 0 ≤ B_fn T := hBc.trans hbE
  have hBsq_le : B_fn T ^ 2 ≤ ε := by
    have h1 : B_fn T ^ 2 ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ hB0 hBsm.le 2
    rwa [Real.sq_sqrt hε.le] at h1
  have hB_le_N : B_fn T ^ 2 ≤ ε * (N f T (2 * T) : ℝ) := by
    rw [← hn T (2 * T)]; nlinarith [hBsq_le, hN1, hε]
  have hd_eq : (P.atD T).d T = ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊ := by
    simp only [Params.d, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]; ring_nf
  have hE_eq : RHLinalg.frobSq ((P.atD T).hat T (Z.Ez (P.atD T) T)) =
      (((band * log (T / (2 * π))) *
        ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2)⁻¹) ^ 2 *
      ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
        ∑ j : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
          ‖(∑' z : {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1},
            (analyticOrderNatAt f z : ℂ) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))) -
            ∑ᶠ z ∈ nontrivialZeros f (T - √T) (2 * T + √T),
              (analyticOrderNatAt f z : ℂ) *
                (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
                (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * j.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))‖ ^ 2 := by
    have hhat : (P.atD T).hat T (Z.Ez (P.atD T) T) =
        ((((P.atD T).a T * (P.atD T).L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez (P.atD T) T := by
      unfold Params.hat; push_cast; rfl
    have hpull : ∀ (c : ℝ) (M : Matrix (Fin ((P.atD T).d T)) (Fin ((P.atD T).d T)) ℂ),
        ∑ i, ∑ j, ‖((c : ℂ) • M) i j‖ ^ 2 = c ^ 2 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
      intro c M
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, ← Finset.mul_sum]
    rw [hn2_eq, hhat, Zeta23.Assembly.frobSq_eq_sum_norm_sq, hpull]
    congr 1
    refine Finset.sum_equiv (Fin.castOrderIso hd_eq).toEquiv (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun ki _ => ?_
    refine Finset.sum_equiv (Fin.castOrderIso hd_eq).toEquiv (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun kj _ => ?_
    rw [ZeroConfig.Ez, Matrix.sub_apply]
    unfold ZeroConfig.Gz ZeroConfig.Az ZeroConfig.Gsummand Params.phiHat paperFT gammaOf
    have htau (k : Fin ((P.atD T).d T)) : (P.atD T).tau T (k.val : ℤ) =
        T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv k).val : ℝ) / (band * log (T / (2 * π))) := by
      have hk : ((Fin.castOrderIso hd_eq).toEquiv k).val = k.val := rfl
      rw [hk]
      simp only [Params.tau, Params.hgrid, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]
      push_cast; ring
    have hZI : Z.ZIprime T = nontrivialZeros f (T - √T) (2 * T + √T) := hw (T - √T) (2 * T + √T)
    simp only [hphi, htau, hM, hZI]
    congr 3
    exact Equiv.tsum_eq (Equiv.setCongr hZ) (fun z : {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      (analyticOrderNatAt f (z : ℂ) : ℂ) *
        (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
            (T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv ki).val : ℝ) / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
        (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
            (T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv kj).val : ℝ) / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))))
  rw [← hE_eq]
  exact hfr_le.trans hB_le_N

end OMA.P_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1
end
end

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 :=
  OMA.P_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1.leafH1

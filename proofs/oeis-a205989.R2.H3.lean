import OMAReductions.R_oeis_a205989_R2
import Mathlib

-- Credit: Justin Dehorty (@jdehorty), Number Rosette.
-- Original formalization by Sudharsan Rajendiran.
-- https://doi.org/10.5281/zenodo.24490947

/-!
# Wilson's prime-weight estimates under the stated zero condition

The analytic and algebraic sections are adapted from Skyler Niedzielski's
Artin formalization, as ported by Mark Vladimir Prizmic. Original notices
are retained. Removed module boundaries and unused general definitions.
Source: https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/Artin

The Wilson argument restricts the degrees to 1 or primes, bounds the degree
and the discriminant, and specializes both endpoints at each length. The
critical-line result is a separate hypothesis here.
-/

section
-- PalomarSharedDefs.lean, adapted to a single source.
/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Shared Verbatim Definitions for ERH Palomar Bundles

Centralizes `Nat.squarefreePart`, `ERH.IsDedekindZeta`, `ERH.ExtendedRiemannHypothesis`, and the
`ArtinPrimitiveRootsConjecture` definitions in a single module with `CommCStarAlgebra ℂ` in scope
so every elaborated constant matches `Palomar/*/Challenge.lean` (`import Mathlib`) identically.
-/



namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from `s = 1`
and agrees with the Dedekind zeta series of `K` on `Re s > 1`, where that series converges.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field `K`: every zero of (the analytic
continuation of) the Dedekind zeta function `ζ_K` in the critical strip `0 < Re s < 1` has
real part `1 / 2`.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH
end

section
-- Defs.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Target 1 Layer A: Core Definitions, H3 Sieve Identity, and H4 Seam

Defines the elementary Kummer prime-splitting predicate `splitsInKummer`, the named H4 counting
interface `HooleySplittingBound`, and proves H3 (exact Möbius inclusion-exclusion over squarefree
divisors of a primorial modulus `P`).
-/



open scoped BigOperators

namespace ArtinLayerA

/-- The set of primes `p` for which `a` is a primitive root modulo `p`. -/
abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}

/-- Elementary prime-splitting condition for the Kummer field `ℚ(ζ_k, a^{1/k})`:
`p` is prime, `p ∤ a`, `k ∣ p - 1`, and `a^((p - 1) / k) ≡ 1 (mod p)`. -/
def splitsInKummer (a : ℤ) (k p : ℕ) : Prop :=
  p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ k ∣ (p - 1) ∧ (a : ZMod p) ^ ((p - 1) / k) = 1

/-- Degree `[ℚ(ζ_k, a^{1/k}) : ℚ]` of the splitting field of `X^k - a` over `ℚ`. -/
noncomputable def kummerDeg (a : ℤ) (k : ℕ) : ℕ :=
  Module.finrank ℚ (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField

lemma intCast_zmod_ne_zero_iff {a : ℤ} {p : ℕ} :
    (a : ZMod p) ≠ 0 ↔ ¬((p : ℤ) ∣ a) := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]


end ArtinLayerA
end

section
-- KummerDiscriminant.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean 4.33.1 port: specify the norm product and adjoined splitting field. -/


/-!
# Target 1 Layer B (B1): Discriminant Bound and Conductor Bridge for Kummer Fields

For `a : ℤ` (`a ≠ 0`) and `k ≥ 1`, let `K_k = (X^k - C (a : ℚ)).SplittingField`.
Using Mathlib's different-ideal / conductor identity (`conductor_mul_differentIdeal`) on the
two-step tower `ℚ ⊆ ℚ(ζ_k) ⊆ K_k = ℚ(ζ_k, a^{1/k})`, we prove:

1. **Exact divisibility**: `(NumberField.discr K_k).natAbs ∣ (k^2 * |a|) ^ [K_k : ℚ]`.
2. **Unramifiedness outside `k * |a|`**: any prime `p` with `p ∤ k` and `p ∤ a` satisfies
   `¬((p : ℤ) ∣ NumberField.discr K_k)`.
3. **Analytic B1 bound**:
   `Real.log |(NumberField.discr K_k : ℝ)| ≤ 2 * (kummerDeg a k : ℝ) * log (2 * k * (|a| + 1))`.
4. **Conductor containment**: for every `x : 𝓞 K_k`, `(k^2 * a) * x ∈ Algebra.adjoin ℤ {ζ_O, α_O}`
   (used directly in `Artin.KummerSplitting` to prove H2 cleanly via Frobenius).
-/



open NumberField Polynomial

namespace ArtinLayerA

/-- The Kummer splitting field `ℚ(ζ_k, a^{1/k}) = (X^k - a).SplittingField`. -/
abbrev KummerField (a : ℤ) (k : ℕ) : Type :=
  (X ^ k - C (a : ℚ)).SplittingField

instance kummerField_numberField (a : ℤ) (k : ℕ) : NumberField (KummerField a k) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (KummerField a k)).injective
  to_finiteDimensional := inferInstance

/-! ### Part 1: Monic-polynomial derivative in conductor and different ideal -/

/-- If `x : B` generates `L / K` and is a root of a polynomial `P : A[X]`, then
`P'(x)` belongs to both `conductor A x` and `differentIdeal A B`. -/
lemma aeval_derivative_mem_conductor_and_differentIdeal
    {A K L B : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    (x : B) (hx : Algebra.adjoin K {algebraMap B L x} = ⊤)
    {P : A[X]} (hPx : aeval x P = 0) :
    aeval x (Polynomial.derivative P) ∈ conductor A x ∧
    aeval x (Polynomial.derivative P) ∈ differentIdeal A B := by
  have hAx : IsIntegral A x := IsIntegralClosure.isIntegral A L x
  have hdvd : minpoly A x ∣ P := minpoly.isIntegrallyClosed_dvd hAx hPx
  rcases hdvd with ⟨Q, hQ⟩
  have hderiv : aeval x (Polynomial.derivative P) =
      aeval x (Polynomial.derivative (minpoly A x)) * aeval x Q := by
    rw [hQ, Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hmem_mul : aeval x (Polynomial.derivative (minpoly A x)) ∈
      (conductor A x) * differentIdeal A B := by
    rw [conductor_mul_differentIdeal A K L x hx]
    exact Ideal.mem_span_singleton_self _
  have hcond : aeval x (Polynomial.derivative (minpoly A x)) ∈ conductor A x :=
    Ideal.mul_le_left hmem_mul
  have hdiff : aeval x (Polynomial.derivative (minpoly A x)) ∈ differentIdeal A B :=
    Ideal.mul_le_right hmem_mul
  rw [hderiv]
  exact ⟨Ideal.mul_mem_right _ _ hcond, Ideal.mul_mem_right _ _ hdiff⟩

/-! ### Part 2: General Kummer-tower conductor and discriminant divisibility -/

private lemma adjoin_top_of_pair {L : Type*} [Field L] [Algebra ℚ L]
    {ζ α : L} (htop : IntermediateField.adjoin ℚ ({ζ, α} : Set L) = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set L)) ({α} : Set L) = ⊤ := by
  let F := IntermediateField.adjoin ℚ ({ζ} : Set L)
  change IntermediateField.adjoin F ({α} : Set L) = ⊤
  rw [eq_top_iff]
  intro x _
  let E : IntermediateField ℚ L :=
    (IntermediateField.adjoin F ({α} : Set L)).restrictScalars ℚ
  have hle : IntermediateField.adjoin ℚ ({ζ, α} : Set L) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro r hr
    rcases hr with hr | hr
    · rw [hr]
      change ζ ∈ IntermediateField.adjoin F ({α} : Set L)
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({α} : Set L))
        ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    · rw [Set.mem_singleton_iff] at hr
      rw [hr]
      change α ∈ IntermediateField.adjoin F ({α} : Set L)
      exact IntermediateField.mem_adjoin_simple_self F α
  have hx : x ∈ IntermediateField.adjoin ℚ ({ζ, α} : Set L) := by
    rw [htop]; trivial
  exact hle hx

private lemma algebra_adjoin_top_of_intermediateField_top {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hInt : IsIntegral K x)
    (htop : IntermediateField.adjoin K ({x} : Set L) = ⊤) :
    Algebra.adjoin K ({x} : Set L) = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic, htop]
  rfl

private lemma algebra_adjoin_self_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ζ : L} (hInt : IsIntegral K ζ) :
    Algebra.adjoin K ({⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩} :
      Set (IntermediateField.adjoin K ({ζ} : Set L))) = ⊤ := by
  let F := IntermediateField.adjoin K ({ζ} : Set L)
  let ζF : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  rw [eq_top_iff]
  intro x _
  have hmem_sub : x.1 ∈ Algebra.adjoin K ({ζ} : Set L) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic]
    exact x.2
  have hmap : (Algebra.adjoin K ({ζF} : Set F)).map F.val = Algebra.adjoin K ({ζ} : Set L) := by
    rw [AlgHom.map_adjoin]; simp [ζF]
  rw [← hmap] at hmem_sub
  rcases hmem_sub with ⟨y, hy, hyx⟩
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

/-- Any element `x` of a `ℚ`-algebra with `x^k = c` (`c : ℤ`, `k ≥ 1`) is integral over `ℤ`. -/
lemma isIntegral_of_pow_eq_int {L : Type*} [Field L] [Algebra ℚ L]
    {x : L} {k : ℕ} (hk : 1 ≤ k) {c : ℤ} (hx : x ^ k = (c : L)) :
    IsIntegral ℤ x :=
  ⟨X ^ k - C c, monic_X_pow_sub_C c (by omega), by
    rw [← Polynomial.aeval_def]; simp [hx]⟩

/-- **Master Kummer tower discriminant & conductor theorem**:
For any number field `L = ℚ(ζ, α)` with `ζ^k = 1`, `α^k = a` (`a ≠ 0`, `1 ≤ k`):
1. `(discr L).natAbs ∣ (k ^ 2 * a.natAbs) ^ Module.finrank ℚ L`, and
2. for every `x : 𝓞 L`, `((k ^ 2 * a : ℤ) : 𝓞 L) * x ∈ Algebra.adjoin ℤ {ζ_O, α_O}`. -/
theorem kummer_discr_dvd_and_conductor {L : Type*} [Field L] [NumberField L]
    {a : ℤ} {k : ℕ} (hk : 1 ≤ k)
    {ζ α : L} (hζ : ζ ^ k = 1) (hα : α ^ k = (a : L))
    (htop : IntermediateField.adjoin ℚ ({ζ, α} : Set L) = ⊤) :
    (NumberField.discr L).natAbs ∣ (k ^ 2 * a.natAbs) ^ Module.finrank ℚ L ∧
    ∀ x : 𝓞 L,
      ((k ^ 2 * a : ℤ) : 𝓞 L) * x ∈
        Algebra.adjoin ℤ
          ({⟨ζ, isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ)⟩,
            ⟨α, isIntegral_of_pow_eq_int hk hα⟩} : Set (𝓞 L)) := by
  have hk0 : k ≠ 0 := by omega
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({ζ} : Set L)
  have hζ_intL : IsIntegral ℤ ζ := isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ)
  have hα_intL : IsIntegral ℤ α := isIntegral_of_pow_eq_int hk hα
  let ζ_O : 𝓞 L := ⟨ζ, hζ_intL⟩
  let α_O : 𝓞 L := ⟨α, hα_intL⟩
  let ζF : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζF_pow : ζF ^ k = 1 := Subtype.ext hζ
  have hζF_int : IsIntegral ℤ ζF := isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζF_pow)
  let ζF_O : 𝓞 F := ⟨ζF, hζF_int⟩
  -- Step 1: Apply `aeval_derivative_mem_conductor_and_differentIdeal` to `ℚ ⊆ F = ℚ(ζ)`.
  have hζ_intQ : IsIntegral ℚ ζ :=
    ⟨X ^ k - 1, monic_X_pow_sub_C 1 hk0, by simp [hζ]⟩
  have hF_top_alg : Algebra.adjoin ℚ ({algebraMap (𝓞 F) F ζF_O} : Set F) = ⊤ := by
    have hsub := algebra_adjoin_self_top hζ_intQ
    convert hsub <;> rfl
  have hPζ_eval : aeval ζF_O ((X : ℤ[X]) ^ k - 1) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    apply Subtype.ext
    change ζF ^ k - 1 = 0
    rw [hζF_pow, sub_self]
  have hstep1 := aeval_derivative_mem_conductor_and_differentIdeal
    (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F) ζF_O hF_top_alg hPζ_eval
  have hderiv1 : aeval ζF_O (Polynomial.derivative ((X : ℤ[X]) ^ k - 1)) =
      (k : 𝓞 F) * ζF_O ^ (k - 1) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  rw [hderiv1] at hstep1
  have hk_condF : (k : 𝓞 F) ∈ conductor ℤ ζF_O := by
    have hmul := Ideal.mul_mem_right ζF_O _ hstep1.1
    have hpow : (k : 𝓞 F) * ζF_O ^ (k - 1) * ζF_O = (k : 𝓞 F) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
      have h1 : ζF_O ^ k = 1 := Subtype.ext hζF_pow
      rw [h1, mul_one]
    rwa [hpow] at hmul
  have hk_diffF : (k : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F) := by
    have hmul := Ideal.mul_mem_right ζF_O _ hstep1.2
    have hpow : (k : 𝓞 F) * ζF_O ^ (k - 1) * ζF_O = (k : 𝓞 F) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
      have h1 : ζF_O ^ k = 1 := Subtype.ext hζF_pow
      rw [h1, mul_one]
    rwa [hpow] at hmul
  have hdiscrF_dvd : (NumberField.discr F).natAbs ∣ k ^ Module.finrank ℚ F := by
    rw [← NumberField.absNorm_differentIdeal F (𝓞 F), ← NumberField.RingOfIntegers.rank F,
      ← Ideal.absNorm_span_natCast (S := 𝓞 F) k]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hk_diffF)
  -- Step 2: Apply `aeval_derivative_mem_conductor_and_differentIdeal` to `F ⊆ L = F(α)`.
  have hα_intF : IsIntegral F α :=
    ⟨X ^ k - C (a : F), monic_X_pow_sub_C (a : F) hk0, by
      rw [← Polynomial.aeval_def]; simp [hα]⟩
  have hL_top_alg : Algebra.adjoin F ({algebraMap (𝓞 L) L α_O} : Set L) = ⊤ :=
    algebra_adjoin_top_of_intermediateField_top hα_intF (adjoin_top_of_pair htop)
  have hPα_eval : aeval α_O ((X : (𝓞 F)[X]) ^ k - C (a : 𝓞 F)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_intCast]
    apply Subtype.ext
    change α ^ k - (a : L) = 0
    rw [hα, sub_self]
  have : Module.Finite (𝓞 F) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 L)
  have hstep2 := aeval_derivative_mem_conductor_and_differentIdeal
    (A := 𝓞 F) (K := F) (L := L) (B := 𝓞 L) α_O hL_top_alg hPα_eval
  have hderiv2 : aeval α_O (Polynomial.derivative ((X : (𝓞 F)[X]) ^ k - C (a : 𝓞 F))) =
      (k : 𝓞 L) * α_O ^ (k - 1) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  rw [hderiv2] at hstep2
  -- Step 2a: Relative different norm divisibility.
  have hdiffFL_dvd :
      Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ∣ (k * a.natAbs) ^ Module.finrank ℚ L := by
    set x : 𝓞 L := (k : 𝓞 L) * α_O ^ (k - 1)
    have hdvd_x : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ∣ (Algebra.norm ℤ x).natAbs := by
      have h1 := Ideal.absNorm_dvd_norm_of_mem hstep2.2
      rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at h1
    have hx_pow : x ^ k = ((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L) := by
      apply Subtype.ext
      change ((k : L) * α ^ (k - 1)) ^ k = ((k ^ k * a ^ (k - 1) : ℤ) : L)
      rw [mul_pow, ← pow_mul, mul_comm (k - 1) k, pow_mul, hα]
      push_cast; ring
    have hnorm_pow : ((Algebra.norm ℤ x).natAbs) ^ k =
        (k ^ k * a.natAbs ^ (k - 1)) ^ Module.finrank ℚ L := by
      rw [← Int.natAbs_pow, ← map_pow, hx_pow]
      have hspan : Ideal.absNorm (Ideal.span {((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L)}) =
          (Algebra.norm ℤ ((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L)).natAbs :=
        Ideal.absNorm_span_singleton _
      rw [← hspan]
      have hspan_nat : Ideal.span {((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L)} =
          Ideal.span {(((k ^ k * a ^ (k - 1) : ℤ).natAbs : ℕ) : 𝓞 L)} := by
        rcases Int.natAbs_eq (k ^ k * a ^ (k - 1) : ℤ) with h | h
        · conv_lhs => rw [h]
          simp
        · have hneg :
              (k ^ k * a ^ (k - 1) : ℤ) = -(((k ^ k * a ^ (k - 1) : ℤ).natAbs : ℕ) : ℤ) := by
            omega
          conv_lhs => rw [hneg]
          simp [Ideal.span_singleton_neg]
      rw [hspan_nat, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank L,
        Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    have hpow_dvd : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) ^ k ∣
        ((k * a.natAbs) ^ Module.finrank ℚ L) ^ k := by
      refine dvd_trans (pow_dvd_pow_of_dvd hdvd_x k) ?_
      rw [hnorm_pow, ← pow_mul, mul_comm (Module.finrank ℚ L) k, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ _
      rw [mul_pow]
      exact mul_dvd_mul_left (k ^ k) (pow_dvd_pow a.natAbs (Nat.sub_le k 1))
    exact (Nat.pow_dvd_pow_iff hk0).mp hpow_dvd
  -- Step 2b: Combine Step 1 and Step 2a via the discriminant tower law.
  have hdiscrL_dvd : (NumberField.discr L).natAbs ∣ (k ^ 2 * a.natAbs) ^ Module.finrank ℚ L := by
    have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      F (𝓞 F) L (𝓞 L)
    rw [htower]
    have hF_pow : (NumberField.discr F).natAbs ^ Module.finrank F L ∣ k ^ Module.finrank ℚ L := by
      refine dvd_trans (pow_dvd_pow_of_dvd hdiscrF_dvd _) ?_
      rw [← pow_mul]
      have hfr : Module.finrank ℚ F * Module.finrank F L = Module.finrank ℚ L :=
        Module.finrank_mul_finrank ℚ F L
      rw [hfr]
    have hmul := mul_dvd_mul hdiffFL_dvd hF_pow
    rw [← mul_pow] at hmul
    rw [show k ^ 2 * a.natAbs = k * a.natAbs * k by ring]
    exact hmul
  -- Step 3: Conductor containment `(k^2 * a) * x ∈ Algebra.adjoin ℤ {ζ_O, α_O}`.
  have hcond_all : ∀ x : 𝓞 L,
      ((k ^ 2 * a : ℤ) : 𝓞 L) * x ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)) := by
    intro x
    have hka_cond : ((k * a : ℤ) : 𝓞 L) ∈ conductor (𝓞 F) α_O := by
      have hmul := Ideal.mul_mem_right α_O _ hstep2.1
      have hpow : (k : 𝓞 L) * α_O ^ (k - 1) * α_O = ((k * a : ℤ) : 𝓞 L) := by
        apply Subtype.ext
        change (k : L) * α ^ (k - 1) * α = ((k * a : ℤ) : L)
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk, hα]
        push_cast; ring
      rwa [hpow] at hmul
    have hx_adjoinF : ((k * a : ℤ) : 𝓞 L) * x ∈ Algebra.adjoin (𝓞 F) ({α_O} : Set (𝓞 L)) :=
      (mem_conductor_iff.mp hka_cond) x
    have hka_eq : ((k ^ 2 * a : ℤ) : 𝓞 L) * x = (k : 𝓞 L) * (((k * a : ℤ) : 𝓞 L) * x) := by
      push_cast; ring
    rw [hka_eq]
    have hmap_ζ : algebraMap (𝓞 F) (𝓞 L) ζF_O = ζ_O := Subtype.ext rfl
    have hbase : ∀ y : 𝓞 F,
        (k : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)) := by
      intro y
      have hy : (k : 𝓞 F) * y ∈ Algebra.adjoin ℤ ({ζF_O} : Set (𝓞 F)) :=
        (mem_conductor_iff.mp hk_condF) y
      have hle :
          (Algebra.adjoin ℤ ({ζF_O} : Set (𝓞 F))).map (IsScalarTower.toAlgHom ℤ (𝓞 F) (𝓞 L)) ≤
          Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)) := by
        rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        intro r hr
        rcases hr with ⟨s, hs, rfl⟩
        rw [Set.mem_singleton_iff] at hs
        rw [hs]
        change algebraMap (𝓞 F) (𝓞 L) ζF_O ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L))
        rw [hmap_ζ]
        exact Algebra.subset_adjoin (by simp)
      have hmem_map : (k : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y ∈
          (Algebra.adjoin ℤ ({ζF_O} : Set (𝓞 F))).map (IsScalarTower.toAlgHom ℤ (𝓞 F) (𝓞 L)) := by
        refine ⟨(k : 𝓞 F) * y, hy, ?_⟩
        change algebraMap (𝓞 F) (𝓞 L) ((k : 𝓞 F) * y) = (k : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y
        simp
      exact hle hmem_map
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_adjoinF
    rcases hx_adjoinF with ⟨P, hP⟩
    rw [← hP]
    change (k : 𝓞 L) * aeval α_O P ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L))
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    exact mul_mem (hbase (P.coeff i)) (pow_mem (Algebra.subset_adjoin (by simp)) i)
  exact ⟨hdiscrL_dvd, hcond_all⟩

/-! ### Part 3: Specialization to `KummerField a k = (X^k - a).SplittingField` -/

/-- Canonical generators `ζ, α ∈ KummerField a k` with `IsPrimitiveRoot ζ k`, `α^k = a`,
and `ℚ(ζ, α) = ⊤`. -/
theorem exists_kummerField_generators {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (ζ α : KummerField a k), IsPrimitiveRoot ζ k ∧ α ^ k = (a : KummerField a k) ∧
      IntermediateField.adjoin ℚ ({ζ, α} : Set (KummerField a k)) = ⊤ := by
  classical
  let L := KummerField a k
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have hP_ne : (X ^ k - C (a : ℚ)) ≠ 0 := X_pow_sub_C_ne_zero (by omega) (a : ℚ)
  have hsplits : ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).Splits :=
    SplittingField.splits (X ^ k - C (a : ℚ))
  have hsep : (X ^ k - C (a : ℚ)).Separable :=
    separable_X_pow_sub_C (a : ℚ) (Nat.cast_ne_zero.mpr hk0) (Int.cast_ne_zero.mpr ha0)
  set R := ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).roots
  have hcard : R.card = k := by
    rw [splits_iff_card_roots.mp hsplits, natDegree_map, natDegree_X_pow_sub_C]
  have hnodup : R.Nodup := nodup_roots hsep.map
  have hnonempty : R.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : R.card = 0 := by rw [← Multiset.toFinset_card_of_nodup hnodup, hemp]; simp
    omega
  obtain ⟨α, hα_mem⟩ := hnonempty
  have hroot_pow : ∀ β ∈ R.toFinset, β ^ k = (a : L) := by
    intro β hβ
    have hroot := (mem_roots (Polynomial.map_ne_zero hP_ne)).mp (Multiset.mem_toFinset.mp hβ)
    simpa [Polynomial.IsRoot, sub_eq_zero] using hroot
  have hα_pow : α ^ k = (a : L) := hroot_pow α hα_mem
  have hβ0 : ∀ β ∈ R.toFinset, β ≠ 0 := fun β hβ h0 => by
    have hp := hroot_pow β hβ
    rw [h0, zero_pow hk0] at hp
    exact ha0 (Int.cast_eq_zero.mp hp.symm)
  have hα0 : α ≠ 0 := hβ0 α hα_mem
  let f : R.toFinset → rootsOfUnity k L := fun β =>
    ⟨Units.mk0 (β.1 / α) (div_ne_zero (hβ0 β.1 β.2) hα0), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow,
        hroot_pow β.1 β.2, hα_pow]
      exact div_self (Int.cast_ne_zero.mpr ha0)⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : x.1 / α = y.1 / α := by
      have := congr_arg (fun z : rootsOfUnity k L => (z.1 : L)) hxy
      simpa [f] using this
    exact Subtype.ext ((div_left_inj' hα0).mp h1)
  have hcard_roots : Nat.card (rootsOfUnity k L) = k := by
    refine le_antisymm (card_rootsOfUnity L k) ?_
    have hle := Nat.card_le_card_of_injective f hf_inj
    have hcard_R : Nat.card R.toFinset = k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard]
    rwa [hcard_R] at hle
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hcard_roots
  refine ⟨ζ, α, hζ, hα_pow, ?_⟩
  rw [eq_top_iff]
  have hsubA : (Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet L) : Subalgebra ℚ L) ≤
      (IntermediateField.adjoin ℚ ({ζ, α} : Set L)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro β hβ
    have hβ_mem : β ∈ R.toFinset := by
      rw [Polynomial.mem_rootSet_of_ne hP_ne] at hβ
      have hβ_pow : β ^ k = (a : L) := by simpa [sub_eq_zero] using hβ
      have hroot : Polynomial.IsRoot ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)) β := by
        simp [Polynomial.IsRoot, hβ_pow]
      exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hP_ne)).mpr hroot)
    have hdiv_pow : (β / α) ^ k = 1 := by
      rw [div_pow, hroot_pow β hβ_mem, hα_pow, div_self (Int.cast_ne_zero.mpr ha0)]
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hdiv_pow
    have hβ_eq : β = ζ ^ j * α := by rw [hj, div_mul_cancel₀ _ hα0]
    rw [hβ_eq]
    exact mul_mem (pow_mem (IntermediateField.subset_adjoin ℚ _ (by simp)) j)
      (IntermediateField.subset_adjoin ℚ _ (by simp))
  intro x _
  have htop_alg : x ∈ (Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet L) : Subalgebra ℚ L) := by
    have had : Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet L) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet _
    rw [had]; trivial
  exact hsubA htop_alg

/-- **Exact discriminant divisibility for `KummerField a k`**:
`|(discr K_k)| ∣ (k^2 * |a|) ^ [K_k : ℚ]`. -/
theorem natAbs_discr_kummerField_dvd {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (NumberField.discr (KummerField a k)).natAbs ∣ (k ^ 2 * a.natAbs) ^ kummerDeg a k := by
  obtain ⟨ζ, α, hζ, hα, htop⟩ := exists_kummerField_generators ha0 hk
  exact (kummer_discr_dvd_and_conductor hk hζ.pow_eq_one hα htop).1

/-- **Unramified primes of `KummerField a k`**: no prime `p` with `p ∤ k` and `p ∤ a` divides
`NumberField.discr (KummerField a k)`. -/
theorem not_dvd_discr_kummerField {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    ¬((p : ℤ) ∣ NumberField.discr (KummerField a k)) := by
  intro hdvd
  have hp_nat : p ∣ (NumberField.discr (KummerField a k)).natAbs := by
    rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have hdvd_pow : p ∣ (k ^ 2 * a.natAbs) ^ kummerDeg a k :=
    dvd_trans hp_nat (natAbs_discr_kummerField_dvd ha0 hk)
  have hdvd_base : p ∣ k ^ 2 * a.natAbs := hp.dvd_of_dvd_pow hdvd_pow
  rcases hp.dvd_mul.mp hdvd_base with h1 | h2
  · exact hpk (hp.dvd_of_dvd_pow h1)
  · exact hpa (Int.natCast_dvd.mpr h2)

/-- **ARTIN-B1-DISCR**: Explicit logarithmic discriminant bound for Kummer fields `K_k`:
`log |discr K_k| ≤ 2 * [K_k : ℚ] * log (2 * k * (|a| + 1))`. -/
theorem log_abs_discr_kummerField_le {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    Real.log |(NumberField.discr (KummerField a k) : ℝ)| ≤
      2 * (kummerDeg a k : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
  have hpos_d : 0 < (NumberField.discr (KummerField a k)).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  have ha_pos : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0)
  have hbase_pos : 0 < (k ^ 2 * a.natAbs) ^ kummerDeg a k := by positivity
  have hle_nat : (NumberField.discr (KummerField a k)).natAbs ≤
      (k ^ 2 * a.natAbs) ^ kummerDeg a k :=
    Nat.le_of_dvd hbase_pos (natAbs_discr_kummerField_dvd ha0 hk)
  have habs_eq : |(NumberField.discr (KummerField a k) : ℝ)| =
      ((NumberField.discr (KummerField a k)).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hle_real : ((NumberField.discr (KummerField a k)).natAbs : ℝ) ≤
      (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ (2 * kummerDeg a k) := by
    have h1 : ((NumberField.discr (KummerField a k)).natAbs : ℝ) ≤
        ((k : ℝ) ^ 2 * (a.natAbs : ℝ)) ^ kummerDeg a k := by
      exact_mod_cast hle_nat
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have haR : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
    have hbase : (k : ℝ) ^ 2 * (a.natAbs : ℝ) ≤ (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ 2 := by
      nlinarith
    calc ((NumberField.discr (KummerField a k)).natAbs : ℝ)
        ≤ ((k : ℝ) ^ 2 * (a.natAbs : ℝ)) ^ kummerDeg a k := h1
      _ ≤ ((2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ 2) ^ kummerDeg a k :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ (2 * kummerDeg a k) := by rw [← pow_mul]
  rw [habs_eq]
  calc Real.log ((NumberField.discr (KummerField a k)).natAbs : ℝ)
      ≤ Real.log ((2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ (2 * kummerDeg a k)) :=
        Real.log_le_log (by exact_mod_cast hpos_d) hle_real
    _ = ((2 * kummerDeg a k : ℕ) : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
        Real.log_pow _ _
    _ = 2 * (kummerDeg a k : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
        push_cast; ring

end ArtinLayerA
end

section
-- KummerSplitting.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Target 1 Layer A ↔ Layer B Bridge (H2): Prime Splitting in Kummer Fields

For `a : ℤ` (`a ≠ 0`), `k ≥ 1`, and any prime `p` with `p ∤ k` and `p ∤ a`, we prove that
`splitsInKummer a k p` holds if and only if `p` splits completely in
`K_k = KummerField a k = (X^k - C (a : ℚ)).SplittingField`:

1. `p` is unramified in `K_k` (from `not_dvd_discr_kummerField`).
2. `splitsInKummer a k p ↔ ∀ P : Ideal (𝓞 K_k), P.IsMaximal → (p : 𝓞 K_k) ∈ P → absNorm P = p`.
3. `splitsInKummer a k p ↔ ∃ P : Ideal (𝓞 K_k), P.IsMaximal ∧ (p : 𝓞 K_k) ∈ P ∧ absNorm P = p`.
4. Exact prime-ideal count: the number of maximal ideals `P` of `𝓞 K_k` of norm `p` is
   `kummerDeg a k` if `splitsInKummer a k p` and `0` otherwise.

The forward direction uses our conductor containment `(k^2 * a) * x ∈ ℤ[ζ_O, α_O]` from
`KummerDiscriminant` together with Frobenius `y ↦ y^p` on `𝓞 K_k ⧸ P`, bypassing `KummerDedekind`
conductors and primitive-element calculations entirely.
-/



open NumberField Polynomial

namespace ArtinLayerA

/-- Every rational prime `p` lies below at least one maximal ideal `P` of `𝓞 L`. -/
theorem exists_maximal_mem_prime (L : Type*) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ (p : 𝓞 L) ∈ P := by
  have hne_top : Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) ≠ ⊤ := by
    intro htop
    have hnorm := congr_arg Ideal.absNorm htop
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, NumberField.RingOfIntegers.rank L] at hnorm
    have hgt : 1 < p ^ Module.finrank ℚ L :=
      one_lt_pow₀ hp.one_lt (Module.finrank_pos (R := ℚ) (M := L)).ne'
    omega
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
  exact ⟨P, hPmax, hle (Ideal.mem_span_singleton_self _)⟩

/-- A maximal ideal `P` of `𝓞 L` containing a prime `p` has residue field of characteristic `p`. -/
private lemma charP_quotient_of_mem {L : Type*} [Field L] [NumberField L]
    {P : Ideal (𝓞 L)} [P.IsMaximal] {p : ℕ} (hp : p.Prime) (hpP : (p : 𝓞 L) ∈ P) :
    CharP (𝓞 L ⧸ P) p := by
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have h0 : ((p : ℕ) : 𝓞 L ⧸ P) = 0 := by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  have hdvd : ringChar (𝓞 L ⧸ P) ∣ p := ringChar.dvd h0
  have hne1 : ringChar (𝓞 L ⧸ P) ≠ 1 := by
    intro h1
    have h10 : (1 : 𝓞 L ⧸ P) = 0 := by
      simpa [h1] using ringChar.Nat.cast_ringChar (R := 𝓞 L ⧸ P)
    exact one_ne_zero h10
  have heq : ringChar (𝓞 L ⧸ P) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  rw [← heq]
  exact ringChar.charP (𝓞 L ⧸ P)

/-- A maximal ideal `P` of `𝓞 L` has `absNorm P = p` if and only if `(p : 𝓞 L) ∈ P` and
`Nat.card (𝓞 L ⧸ P) = p`. -/
lemma mem_of_absNorm_eq_prime {L : Type*} [Field L] [NumberField L]
    {P : Ideal (𝓞 L)} {p : ℕ} (hP : Ideal.absNorm P = p) :
    (p : 𝓞 L) ∈ P := by
  have hmem := Ideal.absNorm_mem P
  rwa [hP] at hmem

/-- **Forward direction of H2**: if `splitsInKummer a k p` and `p ∤ k`, then every maximal ideal
`P` of `𝓞 (KummerField a k)` containing `p` has `Ideal.absNorm P = p`. -/
theorem absNorm_eq_prime_of_splitsInKummer {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hpk : ¬(p ∣ k)) (hsplit : splitsInKummer a k p)
    {P : Ideal (𝓞 (KummerField a k))} (hPmax : P.IsMaximal)
    (hpP : (p : 𝓞 (KummerField a k)) ∈ P) :
    Ideal.absNorm P = p := by
  classical
  rcases hsplit with ⟨hp, hpa, hkp1, hapow⟩
  let L := KummerField a k
  have : P.IsMaximal := hPmax
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have : CharP (𝓞 L ⧸ P) p := charP_quotient_of_mem hp hpP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ, α, hζ, hα, htop⟩ := exists_kummerField_generators ha0 hk
  have hcond := (kummer_discr_dvd_and_conductor hk hζ.pow_eq_one hα htop).2
  let ζ_O : 𝓞 L := ⟨ζ, isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ.pow_eq_one)⟩
  let α_O : 𝓞 L := ⟨α, isIntegral_of_pow_eq_int hk hα⟩
  let π : 𝓞 L →+* 𝓞 L ⧸ P := Ideal.Quotient.mk P
  let ι : ZMod p →+* 𝓞 L ⧸ P := ZMod.castHom dvd_rfl (𝓞 L ⧸ P)
  have hζ_pow : ζ_O ^ k = 1 := Subtype.ext hζ.pow_eq_one
  have hα_pow : α_O ^ k = (a : 𝓞 L) := Subtype.ext hα
  have hp1_pos : 1 ≤ p := hp.one_lt.le
  have hπζ_frob : (π ζ_O) ^ p = π ζ_O := by
    rcases hkp1 with ⟨t, ht⟩
    have h1 : (π ζ_O) ^ (p - 1) = 1 := by
      rw [ht, pow_mul, ← map_pow, hζ_pow, map_one, one_pow]
    calc (π ζ_O) ^ p = (π ζ_O) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp1_pos]
      _ = (π ζ_O) ^ (p - 1) * π ζ_O := pow_succ _ _
      _ = π ζ_O := by rw [h1, one_mul]
  have hπα_frob : (π α_O) ^ p = π α_O := by
    have h1 : (π α_O) ^ (p - 1) = 1 := by
      have hmul : k * ((p - 1) / k) = p - 1 := Nat.mul_div_cancel' hkp1
      rw [← hmul, pow_mul, ← map_pow, hα_pow]
      have ha_cast : π (a : 𝓞 L) = ι (a : ZMod p) := by simp [ι, π]
      rw [ha_cast, ← map_pow, hapow, map_one]
    calc (π α_O) ^ p = (π α_O) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp1_pos]
      _ = (π α_O) ^ (p - 1) * π α_O := pow_succ _ _
      _ = π α_O := by rw [h1, one_mul]
  have hfrob_int : ∀ n : ℤ, (π (n : 𝓞 L)) ^ p = π (n : 𝓞 L) := by
    intro n
    have hcast : π (n : 𝓞 L) = ι (n : ZMod p) := by simp [ι, π]
    rw [hcast, ← map_pow, ZMod.pow_card]
  have hfrob_adj : ∀ r ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)), (π r) ^ p = π r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem s hs =>
      rcases hs with hs | hs
      · rw [hs]; exact hπζ_frob
      · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact hπα_frob
    | algebraMap n =>
      exact hfrob_int n
    | add u v _ _ ihu ihv =>
      rw [map_add, add_pow_char, ihu, ihv]
    | mul u v _ _ ihu ihv =>
      rw [map_mul, mul_pow, ihu, ihv]
  have hc_ne : π ((k ^ 2 * a : ℤ) : 𝓞 L) ≠ 0 := by
    have hcast : π ((k ^ 2 * a : ℤ) : 𝓞 L) = ι ((k ^ 2 * a : ℤ) : ZMod p) := by simp [ι, π]
    rw [hcast]
    intro h0
    have hz : ((k ^ 2 * a : ℤ) : ZMod p) = 0 := ι.injective (by rwa [map_zero])
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have hppZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hppZ.dvd_or_dvd hz with h1 | h2
    · have hk2 : p ∣ k ^ 2 := by exact_mod_cast h1
      exact hpk (hp.dvd_of_dvd_pow hk2)
    · exact hpa h2
  have hfrob_all : ∀ y : 𝓞 L ⧸ P, y ^ p = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem := hcond x
    have hf1 := hfrob_adj _ hmem
    rw [map_mul, mul_pow, hfrob_int (k ^ 2 * a)] at hf1
    exact mul_left_cancel₀ hc_ne hf1
  -- Every element of `𝓞 L ⧸ P` is a root of `X^p - X`, so `Nat.card (𝓞 L ⧸ P) ≤ p`.
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hpP
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpP)
  have hfin : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP_ne_bot
  let : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite (𝓞 L ⧸ P)
  have hpoly_ne : ((X : (𝓞 L ⧸ P)[X]) ^ p - X) ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : (𝓞 L ⧸ P)[X] => q.coeff p) h0
    have hp1 : p ≠ 1 := hp.ne_one
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
      hp1.symm, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hcard_le : Fintype.card (𝓞 L ⧸ P) ≤ p := by
    have hsub : (Finset.univ : Finset (𝓞 L ⧸ P)) ⊆ ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.toFinset := by
      intro y _
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne]
      simp [Polynomial.IsRoot, hfrob_all y]
    have h1 := Finset.card_le_card hsub
    have h2 : ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.toFinset.card ≤
        ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.card := Multiset.toFinset_card_le _
    have h3 : ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.card ≤
        ((X : (𝓞 L ⧸ P)[X]) ^ p - X).natDegree := Polynomial.card_roots' _
    have hdeg : ((X : (𝓞 L ⧸ P)[X]) ^ p - X).natDegree ≤ p := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      simpa using hp.one_lt.le
    simpa using h1.trans (h2.trans (h3.trans hdeg))
  have hcard_ge : p ≤ Fintype.card (𝓞 L ⧸ P) := by
    have hle := Fintype.card_le_of_injective ι ι.injective
    simpa [ZMod.card] using hle
  have hcard_eq : Nat.card (𝓞 L ⧸ P) = p := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  exact hcard_eq

/-- **Backward direction of H2**: if there exists a maximal ideal `P` of `𝓞 (KummerField a k)`
with `(p : 𝓞 L) ∈ P` and `Ideal.absNorm P = p` (`p ∤ k`, `p ∤ a`), then `splitsInKummer a k p`. -/
theorem splitsInKummer_of_exists_absNorm_eq {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a))
    (hP : ∃ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal ∧
      (p : 𝓞 (KummerField a k)) ∈ P ∧ Ideal.absNorm P = p) :
    splitsInKummer a k p := by
  classical
  rcases hP with ⟨P, hPmax, hpP, hnorm⟩
  let L := KummerField a k
  have : P.IsMaximal := hPmax
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have : CharP (𝓞 L ⧸ P) p := charP_quotient_of_mem hp hpP
  have : Fact p.Prime := ⟨hp⟩
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hpP
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpP)
  have hfin : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP_ne_bot
  let : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite (𝓞 L ⧸ P)
  have hcard : Fintype.card (𝓞 L ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    rw [Ideal.absNorm_apply, Submodule.cardQuot] at hnorm
    exact hnorm
  obtain ⟨ζ, α, hζ, hα, -⟩ := exists_kummerField_generators ha0 hk
  let ζ_O : 𝓞 L := ⟨ζ, isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ.pow_eq_one)⟩
  let α_O : 𝓞 L := ⟨α, isIntegral_of_pow_eq_int hk hα⟩
  have hζ_O : IsPrimitiveRoot ζ_O k := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have : NeZero k := ⟨by omega⟩
  have hπζ : IsPrimitiveRoot (Ideal.Quotient.mk P ζ_O) k :=
    hζ_O.idealQuotient_mk (by rw [hnorm]; exact hp.ne_one)
      (by rw [hnorm]; exact hp.coprime_iff_not_dvd.mpr hpk)
  have hπζ_ne : Ideal.Quotient.mk P ζ_O ≠ 0 := hπζ.ne_zero (by omega)
  have hπζ_p1 : (Ideal.Quotient.mk P ζ_O) ^ (p - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P ζ_O) hπζ_ne
  have hkp1 : k ∣ p - 1 := hπζ.dvd_of_pow_eq_one _ hπζ_p1
  let ι : ZMod p →+* 𝓞 L ⧸ P := ZMod.castHom dvd_rfl (𝓞 L ⧸ P)
  have ha_ne_zmod : (a : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hα_pow : α_O ^ k = (a : 𝓞 L) := Subtype.ext hα
  have hπα_ne : Ideal.Quotient.mk P α_O ≠ 0 := by
    intro h0
    have hpow0 : (Ideal.Quotient.mk P α_O) ^ k = 0 := by rw [h0, zero_pow (by omega)]
    rw [← map_pow, hα_pow] at hpow0
    have hcast : Ideal.Quotient.mk P (a : 𝓞 L) = ι (a : ZMod p) := by simp [ι]
    rw [hcast] at hpow0
    exact ha_ne_zmod (ι.injective (by rwa [map_zero]))
  have hπα_p1 : (Ideal.Quotient.mk P α_O) ^ (p - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P α_O) hπα_ne
  have hapow : (a : ZMod p) ^ ((p - 1) / k) = 1 := by
    apply ι.injective
    rw [map_pow, map_one]
    have hcast : ι (a : ZMod p) = Ideal.Quotient.mk P (a : 𝓞 L) := by simp [ι]
    rw [hcast, ← hα_pow, map_pow, ← pow_mul, Nat.mul_div_cancel' hkp1]
    exact hπα_p1
  exact ⟨hp, hpa, hkp1, hapow⟩

/-- **ARTIN-H2-SPLIT (Universal Form)**: for `a ≠ 0`, `k ≥ 1`, and prime `p` with `p ∤ k` and
`p ∤ a`, `splitsInKummer a k p` holds iff every maximal ideal `P ∣ (p)` in `𝓞 (KummerField a k)`
has `Ideal.absNorm P = p`. -/
theorem splitsInKummer_iff_forall_absNorm_eq {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    splitsInKummer a k p ↔
      ∀ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal → (p : 𝓞 (KummerField a k)) ∈ P →
        Ideal.absNorm P = p := by
  constructor
  · intro hsplit P hPmax hpP
    exact absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hsplit hPmax hpP
  · intro hall
    obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime (KummerField a k) hp
    exact splitsInKummer_of_exists_absNorm_eq ha0 hk hp hpk hpa ⟨P, hPmax, hpP, hall P hPmax hpP⟩

/-- **ARTIN-H2-SPLIT (Existential Form)**: `splitsInKummer a k p` holds iff there exists a
maximal ideal `P` of `𝓞 (KummerField a k)` with `Ideal.absNorm P = p`. -/
theorem splitsInKummer_iff_exists_absNorm_eq {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    splitsInKummer a k p ↔
      ∃ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal ∧ Ideal.absNorm P = p := by
  constructor
  · intro hsplit
    obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime (KummerField a k) hp
    exact ⟨P, hPmax, absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hsplit hPmax hpP⟩
  · rintro ⟨P, hPmax, hnorm⟩
    exact splitsInKummer_of_exists_absNorm_eq ha0 hk hp hpk hpa
      ⟨P, hPmax, mem_of_absNorm_eq_prime hnorm, hnorm⟩

/-- **ARTIN-H2-SPLIT (Complete Splitting + Unramifiedness)**: combines unramifiedness
(`¬(p ∣ discr K_k)` and `Algebra.IsUnramifiedAt ℤ P`) with `absNorm P = p`. -/
theorem splitsInKummer_iff_complete_splitting {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    splitsInKummer a k p ↔
      ¬((p : ℤ) ∣ NumberField.discr (KummerField a k)) ∧
      ∀ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal → (p : 𝓞 (KummerField a k)) ∈ P →
        Ideal.absNorm P = p := by
  have hunram := not_dvd_discr_kummerField ha0 hk hp hpk hpa
  rw [splitsInKummer_iff_forall_absNorm_eq ha0 hk hp hpk hpa]
  exact ⟨fun h => ⟨hunram, h⟩, fun h => h.2⟩

end ArtinLayerA
end

section
-- GaussianLatticePoisson.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Multivariate Positive-Definite Gaussian Poisson Summation on `ℤ^n`

Proves the `n`-dimensional theta transformation formula for any positive-definite symmetric real
matrix `Q : Matrix (Fin n) (Fin n) ℝ` and any real shift `b : Fin n → ℝ`:
```
∑' x : Fin n → ℤ, cexp (-π * ⟨x, Q x⟩ + 2πi * ⟨b, x⟩) =
  (√(det Q))⁻¹ * ∑' y : Fin n → ℤ, cexp (-π * ⟨y - b, Q⁻¹ (y - b)⟩)
```
purely by induction on `n` using Schur complements and Mathlib's 1D
`Complex.tsum_exp_neg_quadratic`, with zero `n`-dimensional Fourier analysis overhead.
-/



open Complex Matrix
open scoped BigOperators

namespace ArtinLayerB

noncomputable section

/-- Real quadratic form `x ↦ ∑ i, ∑ j, x i * Q i j * x j` on `Fin n → ℝ`. -/
def quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x)

/-- Real dot product on `Fin n → ℝ` for an integer vector `x : Fin n → ℤ`. -/
def intVec {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (x i : ℝ)

lemma quadForm_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < quadForm Q x := by
  simpa [quadForm] using hQ.dotProduct_mulVec_pos hx

lemma quadForm_nonneg_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : Fin n → ℝ) : 0 ≤ quadForm Q x := by
  simpa [quadForm] using hQ.posSemidef.dotProduct_mulVec_nonneg x

/-- Schur complement of the top-left `1 × 1` entry of a `(m + 1) × (m + 1)` real matrix. -/
private def schur1 {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j => Q i.succ j.succ) -
    (Q 0 0)⁻¹ • Matrix.vecMulVec (fun i => Q 0 i.succ) (fun i => Q 0 i.succ)

private lemma schur1_quad_split {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q.PosDef) (x₀ : ℝ) (x' : Fin m → ℝ) :
    quadForm Q (Fin.cons x₀ x') =
      Q 0 0 * (x₀ + (Q 0 0)⁻¹ * ((fun i => Q 0 i.succ) ⬝ᵥ x')) ^ 2 +
        quadForm (schur1 Q) x' := by
  set a : ℝ := Q 0 0
  have ha : 0 < a := hQ.diag_pos
  set v : Fin m → ℝ := fun i => Q 0 i.succ
  set R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Q i.succ j.succ
  have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
    have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
    simpa using h
  unfold quadForm schur1
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hcross : (∑ i : Fin m, x' i * (Q i.succ 0 * x₀ + ∑ j : Fin m, Q i.succ j.succ * x' j)) =
      x₀ * (∑ i : Fin m, v i * x' i) +
        ∑ i : Fin m, ∑ j : Fin m, x' i * (Q i.succ j.succ * x' j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, hQsym _ 0]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [v]; ring
    · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hS_exp : (∑ i : Fin m, x' i * ∑ j : Fin m,
        (R - a⁻¹ • Matrix.vecMulVec v v) i j * x' j) =
      (∑ i : Fin m, ∑ j : Fin m, x' i * (Q i.succ j.succ * x' j)) -
        a⁻¹ * (∑ i : Fin m, v i * x' i) ^ 2 := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, R]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  change x₀ * (a * x₀ + ∑ i : Fin m, v i * x' i) +
      ∑ i : Fin m, x' i * (Q i.succ 0 * x₀ + ∑ j : Fin m, Q i.succ j.succ * x' j) =
    a * (x₀ + a⁻¹ * ∑ i : Fin m, v i * x' i) ^ 2 +
      ∑ i : Fin m, x' i * ∑ j : Fin m, (R - a⁻¹ • Matrix.vecMulVec v v) i j * x' j
  rw [hcross, hS_exp]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

private lemma schur1_posDef {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q.PosDef) : (schur1 Q).PosDef := by
  have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
    have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
    simpa using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x' hx' => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, schur1, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
    rw [hQsym j.succ i.succ]
    ring
  · set a : ℝ := Q 0 0
    set v : Fin m → ℝ := fun i => Q 0 i.succ
    have hcons_ne : Fin.cons (α := fun _ => ℝ) (-a⁻¹ * (v ⬝ᵥ x')) x' ≠ 0 := by
      intro h0
      apply hx'
      ext i
      have := congr_fun h0 i.succ
      simpa using this
    have hpos := quadForm_pos_of_posDef hQ hcons_ne
    rw [schur1_quad_split hQ] at hpos
    have hz : -a⁻¹ * (v ⬝ᵥ x') + a⁻¹ * (v ⬝ᵥ x') = 0 := by ring
    change 0 < a * (-a⁻¹ * (v ⬝ᵥ x') + a⁻¹ * (v ⬝ᵥ x')) ^ 2 + quadForm (schur1 Q) x' at hpos
    rw [hz, zero_pow two_ne_zero, mul_zero, zero_add] at hpos
    exact hpos

private lemma det_eq_topLeft_mul_schur1 {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q.PosDef) : Q.det = Q 0 0 * (schur1 Q).det := by
  set a : ℝ := Q 0 0
  have ha : 0 < a := hQ.diag_pos
  set v : Fin m → ℝ := fun i => Q 0 i.succ
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => a
  let B : Matrix Unit (Fin m) ℝ := Matrix.of fun _ j => v j
  let C : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ => v i
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Q i.succ j.succ
  have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
    have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
    simpa using h
  let e : Unit ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun s => by rcases s with ⟨⟩ | i <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  have hQblock : Q.submatrix e e = Matrix.fromBlocks A B C R := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [e, A, B, C, R, a, v, hQsym]
  rw [← Matrix.det_submatrix_equiv_self e Q, hQblock]
  have hdetA : A.det = a := by simp [A, Matrix.det_unique]
  let _ : Invertible A.det := by rw [hdetA]; exact invertibleOfNonzero ha.ne'
  let _ : Invertible A := Matrix.invertibleOfDetInvertible A
  rw [Matrix.det_fromBlocks₁₁, hdetA]
  have hinvA : ⅟A = Matrix.of fun (_ _ : Unit) => a⁻¹ := by
    apply invOf_eq_right_inv
    ext ⟨⟩ ⟨⟩
    simp [A, Matrix.mul_apply, ha.ne']
  have hschur : R - C * ⅟A * B = schur1 Q := by
    rw [hinvA]
    ext i j
    simp [R, B, C, schur1, Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  rw [hschur]

/-- Positive-definite matrices are invertible and have strictly positive determinant. -/
lemma det_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    0 < Q.det := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [det_eq_topLeft_mul_schur1 hQ]
    exact mul_pos hQ.diag_pos (ih (schur1_posDef hQ))

/-- PosDef matrices have a positive quadratic lower bound `c * ∑ i, (x i)^2 ≤ quadForm Q x`,
yielding rapid exponential decay / absolute summability over `Fin n → ℤ`. -/
lemma exists_pos_lower_bound_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (∑ i : Fin n, (x i) ^ 2) ≤ quadForm Q x := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ => by simp [quadForm]⟩
  | succ m ih =>
    set a : ℝ := Q 0 0
    have ha : 0 < a := hQ.diag_pos
    set v : Fin m → ℝ := fun i => Q 0 i.succ
    obtain ⟨cS, hcS, hS_lb⟩ := ih (schur1_posDef hQ)
    set B : ℝ := ∑ i : Fin m, (v i) ^ 2
    have hCS : ∀ x' : Fin m → ℝ, (v ⬝ᵥ x') ^ 2 ≤ B * (∑ i : Fin m, (x' i) ^ 2) := fun x' => by
      simpa [dotProduct, B] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x'
    -- With `δ = min 1 (cS / (2 * (B / a + 1)))`, `δ * (B / a) ≤ cS / 2` and `δ ≤ 1`.
    set δ : ℝ := min 1 (cS / (2 * (B / a + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_B : δ * (B / a) ≤ cS / 2 := by
      have h1 : δ ≤ cS / (2 * (B / a + 1)) := min_le_right _ _
      have hden : 0 < B / a + 1 := by positivity
      have ha0 : a ≠ 0 := ha.ne'
      have hba : B + a ≠ 0 := by positivity
      calc δ * (B / a) ≤ (cS / (2 * (B / a + 1))) * (B / a) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (cS / (2 * (B / a + 1))) * (B / a + 1) := by gcongr; linarith
        _ = cS / 2 := by field_simp
    refine ⟨min (a * δ / 2) (cS / 2), lt_min (by positivity) (by positivity), fun x => ?_⟩
    set x₀ := x 0
    set x' : Fin m → ℝ := fun i => x i.succ
    have hx_eq : x = Fin.cons x₀ x' := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [x₀, x']
    rw [hx_eq, schur1_quad_split hQ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hsq_ineq : (1 / 2 : ℝ) * x₀ ^ 2 - (a⁻¹ * (v ⬝ᵥ x')) ^ 2 ≤ (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2 := by
      nlinarith [sq_nonneg (x₀ / 2 + a⁻¹ * (v ⬝ᵥ x'))]
    have hterm1 : (a * δ / 2) * x₀ ^ 2 - δ * (B / a) * (∑ i : Fin m, (x' i) ^ 2) ≤
        a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2 := by
      have h1 : δ * (a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2) ≤ a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2 :=
        mul_le_of_le_one_left (by positivity) hδ_le1
      have h2 : a * (a⁻¹ * (v ⬝ᵥ x')) ^ 2 ≤ (B / a) * (∑ i : Fin m, (x' i) ^ 2) := by
        have hcs := hCS x'
        have ha0 : a ≠ 0 := ha.ne'
        have hrew : a * (a⁻¹ * (v ⬝ᵥ x')) ^ 2 = (v ⬝ᵥ x') ^ 2 / a := by field_simp
        rw [hrew, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcs ha.le
      have h3 : δ * (a * ((1 / 2 : ℝ) * x₀ ^ 2 - (a⁻¹ * (v ⬝ᵥ x')) ^ 2)) ≤
          δ * (a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ineq ha.le) hδ_pos.le
      have h4 : δ * (a * (a⁻¹ * (v ⬝ᵥ x')) ^ 2) ≤
          δ * ((B / a) * (∑ i : Fin m, (x' i) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hδ_pos.le
      linarith
    have hterm2 := hS_lb x'
    have hc1 : min (a * δ / 2) (cS / 2) ≤ a * δ / 2 := min_le_left _ _
    have hc2 : min (a * δ / 2) (cS / 2) ≤ cS / 2 := min_le_right _ _
    have hsum_nn : 0 ≤ ∑ i : Fin m, (x' i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg x₀]

private lemma summable_prod_of_1d {n : ℕ} (f : Fin n → ℤ → ℝ)
    (hnn : ∀ i k, 0 ≤ f i k) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : Fin n → ℤ => ∏ i : Fin n, f i (x i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ m ih =>
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.summable_iff]
    have htail := ih (fun i => f i.succ) (fun i k => hnn i.succ k) (fun i => hs i.succ)
    have hmul := Summable.mul_of_nonneg (hs 0) htail (hnn 0)
      (fun _ => Finset.prod_nonneg fun i _ => hnn i.succ _)
    refine hmul.congr fun ⟨k, x'⟩ => ?_
    simp [e, Fin.prod_univ_succ]

/-- Exponential summability of `exp (-π * quadForm Q (intVec x - b))` over `Fin n → ℤ`. -/
lemma summable_exp_neg_pi_quadForm_shift {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : Fin n → ℝ) :
    Summable (fun x : Fin n → ℤ => Real.exp (-Real.pi * quadForm Q (intVec x - b))) := by
  obtain ⟨c, hc, hlb⟩ := exists_pos_lower_bound_of_posDef hQ
  have h1d : ∀ i : Fin n,
      Summable (fun k : ℤ => Real.exp (-Real.pi * c * ((k : ℝ) - b i) ^ 2)) := by
    intro i
    have hbase : Summable (fun k : ℤ => Real.exp (-(Real.pi * c / 2) * (k : ℝ) ^ 2)) := by
      have hdom : Summable (fun k : ℤ => (1 + (Real.pi * c / 2) * (k : ℝ) ^ 2)⁻¹) := by
        have hnat : Summable (fun m : ℕ => (1 + (Real.pi * c / 2) * (m : ℝ) ^ 2)⁻¹) := by
          have h2 : Summable (fun m : ℕ => (Real.pi * c / 2)⁻¹ * ((m : ℝ) ^ 2)⁻¹) :=
            (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
          have h0 : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) :=
            summable_of_ne_finset_zero (s := {0}) fun b hb => by simp at hb; simp [hb]
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (h2.add h0)
          by_cases hm : m = 0
          · subst hm; simp
          · have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
            have hle : (1 + (Real.pi * c / 2) * (m : ℝ) ^ 2)⁻¹ ≤
                (Real.pi * c / 2)⁻¹ * ((m : ℝ) ^ 2)⁻¹ := by
              rw [← mul_inv]
              exact inv_anti₀ (by positivity) (by linarith)
            simp only [hm, ↓reduceIte, add_zero]
            exact hle
        refine Summable.of_nat_of_neg_add_one (by simpa using hnat) ?_
        refine (hnat.comp_injective Nat.succ_injective).congr fun m => ?_
        simp only [Function.comp_apply, Int.cast_neg, Int.cast_add, Int.cast_natCast,
          Int.cast_one, neg_sq, Nat.cast_succ]
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hdom
      rw [neg_mul, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have := Real.add_one_le_exp ((Real.pi * c / 2) * (k : ℝ) ^ 2)
      linarith
    have hconst := hbase.mul_left (Real.exp (Real.pi * c * (b i) ^ 2))
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hconst
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (1 / 2 : ℝ) * (k : ℝ) ^ 2 - (b i) ^ 2 ≤ ((k : ℝ) - b i) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) / 2 - b i)]
    have hpc : 0 < Real.pi * c := by positivity
    nlinarith only [hsq, hpc]
  have hprod : Summable (fun x : Fin n → ℤ =>
      ∏ i : Fin n, Real.exp (-Real.pi * c * ((x i : ℝ) - b i) ^ 2)) :=
    summable_prod_of_1d (fun i k => Real.exp (-Real.pi * c * ((k : ℝ) - b i) ^ 2))
      (fun _ _ => Real.exp_nonneg _) h1d
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun x => ?_) hprod
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hq := hlb (intVec x - b)
  simp only [Pi.sub_apply, intVec] at hq
  rw [← Finset.mul_sum]
  nlinarith [Real.pi_pos]

/-- **Multivariate Positive-Definite Gaussian Poisson Summation on `ℤ^n`**:
for every `n : ℕ`, positive-definite symmetric real matrix `Q : Matrix (Fin n) (Fin n) ℝ`, and
shift `b : Fin n → ℝ`,
```
∑' x : Fin n → ℤ, cexp (-π * quadForm Q (intVec x) + 2πi * (b ⬝ᵥ intVec x)) =
  (Real.sqrt Q.det : ℂ)⁻¹ *
    ∑' y : Fin n → ℤ, cexp (-π * quadForm Q⁻¹ (intVec y - b)).
``` -/
theorem tsum_cexp_neg_pi_quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (b : Fin n → ℝ) :
    (∑' x : Fin n → ℤ,
      Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec x) : ℂ) +
        2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec x : ℝ) : ℂ))) =
    (Real.sqrt Q.det : ℂ)⁻¹ *
      ∑' y : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec y - b) : ℂ)) := by
  induction n with
  | zero =>
    simp [quadForm, dotProduct]
  | succ m ih =>
    set a : ℝ := Q 0 0
    have ha : 0 < a := hQ.diag_pos
    set v : Fin m → ℝ := fun i => Q 0 i.succ
    set R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Q i.succ j.succ
    set S : Matrix (Fin m) (Fin m) ℝ := schur1 Q
    have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
      have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
      simpa using h
    have hS_posDef : S.PosDef := schur1_posDef hQ
    have hS_det : 0 < S.det := det_pos_of_posDef hS_posDef
    have hQ_det : 0 < Q.det := det_pos_of_posDef hQ
    have hdet_eq : Q.det = a * S.det := det_eq_topLeft_mul_schur1 hQ
    -- Block quadratic identity for `Q⁻¹`:
    have hQinv_quad : ∀ (w₀ : ℝ) (w' : Fin m → ℝ),
        quadForm Q⁻¹ (Fin.cons w₀ w') =
          w₀ ^ 2 / a + quadForm S⁻¹ (w' - (w₀ / a) • v) := by
      intro w₀ w'
      have hQunit : IsUnit Q.det := hQ_det.ne'.isUnit
      have hSunit : IsUnit S.det := hS_det.ne'.isUnit
      set z' : Fin m → ℝ := S⁻¹ *ᵥ (w' - (w₀ / a) • v)
      set z₀ : ℝ := a⁻¹ * (w₀ - v ⬝ᵥ z')
      have hQz : Q *ᵥ Fin.cons z₀ z' = Fin.cons w₀ w' := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          change a * z₀ + v ⬝ᵥ z' = w₀
          simp only [z₀]; field_simp [ha.ne']; ring
        · intro j
          simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have hS_mul : (S *ᵥ z') j = w' j - (w₀ / a) * v j := by
            have hSz : S *ᵥ z' = w' - (w₀ / a) • v := by
              simp only [z', mulVec_mulVec, Matrix.mul_nonsing_inv S hSunit, one_mulVec]
            simpa using congr_fun hSz j
          have hS_def : (S *ᵥ z') j = (∑ k : Fin m, R j k * z' k) - a⁻¹ * v j * (v ⬝ᵥ z') := by
            simp only [S, schur1, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, sub_mul,
              Finset.sum_sub_distrib, R]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hQj0 : Q j.succ 0 = v j := hQsym j.succ 0
          rw [hQj0]
          change v j * z₀ + ∑ k : Fin m, R j k * z' k = w' j
          simp only [z₀]
          linarith [show (w₀ / a) * v j = v j * (a⁻¹ * w₀) by ring]
      have hQinv_eq : Q⁻¹ *ᵥ Fin.cons w₀ w' = Fin.cons z₀ z' := by
        rw [← hQz, mulVec_mulVec, Matrix.nonsing_inv_mul Q hQunit, one_mulVec]
      unfold quadForm
      rw [hQinv_eq]
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hdot_eq : (w' - (w₀ / a) • v) ⬝ᵥ z' =
          (∑ i : Fin m, w' i * z' i) - (w₀ / a) * (v ⬝ᵥ z') := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have h1 : w₀ * z₀ + ∑ i : Fin m, w' i * z' i =
          w₀ ^ 2 / a + (w' - (w₀ / a) • v) ⬝ᵥ z' := by
        rw [hdot_eq]; simp only [z₀]; field_simp [ha.ne']; ring
      simpa [z', dotProduct] using h1
    -- Split `Fin (m + 1) → ℤ` as `ℤ × (Fin m → ℤ)`, apply 1D Poisson on `x₀`, then IH on `x'`.
    let eZ : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    set b₀ : ℝ := b 0
    set b' : Fin m → ℝ := fun i => b i.succ
    have hnorm_lhs : Summable (fun x : Fin (m + 1) → ℤ =>
        ‖Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec x) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec x : ℝ) : ℂ))‖) := by
      refine (summable_exp_neg_pi_quadForm_shift hQ 0).congr fun x => ?_
      rw [Complex.norm_exp]
      simp [sub_zero]
    have hlhs_summ : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ (p.1, p.2))) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ (p.1, p.2)) : ℝ) : ℂ))) :=
      (eZ.summable_iff.mpr hnorm_lhs.of_norm)
    rw [← eZ.tsum_eq, ← (Equiv.prodComm (Fin m → ℤ) ℤ).tsum_eq]
    change ∑' p : (Fin m → ℤ) × ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ p.swap)) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ p.swap) : ℝ) : ℂ)) = _
    rw [hlhs_summ.prod_symm.tsum_prod'
      (fun x' => hlhs_summ.prod_symm.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    simp only [Prod.swap_prod_mk]
    have hS_quad_eq : ∀ x' : Fin m → ℤ,
        quadForm S (intVec x') = quadForm R (intVec x') - a⁻¹ * (v ⬝ᵥ intVec x') ^ 2 := by
      intro x'
      unfold quadForm
      simp only [S, schur1, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_sub, R]
      congr 1
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hinner_x0 : ∀ x' : Fin m → ℤ,
        (∑' x₀ : ℤ, Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ (x₀, x'))) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ (x₀, x')) : ℝ) : ℂ))) =
        (Real.sqrt a : ℂ)⁻¹ *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((k : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec x') : ℂ) +
              2 * (Real.pi : ℂ) * I *
                (((b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' : ℝ) : ℂ)) := by
      intro x'
      set u : ℝ := a⁻¹ * (v ⬝ᵥ intVec x')
      set c : ℂ := ((-a * u : ℝ) : ℂ) + I * (b₀ : ℂ)
      have hterm : ∀ x₀ : ℤ,
          Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ (x₀, x'))) : ℂ) +
            2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ (x₀, x')) : ℝ) : ℂ)) =
          Complex.exp (-(Real.pi : ℂ) * (quadForm R (intVec x') : ℂ) +
            2 * (Real.pi : ℂ) * I * ((b' ⬝ᵥ intVec x' : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (x₀ : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * c * (x₀ : ℂ)) := by
        intro x₀
        rw [← Complex.exp_add]
        congr 1
        have heZ_vec : intVec (eZ (x₀, x')) = Fin.cons (x₀ : ℝ) (intVec x') := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [intVec, eZ]
        have hq := schur1_quad_split hQ (x₀ : ℝ) (intVec x')
        have hdot : b ⬝ᵥ intVec (eZ (x₀, x')) = b₀ * (x₀ : ℝ) + b' ⬝ᵥ intVec x' := by
          rw [heZ_vec]
          simp [dotProduct, Fin.sum_univ_succ, b₀, b']
        rw [hdot, heZ_vec, hq, hS_quad_eq x']
        simp only [c, u]
        push_cast
        dsimp only [a, v]
        have ha0 : (Q 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        field_simp
        ring
      simp_rw [hterm, tsum_mul_left]
      have h1d := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) c
      rw [h1d]
      have hsqrt_eq : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ)⁻¹ := by
        rw [one_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
        push_cast; rfl
      rw [hsqrt_eq, ← mul_assoc, mul_comm _ (Real.sqrt a : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun k => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hdot_new : (b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' =
          b' ⬝ᵥ intVec x' + (((k : ℝ) - b₀) / a) * (v ⬝ᵥ intVec x') := by
        simp [dotProduct, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
      rw [hS_quad_eq x', hdot_new]
      push_cast
      simp only [c, u]
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp
      ring_nf
      simp [Complex.I_sq]
      ring
    simp_rw [hinner_x0, tsum_mul_left]
    -- Swap `∑' x'` and `∑' k` via absolute summability, then apply IH on `x'`.
    have hmid_summ : Summable (fun p : (Fin m → ℤ) × ℤ =>
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((p.2 : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec p.1) : ℂ) +
          2 * (Real.pi : ℂ) * I *
            (((b' + (((p.2 : ℝ) - b₀) / a) • v) ⬝ᵥ intVec p.1 : ℝ) : ℂ))) := by
      have h1 : Summable (fun x' : Fin m → ℤ =>
          Real.exp (-Real.pi * quadForm S (intVec x'))) := by
        simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift hS_posDef 0
      have h2 : Summable (fun k : ℤ => Real.exp (-Real.pi / a * ((k : ℝ) - b₀) ^ 2)) := by
        have hM : (Matrix.of (fun (_ _ : Fin 1) => a⁻¹)).PosDef := by
          refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp) fun z hz => ?_
          have hz0 : z 0 ≠ 0 := fun h => hz (by ext i; fin_cases i; exact h)
          simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply,
            Pi.star_apply, star_trivial]
          nlinarith [inv_pos.mpr ha, mul_self_pos.mpr hz0]
        have hs := summable_exp_neg_pi_quadForm_shift hM (fun _ => b₀)
        let e1 : ℤ ≃ (Fin 1 → ℤ) :=
          { toFun := fun k _ => k, invFun := fun f => f 0,
            left_inv := fun _ => rfl, right_inv := fun f => by ext i; fin_cases i; rfl }
        refine (e1.summable_iff.mpr hs).congr fun k => ?_
        simp [e1, quadForm, dotProduct, mulVec, intVec]
        ring
      have hprod := Summable.mul_of_nonneg h1 h2
        (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
      refine (hprod.congr fun p => ?_).of_norm
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-(Real.pi : ℂ) / (a : ℂ) * (((p.2 : ℝ) - b₀ : ℝ) : ℂ) ^ 2).re =
          -Real.pi / a * ((p.2 : ℝ) - b₀) ^ 2 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hre2 : (-(Real.pi : ℂ) * (quadForm S (intVec p.1) : ℂ) +
          2 * (Real.pi : ℂ) * I *
            (((b' + (((p.2 : ℝ) - b₀) / a) • v) ⬝ᵥ intVec p.1 : ℝ) : ℂ)).re =
          -Real.pi * quadForm S (intVec p.1) := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre1, hre2, mul_comm]
    have hmid_summ' : Summable (Function.uncurry fun (x' : Fin m → ℤ) (k : ℤ) =>
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((k : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec x') : ℂ) +
          2 * (Real.pi : ℂ) * I *
            (((b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' : ℝ) : ℂ))) := hmid_summ
    rw [← hmid_summ'.tsum_comm]
    have hinner_ih : ∀ k : ℤ,
        (∑' x' : Fin m → ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((k : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec x') : ℂ) +
            2 * (Real.pi : ℂ) * I *
              (((b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' : ℝ) : ℂ))) =
        (Real.sqrt S.det : ℂ)⁻¹ *
          ∑' y' : Fin m → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
              (quadForm Q⁻¹ (intVec (eZ (k, y')) - b) : ℂ)) := by
      intro k
      rw [tsum_mul_left, ih S hS_posDef (b' + (((k : ℝ) - b₀) / a) • v)]
      rw [← mul_assoc, mul_comm _ (Real.sqrt S.det : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun y' => ?_
      rw [← Complex.exp_add]
      congr 1
      have heZ_sub : intVec (eZ (k, y')) - b = Fin.cons ((k : ℝ) - b₀) (intVec y' - b') := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [intVec, eZ, b₀, b']
      have hqinv := hQinv_quad ((k : ℝ) - b₀) (intVec y' - b')
      have hsub_eq : intVec y' - (b' + (((k : ℝ) - b₀) / a) • v) =
          (intVec y' - b') - (((k : ℝ) - b₀) / a) • v := by ext i; simp; ring
      rw [heZ_sub, hqinv, hsub_eq]
      push_cast
      ring
    simp_rw [hinner_ih, tsum_mul_left, ← mul_assoc]
    have hsqrt_prod : (Real.sqrt a : ℂ)⁻¹ * (Real.sqrt S.det : ℂ)⁻¹ = (Real.sqrt Q.det : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul ha.le, ← hdet_eq]
    rw [hsqrt_prod]
    congr 1
    -- Recombine `∑' k, ∑' y'` into `∑' y : Fin (m + 1) → ℤ`.
    have hQinv_posDef : Q⁻¹.PosDef := by
      have hQunit : IsUnit Q.det := hQ_det.ne'.isUnit
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hQ.isHermitian.eq]
      · set z := Q⁻¹ *ᵥ w
        have hz_ne : z ≠ 0 := by
          intro h0
          apply hw
          calc w = (Q * Q⁻¹) *ᵥ w := by rw [Matrix.mul_nonsing_inv Q hQunit, one_mulVec]
            _ = Q *ᵥ z := by rw [mulVec_mulVec]
            _ = 0 := by rw [h0, mulVec_zero]
        have hpos := quadForm_pos_of_posDef hQ hz_ne
        have hQz : Q *ᵥ z = w := by
          simp only [z, mulVec_mulVec, Matrix.mul_nonsing_inv Q hQunit, one_mulVec]
        have hdot_sym : z ⬝ᵥ (Q *ᵥ z) = (Q *ᵥ z) ⬝ᵥ z := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [quadForm, hdot_sym, hQz] at hpos
        exact hpos
    have hrhs_summ : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec (eZ p) - b) : ℂ))) := by
      have hr := summable_exp_neg_pi_quadForm_shift hQinv_posDef b
      have hC : Summable (fun y : Fin (m + 1) → ℤ =>
          Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec y - b) : ℂ))) := by
        refine (hr.congr fun y => ?_).of_norm
        rw [Complex.norm_exp]
        simp
      exact eZ.summable_iff.mpr hC
    rw [← hrhs_summ.tsum_prod'
      (fun k => hrhs_summ.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    exact Equiv.tsum_eq eZ
      (fun y : Fin (m + 1) → ℤ =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec y - b) : ℂ)))

end

end ArtinLayerB
end

section
-- HeckeTheta.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean 4.33.1 port: mapDomain and explicitly typed interval membership. -/


/-!
# Hecke Theta Function and Weak FE-Pair for Number Fields (`ARTIN-B3` Part 2A)

Constructs the real-coordinate Minkowski embedding `coordVec : K → (CoordIdx K → ℝ)`, relates the
trace pairing `Tr_{K/ℚ}(x * z)` and positive-definite quadratic forms `idealQuadForm I y` for a
fractional ideal `I` and its trace-dual `dualUnit I`, deduces the exact Hecke theta transformation
from `GaussianLatticePoisson.tsum_cexp_neg_pi_quadForm`, integrates over the Dirichlet unit cube
`unitCube K` via Mathlib's `CanonicalEmbedding.expMapBasis`, and packages the class-group sum into
a `WeakFEPair ℂ` (`k = 1`, `ε = 1`, `f₀ = g₀ = classNumber K`) whose entire Mellin transform `Λ₀`
is uniformly bounded on `-1/2 ≤ Re s ≤ 3/2`.
-/



open Complex Filter Matrix MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units NumberField.Units.dirichletUnitTheorem Set
open scoped BigOperators Classical nonZeroDivisors Topology

namespace ArtinLayerB

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-! ### Part 1: Real Minkowski Coordinates, Trace Identity, and Dual Lattice -/

/-- Real Minkowski coordinate index: one coordinate per real place, two (`Re`, `Im`) per complex
place. Its cardinality equals `Module.finrank ℚ K`. -/
abbrev CoordIdx : Type _ :=
  {w : InfinitePlace K // w.IsReal} ⊕ ({w : InfinitePlace K // w.IsComplex} × Fin 2)

lemma card_coordIdx : Fintype.card (CoordIdx K) = Module.finrank ℚ K := by
  simp only [CoordIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  dsimp only [nrRealPlaces, nrComplexPlaces] at h
  omega

/-- Canonical equivalence `Fin (finrank ℚ K) ≃ CoordIdx K`. -/
def eIdx : Fin (Module.finrank ℚ K) ≃ CoordIdx K :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_coordIdx])

/-- Real coordinate embedding `Φ : K → (CoordIdx K → ℝ)` scaling complex coordinates by `√2`. -/
def coordVec {K : Type*} [Field K] [NumberField K] (x : K) : CoordIdx K → ℝ
  | Sum.inl w => w.1.embedding_of_isReal w.2 x
  | Sum.inr (w, ⟨0, _⟩) => Real.sqrt 2 * (w.1.embedding x).re
  | Sum.inr (w, ⟨1, _⟩) => Real.sqrt 2 * (w.1.embedding x).im

/-- Sign vector `+1` on real and `Re` coordinates, `-1` on `Im` coordinates. -/
def coordSign {K : Type*} [Field K] [NumberField K] : CoordIdx K → ℝ
  | Sum.inl _ => 1
  | Sum.inr (_, ⟨0, _⟩) => 1
  | Sum.inr (_, ⟨1, _⟩) => -1

/-- Weight vector assigning `y w` to every coordinate belonging to infinite place `w`. -/
def coordWeight {K : Type*} [Field K] [NumberField K] (y : InfinitePlace K → ℝ) :
    CoordIdx K → ℝ
  | Sum.inl w => y w.1
  | Sum.inr (w, _) => y w.1

lemma coordVec_add {K : Type*} [Field K] [NumberField K] (x y : K) (i : CoordIdx K) :
    coordVec (x + y) i = coordVec x i + coordVec y i := by
  rcases i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordVec]
  · interval_cases k <;> simp [coordVec, mul_add]

lemma coordVec_smul {K : Type*} [Field K] [NumberField K] (r : ℚ) (x : K) (i : CoordIdx K) :
    coordVec (r • x) i = (r : ℝ) * coordVec x i := by
  have hsmul : r • x = (r : K) * x := by rw [Algebra.smul_def, eq_ratCast]
  rw [hsmul]
  rcases i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordVec, map_mul, map_ratCast]
  · interval_cases k
    · simp only [coordVec, map_mul, map_ratCast, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, zero_mul, sub_zero]
      ring
    · simp only [coordVec, map_mul, map_ratCast, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, zero_mul, add_zero]
      ring

lemma coordVec_sum {K : Type*} [Field K] [NumberField K] {ι : Type*} (s : Finset ι)
    (f : ι → K) (i : CoordIdx K) :
    coordVec (∑ j ∈ s, f j) i = ∑ j ∈ s, coordVec (f j) i := by
  induction s using Finset.induction_on with
  | empty =>
    rcases i with w | ⟨w, ⟨k, hk⟩⟩
    · simp [coordVec]
    · interval_cases k <;> simp [coordVec]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, coordVec_add, ih, Finset.sum_insert has]

lemma coordSign_sq {K : Type*} [Field K] [NumberField K] (i : CoordIdx K) :
    coordSign i * coordSign i = 1 := by
  rcases i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordSign]
  · interval_cases k <;> simp [coordSign]

/-- Exact trace pairing in real Minkowski coordinates:
`∑ i, coordSign i * coordVec x i * coordVec z i = Tr_{K/ℚ}(x * z)`. -/
theorem sum_coordSign_mul_coordVec {K : Type*} [Field K] [NumberField K] (x z : K) :
    (∑ i : CoordIdx K, coordSign i * coordVec x i * coordVec z i) =
      (Algebra.trace ℚ K (x * z) : ℝ) := by
  have htrC : ((Algebra.trace ℚ K (x * z) : ℚ) : ℂ) =
      ∑ φ : K →+* ℂ, φ (x * z) := by
    have h1 := _root_.trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := x * z)
    have halg : (algebraMap ℚ ℂ) (Algebra.trace ℚ K (x * z)) =
        ((Algebra.trace ℚ K (x * z) : ℚ) : ℂ) := by simp
    rw [← halg, h1]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm _ _ fun _ => rfl
  have hre : (Algebra.trace ℚ K (x * z) : ℝ) = (∑ φ : K →+* ℂ, φ (x * z)).re := by
    have := congr_arg Complex.re htrC
    simpa [Complex.ratCast_re] using this
  rw [hre, Complex.re_sum]
  rw [← Finset.univ.sum_fiberwise (fun φ : K →+* ℂ => InfinitePlace.mk φ)]
  rw [NumberField.InfinitePlace.sum_eq_sum_add_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hfib : Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w.1) =
        {w.1.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      conv_lhs => rw [← mk_embedding w.1]
      rw [mk_eq_iff, eq_comm (a := φ)]
      constructor
      · rintro (h | h)
        · exact h
        · have := congr_arg ComplexEmbedding.conjugate h
          rw [ComplexEmbedding.involutive_conjugate K φ,
            conjugate_embedding_eq_of_isReal w.2] at this
          exact this.symm
      · rintro rfl; exact Or.inl rfl
    rw [hfib, Finset.sum_singleton]
    have hxz : w.1.embedding (x * z) =
        ((w.1.embedding_of_isReal w.2 (x * z) : ℝ) : ℂ) :=
      (embedding_of_isReal_apply w.2 (x * z)).symm
    rw [hxz, Complex.ofReal_re, map_mul]
    simp [coordSign, coordVec]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hne : w.1.embedding ≠ ComplexEmbedding.conjugate w.1.embedding := by
      intro h
      exact not_isReal_iff_isComplex.mpr w.2
        (isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h.symm))
    have hfib : Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w.1) =
        {w.1.embedding, ComplexEmbedding.conjugate w.1.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      conv_lhs => rw [← mk_embedding w.1]
      rw [mk_eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · have := congr_arg ComplexEmbedding.conjugate h
          rw [ComplexEmbedding.involutive_conjugate K φ] at this
          exact Or.inr this
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (ComplexEmbedding.involutive_conjugate K _)
    rw [hfib, Finset.sum_pair hne]
    simp only [ComplexEmbedding.conjugate_coe_eq, Complex.conj_re, Complex.conj_im,
      Fin.sum_univ_two, coordSign, coordVec, map_mul, Complex.mul_re]
    ring_nf
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring

/-- Exact positive-definite quadratic form in real Minkowski coordinates:
`∑ i, coordWeight y i * (coordVec x i)^2 = ∑ w, w.mult * y w * (w x)^2`. -/
theorem sum_coordWeight_mul_coordVec_sq {K : Type*} [Field K] [NumberField K]
    (y : InfinitePlace K → ℝ) (x : K) :
    (∑ i : CoordIdx K, coordWeight y i * (coordVec x i) ^ 2) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * y w * (w x) ^ 2 := by
  rw [NumberField.InfinitePlace.sum_eq_sum_add_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mult_isReal w, Nat.cast_one, one_mul, ← norm_embedding_of_isReal w.2 x]
    simp [coordWeight, coordVec, sq_abs]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mult_isComplex w, Nat.cast_ofNat, ← norm_embedding_eq w.1 x, Fin.sum_univ_two]
    simp only [coordWeight, coordVec]
    have hnorm : ‖w.1.embedding x‖ ^ 2 = (w.1.embedding x).re ^ 2 + (w.1.embedding x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring

/-- The determinant of `diagonal (coordWeight y ∘ eIdx K)` equals `∏ w, (y w)^(w.mult)`. -/
lemma prod_coordWeight_eq {K : Type*} [Field K] [NumberField K] (y : InfinitePlace K → ℝ) :
    (∏ i : Fin (Module.finrank ℚ K), coordWeight y (eIdx K i)) =
      ∏ w : InfinitePlace K, (y w) ^ w.mult := by
  rw [Fintype.prod_equiv (eIdx K) _ (coordWeight y) fun _ => rfl]
  rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod,
    Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal w, pow_one]; rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex w, Fin.prod_univ_two, sq]; rfl

/-- Fractional ideal `dual ℤ ℚ I` packaged as a unit of `FractionalIdeal (𝓞 K)⁰ K`. -/
def dualUnit {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ I.1) (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

@[simp]
lemma dualUnit_val {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (dualUnit I).1 = FractionalIdeal.dual ℤ ℚ I.1 := rfl

/-- `ℚ`-basis of `K` indexed by `Fin (finrank ℚ K)` that spans `I` over `ℤ`. -/
def idealBasis {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Basis (Fin (Module.finrank ℚ K)) ℚ K :=
  (NumberField.basisOfFractionalIdeal K I).reindex
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,
        ← Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal K I)]))

lemma mem_span_idealBasis {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ Submodule.span ℤ (Set.range (idealBasis I)) ↔ x ∈ (I.1 : Set K) := by
  unfold idealBasis
  rw [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact NumberField.mem_span_basisOfFractionalIdeal K

lemma mem_span_idealBasis_traceDual {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ Submodule.span ℤ (Set.range (idealBasis I).traceDual) ↔ x ∈ ((dualUnit I).1 : Set K) := by
  have hspan : (I.1 : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (idealBasis I)) := by
    ext y; exact (mem_span_idealBasis I y).symm
  have htd := Submodule.traceDual_span_of_basis (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K)
    (I.1 : Submodule (𝓞 K) K) (idealBasis I) hspan
  have hcoe : ((dualUnit I).1 : Submodule (𝓞 K) K) =
      Submodule.traceDual ℤ ℚ (I.1 : Submodule (𝓞 K) K) :=
    FractionalIdeal.coe_dual ℤ ℚ (Units.ne_zero I)
  have hmem_iff : x ∈ ((dualUnit I).1 : Submodule (𝓞 K) K) ↔
      x ∈ (Submodule.traceDual ℤ ℚ (I.1 : Submodule (𝓞 K) K)).restrictScalars ℤ := by
    rw [hcoe]; rfl
  change x ∈ Submodule.span ℤ (Set.range (idealBasis I).traceDual) ↔
    x ∈ ((dualUnit I).1 : Submodule (𝓞 K) K)
  rw [hmem_iff, htd]

/-- Embedding matrix `M_{i, j} = coordVec (b j) (eIdx i)` for any `ℚ`-basis `b` of `K`. -/
def basisCoordMatrix {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  Matrix.of fun i j => coordVec (b j) (eIdx K i)

/-- Diagonal sign matrix `Σ = diag(coordSign ∘ eIdx K)`. -/
def signMatrix (K : Type*) [Field K] [NumberField K] :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  Matrix.diagonal fun i => coordSign (eIdx K i)

lemma signMatrix_mul_self : signMatrix K * signMatrix K = 1 := by
  ext i j
  simp only [signMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact coordSign_sq (eIdx K i)
  · rfl

lemma abs_det_signMatrix : |(signMatrix K).det| = 1 := by
  rw [signMatrix, Matrix.det_diagonal, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases eIdx K i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordSign]
  · interval_cases k <;> simp [coordSign]

lemma basisCoordMatrix_transpose_mul_sign_mul {K : Type*} [Field K] [NumberField K]
    (b₁ b₂ : Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    (basisCoordMatrix b₁)ᵀ * signMatrix K * basisCoordMatrix b₂ =
      Matrix.of fun j k => (Algebra.trace ℚ K (b₁ j * b₂ k) : ℝ) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisCoordMatrix, signMatrix,
    Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← sum_coordSign_mul_coordVec (b₁ j) (b₂ k)]
  rw [← Fintype.sum_equiv (eIdx K) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma traceDual_orthogonality {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    (basisCoordMatrix b.traceDual)ᵀ * signMatrix K * basisCoordMatrix b = 1 := by
  rw [basisCoordMatrix_transpose_mul_sign_mul]
  ext j k
  simp only [Matrix.of_apply, Matrix.one_apply, mul_comm (b.traceDual j) (b k),
    Module.Basis.trace_mul_traceDual]
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := Ne.symm h
    simp [h, h']

/-- Positive-definite quadratic form matrix `Q(b, y) = M(b)ᵀ · D(y) · M(b)`. -/
def basisQuadMatrix {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) (y : InfinitePlace K → ℝ) :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  (basisCoordMatrix b)ᵀ * Matrix.diagonal (fun i => coordWeight y (eIdx K i)) *
    basisCoordMatrix b

lemma basisQuadMatrix_quadForm {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) (y : InfinitePlace K → ℝ)
    (z : Fin (Module.finrank ℚ K) → ℤ) :
    quadForm (basisQuadMatrix b y) (intVec z) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * y w * (w (∑ j, (z j : ℚ) • b j)) ^ 2 := by
  rw [← sum_coordWeight_mul_coordVec_sq y (∑ j, (z j : ℚ) • b j)]
  rw [← Fintype.sum_equiv (eIdx K) _ _ fun _ => rfl]
  unfold quadForm basisQuadMatrix
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, basisCoordMatrix,
    Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, intVec]
  have hlin : ∀ i : Fin (Module.finrank ℚ K),
      coordVec (∑ j, (z j : ℚ) • b j) (eIdx K i) =
        ∑ j, (z j : ℝ) * coordVec (b j) (eIdx K i) := by
    intro i
    rw [coordVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordVec_smul]; push_cast; rfl
  simp_rw [hlin, sq, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma basisQuadMatrix_posDef {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) {y : InfinitePlace K → ℝ}
    (hy : ∀ w, 0 < y w) :
    (basisQuadMatrix b y).PosDef := by
  have hM_inv : IsUnit (basisCoordMatrix b).det := by
    have h1 := congr_arg Matrix.det (traceDual_orthogonality b)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold basisQuadMatrix
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · set u := basisCoordMatrix b *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hv
      have h1 : ((basisCoordMatrix b)⁻¹ * basisCoordMatrix b) *ᵥ v = 0 := by
        rw [← Matrix.mulVec_mulVec]
        change (basisCoordMatrix b)⁻¹ *ᵥ u = 0
        rw [h0, Matrix.mulVec_zero]
      rwa [Matrix.nonsing_inv_mul _ hM_inv, Matrix.one_mulVec] at h1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
    have hval : star v ⬝ᵥ (basisQuadMatrix b y *ᵥ v) =
        ∑ i, coordWeight y (eIdx K i) * (u i) ^ 2 := by
      unfold basisQuadMatrix
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change v ⬝ᵥ ((basisCoordMatrix b)ᵀ *ᵥ
        (Matrix.diagonal (fun i => coordWeight y (eIdx K i)) *ᵥ u)) = _
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hval]
    have hpos : ∀ i, 0 < coordWeight y (eIdx K i) := by
      intro i
      rcases eIdx K i with w | ⟨w, _⟩ <;> exact hy w.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩

lemma basisQuadMatrix_inv {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) {y : InfinitePlace K → ℝ}
    (hy : ∀ w, 0 < y w) :
    (basisQuadMatrix b y)⁻¹ = basisQuadMatrix b.traceDual (fun w => (y w)⁻¹) := by
  have hD_inv : Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
      Matrix.diagonal (fun i => coordWeight y (eIdx K i)) = 1 := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rcases eIdx K i with w | ⟨w, _⟩ <;> exact inv_mul_cancel₀ (hy w.1).ne'
    · rfl
  have hM_prod : basisCoordMatrix b.traceDual * (basisCoordMatrix b)ᵀ = signMatrix K := by
    have h1 := traceDual_orthogonality b
    have hdet : IsUnit (basisCoordMatrix b).det := by
      have hd := congr_arg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd)
    have hinv : (basisCoordMatrix b.traceDual)ᵀ * signMatrix K = (basisCoordMatrix b)⁻¹ := by
      have h1' := congr_arg (· * (basisCoordMatrix b)⁻¹) h1
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet] using h1'
    have h2 : basisCoordMatrix b * ((basisCoordMatrix b.traceDual)ᵀ * signMatrix K) = 1 := by
      rw [hinv, Matrix.mul_nonsing_inv _ hdet]
    have h3 : (basisCoordMatrix b * (basisCoordMatrix b.traceDual)ᵀ) * signMatrix K = 1 := by
      simpa [Matrix.mul_assoc] using h2
    have h4 : basisCoordMatrix b * (basisCoordMatrix b.traceDual)ᵀ = signMatrix K := by
      have := congr_arg (· * signMatrix K) h3
      simpa [Matrix.mul_assoc, signMatrix_mul_self] using this
    have h5 := congr_arg Matrix.transpose h4
    simpa [Matrix.transpose_mul, signMatrix, Matrix.diagonal_transpose] using h5
  have hcomm : Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
      signMatrix K = signMatrix K *
      Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) := by
    ext i j
    simp only [signMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hmul : basisQuadMatrix b.traceDual (fun w => (y w)⁻¹) * basisQuadMatrix b y = 1 := by
    unfold basisQuadMatrix
    calc (basisCoordMatrix b.traceDual)ᵀ *
            Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
            basisCoordMatrix b.traceDual *
            ((basisCoordMatrix b)ᵀ * Matrix.diagonal (fun i => coordWeight y (eIdx K i)) *
              basisCoordMatrix b)
        = (basisCoordMatrix b.traceDual)ᵀ *
            (Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
              (basisCoordMatrix b.traceDual * (basisCoordMatrix b)ᵀ)) *
            Matrix.diagonal (fun i => coordWeight y (eIdx K i)) * basisCoordMatrix b := by
          simp only [Matrix.mul_assoc]
      _ = (basisCoordMatrix b.traceDual)ᵀ * signMatrix K *
            (Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
              Matrix.diagonal (fun i => coordWeight y (eIdx K i))) *
            basisCoordMatrix b := by
          rw [hM_prod, hcomm]; simp only [Matrix.mul_assoc]
      _ = (basisCoordMatrix b.traceDual)ᵀ * signMatrix K * basisCoordMatrix b := by
          rw [hD_inv, Matrix.mul_one]
      _ = 1 := traceDual_orthogonality b
  exact Matrix.inv_eq_left_inv hmul

lemma abs_det_basisCoordMatrix_idealBasis {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    |(basisCoordMatrix (idealBasis I)).det| =
      Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) := by
  have htrace : (basisCoordMatrix (idealBasis I))ᵀ * signMatrix K *
      basisCoordMatrix (idealBasis I) =
      (Algebra.traceMatrix ℚ (idealBasis I)).map (algebraMap ℚ ℝ) := by
    rw [basisCoordMatrix_transpose_mul_sign_mul]
    ext j k; simp [Algebra.traceMatrix, Algebra.traceForm_apply]
  have hdet_sq : |(basisCoordMatrix (idealBasis I)).det| ^ 2 =
      |(Algebra.discr ℚ (idealBasis I) : ℝ)| := by
    have hd := congr_arg (fun M => |M.det|) htrace
    simp only [Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_det_signMatrix, mul_one,
      ← sq] at hd
    rw [hd, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def]
    rfl
  -- Relate `Algebra.discr ℚ (idealBasis I)` to `NumberField.discr K * (absNorm I)^2`.
  let eInt : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin (Module.finrank ℚ K) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (NumberField.integralBasis K)])
  let bInt : Basis (Fin (Module.finrank ℚ K)) ℚ K := (NumberField.integralBasis K).reindex eInt
  let P : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ :=
    bInt.toMatrix (idealBasis I)
  have hvec : (idealBasis I : Fin (Module.finrank ℚ K) → K) =
      (bInt : Fin (Module.finrank ℚ K) → K) ᵥ* P.map (algebraMap ℚ K) := by
    ext j
    simp only [P, Matrix.vecMul, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      mul_comm (bInt _), ← Algebra.smul_def]
    exact (bInt.sum_repr (idealBasis I j)).symm
  have hdiscr_ch : Algebra.discr ℚ (idealBasis I) = P.det ^ 2 * Algebra.discr ℚ bInt := by
    conv_lhs => rw [hvec]
    exact Algebra.discr_of_matrix_vecMul bInt P
  have hdiscr_int : Algebra.discr ℚ bInt = (NumberField.discr K : ℚ) := by
    dsimp only [bInt]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have hP_det : |P.det| = FractionalIdeal.absNorm I.1 := by
    let eI : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ I.1 :=
      eInt.trans (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin,
          ← Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal K I)])).symm
    have h1 := NumberField.det_basisOfFractionalIdeal_eq_absNorm K I eI
    rw [← h1]
    have hP_eq : P.det =
        (NumberField.integralBasis K).det
          ((NumberField.basisOfFractionalIdeal K I).reindex eI.symm) := by
      rw [Basis.det_apply]
      have hsub : P = Matrix.reindex eInt eInt
          ((NumberField.integralBasis K).toMatrix
            ((NumberField.basisOfFractionalIdeal K I).reindex eI.symm)) := by
        ext i j
        simp only [P, bInt, idealBasis, Matrix.reindex_apply, Matrix.submatrix_apply,
          Basis.toMatrix_apply, Basis.coe_reindex, Basis.repr_reindex,
          Finsupp.mapDomain_equiv_apply, Function.comp_apply, eI, Equiv.symm_symm,
          Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hsub, Matrix.det_reindex_self]
    rw [hP_eq]
  have hsq_eq : |(basisCoordMatrix (idealBasis I)).det| ^ 2 =
      (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ)) ^ 2 := by
    rw [hdet_sq, hdiscr_ch, hdiscr_int]
    push_cast
    rw [abs_mul, abs_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), mul_comm]
    congr 2
    exact_mod_cast hP_det
  have hrhs_nn : 0 ≤ Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast FractionalIdeal.absNorm_nonneg I.1)
  nlinarith [abs_nonneg (basisCoordMatrix (idealBasis I)).det, hrhs_nn, hsq_eq]

lemma absNorm_dualUnit {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal.absNorm (dualUnit I).1 : ℝ) =
      (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ))⁻¹ := by
  -- Both `idealBasis (dualUnit I)` and `(idealBasis I).traceDual` span `(dualUnit I).1` over `ℤ`,
  -- so the base-change matrix between them is unimodular (`|det| = 1`), equating `|det M|`.
  let bD := idealBasis (dualUnit I)
  let bT := (idealBasis I).traceDual
  have hdet_eq : |(basisCoordMatrix bD).det| = |(basisCoordMatrix bT).det| := by
    let A : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ := bT.toMatrix bD
    let B : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ := bD.toMatrix bT
    have hAB : A * B = 1 := Basis.toMatrix_mul_toMatrix_flip bT bD
    have hA_int : ∀ i j, ∃ z : ℤ, A i j = z := by
      intro i j
      have hmem : bD j ∈ Submodule.span ℤ (Set.range bT) :=
        (mem_span_idealBasis_traceDual I (bD j)).mpr
          ((mem_span_idealBasis (dualUnit I) (bD j)).mp (Submodule.subset_span ⟨j, rfl⟩))
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc' : ∑ k, (c k : ℚ) • bT k = bD j := by
        simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc
      refine ⟨c i, ?_⟩
      simp only [A, Basis.toMatrix_apply, ← hc', map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hB_int : ∀ i j, ∃ z : ℤ, B i j = z := by
      intro i j
      have hmem : bT j ∈ Submodule.span ℤ (Set.range bD) :=
        (mem_span_idealBasis (dualUnit I) (bT j)).mpr
          ((mem_span_idealBasis_traceDual I (bT j)).mp (Submodule.subset_span ⟨j, rfl⟩))
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc' : ∑ k, (c k : ℚ) • bD k = bT j := by
        simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc
      refine ⟨c i, ?_⟩
      simp only [B, Basis.toMatrix_apply, ← hc', map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let AZ : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ :=
      Matrix.of fun i j => (hA_int i j).choose
    let BZ : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ :=
      Matrix.of fun i j => (hB_int i j).choose
    have hAZ : AZ.map (Int.castRingHom ℚ) = A := by
      ext i j; exact (hA_int i j).choose_spec.symm
    have hBZ : BZ.map (Int.castRingHom ℚ) = B := by
      ext i j; exact (hB_int i j).choose_spec.symm
    have hdetZ : AZ.det * BZ.det = 1 := by
      have h1 := congr_arg Matrix.det hAB
      rw [Matrix.det_mul, Matrix.det_one, ← hAZ, ← hBZ,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, ← RingHom.map_det, ← map_mul] at h1
      simp only [Int.coe_castRingHom] at h1
      exact_mod_cast h1
    have hdetA : |A.det| = 1 := by
      have h1 : |AZ.det| = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [← hAZ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp only [Int.coe_castRingHom]
      exact_mod_cast h1
    have hM_ch : basisCoordMatrix bD = basisCoordMatrix bT * A.map (algebraMap ℚ ℝ) := by
      ext i j
      simp only [basisCoordMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
      have hrepr : bD j = ∑ k, A k j • bT k := by
        simp [A, Basis.toMatrix_apply]
      rw [hrepr, coordVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coordVec_smul]
      change (A k j : ℝ) * coordVec (bT k) (eIdx K i) =
        coordVec (bT k) (eIdx K i) * (A k j : ℝ)
      ring
    rw [hM_ch, Matrix.det_mul, abs_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hA_real : |(algebraMap ℚ ℝ A.det)| = 1 := by
      change |(A.det : ℝ)| = 1; exact_mod_cast hdetA
    rw [hA_real, mul_one]
  have hprod1 : |(basisCoordMatrix bT).det| * |(basisCoordMatrix (idealBasis I)).det| = 1 := by
    have h1 := congr_arg (fun M => |M.det|) (traceDual_orthogonality (idealBasis I))
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, abs_mul, abs_one,
      abs_det_signMatrix, mul_one] at h1
    exact h1
  rw [← hdet_eq, abs_det_basisCoordMatrix_idealBasis (dualUnit I),
    abs_det_basisCoordMatrix_idealBasis I] at hprod1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI_pos : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm)
  have hprod2 : (FractionalIdeal.absNorm (dualUnit I).1 : ℝ) *
      (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ)) = 1 := by
    have hsq : Real.sqrt |(NumberField.discr K : ℝ)| * Real.sqrt |(NumberField.discr K : ℝ)| =
        |(NumberField.discr K : ℝ)| := Real.mul_self_sqrt hdiscr_pos.le
    calc (FractionalIdeal.absNorm (dualUnit I).1 : ℝ) *
            (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ))
        = (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm (dualUnit I).1 : ℝ)) *
            (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ)) := by
          conv_lhs => rw [← hsq]
          ring
      _ = 1 := hprod1
  exact eq_inv_of_mul_eq_one_left hprod2

/-! ### Part 2: Hecke Theta Function and Exact Poisson Functional Equation -/

/-- Hecke theta series of a fractional ideal `I` at positive weights `y : InfinitePlace K → ℝ`. -/
def thetaIdeal {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : InfinitePlace K → ℝ) : ℝ :=
  ∑' x : I.1, Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * y w * (w (x : K)) ^ 2)

/-- `ℤ`-lattice equivalence `(Fin (finrank ℚ K) → ℤ) ≃ I.1` from `idealBasis I`. -/
def idealLatticeEquiv {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ ↥I.1 :=
  Equiv.ofBijective
    (fun z => ⟨∑ j, (z j : ℚ) • idealBasis I j,
      (mem_span_idealBasis I _).mp (Submodule.sum_mem _ fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩))⟩)
    ⟨fun z₁ z₂ h => by
      have hK : (∑ j, (z₁ j : ℚ) • idealBasis I j) = ∑ j, (z₂ j : ℚ) • idealBasis I j :=
        congr_arg Subtype.val h
      ext j
      have hrepr := congr_arg (fun v => (idealBasis I).repr v j) hK
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      exact_mod_cast hrepr,
    fun ⟨x, hx⟩ => by
      have hmem := (mem_span_idealBasis I x).mpr hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      refine ⟨fun j => c j, Subtype.ext ?_⟩
      simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc⟩

/-- `ℤ`-lattice equivalence `(Fin (finrank ℚ K) → ℤ) ≃ (dualUnit I).1` via `traceDual`. -/
def dualLatticeEquiv {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ ↥(dualUnit I).1 :=
  Equiv.ofBijective
    (fun z => ⟨∑ j, (z j : ℚ) • (idealBasis I).traceDual j,
      (mem_span_idealBasis_traceDual I _).mp (Submodule.sum_mem _ fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩))⟩)
    ⟨fun z₁ z₂ h => by
      have hK : (∑ j, (z₁ j : ℚ) • (idealBasis I).traceDual j) =
          ∑ j, (z₂ j : ℚ) • (idealBasis I).traceDual j := congr_arg Subtype.val h
      ext j
      have hrepr := congr_arg (fun v => (idealBasis I).traceDual.repr v j) hK
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      exact_mod_cast hrepr,
    fun ⟨x, hx⟩ => by
      have hmem := (mem_span_idealBasis_traceDual I x).mpr hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      refine ⟨fun j => c j, Subtype.ext ?_⟩
      simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc⟩

/-- **Exact Hecke Theta Functional Equation** from `tsum_cexp_neg_pi_quadForm`. -/
theorem thetaIdeal_transform {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {y : InfinitePlace K → ℝ} (hy : ∀ w, 0 < y w) :
    thetaIdeal I y =
      (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) *
        ∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) / 2))⁻¹ *
      thetaIdeal (dualUnit I) (fun w => (y w)⁻¹) := by
  have hP := tsum_cexp_neg_pi_quadForm (basisQuadMatrix (idealBasis I) y)
    (basisQuadMatrix_posDef (idealBasis I) hy) 0
  have hQ_det : Real.sqrt (basisQuadMatrix (idealBasis I) y).det =
      Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) *
        ∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) / 2) := by
    have hdet : (basisQuadMatrix (idealBasis I) y).det =
        |(basisCoordMatrix (idealBasis I)).det| ^ 2 * ∏ w : InfinitePlace K, (y w) ^ w.mult := by
      unfold basisQuadMatrix
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
        prod_coordWeight_eq]
      ring_nf; rw [sq_abs]; ring
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
      abs_det_basisCoordMatrix_idealBasis I]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (hy w).le _)]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy w).le, mul_one_div]
  have hP_re := congr_arg Complex.re hP
  have hlhs_summ : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I) y) (intVec z)) := by
    simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift
      (basisQuadMatrix_posDef (idealBasis I) hy) 0
  have hrhs_summ : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I).traceDual
        (fun w => (y w)⁻¹)) (intVec z)) := by
    simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift
      (basisQuadMatrix_posDef (idealBasis I).traceDual fun w => inv_pos.mpr (hy w)) 0
  have hlhs_eq : (∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm (basisQuadMatrix (idealBasis I) y) (intVec z) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((0 ⬝ᵥ intVec z : ℝ) : ℂ))).re = thetaIdeal I y := by
    have h1 : ∀ z, Complex.exp (-(Real.pi : ℂ) *
        (quadForm (basisQuadMatrix (idealBasis I) y) (intVec z) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((0 ⬝ᵥ intVec z : ℝ) : ℂ)) =
        ((Real.exp (-Real.pi *
          quadForm (basisQuadMatrix (idealBasis I) y) (intVec z)) : ℝ) : ℂ) := by
      intro z; simp [Complex.ofReal_exp]
    simp_rw [h1, Complex.re_tsum (Complex.summable_ofReal.mpr hlhs_summ), Complex.ofReal_re]
    symm
    rw [thetaIdeal]
    symm
    rw [← Equiv.tsum_eq (idealLatticeEquiv I)]
    refine tsum_congr fun z => ?_
    rw [basisQuadMatrix_quadForm]; rfl
  have hrhs_eq : (((Real.sqrt (basisQuadMatrix (idealBasis I) y).det : ℂ)⁻¹) *
        ∑' z : Fin (Module.finrank ℚ K) → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
            (quadForm (basisQuadMatrix (idealBasis I) y)⁻¹ (intVec z - 0) : ℂ))).re =
      (Real.sqrt (basisQuadMatrix (idealBasis I) y).det)⁻¹ *
        thetaIdeal (dualUnit I) (fun w => (y w)⁻¹) := by
    rw [basisQuadMatrix_inv (idealBasis I) hy]
    have h1 : ∀ z, Complex.exp (-(Real.pi : ℂ) *
        (quadForm (basisQuadMatrix (idealBasis I).traceDual
          (fun w => (y w)⁻¹)) (intVec z - 0) : ℂ)) =
        ((Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I).traceDual
          (fun w => (y w)⁻¹)) (intVec z)) : ℝ) : ℂ) := by
      intro z; simp [Complex.ofReal_exp]
    simp_rw [h1]
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_tsum (Complex.summable_ofReal.mpr hrhs_summ)]
    simp only [Complex.ofReal_re]
    congr 1
    symm
    rw [thetaIdeal, ← Equiv.tsum_eq (dualLatticeEquiv I)]
    refine tsum_congr fun z => ?_
    rw [basisQuadMatrix_quadForm]; rfl
  rw [hlhs_eq, hrhs_eq, hQ_det] at hP_re
  exact hP_re

/-- Multiplication by any unit `η : (𝓞 K)ˣ` leaves `thetaIdeal I` invariant under scaling `y`. -/
lemma thetaIdeal_unit_scale {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : InfinitePlace K → ℝ) (η : (𝓞 K)ˣ) :
    thetaIdeal I (fun w => (w (η : K)) ^ 2 * y w) = thetaIdeal I y := by
  let eη : ↥I.1 ≃ ↥I.1 :=
    { toFun := fun x => ⟨(η : K) * x.1, by
        have := (I.1 : Submodule (𝓞 K) K).smul_mem (η : 𝓞 K) x.2
        simpa [Algebra.smul_def] using this⟩
      invFun := fun x => ⟨((η⁻¹ : (𝓞 K)ˣ) : K) * x.1, by
        have := (I.1 : Submodule (𝓞 K) K).smul_mem ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) x.2
        simpa [Algebra.smul_def] using this⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (by
        dsimp only
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
          one_mul])
      right_inv := fun ⟨x, _⟩ => Subtype.ext (by
        dsimp only
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
          one_mul]) }
  unfold thetaIdeal
  conv_rhs => rw [← Equiv.tsum_eq eη]
  refine tsum_congr fun x => ?_
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  change (w.mult : ℝ) * ((w (η : K)) ^ 2 * y w) * (w x.1) ^ 2 =
    (w.mult : ℝ) * y w * (w ((η : K) * x.1)) ^ 2
  rw [map_mul, mul_pow]; ring

/-! ### Part 3: Dirichlet Unit-Cube Integration and `heckeWeakFEPair` -/

/-- Lift `u : {w : InfinitePlace K // w ≠ w₀} → ℝ` to `realSpace K` by placing `v` at `w₀`. -/
def unitCoord {K : Type*} [Field K] [NumberField K] (v : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  fun w => if h : w = w₀ then v else u ⟨w, h⟩

/-- The open unit cube `(0, 1)^{w ≠ w₀}` in unit-logarithm coordinates. -/
def unitCube (K : Type*) [Field K] [NumberField K] :
    Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1

lemma volume_unitCube : volume (unitCube K) = 1 := by
  rw [unitCube, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]

/-- Normalization scale `(√|d_K| * N(I))⁻¹` of a fractional ideal `I`. -/
def scaleI {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ))⁻¹

lemma scaleI_pos {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < scaleI I := by
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm
  unfold scaleI; positivity

lemma scaleI_dualUnit {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    scaleI (dualUnit I) = (scaleI I)⁻¹ := by
  unfold scaleI
  rw [absNorm_dualUnit I, inv_inv]
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm
  rw [mul_inv, inv_inv]
  field_simp [hI.ne', (Real.sqrt_pos.mpr hd).ne']
  rw [Real.sq_sqrt hd.le]

/-- Positive weights `y_w(I, t, u) = (scaleI I * t)^{2/n} * (expMapBasis (unitCoord 0 u) w)^2`. -/
def heckeY {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) : ℝ :=
  (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (expMapBasis (unitCoord 0 u) w) ^ 2

lemma heckeY_pos {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : ℝ} (ht : 0 < t) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) :
    0 < heckeY I t u w :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (scaleI_pos I) ht) _)
    (sq_pos_of_pos (expMapBasis_pos _ _))

/-- Product of all fundamental units `η_tot = ∏ i, fundSystem K i`. -/
def fundUnitProd (K : Type*) [Field K] [NumberField K] : (𝓞 K)ˣ :=
  ∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i)

lemma expMapBasis_unitCoord_one_sub {K : Type*} [Field K] [NumberField K]
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) :
    expMapBasis (unitCoord 0 (fun i => 1 - u i)) w =
      w (fundUnitProd K : K) * (expMapBasis (unitCoord 0 u) w)⁻¹ := by
  have h1 := congr_fun (expMapBasis_apply' (unitCoord 0 (fun i => 1 - u i))) w
  have h2 := congr_fun (expMapBasis_apply' (unitCoord 0 u)) w
  simp only [unitCoord, ↓reduceDIte, Real.exp_zero, Pi.smul_apply, one_smul] at h1 h2
  rw [h1, h2]
  have hη : w (fundUnitProd K : K) =
      ∏ i : {w : InfinitePlace K // w ≠ w₀}, w (fundSystem K (equivFinRank.symm i) : K) := by
    unfold fundUnitProd
    change w ((algebraMap (𝓞 K) K) ((Units.coeHom (𝓞 K))
      (∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i)))) = _
    rw [map_prod, map_prod, map_prod]
    rfl
  rw [hη, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < w (fundSystem K (equivFinRank.symm i) : K) :=
    pos_iff.mpr (by
      have hne : (fundSystem K (equivFinRank.symm i) : 𝓞 K) ≠ 0 := Units.ne_zero _
      exact (RingOfIntegers.coe_ne_zero_iff).mpr hne)
  simp only [i.2, ↓reduceDIte]
  rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le]

lemma thetaIdeal_heckeY_inv {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    thetaIdeal I (heckeY I (1 / t) u) =
      t * thetaIdeal (dualUnit I) (heckeY (dualUnit I) t (fun i => 1 - u i)) := by
  have ht1 : 0 < 1 / t := one_div_pos.mpr ht
  rw [thetaIdeal_transform I (heckeY_pos I ht1 u)]
  have hprod : Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) *
      ∏ w : InfinitePlace K, (heckeY I (1 / t) u w) ^ ((w.mult : ℝ) / 2) = 1 / t := by
    have hpow_prod : (∏ w : InfinitePlace K, (heckeY I (1 / t) u w) ^ ((w.mult : ℝ) / 2)) =
        scaleI I * (1 / t) := by
      unfold heckeY
      have hsplit : ∀ w : InfinitePlace K,
          ((scaleI I * (1 / t)) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (expMapBasis (unitCoord 0 u) w) ^ 2) ^ ((w.mult : ℝ) / 2) =
          (scaleI I * (1 / t)) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (expMapBasis (unitCoord 0 u) w) ^ w.mult := by
        intro w
        rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos (scaleI_pos I) ht1).le _) (sq_nonneg _),
          ← Real.rpow_mul (mul_pos (scaleI_pos I) ht1).le,
          show (2 : ℝ) / (Module.finrank ℚ K : ℝ) * ((w.mult : ℝ) / 2) =
            (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) by ring,
          ← Real.rpow_natCast (expMapBasis (unitCoord 0 u) w) 2,
          ← Real.rpow_mul (expMapBasis_pos _ _).le,
          show (2 : ℕ) * ((w.mult : ℝ) / 2) = (w.mult : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hunit : (∏ w : InfinitePlace K, (expMapBasis (unitCoord 0 u) w) ^ w.mult) = 1 := by
        rw [prod_expMapBasis_pow]; simp [unitCoord]
      rw [hunit, mul_one, ← Real.rpow_sum_of_pos (mul_pos (scaleI_pos I) ht1), ← Finset.sum_div]
      have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast sum_mult_eq (K := K)
      rw [hsum, div_self (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'),
        Real.rpow_one]
    rw [hpow_prod, ← mul_assoc, scaleI, mul_inv_cancel₀ (by
      have := scaleI_pos I; unfold scaleI at this; exact (inv_pos.mp this).ne'), one_mul]
  rw [hprod, one_div, inv_inv]
  congr 1
  let ηinv : (𝓞 K)ˣ := (fundUnitProd K)⁻¹
  have hfun : (fun w => (heckeY I t⁻¹ u w)⁻¹) =
      fun w => (w (ηinv : K)) ^ 2 * heckeY (dualUnit I) t (fun i => 1 - u i) w := by
    ext w
    unfold heckeY
    rw [mul_inv, ← Real.inv_rpow (mul_pos (scaleI_pos I) (inv_pos.mpr ht)).le,
      mul_inv, inv_inv, ← scaleI_dualUnit I, expMapBasis_unitCoord_one_sub u w, mul_pow]
    have hη_pos : 0 < w (fundUnitProd K : K) :=
      pos_iff.mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (Units.ne_zero _))
    have hη_inv : w (ηinv : K) = (w (fundUnitProd K : K))⁻¹ := by
      have h1 : w ((fundUnitProd K : K) * (ηinv : K)) = 1 := by
        have hmul : (fundUnitProd K : K) * (ηinv : K) = 1 := by
          rw [← map_mul, ← Units.val_mul]
          dsimp only [ηinv]
          rw [mul_inv_cancel, Units.val_one, map_one]
        rw [hmul, map_one]
      rw [map_mul] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [hη_inv]
    field_simp [hη_pos.ne', (expMapBasis_pos _ _).ne']
  rw [hfun, thetaIdeal_unit_scale]

/-- Integrated Hecke theta function `heckeF I t = ∫ u ∈ (0, 1)^r, thetaIdeal I (heckeY I t u)`. -/
def heckeF {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ((∫ u in unitCube K, thetaIdeal I (heckeY I t u) : ℝ) : ℂ)

/-- Uniform exponential tail bound for `thetaIdeal I (heckeY I t u) - 1` on `u ∈ [0, 1]^r`. -/
lemma exists_thetaIdeal_sub_one_bound {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ C > 0, ∃ α > 0, ∀ t ≥ (1 : ℝ), ∀ u ∈ unitCube K,
      0 ≤ thetaIdeal I (heckeY I t u) - 1 ∧
        thetaIdeal I (heckeY I t u) - 1 ≤
          C * Real.exp (-α * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) := by
  let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0 : {w : InfinitePlace K // w ≠ w₀} → ℝ),
    fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hmin_w : ∀ w : InfinitePlace K, ∃ c > 0, ∀ u ∈ S,
      c ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 := by
    intro w
    have hcont : Continuous fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        (expMapBasis (unitCoord 0 u) w) ^ 2 := by
      have hc0 : Continuous (unitCoord (K := K) 0) :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_const
          · simp [unitCoord, h]
            exact continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})
      exact ((continuous_apply w).comp ((continuous_expMapBasis K).comp hc0)).pow 2
    obtain ⟨u₀, hu₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    exact ⟨(expMapBasis (unitCoord 0 u₀) w) ^ 2, sq_pos_of_pos (expMapBasis_pos _ _),
      fun u hu => hmin hu⟩
  choose cw hcw_pos hcw_le using hmin_w
  let cU : ℝ := (Finset.univ.image cw).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hcU_pos : 0 < cU := by
    have hmem := Finset.min'_mem (Finset.univ.image cw)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    dsimp only [cU]; rw [← hw]; exact hcw_pos w
  have hcU_le : ∀ u ∈ S, ∀ w : InfinitePlace K, cU ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 := by
    intro u hu w
    exact (Finset.min'_le _ (cw w) (Finset.mem_image_of_mem cw (Finset.mem_univ w))).trans
      (hcw_le w u hu)
  obtain ⟨lam, hlam_pos, hlam_le⟩ :=
    exists_pos_lower_bound_of_posDef (basisQuadMatrix_posDef (idealBasis I) (fun _ => zero_lt_one))
  set γ : ℝ := Real.pi * (scaleI I) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU * lam
  have hγ_pos : 0 < γ := by
    have := scaleI_pos I; positivity
  have hsumm_half : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) := by
    have hM : (Matrix.diagonal fun _ : Fin (Module.finrank ℚ K) => (γ / (2 * Real.pi))).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.diagonal_transpose])
        fun v hv => ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
      exact Finset.sum_pos' (fun i _ => by
        have hpos : 0 < γ / (2 * Real.pi) := by positivity
        nlinarith [mul_self_nonneg (v i)])
        ⟨i₀, Finset.mem_univ _, by
          have hpos : 0 < γ / (2 * Real.pi) := by positivity
          have hv2 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
          nlinarith⟩
    refine (summable_exp_neg_pi_quadForm_shift hM 0).congr fun z => ?_
    congr 1
    simp only [quadForm, dotProduct, Matrix.mulVec_diagonal, sub_zero, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  set C : ℝ := (∑' z : Fin (Module.finrank ℚ K) → ℤ,
      Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2)) + 1
  refine ⟨C, by
    have hnn : 0 ≤ ∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) :=
      tsum_nonneg fun _ => Real.exp_nonneg _
    linarith,
    γ / 2, by positivity, fun t ht u hu => ?_⟩
  have huS : u ∈ S := fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
  have ht_pos : 0 < t := by linarith
  have hQ_pos := basisQuadMatrix_posDef (idealBasis I) (heckeY_pos I ht_pos u)
  have hsumm_t : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi *
        quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) := by
    simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift hQ_pos 0
  have htheta_eq : thetaIdeal I (heckeY I t u) =
      ∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-Real.pi *
          quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) := by
    rw [thetaIdeal, ← Equiv.tsum_eq (idealLatticeEquiv I)]
    refine tsum_congr fun z => ?_
    rw [basisQuadMatrix_quadForm]; rfl
  have hzero_term : Real.exp (-Real.pi *
      quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec 0)) = 1 := by
    have h0 : intVec (0 : Fin (Module.finrank ℚ K) → ℤ) = 0 := by ext i; simp [intVec]
    simp [h0, quadForm]
  have hsub_eq : thetaIdeal I (heckeY I t u) - 1 =
      ∑' z : Fin (Module.finrank ℚ K) → ℤ,
        if z = 0 then 0 else
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) := by
    rw [htheta_eq, ← hzero_term]
    have hsplit := hsumm_t.tsum_eq_add_tsum_ite (0 : Fin (Module.finrank ℚ K) → ℤ)
    linarith
  rw [hsub_eq]
  constructor
  · exact tsum_nonneg fun z => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]
  · have htn_ge1 : (1 : ℝ) ≤ t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
      Real.one_le_rpow ht (by positivity)
    have hpt : ∀ z : Fin (Module.finrank ℚ K) → ℤ,
        (if z = 0 then (0 : ℝ) else
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z))) ≤
        Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) *
          Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) := by
      intro z
      split_ifs with hz
      · positivity
      · rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hnz : (1 : ℝ) ≤ ∑ i, (intVec z i) ^ 2 := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
          have h1 : (1 : ℝ) ≤ (intVec z i₀) ^ 2 := by
            have : (1 : ℤ) ≤ |z i₀| := Int.one_le_abs hi₀
            have : (1 : ℝ) ≤ |(z i₀ : ℝ)| := by exact_mod_cast this
            simpa [intVec, sq_abs] using pow_le_pow_left₀ zero_le_one this 2
          exact h1.trans (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
        have hq_ge : (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU *
            quadForm (basisQuadMatrix (idealBasis I) (fun _ => 1)) (intVec z) ≤
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z) := by
          rw [basisQuadMatrix_quadForm, basisQuadMatrix_quadForm, Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          unfold heckeY
          have h1 := hcU_le u huS w
          have h2 : 0 ≤ (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
            Real.rpow_nonneg (mul_pos (scaleI_pos I) ht_pos).le _
          have h3 : 0 ≤ (w.mult : ℝ) * (w (∑ j, (z j : ℚ) • idealBasis I j)) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 h2,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3]
        have hq0 := hlam_le (intVec z)
        have hmul_rpow : (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) =
            (scaleI I) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) *
              t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
          Real.mul_rpow (scaleI_pos I).le ht_pos.le
        have hmain : γ * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) ≤
            Real.pi * quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z) := by
          have hstep1 : γ * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) =
              Real.pi * ((scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU) *
                (lam * ∑ i, (intVec z i) ^ 2) := by
            rw [hmul_rpow]; dsimp only [γ]; ring
          rw [hstep1]
          have hnn : 0 ≤ Real.pi * ((scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU) :=
            mul_nonneg Real.pi_pos.le (mul_nonneg
              (Real.rpow_nonneg (mul_pos (scaleI_pos I) ht_pos).le _) hcU_pos.le)
          have hstep2 := mul_le_mul_of_nonneg_left hq0 hnn
          nlinarith [Real.pi_pos, hq_ge]
        have hsplit_half : (γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) +
            (γ / 2) * (∑ i, (intVec z i) ^ 2) ≤
            γ * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) := by
          have h1 : t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
              t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) :=
            le_mul_of_one_le_right (by positivity) hnz
          have h2 : ∑ i, (intVec z i) ^ 2 ≤
              t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) :=
            le_mul_of_one_le_left (by positivity) htn_ge1
          nlinarith
        linarith
    have hsumm_lhs : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
        if z = 0 then (0 : ℝ) else
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) :=
      Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
        hpt (hsumm_half.mul_left _)
    have hle := Summable.tsum_le_tsum hpt hsumm_lhs (hsumm_half.mul_left _)
    rw [tsum_mul_left] at hle
    have hexp_nn : 0 ≤ Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) :=
      Real.exp_nonneg _
    have hC_ge : (∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2)) ≤ C := by dsimp only [C]; linarith
    calc _ ≤ Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) *
              ∑' z : Fin (Module.finrank ℚ K) → ℤ,
                Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) := hle
      _ ≤ C * Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC_ge hexp_nn

lemma continuousOn_thetaIdeal_heckeY {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
        thetaIdeal I (heckeY I p.1 p.2))
      (Set.Ioi 0 ×ˢ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_ne : S.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hmin_w : ∀ w : InfinitePlace K, ∃ c > 0, ∀ u ∈ S,
      c ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 := by
    intro w
    have hcont : Continuous fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        (expMapBasis (unitCoord 0 u) w) ^ 2 := by
      have hc0 : Continuous (unitCoord (K := K) 0) :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_const
          · simp [unitCoord, h]
            exact continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})
      exact ((continuous_apply w).comp ((continuous_expMapBasis K).comp hc0)).pow 2
    obtain ⟨u₀, _, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    exact ⟨(expMapBasis (unitCoord 0 u₀) w) ^ 2, sq_pos_of_pos (expMapBasis_pos _ _),
      fun u hu => hmin hu⟩
  choose cw hcw_pos hcw_le using hmin_w
  let cU : ℝ := (Finset.univ.image cw).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hcU_pos : 0 < cU := by
    have hmem := Finset.min'_mem (Finset.univ.image cw)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    dsimp only [cU]; rw [← hw]; exact hcw_pos w
  have hcU_le : ∀ u ∈ S, ∀ w : InfinitePlace K, cU ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 :=
    fun u hu w => (Finset.min'_le _ (cw w) (Finset.mem_image_of_mem cw (Finset.mem_univ w))).trans
      (hcw_le w u hu)
  intro p hp
  rcases hp with ⟨hp1, hp2⟩
  set t₀ : ℝ := p.1 / 2
  have ht₀_pos : 0 < t₀ := half_pos hp1
  let U : Set (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) := Set.Ici t₀ ×ˢ S
  have hp1' : 0 < p.1 := hp1
  have hU_mem : U ∈ 𝓝[Set.Ioi 0 ×ˢ S] p := by
    have h1 : Set.Ioi t₀ ∈ 𝓝 p.1 :=
      isOpen_Ioi.mem_nhds (show t₀ < p.1 by dsimp only [t₀]; linarith)
    have h2 : Set.Ioi t₀ ×ˢ Set.univ ∈ 𝓝 p := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod h1 Filter.univ_mem
    refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h2) self_mem_nhdsWithin) ?_
    rintro ⟨t, u⟩ ⟨⟨ht_gt, _⟩, ⟨_, huS⟩⟩
    exact ⟨show t₀ ≤ t from le_of_lt (show t₀ < t from ht_gt), huS⟩
  have hcont_U : ContinuousOn (fun q : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
      thetaIdeal I (heckeY I q.1 q.2)) U := by
    have hQ0_pos := basisQuadMatrix_posDef (idealBasis I)
      (fun _ => mul_pos (Real.rpow_pos_of_pos (mul_pos (scaleI_pos I) ht₀_pos)
        ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) hcU_pos)
    have hM_summ : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
        Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I)
          (fun _ => (scaleI I * t₀) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU)) (intVec z)) := by
      simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift hQ0_pos 0
    have heq : Set.EqOn (fun q : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
          thetaIdeal I (heckeY I q.1 q.2))
        (fun q => ∑' z : Fin (Module.finrank ℚ K) → ℤ,
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I q.1 q.2)) (intVec z))) U := by
      intro q _
      dsimp only
      rw [thetaIdeal, ← Equiv.tsum_eq (idealLatticeEquiv I)]
      refine tsum_congr fun z => ?_
      rw [basisQuadMatrix_quadForm]; rfl
    refine ContinuousOn.congr ?_ heq
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_z : ∀ z : Fin (Module.finrank ℚ K) → ℤ,
        Continuous fun q : U => Real.exp (-Real.pi *
          quadForm (basisQuadMatrix (idealBasis I) (heckeY I q.1.1 q.1.2)) (intVec z)) := by
      intro z
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      have hterm : (fun q : U =>
          quadForm (basisQuadMatrix (idealBasis I) (heckeY I q.1.1 q.1.2)) (intVec z)) =
          fun q : U => ∑ w : InfinitePlace K,
            (w.mult : ℝ) * heckeY I q.1.1 q.1.2 w * (w (∑ j, (z j : ℚ) • idealBasis I j)) ^ 2 := by
        ext q; exact basisQuadMatrix_quadForm (idealBasis I) (heckeY I q.1.1 q.1.2) z
      rw [hterm]
      refine continuous_finsetSum _ fun w _ => ?_
      have hc0 : Continuous fun q : U => unitCoord (K := K) 0 q.1.2 :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_const
          · simp [unitCoord, h]
            exact (continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
              (continuous_snd.comp continuous_subtype_val)
      have hc_t : Continuous fun q : U =>
          (scaleI I * q.1.1) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
        Continuous.rpow_const
          (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          (fun q => Or.inl (mul_pos (scaleI_pos I) (ht₀_pos.trans_le q.2.1)).ne')
      have hc_u : Continuous fun q : U => (expMapBasis (unitCoord 0 q.1.2) w) ^ 2 :=
        ((continuous_apply w).comp ((continuous_expMapBasis K).comp hc0)).pow 2
      exact (continuous_const.mul (hc_t.mul hc_u)).mul continuous_const
    refine continuous_tsum hcont_z hM_summ (fun z ⟨q, hq⟩ => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      refine mul_le_mul_of_nonpos_left ?_ (by linarith [Real.pi_pos])
      rw [basisQuadMatrix_quadForm, basisQuadMatrix_quadForm]
      refine Finset.sum_le_sum fun w _ => ?_
      unfold heckeY
      have h1 : (scaleI I * t₀) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
          (scaleI I * q.1) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
        Real.rpow_le_rpow (mul_pos (scaleI_pos I) ht₀_pos).le
          (mul_le_mul_of_nonneg_left hq.1 (scaleI_pos I).le) (by positivity)
      have h2 : cU ≤ (expMapBasis (unitCoord 0 q.2) w) ^ 2 := hcU_le q.2 hq.2 w
      have h3 : (scaleI I * t₀) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU ≤
          (scaleI I * q.1) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (expMapBasis (unitCoord 0 q.2) w) ^ 2 :=
        mul_le_mul h1 h2 hcU_pos.le (Real.rpow_nonneg (mul_pos (scaleI_pos I)
          (ht₀_pos.trans_le hq.1)).le _)
      have h4 : 0 ≤ (w.mult : ℝ) * (w (∑ j, (z j : ℚ) • idealBasis I j)) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  exact ContinuousWithinAt.mono_of_mem_nhdsWithin
    (hcont_U p ⟨show t₀ ≤ p.1 by dsimp only [t₀]; linarith, hp2⟩) hU_mem

private lemma continuousOn_prod_snd_slice {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {F : α × β → γ} {s : Set α} {t : Set β} (hF : ContinuousOn F (s ×ˢ t))
    {a : α} (ha : a ∈ s) : ContinuousOn (fun b => F (a, b)) t :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb => ⟨ha, hb⟩

private lemma continuousOn_prod_fst_slice {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {F : α × β → γ} {s : Set α} {t : Set β} (hF : ContinuousOn F (s ×ˢ t))
    {b : β} (hb : b ∈ t) : ContinuousOn (fun a => F (a, b)) s :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ha => ⟨ha, hb⟩

lemma continuousOn_thetaIdeal_heckeY_u {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ => thetaIdeal I (heckeY I t u))
      (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) :=
  continuousOn_prod_snd_slice (F := fun p => thetaIdeal I (heckeY I p.1 p.2))
    (continuousOn_thetaIdeal_heckeY I) ht

lemma integrableOn_thetaIdeal_heckeY {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => thetaIdeal I (heckeY I t u)) (unitCube K) :=
  ((continuousOn_thetaIdeal_heckeY_u I ht).integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    fun _u hu i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))

lemma integrableOn_const_unitCube {K : Type*} [Field K] [NumberField K] (c : ℝ) :
    IntegrableOn (fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ => c) (unitCube K) :=
  MeasureTheory.integrableOn_const (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)

lemma continuousOn_heckeF {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (heckeF I) (Set.Ioi 0) := by
  have hre : ContinuousOn (fun t : ℝ => ∫ u in unitCube K, thetaIdeal I (heckeY I t u))
      (Set.Ioi 0) := by
    let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
    intro t ht
    have hcomp_K : IsCompact (Set.Icc (t / 2) (t + 1) ×ˢ S) := isCompact_Icc.prod hS_comp
    have ht0 : 0 < t := ht
    have hsub : Set.Icc (t / 2) (t + 1) ×ˢ S ⊆ Set.Ioi 0 ×ˢ S := by
      rintro ⟨s, u⟩ ⟨hs, hu⟩
      have hs1 : t / 2 ≤ s := hs.1
      exact ⟨show 0 < s by linarith, hu⟩
    obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn
      ((continuousOn_thetaIdeal_heckeY I).mono hsub)
    have hcont_at : ContinuousAt (fun s => ∫ u in unitCube K, thetaIdeal I (heckeY I s u)) t := by
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩] with s hs
        have hs_pos : 0 < s := by have hs1 : t / 2 < s := hs.1; linarith
        exact (integrableOn_thetaIdeal_heckeY I hs_pos).aestronglyMeasurable
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩] with s hs
        filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
          with u hu
        exact hM (s, u)
          ⟨⟨hs.1.le, hs.2.le⟩, fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))⟩
      · exact integrableOn_const_unitCube M
      · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
          with u hu
        have huS : u ∈ S := fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
        have hc : ContinuousOn (fun s => thetaIdeal I (heckeY I s u)) (Set.Ioi 0) :=
          continuousOn_prod_fst_slice (F := fun p => thetaIdeal I (heckeY I p.1 p.2))
            (continuousOn_thetaIdeal_heckeY I) huS
        exact (hc t ht).continuousAt (isOpen_Ioi.mem_nhds ht)
    exact hcont_at.continuousWithinAt
  exact Complex.continuous_ofReal.comp_continuousOn hre

lemma heckeF_inv {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    heckeF I (1 / t) = (t : ℂ) * heckeF (dualUnit I) t := by
  unfold heckeF
  rw [← Complex.ofReal_mul]
  congr 1
  have hcongr : (∫ u in unitCube K, thetaIdeal I (heckeY I (1 / t) u)) =
      t * ∫ u in unitCube K,
        thetaIdeal (dualUnit I) (heckeY (dualUnit I) t (fun i => 1 - u i)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
    exact thetaIdeal_heckeY_inv I ht u
  rw [hcongr]
  congr 1
  -- Measure-preserving involution `u ↦ (fun i => 1 - u i)` on `unitCube K`.
  let φ : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
    fun u i => 1 - u i
  have hmp : MeasurePreserving φ volume volume := by
    have h1 : ∀ i : {w : InfinitePlace K // w ≠ w₀},
        MeasurePreserving (fun x : ℝ => 1 - x) volume volume := by
      intro _
      have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hadd := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
      have hcomp : MeasurePreserving ((fun x : ℝ => 1 + x) ∘ Neg.neg) volume volume :=
        hadd.comp hneg
      convert hcomp using 1
      ext x; simp [sub_eq_add_neg]
    exact MeasureTheory.measurePreserving_pi _ _ fun i => h1 i
  have hpre : φ ⁻¹' unitCube K = unitCube K := by
    ext u
    simp only [Set.mem_preimage, unitCube, Set.mem_univ_pi, Set.mem_Ioo, φ]
    refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hmeas : MeasurableEmbedding φ := by
    refine ⟨fun u₁ u₂ h => ?_, ?_, fun s hs => ?_⟩
    · ext i; have := congr_fun h i; dsimp only [φ] at this; linarith
    · exact (continuous_pi fun i => continuous_const.sub (continuous_apply i)).measurable
    · have hinvol : φ ∘ φ = id := by ext u i; simp [φ]
      have himg : φ '' s = φ ⁻¹' s := by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩; simpa [φ] using hv
        · intro hu; exact ⟨φ u, hu, by ext i; simp [φ]⟩
      rw [himg]
      exact (continuous_pi fun i => continuous_const.sub (continuous_apply i)).measurable hs
  conv_lhs => rw [← hpre]
  exact hmp.setIntegral_preimage_emb hmeas
    (fun u => thetaIdeal (dualUnit I) (heckeY (dualUnit I) t u)) (unitCube K)

lemma heckeF_sub_one_isBigO_rpow {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    (fun t : ℝ => heckeF I t - 1) =O[atTop] (· ^ r) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_thetaIdeal_sub_one_bound I
  set p : ℝ := (2 : ℝ) / (Module.finrank ℚ K : ℝ)
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp : 0 < p := by positivity
  have hdec : (fun t : ℝ => Real.exp (-α * t ^ p)) =O[atTop] (fun t : ℝ => t ^ r) := by
    have h0 := isLittleO_rpow_exp_atTop (-r / p)
    have hcomp := h0.comp_tendsto (Filter.tendsto_id.const_mul_atTop hα)
    have hbd_y : ∀ᶠ y : ℝ in atTop, y ^ (-r / p) ≤ α ^ (r / p) * Real.exp (α * y) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        hcomp.bound (by norm_num : (0 : ℝ) < 1)] with y hy h1
      have hy_pos : 0 < y := by linarith
      simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (Real.exp_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (mul_pos hα hy_pos).le _)] at h1
      rw [Real.mul_rpow hα.le hy_pos.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα.le (r / p))
      rw [← mul_assoc, ← Real.rpow_add hα, show r / p + -r / p = 0 by ring, Real.rpow_zero,
        one_mul] at hmul
      exact hmul
    have ht_pow : Tendsto (fun t : ℝ => t ^ p) atTop atTop := tendsto_rpow_atTop hp
    refine Asymptotics.IsBigO.of_bound (α ^ (r / p)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht_pow.eventually hbd_y] with t ht h1
    have ht_pos : 0 < t := by linarith
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hexp : Real.exp (-α * t ^ p) = (Real.exp (α * t ^ p))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hpow_eq : (t ^ p) ^ (-r / p) = (t ^ r)⁻¹ := by
      rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
      congr 1; field_simp [hp.ne']
    rw [hpow_eq] at h1
    rw [hexp, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ht_pos r).le
    rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos ht_pos r).ne'] at h2
    calc (1 : ℝ) ≤ α ^ (r / p) * Real.exp (α * t ^ p) * t ^ r := h2
      _ = Real.exp (α * t ^ p) * (α ^ (r / p) * t ^ r) := by ring
  have hle_exp : (fun t : ℝ => heckeF I t - 1) =O[atTop] (fun t : ℝ => Real.exp (-α * t ^ p)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hsub_int : heckeF I t - 1 =
        ((∫ u in unitCube K, (thetaIdeal I (heckeY I t u) - 1) : ℝ) : ℂ) := by
      unfold heckeF
      have h1 : (1 : ℂ) = ((∫ _u in unitCube K, (1 : ℝ) : ℝ) : ℂ) := by
        simp [Measure.real_def, volume_unitCube]
      rw [h1, ← Complex.ofReal_sub]
      congr 1
      have ht_pos : 0 < t := by linarith
      exact (MeasureTheory.integral_sub (integrableOn_thetaIdeal_heckeY I ht_pos)
        (integrableOn_const_unitCube (K := K) 1)).symm
    rw [hsub_int, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hnn : 0 ≤ ∫ u in unitCube K, (thetaIdeal I (heckeY I t u) - 1) :=
      MeasureTheory.setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
        fun u hu => (hbound t ht u hu).1
    rw [abs_of_nonneg hnn]
    have ht_pos : 0 < t := by linarith
    have hint_diff : IntegrableOn (fun u => thetaIdeal I (heckeY I t u) - 1) (unitCube K) :=
      (integrableOn_thetaIdeal_heckeY I ht_pos).sub (integrableOn_const_unitCube (K := K) 1)
    have hint_c : IntegrableOn (fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        C * Real.exp (-α * t ^ p)) (unitCube K) :=
      integrableOn_const_unitCube (K := K) (C * Real.exp (-α * t ^ p))
    have hle := MeasureTheory.setIntegral_mono_on hint_diff hint_c
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u hu => (hbound t ht u hu).2
    simpa [Measure.real_def, volume_unitCube] using hle
  exact hle_exp.trans hdec

/-! ### Part 4: Class-Group Sum and `heckeWeakFEPair` -/

/-- Canonical representative in `(FractionalIdeal (𝓞 K)⁰ K)ˣ` for each ideal class `c`. -/
lemma classGroup_mk_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (ClassGroup.mk (R := 𝓞 K) K) := by
  intro c
  rcases QuotientGroup.mk'_surjective _ c with ⟨I, rfl⟩
  refine ⟨Units.map
    (FractionalIdeal.canonicalEquiv (𝓞 K)⁰ (FractionRing (𝓞 K)) K).toMonoidHom I, ?_⟩
  rw [ClassGroup.mk_def]
  congr 1
  ext1
  simp [FractionalIdeal.canonicalEquiv_canonicalEquiv]

def classRep {K : Type*} [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (classGroup_mk_surjective K c).choose

lemma classRep_mk {K : Type*} [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) :
    ClassGroup.mk K (classRep c) = c :=
  (classGroup_mk_surjective K c).choose_spec

/-- Class-group summed Hecke theta function `F(t) = ∑_c heckeF (classRep c) t`. -/
def heckeSumF (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), heckeF (classRep c) t

/-- Dual class-group summed Hecke theta function `G(t) = ∑_c heckeF (dualUnit (classRep c)) t`. -/
def heckeSumG (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), heckeF (dualUnit (classRep c)) t

/-- `WeakFEPair` (`k = 1`, `ε = 1`, `f₀ = g₀ = classNumber K`) for `ζ_K`. -/
def heckeWeakFEPair (K : Type*) [Field K] [NumberField K] : WeakFEPair ℂ where
  f := heckeSumF K
  g := heckeSumG K
  k := 1
  ε := 1
  f₀ := (NumberField.classNumber K : ℂ)
  g₀ := (NumberField.classNumber K : ℂ)
  hf_int := (continuousOn_finsetSum _ fun c _ =>
    continuousOn_heckeF (classRep (K := K) c)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_finsetSum _ fun c _ =>
    continuousOn_heckeF (dualUnit (classRep (K := K) c))).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := fun t ht => by
    simp only [heckeSumF, heckeSumG, Real.rpow_one, one_mul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => heckeF_inv (classRep (K := K) c) ht
  hf_top := fun r => by
    have hsub : (fun t => heckeSumF K t - (NumberField.classNumber K : ℂ)) =
        ∑ c : ClassGroup (𝓞 K), fun t => heckeF (classRep (K := K) c) t - 1 := by
      ext t
      simp only [heckeSumF, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, NumberField.classNumber]
    rw [hsub]
    exact Asymptotics.IsBigO.sum fun c _ => heckeF_sub_one_isBigO_rpow (classRep (K := K) c) r
  hg_top := fun r => by
    have hsub : (fun t => heckeSumG K t - (NumberField.classNumber K : ℂ)) =
        ∑ c : ClassGroup (𝓞 K), fun t => heckeF (dualUnit (classRep (K := K) c)) t - 1 := by
      ext t
      simp only [heckeSumG, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, NumberField.classNumber]
    rw [hsub]
    exact Asymptotics.IsBigO.sum fun c _ =>
      heckeF_sub_one_isBigO_rpow (dualUnit (classRep (K := K) c)) r

/-- Uniform bound on the entire Mellin transform `(heckeWeakFEPair K).Λ₀` on the vertical strip
`-1/2 ≤ Re s ≤ 3/2`. -/
theorem norm_heckeWeakFEPair_Λ₀_le_of_strip (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖(heckeWeakFEPair K).Λ₀ s‖ ≤ M := by
  let P := heckeWeakFEPair K
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) * ‖P.f_modif t‖) (Set.Ioi 0) := by
    have hm := (P.isStrongFEPair_toStrongFEPair.hasMellin (-(1 / 2 : ℂ))).1
    refine Integrable.congr hm.norm
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    change t ^ ((-(1 / 2 : ℂ) - 1).re) * ‖P.f_modif t‖ = _
    congr 2; norm_num
  have h2 : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) * ‖P.f_modif t‖) (Set.Ioi 0) := by
    have hm := (P.isStrongFEPair_toStrongFEPair.hasMellin (3 / 2 : ℂ)).1
    refine Integrable.congr hm.norm
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    change t ^ (((3 / 2 : ℂ) - 1).re) * ‖P.f_modif t‖ = _
    congr 2; norm_num
  refine ⟨∫ t in Set.Ioi 0, (t ^ (-(3 / 2 : ℝ)) * ‖P.f_modif t‖ +
      t ^ (1 / 2 : ℝ) * ‖P.f_modif t‖),
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => add_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
      (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)),
    fun s hs1 hs2 => ?_⟩
  change ‖mellin P.f_modif s‖ ≤ _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  refine MeasureTheory.setIntegral_mono_on (P.isStrongFEPair_toStrongFEPair.hasMellin s).1.norm
    (h1.add h2) measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.one_re]
  have hpow : t ^ (s.re - 1) ≤ t ^ (-(3 / 2 : ℝ)) + t ^ (1 / 2 : ℝ) := by
    by_cases ht1 : t ≤ 1
    · have hle : t ^ (s.re - 1) ≤ t ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      linarith [Real.rpow_nonneg ht.le (1 / 2 : ℝ)]
    · push Not at ht1
      have hle : t ^ (s.re - 1) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      linarith [Real.rpow_nonneg ht.le (-(3 / 2 : ℝ))]
  nlinarith [norm_nonneg (P.f_modif t)]

end

end ArtinLayerB
end

section
-- DedekindZetaEuler.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean 4.33.1 port: use the equivalent ite_eq_right_iff.mpr. -/


/-!
# Dedekind Zeta Euler Products, 3-4-1 Nonvanishing, Convexity, and Logarithmic Derivative

Analytic infrastructure shared by Layer B of the ERH-conditional Hooley Artin proof:
1. Verbatim `ERH.IsDedekindZeta` and `ERH.ExtendedRiemannHypothesis` (matching
   `FormalConjectures/Millennium/RiemannHypothesis.lean`).
2. Ideal Euler product `exp_tsum_dedekindZeta` and de la Vallée-Poussin 3-4-1 nonvanishing
   `isDedekindZeta_ne_zero_of_one_le_re` for any `[NumberField K]`.
3. Elementary vertical-line bounds on `Re s ≥ 3/2` (`‖ζ_K(s)‖ ≤ exp (4 * n)`) and `Re s = 2`
   (`exp (-n) ≤ ‖ζ_K(2 + it)‖`), proved purely from `Ideal.sum_ramification_inertia_eq_finrank`.
4. Clean analytic continuation interfaces `HasCompletedDedekindZeta` and `HasConvexDedekindZeta`,
   together with `hasConvexDedekindZeta_of_completed` (exact `σ = -1/2` Gamma shift
   `1 - s = conj s + 2` + `PhragmenLindelof.vertical_strip`, no Stirling asymptotics required).
5. The Dedekind von Mangoldt function `dedekindVonMangoldt K`, Chebyshev function `psiDedekind K`,
   and the exact Dirichlet-convolution identity `logDeriv_dedekindZeta_eq_neg_LSeries`.
-/



open Complex Filter Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open scoped BigOperators Topology

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Ideal Dirichlet series and ideal Euler product -/

section IdealEuler

variable (K : Type*) [Field K] [NumberField K]

lemma one_lt_absNorm_of_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

/-- Ideal-count sequence `a_K(n) = #{I : Ideal (𝓞 K) | absNorm I = n}` as a `ℂ`-valued sequence. -/
def idealCount (n : ℕ) : ℂ :=
  (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

lemma dedekindZeta_eq_LSeries_idealCount (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (idealCount K) s := rfl

lemma lSeriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (idealCount K) s := by
  have hlim : Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h1 := hlim.isBigO_one ℝ
    have hmul := h1.mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
    refine hmul.congr' ?_ (Filter.Eventually.of_forall fun n => by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [div_mul_cancel₀ _ hnr]
  have hS := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _)
    zero_le_one hs
  exact hS

lemma abscissaOfAbsConv_idealCount_le_one :
    LSeries.abscissaOfAbsConv (idealCount K) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun s hs => ?_
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  exact lSeriesSummable_dedekindZeta K (by simpa using hs')

/-- Absolute convergence of `∑_{I ≠ ⊥} N(I)^{-σ}` for any number field `K` and `σ > 1`. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  classical
  have hS := lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ)
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (idealCount K) (σ : ℂ) n‖) := hS.norm
  have hnat : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ)
      else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine hnorm.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, idealCount,
        norm_mul, norm_inv, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hfib : ∀ n : ℕ,
      Summable (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
        if I.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-σ)) := fun n => by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  have htsum_fib : ∀ n : ℕ,
      (∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        if I.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-σ)) =
      if n = 0 then (0 : ℝ)
      else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
    rw [tsum_fintype]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun I _ => ?_
      have hbot : I.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
      simp [hbot]
    · simp only [hn, ↓reduceIte]
      have hconst : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          (if I.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-σ)) = (n : ℝ) ^ (-σ) := by
        intro I
        have hne : I.1 ≠ ⊥ := by
          intro hbot
          exact hn (I.2.symm.trans (by simp [hbot]))
        simp [hne, I.2]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hsig : Summable (fun p : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
      if p.2.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm p.2.1 : ℝ) ^ (-σ)) := by
    refine (summable_sigma_of_nonneg (fun p => by split_ifs <;> positivity)).mpr ⟨hfib, ?_⟩
    exact hnat.congr fun n => (htsum_fib n).symm
  let e : (Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 K) :=
    Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  exact (e.summable_iff (f := fun I : Ideal (𝓞 K) =>
    if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-σ))).mp hsig

/-- Ideal Dirichlet series representation of `NumberField.dedekindZeta K s` on `Re s > 1`. -/
theorem hasSum_dedekindZeta_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) =>
      if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s))
      (NumberField.dedekindZeta K s) := by
  classical
  have hS := lSeriesSummable_dedekindZeta K hs
  have hsum_norm : Summable (fun I : Ideal (𝓞 K) =>
      ‖if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s)‖) := by
    refine (summable_absNorm_rpow K hs).congr fun I => ?_
    by_cases hI : I = ⊥
    · simp [hI]
    · have hpos : 0 < Ideal.absNorm I :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
      simp only [hI, ↓reduceIte, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have hsumC : Summable (fun I : Ideal (𝓞 K) =>
      if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s)) := hsum_norm.of_norm
  let g : Ideal (𝓞 K) → ℂ := fun I => if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)
  let e : (Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 K) :=
    Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  have hsig : Summable (fun p : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
      g p.2.1) :=
    (e.summable_iff (f := g)).mpr hsumC
  have hfib_sum : ∀ n : ℕ,
      HasSum (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => g I.1)
        (LSeries.term (idealCount K) s n) := by
    intro n
    have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := hfin.fintype
    have hsum_eq : (∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, g I.1) =
        LSeries.term (idealCount K) s n := by
      by_cases hn : n = 0
      · subst hn
        rw [LSeries.term_zero]
        refine Finset.sum_eq_zero fun I _ => ?_
        have hbot : I.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
        simp [g, hbot]
      · rw [LSeries.term_of_ne_zero hn, idealCount, div_eq_mul_inv, ← Complex.cpow_neg]
        have hconst : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            g I.1 = (n : ℂ) ^ (-s) := by
          intro I
          have hne : I.1 ≠ ⊥ := fun hbot => hn (I.2.symm.trans (by simp [hbot]))
          simp [g, hne, I.2]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
    rw [← hsum_eq]
    exact hasSum_fintype _
  have hL : HasSum (LSeries.term (idealCount K) s) (NumberField.dedekindZeta K s) :=
    hS.hasSum
  have hsig_eq : NumberField.dedekindZeta K s =
      ∑' p : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, g p.2.1 :=
    hL.unique (hsig.hasSum.sigma hfib_sum)
  rw [hsig_eq]
  exact (e.hasSum_iff (f := g)).mp hsig.hasSum

theorem dedekindZeta_eq_tsum_ideals {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∑' I : Ideal (𝓞 K), if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s) :=
  (hasSum_dedekindZeta_ideals K hs).tsum_eq.symm

/-- Completely multiplicative ideal map `I ↦ N(I)^{-s}` (sending `⊥ ↦ 0`). -/
def absNormCpow (s : ℂ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp [Ideal.one_eq_top]
  map_mul' I J := by
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hJ : J = ⊥
      · simp [hJ]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp only [hI, hJ, hIJ, ↓reduceIte, map_mul, Nat.cast_mul]
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) _

lemma summable_norm_absNormCpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) => ‖absNormCpow K s I‖) := by
  refine (summable_absNorm_rpow K hs).congr fun I => ?_
  by_cases hI : I = ⊥
  · simp [absNormCpow, hI]
  · have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    change (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-s.re)) =
      ‖if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s)‖
    simp only [hI, ↓reduceIte, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]

/-- Nonzero ideals whose prime ideal factors all belong to a finite set `S`. -/
private def factoredIdeals (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ ∀ P ∈ normalizedFactors I, ∃ v ∈ S, v.asIdeal = P}

private lemma norm_lt_one_of_summable_ideal {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) (v : HeightOneSpectrum (𝓞 K)) :
    ‖f v.asIdeal‖ < 1 := by
  have hinj : Function.Injective (fun n : ℕ => v.asIdeal ^ n) := by
    intro m n hmn
    by_contra hne
    have hcnt := congr_arg (fun I => Multiset.count v.asIdeal (normalizedFactors I)) hmn
    have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    have hnorm : normalize v.asIdeal = v.asIdeal := by simp
    have hc : ∀ k : ℕ, Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ k)) = k := by
      intro k
      induction k with
      | zero => rw [pow_zero, normalizedFactors_one]; simp
      | succ k ih =>
        rw [pow_succ, normalizedFactors_mul (pow_ne_zero k v.ne_bot) v.ne_bot,
          Multiset.count_add, ih, normalizedFactors_irreducible hprime.irreducible,
          hnorm, Multiset.count_singleton_self]
    rw [hc m, hc n] at hcnt
    exact hne hcnt
  have hpow : Summable (fun n : ℕ => ‖f v.asIdeal‖ ^ n) := by
    refine (hsum.comp_injective hinj).congr fun n => ?_
    simp [map_pow]
  exact summable_geometric_iff_norm_lt_one.mp
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpow)

set_option maxHeartbeats 1200000 in
private lemma hasSum_factoredIdeals {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Summable (fun I : factoredIdeals K S => ‖f I.1‖) ∧
      HasSum (fun I : factoredIdeals K S => f I.1) (∏ v ∈ S, (1 - f v.asIdeal)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : factoredIdeals K (∅ : Finset (HeightOneSpectrum (𝓞 K))) = {⊤} := by
      ext I
      simp only [factoredIdeals, Finset.notMem_empty, false_and, exists_false, imp_false,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hI0, hno⟩
        have hempty : normalizedFactors I = 0 := Multiset.eq_zero_iff_forall_notMem.mpr hno
        have hunit : IsUnit I := (normalizedFactors_eq_zero_iff hI0).mp hempty
        exact Ideal.isUnit_iff.mp hunit
      · rintro rfl
        refine ⟨top_ne_bot, fun P hP => ?_⟩
        have : normalizedFactors (⊤ : Ideal (𝓞 K)) = 0 := by
          rw [← Ideal.one_eq_top, normalizedFactors_one]
        rw [this] at hP
        exact Multiset.notMem_zero P hP
    refine ⟨hsum.subtype _, ?_⟩
    rw [Finset.prod_empty]
    have htop : (⊤ : Ideal (𝓞 K)) ∈ factoredIdeals K ∅ := by rw [heq]; rfl
    let _ : Unique (factoredIdeals K ∅) :=
      ⟨⟨⟨⊤, htop⟩⟩, fun x => Subtype.ext (by
        have hx : x.1 ∈ ({⊤} : Set (Ideal (𝓞 K))) := heq ▸ x.2
        exact Set.mem_singleton_iff.mp hx)⟩
    have hval : f (default : factoredIdeals K ∅).1 = 1 := by
      have hd : (default : factoredIdeals K ∅).1 = ⊤ := rfl
      rw [hd, ← Ideal.one_eq_top, f.map_one]
    rw [← hval]
    exact hasSum_unique _
  | @insert v S hv ih =>
    have hlt : ‖f v.asIdeal‖ < 1 := norm_lt_one_of_summable_ideal K hsum v
    have hgeom : HasSum (fun n : ℕ => (f v.asIdeal) ^ n) (1 - f v.asIdeal)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt
    have hgeom_norm : Summable (fun n : ℕ => ‖(f v.asIdeal) ^ n‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlt
    have hmul := HasSum.mul
      (f := fun n : ℕ => (f v.asIdeal)^n)
      (g := fun I : factoredIdeals K S => f I.1)
      hgeom ih.2 (summable_mul_of_summable_norm
        (f := fun n : ℕ => (f v.asIdeal)^n)
        (g := fun I : factoredIdeals K S => f I.1)
        hgeom_norm ih.1)
    rw [Finset.prod_insert hv]
    have hprime_v : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    let φ : ℕ × factoredIdeals K S → factoredIdeals K (insert v S) := fun p =>
      ⟨v.asIdeal ^ p.1 * p.2.1, by
        refine ⟨mul_ne_zero (pow_ne_zero p.1 v.ne_bot) p.2.2.1, fun P hP => ?_⟩
        rw [normalizedFactors_mul (pow_ne_zero p.1 v.ne_bot) p.2.2.1, Multiset.mem_add] at hP
        rcases hP with hPv | hPS
        · have hPeq : P = v.asIdeal := by
            have h1 := hPv
            rw [normalizedFactors_pow, normalizedFactors_irreducible hprime_v.irreducible] at h1
            have h2 : p.1 ≠ 0 ∧ P = v.asIdeal := by simpa using h1
            exact h2.2
          exact ⟨v, Finset.mem_insert_self v S, hPeq.symm⟩
        · rcases p.2.2.2 P hPS with ⟨w, hwS, rfl⟩
          exact ⟨w, Finset.mem_insert_of_mem hwS, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rintro ⟨n₁, ⟨I₁, hI₁⟩⟩ ⟨n₂, ⟨I₂, hI₂⟩⟩ hEq
        have hIeq : v.asIdeal ^ n₁ * I₁ = v.asIdeal ^ n₂ * I₂ := congr_arg Subtype.val hEq
        have hnotv : ∀ I : factoredIdeals K S,
            Multiset.count v.asIdeal (normalizedFactors I.1) = 0 := by
          intro I
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases I.2.2 v.asIdeal hmem with ⟨w, hwS, hwv⟩
          have : w = v := HeightOneSpectrum.ext hwv
          exact hv (this ▸ hwS)
        have hcnt := congr_arg (fun I => Multiset.count v.asIdeal (normalizedFactors I)) hIeq
        have hcv : ∀ k (I : factoredIdeals K S),
            Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ k * I.1)) = k := by
          intro k I
          rw [normalizedFactors_mul (pow_ne_zero k v.ne_bot) I.2.1, Multiset.count_add,
            hnotv I, add_zero, normalizedFactors_pow,
            normalizedFactors_irreducible hprime_v.irreducible]
          simp
        rw [hcv n₁ ⟨I₁, hI₁⟩, hcv n₂ ⟨I₂, hI₂⟩] at hcnt
        subst hcnt
        have hI12 : I₁ = I₂ := mul_left_cancel₀ (pow_ne_zero n₁ v.ne_bot) hIeq
        subst hI12
        rfl
      · rintro ⟨J, hJ0, hJfac⟩
        set n := Multiset.count v.asIdeal (normalizedFactors J)
        set rest := (normalizedFactors J).filter (· ≠ v.asIdeal)
        set I := rest.prod
        have hpart : normalizedFactors J = Multiset.replicate n v.asIdeal + rest := by
          ext P
          by_cases hPv : P = v.asIdeal
          · subst hPv
            simp [n, rest]
          · simp [rest, Multiset.count_replicate, hPv, eq_comm]
        have hJprod : J = v.asIdeal ^ n * I := by
          have ha : Associated (normalizedFactors J).prod J := prod_normalizedFactors hJ0
          have heqJ : (normalizedFactors J).prod = J := by
            rcases ha with ⟨u, hu⟩
            have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
            calc (normalizedFactors J).prod =
                  (normalizedFactors J).prod * (u : Ideal (𝓞 K)) := by
                  rw [hu1, ← Ideal.one_eq_top, mul_one]
              _ = J := hu
          rw [← heqJ, hpart, Multiset.prod_add, Multiset.prod_replicate]
        have hI0 : I ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.mul_bot] at hJprod
          exact hJ0 hJprod
        have hnf_prod : ∀ t : Multiset (Ideal (𝓞 K)),
            (∀ P ∈ t, Prime P) → (∀ P ∈ t, normalize P = P) →
            normalizedFactors t.prod = t := by
          intro t
          induction t using Multiset.induction_on with
          | empty => intro _ _; rw [Multiset.prod_zero, normalizedFactors_one]
          | @cons P s ihs =>
            intro hsub hnorm
            have hP : Prime P := hsub P (Multiset.mem_cons_self P s)
            have hs_ne : s.prod ≠ 0 := by
              intro h0
              have hmem := Multiset.prod_eq_zero_iff.mp h0
              exact (hsub 0 (Multiset.mem_cons_of_mem hmem)).ne_zero rfl
            rw [Multiset.prod_cons, normalizedFactors_mul hP.ne_zero hs_ne,
              normalizedFactors_irreducible hP.irreducible,
              hnorm P (Multiset.mem_cons_self P s),
              ihs (fun Q hQ => hsub Q (Multiset.mem_cons_of_mem hQ))
                (fun Q hQ => hnorm Q (Multiset.mem_cons_of_mem hQ))]
            simp
        have hrest_nf : normalizedFactors I = rest :=
          hnf_prod rest
            (fun P hP => prime_of_normalized_factor P (Multiset.mem_of_mem_filter hP))
            (fun _ _ => by simp)
        have hIS : I ∈ factoredIdeals K S := by
          refine ⟨hI0, fun P hP => ?_⟩
          rw [hrest_nf] at hP
          have hPmem : P ∈ normalizedFactors J := Multiset.mem_of_mem_filter hP
          have hPne : P ≠ v.asIdeal := (Multiset.mem_filter.mp hP).2
          rcases hJfac P hPmem with ⟨w, hw, rfl⟩
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact absurd rfl hPne
          · exact ⟨w, hwS, rfl⟩
        exact ⟨(n, ⟨I, hIS⟩), Subtype.ext hJprod.symm⟩
    refine ⟨hsum.subtype _, ?_⟩
    have hcomp : HasSum ((fun I : factoredIdeals K (insert v S) => f I.1) ∘ φ)
        ((1 - f v.asIdeal)⁻¹ * ∏ w ∈ S, (1 - f w.asIdeal)⁻¹) := by
      refine hmul.congr_fun fun p => ?_
      simp [φ, map_mul, map_pow]
    exact (Equiv.ofBijective φ hφ_bij).hasSum_iff.mp hcomp

/-- General Dedekind-domain ideal Euler product. -/
theorem hasProd_ideal_eulerProduct {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - f v.asIdeal)⁻¹)
      (∑' I : Ideal (𝓞 K), f I) := by
  classical
  change Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) =>
    ∏ v ∈ S, (1 - f v.asIdeal)⁻¹) atTop (𝓝 (∑' I : Ideal (𝓞 K), f I))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnorm_hasSum : Tendsto (fun T : Finset (Ideal (𝓞 K)) => ∑ I ∈ T, ‖f I‖)
      atTop (𝓝 (∑' I : Ideal (𝓞 K), ‖f I‖)) := hsum.hasSum
  rw [Metric.tendsto_atTop] at hnorm_hasSum
  obtain ⟨T, hT⟩ := hnorm_hasSum ε hε
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
    T.biUnion fun I =>
      if hI : I = ⊥ then ∅
      else (normalizedFactors I).toFinset.attach.image fun P =>
        ⟨P.1, Ideal.isPrime_of_prime
          (prime_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)),
          (prime_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)).ne_zero⟩
  refine ⟨S₀, fun S hS => ?_⟩
  have hprod_eq : (∏ v ∈ S, (1 - f v.asIdeal)⁻¹) = ∑' I : factoredIdeals K S, f I.1 :=
    (hasSum_factoredIdeals K hsum S).2.tsum_eq.symm
  rw [hprod_eq, dist_eq_norm, norm_sub_rev]
  set A : Set (Ideal (𝓞 K)) := factoredIdeals K S
  have hsub : (∑' I : Ideal (𝓞 K), f I) - (∑' I : A, f I.1) =
      ∑' I : (Aᶜ : Set (Ideal (𝓞 K))), f I.1 := by
    rw [← hsum.of_norm.tsum_subtype_add_tsum_subtype_compl A, add_sub_cancel_left]
  rw [hsub]
  have hle1 : ‖∑' I : (Aᶜ : Set (Ideal (𝓞 K))), f I.1‖ ≤
      ∑' I : (Aᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖ :=
    norm_tsum_le_tsum_norm (hsum.subtype _)
  have hdisj : ∀ I : Ideal (𝓞 K), I ∈ Aᶜ → I ≠ ⊥ → I ∉ T := by
    intro I hIc hI0 hIT
    apply hIc
    refine ⟨hI0, fun P hP => ?_⟩
    have hpr := prime_of_normalized_factor P hP
    refine ⟨⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩, hS ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨I, hIT, ?_⟩
    simp only [hI0, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨P, Multiset.mem_toFinset.mpr hP, rfl⟩
  have hle2 : (∑' I : (Aᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖) ≤
      (∑' I : Ideal (𝓞 K), ‖f I‖) - ∑ I ∈ T, ‖f I‖ := by
    have hT_eq : (∑' I : Ideal (𝓞 K), ‖f I‖) - ∑ I ∈ T, ‖f I‖ =
        ∑' I : ((T : Set (Ideal (𝓞 K)))ᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖ := by
      have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl (T : Set (Ideal (𝓞 K)))
      have hTfin : (∑' I : (T : Set (Ideal (𝓞 K))), ‖f I.1‖) = ∑ I ∈ T, ‖f I‖ := by
        rw [tsum_subtype (T : Set (Ideal (𝓞 K))) (fun I => ‖f I‖),
          tsum_eq_sum (s := T) (fun I hI => Set.indicator_of_notMem hI _)]
        exact Finset.sum_congr rfl fun I hI => Set.indicator_of_mem hI _
      linarith
    have hind1 : (∑' I : (Aᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖) =
        ∑' I : Ideal (𝓞 K), if I ∈ Aᶜ then ‖f I‖ else 0 := by
      rw [tsum_subtype Aᶜ (fun I => ‖f I‖)]
      congr 1; ext I; simp [Set.indicator]
    have hind2 : (∑' I : ((T : Set (Ideal (𝓞 K)))ᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖) =
        ∑' I : Ideal (𝓞 K), if I ∉ T then ‖f I‖ else 0 := by
      rw [tsum_subtype (T : Set (Ideal (𝓞 K)))ᶜ (fun I => ‖f I‖)]
      congr 1; ext I; simp [Set.indicator]
    rw [hT_eq, hind1, hind2]
    refine Summable.tsum_le_tsum (fun I => ?_)
      (hsum.of_nonneg_of_le (fun I => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp [norm_nonneg]))
      (hsum.of_nonneg_of_le (fun I => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp [norm_nonneg]))
    by_cases hIc : I ∈ Aᶜ
    · by_cases hI0 : I = ⊥
      · subst hI0
        have hf0 : f ⊥ = 0 := f.map_zero
        simp [hf0]
      · have hnotT := hdisj I hIc hI0
        simp [hIc, hnotT]
    · simp only [hIc, ↓reduceIte]
      split_ifs <;> positivity
  have hTlt : (∑' I : Ideal (𝓞 K), ‖f I‖) - ∑ I ∈ T, ‖f I‖ < ε := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at hdist
    · linarith
    · have := hsum.sum_le_tsum T (fun _ _ => norm_nonneg _)
      linarith
  linarith

theorem exp_tsum_ideal_eulerProduct {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) :
    Complex.exp (∑' v : HeightOneSpectrum (𝓞 K), -Complex.log (1 - f v.asIdeal)) =
      ∑' I : Ideal (𝓞 K), f I := by
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) => f v.asIdeal) :=
    hsum.of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 K) => -Complex.log (1 - f v.asIdeal)) :=
    hsum_v.clog_one_sub.neg
  have hexp : HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      Complex.exp (-Complex.log (1 - f v.asIdeal)))
      (Complex.exp (∑' v : HeightOneSpectrum (𝓞 K), -Complex.log (1 - f v.asIdeal))) :=
    hlog.hasSum.cexp
  have hcongr : (fun v : HeightOneSpectrum (𝓞 K) =>
      Complex.exp (-Complex.log (1 - f v.asIdeal))) =
      fun v : HeightOneSpectrum (𝓞 K) => (1 - f v.asIdeal)⁻¹ := by
    ext v
    have hne : 1 - f v.asIdeal ≠ 0 := by
      intro h
      have h1 : f v.asIdeal = 1 := sub_eq_zero.mp h |>.symm
      have hlt := norm_lt_one_of_summable_ideal K hsum v
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [Complex.exp_neg, Complex.exp_log hne]
  rw [hcongr] at hexp
  exact hexp.unique (hasProd_ideal_eulerProduct K hsum)

theorem exp_tsum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      NumberField.dedekindZeta K s := by
  rw [dedekindZeta_eq_tsum_ideals K hs]
  change _ = ∑' I : Ideal (𝓞 K), absNormCpow K s I
  rw [← exp_tsum_ideal_eulerProduct K (summable_norm_absNormCpow K hs)]
  congr 1
  refine tsum_congr fun v => ?_
  simp [absNormCpow, v.ne_bot]

theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s ≠ 0 := by
  rw [← exp_tsum_dedekindZeta K hs]
  exact Complex.exp_ne_zero _

/-! ### Part 2: 3-4-1 boundary nonvanishing on `Re s ≥ 1, s ≠ 1` and ERH upgrade -/

private lemma re_log_comb_nonneg_aux {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - (a : ℂ))).re +
        4 * (-Complex.log (1 - (a : ℂ) * z)).re +
        (-Complex.log (1 - (a : ℂ) * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha₀]; exact ha₁
  have hac₁ : ‖(a : ℂ) * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖(a : ℂ) * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have h0 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₀)).mul_left 3
  have h1 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₁)).mul_left 4
  have h2 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₂)
  rw [← ((h0.add h1).add h2).tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re, mul_pow,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have hnorm : ‖z ^ n‖ ^ 2 = 1 := by rw [norm_pow, hz, one_pow, one_pow]
    have hsq : ((z ^ n).re) ^ 2 + ((z ^ n).im) ^ 2 = 1 := by
      have := Complex.sq_norm (z ^ n)
      rw [Complex.normSq_apply] at this
      linarith
    have hre2 : ((z ^ 2) ^ n).re = 2 * ((z ^ n).re) ^ 2 - 1 := by
      rw [← pow_mul, mul_comm 2 n, pow_mul, sq, Complex.mul_re]
      linarith
    rw [hre2]
    have hpos : 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 := by positivity
    linarith

theorem norm_dedekindZeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖NumberField.dedekindZeta K (1 + x) ^ 3 *
      NumberField.dedekindZeta K (1 + x + I * y) ^ 4 *
      NumberField.dedekindZeta K (1 + x + 2 * I * y)‖ := by
  have h0 : 1 < (1 + (x : ℂ)).re := by simp [hx]
  have h1 : 1 < (1 + (x : ℂ) + I * y).re := by simp [hx]
  have h2 : 1 < (1 + (x : ℂ) + 2 * I * y).re := by simp [hx]
  rw [← exp_tsum_dedekindZeta K h0, ← exp_tsum_dedekindZeta K h1,
    ← exp_tsum_dedekindZeta K h2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  refine Real.one_le_exp ?_
  have hs : ∀ s : ℂ, 1 < s.re →
      Summable (fun v : HeightOneSpectrum (𝓞 K) =>
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    intro s hs
    have hsv : Summable (fun v : HeightOneSpectrum (𝓞 K) => absNormCpow K s v.asIdeal) :=
      (summable_norm_absNormCpow K hs).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
    refine hsv.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hs0 := (Complex.hasSum_re (hs _ h0).hasSum).mul_left 3
  have hs1 := (Complex.hasSum_re (hs _ h1).hasSum).mul_left 4
  have hs2 := Complex.hasSum_re (hs _ h2).hasSum
  have hsum_all := ((hs0.add hs1).add hs2).tsum_eq
  have hre : (3 * ∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ)))) +
      4 * ∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + I * y))) +
      ∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)))).re =
      ∑' v : HeightOneSpectrum (𝓞 K),
        (3 * (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ))))).re +
        4 * (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + I * y)))).re +
        (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)))).re) := by
    rw [hsum_all]
    simp [Complex.add_re, Complex.mul_re]
  push_cast
  rw [hre]
  refine tsum_nonneg fun v => ?_
  set q : ℕ := Ideal.absNorm v.asIdeal
  have hq1 : 1 < q := one_lt_absNorm_of_heightOne K v
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqc0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a : ℝ := (q : ℝ) ^ (-(1 + x))
  set z : ℂ := (q : ℂ) ^ (-(I * y))
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq1) (by linarith)
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp [Real.rpow_zero]
  have h0eq : (q : ℂ) ^ (-(1 + (x : ℂ))) = (a : ℂ) := by
    have := Complex.ofReal_cpow hqpos.le (-(1 + x))
    simpa [a] using this.symm
  have h1eq : (q : ℂ) ^ (-(1 + (x : ℂ) + I * y)) = (a : ℂ) * z := by
    rw [neg_add, Complex.cpow_add _ _ hqc0, h0eq]
  have h2eq : (q : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)) = (a : ℂ) * z ^ 2 := by
    rw [neg_add, Complex.cpow_add _ _ hqc0, h0eq,
      show -(2 * I * (y : ℂ)) = (-(I * y)) + (-(I * y)) by ring,
      Complex.cpow_add _ _ hqc0, sq]
  rw [h0eq, h1eq, h2eq]
  exact re_log_comb_nonneg_aux ha0 ha1 hz

/-- De la Vallée-Poussin 3-4-1 boundary nonvanishing for any holomorphic continuation `Z` of
`NumberField.dedekindZeta K` on `{1}ᶜ`. -/
theorem isDedekindZeta_ne_zero_of_one_le_re {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  rcases hZ with ⟨hdiff, heq⟩
  rcases lt_or_eq_of_le hs with hgt | hre
  · rw [heq s hgt]
    exact dedekindZeta_ne_zero_of_one_lt_re K hgt
  · have hs_eq : s = 1 + I * s.im := by
      conv_lhs => rw [← Complex.re_add_im s, ← hre, Complex.ofReal_one, mul_comm]
    set y : ℝ := s.im
    have hy : y ≠ 0 := by
      intro hy0
      apply hs1
      rw [hs_eq, hy0, Complex.ofReal_zero, mul_zero, add_zero]
    intro hzero
    have hZ0 : Z (1 + I * y) = 0 := hs_eq ▸ hzero
    have hO_pole : (fun x : ℝ => Z (1 + (x : ℂ))) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => (1 : ℂ) / x := by
      have htend_shift : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => 1 + x) ?_ ?_
        · have hc : ContinuousAt (fun x : ℝ => 1 + x) (0 : ℝ) := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simp only [Set.mem_Ioi] at hx ⊢
          linarith
      have htend := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp htend_shift
      have htendZ : Tendsto (fun x : ℝ => (x : ℂ) * Z (1 + (x : ℂ))) (𝓝[>] (0 : ℝ))
          (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_Ioi] at hx
        simp only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
        rw [heq (1 + (x : ℂ)) (by simp [hx])]
      have hO1 := htendZ.isBigO_one ℂ
      refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mp hO1
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hmem1 : (1 + I * y : ℂ) ∈ ({1} : Set ℂ)ᶜ := by simp [hy]
    have hdiff1 : DifferentiableAt ℂ Z (1 + I * y) :=
      hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hmem1)
    have hO_zero : (fun x : ℝ => Z (1 + (x : ℂ) + I * y)) =O[𝓝[>] (0 : ℝ)]
        fun x : ℝ => (x : ℂ) := by
      have hd1 := hdiff1.hasDerivAt
      rw [← zero_add (1 + I * y)] at hd1
      have h1 := (hd1.comp_add_const 0 (1 + I * y)).differentiableAt.isBigO_sub
      have h2 := (Complex.isBigO_comp_ofReal_nhds h1).mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => by simp)
      simp only [zero_add, hZ0, sub_zero]
      ring_nf
    have hmem2 : (1 + 2 * I * y : ℂ) ∈ ({1} : Set ℂ)ᶜ := by simp [hy]
    have hdiff2 : DifferentiableAt ℂ Z (1 + 2 * I * y) :=
      hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hmem2)
    have hO_bdd : (fun x : ℝ => Z (1 + (x : ℂ) + 2 * I * y)) =O[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => (1 : ℂ) := by
      have hcont : ContinuousAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) + 2 * I * y) 0 := by fun_prop
      have hZcont : ContinuousAt Z (1 + (0 : ℂ) + 2 * I * y) := by
        simpa using hdiff2.continuousAt
      have hc : ContinuousAt (fun x : ℝ => Z (1 + (x : ℂ) + 2 * I * y)) 0 :=
        ContinuousAt.comp (g := Z) (f := fun x : ℝ => (1 : ℂ) + (x : ℂ) + 2 * I * y) hZcont hcont
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    have hO_lb : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
        fun x : ℝ => Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + I * y) ^ 4 *
          Z (1 + (x : ℂ) + 2 * I * y) := by
      refine Asymptotics.IsBigO.of_bound' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      rw [heq (1 + (x : ℂ)) (by simp [hx]),
        heq (1 + (x : ℂ) + I * y) (by simp [hx]),
        heq (1 + (x : ℂ) + 2 * I * y) (by simp [hx])]
      simpa using norm_dedekindZeta_product_ge_one K hx y
    have hO_ub := ((hO_pole.pow 3).mul (hO_zero.pow 4)).mul hO_bdd
    have hO_x : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x := by
      have h1 := (hO_lb.trans hO_ub).norm_right
      refine h1.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      have hsimp : ((1 : ℂ) / x) ^ 3 * (x : ℂ) ^ 4 * 1 = (x : ℂ) := by field_simp
      rw [hsimp, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
    have ho_x : (fun x : ℝ => x) =o[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Ioo_mem_nhdsGT hc] with x hx
      simp only [Real.norm_of_nonneg hx.1.le, norm_one, mul_one]
      exact hx.2.le
    have hne_bot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact (Asymptotics.isLittleO_irrefl (l := 𝓝[>] (0 : ℝ))
      (Filter.Eventually.of_forall fun _ => (one_ne_zero : (1 : ℝ) ≠ 0)).frequently)
      (hO_x.trans_isLittleO ho_x)

/-- Under `ERH.ExtendedRiemannHypothesis K`, any `Z` with `ERH.IsDedekindZeta K Z` is nonvanishing
on the entire half-plane `{s | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem isDedekindZeta_ne_zero_of_ERH {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    (hERH : ERH.ExtendedRiemannHypothesis K) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  by_cases hlt : s.re < 1
  · intro h0
    have heq := hERH Z hZ s (by linarith) hlt h0
    linarith
  · exact isDedekindZeta_ne_zero_of_one_le_re K hZ (not_lt.mp hlt) hs1

/-! ### Part 3: Rational-prime fibers and explicit vertical bounds on `Re s ≥ 3/2` and `Re s = 2` -/

omit [NumberField K] in
lemma exists_primeUnder_gen (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
  have : v.asIdeal.IsPrime := v.isPrime
  have hP_ne : Ideal.under ℤ v.asIdeal ≠ ⊥ := Ideal.under_ne_bot ℤ v.ne_bot
  have hP_prime : (Ideal.under ℤ v.asIdeal).IsPrime := inferInstance
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ v.asIdeal)
  have hg_span : Ideal.under ℤ v.asIdeal = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hg_span
    exact hP_ne hg_span
  have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp (hg_span ▸ hP_prime)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  rw [hg_span, Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs g

/-- The unique rational prime `p : Nat.Primes` lying under `v : HeightOneSpectrum (𝓞 K)`. -/
def primeUnder (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨Classical.choose (exists_primeUnder_gen K v),
    (Classical.choose_spec (exists_primeUnder_gen K v)).1⟩

omit [NumberField K] in
lemma under_eq_span_primeUnder (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.under ℤ v.asIdeal = Ideal.span {((primeUnder K v : ℕ) : ℤ)} := by
  unfold primeUnder
  exact (Classical.choose_spec (exists_primeUnder_gen K v)).2

lemma primeUnder_dvd_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (primeUnder K v : ℕ) ∣ Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : v.asIdeal.IsPrime := v.isPrime
  have hu := under_eq_span_primeUnder K v
  have : v.asIdeal.LiesOver (Ideal.span {((primeUnder K v : ℕ) : ℤ)}) := ⟨hu.symm⟩
  have hpow := Ideal.natAbs_pow_inertiaDeg ((primeUnder K v : ℕ) : ℤ) v.asIdeal
  have hf : 0 < v.asIdeal.inertiaDeg ℤ := v.asIdeal.inertiaDeg_pos ℤ
  rw [← hpow]
  simpa using dvd_pow_self (primeUnder K v : ℕ) (Nat.ne_of_gt hf)

lemma primeUnder_le_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (primeUnder K v : ℕ) ≤ Ideal.absNorm v.asIdeal :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
    (primeUnder_dvd_absNorm K v)

lemma finite_primeUnder_fiber (p : Nat.Primes) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) | primeUnder K v = p} := by
  have hfin : ((Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  refine (hfin.preimage (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
    (fun _ _ _ _ h => HeightOneSpectrum.ext h)).subset fun v hv => ?_
  have hu : Ideal.under ℤ v.asIdeal = Ideal.span {((p : ℕ) : ℤ)} := by
    rw [under_eq_span_primeUnder K v, hv]
  exact ⟨v.isPrime, ⟨hu.symm⟩⟩

lemma card_primeUnder_fiber_le_finrank (p : Nat.Primes) :
    Nat.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} ≤ Module.finrank ℚ K := by
  classical
  let pI : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have hp_prime : Prime ((p : ℕ) : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using p.prop)
  have : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have : pI.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hfin_v := finite_primeUnder_fiber K p
  let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} := hfin_v.fintype
  have hfin : (pI.primesOver (𝓞 K)).Finite := Algebra.QuasiFinite.finite_primesOver _
  let _ : Fintype (pI.primesOver (𝓞 K)) := hfin.fintype
  have hcard_le : Fintype.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} ≤
      Fintype.card (pI.primesOver (𝓞 K)) := by
    refine Fintype.card_le_of_injective
      (fun v => ⟨v.1.asIdeal, ⟨v.1.isPrime, ⟨by
        have hv : primeUnder K v.1 = p := v.2
        have hu := under_eq_span_primeUnder K v.1
        rw [hv] at hu
        exact hu.symm⟩⟩⟩)
      (fun a b h => Subtype.ext (HeightOneSpectrum.ext (congr_arg Subtype.val h)))
  have hsum : (∑ q : pI.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) =
      Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := pI)
  have hle_sum : Fintype.card (pI.primesOver (𝓞 K)) ≤
      ∑ q : pI.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ => ?_
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver pI := q.2.2
    exact Right.one_le_mul (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ)
  rw [Nat.card_eq_fintype_card, ← NumberField.RingOfIntegers.rank K]
  omega

private lemma tsum_nat_rpow_neg_three_halves_le :
    (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
  have hsumm : Summable (fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl])
  refine hsumm.tsum_le_of_sum_le fun s => ?_
  set N := s.sup id + 2
  have hsub : s ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hm) (by omega))
  calc (∑ m ∈ s, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ)))
      ≤ ∑ m ∈ Finset.range N, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
    _ = ∑ m ∈ Finset.Ico 2 N, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hsub' : Finset.Ico 2 N ⊆ Finset.range N := fun m hm =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        rw [← Finset.sum_subset hsub']
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : ¬m < 2 := not_lt.mpr (Finset.mem_Ico.mp hm).1
          simp [hm2]
        · intro m hm hnot
          have hm_lt : m < 2 := by
            simp only [Finset.mem_Ico, Finset.mem_range] at hm hnot; omega
          simp [hm_lt]
    _ ≤ ∑ m ∈ Finset.Ico 2 N, 2 * ((Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m - 1 : ℕ) := by
          have : 0 < m - 1 := by omega
          exact_mod_cast this
        have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
        have hsq1_pos : 0 < Real.sqrt (m - 1 : ℕ) := Real.sqrt_pos.mpr hm1pos
        have hsq1_le : Real.sqrt (m - 1 : ℕ) ≤ Real.sqrt m :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
        have hdiff : (Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹ =
            1 / (Real.sqrt (m - 1 : ℕ) * Real.sqrt m * (Real.sqrt m + Real.sqrt (m - 1 : ℕ))) := by
          have hsub_sq : (Real.sqrt m - Real.sqrt (m - 1 : ℕ)) *
              (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) = 1 := by
            have : (Real.sqrt m) ^ 2 - (Real.sqrt (m - 1 : ℕ)) ^ 2 = 1 := by
              rw [Real.sq_sqrt hmpos.le, Real.sq_sqrt hm1pos.le]
              have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              linarith
            linarith
          have hsum_pos : 0 < Real.sqrt m + Real.sqrt (m - 1 : ℕ) := by positivity
          field_simp
          linarith
        rw [hdiff]
        have hpow_eq : (m : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((m : ℝ) * Real.sqrt m) := by
          rw [Real.rpow_neg hmpos.le, one_div,
            show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hmpos, Real.rpow_one, Real.sqrt_eq_rpow]
        rw [hpow_eq]
        have hden : Real.sqrt (m - 1 : ℕ) * Real.sqrt m * (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) ≤
            2 * ((m : ℝ) * Real.sqrt m) := by
          have h1 : Real.sqrt (m - 1 : ℕ) * Real.sqrt m ≤ (m : ℝ) := by
            calc Real.sqrt (m - 1 : ℕ) * Real.sqrt m
                ≤ Real.sqrt m * Real.sqrt m := by gcongr
              _ = m := Real.mul_self_sqrt hmpos.le
          have h2 : Real.sqrt m + Real.sqrt (m - 1 : ℕ) ≤ 2 * Real.sqrt m := by linarith
          nlinarith
        have hpos_l : 0 < Real.sqrt (m - 1 : ℕ) * Real.sqrt m *
            (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) := by positivity
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos_l]
        linarith
    _ ≤ 2 := by
        rw [← Finset.mul_sum]
        have htel : (∑ m ∈ Finset.Ico 2 N,
            ((Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹)) =
            (Real.sqrt (1 : ℕ))⁻¹ - (Real.sqrt (N - 1 : ℕ))⁻¹ := by
          have hN2 : 2 ≤ N := by omega
          have hshift : ∀ k : ℕ, 2 ≤ k →
              (∑ m ∈ Finset.Ico 2 k, ((Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹)) =
              (Real.sqrt (1 : ℕ))⁻¹ - (Real.sqrt (k - 1 : ℕ))⁻¹ := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              rw [Finset.sum_Ico_succ_top hk, ih]
              have hk1 : k + 1 - 1 = k := by omega
              rw [hk1]
              have hkm : k - 1 + 1 = k := by omega
              ring
          exact hshift N hN2
        rw [htel]
        simp only [Nat.cast_one, Real.sqrt_one, inv_one]
        have hnonneg : 0 ≤ (Real.sqrt (N - 1 : ℕ))⁻¹ := by positivity
        linarith

private lemma tsum_nat_rpow_neg_two_le :
    (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ)) ≤ 1 := by
  have hsumm : Summable (fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ)) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl])
  refine hsumm.tsum_le_of_sum_le fun s => ?_
  set N := s.sup id + 2
  have hsub : s ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hm) (by omega))
  calc (∑ m ∈ s, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ))
      ≤ ∑ m ∈ Finset.range N, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
    _ = ∑ m ∈ Finset.Ico 2 N, (m : ℝ) ^ (-2 : ℝ) := by
        have hsub' : Finset.Ico 2 N ⊆ Finset.range N := fun m hm =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        rw [← Finset.sum_subset hsub']
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : ¬m < 2 := not_lt.mpr (Finset.mem_Ico.mp hm).1
          simp [hm2]
        · intro m hm hnot
          have hm_lt : m < 2 := by
            simp only [Finset.mem_Ico, Finset.mem_range] at hm hnot; omega
          simp [hm_lt]
    _ ≤ ∑ m ∈ Finset.Ico 2 N, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m - 1 : ℕ) := by
          have : 0 < m - 1 := by omega
          exact_mod_cast this
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [Real.rpow_neg hmpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hdiff : ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp; linarith
        rw [hdiff, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ 1 := by
        have htel : ∀ k : ℕ, 2 ≤ k →
            (∑ m ∈ Finset.Ico 2 k, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹)) =
            1 - ((k - 1 : ℕ) : ℝ)⁻¹ := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Ico_succ_top hk, ih]
            rw [Nat.add_sub_cancel]; ring
        rw [htel N (by omega)]
        have : 0 ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith

private lemma tsum_heightOne_rpow_le_finrank_mul {σ : ℝ} (hσ : 1 < σ) :
    (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)) ≤
      (Module.finrank ℚ K : ℝ) *
        (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ)) := by
  classical
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)) := by
    refine ((summable_absNorm_rpow K hσ).comp_injective
      (fun _ _ h => HeightOneSpectrum.ext h)).congr fun v => ?_
    simp [v.ne_bot]
  have hsum_m : Summable (fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-σ)) := Real.summable_nat_rpow.mpr (by linarith)
    exact h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl])
  have hsum_p : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
    have hcomp : Summable ((fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ)) ∘
        (fun p : Nat.Primes => (p : ℕ))) :=
      hsum_m.comp_injective (fun _ _ h => Subtype.ext h)
    refine hcomp.congr fun p => ?_
    have hp2 : ¬(p : ℕ) < 2 := not_lt.mpr p.prop.two_le
    simp only [Function.comp_apply, hp2, ↓reduceIte]
  let e := Equiv.sigmaFiberEquiv (primeUnder K)
  have hsig : Summable (fun q : Σ p : Nat.Primes,
      {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} =>
      (Ideal.absNorm q.2.1.asIdeal : ℝ) ^ (-σ)) :=
    (e.summable_iff (f := fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ))).mpr hsum_v
  rw [← e.tsum_eq]
  change (∑' q : Σ p : Nat.Primes, {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
      (Ideal.absNorm q.2.1.asIdeal : ℝ) ^ (-σ)) ≤ _
  rw [hsig.tsum_sigma' (fun p => by
    have : Finite {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} :=
      (finite_primeUnder_fiber K p).to_subtype
    exact Summable.of_finite)]
  have hfib_le : ∀ p : Nat.Primes,
      (∑' v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
        (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ≤
      (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) := by
    intro p
    let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} :=
      (finite_primeUnder_fiber K p).fintype
    rw [tsum_fintype]
    calc (∑ v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
            (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))
        ≤ ∑ _v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p}, ((p : ℕ) : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hle : (p : ℕ) ≤ Ideal.absNorm v.1.asIdeal := by
            have hvp : (p : ℕ) = (primeUnder K v.1 : ℕ) := congr_arg Subtype.val v.2.symm
            rw [hvp]
            exact primeUnder_le_absNorm K v.1
          exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr p.prop.pos)
            (Nat.cast_le.mpr hle) (by linarith)
      _ = (Nat.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} : ℝ) *
            ((p : ℕ) : ℝ) ^ (-σ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) := by
          gcongr
          exact_mod_cast card_primeUnder_fiber_le_finrank K p
  calc (∑' p : Nat.Primes, ∑' v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
          (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))
      ≤ ∑' p : Nat.Primes, (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) :=
        Summable.tsum_le_tsum hfib_le
          ((summable_sigma_of_nonneg (fun _ => by positivity)).mp hsig).2
          (hsum_p.mul_left _)
    _ = (Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := tsum_mul_left
    _ ≤ (Module.finrank ℚ K : ℝ) *
          ∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ) := by
        gcongr
        refine hsum_p.tsum_le_of_sum_le fun s => ?_
        have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (s : Set Nat.Primes) :=
          fun _ _ _ _ h => Subtype.ext h
        have himg : (∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-σ)) =
            ∑ m ∈ s.image (fun p : Nat.Primes => (p : ℕ)),
              if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hp2 : ¬(p : ℕ) < 2 := not_lt.mpr p.prop.two_le
          simp only [hp2, ↓reduceIte]
        rw [himg]
        exact hsum_m.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)

/-- Uniform upper bound `‖ζ_K(s)‖ ≤ exp (4 * [K : ℚ])` on the half-plane `Re s ≥ 3 / 2`. -/
theorem norm_dedekindZeta_le_exp_four_finrank {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖NumberField.dedekindZeta K s‖ ≤ Real.exp (4 * (Module.finrank ℚ K : ℝ)) := by
  have hs1 : 1 < s.re := by linarith
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) => absNormCpow K s v.asIdeal) :=
    (summable_norm_absNormCpow K hs1).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    refine hsum_v.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hsum_rpow : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine ((summable_absNorm_rpow K (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      (fun _ _ h => HeightOneSpectrum.ext h)).congr fun v => ?_
    simp [v.ne_bot]
  rw [← exp_tsum_dedekindZeta K hs1, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [← (Complex.hasSum_re hlog.hasSum).tsum_eq]
  have hterm : ∀ v : HeightOneSpectrum (𝓞 K),
      (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re ≤
        2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro v
    set q : ℕ := Ideal.absNorm v.asIdeal
    have hq2 : 2 ≤ q := one_lt_absNorm_of_heightOne K v
    have hqpos : (0 : ℝ) < q := by positivity
    set z : ℂ := (q : ℂ) ^ (-s)
    have hzn : ‖z‖ ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
    have hq32 : (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have h2le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (q : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq2) (by positivity)
      have h2gt : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg hqpos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (h2gt.trans h2le)
    have hz_half : ‖z‖ ≤ 1 / 2 := hzn.trans hq32
    have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
    have h1mz_le : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      simpa using this
    have h1mz_ne : ‖1 - z‖ > 0 := lt_of_lt_of_le h1mz_pos h1mz_le
    rw [Complex.neg_re, Complex.log_re]
    calc -Real.log ‖1 - z‖
        ≤ -Real.log (1 - ‖z‖) := neg_le_neg (Real.log_le_log h1mz_pos h1mz_le)
      _ = Real.log ((1 - ‖z‖)⁻¹) := (Real.log_inv _).symm
      _ ≤ (1 - ‖z‖)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mz_pos)
      _ = ‖z‖ / (1 - ‖z‖) := by field_simp; ring
      _ ≤ 2 * ‖z‖ := by
          rw [div_le_iff₀ h1mz_pos]
          nlinarith [norm_nonneg z]
      _ ≤ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
  calc (∑' v : HeightOneSpectrum (𝓞 K),
          (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re)
      ≤ ∑' v : HeightOneSpectrum (𝓞 K), 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum hterm (Complex.hasSum_re hlog.hasSum).summable (hsum_rpow.mul_left 2)
    _ = 2 * ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) :=
        tsum_mul_left
    _ ≤ 2 * ((Module.finrank ℚ K : ℝ) *
          (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        gcongr
        exact tsum_heightOne_rpow_le_finrank_mul K (by norm_num)
    _ ≤ 2 * ((Module.finrank ℚ K : ℝ) * 2) := by
        gcongr
        exact tsum_nat_rpow_neg_three_halves_le
    _ = 4 * (Module.finrank ℚ K : ℝ) := by ring

/-- Uniform lower bound `exp (-[K : ℚ]) ≤ ‖ζ_K(2 + it)‖` on the vertical line `Re s = 2`. -/
theorem norm_dedekindZeta_ge_exp_neg_finrank (t : ℝ) :
    Real.exp (-(Module.finrank ℚ K : ℝ)) ≤ ‖NumberField.dedekindZeta K (2 + t * I)‖ := by
  set s : ℂ := 2 + t * I
  have hs1 : 1 < s.re := by simp [s]
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) => absNormCpow K s v.asIdeal) :=
    (summable_norm_absNormCpow K hs1).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    refine hsum_v.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hsum_sq : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) := by
    refine ((summable_absNorm_rpow K (by norm_num : (1 : ℝ) < 2)).comp_injective
      (fun _ _ h => HeightOneSpectrum.ext h)).congr fun v => ?_
    simp [v.ne_bot]
  rw [← exp_tsum_dedekindZeta K hs1, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [← (Complex.hasSum_re hlog.hasSum).tsum_eq]
  have hterm : ∀ v : HeightOneSpectrum (𝓞 K),
      -((Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) ≤
        (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re := by
    intro v
    set q : ℕ := Ideal.absNorm v.asIdeal
    have hq2 : 2 ≤ q := one_lt_absNorm_of_heightOne K v
    set z : ℂ := (q : ℂ) ^ (-s)
    have hzn : ‖z‖ = (q : ℝ) ^ (-2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      simp [s]
    have h1mz_pos : 0 < ‖1 - z‖ := by
      have hlt : ‖z‖ < 1 := by
        rw [hzn]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < q)) (by norm_num)
      have := norm_sub_norm_le (1 : ℂ) z
      simp only [norm_one] at this
      linarith
    have h1mz_le : ‖1 - z‖ ≤ 1 + ‖z‖ := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ = 1 + ‖z‖ := by simp
    rw [Complex.neg_re, Complex.log_re, ← hzn]
    have hlog_le : Real.log ‖1 - z‖ ≤ ‖z‖ := by
      calc Real.log ‖1 - z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log h1mz_pos h1mz_le
        _ ≤ (1 + ‖z‖) - 1 := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg z])
        _ = ‖z‖ := by ring
    linarith
  have hle_sum : (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) := by
    calc (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ))
        ≤ (Module.finrank ℚ K : ℝ) *
            (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ)) :=
          tsum_heightOne_rpow_le_finrank_mul K (by norm_num)
      _ ≤ (Module.finrank ℚ K : ℝ) * 1 := by
          gcongr
          exact tsum_nat_rpow_neg_two_le
      _ = (Module.finrank ℚ K : ℝ) := mul_one _
  calc -(Module.finrank ℚ K : ℝ)
      ≤ -(∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) := by linarith
    _ = ∑' v : HeightOneSpectrum (𝓞 K), -((Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) :=
        tsum_neg.symm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re :=
        Summable.tsum_le_tsum hterm hsum_sq.neg (Complex.hasSum_re hlog.hasSum).summable

/-! ### Part 4: Completed Dedekind zeta interface and Phragmén-Lindelöf convexity bound -/

/-- Archimedean scale constant `A_K = √|d_K| / (2^{r₂} · π^{n/2})` for a number field `K`. -/
def archimedeanScale : ℝ :=
  Real.sqrt |(NumberField.discr K : ℝ)| /
    ((2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      (Real.sqrt Real.pi) ^ Module.finrank ℚ K)

lemma archimedeanScale_pos : 0 < archimedeanScale K := by
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  unfold archimedeanScale
  positivity

lemma archimedeanScale_sq_le_abs_discr :
    (archimedeanScale K) ^ 2 ≤ |(NumberField.discr K : ℝ)| := by
  unfold archimedeanScale
  rw [div_pow, Real.sq_sqrt (abs_nonneg _), mul_pow, ← pow_mul, ← pow_mul]
  have hden : (1 : ℝ) ≤
      ((2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces K * 2) *
        (Real.sqrt Real.pi) ^ (Module.finrank ℚ K * 2)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces K * 2) :=
      one_le_pow₀ (by norm_num)
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have h2 : (1 : ℝ) ≤ (Real.sqrt Real.pi) ^ (Module.finrank ℚ K * 2) := one_le_pow₀ hpi
    nlinarith
  exact div_le_self (abs_nonneg _) hden

/-- Archimedean Gamma factor `A_K^s · Γ(s / 2)^{r₁} · Γ(s)^{r₂}`. -/
def gammaFactor (s : ℂ) : ℂ :=
  ((archimedeanScale K : ℂ) ^ s) *
    (Complex.Gamma (s / 2)) ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gamma s) ^ NumberField.InfinitePlace.nrComplexPlaces K

/-- Output interface of `ARTIN-B3`: completed Dedekind zeta `ξ` with functional equation
`ξ (1 - s) = ξ s` and Phragmén-Lindelöf strip growth condition on `-1/2 < Re s < 3/2`. -/
structure HasCompletedDedekindZeta (Z ξ : ℂ → ℂ) : Prop where
  isZeta : ERH.IsDedekindZeta K Z
  diff_xi : Differentiable ℂ ξ
  xi_eq : ∀ s : ℂ, (∀ m : ℕ, s ≠ -(m : ℂ)) → s ≠ 1 → ξ s = s * (s - 1) * gammaFactor K s * Z s
  func_eq : ∀ s : ℂ, ξ (1 - s) = ξ s
  strip_growth :
    ∃ c < Real.pi / 2, ∃ B : ℝ,
      (fun s : ℂ => (s - 1) * Z s) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun s : ℂ => Real.exp (B * Real.exp (c * |s.im|))

/-- Clean convexity bound on the vertical strip `1/2 ≤ Re s ≤ 7/2`, with explicit constant `C`. -/
structure HasConvexDedekindZeta (Z : ℂ → ℂ) (C : ℝ) : Prop where
  isZeta : ERH.IsDedekindZeta K Z
  C_pos : 0 < C
  bound : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 → s ≠ 1 →
    ‖(s - 1) * Z s‖ ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
      (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 2)))

/-- Exact `σ = -1/2` Gamma shift + `PhragmenLindelof.vertical_strip` yields `HasConvexDedekindZeta`
with universal constant `C = 14` (independent of `K`), without needing Stirling's formula. -/
theorem hasConvexDedekindZeta_of_completed {Z ξ : ℂ → ℂ}
    (hcomp : HasCompletedDedekindZeta K Z ξ) :
    HasConvexDedekindZeta K Z 18 := by
  set n : ℕ := Module.finrank ℚ K
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  set D : ℝ := |(NumberField.discr K : ℝ)|
  have hD_ge1 : (1 : ℝ) ≤ D := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    dsimp only [D]
    exact_mod_cast h1
  -- Step 1: Bound on `Re s = 3/2`.
  have hbound_right : ∀ s : ℂ, s.re = 3 / 2 →
      ‖(s - 1) * Z s / (s + 2) ^ (n + 1)‖ ≤
        D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by
    intro s hs
    have hZeq : Z s = NumberField.dedekindZeta K s := hcomp.isZeta.2 s (by linarith)
    have hZn : ‖Z s‖ ≤ Real.exp (4 * (n : ℝ)) := by
      rw [hZeq]; exact norm_dedekindZeta_le_exp_four_finrank K (by linarith)
    have hs1 : ‖s - 1‖ ≤ |s.im| + 2 := by
      have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      have hre : |(s - 1).re| = 1 / 2 := by
        simp only [Complex.sub_re, Complex.one_re, hs]; norm_num
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith
    have hs2 : (|s.im| + 2) / 3 ≤ ‖s + 2‖ := by
      have hre2 : (s + 2).re = 7 / 2 := by simp [hs]; norm_num
      have hsq : ‖s + 2‖ ^ 2 = (7 / 2 : ℝ) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre2]; simp; ring
      have hge : ((|s.im| + 2) / 3) ^ 2 ≤ ‖s + 2‖ ^ 2 := by
        rw [hsq]
        have hsq_abs : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
        nlinarith [abs_nonneg s.im]
      nlinarith [norm_nonneg (s + 2), abs_nonneg s.im]
    have hs2_ge1 : (1 : ℝ) ≤ ‖s + 2‖ := by
      have := Complex.abs_re_le_norm (s + 2)
      have hre2 : (s + 2).re = 7 / 2 := by simp [hs]; norm_num
      rw [hre2] at this
      norm_num at this
      linarith
    have hnum_div : ‖s - 1‖ / ‖s + 2‖ ^ (n + 1) ≤ (3 : ℝ) ^ (n + 1) := by
      have hpow : (|s.im| + 2) / 3 ≤ ‖s + 2‖ ^ (n + 1) :=
        hs2.trans (le_self_pow₀ hs2_ge1 (Nat.succ_ne_zero n))
      have hpos : 0 < ‖s + 2‖ ^ (n + 1) := by positivity
      rw [div_le_iff₀ hpos]
      have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (n + 1) :=
        le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_ne_zero n)
      nlinarith [abs_nonneg s.im]
    rw [norm_div, norm_mul, norm_pow,
      show ‖s - 1‖ * ‖Z s‖ / ‖s + 2‖ ^ (n + 1) = ‖Z s‖ * (‖s - 1‖ / ‖s + 2‖ ^ (n + 1)) by ring]
    calc ‖Z s‖ * (‖s - 1‖ / ‖s + 2‖ ^ (n + 1))
        ≤ Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by gcongr
      _ ≤ D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hD_ge1
  -- Step 2: Bound on `Re s = -1/2` via exact Gamma shift `1 - s = conj s + 2`.
  have hbound_left : ∀ s : ℂ, s.re = -1 / 2 →
      ‖(s - 1) * Z s / (s + 2) ^ (n + 1)‖ ≤
        D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; norm_num at hs
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; norm_num at hs
    have h1ms_re : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
    have h1ms_np : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [h1ms_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs_np : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [hs, Complex.neg_re, Complex.natCast_re] at hre
      have hm : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
      omega
    have h1ms1 : 1 - s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1ms_re; norm_num at h1ms_re
    have hfe := hcomp.func_eq s
    rw [hcomp.xi_eq (1 - s) h1ms_np h1ms1, hcomp.xi_eq s hs_np hs1] at hfe
    have hpoly : (1 - s) * (1 - s - 1) = s * (s - 1) := by ring
    rw [hpoly] at hfe
    have hmul_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hgf_eq : gammaFactor K s * Z s = gammaFactor K (1 - s) * Z (1 - s) := by
      have h1 : s * (s - 1) * (gammaFactor K s * Z s) =
          s * (s - 1) * (gammaFactor K (1 - s) * Z (1 - s)) := by
        calc s * (s - 1) * (gammaFactor K s * Z s)
            = s * (s - 1) * gammaFactor K s * Z s := by ring
          _ = s * (s - 1) * gammaFactor K (1 - s) * Z (1 - s) := hfe.symm
          _ = s * (s - 1) * (gammaFactor K (1 - s) * Z (1 - s)) := by ring
      exact mul_left_cancel₀ hmul_ne h1
    -- Exact Gamma shifts at `Re s = -1/2`: `1 - s = conj s + 2`, `(1 - s)/2 = conj s / 2 + 1`.
    have h1ms_conj : 1 - s = starRingEnd ℂ s + 2 := by
      apply Complex.ext
      · simp [hs]; norm_num
      · simp
    have hconj_ne0 : starRingEnd ℂ s ≠ 0 := by
      intro h; apply hs0; exact (map_eq_zero (starRingEnd ℂ)).mp h
    have hconj1_ne0 : starRingEnd ℂ s + 1 ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp [hs] at this
      norm_num at this
    have hconj2_ne0 : starRingEnd ℂ s / 2 ≠ 0 := div_ne_zero hconj_ne0 two_ne_zero
    have hG1 : Complex.Gamma (1 - s) =
        (starRingEnd ℂ s + 1) * starRingEnd ℂ s * Complex.Gamma (starRingEnd ℂ s) := by
      rw [h1ms_conj, show starRingEnd ℂ s + 2 = (starRingEnd ℂ s + 1) + 1 by ring,
        Complex.Gamma_add_one _ hconj1_ne0, Complex.Gamma_add_one _ hconj_ne0]
      ring
    have hG2 : Complex.Gamma ((1 - s) / 2) =
        (starRingEnd ℂ s / 2) * Complex.Gamma (starRingEnd ℂ s / 2) := by
      rw [h1ms_conj, show (starRingEnd ℂ s + 2) / 2 = starRingEnd ℂ s / 2 + 1 by ring,
        Complex.Gamma_add_one _ hconj2_ne0]
    have hG_ne0 : Complex.Gamma s ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have hre := congr_arg Complex.re hm
      simp only [hs, Complex.neg_re, Complex.natCast_re] at hre
      have h2m : (-1 : ℝ) = -2 * (m : ℝ) := by linarith
      have hnat : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = 1)
      omega
    have hGhalf_ne0 : Complex.Gamma (s / 2) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have hre := congr_arg Complex.re hm
      simp only [Complex.div_ofNat_re, hs, Complex.neg_re, Complex.natCast_re] at hre
      have hnat : (4 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (4 * (m : ℝ)) = 1)
      omega
    have hnorm_G1 : ‖Complex.Gamma (1 - s)‖ =
        ‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖ * ‖Complex.Gamma s‖ := by
      rw [hG1, norm_mul, norm_mul, Complex.Gamma_conj, Complex.norm_conj]
      simp only [Complex.norm_conj]
    have hnorm_G2 : ‖Complex.Gamma ((1 - s) / 2)‖ =
        ‖starRingEnd ℂ s / 2‖ * ‖Complex.Gamma (s / 2)‖ := by
      have hdiv_conj : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by
        rw [map_div₀, map_ofNat]
      rw [hG2, norm_mul, hdiv_conj, Complex.Gamma_conj, Complex.norm_conj,
        Complex.norm_conj]
    have hnorm_A : ‖(archimedeanScale K : ℂ) ^ (1 - s)‖ /
        ‖(archimedeanScale K : ℂ) ^ s‖ = (archimedeanScale K) ^ 2 := by
      have hApos := archimedeanScale_pos K
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hApos, Complex.norm_cpow_eq_rpow_re_of_pos hApos,
        h1ms_re, hs, ← Real.rpow_sub hApos]
      norm_num
    have hZ_norm : ‖Z s‖ = (archimedeanScale K) ^ 2 *
        ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
          NumberField.InfinitePlace.nrComplexPlaces K *
        ‖Z (1 - s)‖ := by
      have hnorm_eq := congr_arg norm hgf_eq
      simp only [gammaFactor, norm_mul, norm_pow, hnorm_G1, hnorm_G2, mul_pow] at hnorm_eq
      have hApos := archimedeanScale_pos K
      have hAn_ne : ‖(archimedeanScale K : ℂ) ^ s‖ ≠ 0 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hApos]
        exact (Real.rpow_pos_of_pos hApos _).ne'
      have hG1_ne : ‖Complex.Gamma s‖ ^ NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.mpr hG_ne0)
      have hG2_ne : ‖Complex.Gamma (s / 2)‖ ^ NumberField.InfinitePlace.nrRealPlaces K ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.mpr hGhalf_ne0)
      have h1 : ‖(archimedeanScale K : ℂ) ^ (1 - s)‖ =
          (archimedeanScale K) ^ 2 * ‖(archimedeanScale K : ℂ) ^ s‖ := by
        rw [← hnorm_A, div_mul_cancel₀ _ hAn_ne]
      rw [h1] at hnorm_eq
      have hfac_ne : ‖(archimedeanScale K : ℂ) ^ s‖ *
          ‖Complex.Gamma (s / 2)‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
          ‖Complex.Gamma s‖ ^ NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 :=
        mul_ne_zero (mul_ne_zero hAn_ne hG2_ne) hG1_ne
      apply mul_left_cancel₀ hfac_ne
      linear_combination hnorm_eq
    have hZ1ms : ‖Z (1 - s)‖ ≤ Real.exp (4 * (n : ℝ)) := by
      rw [hcomp.isZeta.2 (1 - s) (by linarith)]
      exact norm_dedekindZeta_le_exp_four_finrank K (by linarith)
    have hs2_lb : (|s.im| + 2) / 3 ≤ ‖s + 2‖ := by
      have hre2 : (s + 2).re = 3 / 2 := by simp [hs]; norm_num
      have hsq : ‖s + 2‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre2]; simp; ring
      have hge : ((|s.im| + 2) / 3) ^ 2 ≤ ‖s + 2‖ ^ 2 := by
        rw [hsq]
        have hsq_abs : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
        nlinarith [abs_nonneg s.im]
      nlinarith [norm_nonneg (s + 2), abs_nonneg s.im]
    have hnorm_s : ‖starRingEnd ℂ s‖ ≤ |s.im| + 2 := by
      rw [Complex.norm_conj]
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      rw [hs] at h1
      norm_num at h1
      linarith
    have hnorm_s1 : ‖starRingEnd ℂ s + 1‖ ≤ |s.im| + 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (starRingEnd ℂ s + 1)
      have hre : (starRingEnd ℂ s + 1).re = 1 / 2 := by simp [hs]; norm_num
      have him : (starRingEnd ℂ s + 1).im = -s.im := by simp
      rw [hre, him, abs_neg] at h1
      norm_num at h1
      linarith
    have hnorm_shalf : ‖starRingEnd ℂ s / 2‖ ≤ |s.im| + 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_nonneg (starRingEnd ℂ s)]
    have hnorm_sm1 : ‖s - 1‖ ≤ |s.im| + 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : (s - 1).re = -3 / 2 := by simp [hs]; norm_num
      have him : (s - 1).im = s.im := by simp
      rw [hre, him] at h1
      norm_num at h1
      linarith
    have hr12 : NumberField.InfinitePlace.nrRealPlaces K +
        2 * NumberField.InfinitePlace.nrComplexPlaces K = n :=
      NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hgamma_le :
        ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
          NumberField.InfinitePlace.nrComplexPlaces K ≤ (|s.im| + 2) ^ n := by
      have h1 : ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K ≤
          (|s.im| + 2) ^ NumberField.InfinitePlace.nrRealPlaces K :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_shalf _
      have h2 : (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
          NumberField.InfinitePlace.nrComplexPlaces K ≤
          (|s.im| + 2) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) := by
        rw [pow_mul, sq]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul hnorm_s1 hnorm_s (norm_nonneg _) (by positivity)) _
      calc _ ≤ (|s.im| + 2) ^ NumberField.InfinitePlace.nrRealPlaces K *
              (|s.im| + 2) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (|s.im| + 2) ^ (NumberField.InfinitePlace.nrRealPlaces K +
              2 * NumberField.InfinitePlace.nrComplexPlaces K) := (pow_add _ _ _).symm
        _ = (|s.im| + 2) ^ n := by rw [hr12]
    have hnum_le : ‖(s - 1) * Z s‖ ≤ D * Real.exp (4 * (n : ℝ)) * (|s.im| + 2) ^ (n + 1) := by
      rw [norm_mul, hZ_norm]
      have hA2 := archimedeanScale_sq_le_abs_discr K
      calc ‖s - 1‖ * ((archimedeanScale K) ^ 2 *
            ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
            (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
              NumberField.InfinitePlace.nrComplexPlaces K * ‖Z (1 - s)‖)
          = (archimedeanScale K) ^ 2 * ‖Z (1 - s)‖ *
            (‖s - 1‖ * (‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
            (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
              NumberField.InfinitePlace.nrComplexPlaces K)) := by ring
        _ ≤ D * Real.exp (4 * (n : ℝ)) * ((|s.im| + 2) * (|s.im| + 2) ^ n) := by
            gcongr
        _ = D * Real.exp (4 * (n : ℝ)) * (|s.im| + 2) ^ (n + 1) := by
            rw [pow_succ']
    have hden_ge : ((|s.im| + 2) / 3) ^ (n + 1) ≤ ‖s + 2‖ ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hs2_lb (n + 1)
    have hden_pos : 0 < ‖s + 2‖ ^ (n + 1) := by
      have : 0 < (|s.im| + 2) / 3 := by positivity
      exact lt_of_lt_of_le (pow_pos this _) hden_ge
    rw [norm_div, norm_pow, div_le_iff₀ hden_pos]
    calc ‖(s - 1) * Z s‖
        ≤ D * Real.exp (4 * (n : ℝ)) * (|s.im| + 2) ^ (n + 1) := hnum_le
      _ = D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) * ((|s.im| + 2) / 3) ^ (n + 1) := by
          rw [div_pow]; field_simp
      _ ≤ D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) * ‖s + 2‖ ^ (n + 1) := by
          gcongr
  -- Step 3: Apply `PhragmenLindelof.vertical_strip` to `F s = (s - 1) * Z s / (s + 2)^(n + 1)`
  -- (using removable singularity at `s = 1` via `hcomp.xi_eq`).
  let g : ℂ → ℂ := fun s =>
    if s = 1 then (NumberField.dedekindZeta_residue K : ℂ) else (s - 1) * Z s
  have hg_diff : DifferentiableOn ℂ g (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) := by
    have hmem1 : (1 : ℂ) ∈ Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ) := by
      simp only [Set.mem_preimage, Complex.one_re, Set.mem_Ioo]; norm_num
    have hopen : IsOpen (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) :=
      isOpen_Ioo.preimage Complex.continuous_re
    -- Express `g` near `s = 1` via `ξ s / (s * gammaFactor K s)` which is holomorphic at `1`.
    have hdiff_compl :
        DifferentiableOn ℂ g ((Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) \ {1}) := by
      intro s hs
      have hs1 : s ≠ 1 := hs.2
      have hZat : DifferentiableAt ℂ Z s :=
        hcomp.isZeta.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
      have hmul_at : DifferentiableAt ℂ (fun w => (w - 1) * Z w) s :=
        ((differentiableAt_id.sub (differentiableAt_const 1)).mul hZat)
      have hev : g =ᶠ[𝓝 s] fun w => (w - 1) * Z w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
        have hw1 : w ≠ 1 := hw
        simp [g, hw1]
      exact (hmul_at.congr_of_eventuallyEq hev).differentiableWithinAt
    have hdiff_at1 : DifferentiableAt ℂ g 1 := by
      let q : ℂ → ℂ := fun s => ξ s / (s * gammaFactor K s)
      have hgf1_ne : gammaFactor K 1 ≠ 0 := by
        unfold gammaFactor
        have hApos := archimedeanScale_pos K
        have h1 : (archimedeanScale K : ℂ) ^ (1 : ℂ) ≠ 0 := by
          simp [hApos.ne']
        have h2 : Complex.Gamma ((1 : ℂ) / 2) ≠ 0 := by
          refine Complex.Gamma_ne_zero fun m hm => ?_
          have hre := congr_arg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
            Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have h3 : Complex.Gamma (1 : ℂ) ≠ 0 := by simp [Complex.Gamma_one]
        exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
      have hgf_diff1 : DifferentiableAt ℂ (gammaFactor K) 1 := by
        unfold gammaFactor
        have hApos := archimedeanScale_pos K
        have hd1 : DifferentiableAt ℂ (fun s : ℂ => (archimedeanScale K : ℂ) ^ s) 1 :=
          differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hApos.ne'))
        have hd2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) 1 := by
          refine DifferentiableAt.comp (1 : ℂ) (Complex.differentiableAt_Gamma _ ?_)
            (differentiableAt_id.div_const 2)
          intro m hm
          have hre := congr_arg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
            Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hd3 : DifferentiableAt ℂ Complex.Gamma 1 := by
          refine Complex.differentiableAt_Gamma 1 fun m hm => ?_
          have hre := congr_arg Complex.re hm
          simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact (hd1.mul (hd2.pow _)).mul (hd3.pow _)
      have hq_diff : DifferentiableAt ℂ q 1 :=
        (hcomp.diff_xi 1).div (differentiableAt_id.mul hgf_diff1) (by simp [hgf1_ne])
      have hq_eq_g_ne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), g s = q s := by
        have hnhds : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
        have hgf_ne_ev : ∀ᶠ s in 𝓝 (1 : ℂ), gammaFactor K s ≠ 0 :=
          hgf_diff1.continuousAt.eventually_ne hgf1_ne
        filter_upwards [nhdsWithin_le_nhds hnhds, nhdsWithin_le_nhds hgf_ne_ev,
          self_mem_nhdsWithin] with s hs_pos hgf_ne hs1
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_pos hs1
        have hs_np : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
          have hre := congr_arg Complex.re h
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hs0 : s ≠ 0 := by simpa using hs_np 0
        have hxi := hcomp.xi_eq s hs_np hs1
        simp only [g, hs1, ↓reduceIte, q, hxi]
        have hden : s * gammaFactor K s ≠ 0 := mul_ne_zero hs0 hgf_ne
        field_simp
      have hq1 : q 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
        have h1 : Tendsto (fun x : ℝ => q (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (q 1)) := by
          have hc := hq_diff.continuousAt.tendsto
          have hofR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact hc.comp hofR
        have h2 : Tendsto (fun x : ℝ => q (x : ℂ)) (𝓝[>] (1 : ℝ))
            (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
          have h3 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
          have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            simp only [Set.mem_Ioi] at hx
            intro h
            have h1 : (x : ℂ) = 1 := Set.mem_singleton_iff.mp h
            have hre := congr_arg Complex.re h1
            simp at hre
            linarith
          refine h3.congr' ?_
          filter_upwards [self_mem_nhdsWithin, hmap.eventually hq_eq_g_ne] with x hx hgx
          simp only [Set.mem_Ioi] at hx
          have hx1 : (x : ℂ) ≠ 1 := by
            intro h; have := congr_arg Complex.re h; simp at this; linarith
          rw [← hgx]
          simp only [g, hx1, ↓reduceIte]
          rw [hcomp.isZeta.2 (x : ℂ) (by simpa using hx)]
        have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact tendsto_nhds_unique h1 h2
      have hge : g =ᶠ[𝓝 (1 : ℂ)] q := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        rw [eventually_nhdsWithin_iff] at hq_eq_g_ne
        refine ⟨{s | s ≠ 1 → g s = q s}, hq_eq_g_ne, fun s hs => ?_⟩
        by_cases h1 : s = 1
        · subst h1; simp [g, hq1]
        · exact hs h1
      exact hq_diff.congr_of_eventuallyEq hge
    intro s hs
    by_cases h1 : s = 1
    · subst h1; exact hdiff_at1.differentiableWithinAt
    · exact (hdiff_compl.differentiableAt
        ((hopen.sdiff isClosed_singleton).mem_nhds ⟨hs, h1⟩)).differentiableWithinAt
  let F : ℂ → ℂ := fun s => g s / (s + 2) ^ (n + 1)
  have hF_diff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
    have hF_open : DifferentiableOn ℂ F (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) := by
      refine hg_diff.div (fun s _ => ((differentiableAt_id.add (differentiableAt_const 2)).pow
        (n + 1)).differentiableWithinAt) fun s hs => ?_
      refine pow_ne_zero _ fun h => ?_
      have hre := congr_arg Complex.re h
      simp only [Set.mem_preimage, Set.mem_Ioo] at hs
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
      linarith
    have hsub : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆
        Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆
          Complex.re ⁻¹' Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) :=
        (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
          (Set.preimage_mono Set.Ioo_subset_Icc_self)
      exact hcl.trans (Set.preimage_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨hF_open.mono (Set.preimage_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      hF_open.continuousOn.mono hsub⟩
  have hF_growth : ∃ c < Real.pi / ((3 / 2 : ℝ) - (-1 / 2 : ℝ)), ∃ B : ℝ,
      F =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun z : ℂ => Real.exp (B * Real.exp (c * |z.im|)) := by
    rcases hcomp.strip_growth with ⟨c, hc, B, hO⟩
    refine ⟨c, by linarith, B, ?_⟩
    have hbound_inv : (fun s : ℂ => ((s + 2) ^ (n + 1))⁻¹) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))] fun _ => (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      refine Filter.mem_inf_of_right ?_
      intro s hs
      simp only [Set.mem_preimage, Set.mem_Ioo] at hs
      have hs2 : (1 : ℝ) ≤ ‖s + 2‖ := by
        have hre : (3 / 2 : ℝ) < (s + 2).re := by simp; linarith [hs.1]
        have := Complex.abs_re_le_norm (s + 2)
        have : (3 / 2 : ℝ) ≤ |(s + 2).re| := le_trans hre.le (le_abs_self _)
        linarith
      have hpow : (1 : ℝ) ≤ ‖s + 2‖ ^ (n + 1) := one_le_pow₀ hs2
      simp only [norm_inv, norm_pow, norm_one, mul_one]
      exact inv_le_one_of_one_le₀ hpow
    have hcongr : F =ᶠ[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
        fun s => ((s - 1) * Z s) * ((s + 2) ^ (n + 1))⁻¹ := by
      have him1 : {s : ℂ | 1 < |s.im|} ∈ comap (_root_.abs ∘ Complex.im) atTop :=
        ⟨Set.Ioi 1, Filter.Ioi_mem_atTop 1, fun _ h => h⟩
      refine Filter.mem_inf_of_left (Filter.mem_of_superset him1 fun s hs => ?_)
      have hs1 : s ≠ 1 := by
        intro h; subst h; simp only [Set.mem_ofPred_eq, Complex.one_im, abs_zero] at hs
        linarith
      change F s = ((s - 1) * Z s) * ((s + 2) ^ (n + 1))⁻¹
      simp only [F, g, hs1, ↓reduceIte, div_eq_mul_inv]
    have hmul := hO.mul hbound_inv
    simpa [mul_one] using hmul.congr' hcongr.symm (Filter.Eventually.of_forall fun _ => rfl)
  set M : ℝ := D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1)
  have hF_le : ∀ s : ℂ, (-1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → ‖F s‖ ≤ M := by
    intro s hsa hsb
    refine PhragmenLindelof.vertical_strip hF_diff hF_growth ?_ ?_ hsa hsb
    · intro z hz
      have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; norm_num at hz
      simpa [F, g, hz1] using hbound_left z hz
    · intro z hz
      have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; norm_num at hz
      simpa [F, g, hz1] using hbound_right z hz
  -- Step 4: Conclude the exponential convexity bound on `1/2 ≤ Re s ≤ 7/2`.
  refine ⟨hcomp.isZeta, by norm_num, fun s hs_lo hs_hi hs1 => ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|s.im| + 2) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hD_log : Real.exp (Real.log D) = D := Real.exp_log (by linarith)
  by_cases hmid : s.re ≤ 3 / 2
  · have hFs := hF_le s (by linarith) hmid
    simp only [F, g, hs1, ↓reduceIte, norm_div, norm_pow] at hFs
    have hs2_ub : ‖s + 2‖ ≤ 2 * (|s.im| + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s + 2)
      have hre : |(s + 2).re| ≤ 7 / 2 := by
        simp only [Complex.add_re, Complex.re_ofNat]
        rw [abs_of_nonneg (by linarith)]
        linarith
      simp only [Complex.add_im, Complex.im_ofNat, add_zero] at h1
      linarith [abs_nonneg s.im]
    have hden_pos : 0 < ‖s + 2‖ ^ (n + 1) := by
      have : (2 : ℝ) < (s + 2).re := by simp; linarith
      have : 0 < ‖s + 2‖ := lt_of_lt_of_le (by linarith)
        ((le_abs_self _).trans (Complex.abs_re_le_norm (s + 2)))
      positivity
    rw [div_le_iff₀ hden_pos] at hFs
    have hprod_le : ‖(s - 1) * Z s‖ ≤ M * (2 * (|s.im| + 2)) ^ (n + 1) :=
      hFs.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hs2_ub _) (by positivity))
    -- Bound `M * (2 * (|t| + 2))^(n+1) ≤ exp(18 * (log D + n * log(|t|+2)))`.
    have h6_le : (6 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.71828 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith
    have h2_le_t : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    have hM_simp : M * (2 * (|s.im| + 2)) ^ (n + 1) =
        D * Real.exp (4 * (n : ℝ)) * (6 : ℝ) ^ (n + 1) * (|s.im| + 2) ^ (n + 1) := by
      rw [show (6 : ℝ) = 3 * 2 by norm_num]
      simp only [M, mul_pow]
      ring
    rw [hM_simp] at hprod_le
    have h6pow : (6 : ℝ) ^ (n + 1) ≤ Real.exp (2 * ((n : ℝ) + 1)) := by
      calc (6 : ℝ) ^ (n + 1) ≤ (Real.exp 2) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h6_le _
        _ = Real.exp ((n + 1 : ℕ) * 2) := (Real.exp_nat_mul 2 (n + 1)).symm
        _ = Real.exp (2 * ((n : ℝ) + 1)) := by push_cast; ring_nf
    have hexp_t : (|s.im| + 2) ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log (|s.im| + 2)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      push_cast; ring_nf
    have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    calc ‖(s - 1) * Z s‖
        ≤ D * Real.exp (4 * (n : ℝ)) * Real.exp (2 * ((n : ℝ) + 1)) *
            Real.exp (((n : ℝ) + 1) * Real.log (|s.im| + 2)) := by
          rw [← hexp_t]
          exact hprod_le.trans (by gcongr)
      _ = Real.exp (Real.log D + 4 * (n : ℝ) + 2 * ((n : ℝ) + 1) +
            ((n : ℝ) + 1) * Real.log (|s.im| + 2)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, hD_log]
      _ ≤ Real.exp (18 * (Real.log D + (n : ℝ) * Real.log (|s.im| + 2))) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
  · push Not at hmid
    have hZeq : Z s = NumberField.dedekindZeta K s := hcomp.isZeta.2 s (by linarith)
    have hZn : ‖Z s‖ ≤ Real.exp (4 * (n : ℝ)) := by
      rw [hZeq]; exact norm_dedekindZeta_le_exp_four_finrank K hmid.le
    have hsm1 : ‖s - 1‖ ≤ 2 * (|s.im| + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : |(s - 1).re| ≤ 5 / 2 := by
        simp only [Complex.sub_re, Complex.one_re]
        rw [abs_of_nonneg (by linarith)]
        linarith
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith [abs_nonneg s.im]
    have h2_le_exp : 2 * (|s.im| + 2) ≤ Real.exp (2 * Real.log (|s.im| + 2)) := by
      have h1 : 2 * (|s.im| + 2) ≤ (|s.im| + 2) ^ 2 := by nlinarith [abs_nonneg s.im]
      calc 2 * (|s.im| + 2) ≤ (|s.im| + 2) ^ 2 := h1
        _ = Real.exp (2 * Real.log (|s.im| + 2)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im])]
            push_cast; ring_nf
    have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    calc ‖(s - 1) * Z s‖ = ‖s - 1‖ * ‖Z s‖ := norm_mul _ _
      _ ≤ Real.exp (2 * Real.log (|s.im| + 2)) * Real.exp (4 * (n : ℝ)) :=
          mul_le_mul (hsm1.trans h2_le_exp) hZn (norm_nonneg _) (by positivity)
      _ = Real.exp (2 * Real.log (|s.im| + 2) + 4 * (n : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (18 * (Real.log D + (n : ℝ) * Real.log (|s.im| + 2))) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith

/-! ### Part 5: Dedekind von Mangoldt function, Chebyshev `psiDedekind`, and `-ζ_K'/ζ_K` -/

/-- The Dedekind von Mangoldt function of a number field `K`:
`Λ_K(n) = ∑_{P, m ≥ 1, N(P)^m = n} log (N(P))`. -/
def dedekindVonMangoldt (n : ℕ) : ℝ :=
  open scoped Classical in
  ∑' v : HeightOneSpectrum (𝓞 K),
    if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n then
      Real.log (Ideal.absNorm v.asIdeal)
    else 0

/-- The Dedekind Chebyshev prime-ideal counting function `ψ_K(x) = ∑_{1 ≤ n < x} Λ_K(n)`. -/
def psiDedekind (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n

lemma dedekindVonMangoldt_nonneg (n : ℕ) : 0 ≤ dedekindVonMangoldt K n := by
  refine tsum_nonneg fun v => ?_
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast (one_lt_absNorm_of_heightOne K v).le)
  · exact le_rfl

lemma dedekindVonMangoldt_zero : dedekindVonMangoldt K 0 = 0 := by
  classical
  unfold dedekindVonMangoldt
  have hne : ∀ v : HeightOneSpectrum (𝓞 K),
      ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = 0 := by
    rintro v ⟨m, _, hm⟩
    have h1 := one_lt_absNorm_of_heightOne K v
    exact (pow_ne_zero m (by omega)) hm
  rw [tsum_congr (fun v => ite_eq_right_iff.mpr (fun h => absurd h (hne v))), tsum_zero]

lemma dedekindVonMangoldt_one : dedekindVonMangoldt K 1 = 0 := by
  classical
  unfold dedekindVonMangoldt
  have hne : ∀ v : HeightOneSpectrum (𝓞 K),
      ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = 1 := by
    rintro v ⟨m, hm1, hm⟩
    have h1 := one_lt_absNorm_of_heightOne K v
    have hgt : 1 < (Ideal.absNorm v.asIdeal) ^ m := one_lt_pow₀ h1 (by omega)
    omega
  rw [tsum_congr (fun v => ite_eq_right_iff.mpr (fun h => absurd h (hne v))), tsum_zero]

lemma finite_heightOne_pow_eq (n : ℕ) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) |
      ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n} := by
  by_cases hn0 : n = 0
  · subst hn0
    refine Set.finite_empty.subset fun v ⟨m, _, hm⟩ => ?_
    have := one_lt_absNorm_of_heightOne K v
    exact (pow_ne_zero m (by omega)) hm
  · have hfin : (⋃ k ∈ Finset.Icc 1 n, {I : Ideal (𝓞 K) | Ideal.absNorm I = k}).Finite :=
      (Finset.finite_toSet _).biUnion fun k _ => Ideal.finite_setOfPred_absNorm_eq k
    refine (hfin.preimage (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      (fun _ _ _ _ h => HeightOneSpectrum.ext h)).subset fun v ⟨m, hm1, hm⟩ => ?_
    have h1 := one_lt_absNorm_of_heightOne K v
    have hle : Ideal.absNorm v.asIdeal ≤ n := by
      calc Ideal.absNorm v.asIdeal = (Ideal.absNorm v.asIdeal) ^ 1 := (pow_one _).symm
        _ ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_right (by omega) hm1
        _ = n := hm
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hle⟩) rfl

/-- Elementary upper bound `Λ_K(n) ≤ [K : ℚ] * log n` for every `n ≥ 1`. -/
theorem dedekindVonMangoldt_le {n : ℕ} (hn : 1 ≤ n) :
    dedekindVonMangoldt K n ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  by_cases hn1 : n = 1
  · subst hn1; simp [dedekindVonMangoldt_one]
  -- If `Λ_K(n) > 0`, every contributing `v` has `primeUnder K v ∣ n`, and in fact `n` is a power
  -- of a single rational prime `p`, so all contributing `v` lie in the fiber over `p` (`≤ [K:ℚ]`).
  by_cases hex : ∃ v : HeightOneSpectrum (𝓞 K),
      ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n
  · rcases hex with ⟨v₀, m₀, hm₀, heq₀⟩
    set p : Nat.Primes := primeUnder K v₀
    have hp_eq : ∀ v : HeightOneSpectrum (𝓞 K),
        (∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n) → primeUnder K v = p := by
      intro v ⟨m, hm, heq⟩
      -- `absNorm v.asIdeal` is a power of `primeUnder K v`!
      have hpow_v : ∀ w : HeightOneSpectrum (𝓞 K),
          ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = (primeUnder K w : ℕ) ^ f := by
        intro w
        have : w.asIdeal.IsMaximal := w.isMaximal
        have : w.asIdeal.IsPrime := w.isPrime
        have : w.asIdeal.LiesOver (Ideal.span {((primeUnder K w : ℕ) : ℤ)}) :=
          ⟨(under_eq_span_primeUnder K w).symm⟩
        refine ⟨w.asIdeal.inertiaDeg ℤ, w.asIdeal.inertiaDeg_pos ℤ, ?_⟩
        simpa using (Ideal.natAbs_pow_inertiaDeg ((primeUnder K w : ℕ) : ℤ) w.asIdeal).symm
      obtain ⟨f₀, hf₀, hv₀⟩ := hpow_v v₀
      obtain ⟨f, hf, hv⟩ := hpow_v v
      have h1 : (p : ℕ) ^ (f₀ * m₀) = n := by rw [pow_mul, ← hv₀, heq₀]
      have h2 : (primeUnder K v : ℕ) ^ (f * m) = n := by rw [pow_mul, ← hv, heq]
      have hdvd : (primeUnder K v : ℕ) ∣ (p : ℕ) ^ (f₀ * m₀) := by
        rw [h1, ← h2]; exact dvd_pow_self _ (Nat.mul_ne_zero (by omega) (by omega))
      have hdvd' : (primeUnder K v : ℕ) ∣ (p : ℕ) :=
        (primeUnder K v).prop.dvd_of_dvd_pow hdvd
      exact Subtype.ext
        (((Nat.dvd_prime p.prop).mp hdvd').resolve_left (primeUnder K v).prop.ne_one)
    have hfin := finite_primeUnder_fiber K p
    let S : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset
    unfold dedekindVonMangoldt
    rw [tsum_eq_sum (s := S) (fun v hv => by
      have hnot : ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n := by
        intro h
        exact hv (hfin.mem_toFinset.mpr (hp_eq v h))
      simp [hnot])]
    calc (∑ v ∈ S, if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n then
            Real.log (Ideal.absNorm v.asIdeal) else 0)
        ≤ ∑ _v ∈ S, Real.log n := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rcases h with ⟨m, hm, heq⟩
            have h1 := one_lt_absNorm_of_heightOne K v
            have hle : Ideal.absNorm v.asIdeal ≤ n := by
              calc Ideal.absNorm v.asIdeal = (Ideal.absNorm v.asIdeal) ^ 1 := (pow_one _).symm
                _ ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_right (by omega) hm
                _ = n := heq
            exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
          · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)
      _ = (S.card : ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (Nat.one_le_cast.mpr hn))
          have hcard : S.card =
              Nat.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} := by
            let _ : Fintype {v : HeightOneSpectrum (𝓞 K) | primeUnder K v = p} := hfin.fintype
            have h1 : S.card =
                Fintype.card {v : HeightOneSpectrum (𝓞 K) | primeUnder K v = p} :=
              Set.Finite.card_toFinset hfin
            rw [h1, ← Nat.card_eq_fintype_card]
            rfl
          rw [hcard]
          exact_mod_cast card_primeUnder_fiber_le_finrank K p
  · have hzero : dedekindVonMangoldt K n = 0 := by
      unfold dedekindVonMangoldt
      have hnot : ∀ v : HeightOneSpectrum (𝓞 K),
          ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n := fun v h => hex ⟨v, h⟩
      rw [tsum_congr (fun v => ite_eq_right_iff.mpr (fun h => absurd h (hnot v))), tsum_zero]
    rw [hzero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))

/-- Dirichlet convolution identity `(Λ_K ⍟ a_K) n = a_K(n) * log n`. -/
theorem convolution_dedekindVonMangoldt_idealCount (n : ℕ) :
    (LSeries.convolution (fun m => (dedekindVonMangoldt K m : ℂ)) (idealCount K)) n =
      LSeries.logMul (idealCount K) n := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp [LSeries.convolution_map_zero, LSeries.logMul]
  -- Both sides are real casts; prove the identity in `ℝ` via ideal prime factorization.
  have hreal :
      (∑ d ∈ n.divisorsAntidiagonal,
        dedekindVonMangoldt K d.1 *
          (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.2} : ℝ)) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n := by
    -- Express the RHS as `∑_{absNorm I = n} log (absNorm I)`.
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).fintype
    have hrhs : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n =
        ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, Real.log (Ideal.absNorm I.1) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun I _ => by rw [I.2]
    rw [hrhs]
    -- Expand `log (absNorm I)` as a sum over `(v, m)` with `1 ≤ m ≤ count v.asIdeal (nf I)`.
    have hI_expand : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        Real.log (Ideal.absNorm I) =
        ∑ P ∈ (normalizedFactors I).toFinset,
          ∑ _m ∈ Finset.Icc 1 (Multiset.count P (normalizedFactors I)),
            Real.log (Ideal.absNorm P) := by
      intro I hI0
      have hprod : (normalizedFactors I).prod = I := by
        rcases prod_normalizedFactors hI0 with ⟨u, hu⟩
        have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
        calc (normalizedFactors I).prod =
              (normalizedFactors I).prod * (u : Ideal (𝓞 K)) := by
              rw [hu1, ← Ideal.one_eq_top, mul_one]
          _ = I := hu
      have hnorm_prod : Ideal.absNorm I =
          ((normalizedFactors I).map Ideal.absNorm).prod := by
        conv_lhs => rw [← hprod]
        rw [map_multiset_prod]
      rw [hnorm_prod, Nat.cast_multiset_prod, Real.log_multiset_prod]
      · rw [Multiset.map_map, Multiset.map_map, Finset.sum_multiset_map_count]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
        rfl
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Multiset.mem_map.mp ha with ⟨P, hP, rfl⟩
        have hpr := prime_of_normalized_factor P hP
        exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hpr.ne_zero)
    -- Now match both sides by counting triples `(v, m, J)` with `N(v)^m * N(J) = n` (`m ≥ 1`).
    -- Let `T` be the finite set of pairs `(v, m)` with `1 ≤ m` and `N(v)^m ∣ n`.
    let finD : ∀ d ∈ n.divisorsAntidiagonal,
        Set.Finite {v : HeightOneSpectrum (𝓞 K) |
          ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = d.1} :=
      fun d _ => finite_heightOne_pow_eq K d.1
    -- For `(v, m)` with `m ≥ 1` and `N(v)^m ∣ n`, ideals `I` with `v^m ∣ I` biject with `J`.
    -- `v^m ∣ I` biject with ideals `J` of norm `n / N(v)^m` via `J ↦ v^m * J`.
    have hlhs :
        (∑ d ∈ n.divisorsAntidiagonal,
          dedekindVonMangoldt K d.1 *
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.2} : ℝ)) =
        ∑ d ∈ n.divisorsAntidiagonal,
          ∑ v ∈ (finite_heightOne_pow_eq K d.1).toFinset,
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
              Real.log (Ideal.absNorm v.asIdeal) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hfin := finite_heightOne_pow_eq K d.1
      have htsum : dedekindVonMangoldt K d.1 =
          ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
        unfold dedekindVonMangoldt
        rw [tsum_eq_sum (s := hfin.toFinset)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hmem : ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = d.1 :=
            hfin.mem_toFinset.mp hv
          simp only [hmem, ↓reduceIte]
        · intro v hv
          have hnot : ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = d.1 :=
            fun h => hv (hfin.mem_toFinset.mpr h)
          simp only [hnot, ↓reduceIte]
      rw [htsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [hlhs]
    -- Build the finite index set of all `(P, m, J)` with `N(P)^m * N(J) = n`.
    -- Actually, we can swap sums directly over the finite set `S_all` of height-one primes `v`
    -- dividing `n` (i.e. `∃ d ∈ n.divisors, ∃ m ≥ 1, N(v)^m = d`).
    let S_all : Finset (HeightOneSpectrum (𝓞 K)) :=
      n.divisorsAntidiagonal.biUnion fun d => (finite_heightOne_pow_eq K d.1).toFinset
    -- Re-index both sides as `∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n, ...`!
    have hside_lhs :
        (∑ d ∈ n.divisorsAntidiagonal,
          ∑ v ∈ (finite_heightOne_pow_eq K d.1).toFinset,
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
              Real.log (Ideal.absNorm v.asIdeal)) =
        ∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
          ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
      -- For fixed `(v, m)`, `#{I : N(I) = n | v^m ∣ I}` matches `#{J : N(J) = n / N(v)^m}`.
      have hcard_dvd : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ), 1 ≤ m →
          (∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
          if (Ideal.absNorm v.asIdeal) ^ m ∣ n then
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m} :
              ℝ) * Real.log (Ideal.absNorm v.asIdeal)
          else 0 := by
        intro v m _hm
        by_cases hdvd : (Ideal.absNorm v.asIdeal) ^ m ∣ n
        · simp only [hdvd, ↓reduceIte]
          let _ : Fintype {J : Ideal (𝓞 K) //
              Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m} :=
            (Ideal.finite_setOfPred_absNorm_eq _).fintype
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
          congr 1
          norm_cast
          symm
          refine Finset.card_bij
            (fun (J : {J : Ideal (𝓞 K) //
                Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m}) _ =>
              (⟨v.asIdeal ^ m * J.1, by
                rw [map_mul, map_pow, J.2, Nat.mul_div_cancel' hdvd]⟩ :
                {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
            ?_ ?_ ?_
          · intro J _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨J.1, rfl⟩
          · intro J₁ _ J₂ _ hEq
            have hmul : v.asIdeal ^ m * J₁.1 = v.asIdeal ^ m * J₂.1 :=
              congr_arg Subtype.val hEq
            exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m v.ne_bot) hmul)
          · intro I hI
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
            rcases hI with ⟨J, hJ⟩
            have hJnorm : Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m := by
              have hprod : (Ideal.absNorm v.asIdeal) ^ m * Ideal.absNorm J = n := by
                rw [← map_pow, ← map_mul, ← hJ, I.2]
              have hpos : 0 < (Ideal.absNorm v.asIdeal) ^ m :=
                pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)) m
              exact Nat.eq_div_of_mul_eq_right hpos.ne' hprod
            exact ⟨⟨J, hJnorm⟩, Finset.mem_univ _, Subtype.ext hJ.symm⟩
        · simp only [hdvd, ↓reduceIte]
          refine Finset.sum_eq_zero fun I _ => ?_
          have hnot : ¬(v.asIdeal ^ m ∣ I.1) := by
            rintro ⟨J, hJ⟩
            apply hdvd
            refine ⟨Ideal.absNorm J, ?_⟩
            rw [← I.2, hJ, map_mul, map_pow]
          simp [hnot]
      have hinner : ∀ v ∈ S_all,
          (∑ m ∈ Finset.Icc 1 n,
            ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
              if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
          ∑ d ∈ n.divisorsAntidiagonal,
            if v ∈ (finite_heightOne_pow_eq K d.1).toFinset then
              (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                Real.log (Ideal.absNorm v.asIdeal)
            else 0 := by
        intro v _hv
        have h1 : (∑ m ∈ Finset.Icc 1 n,
            ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
              if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
            ∑ m ∈ (Finset.Icc 1 n).filter (fun m => (Ideal.absNorm v.asIdeal) ^ m ∣ n),
              (Nat.card {J : Ideal (𝓞 K) //
                Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m} : ℝ) *
                Real.log (Ideal.absNorm v.asIdeal) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => hcard_dvd v m (Finset.mem_Icc.mp hm).1
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_nbij
          (fun m => ((Ideal.absNorm v.asIdeal) ^ m, n / (Ideal.absNorm v.asIdeal) ^ m))
          ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
            Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨⟨Nat.mul_div_cancel' hm.2, hn0⟩, ⟨m, hm.1.1, rfl⟩⟩
        · intro m₁ _ m₂ _ hEq
          have hpow : (Ideal.absNorm v.asIdeal) ^ m₁ = (Ideal.absNorm v.asIdeal) ^ m₂ :=
            congr_arg Prod.fst hEq
          exact Nat.pow_right_injective (one_lt_absNorm_of_heightOne K v) hpow
        · intro d hd
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisorsAntidiagonal,
            Set.Finite.mem_toFinset] at hd
          rcases hd with ⟨⟨hd_mul, _⟩, ⟨m, hm1, hm_eq⟩⟩
          have hv1 := one_lt_absNorm_of_heightOne K v
          have hmn : m ≤ n := by
            have h2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
            have h2v : 2 ^ m ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_left hv1 m
            have hdle : d.1 ≤ n := by
              have hd2 : 0 < d.2 :=
              Nat.pos_of_ne_zero (fun h0 => hn0 (by rw [← hd_mul, h0, mul_zero]))
              calc d.1 = d.1 * 1 := (mul_one _).symm
                _ ≤ d.1 * d.2 := Nat.mul_le_mul_left d.1 hd2
                _ = n := hd_mul
            omega
          have hdvd : (Ideal.absNorm v.asIdeal) ^ m ∣ n := ⟨d.2, by rw [hm_eq, hd_mul]⟩
          refine ⟨m, ?_, ?_⟩
          · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
            exact ⟨⟨hm1, hmn⟩, hdvd⟩
          · ext
            · exact hm_eq
            · dsimp only
              have hpos : 0 < d.1 := by rw [← hm_eq]; exact pow_pos (by omega) m
              rw [hm_eq]
              exact (Nat.eq_div_of_mul_eq_right hpos.ne' hd_mul).symm
        · intro m _
          rfl
      calc (∑ d ∈ n.divisorsAntidiagonal,
              ∑ v ∈ (finite_heightOne_pow_eq K d.1).toFinset,
                (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                  Real.log (Ideal.absNorm v.asIdeal))
          = ∑ d ∈ n.divisorsAntidiagonal,
              ∑ v ∈ S_all,
                if v ∈ (finite_heightOne_pow_eq K d.1).toFinset then
                  (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                    Real.log (Ideal.absNorm v.asIdeal)
                else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext v
            simp only [Finset.mem_filter, S_all, Finset.mem_biUnion]
            exact ⟨fun h => ⟨⟨d, hd, h⟩, h⟩, fun h => h.2⟩
        _ = ∑ v ∈ S_all, ∑ d ∈ n.divisorsAntidiagonal,
              if v ∈ (finite_heightOne_pow_eq K d.1).toFinset then
                (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                  Real.log (Ideal.absNorm v.asIdeal)
              else 0 := Finset.sum_comm
        _ = ∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
              ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
                if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
            refine Finset.sum_congr rfl fun v hv => (hinner v hv).symm
    rw [hside_lhs]
    -- Now swap sums to match the RHS `∑ I, log (absNorm I)`.
    have hswap :
        (∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
          ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
        ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          ∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
      calc _ = ∑ v ∈ S_all, ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
                ∑ m ∈ Finset.Icc 1 n,
                  if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hI0 : I.1 ≠ ⊥ := fun hbot => hn0 (I.2.symm.trans (by simp [hbot]))
    rw [hI_expand I.1 hI0]
    -- Equivalence between `v^m ∣ I` and `m ≤ count v.asIdeal (normalizedFactors I)`.
    have hdvd_iff_count : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
        v.asIdeal ^ m ∣ I.1 ↔ m ≤ Multiset.count v.asIdeal (normalizedFactors I.1) := by
      intro v m
      have hpr : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      have hnorm : normalize v.asIdeal = v.asIdeal := by simp
      constructor
      · rintro ⟨J, hJ⟩
        have hJ0 : J ≠ ⊥ := fun h0 => hI0 (by rw [hJ, h0, Ideal.mul_bot])
        rw [hJ, normalizedFactors_mul (pow_ne_zero m v.ne_bot) hJ0, Multiset.count_add,
          normalizedFactors_pow, normalizedFactors_irreducible hpr.irreducible, hnorm]
        simp
      · intro hle
        have hrep : Multiset.replicate m v.asIdeal ≤ normalizedFactors I.1 :=
          Multiset.le_iff_count.mpr fun P => by
            by_cases hPv : P = v.asIdeal
            · subst hPv; simpa using hle
            · simp [Multiset.count_replicate, hPv, eq_comm]
        obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hrep
        refine ⟨rest.prod, ?_⟩
        have hprod : (normalizedFactors I.1).prod = I.1 := by
          rcases prod_normalizedFactors hI0 with ⟨u, hu⟩
          have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
          calc (normalizedFactors I.1).prod =
                (normalizedFactors I.1).prod * (u : Ideal (𝓞 K)) := by
                rw [hu1, ← Ideal.one_eq_top, mul_one]
            _ = I.1 := hu
        rw [← hprod, hrest, Multiset.prod_add, Multiset.prod_replicate]
    have hcount_le_n : ∀ v : HeightOneSpectrum (𝓞 K),
        Multiset.count v.asIdeal (normalizedFactors I.1) ≤ n := by
      intro v
      set c := Multiset.count v.asIdeal (normalizedFactors I.1)
      have hdvd : v.asIdeal ^ c ∣ I.1 := (hdvd_iff_count v c).mpr le_rfl
      rcases hdvd with ⟨J, hJ⟩
      have hJ0 : J ≠ ⊥ := fun h0 => hI0 (by rw [hJ, h0, Ideal.mul_bot])
      have hJpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)
      have hprod : (Ideal.absNorm v.asIdeal) ^ c * Ideal.absNorm J = n := by
        rw [← map_pow, ← map_mul, ← hJ, I.2]
      have h2c : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      have hv1 := one_lt_absNorm_of_heightOne K v
      have h2v : 2 ^ c ≤ (Ideal.absNorm v.asIdeal) ^ c := Nat.pow_le_pow_left hv1 c
      have hcn : (Ideal.absNorm v.asIdeal) ^ c ≤ n := by
        calc (Ideal.absNorm v.asIdeal) ^ c = (Ideal.absNorm v.asIdeal) ^ c * 1 := (mul_one _).symm
          _ ≤ (Ideal.absNorm v.asIdeal) ^ c * Ideal.absNorm J := Nat.mul_le_mul_left _ hJpos
          _ = n := hprod
      omega
    -- Simplify inner sum over `m ∈ Icc 1 n` to `Icc 1 (count v.asIdeal (nf I))`.
    have hinner_m : ∀ v : HeightOneSpectrum (𝓞 K),
        (∑ m ∈ Finset.Icc 1 n,
          if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
        ∑ _m ∈ Finset.Icc 1 (Multiset.count v.asIdeal (normalizedFactors I.1)),
          Real.log (Ideal.absNorm v.asIdeal) := by
      intro v
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, hdvd_iff_count]
      have hc := hcount_le_n v
      omega
    simp_rw [hinner_m]
    -- Match `v ∈ S_all` with `P ∈ (normalizedFactors I).toFinset`.
    have hfilt : (∑ v ∈ S_all,
        ∑ _m ∈ Finset.Icc 1 (Multiset.count v.asIdeal (normalizedFactors I.1)),
          Real.log (Ideal.absNorm v.asIdeal)) =
        ∑ v ∈ S_all.filter (fun v => v.asIdeal ∈ (normalizedFactors I.1).toFinset),
          ∑ _m ∈ Finset.Icc 1 (Multiset.count v.asIdeal (normalizedFactors I.1)),
            Real.log (Ideal.absNorm v.asIdeal) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hmem : v.asIdeal ∈ (normalizedFactors I.1).toFinset
      · simp only [hmem, ↓reduceIte]
      · simp only [hmem, ↓reduceIte]
        have hnot : v.asIdeal ∉ normalizedFactors I.1 :=
          fun h => hmem (Multiset.mem_toFinset.mpr h)
        have hc0 : Multiset.count v.asIdeal (normalizedFactors I.1) = 0 :=
          Multiset.count_eq_zero.mpr hnot
        simp [hc0]
    rw [hfilt]
    refine Finset.sum_nbij (fun v => v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ hEq
      exact HeightOneSpectrum.ext hEq
    · intro P hP
      simp only [Finset.mem_coe, Multiset.mem_toFinset] at hP
      have hpr := prime_of_normalized_factor P hP
      let v : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
      have hdvdI : v.asIdeal ^ 1 ∣ I.1 := (hdvd_iff_count v 1).mpr
        (Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hP))
      rcases hdvdI with ⟨J, hJ⟩
      have hnorm : Ideal.absNorm v.asIdeal * Ideal.absNorm J = n := by
        simpa [pow_one, map_mul, I.2] using (congr_arg Ideal.absNorm hJ).symm
      have hvS : v ∈ S_all := by
        refine Finset.mem_biUnion.mpr ⟨(Ideal.absNorm v.asIdeal, Ideal.absNorm J),
          Nat.mem_divisorsAntidiagonal.mpr ⟨hnorm, hn0⟩, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨1, le_rfl, pow_one _⟩
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Multiset.mem_toFinset]
      exact ⟨hvS, hP⟩
    · intro v _
      rfl
  -- Convert `hreal` to `ℂ`.
  have h1 : (LSeries.convolution (fun m => (dedekindVonMangoldt K m : ℂ)) (idealCount K)) n =
      ∑ d ∈ n.divisorsAntidiagonal,
        (dedekindVonMangoldt K d.1 : ℂ) * idealCount K d.2 := by
    simp [LSeries.convolution_def]
  rw [h1, LSeries.logMul]
  simp only [idealCount, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congr_arg Complex.ofReal (hreal.trans (mul_comm _ _))

/-- Absolute convergence of `LSeries (fun n => (dedekindVonMangoldt K n : ℂ)) s` for `Re s > 1`. -/
theorem lSeriesSummable_dedekindVonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (dedekindVonMangoldt K n : ℂ)) s := by
  have hlog_summ : LSeriesSummable (LSeries.logMul (fun _ => (1 : ℂ))) s := by
    have habs : LSeries.abscissaOfAbsConv (fun _ => (1 : ℂ)) ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun z hz => ?_
      have hz1 : (1 : ℝ) < z := by exact_mod_cast hz
      rw [LSeriesSummable]
      have hreal : Summable (fun n : ℕ => (n : ℝ) ^ (-z)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-z)) hreal fun n => ?_
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (by linarith : (-z) ≠ 0)]
      · simp [LSeries.term_of_ne_zero hn,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Real.rpow_neg (Nat.cast_nonneg n)]
    have h1lt : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
    exact LSeriesSummable_logMul_of_lt_re (lt_of_le_of_lt habs h1lt)
  have hdom : Summable (fun n : ℕ =>
      (Module.finrank ℚ K : ℝ) * ‖LSeries.term (LSeries.logMul (fun _ => (1 : ℂ))) s n‖) :=
    hlog_summ.norm.mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hnorm_log : ‖Complex.log (n : ℂ)‖ = Real.log n := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
        Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
    simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (dedekindVonMangoldt_nonneg K n), hnorm_log]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (dedekindVonMangoldt_le K hn1) (norm_nonneg _)

/-- Exact logarithmic derivative identity on `Re s > 1`:
`logDeriv (NumberField.dedekindZeta K) s = -LSeries (dedekindVonMangoldt K ·) s`. -/
theorem logDeriv_dedekindZeta_eq_neg_LSeries {s : ℂ} (hs : 1 < s.re) :
    logDeriv (NumberField.dedekindZeta K) s =
      -LSeries (fun n => (dedekindVonMangoldt K n : ℂ)) s := by
  have hconv : LSeries (LSeries.convolution (fun n => (dedekindVonMangoldt K n : ℂ)) (idealCount K)) s =
      LSeries (fun n => (dedekindVonMangoldt K n : ℂ)) s * NumberField.dedekindZeta K s :=
    LSeries_convolution' (lSeriesSummable_dedekindVonMangoldt K hs)
      (lSeriesSummable_dedekindZeta K hs)
  have hlog : LSeries (LSeries.convolution (fun n => (dedekindVonMangoldt K n : ℂ)) (idealCount K)) s =
      LSeries (LSeries.logMul (idealCount K)) s :=
    LSeries_congr (s := s) fun {n} _ => convolution_dedekindVonMangoldt_idealCount K n
  have h1lt : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
  have hderiv : deriv (NumberField.dedekindZeta K) s =
      -LSeries (LSeries.logMul (idealCount K)) s :=
    LSeries_deriv (lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one K) h1lt)
  have hne : NumberField.dedekindZeta K s ≠ 0 := dedekindZeta_ne_zero_of_one_lt_re K hs
  rw [logDeriv_apply, hderiv, ← hlog, hconv, neg_div, mul_div_cancel_right₀ _ hne]

end IdealEuler

end

end ArtinLayerB
end

section
-- DedekindContinuation.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- 4.33.1 port: adapt spanSingleton, interval notation and one tactic budget. -/


/-!
# Analytic Continuation & Functional Equation of Dedekind Zeta (`ARTIN-B3` Part 2B)

Proves `exists_hasCompletedDedekindZeta (K : Type*) [Field K] [NumberField K] :
∃ Z ξ, HasCompletedDedekindZeta K Z ξ` unconditionally for every number field `K`:
1. Zero-Stirling entire reciprocal Gamma `(Complex.Gamma ·)⁻¹` (via Euler's reflection formula
   `Complex.Gamma_mul_Gamma_one_sub`) and entire `invSGammaFactor K` (resolving the `s = 0` pole
   directly without removable-singularity machinery), with explicit exponential strip bound
   `‖invSGammaFactor K s‖ ≤ C_K * exp (n * π * |s.im|)`.
2. Ideal-class & Dirichlet unit orbit decomposition of `I \ {0}` for each fractional ideal `I`.
3. `ENNReal` Tonelli (`∫⁻`) Mellin unfolding on real `σ > 1` using Mathlib's
   `CanonicalEmbedding.setLIntegral_expMapBasis_image`, `integral_fintype_prod_volume_eq_prod`,
   and `integral_rpow_mul_exp_neg_mul_rpow`.
4. Identity principle on `{1 < Re s}` and `ℂ`, yielding `ξ (1 - s) = ξ s` for entire `ξ` and
   `HasCompletedDedekindZeta K Z ξ` with `c = 1 < π / 2` (no Stirling's formula needed).
-/



open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units NumberField.Units.dirichletUnitTheorem Set
open scoped BigOperators Classical ENNReal nonZeroDivisors Topology

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Entire `(Complex.Gamma ·)⁻¹`, `invSGammaFactor K`, and Zero-Stirling Strip Bound -/

lemma inv_gamma_eq_sin_mul_gamma_one_sub {z : ℂ} (hz : z.re < 1) :
    (Complex.Gamma z)⁻¹ = Complex.sin (Real.pi * z) * Complex.Gamma (1 - z) / Real.pi := by
  by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
  · rcases hneg with ⟨m, rfl⟩
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]
    have hsin : Complex.sin (Real.pi * (-(m : ℂ))) = 0 := by
      rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
    rw [hsin, zero_mul, zero_div]
  · push Not at hneg
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
      intro h0
      rw [Complex.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hzk : z = (k : ℂ) := by
        have h1 : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (k : ℂ) := by
          rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk; exact hk
        exact mul_left_cancel₀ hpi h1
      have hre : (k : ℝ) < 1 := by
        have := congr_arg Complex.re hzk
        simp only [Complex.intCast_re] at this
        linarith
      have hk_le : k ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
        linarith
      exact hneg (-k).toNat (by
        rw [hzk]
        have : (k : ℤ) = -((-k).toNat : ℤ) := by omega
        exact_mod_cast this)
    have href := Complex.Gamma_mul_Gamma_one_sub z
    have hG_ne : Complex.Gamma z ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at href
      exact (div_ne_zero hpi hsin_ne) href.symm
    have hG1_ne : Complex.Gamma (1 - z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have href' : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) =
        Real.pi := by rw [href, div_mul_cancel₀ _ hsin_ne]
    field_simp [hpi, hsin_ne, hG_ne, hG1_ne]
    linear_combination href'.symm

theorem differentiable_inv_gamma : Differentiable ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
  intro z
  by_cases hpos : 0 < z.re
  · have hnp : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma z hnp).inv (Complex.Gamma_ne_zero_of_re_pos hpos)
  · have hz1 : z.re < 1 := by linarith
    have hev : (fun w : ℂ => (Complex.Gamma w)⁻¹) =ᶠ[𝓝 z]
        (fun w : ℂ => Complex.sin (Real.pi * w) * Complex.Gamma (1 - w) / Real.pi) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz1] with w hw
      exact inv_gamma_eq_sin_mul_gamma_one_sub hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hnp : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (1 - w)) z :=
      (Complex.differentiableAt_Gamma (1 - z) hnp).comp z
        (differentiableAt_const _ |>.sub differentiableAt_id)
    have hsin : DifferentiableAt ℂ (fun w : ℂ => Complex.sin (Real.pi * w)) z :=
      (Complex.differentiable_sin _).comp z (differentiableAt_const _ |>.mul differentiableAt_id)
    exact (hsin.mul hG1).div_const _

lemma norm_gamma_le_seven {w : ℂ} (hw1 : 1 ≤ w.re) (hw4 : w.re ≤ 4) :
    ‖Complex.Gamma w‖ ≤ 7 := by
  have hw0 : 0 < w.re := by linarith
  rw [Complex.Gamma_eq_integral hw0, Complex.GammaIntegral]
  have hint_dom : IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 + t ^ (3 : ℕ))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1)
    have h4 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((4 : ℝ) - 1)) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 4)
    refine (h1.add h4).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, sub_self, Real.rpow_zero,
      show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  have hle : ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (w - 1)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 + t ^ (3 : ℕ)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_norm : IntegrableOn (fun t : ℝ => ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (w - 1)‖)
        (Set.Ioi 0) := by
      refine (Real.GammaIntegral_convergent hw0).congr_fun (fun t ht => ?_) measurableSet_Ioi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    refine MeasureTheory.setIntegral_mono_on hint_norm hint_dom measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    by_cases ht1 : t ≤ 1
    · have h1 : t ^ (w.re - 1) ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
      linarith [pow_nonneg (show 0 ≤ t from le_of_lt ht) 3]
    · push Not at ht1
      have h2 : t ^ (w.re - 1) ≤ t ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      linarith
  have heval : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 + t ^ (3 : ℕ))) = 7 := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1)
    have h4 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((4 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 4)
    have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-t) * (1 + t ^ (3 : ℕ)))
        (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ ((4 : ℝ) - 1))
        (Set.Ioi 0) := by
      intro t ht
      simp only [sub_self, Real.rpow_zero,
        show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_add h1 h4]
    have hg1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 : ℝ) - 1)) = Real.Gamma 1 :=
      (Real.Gamma_eq_integral (by norm_num)).symm
    have hg4 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((4 : ℝ) - 1)) = Real.Gamma 4 :=
      (Real.Gamma_eq_integral (by norm_num)).symm
    rw [hg1, hg4, Real.Gamma_one, show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  exact hle.trans (le_of_eq heval)

lemma norm_inv_gamma_le_of_strip {z : ℂ} (hz1 : -1 ≤ z.re) (hz2 : z.re ≤ 2) (him : 1 ≤ |z.im|) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * |z.im|) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hz_im_ne : z.im ≠ 0 := fun h => by rw [h, abs_zero] at him; linarith
  have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h0
    rw [Complex.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hzk : z = (k : ℂ) :=
      mul_left_cancel₀ hpi (by rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk; exact hk)
    have := congr_arg Complex.im hzk
    simp only [Complex.intCast_im] at this
    exact hz_im_ne this
  have h1mz_ne : 1 - z ≠ 0 := fun h => hz_im_ne (by
    have := congr_arg Complex.im h; simp at this; linarith)
  have h2mz_ne : 2 - z ≠ 0 := fun h => hz_im_ne (by
    have := congr_arg Complex.im h; simp at this; linarith)
  have hG3 : Complex.Gamma (3 - z) = (2 - z) * ((1 - z) * Complex.Gamma (1 - z)) := by
    have h1 := Complex.Gamma_add_one (2 - z) h2mz_ne
    have h2 := Complex.Gamma_add_one (1 - z) h1mz_ne
    rw [show (2 - z) + 1 = 3 - z by ring] at h1
    rw [show (1 - z) + 1 = 2 - z by ring] at h2
    rw [h1, h2]
  have href := Complex.Gamma_mul_Gamma_one_sub z
  have hG_ne : Complex.Gamma z ≠ 0 := by
    intro h0; rw [h0, zero_mul] at href; exact (div_ne_zero hpi hsin_ne) href.symm
  have hinv_eq : (Complex.Gamma z)⁻¹ =
      Complex.sin (Real.pi * z) * Complex.Gamma (3 - z) / ((Real.pi : ℂ) * (2 - z) * (1 - z)) := by
    have href' : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) =
        Real.pi := by rw [href, div_mul_cancel₀ _ hsin_ne]
    field_simp [hpi, hsin_ne, hG_ne, h1mz_ne, h2mz_ne]
    rw [hG3]
    linear_combination href'.symm * ((2 - z) * (1 - z))
  rw [hinv_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hsin_le : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.sin, neg_mul]
    have h1 : ‖Complex.exp (Real.pi * z * I)‖ = Real.exp (-(Real.pi * z.im)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have h2 : ‖Complex.exp (-(Real.pi * z * I))‖ = Real.exp (Real.pi * z.im) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have htri : ‖(Complex.exp (-(Real.pi * z * I)) - Complex.exp (Real.pi * z * I)) * I / 2‖ ≤
        (Real.exp (Real.pi * z.im) + Real.exp (-(Real.pi * z.im))) / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact (norm_sub_le _ _).trans (by rw [h1, h2])
    have hle1 : Real.exp (Real.pi * z.im) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
    have hle2 : Real.exp (-(Real.pi * z.im)) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr
        (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
    exact htri.trans (by linarith)
  have hG3_le : ‖Complex.Gamma (3 - z)‖ ≤ 7 :=
    norm_gamma_le_seven (by simp; linarith) (by simp; linarith)
  have h1mz_ge : 1 ≤ ‖1 - z‖ := by
    have h1 : |(1 - z).im| ≤ ‖1 - z‖ := Complex.abs_im_le_norm (1 - z)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at h1
    linarith
  have h2mz_ge : 1 ≤ ‖2 - z‖ := by
    have h1 : |(2 - z).im| ≤ ‖2 - z‖ := Complex.abs_im_le_norm (2 - z)
    simp only [Complex.sub_im, Complex.im_ofNat, zero_sub, abs_neg] at h1
    linarith
  have hden_ge : Real.pi ≤ Real.pi * ‖2 - z‖ * ‖1 - z‖ := by
    have hprod : 1 ≤ ‖2 - z‖ * ‖1 - z‖ := by nlinarith
    nlinarith [Real.pi_pos]
  calc ‖Complex.sin (Real.pi * z)‖ * ‖Complex.Gamma (3 - z)‖ / (Real.pi * ‖2 - z‖ * ‖1 - z‖)
      ≤ (Real.exp (Real.pi * |z.im|) * 7) / Real.pi := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hsin_le hG3_le (norm_nonneg _) (Real.exp_nonneg _)) Real.pi_pos hden_ge
    _ = (7 / Real.pi) * Real.exp (Real.pi * |z.im|) := by ring

/-- Entire reciprocal of `s * gammaFactor K s`: resolves the pole of `gammaFactor K s` at `s = 0`
explicitly via `s * Γ(s/2) = 2 Γ(s/2 + 1)` (`r₁ > 0`) or `s * Γ(s) = Γ(s + 1)` (`r₂ > 0`). -/
def invSGammaFactor (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  if 0 < nrRealPlaces K then
    (2 : ℂ)⁻¹ * (archimedeanScale K : ℂ) ^ (-s) *
      (Complex.Gamma (s / 2 + 1))⁻¹ *
      (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K - 1) *
      (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K)
  else
    (archimedeanScale K : ℂ) ^ (-s) *
      (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K) *
      (Complex.Gamma (s + 1))⁻¹ *
      (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K - 1)

theorem differentiable_invSGammaFactor (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (invSGammaFactor K) := by
  have hA : (archimedeanScale K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (archimedeanScale_pos K).ne'
  have hcpow : Differentiable ℂ fun s : ℂ => (archimedeanScale K : ℂ) ^ (-s) := fun s =>
    (differentiableAt_id.neg.const_cpow (Or.inl hA))
  have hG1 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹ :=
    differentiable_inv_gamma.comp ((differentiable_id.div_const 2).add (differentiable_const 1))
  have hG2 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2))⁻¹ :=
    differentiable_inv_gamma.comp (differentiable_id.div_const 2)
  have hG3 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s + 1))⁻¹ :=
    differentiable_inv_gamma.comp (differentiable_id.add (differentiable_const 1))
  have hG4 : Differentiable ℂ fun s : ℂ => (Complex.Gamma s)⁻¹ := differentiable_inv_gamma
  unfold invSGammaFactor
  split_ifs
  · exact ((((differentiable_const _).mul hcpow).mul hG1).mul (hG2.pow _)).mul (hG4.pow _)
  · exact (((hcpow.mul (hG2.pow _)).mul hG3).mul (hG4.pow _))

theorem invSGammaFactor_mul_s_gammaFactor (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    invSGammaFactor K s * (s * gammaFactor K s) = 1 := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hA : (archimedeanScale K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (archimedeanScale_pos K).ne'
  have hA_mul : (archimedeanScale K : ℂ) ^ (-s) * (archimedeanScale K : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hA, neg_add_cancel, Complex.cpow_zero]
  have hs2_np : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h => by
    apply hs (2 * m)
    have := congr_arg (· * 2) h
    rw [div_mul_cancel₀ _ two_ne_zero] at this
    push_cast; linear_combination this
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hGs2_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs2_np
  unfold invSGammaFactor gammaFactor
  split_ifs with hr1
  · have hr1_eq : nrRealPlaces K - 1 + 1 = nrRealPlaces K := Nat.sub_add_cancel hr1
    have hGs2_add : Complex.Gamma (s / 2 + 1) = (s / 2) * Complex.Gamma (s / 2) :=
      Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)
    have hGs2_add_ne : Complex.Gamma (s / 2 + 1) ≠ 0 := by
      rw [hGs2_add]; exact mul_ne_zero (div_ne_zero hs0 two_ne_zero) hGs2_ne
    calc (2 : ℂ)⁻¹ * (archimedeanScale K : ℂ) ^ (-s) * (Complex.Gamma (s / 2 + 1))⁻¹ *
            (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K - 1) *
            (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K) *
            (s * ((archimedeanScale K : ℂ) ^ s * Complex.Gamma (s / 2) ^ nrRealPlaces K *
              Complex.Gamma s ^ nrComplexPlaces K))
        = ((archimedeanScale K : ℂ) ^ (-s) * (archimedeanScale K : ℂ) ^ s) *
            ((2 : ℂ)⁻¹ * s * Complex.Gamma (s / 2) * (Complex.Gamma (s / 2 + 1))⁻¹) *
            (((Complex.Gamma (s / 2))⁻¹ * Complex.Gamma (s / 2)) ^ (nrRealPlaces K - 1)) *
            (((Complex.Gamma s)⁻¹ * Complex.Gamma s) ^ nrComplexPlaces K) := by
          have hpow : Complex.Gamma (s / 2) ^ nrRealPlaces K =
              Complex.Gamma (s / 2) ^ (nrRealPlaces K - 1) * Complex.Gamma (s / 2) := by
            rw [← pow_succ, hr1_eq]
          rw [hpow, mul_pow, mul_pow]; ring
      _ = 1 * 1 * 1 * 1 := by
          rw [hA_mul, inv_mul_cancel₀ hGs2_ne, inv_mul_cancel₀ hGs_ne, one_pow, one_pow]
          congr 2
          rw [hGs2_add]
          field_simp [hGs2_ne, hs0]
      _ = 1 := by ring
  · have hr2 : 0 < nrComplexPlaces K := by
      have hsum := card_add_two_mul_card_eq_rank K
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hr1_zero : nrRealPlaces K = 0 := by omega
      omega
    have hr2_eq : nrComplexPlaces K - 1 + 1 = nrComplexPlaces K := Nat.sub_add_cancel hr2
    have hGs_add : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
    calc (archimedeanScale K : ℂ) ^ (-s) * (Complex.Gamma (s / 2))⁻¹ ^ nrRealPlaces K *
            (Complex.Gamma (s + 1))⁻¹ * (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K - 1) *
            (s * ((archimedeanScale K : ℂ) ^ s * Complex.Gamma (s / 2) ^ nrRealPlaces K *
              Complex.Gamma s ^ nrComplexPlaces K))
        = ((archimedeanScale K : ℂ) ^ (-s) * (archimedeanScale K : ℂ) ^ s) *
            (s * Complex.Gamma s * (Complex.Gamma (s + 1))⁻¹) *
            (((Complex.Gamma (s / 2))⁻¹ * Complex.Gamma (s / 2)) ^ nrRealPlaces K) *
            (((Complex.Gamma s)⁻¹ * Complex.Gamma s) ^ (nrComplexPlaces K - 1)) := by
          have hpow : Complex.Gamma s ^ nrComplexPlaces K =
              Complex.Gamma s ^ (nrComplexPlaces K - 1) * Complex.Gamma s := by
            rw [← pow_succ, hr2_eq]
          rw [hpow, mul_pow, mul_pow]; ring
      _ = 1 * 1 * 1 * 1 := by
          rw [hA_mul, inv_mul_cancel₀ hGs2_ne, inv_mul_cancel₀ hGs_ne, one_pow, one_pow,
            hGs_add, mul_inv_cancel₀ (mul_ne_zero hs0 hGs_ne)]
      _ = 1 := by ring

set_option maxHeartbeats 650000 in
theorem norm_invSGammaFactor_le_of_strip (K : Type*) [Field K] [NumberField K] :
    ∃ C > 0, ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ |s.im| →
      ‖invSGammaFactor K s‖ ≤ C * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|) := by
  set n := Module.finrank ℚ K
  set M_A : ℝ := max ((archimedeanScale K) ^ (1 / 2 : ℝ)) ((archimedeanScale K) ^ (-(3 / 2 : ℝ)))
  have hMA_pos : 0 < M_A := lt_max_of_lt_left (Real.rpow_pos_of_pos (archimedeanScale_pos K) _)
  set C : ℝ := M_A * (7 / Real.pi) ^ n + 1
  refine ⟨C, by positivity, fun s hs1 hs2 him => ?_⟩
  have hA_norm : ‖(archimedeanScale K : ℂ) ^ (-s)‖ ≤ M_A := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (archimedeanScale_pos K), Complex.neg_re]
    by_cases hA1 : 1 ≤ archimedeanScale K
    · exact (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)).trans (le_max_left _ _)
    · push Not at hA1
      exact (Real.rpow_le_rpow_of_exponent_ge (archimedeanScale_pos K) hA1.le (by linarith)).trans
        (le_max_right _ _)
  have hGs2 : ‖(Complex.Gamma (s / 2))⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2)) := by
    have hre : (s / 2).re = s.re / 2 := by simp
    have him2 : |(s / 2).im| = |s.im| / 2 := by simp [abs_div]
    rw [← him2]
    exact norm_inv_gamma_le_of_strip (by linarith) (by linarith) (by linarith)
  have hGs2_add : ‖(Complex.Gamma (s / 2 + 1))⁻¹‖ ≤
      (7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2)) := by
    have hre : (s / 2 + 1).re = s.re / 2 + 1 := by simp
    have him2 : |(s / 2 + 1).im| = |s.im| / 2 := by simp [abs_div]
    rw [← him2]
    exact norm_inv_gamma_le_of_strip (by linarith) (by linarith) (by linarith)
  have hGs : ‖(Complex.Gamma s)⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * |s.im|) :=
    norm_inv_gamma_le_of_strip (by linarith) (by linarith) (by linarith)
  have hGs_add : ‖(Complex.Gamma (s + 1))⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * |s.im|) := by
    have hre : (s + 1).re = s.re + 1 := by simp
    have him1 : |(s + 1).im| = |s.im| := by simp
    -- Note `(s + 1).re ≤ 5/2`: shift once via `Γ(s + 1) = s * Γ(s)` (`‖s‖ ≥ 2 ≥ 1`)!
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at him; linarith
    have hs_ge1 : 1 ≤ ‖s‖ := by linarith [Complex.abs_im_le_norm s]
    rw [Complex.Gamma_add_one s hs0, mul_inv, norm_mul, norm_inv]
    calc ‖s‖⁻¹ * ‖(Complex.Gamma s)⁻¹‖ ≤ 1 * ‖(Complex.Gamma s)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs_ge1) (norm_nonneg _)
      _ = ‖(Complex.Gamma s)⁻¹‖ := one_mul _
      _ ≤ (7 / Real.pi) * Real.exp (Real.pi * |s.im|) := hGs
  have h7pi : 0 ≤ 7 / Real.pi := by positivity
  have h7pi_ge1 : 1 ≤ 7 / Real.pi := by
    rw [one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]
  have hsum_r : nrRealPlaces K + 2 * nrComplexPlaces K = n := card_add_two_mul_card_eq_rank K
  have hpow_le : ∀ k : ℕ, k ≤ n → (7 / Real.pi) ^ k ≤ (7 / Real.pi) ^ n := fun k hk =>
    pow_le_pow_right₀ h7pi_ge1 hk
  have hexp_le : ∀ a : ℝ, a ≤ (n : ℝ) * Real.pi * |s.im| →
      Real.exp a ≤ Real.exp ((n : ℝ) * Real.pi * |s.im|) := fun _ ha => Real.exp_le_exp.mpr ha
  unfold invSGammaFactor
  split_ifs with hr1
  · have hr1_eq : nrRealPlaces K - 1 + 1 = nrRealPlaces K := Nat.sub_add_cancel hr1
    have hnorm : ‖(2 : ℂ)⁻¹ * (archimedeanScale K : ℂ) ^ (-s) *
          (Complex.Gamma (s / 2 + 1))⁻¹ * (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K - 1) *
          (Complex.Gamma s)⁻¹ ^ nrComplexPlaces K‖ ≤
        M_A * ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K *
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K := by
      simp only [norm_mul, norm_pow]
      rw [norm_inv, Complex.norm_ofNat]
      have h1 : (2 : ℝ)⁻¹ * ‖(archimedeanScale K : ℂ) ^ (-s)‖ ≤ M_A := by
        nlinarith [norm_nonneg ((archimedeanScale K : ℂ) ^ (-s))]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hGs2 (nrRealPlaces K - 1)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hGs (nrComplexPlaces K)
      have hpow_rhs : ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K =
          ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ (nrRealPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) := by
        rw [← pow_succ, hr1_eq]
      rw [hpow_rhs]
      have ha :
          ‖(Complex.Gamma (s / 2 + 1))⁻¹‖ * ‖(Complex.Gamma (s / 2))⁻¹‖ ^ (nrRealPlaces K - 1) ≤
          ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ (nrRealPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) := by
        rw [mul_comm]
        exact mul_le_mul h2 hGs2_add (norm_nonneg _) (by positivity)
      calc (2 : ℝ)⁻¹ * ‖(archimedeanScale K : ℂ) ^ (-s)‖ * ‖(Complex.Gamma (s / 2 + 1))⁻¹‖ *
              ‖(Complex.Gamma (s / 2))⁻¹‖ ^ (nrRealPlaces K - 1) *
              ‖(Complex.Gamma s)⁻¹‖ ^ nrComplexPlaces K
          = ((2 : ℝ)⁻¹ * ‖(archimedeanScale K : ℂ) ^ (-s)‖) *
              (‖(Complex.Gamma (s / 2 + 1))⁻¹‖ *
                ‖(Complex.Gamma (s / 2))⁻¹‖ ^ (nrRealPlaces K - 1)) *
              ‖(Complex.Gamma s)⁻¹‖ ^ nrComplexPlaces K := by ring
        _ ≤ M_A * (((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ (nrRealPlaces K - 1) *
              ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2)))) *
              ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K := by gcongr
    refine hnorm.trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hcombine : M_A * ((7 / Real.pi) ^ nrRealPlaces K *
          Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
          ((7 / Real.pi) ^ nrComplexPlaces K *
            Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) =
        M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) *
          Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) := by
      calc M_A * ((7 / Real.pi) ^ nrRealPlaces K *
              Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
            ((7 / Real.pi) ^ nrComplexPlaces K *
              Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|)))
          = M_A * ((7 / Real.pi) ^ nrRealPlaces K * (7 / Real.pi) ^ nrComplexPlaces K) *
              (Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2))) *
                Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) := by ring
        _ = _ := by rw [← pow_add, ← Real.exp_add]; congr 2; ring
    rw [hcombine]
    have hcoeff : M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) ≤ C := by
      have hle := hpow_le (nrRealPlaces K + nrComplexPlaces K) (by omega)
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hle hMA_pos.le]
    have hexp : Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) ≤
        Real.exp ((n : ℝ) * Real.pi * |s.im|) := by
      refine hexp_le _ ?_
      have hnR : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_r
      have hhalf : (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ) ≤ (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le) (abs_nonneg _)
    exact mul_le_mul hcoeff hexp (Real.exp_nonneg _) (by positivity)
  · have hr2 : 0 < nrComplexPlaces K := by
      have hpos : 0 < n := Module.finrank_pos; omega
    have hr2_eq : nrComplexPlaces K - 1 + 1 = nrComplexPlaces K := Nat.sub_add_cancel hr2
    have hnorm : ‖(archimedeanScale K : ℂ) ^ (-s) *
          (Complex.Gamma (s / 2))⁻¹ ^ nrRealPlaces K * (Complex.Gamma (s + 1))⁻¹ *
          (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K - 1)‖ ≤
        M_A * ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K *
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K := by
      simp only [norm_mul, norm_pow]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hGs2 (nrRealPlaces K)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hGs (nrComplexPlaces K - 1)
      have hpow_rhs : ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K =
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ (nrComplexPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) := by
        rw [← pow_succ, hr2_eq]
      rw [hpow_rhs]
      have hb : ‖(Complex.Gamma (s + 1))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ ^ (nrComplexPlaces K - 1) ≤
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ (nrComplexPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) := by
        rw [mul_comm]
        exact mul_le_mul h3 hGs_add (norm_nonneg _) (by positivity)
      calc ‖(archimedeanScale K : ℂ) ^ (-s)‖ * ‖(Complex.Gamma (s / 2))⁻¹‖ ^ nrRealPlaces K *
              ‖(Complex.Gamma (s + 1))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ ^ (nrComplexPlaces K - 1)
          = ‖(archimedeanScale K : ℂ) ^ (-s)‖ * ‖(Complex.Gamma (s / 2))⁻¹‖ ^ nrRealPlaces K *
              (‖(Complex.Gamma (s + 1))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ ^ (nrComplexPlaces K - 1)) := by
            ring
        _ ≤ M_A * ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K *
              (((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ (nrComplexPlaces K - 1) *
                ((7 / Real.pi) * Real.exp (Real.pi * |s.im|))) := by gcongr
    refine hnorm.trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hcombine : M_A * ((7 / Real.pi) ^ nrRealPlaces K *
          Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
          ((7 / Real.pi) ^ nrComplexPlaces K *
            Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) =
        M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) *
          Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) := by
      calc M_A * ((7 / Real.pi) ^ nrRealPlaces K *
              Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
            ((7 / Real.pi) ^ nrComplexPlaces K *
              Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|)))
          = M_A * ((7 / Real.pi) ^ nrRealPlaces K * (7 / Real.pi) ^ nrComplexPlaces K) *
              (Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2))) *
                Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) := by ring
        _ = _ := by rw [← pow_add, ← Real.exp_add]; congr 2; ring
    rw [hcombine]
    have hcoeff : M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) ≤ C := by
      have hle := hpow_le (nrRealPlaces K + nrComplexPlaces K) (by omega)
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hle hMA_pos.le]
    have hexp : Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) ≤
        Real.exp ((n : ℝ) * Real.pi * |s.im|) := by
      refine hexp_le _ ?_
      have hnR : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_r
      have hhalf : (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ) ≤ (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le) (abs_nonneg _)
    exact mul_le_mul hcoeff hexp (Real.exp_nonneg _) (by positivity)

/-! ### Part 2: Ideal-Class & Dirichlet Unit Orbit Decomposition of `I \ {0}` -/

/-- Nonzero integral ideals of `𝓞 K` in ideal class `c : ClassGroup (𝓞 K)`. -/
abbrev IdealInClass (K : Type*) [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) : Type _ :=
  {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk K (FractionalIdeal.mk0 K J) = c}

lemma absNorm_coeIdeal {K : Type*} [Field K] [NumberField K] (J : Ideal (𝓞 K)) :
    FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) = (Ideal.absNorm J : ℚ) := by
  rw [FractionalIdeal.absNorm_eq' (1 : (𝓞 K)⁰) J
    (by simp only [Submonoid.smul_def, OneMemClass.coe_one, one_smul]; rfl)]
  simp

/-- Dirichlet unit bijection `torsion K × ({w // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ`. -/
def dirichletUnitEquiv (K : Type*) [Field K] [NumberField K] :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective
    (fun p => (p.1 : (𝓞 K)ˣ) *
      ∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i) ^ p.2 i)
    ⟨fun ⟨ζ₁, f₁⟩ ⟨ζ₂, f₂⟩ h => by
      dsimp only at h
      have hprod : ∀ f : {w : InfinitePlace K // w ≠ w₀} → ℤ,
          (∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i) ^ f i) =
          ∏ j : Fin (rank K), fundSystem K j ^ f (equivFinRank j) := fun f =>
        Fintype.prod_equiv equivFinRank.symm
          (fun i => fundSystem K (equivFinRank.symm i) ^ f i)
          (fun j => fundSystem K j ^ f (equivFinRank j)) fun i => by simp
      rw [hprod f₁, hprod f₂] at h
      have hu := exist_unique_eq_mul_prod K ((ζ₁ : (𝓞 K)ˣ) *
        ∏ j : Fin (rank K), fundSystem K j ^ f₁ (equivFinRank j))
      have heq := hu.unique (y₁ := (ζ₁, fun j => f₁ (equivFinRank j)))
        (y₂ := (ζ₂, fun j => f₂ (equivFinRank j))) rfl h
      rcases Prod.mk.inj heq with ⟨hζ, hf⟩
      refine Prod.ext hζ ?_
      ext i
      have := congr_fun hf (equivFinRank.symm i)
      simpa using this,
    fun u => by
      obtain ⟨⟨ζ, f⟩, hu, _⟩ := exist_unique_eq_mul_prod K u
      refine ⟨⟨ζ, fun i => f (equivFinRank.symm i)⟩, ?_⟩
      dsimp only
      rw [Fintype.prod_equiv equivFinRank.symm
        (fun i => fundSystem K (equivFinRank.symm i) ^ f (equivFinRank.symm i))
        (fun j => fundSystem K j ^ f j) fun _ => rfl]
      exact hu.symm⟩

/-- Every nonzero ideal `J` in class `(ClassGroup.mk K I)⁻¹` admits a nonzero generator `x ∈ I`
with `spanSingleton (𝓞 K)⁰ x = J * I`. -/
lemma exists_gen_of_idealInClass {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    ∃ x : {x : I.1 // (x : K) ≠ 0},
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) = (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 := by
  have hcls : ClassGroup.mk K (FractionalIdeal.mk0 K J.1 * I) = 1 := by
    rw [map_mul, J.2, inv_mul_cancel]
  have hprinc := (FractionalIdeal.isPrincipal_iff _).mp (ClassGroup.mk_eq_one_iff.mp hcls)
  rcases hprinc with ⟨a, ha⟩
  have hJI : (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ a := by
    simpa [FractionalIdeal.mk0] using ha
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, FractionalIdeal.spanSingleton_zero] at hJI
    have hne : ((FractionalIdeal.mk0 K J.1 * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := Units.ne_zero _
    exact hne (by simpa [FractionalIdeal.mk0] using hJI)
  have ha_mem : a ∈ I.1 := by
    have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≤ I.1 := by
      rw [← hJI]
      calc (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 ≤ 1 * I.1 :=
            mul_le_mul_of_nonneg_right FractionalIdeal.coeIdeal_le_one (bot_le)
        _ = I.1 := one_mul _
    exact hle (FractionalIdeal.mem_spanSingleton_self _ a)
  exact ⟨⟨⟨a, ha_mem⟩, ha_ne⟩, hJI.symm⟩

/-- Chosen generator `idealClassRep I J ∈ I \ {0}` for each `J` in class `(ClassGroup.mk K I)⁻¹`. -/
def idealClassRep {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    {x : I.1 // (x : K) ≠ 0} :=
  (exists_gen_of_idealInClass I J).choose

lemma spanSingleton_idealClassRep {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) =
      (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 :=
  (exists_gen_of_idealInClass I J).choose_spec

lemma norm_idealClassRep {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    |(Algebra.norm ℚ ((idealClassRep I J : I.1) : K) : ℝ)| =
      (Ideal.absNorm J.1.1 : ℝ) * (FractionalIdeal.absNorm I.1 : ℝ) := by
  have h1 := congr_arg FractionalIdeal.absNorm (spanSingleton_idealClassRep I J)
  rw [FractionalIdeal.absNorm_span_singleton, map_mul, absNorm_coeIdeal] at h1
  exact_mod_cast h1

/-- Exact bijection `(𝓞 K)ˣ × IdealInClass K (ClassGroup.mk K I)⁻¹ ≃ {x : I.1 // (x : K) ≠ 0}`. -/
def unitIdealEquiv {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (𝓞 K)ˣ × IdealInClass K (ClassGroup.mk K I)⁻¹ ≃ {x : ↥I.1 // (x : K) ≠ 0} :=
  Equiv.ofBijective
    (fun p => ⟨⟨(p.1 : K) * ((idealClassRep I p.2 : I.1) : K), by
      have := (I.1 : Submodule (𝓞 K) K).smul_mem (p.1 : 𝓞 K) (idealClassRep I p.2).1.2
      simpa [Algebra.smul_def] using this⟩,
      mul_ne_zero ((RingOfIntegers.coe_ne_zero_iff).mpr (Units.ne_zero p.1))
        (idealClassRep I p.2).2⟩)
    ⟨fun p₁ p₂ h => by
      rcases p₁ with ⟨u₁, J₁⟩; rcases p₂ with ⟨u₂, J₂⟩
      have hK : (u₁ : K) * ((idealClassRep I J₁ : I.1) : K) =
          (u₂ : K) * ((idealClassRep I J₂ : I.1) : K) := congr_arg (fun z => (z.1 : K)) h
      have hspan_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J₁ : I.1) : K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J₂ : I.1) : K) := by
        have hsp : ∀ (u : (𝓞 K)ˣ) (x : K),
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : K) * x) =
              FractionalIdeal.spanSingleton (𝓞 K)⁰ x := fun u x => by
          rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
          have hu1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K) = 1 := by
            rw [← FractionalIdeal.coeIdeal_span_singleton (u : 𝓞 K),
              Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
          rw [hu1, one_mul]
        rw [← hsp u₁ _, hK, hsp u₂ _]
      rw [spanSingleton_idealClassRep I J₁, spanSingleton_idealClassRep I J₂] at hspan_eq
      have hJcoe : (J₁.1.1 : FractionalIdeal (𝓞 K)⁰ K) = (J₂.1.1 : FractionalIdeal (𝓞 K)⁰ K) := by
        have := congr_arg (· * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1) hspan_eq
        simpa [mul_assoc] using this
      have hJeq : J₁ = J₂ := Subtype.ext (Subtype.ext (FractionalIdeal.coeIdeal_injective hJcoe))
      subst hJeq
      have huK : (u₁ : K) = (u₂ : K) := mul_right_cancel₀ (idealClassRep I J₁).2 hK
      have huO : (u₁ : 𝓞 K) = (u₂ : 𝓞 K) := IsFractionRing.injective (𝓞 K) K huK
      exact Prod.ext (Units.ext huO) rfl,
    fun ⟨⟨x, hxI⟩, hx0⟩ => by
      have hle :
          FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 ≤ 1 := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≤ I.1 :=
          FractionalIdeal.spanSingleton_le_iff_mem.mpr hxI
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1
            ≤ I.1 * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 := mul_le_mul_of_nonneg_right h1 bot_le
          _ = 1 := Units.mul_inv I
      obtain ⟨J0, hJ0⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
      have hJ0_ne : J0 ≠ ⊥ := by
        intro hb
        rw [hb, FractionalIdeal.coeIdeal_bot] at hJ0
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x = 0 := by
          have := congr_arg (· * I.1) hJ0.symm
          simpa [mul_assoc] using this
        exact hx0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h1)
      let Jsub : (Ideal (𝓞 K))⁰ := ⟨J0, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0_ne⟩
      have hIinvI : (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 * I.1 = 1 := Units.inv_mul I
      have hJ_cls : ClassGroup.mk K (FractionalIdeal.mk0 K Jsub) = (ClassGroup.mk K I)⁻¹ := by
        have hmul_eq : FractionalIdeal.mk0 K Jsub * I =
            Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)
              (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0) := by
          ext1
          simp only [Units.val_mul, Units.val_mk0]
          change (J0 : FractionalIdeal (𝓞 K)⁰ K) * I.1 = _
          rw [hJ0, mul_assoc, hIinvI, mul_one]
        have h1 : ClassGroup.mk K (FractionalIdeal.mk0 K Jsub * I) = 1 := by
          rw [hmul_eq, ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
          exact ⟨x, rfl⟩
        rw [map_mul] at h1
        exact eq_inv_of_mul_eq_one_left h1
      let J : IdealInClass K (ClassGroup.mk K I)⁻¹ := ⟨Jsub, hJ_cls⟩
      have hsp_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ x =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) := by
        rw [spanSingleton_idealClassRep I J]
        change _ = (J0 : FractionalIdeal (𝓞 K)⁰ K) * I.1
        rw [hJ0, mul_assoc, hIinvI, mul_one]
      -- `x / idealClassRep I J` is a unit of `𝓞 K` since both span the same fractional ideal!
      set q : K := x / ((idealClassRep I J : I.1) : K)
      have hq_span : FractionalIdeal.spanSingleton (𝓞 K)⁰ q = 1 := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ q *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) =
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) := by
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton, div_mul_cancel₀ _ (idealClassRep I J).2, hsp_eq]
        have hne :=
          FractionalIdeal.spanSingleton_ne_zero_iff (S := (𝓞 K)⁰).mpr (idealClassRep I J).2
        let hu := Units.mk0 _ hne
        have hmul := congr_arg (· * (hu⁻¹).1) h1
        have hcancel : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) *
            (hu⁻¹).1 = 1 := Units.mul_inv hu
        rw [mul_assoc, hcancel, mul_one] at hmul
        exact hmul
      have hq_mem : q ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← hq_span]; exact FractionalIdeal.mem_spanSingleton_self _ q
      have hqinv_mem : q⁻¹ ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ q⁻¹ = 1 := by
          have := congr_arg (· * FractionalIdeal.spanSingleton (𝓞 K)⁰ q⁻¹) hq_span
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ (div_ne_zero hx0 (idealClassRep I J).2),
            FractionalIdeal.spanSingleton_one, one_mul] at this
          exact this.symm
        rw [← h1]; exact FractionalIdeal.mem_spanSingleton_self _ q⁻¹
      obtain ⟨aO, haO⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hq_mem
      obtain ⟨bO, hbO⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hqinv_mem
      have hab : aO * bO = 1 := IsFractionRing.injective (𝓞 K) K (by
        rw [map_mul, map_one, haO, hbO, mul_inv_cancel₀ (div_ne_zero hx0 (idealClassRep I J).2)])
      let u : (𝓞 K)ˣ := ⟨aO, bO, hab, by rw [mul_comm, hab]⟩
      refine ⟨⟨u, J⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (algebraMap (𝓞 K) K aO) * ((idealClassRep I J : I.1) : K) = x
      rw [haO, div_mul_cancel₀ _ (idealClassRep I J).2]⟩

/-! ### Part 3: `ENNReal` Tonelli Mellin Unfolding on Real `σ > 1` -/

/-- Exact positive constant `C_J = torsionOrder K / (2^{r₁} * regulator K)` relating
`(heckeWeakFEPair K).Λ` to `gammaFactor K * dedekindZeta K`. -/
def constJ (K : Type*) [Field K] [NumberField K] : ℝ :=
  (torsionOrder K : ℝ) / ((2 : ℝ) ^ nrRealPlaces K * regulator K)

lemma constJ_pos (K : Type*) [Field K] [NumberField K] : 0 < constJ K := by
  have hw : 0 < torsionOrder K := torsionOrder_pos K
  have hR : 0 < regulator K := regulator_pos K
  unfold constJ; positivity

lemma expMapBasis_image_univ (K : Type*) [Field K] [NumberField K] :
    (expMapBasis : realSpace K → realSpace K) '' Set.univ =
      Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩ w _
    exact expMapBasis_pos x w
  · intro hy
    have hy' : y ∈ expMap.target := by rwa [expMap_target]
    refine ⟨(completeBasis K).equivFun (expMap.symm y), Set.mem_univ _, ?_⟩
    rw [expMapBasis_apply, Basis.equivFun_symm_apply]
    have hinv : (completeBasis K).equivFun.symm ((completeBasis K).equivFun (expMap.symm y)) =
        expMap.symm y := (completeBasis K).equivFun.symm_apply_apply _
    rw [← Basis.equivFun_symm_apply, hinv, expMap.right_inv hy']

/-- Exact `ENNReal` integral of the product Gaussian over `y ∈ (0, ∞)^{InfinitePlace K}`. -/
lemma lintegral_product_gaussian {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ y in Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) * σ - 1)) *
        Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2))) =
    ENNReal.ofReal ((2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
      ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) *
      |(Algebra.norm ℚ x : ℝ)| ^ (-σ) *
      (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) := by
  let g : InfinitePlace K → ℝ → ℝ := fun w t =>
    (Set.Ioi (0 : ℝ)).indicator
      (fun t => t ^ ((w.mult : ℝ) * σ - 1) *
        Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * t ^ (2 : ℝ))) t
  have hg_nn : ∀ w t, 0 ≤ g w t := fun w t => by
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [g, Set.indicator_of_mem ht]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
    · simp [g, Set.indicator_of_notMem ht]
  have hg_eval : ∀ w : InfinitePlace K,
      ∫ t : ℝ, g w t =
        (Real.pi * (w.mult : ℝ) * (w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) *
          (1 / 2) * Real.Gamma ((w.mult : ℝ) * σ / 2) := by
    intro w
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    have hq : (-1 : ℝ) < (w.mult : ℝ) * σ - 1 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      nlinarith
    have hb : 0 < Real.pi * (w.mult : ℝ) * (w x) ^ 2 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      have hwx : 0 < w x := pos_iff.mpr hx
      positivity
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (w.mult : ℝ) * σ - 1)
      (b := Real.pi * (w.mult : ℝ) * (w x) ^ 2) zero_lt_two hq hb
    simpa [sub_add_cancel] using h
  have hg_int : ∀ w : InfinitePlace K, Integrable (g w) volume := by
    intro w
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hq : (-1 : ℝ) < (w.mult : ℝ) * σ - 1 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      nlinarith
    have hb : 0 < Real.pi * (w.mult : ℝ) * (w x) ^ 2 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      have hwx : 0 < w x := pos_iff.mpr hx
      positivity
    have hcont : ContinuousOn (fun t : ℝ => t ^ ((w.mult : ℝ) * σ - 1) *
        Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * t ^ (2 : ℝ))) (Set.Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => Or.inl (Set.mem_Ioi.mp ht).ne')).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            (fun t ht => Or.inl ht.ne'))))
    have hne : (∫ t in Set.Ioi (0 : ℝ), t ^ ((w.mult : ℝ) * σ - 1) *
        Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * t ^ (2 : ℝ))) ≠ 0 := by
      have hev := hg_eval w
      rw [MeasureTheory.integral_indicator measurableSet_Ioi] at hev
      rw [hev]
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hb _).ne' (by norm_num))
        (Real.Gamma_pos_of_pos (by positivity)).ne'
    by_contra hni; exact hne (MeasureTheory.integral_undef hni)
  have hprod_int : Integrable (fun y : InfinitePlace K → ℝ => ∏ w, g w (y w)) volume :=
    Integrable.fintype_prod_dep hg_int
  have hprod_eq := MeasureTheory.integral_fintype_prod_volume_eq_prod g
  have hprod_nn : ∀ y : InfinitePlace K → ℝ, 0 ≤ ∏ w, g w (y w) :=
    fun y => Finset.prod_nonneg fun w _ => hg_nn w (y w)
  have hlhs_eq : (∫⁻ y in Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) * σ - 1)) *
          Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2))) =
      ∫⁻ y : InfinitePlace K → ℝ, ENNReal.ofReal (∏ w, g w (y w)) := by
    rw [← MeasureTheory.lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      congr 1
      have hexp :
          Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2) =
          ∏ w : InfinitePlace K,
            Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * (y w) ^ (2 : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hexp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      simp [g, Set.indicator_of_mem (hy w (Set.mem_univ w))]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (∏ w, g w (y w)) = 0 := by
        simp only [Set.mem_univ_pi, not_forall] at hy
        rcases hy with ⟨w, hw⟩
        exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [g, Set.indicator_of_notMem hw])
      rw [h0, ENNReal.ofReal_zero]
  rw [hlhs_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall hprod_nn), hprod_eq]
  congr 1
  simp_rw [hg_eval]
  -- Simplify the finite product over `w : InfinitePlace K`.
  have h1 : (∏ w : InfinitePlace K,
      (Real.pi * (w.mult : ℝ) * (w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) *
        (1 / 2) * Real.Gamma ((w.mult : ℝ) * σ / 2)) =
      (∏ w : InfinitePlace K, (1 / 2 : ℝ)) *
      (∏ w : InfinitePlace K, Real.pi ^ (-((w.mult : ℝ) * σ) / 2)) *
      (∏ w : InfinitePlace K, (w.mult : ℝ) ^ (-((w.mult : ℝ) * σ) / 2)) *
      (∏ w : InfinitePlace K, ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2)) *
      (∏ w : InfinitePlace K, Real.Gamma ((w.mult : ℝ) * σ / 2)) := by
    simp_rw [Finset.prod_mul_distrib]
    have hsplit : ∀ w : InfinitePlace K,
        (Real.pi * (w.mult : ℝ) * (w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) =
        Real.pi ^ (-((w.mult : ℝ) * σ) / 2) * (w.mult : ℝ) ^ (-((w.mult : ℝ) * σ) / 2) *
          ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) := fun w => by
      have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
      rw [Real.mul_rpow (mul_nonneg Real.pi_pos.le hm) (sq_nonneg _),
        Real.mul_rpow Real.pi_pos.le hm]
    simp_rw [hsplit, Finset.prod_mul_distrib]; ring
  rw [h1]
  have hp_half : (∏ _w : InfinitePlace K, (1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, one_div, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    have hcard : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K := by
      have h := NumberField.InfinitePlace.sum_eq_sum_add_sum (K := K) (fun _ => (1 : ℕ))
      simpa [nrRealPlaces, nrComplexPlaces] using h
    exact_mod_cast hcard
  have hp_pi : (∏ w : InfinitePlace K, Real.pi ^ (-((w.mult : ℝ) * σ) / 2)) =
      ((Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) := by
    rw [← Real.rpow_sum_of_pos Real.pi_pos]
    have hsum : (∑ w : InfinitePlace K, -((w.mult : ℝ) * σ) / 2) =
        -(Module.finrank ℚ K : ℝ) * σ / 2 := by
      have hm : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast sum_mult_eq (K := K)
      rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul, hm]; ring
    rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hp_mult : (∏ w : InfinitePlace K, (w.mult : ℝ) ^ (-((w.mult : ℝ) * σ) / 2)) =
      ((2 : ℝ) ^ nrComplexPlaces K) ^ (-σ) := by
    rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
    have hreal : (∏ w : {w : InfinitePlace K // IsReal w},
        (w.1.mult : ℝ) ^ (-((w.1.mult : ℝ) * σ) / 2)) = 1 :=
      Finset.prod_eq_one fun w _ => by rw [mult_isReal w]; simp
    have hcomp : (∏ w : {w : InfinitePlace K // IsComplex w},
        (w.1.mult : ℝ) ^ (-((w.1.mult : ℝ) * σ) / 2)) = ((2 : ℝ) ^ nrComplexPlaces K) ^ (-σ) := by
      have hterm : ∀ w : {w : InfinitePlace K // IsComplex w},
          (w.1.mult : ℝ) ^ (-((w.1.mult : ℝ) * σ) / 2) = (2 : ℝ) ^ (-σ) := fun w => by
        rw [mult_isComplex w]; congr 1; push_cast; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-σ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hreal, one_mul, hcomp]
  have hp_norm : (∏ w : InfinitePlace K, ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2)) =
      |(Algebra.norm ℚ x : ℝ)| ^ (-σ) := by
    have hterm : ∀ w : InfinitePlace K,
        ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) = ((w x) ^ w.mult) ^ (-σ) := fun w => by
      have hw_nn : 0 ≤ w x := apply_nonneg w x
      rw [← Real.rpow_natCast (w x) 2, ← Real.rpow_mul hw_nn,
        ← Real.rpow_natCast (w x) w.mult, ← Real.rpow_mul hw_nn]
      congr 1; push_cast; ring
    simp_rw [hterm, Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (apply_nonneg w x) _)]
    rw [NumberField.InfinitePlace.prod_eq_abs_norm]
    norm_cast
  have hp_gamma : (∏ w : InfinitePlace K, Real.Gamma ((w.mult : ℝ) * σ / 2)) =
      (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K := by
    rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
    congr 1
    · have ht : ∀ w : {w : InfinitePlace K // IsReal w},
          Real.Gamma ((w.1.mult : ℝ) * σ / 2) = Real.Gamma (σ / 2) := fun w => by
        rw [mult_isReal w]; simp
      simp_rw [ht, Finset.prod_const, Finset.card_univ]
    · have ht : ∀ w : {w : InfinitePlace K // IsComplex w},
          Real.Gamma ((w.1.mult : ℝ) * σ / 2) = Real.Gamma σ := fun w => by
        rw [mult_isComplex w]; congr 1; push_cast; ring
      simp_rw [ht, Finset.prod_const, Finset.card_univ]
  rw [hp_half, hp_pi, hp_mult, hp_norm, hp_gamma,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- Pullback of the product Gaussian along `expMapBasis` on `realSpace K`. -/
lemma lintegral_expMapBasis_gaussian {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ z : realSpace K,
      ENNReal.ofReal (Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) *
        Real.exp (-Real.pi *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 * (w x) ^ 2))) =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / ((Module.finrank ℚ K : ℝ) * regulator K) *
      (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
      ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) *
      |(Algebra.norm ℚ x : ℝ)| ^ (-σ) *
      (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) := by
  let f : (InfinitePlace K → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) * σ - 1)) *
      Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2))
  have hf_meas : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · refine Finset.measurable_prod _ fun w _ => ?_
      exact (measurable_pi_apply w).pow_const _
    · refine Real.measurable_exp.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum _ fun w _ => ?_
      exact (measurable_const.mul ((measurable_pi_apply w).pow_const 2)).mul measurable_const
  have hchg := setLIntegral_expMapBasis_image (K := K) (s := Set.univ) MeasurableSet.univ hf_meas
  rw [expMapBasis_image_univ K, Measure.restrict_univ] at hchg
  -- Identify the integrand on the RHS of `setLIntegral_expMapBasis_image`!
  have hint_eq : (∫⁻ z : realSpace K,
        ENNReal.ofReal (Real.exp (z w₀ * Module.finrank ℚ K)) *
          (∏ i : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis z i.1))⁻¹ *
          f (expMapBasis z)) =
      ∫⁻ z : realSpace K,
        ENNReal.ofReal (Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 * (w x) ^ 2)) := by
    refine lintegral_congr fun z => ?_
    have hy_pos : ∀ w : InfinitePlace K, 0 < expMapBasis z w := expMapBasis_pos z
    have hprod_y : Real.exp (z w₀ * Module.finrank ℚ K) *
        (∏ i : {w : InfinitePlace K // IsComplex w}, expMapBasis z i.1)⁻¹ =
        ∏ w : InfinitePlace K, expMapBasis z w := by
      have hp := prod_expMapBasis_pow z
      rw [← Real.exp_nat_mul, mul_comm (Module.finrank ℚ K : ℝ) (z w₀)] at hp
      rw [← hp,
        NumberField.InfinitePlace.prod_eq_prod_mul_prod (fun w => (expMapBasis z w) ^ w.mult),
        NumberField.InfinitePlace.prod_eq_prod_mul_prod (fun w => expMapBasis z w)]
      have hreal : (∏ w : {w : InfinitePlace K // IsReal w}, (expMapBasis z w.1) ^ w.1.mult) =
          ∏ w : {w : InfinitePlace K // IsReal w}, expMapBasis z w.1 :=
        Finset.prod_congr rfl fun w _ => by rw [mult_isReal w, pow_one]
      have hcomp : (∏ w : {w : InfinitePlace K // IsComplex w}, (expMapBasis z w.1) ^ w.1.mult) =
          (∏ w : {w : InfinitePlace K // IsComplex w}, expMapBasis z w.1) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun w _ => by rw [mult_isComplex w]
      rw [hreal, hcomp, sq, mul_assoc, mul_assoc,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun w _ => (hy_pos w.1).ne'), mul_one]
    have hpow_combine : (∏ w : InfinitePlace K, expMapBasis z w) *
        (∏ w : InfinitePlace K, (expMapBasis z w) ^ ((w.mult : ℝ) * σ - 1)) =
        Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ w : InfinitePlace K,
          expMapBasis z w * (expMapBasis z w) ^ ((w.mult : ℝ) * σ - 1) =
            ((expMapBasis z w) ^ w.mult) ^ σ := fun w => by
        rw [← Real.rpow_one_add' (hy_pos w).le (by
          have : 0 < (w.mult : ℝ) * σ := mul_pos (by exact_mod_cast mult_pos (w := w)) hσ
          linarith), show 1 + ((w.mult : ℝ) * σ - 1) = (w.mult : ℝ) * σ by ring,
          ← Real.rpow_natCast (expMapBasis z w) w.mult, ← Real.rpow_mul (hy_pos w).le]
      simp_rw [hterm, Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (hy_pos w).le _),
        prod_expMapBasis_pow, ← Real.exp_nat_mul, ← Real.exp_mul]
      congr 1; ring
    have hcomp_prod_pos : 0 < ∏ i : {w : InfinitePlace K // IsComplex w}, expMapBasis z i.1 :=
      Finset.prod_pos fun i _ => hy_pos i.1
    have hprod_ofReal : (∏ i : {w : InfinitePlace K // IsComplex w},
        ENNReal.ofReal (expMapBasis z i.1))⁻¹ =
        ENNReal.ofReal (∏ i : {w : InfinitePlace K // IsComplex w}, expMapBasis z i.1)⁻¹ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hy_pos i.1).le),
        ENNReal.ofReal_inv_of_pos hcomp_prod_pos]
    dsimp only [f]
    rw [hprod_ofReal, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hcomp_prod_pos.le)),
      hprod_y, ← mul_assoc, hpow_combine]
  rw [hint_eq, lintegral_product_gaussian hx hσ] at hchg
  -- Cancel the constant factor `(2⁻¹)^r₂ * R_K * n` on the RHS of `hchg`.
  set cK : ℝ := (2 : ℝ)⁻¹ ^ nrComplexPlaces K * regulator K * (Module.finrank ℚ K : ℝ)
  have hcK_pos : 0 < cK := by
    have hR := regulator_pos K
    have hn : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    unfold cK; positivity
  have hcK_enn : (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ENNReal.ofReal (regulator K) *
      (Module.finrank ℚ K : ℝ≥0∞) = ENNReal.ofReal cK := by
    have hR := regulator_pos K
    dsimp only [cK]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [hcK_enn] at hchg
  have hcK_ne0 : ENNReal.ofReal cK ≠ 0 := (ENNReal.ofReal_pos.mpr hcK_pos).ne'
  have hcK_neT : ENNReal.ofReal cK ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsol : (∫⁻ z : realSpace K,
        ENNReal.ofReal (Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 * (w x) ^ 2))) =
      (ENNReal.ofReal cK)⁻¹ *
        ENNReal.ofReal ((2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
          ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) *
          |(Algebra.norm ℚ x : ℝ)| ^ (-σ) *
          (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) := by
    rw [hchg, ← mul_assoc, ENNReal.inv_mul_cancel hcK_ne0 hcK_neT, one_mul]
  rw [hsol, ← ENNReal.ofReal_inv_of_pos hcK_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcK_pos.le)]
  congr 1
  dsimp only [cK]
  rw [inv_pow]
  field_simp [(regulator_pos K).ne', (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))).ne']

/-- Folding `ℝ × ({w // w ≠ w₀} → ℝ)` into `realSpace K` preserves Lebesgue measure. -/
lemma lintegral_realSpace_eq_prod (K : Type*) [Field K] [NumberField K]
    (F : realSpace K → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : realSpace K, F z) =
      ∫⁻ v : ℝ, ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ, F (unitCoord v u) := by
  let e : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ≃ᵐ realSpace K :=
    { toFun := fun p => unitCoord p.1 p.2
      invFun := fun z => (z w₀, fun w => z w.1)
      left_inv := fun ⟨v, u⟩ =>
        Prod.ext (by simp [unitCoord]) (funext fun w => by simp [unitCoord, w.2])
      right_inv := fun z => by
        ext w; by_cases h : w = w₀ <;> simp [unitCoord, h]
      measurable_toFun := measurable_pi_iff.mpr fun w => by
        by_cases h : w = w₀
        · simp [unitCoord, h]; exact measurable_fst
        · simp [unitCoord, h]
          exact (measurable_pi_apply (⟨w, h⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
            measurable_snd
      measurable_invFun := (measurable_pi_apply w₀).prodMk
        (measurable_pi_iff.mpr fun w => measurable_pi_apply w.1) }
  have hmp : MeasurePreserving e (volume.prod volume) volume := by
    -- Express `e` via `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` on `w = w₀`!
    have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : InfinitePlace K => (volume : Measure ℝ)) (fun w => w = w₀)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piUnique (fun _ : {w : InfinitePlace K // w = w₀} => ℝ))
        (Measure.pi fun _ => (volume : Measure ℝ)) volume := by
      let eq1 : ({w : InfinitePlace K // w = w₀} → ℝ) ≃ᵐ ℝ :=
        MeasurableEquiv.piUnique (fun _ => ℝ)
      have hvol : Measure.map eq1 (Measure.pi fun _ => (volume : Measure ℝ)) = volume := by
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply eq1.measurable hs]
        have hpre : eq1 ⁻¹' s = Set.univ.pi (fun _ : {w : InfinitePlace K // w = w₀} => s) := by
          ext f
          simp only [eq1, Set.mem_preimage, MeasurableEquiv.piUnique_apply, Set.mem_univ_pi]
          exact ⟨fun hf ⟨a, ha⟩ => by subst ha; exact hf, fun h => h default⟩
        rw [hpre, Measure.pi_pi]
        simp
      exact ⟨eq1.measurable, hvol⟩
    have hprod : MeasurePreserving
        (Prod.map (⇑(MeasurableEquiv.piUnique
          (fun _ : {w : InfinitePlace K // w = w₀} => ℝ)).symm) id)
        ((volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
        ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => (volume : Measure ℝ))) :=
      h2.symm.prod (MeasurePreserving.id _)
    have hpi_eq :
        (@Measure.pi {w : InfinitePlace K // w = w₀} (fun _ => ℝ) (Fintype.subtypeEq w₀) _
          fun _ => (volume : Measure ℝ)) =
        (@Measure.pi {w : InfinitePlace K // w = w₀} (fun _ => ℝ) (Subtype.fintype _) _
          fun _ => (volume : Measure ℝ)) := by
      congr 1; exact Subsingleton.elim _ _
    rw [hpi_eq] at hprod
    have hcomp := h1.symm.comp hprod
    have hfun : (⇑((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K => ℝ)
          (fun w => w = w₀)).symm) ∘
        Prod.map (⇑(MeasurableEquiv.piUnique (fun _ : {w : InfinitePlace K // w = w₀} => ℝ)).symm)
          id) = (e : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) → realSpace K) := by
      ext ⟨v, u⟩ w
      by_cases h : w = w₀
      · subst h; simp [e, unitCoord]
      · simp [e, unitCoord, h]
    rw [← hfun]; exact hcomp
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  exact MeasureTheory.lintegral_prod (fun p => F (e p)) (hF.comp e.measurable).aemeasurable

/-- Tiling `{w // w ≠ w₀} → ℝ` by integer translates of `unitCube K`. -/
lemma lintegral_tile_unitCube (K : Type*) [Field K] [NumberField K]
    (G : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → ℝ≥0∞) (_hG : Measurable G) :
    (∑' k : {w : InfinitePlace K // w ≠ w₀} → ℤ,
      ∫⁻ u in unitCube K, G (fun i => u i + (k i : ℝ))) =
      ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ, G u := by
  let S : ({w : InfinitePlace K // w ≠ w₀} → ℤ) → Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
    fun k => Set.univ.pi fun i => Set.Ioo (k i : ℝ) ((k i : ℝ) + 1)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu1 hu2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1 := hu1 i (Set.mem_univ i)
    have h2 := hu2 i (Set.mem_univ i)
    have hk12 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := h1.1.trans h2.2
    have hk21 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := h2.1.trans h1.2
    have : k₁ i < k₂ i + 1 := by exact_mod_cast hk12
    have : k₂ i < k₁ i + 1 := by exact_mod_cast hk21
    exact hi (by omega)
  have hshift : ∀ k, (∫⁻ u in unitCube K, G (fun i => u i + (k i : ℝ))) =
      ∫⁻ u in S k, G u := by
    intro k
    let τ : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
      fun u i => u i + (k i : ℝ)
    have hmp : MeasurePreserving τ volume volume :=
      MeasureTheory.measurePreserving_pi _ _ fun i =>
        MeasureTheory.measurePreserving_add_right volume (k i : ℝ)
    have hemb : MeasurableEmbedding τ :=
      (Homeomorph.addRight (fun i => (k i : ℝ))).toMeasurableEquiv.measurableEmbedding
    have hpre : τ ⁻¹' S k = unitCube K := by
      ext u; simp only [Set.mem_preimage, S, unitCube, Set.mem_univ_pi, Set.mem_Ioo, τ]
      refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb hemb G]
  simp_rw [hshift, ← MeasureTheory.lintegral_iUnion hS_meas hS_disj]
  have hcompl_zero : volume (⋃ k, S k)ᶜ = 0 := by
    have hsub : (⋃ k, S k)ᶜ ⊆
        ⋃ (i : {w : InfinitePlace K // w ≠ w₀}), ⋃ (m : ℤ), {u | u i = (m : ℝ)} := by
      intro u hu
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hu
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
      refine hu (fun i => ⌊u i⌋) fun i _ => ?_
      refine ⟨lt_of_le_of_ne (Int.floor_le (u i)) (fun h => hnot i ⌊u i⌋ h.symm),
        Int.lt_floor_add_one (u i)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun m => ?_)
    have hpi : {u : {w : InfinitePlace K // w ≠ w₀} → ℝ | u i = (m : ℝ)} =
        Set.univ.pi (fun j => if j = i then {(m : ℝ)} else Set.univ) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h j; split_ifs with hj
        · subst hj; exact h
        · trivial
      · intro h; simpa using h i
    rw [hpi, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact (MeasureTheory.setLIntegral_congr (ae_eq_univ.mpr hcompl_zero)).trans (by simp)

/-- Exact `ENNReal` Mellin unfolding of `heckeF I t - 1` on real `σ > 1`. -/
lemma lintegral_mellin_heckeF {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {σ : ℝ} (hσ : 1 < σ) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * ((heckeF I t).re - 1))) =
      ENNReal.ofReal (constJ K * (archimedeanScale K) ^ σ *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) *
      ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
        ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ)) := by
  have hσ0 : 0 < σ := by linarith
  set n := Module.finrank ℚ K
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  -- Step 1: Express `ENNReal.ofReal ((heckeF I t).re - 1)` as `∫⁻ u in unitCube K, ∑' x ≠ 0, ...`.
  have hinner_t : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ (σ - 1) * ((heckeF I t).re - 1)) =
        ∫⁻ u in unitCube K, ∑' x : {x : I.1 // (x : K) ≠ 0},
          ENNReal.ofReal (t ^ (σ - 1) *
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2)) := by
    intro t ht
    have htheta_sub : ∀ u ∈ unitCube K,
        ENNReal.ofReal (thetaIdeal I (heckeY I t u) - 1) =
          ∑' x : {x : I.1 // (x : K) ≠ 0},
            ENNReal.ofReal (Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2)) := by
      intro u _
      have hsumm : Summable fun x : I.1 =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x : K)) ^ 2) := by
        rw [← (idealLatticeEquiv I).summable_iff]
        have hs := summable_exp_neg_pi_quadForm_shift
          (basisQuadMatrix_posDef (idealBasis I) (heckeY_pos I ht u)) 0
        refine hs.congr fun z => ?_
        rw [sub_zero, basisQuadMatrix_quadForm]; rfl
      let z0 : ↥I.1 := ⟨0, I.1.zero_mem⟩
      have hsplit := hsumm.tsum_eq_add_tsum_ite z0
      have h0 : Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (w.mult : ℝ) * heckeY I t u w * (w (z0 : K)) ^ 2) = 1 := by simp [z0]
      have hsub_eq : thetaIdeal I (heckeY I t u) - 1 =
          ∑' x : {x : ↥I.1 // (x : K) ≠ 0},
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2) := by
        unfold thetaIdeal
        rw [hsplit, h0, add_sub_cancel_left]
        have hsubtype : (∑' x : ↥I.1, if x = z0 then (0 : ℝ) else
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x : K)) ^ 2)) =
            ∑' x : {x : ↥I.1 // x ≠ z0},
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2) := by
          rw [← tsum_subtype_eq_of_support_subset (s := {x : ↥I.1 | x ≠ z0}) (fun x hx => by
            intro heq; apply hx; simp [heq])]
          exact tsum_congr fun x => ite_eq_right_iff.mpr fun h => (x.2 h).elim
        rw [hsubtype]
        let e0 : {x : ↥I.1 // x ≠ z0} ≃ {x : ↥I.1 // (x : K) ≠ 0} :=
          Equiv.subtypeEquivRight fun x =>
            ⟨fun h h0 => h (Subtype.ext h0), fun h h0 => h (congr_arg Subtype.val h0)⟩
        exact Equiv.tsum_eq e0 (fun x : {x : ↥I.1 // (x : K) ≠ 0} =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2))
      rw [hsub_eq]
      have hsumm_nz : Summable fun x : {x : I.1 // (x : K) ≠ 0} =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2) :=
        hsumm.comp_injective Subtype.val_injective
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hsumm_nz
    have hre_sub : (heckeF I t).re - 1 = ∫ u in unitCube K, (thetaIdeal I (heckeY I t u) - 1) := by
      unfold heckeF
      rw [Complex.ofReal_re]
      have h1 : (1 : ℝ) = ∫ _u in unitCube K, (1 : ℝ) := by
        simp [Measure.real_def, volume_unitCube]
      have hint_th : IntegrableOn (fun u => thetaIdeal I (heckeY I t u)) (unitCube K) :=
        integrableOn_thetaIdeal_heckeY I ht
      have hint_1 : IntegrableOn (fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ => (1 : ℝ))
          (unitCube K) :=
        integrableOn_const_unitCube (K := K) 1
      conv_lhs => rw [h1]
      rw [← MeasureTheory.integral_sub hint_th hint_1]
    have hnn_u : ∀ u ∈ unitCube K, 0 ≤ thetaIdeal I (heckeY I t u) - 1 := by
      intro u hu
      by_contra hneg; push Not at hneg
      have hsumm : Summable fun x : ↥I.1 =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x : K)) ^ 2) := by
        rw [← (idealLatticeEquiv I).summable_iff]
        have hs := summable_exp_neg_pi_quadForm_shift
          (basisQuadMatrix_posDef (idealBasis I) (heckeY_pos I ht u)) 0
        refine hs.congr fun z => ?_
        rw [sub_zero, basisQuadMatrix_quadForm]; rfl
      have hge := hsumm.le_tsum (⟨0, I.1.zero_mem⟩ : ↥I.1) (fun _ _ => Real.exp_nonneg _)
      have h0 : Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (w.mult : ℝ) * heckeY I t u w * (w ((⟨0, I.1.zero_mem⟩ : ↥I.1) : K)) ^ 2) = 1 := by simp
      rw [h0] at hge
      exact hneg.not_ge (sub_nonneg.mpr hge)
    have hint_diff : IntegrableOn (fun u => thetaIdeal I (heckeY I t u) - 1) (unitCube K) :=
      (integrableOn_thetaIdeal_heckeY I ht).sub (integrableOn_const_unitCube (K := K) 1)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hre_sub,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_diff
        ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).mpr
          (Filter.Eventually.of_forall hnn_u)),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u hu => ?_
    rw [htheta_sub u hu, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  -- Step 2: Change variables `t = (scaleI I)⁻¹ * exp (n * v)` (`v ∈ ℝ`, `dt / t = n dv`).
  let φt : ℝ → ℝ := fun v => (scaleI I)⁻¹ * Real.exp ((n : ℝ) * v)
  have hφt_pos : ∀ v, 0 < φt v := fun v => mul_pos (inv_pos.mpr (scaleI_pos I)) (Real.exp_pos _)
  have hφt_inj : Function.Injective φt := fun v₁ v₂ h => by
    have h1 := mul_left_cancel₀ (inv_pos.mpr (scaleI_pos I)).ne' h
    have h2 := Real.exp_injective h1
    exact mul_left_cancel₀ hn_pos.ne' h2
  have hφt_img : φt '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨v, _, rfl⟩; exact hφt_pos v
    · intro ht
      refine ⟨Real.log (scaleI I * t) / (n : ℝ), Set.mem_univ _, ?_⟩
      dsimp only [φt]
      rw [mul_div_cancel₀ _ hn_pos.ne', Real.exp_log (mul_pos (scaleI_pos I) ht),
        inv_mul_cancel_left₀ (scaleI_pos I).ne']
  have hφt_deriv : ∀ v, HasDerivAt φt ((n : ℝ) * φt v) v := fun v => by
    have h1 := ((Real.hasDerivAt_exp ((n : ℝ) * v)).comp v
      ((hasDerivAt_id v).const_mul (n : ℝ))).const_mul (scaleI I)⁻¹
    simpa [φt, Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h1
  rw [← hφt_img,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun v _ => (hφt_deriv v).hasDerivWithinAt) hφt_inj.injOn,
    Measure.restrict_univ]
  -- Pull `(scaleI I)⁻ˢ * n` out and simplify `heckeY I (φt v) u = (expMapBasis (unitCoord v u))^2`!
  have hstep_v : ∀ v : ℝ,
      ENNReal.ofReal |(n : ℝ) * φt v| *
        ∫⁻ u in unitCube K, ∑' x : {x : I.1 // (x : K) ≠ 0},
          ENNReal.ofReal ((φt v) ^ (σ - 1) *
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I (φt v) u w * (w (x.1 : K)) ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * (scaleI I) ^ (-σ)) *
        ∫⁻ u in unitCube K, ∑' x : {x : I.1 // (x : K) ≠ 0},
          ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
                (w (x.1 : K)) ^ 2)) := by
    intro v
    rw [abs_of_pos (mul_pos hn_pos (hφt_pos v)),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have hφv := hφt_pos v
    have hsc_pos := scaleI_pos I
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcoeff : (n : ℝ) * φt v * (φt v) ^ (σ - 1) =
        (n : ℝ) * (scaleI I) ^ (-σ) * Real.exp ((n : ℝ) * σ * v) := by
      have h1 : φt v * (φt v) ^ (σ - 1) = (φt v) ^ σ := by
        rw [← Real.rpow_one_add' hφv.le (by linarith : (1 : ℝ) + (σ - 1) ≠ 0), add_sub_cancel]
      rw [mul_assoc, h1]
      dsimp only [φt]
      rw [Real.mul_rpow (inv_pos.mpr hsc_pos).le (Real.exp_pos _).le,
        Real.inv_rpow hsc_pos.le, ← Real.rpow_neg hsc_pos.le,
        ← Real.exp_mul, ← mul_assoc]
      congr 2; ring
    have hy_eq : ∀ w : InfinitePlace K,
        heckeY I (φt v) u w = (expMapBasis (unitCoord v u) w) ^ 2 := fun w => by
      unfold heckeY
      have hsc : scaleI I * φt v = Real.exp ((n : ℝ) * v) := by
        dsimp only [φt]; rw [mul_inv_cancel_left₀ hsc_pos.ne']
      rw [hsc, ← Real.exp_mul,
        show (n : ℝ) * v * (2 / (n : ℝ)) = 2 * v by field_simp [hn_pos.ne'],
        show Real.exp (2 * v) = (Real.exp v) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
        ← mul_pow]
      congr 1
      have h2 := congr_fun (expMapBasis_apply'' (unitCoord v u)) w
      simp only [unitCoord, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at h2
      have huc : unitCoord (K := K) 0 u =
          fun w' => if w' = w₀ then 0 else if h : w' = w₀ then v else u ⟨w', h⟩ := by
        ext w'; by_cases hw : w' = w₀ <;> simp [unitCoord, hw]
      rw [h2, ← huc]
    simp_rw [hy_eq]
    rw [← mul_assoc, hcoeff, mul_assoc]
  simp_rw [hstep_v]
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 3: Unfold `{x : I.1 // (x : K) ≠ 0}` via `unitIdealEquiv I` + `dirichletUnitEquiv K`!
  let eAll : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ×
      IdealInClass K (ClassGroup.mk K I)⁻¹ ≃ {x : ↥I.1 // (x : K) ≠ 0} :=
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((dirichletUnitEquiv K).prodCongr (Equiv.refl _))).trans (unitIdealEquiv I)
  have hunfold : ∀ v : ℝ, ∀ u : {w : InfinitePlace K // w ≠ w₀} → ℝ,
      (∑' x : {x : I.1 // (x : K) ≠ 0},
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w (x.1 : K)) ^ 2))) =
      (torsionOrder K : ℝ≥0∞) *
        ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
          ∑' k : {w : InfinitePlace K // w ≠ w₀} → ℤ,
            ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
                  (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
    intro v u
    rw [← Equiv.tsum_eq eAll, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_prod']
    have hterm : ∀ (ζ : torsion K) (k : {w : InfinitePlace K // w ≠ w₀} → ℤ)
        (J : IdealInClass K (ClassGroup.mk K I)⁻¹) (w : InfinitePlace K),
        expMapBasis (unitCoord v u) w * w ((eAll (ζ, k, J) : I.1) : K) =
          expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w *
            w ((idealClassRep I J : I.1) : K) := by
      intro ζ k J w
      have hζ_one : w ((ζ.1 : (𝓞 K)ˣ) : K) = 1 := (mem_torsion K).mp ζ.2 w
      have hval : ((eAll (ζ, k, J) : I.1) : K) =
          ((ζ.1 : (𝓞 K)ˣ) : K) *
            (∏ i : {w : InfinitePlace K // w ≠ w₀},
              ((fundSystem K (equivFinRank.symm i) : (𝓞 K)ˣ) : K) ^ k i) *
            ((idealClassRep I J : I.1) : K) := by
        let φK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
        have hφ : ∀ u : (𝓞 K)ˣ, (algebraMap (𝓞 K) K) (u : 𝓞 K) = ((φK u : Kˣ) : K) :=
          fun _ => rfl
        change (algebraMap (𝓞 K) K) (((ζ.1 : (𝓞 K)ˣ) *
          ∏ i : {w : InfinitePlace K // w ≠ w₀},
            fundSystem K (equivFinRank.symm i) ^ k i : (𝓞 K)ˣ) : 𝓞 K) *
          ((idealClassRep I J : I.1) : K) = _
        rw [hφ, map_mul, map_prod, Units.val_mul]
        congr 1; rw [← hφ ζ.1]; congr 1
        change (Units.coeHom K) (∏ i, φK (fundSystem K (equivFinRank.symm i) ^ k i)) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]; rfl
      rw [hval, map_mul, map_mul, hζ_one, one_mul, map_prod]
      have h1 := congr_fun (expMapBasis_apply' (unitCoord v u)) w
      have h2 := congr_fun (expMapBasis_apply' (unitCoord v (fun i => u i + (k i : ℝ)))) w
      simp only [unitCoord, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, ← mul_assoc, mul_assoc (Real.exp v)]
      congr 2
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpos : 0 < w ((fundSystem K (equivFinRank.symm i) : (𝓞 K)ˣ) : K) :=
        pos_iff.mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (Units.ne_zero _))
      rw [map_zpow₀, ← Real.rpow_intCast, ← Real.rpow_add hpos]
      simp only [i.2, ↓reduceDIte]
    have hcongr : ∀ ζ k J,
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((eAll (ζ, k, J) : I.1) : K)) ^ 2)) =
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) *
              (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      intro ζ k J
      congr 4
      refine Finset.sum_congr rfl fun w _ => ?_
      have h := hterm ζ k J w
      calc (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((eAll (ζ, k, J) : I.1) : K)) ^ 2
          = (w.mult : ℝ) *
              (expMapBasis (unitCoord v u) w * w ((eAll (ζ, k, J) : I.1) : K)) ^ 2 := by
            ring
        _ = (w.mult : ℝ) * (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w *
              w ((idealClassRep I J : I.1) : K)) ^ 2 := by rw [h]
        _ = _ := by ring
    simp_rw [hcongr]
    let : Fintype (torsion K) := Fintype.ofFinite _
    rw [tsum_eq_sum (s := Finset.univ) (fun _ h => (h (Finset.mem_univ _)).elim),
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    congr 1
    exact ENNReal.tsum_comm
  simp_rw [hunfold]
  -- Establish `Countable (IdealInClass K ...)` from finite fibers of `Ideal.absNorm`.
  have : Countable (Ideal (𝓞 K)) := by
    have : ∀ m : ℕ, Countable {J : Ideal (𝓞 K) // Ideal.absNorm J = m} := fun m =>
      letI : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = m} :=
        (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
      Finite.to_countable
    exact Function.Injective.countable (f := fun J : Ideal (𝓞 K) =>
      (⟨Ideal.absNorm J, ⟨J, rfl⟩⟩ : Σ m : ℕ, {J : Ideal (𝓞 K) // Ideal.absNorm J = m}))
      fun J₁ J₂ h => congr_arg (fun p : Σ m : ℕ, {J : Ideal (𝓞 K) // Ideal.absNorm J = m} =>
        p.2.1) h
  -- Swap `∫⁻ v`, `∫⁻ u`, `∑' J`, `∑' k` via `lintegral_tsum` (all terms `Measurable`, `≥ 0`).
  have hmeas_term : ∀ (J : IdealInClass K (ClassGroup.mk K I)⁻¹)
      (k : {w : InfinitePlace K // w ≠ w₀} → ℤ) (v : ℝ),
      Measurable fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) *
              (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
    intro J k v
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_))))
    have hc : Continuous fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        unitCoord v (fun i => u i + (k i : ℝ)) :=
      continuous_pi fun w' => by
        by_cases h : w' = w₀
        · simp [unitCoord, h]; exact continuous_const
        · simp [unitCoord, h]
          exact (continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})).add continuous_const
    exact (measurable_const.mul
      (((continuous_apply w).comp ((continuous_expMapBasis K).comp hc)).pow 2).measurable).mul
      measurable_const
  have hswap1 : ∀ v : ℝ,
      (∫⁻ u in unitCube K, (torsionOrder K : ℝ≥0∞) *
        ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
          ∑' k : {w : InfinitePlace K // w ≠ w₀} → ℤ,
            ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
                  (w ((idealClassRep I J : I.1) : K)) ^ 2))) =
      (torsionOrder K : ℝ≥0∞) *
        ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
          ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ,
            ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
                  (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
    intro v
    rw [MeasureTheory.lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      MeasureTheory.lintegral_tsum fun J =>
        (Measurable.tsum fun k => hmeas_term J k v).aemeasurable]
    congr 1
    refine tsum_congr fun J => ?_
    rw [MeasureTheory.lintegral_tsum fun k => (hmeas_term J k v).aemeasurable]
    have hm0 : Measurable fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      convert hmeas_term J 0 v using 1
      ext u; simp
    exact lintegral_tile_unitCube K _ hm0
  simp_rw [hswap1]
  rw [MeasureTheory.lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    MeasureTheory.lintegral_tsum fun J => ?_]
  swap
  · refine Measurable.aemeasurable ?_
    have hmeas_vu : Measurable fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * p.1) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord p.1 p.2) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst))
        (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_))))
      have hc : Continuous fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
          unitCoord p.1 p.2 :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_fst
          · simp [unitCoord, h]
            exact (continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
              continuous_snd
      exact (measurable_const.mul
        (((continuous_apply w).comp ((continuous_expMapBasis K).comp hc)).pow 2).measurable).mul
        measurable_const
    exact hmeas_vu.lintegral_prod_right'
  -- Evaluate each `J`-integral using `expMapBasis` Gaussian formula.
  have hJ_eval : ∀ J : IdealInClass K (ClassGroup.mk K I)⁻¹,
      (∫⁻ v : ℝ, ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ,
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2))) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / ((n : ℝ) * regulator K) *
        (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
        ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ) *
        (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ) *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) *
      ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ)) := by
    intro J
    have hmeas_z : Measurable fun z : realSpace K =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * z w₀) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply w₀)))
        (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun w _ =>
          (measurable_const.mul
            (((continuous_apply w).comp (continuous_expMapBasis K)).pow 2).measurable).mul
            measurable_const))))
    have hprod_eq := lintegral_realSpace_eq_prod K _ hmeas_z
    simp only [unitCoord, ↓reduceDIte] at hprod_eq
    rw [← hprod_eq,
      lintegral_expMapBasis_gaussian (idealClassRep I J).2 hσ0,
      norm_idealClassRep I J,
      Real.mul_rpow (Nat.cast_nonneg _) (by exact_mod_cast FractionalIdeal.absNorm_nonneg I.1),
      ← ENNReal.ofReal_mul (by
        have hR := regulator_pos K
        have hG1 := Real.Gamma_pos_of_pos (half_pos hσ0)
        have hG2 := Real.Gamma_pos_of_pos hσ0
        have hI_nn : (0 : ℝ) ≤ (FractionalIdeal.absNorm I.1 : ℝ) := by
          exact_mod_cast FractionalIdeal.absNorm_nonneg I.1
        positivity)]
    congr 1; ring
  simp_rw [hJ_eval, ENNReal.tsum_mul_left, ← mul_assoc]
  congr 1
  -- Combine all real prefactors into `constJ K * (archimedeanScale K) ^ σ * Γ(σ/2)^r₁ * Γ(σ)^r₂`!
  have hI_pos : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm
  have hR_pos := regulator_pos K
  have hG1_pos := Real.Gamma_pos_of_pos (half_pos hσ0)
  have hG2_pos := Real.Gamma_pos_of_pos hσ0
  have hsc_pos := scaleI_pos I
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hscale : (scaleI I) ^ (-σ) =
      (Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ * (FractionalIdeal.absNorm I.1 : ℝ) ^ σ := by
    unfold scaleI
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (Real.sqrt_nonneg _) hI_pos.le]
  have harch : (archimedeanScale K) ^ σ =
      (Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ *
        ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ) := by
    unfold archimedeanScale
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity)]
  have hpow2 : (2 : ℝ) ^ nrComplexPlaces K *
      (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) = ((2 : ℝ) ^ nrRealPlaces K)⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ) (nrComplexPlaces K),
      ← Real.rpow_add zero_lt_two,
      show (nrComplexPlaces K : ℝ) + -(nrRealPlaces K + nrComplexPlaces K : ℝ) =
        -(nrRealPlaces K : ℝ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hI_cancel : (FractionalIdeal.absNorm I.1 : ℝ) ^ σ *
      (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ) = 1 := by
    rw [← Real.rpow_add hI_pos, add_neg_cancel, Real.rpow_zero]
  rw [hscale, harch, constJ]
  have hstep : (n : ℝ) * ((Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ *
        (FractionalIdeal.absNorm I.1 : ℝ) ^ σ) * (torsionOrder K : ℝ) *
      ((2 : ℝ) ^ nrComplexPlaces K / ((n : ℝ) * regulator K) *
        (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
        ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ) *
        (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ) *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) =
      ((torsionOrder K : ℝ) / regulator K) *
        ((2 : ℝ) ^ nrComplexPlaces K * (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ))) *
        ((FractionalIdeal.absNorm I.1 : ℝ) ^ σ * (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ)) *
        ((Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ *
          ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ)) *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K := by
    field_simp [hn_pos.ne', (regulator_pos K).ne']
  rw [hstep, hpow2, hI_cancel, mul_one]
  field_simp [(regulator_pos K).ne']

/-- Partitioning all nonzero integral ideals by ideal class recovers `NumberField.dedekindZeta`
on real `σ > 1`. -/
lemma tsum_idealInClass_eq_dedekindZeta {K : Type*} [Field K] [NumberField K]
    (eC : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K)) {σ : ℝ} (hσ : 1 < σ) :
    (∑ c : ClassGroup (𝓞 K), ∑' J : IdealInClass K (eC c),
      ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) =
    ENNReal.ofReal (NumberField.dedekindZeta K (σ : ℂ)).re := by
  have hsum_cls : (∑ c : ClassGroup (𝓞 K), ∑' J : IdealInClass K (eC c),
        ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) =
      ∑' J : (Ideal (𝓞 K))⁰, ENNReal.ofReal ((Ideal.absNorm J.1 : ℝ) ^ (-σ)) := by
    rw [Fintype.sum_equiv eC _ (fun c => ∑' J : IdealInClass K c,
      ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) fun _ => rfl]
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    let eSig : (Σ c : ClassGroup (𝓞 K), IdealInClass K c) ≃ (Ideal (𝓞 K))⁰ :=
      { toFun := fun p => p.2.1
        invFun := fun J => ⟨ClassGroup.mk K (FractionalIdeal.mk0 K J), ⟨J, rfl⟩⟩
        left_inv := fun ⟨c, ⟨J, hc⟩⟩ => by subst hc; rfl
        right_inv := fun _ => rfl }
    exact (ENNReal.tsum_sigma' (f := fun p : Σ c : ClassGroup (𝓞 K), IdealInClass K c =>
      ENNReal.ofReal ((Ideal.absNorm p.2.1.1 : ℝ) ^ (-σ)))).symm.trans
      (Equiv.tsum_eq eSig fun J : (Ideal (𝓞 K))⁰ =>
        ENNReal.ofReal ((Ideal.absNorm J.1 : ℝ) ^ (-σ)))
  rw [hsum_cls]
  -- Group `(Ideal (𝓞 K))⁰` by `Ideal.absNorm J.1 = m` (`m ≥ 1`).
  have hnorm_group : (∑' J : (Ideal (𝓞 K))⁰, ENNReal.ofReal ((Ideal.absNorm J.1 : ℝ) ^ (-σ))) =
      ∑' m : ℕ, ENNReal.ofReal (if m = 0 then 0 else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (m : ℝ) ^ (-σ)) := by
    let eFib : (Σ m : ℕ, {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m}) ≃ (Ideal (𝓞 K))⁰ :=
      { toFun := fun p => p.2.1
        invFun := fun J => ⟨Ideal.absNorm J.1, ⟨J, rfl⟩⟩
        left_inv := fun ⟨m, ⟨J, hm⟩⟩ => by subst hm; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq eFib, ENNReal.tsum_sigma']
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, ENNReal.ofReal_zero]
      refine ENNReal.tsum_eq_zero.mpr fun ⟨J, hJ⟩ => ?_
      exfalso
      exact mem_nonZeroDivisors_iff_ne_zero.mp J.2 (Ideal.absNorm_eq_zero_iff.mp hJ)
    · simp only [hm, ↓reduceIte]
      have hterm : (∑' x : {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m},
          ENNReal.ofReal ((Ideal.absNorm (eFib ⟨m, x⟩).1 : ℝ) ^ (-σ))) =
          ∑' _x : {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m},
            ENNReal.ofReal ((m : ℝ) ^ (-σ)) :=
        tsum_congr fun x => by
          change ENNReal.ofReal ((Ideal.absNorm x.1.1 : ℝ) ^ (-σ)) = _
          rw [x.2]
      rw [hterm]
      have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
      let eSub : {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m} ≃
          {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
            hm (by rw [← x.2, h, Ideal.zero_eq_bot, Ideal.absNorm_bot])⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m} :=
        Finite.of_equiv _ eSub.symm
      let : Fintype {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m} := Fintype.ofFinite _
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_congr eSub,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hnorm_group]
  have hzeta_summ := lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ)
  have hzeta_re : (NumberField.dedekindZeta K (σ : ℂ)).re =
      ∑' m : ℕ, (if m = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (m : ℝ) ^ (-σ)) := by
    rw [dedekindZeta_eq_LSeries_idealCount, LSeries, Complex.re_tsum hzeta_summ]
    refine tsum_congr fun m => ?_
    unfold LSeries.term idealCount
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsumm_re : Summable fun m : ℕ =>
      if m = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (m : ℝ) ^ (-σ) := by
    refine (Complex.hasSum_re hzeta_summ.hasSum).summable.congr fun m => ?_
    unfold LSeries.term idealCount
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hzeta_re, ENNReal.ofReal_tsum_of_nonneg (fun m => by
    split_ifs
    · exact le_rfl
    · positivity) hsumm_re]

/-- Identification of `(heckeWeakFEPair K).Λ` AND `(heckeWeakFEPair K).symm.Λ` on real `σ > 1`. -/
lemma heckeWeakFEPair_Λ_eq_of_real (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    (heckeWeakFEPair K).Λ (σ : ℂ) =
      (constJ K : ℂ) * gammaFactor K (σ : ℂ) * NumberField.dedekindZeta K (σ : ℂ) ∧
    (heckeWeakFEPair K).symm.Λ (σ : ℂ) =
      (constJ K : ℂ) * gammaFactor K (σ : ℂ) * NumberField.dedekindZeta K (σ : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  have hgf_real : gammaFactor K (σ : ℂ) =
      (((archimedeanScale K) ^ σ * (Real.Gamma (σ / 2)) ^ nrRealPlaces K *
        (Real.Gamma σ) ^ nrComplexPlaces K : ℝ) : ℂ) := by
    unfold gammaFactor
    rw [← Complex.ofReal_cpow (archimedeanScale_pos K).le,
      show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  have hzeta_im : (NumberField.dedekindZeta K (σ : ℂ)).im = 0 := by
    rw [dedekindZeta_eq_LSeries_idealCount, LSeries,
      Complex.im_tsum (lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ))]
    have hz0 : ∀ m : ℕ, (LSeries.term (idealCount K) (σ : ℂ) m).im = 0 := fun m => by
      unfold LSeries.term idealCount
      split_ifs with hm
      · simp
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_im]
    simp_rw [hz0]; exact tsum_zero
  have hzeta_nn : 0 ≤ (NumberField.dedekindZeta K (σ : ℂ)).re := by
    rw [dedekindZeta_eq_LSeries_idealCount, LSeries,
      Complex.re_tsum (lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ))]
    refine tsum_nonneg fun m => ?_
    unfold LSeries.term idealCount
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
  have hzeta_real : NumberField.dedekindZeta K (σ : ℂ) =
      (((NumberField.dedekindZeta K (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hzeta_im])
  -- Helper proving `mellin (∑ c, heckeF (rep c) · - 1) σ = constJ * gammaFactor σ * dedekindZeta σ`
  -- for ANY family `rep : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ` whose inverse classes
  -- permute `ClassGroup (𝓞 K)`.
  have hgeneral : ∀ (rep : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
      (eC : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K))
      (_he : ∀ c, (ClassGroup.mk K (rep c))⁻¹ = eC c)
      (hm : HasMellin (fun t => (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
        (NumberField.classNumber K : ℂ)) (σ : ℂ) (mellin (fun t =>
          (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
          (NumberField.classNumber K : ℂ)) (σ : ℂ))),
      mellin (fun t => (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
        (NumberField.classNumber K : ℂ)) (σ : ℂ) =
        (constJ K : ℂ) * gammaFactor K (σ : ℂ) * NumberField.dedekindZeta K (σ : ℂ) := by
    intro rep eC he hm
    have hsub_real : ∀ t : ℝ, (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
        (NumberField.classNumber K : ℂ) =
        ((∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) : ℝ) : ℂ) := fun t => by
      have him : ∀ c, heckeF (rep c) t = (((heckeF (rep c) t).re : ℝ) : ℂ) := fun c => by
        unfold heckeF; rw [Complex.ofReal_re]
      have hsum_re : (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) =
          ((∑ c : ClassGroup (𝓞 K), (heckeF (rep c) t).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun c _ => him c
      rw [hsum_re, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Complex.ofReal_sub, NumberField.classNumber]
      push_cast; rfl
    have hint_real : IntegrableOn (fun t : ℝ => t ^ (σ - 1) *
        ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1)) (Set.Ioi 0) := by
      have h1 := hm.1.re
      refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
      change ((t : ℂ) ^ ((σ : ℂ) - 1) *
        ((∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) - (NumberField.classNumber K : ℂ))).re = _
      rw [hsub_real t, show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hmel_eq : mellin (fun t => (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
          (NumberField.classNumber K : ℂ)) (σ : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) *
          ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) : ℝ) : ℂ) := by
      unfold mellin
      have hcongr : Set.EqOn
          (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) •
            ((∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) - (NumberField.classNumber K : ℂ)))
          (fun t : ℝ => ((t ^ (σ - 1) *
            ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) : ℝ) : ℂ)) (Set.Ioi 0) := by
        intro t ht
        dsimp only
        rw [smul_eq_mul, hsub_real t, show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_ofReal
    rw [hmel_eq, hgf_real, hzeta_real]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    -- Both sides are nonnegative reals; compare their `ENNReal.ofReal` values!
    have hnn_int : ∀ t ∈ Set.Ioi (0 : ℝ),
        0 ≤ t ^ (σ - 1) * ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) := by
      intro t ht
      refine mul_nonneg (Real.rpow_nonneg ht.le _) (Finset.sum_nonneg fun c _ => ?_)
      have h1 : (1 : ℝ) = ∫ _u in unitCube K, (1 : ℝ) := by
        simp [Measure.real_def, volume_unitCube]
      unfold heckeF; rw [Complex.ofReal_re, h1, sub_nonneg]
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_const_unitCube (K := K) 1) (integrableOn_thetaIdeal_heckeY (rep c) ht)
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
      have hsumm : Summable fun x : ↥(rep c).1 =>
          Real.exp (-Real.pi * ∑ w : InfinitePlace K,
            (w.mult : ℝ) * heckeY (rep c) t u w * (w (x : K)) ^ 2) := by
        rw [← (idealLatticeEquiv (rep c)).summable_iff]
        have hs := summable_exp_neg_pi_quadForm_shift
          (basisQuadMatrix_posDef (idealBasis (rep c)) (heckeY_pos (rep c) ht u)) 0
        refine hs.congr fun z => by rw [sub_zero, basisQuadMatrix_quadForm]; rfl
      have hge := hsumm.le_tsum (⟨0, (rep c).1.zero_mem⟩ : ↥(rep c).1)
        (fun _ _ => Real.exp_nonneg _)
      simpa [thetaIdeal] using hge
    have hrhs_nn : 0 ≤ constJ K * ((archimedeanScale K) ^ σ *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) *
        (NumberField.dedekindZeta K (σ : ℂ)).re := by
      have := constJ_pos K
      have := archimedeanScale_pos K
      have := Real.Gamma_pos_of_pos (half_pos hσ0)
      have := Real.Gamma_pos_of_pos hσ0
      positivity
    have hlhs_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) *
        ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi hnn_int
    rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_real
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnn_int))]
    have hsplit_sum : (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (σ - 1) * ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1))) =
        ∑ c : ClassGroup (𝓞 K),
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * ((heckeF (rep c) t).re - 1)) := by
      have hcongr : Set.EqOn
          (fun t : ℝ => ENNReal.ofReal (t ^ (σ - 1) *
            ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1)))
          (fun t : ℝ => ∑ c : ClassGroup (𝓞 K),
            ENNReal.ofReal (t ^ (σ - 1) * ((heckeF (rep c) t).re - 1))) (Set.Ioi 0) := by
        intro t ht
        dsimp only
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro c _
        refine mul_nonneg (Real.rpow_nonneg ht.le _) ?_
        have h1 : (1 : ℝ) = ∫ _u in unitCube K, (1 : ℝ) := by
          simp [Measure.real_def, volume_unitCube]
        unfold heckeF; rw [Complex.ofReal_re, h1, sub_nonneg]
        refine MeasureTheory.setIntegral_mono_on
          (integrableOn_const_unitCube (K := K) 1) (integrableOn_thetaIdeal_heckeY (rep c) ht)
          (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
        have hsumm : Summable fun x : ↥(rep c).1 =>
            Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              (w.mult : ℝ) * heckeY (rep c) t u w * (w (x : K)) ^ 2) := by
          rw [← (idealLatticeEquiv (rep c)).summable_iff]
          have hs := summable_exp_neg_pi_quadForm_shift
            (basisQuadMatrix_posDef (idealBasis (rep c)) (heckeY_pos (rep c) ht u)) 0
          refine hs.congr fun z => by rw [sub_zero, basisQuadMatrix_quadForm]; rfl
        simpa [thetaIdeal] using hsumm.le_tsum (⟨0, (rep c).1.zero_mem⟩ : ↥(rep c).1)
          (fun _ _ => Real.exp_nonneg _)
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.lintegral_finsetSum']
      intro c _
      refine (ENNReal.measurable_ofReal.comp_aemeasurable ?_)
      have hc : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ((heckeF (rep c) t).re - 1)) (Set.Ioi 0) :=
        (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Set.Ioi (0:ℝ)) => Or.inl (Set.mem_Ioi.mp ht).ne').mul
          ((Complex.continuous_re.comp_continuousOn
            (continuousOn_heckeF (rep c))).sub continuousOn_const)
      exact hc.aemeasurable measurableSet_Ioi
    rw [hsplit_sum]
    simp_rw [lintegral_mellin_heckeF _ hσ, ← Finset.mul_sum]
    have hreidx : (∑ c : ClassGroup (𝓞 K),
        ∑' J : IdealInClass K (ClassGroup.mk K (rep c))⁻¹,
          ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) =
        ∑ c : ClassGroup (𝓞 K),
          ∑' J : IdealInClass K (eC c),
            ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ)) :=
      Finset.sum_congr rfl fun c _ => by rw [he c]
    rw [hreidx, tsum_idealInClass_eq_dedekindZeta eC hσ,
      ← ENNReal.ofReal_mul (by
        have := constJ_pos K; have := archimedeanScale_pos K
        have := Real.Gamma_pos_of_pos (half_pos hσ0); have := Real.Gamma_pos_of_pos hσ0
        positivity)]
    congr 1; ring
  constructor
  · have hm := (heckeWeakFEPair K).hasMellin (s := (σ : ℂ))
      (by change (1 : ℝ) < ((σ : ℂ)).re; simpa using hσ)
    rw [← hm.2]
    exact hgeneral classRep (Equiv.inv (ClassGroup (𝓞 K))) (fun c => by rw [classRep_mk]; rfl)
      ⟨hm.1, rfl⟩
  · have hm := (heckeWeakFEPair K).symm.hasMellin (s := (σ : ℂ))
      (by change (1 : ℝ) < ((σ : ℂ)).re; simpa using hσ)
    rw [← hm.2]
    let d1 : ClassGroup (𝓞 K) := ClassGroup.mk K (dualUnit (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    have hdual_cls : ∀ c : ClassGroup (𝓞 K),
        (ClassGroup.mk K (dualUnit (classRep c)))⁻¹ = d1⁻¹ * c := fun c => by
      have hmul : dualUnit (classRep c) = dualUnit 1 * (classRep c)⁻¹ := by
        ext1
        simp only [Units.val_mul, dualUnit_val]
        have hinv : ((classRep c)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 = ((classRep c).1)⁻¹ :=
          mul_left_cancel₀ (Units.ne_zero (classRep c))
            (by rw [mul_inv_cancel₀ (Units.ne_zero _)]; exact Units.mul_inv (classRep c))
        rw [hinv]
        exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (classRep c).1
      rw [hmul, map_mul, map_inv, classRep_mk, mul_inv_rev, inv_inv, mul_comm]
    exact hgeneral (fun c => dualUnit (classRep c)) (Equiv.mulLeft d1⁻¹) hdual_cls ⟨hm.1, rfl⟩

/-! ### Part 4: Identity Principle & `exists_hasCompletedDedekindZeta` -/

/-- **Unconditional Analytic Continuation & Functional Equation (`ARTIN-B3`)**:
Every number field `K` admits `(Z, ξ)` satisfying `HasCompletedDedekindZeta K Z ξ`. -/
theorem exists_hasCompletedDedekindZeta (K : Type*) [Field K] [NumberField K] :
    ∃ Z ξ : ℂ → ℂ, HasCompletedDedekindZeta K Z ξ := by
  let P := heckeWeakFEPair K
  -- Step 1: Identify `P.Λ`, `P.symm.Λ`, and `constJ K * gammaFactor K * dedekindZeta K` on `U`
  -- by the identity principle from real `σ > 1`.
  let U : Set ℂ := {s : ℂ | 1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  let rhs : ℂ → ℂ := fun s =>
    (constJ K : ℂ) * gammaFactor K s * NumberField.dedekindZeta K s
  have hΛ_an : AnalyticOnNhd ℂ P.Λ U :=
    DifferentiableOn.analyticOnNhd (fun s hs => by
      have hs1 : 1 < s.re := hs
      have hPk : (P.k : ℂ) = 1 := by simp [P, heckeWeakFEPair]
      exact (P.differentiableAt_Λ (Or.inl fun h => by rw [h, Complex.zero_re] at hs1; linarith)
        (Or.inl fun h => by rw [h, hPk, Complex.one_re] at hs1; linarith)).differentiableWithinAt)
      hU_open
  have hΛs_an : AnalyticOnNhd ℂ P.symm.Λ U :=
    DifferentiableOn.analyticOnNhd (fun s hs => by
      have hs1 : 1 < s.re := hs
      have hPk : (P.symm.k : ℂ) = 1 := by simp [P, heckeWeakFEPair]
      exact (P.symm.differentiableAt_Λ
        (Or.inl fun h => by rw [h, Complex.zero_re] at hs1; linarith)
        (Or.inl fun h => by rw [h, hPk, Complex.one_re] at hs1; linarith)).differentiableWithinAt)
      hU_open
  have hrhs_an : AnalyticOnNhd ℂ rhs U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro s hs
    have hs1 : 1 < s.re := hs
    have hA : (archimedeanScale K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (archimedeanScale_pos K).ne'
    have hgf : DifferentiableAt ℂ (gammaFactor K) s := by
      unfold gammaFactor
      have hnp : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnp2 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h => by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ((differentiableAt_id.const_cpow (Or.inl hA)).mul
        (((Complex.differentiableAt_Gamma _ hnp2).comp s
          (differentiableAt_id.div_const 2)).pow _)).mul
        ((Complex.differentiableAt_Gamma _ hnp).pow _)
    have hzeta : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
      (LSeries_hasDerivAt (f := idealCount K) (s := s)
        (lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one K)
          (by exact_mod_cast hs1))).differentiableAt
    exact (((differentiableAt_const _).mul hgf).mul hzeta).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), P.Λ z = rhs z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h2W, hsub⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 2 h2W
    refine ⟨((2 + δ / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, show ((2 + δ / 2 : ℝ) : ℂ) - 2 = ((δ / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    · intro h
      have := congr_arg Complex.re h; simp at this; linarith
    · exact (heckeWeakFEPair_Λ_eq_of_real K (by linarith : (1 : ℝ) < 2 + δ / 2)).1
  have hfreq_s : ∃ᶠ z in 𝓝[≠] (2 : ℂ), P.symm.Λ z = rhs z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h2W, hsub⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 2 h2W
    refine ⟨((2 + δ / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, show ((2 + δ / 2 : ℝ) : ℂ) - 2 = ((δ / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    · intro h
      have := congr_arg Complex.re h; simp at this; linarith
    · exact (heckeWeakFEPair_Λ_eq_of_real K (by linarith : (1 : ℝ) < 2 + δ / 2)).2
  have h2U : (2 : ℂ) ∈ U := by simp [U]
  have hΛ_eq_rhs : Set.EqOn P.Λ rhs U :=
    hΛ_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_conn h2U hfreq
  have hΛs_eq_rhs : Set.EqOn P.symm.Λ rhs U :=
    hΛs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_conn h2U hfreq_s
  -- Step 2: `P.symm.Λ₀ = P.Λ₀` on `ℂ` (both entire, equal on `U`), so `P.Λ₀ (1 - s) = P.Λ₀ s`.
  have hΛ₀_eq : P.symm.Λ₀ = P.Λ₀ := by
    have hfreq₀ : ∃ᶠ z in 𝓝[≠] (2 : ℂ), P.symm.Λ₀ z = P.Λ₀ z := by
      have hU_mem : U ∈ 𝓝[≠] (2 : ℂ) := nhdsWithin_le_nhds (hU_open.mem_nhds h2U)
      refine (Filter.Eventually.frequently ?_)
      filter_upwards [hU_mem] with s hs
      rw [P.symm_Λ₀_eq s, P.Λ₀_eq s, hΛs_eq_rhs hs, hΛ_eq_rhs hs]
      simp [P, heckeWeakFEPair]
    ext s
    exact ((P.symm.differentiable_Λ₀.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      (P.differentiable_Λ₀.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq₀)
      (Set.mem_univ s)
  have hΛ₀_symm : ∀ s : ℂ, P.Λ₀ (1 - s) = P.Λ₀ s := fun s => by
    have hfe := P.functional_equation₀ s
    have hP : P.k = 1 ∧ P.ε = 1 := ⟨rfl, rfl⟩
    rw [hP.1, hP.2, Complex.ofReal_one, one_smul, hΛ₀_eq] at hfe
    exact hfe
  -- Step 3: Define entire `ξ` and holomorphic-on-`{1}ᶜ` `Z`!
  let ξ : ℂ → ℂ := fun s =>
    (constJ K : ℂ)⁻¹ * (s * (s - 1) * P.Λ₀ s + (NumberField.classNumber K : ℂ))
  let Z : ℂ → ℂ := fun s => if s = 1 then 0 else ξ s / (s - 1) * invSGammaFactor K s
  have hcJ_ne : (constJ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (constJ_pos K).ne'
  have hdiff_xi : Differentiable ℂ ξ :=
    (differentiable_const _).mul
      (((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
        P.differentiable_Λ₀).add (differentiable_const _))
  have hfunc_eq : ∀ s : ℂ, ξ (1 - s) = ξ s := fun s => by
    dsimp only [ξ]
    rw [hΛ₀_symm s]; ring
  have hxi_Λ : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ξ s = (constJ K : ℂ)⁻¹ * (s * (s - 1) * P.Λ s) := by
    intro s hs0 hs1
    dsimp only [ξ]
    congr 1
    have h1 : P.Λ s = P.Λ₀ s - (1 / s) * (NumberField.classNumber K : ℂ) -
        (1 / (1 - s)) * (NumberField.classNumber K : ℂ) := by
      simp [WeakFEPair.Λ, P, heckeWeakFEPair]
    rw [h1]
    have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    field_simp [hs0, h1ms]
    ring
  have hxi_eq : ∀ s : ℂ, (∀ m : ℕ, s ≠ -(m : ℂ)) → s ≠ 1 →
      ξ s = s * (s - 1) * gammaFactor K s * Z s := by
    intro s hs hs1
    simp only [Z, hs1, ↓reduceIte]
    have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    calc ξ s = ξ s * 1 := (mul_one _).symm
      _ = ξ s * (invSGammaFactor K s * (s * gammaFactor K s)) := by
          rw [invSGammaFactor_mul_s_gammaFactor K hs]
      _ = s * (s - 1) * gammaFactor K s * (ξ s / (s - 1) * invSGammaFactor K s) := by
          field_simp [hs1_sub]
  have hisZeta : ERH.IsDedekindZeta K Z := by
    refine ⟨?_, fun s hs => ?_⟩
    · intro s hs
      have hs1 : s ≠ 1 := hs
      have hev : Z =ᶠ[𝓝 s] fun w => ξ w / (w - 1) * invSGammaFactor K w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
        have hw' : w ≠ 1 := hw
        simp [Z, hw']
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
      exact ((hdiff_xi s).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hs1)).mul (differentiable_invSGammaFactor K s)
    · have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
      have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
      have hs_np : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hΛ := hΛ_eq_rhs hs
      dsimp only [rhs] at hΛ
      simp only [Z, hs1, ↓reduceIte]
      rw [hxi_Λ s hs0 hs1, hΛ]
      have hmul := invSGammaFactor_mul_s_gammaFactor K hs_np
      have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      calc (constJ K : ℂ)⁻¹ * (s * (s - 1) * ((constJ K : ℂ) * gammaFactor K s *
              NumberField.dedekindZeta K s)) / (s - 1) * invSGammaFactor K s
          = ((constJ K : ℂ)⁻¹ * (constJ K : ℂ)) * ((s - 1) / (s - 1)) *
              (invSGammaFactor K s * (s * gammaFactor K s)) * NumberField.dedekindZeta K s := by
            ring
        _ = NumberField.dedekindZeta K s := by
            rw [inv_mul_cancel₀ hcJ_ne, div_self hs1_sub, hmul, one_mul, one_mul, one_mul]
  -- Step 4: Zero-Stirling `strip_growth` with `c = 1 < π / 2`!
  have hstrip : ∃ c < Real.pi / 2, ∃ B : ℝ,
      (fun s : ℂ => (s - 1) * Z s) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun s : ℂ => Real.exp (B * Real.exp (c * |s.im|)) := by
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := norm_heckeWeakFEPair_Λ₀_le_of_strip K
    obtain ⟨C_G, hCG_pos, hCG⟩ := norm_invSGammaFactor_le_of_strip K
    set A : ℝ := (Module.finrank ℚ K : ℝ) * Real.pi + 2
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    set M_tot : ℝ := ((constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) + 1) * C_G
    have hMtot_pos : 0 < M_tot := by
      have := constJ_pos K; dsimp only [M_tot]; positivity
    refine ⟨1, by linarith [Real.pi_gt_three], A, ?_⟩
    refine Asymptotics.IsBigO.of_bound M_tot ?_
    rw [Filter.eventually_inf_principal]
    have hbig : ∀ᶠ s : ℂ in comap (_root_.abs ∘ Complex.im) atTop, 2 ≤ |s.im| :=
      Filter.eventually_comap.mpr ((Filter.eventually_ge_atTop (2 : ℝ)).mono
        fun b hb s hs => by change |s.im| = b at hs; rw [hs]; exact hb)
    filter_upwards [hbig] with s him hs_re
    have hs1 : -(1 / 2 : ℝ) ≤ s.re := by linarith [hs_re.1]
    have hs2 : s.re ≤ 3 / 2 := hs_re.2.le
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at him; linarith
    have hmul_eq : (s - 1) * Z s = ξ s * invSGammaFactor K s := by
      simp only [Z, hs_ne1, ↓reduceIte]
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hne]
    rw [hmul_eq, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hxi_norm : ‖ξ s‖ ≤
        (constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) * (|s.im| + 2) ^ 2 := by
      dsimp only [ξ]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (constJ_pos K)]
      have hs_norm : ‖s‖ ≤ |s.im| + 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im s
        have hre : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hs1_norm : ‖s - 1‖ ≤ |s.im| + 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
        have hre : |(s - 1).re| ≤ 2 := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
        linarith
      have hsq_ge1 : (1 : ℝ) ≤ (|s.im| + 2) ^ 2 := by nlinarith
      have htri : ‖s * (s - 1) * P.Λ₀ s + (NumberField.classNumber K : ℂ)‖ ≤
          (|s.im| + 2) ^ 2 * M₀ + (NumberField.classNumber K : ℝ) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 : ‖s‖ * ‖s - 1‖ ≤ (|s.im| + 2) ^ 2 := by
          rw [sq]; exact mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 (hM₀ s hs1 hs2) (norm_nonneg _) (by positivity)
        linarith
      have hcls : (NumberField.classNumber K : ℝ) ≤
          (NumberField.classNumber K : ℝ) * (|s.im| + 2) ^ 2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hsq_ge1
      have hcomb : ‖s * (s - 1) * P.Λ₀ s + (NumberField.classNumber K : ℂ)‖ ≤
          (M₀ + (NumberField.classNumber K : ℝ)) * (|s.im| + 2) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr (constJ_pos K)).le
      linarith
    have hpoly_exp : (|s.im| + 2) ^ 2 ≤ Real.exp (2 * |s.im|) := by
      have h1 : |s.im| + 2 ≤ Real.exp |s.im| := by
        have := Real.add_one_le_exp |s.im|
        have h2 : |s.im| ^ 2 / 2 + |s.im| + 1 ≤ Real.exp |s.im| := by
          have := Real.sum_le_exp_of_nonneg (abs_nonneg s.im) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this
          rw [← sq_abs s.im] at this; linarith
        nlinarith
      have hsq : (|s.im| + 2) ^ 2 ≤ (Real.exp |s.im|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hexp2 : Real.exp |s.im| ^ 2 = Real.exp (2 * |s.im|) := by
        rw [sq, ← Real.exp_add, ← two_mul]
      rwa [hexp2] at hsq
    have hG_norm := hCG s hs1 hs2 him
    have hexp_dom : Real.exp (A * |s.im|) ≤ Real.exp (A * Real.exp (1 * |s.im|)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [one_mul]; linarith [Real.add_one_le_exp |s.im|]
    have hcJ_pos := constJ_pos K
    calc ‖ξ s‖ * ‖invSGammaFactor K s‖
        ≤ ((constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) * (|s.im| + 2) ^ 2) *
            (C_G * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|)) :=
          mul_le_mul hxi_norm hG_norm (norm_nonneg _) (by positivity)
      _ ≤ M_tot * ((|s.im| + 2) ^ 2 *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|)) := by
          have h1 : (constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) * C_G ≤ M_tot := by
            dsimp only [M_tot]; nlinarith [hCG_pos]
          have hnn : 0 ≤ (|s.im| + 2) ^ 2 *
              Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|) := by positivity
          have := mul_le_mul_of_nonneg_right h1 hnn
          linarith
      _ ≤ M_tot * (Real.exp (2 * |s.im|) *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_nonneg _)) (by positivity)
      _ = M_tot * Real.exp (A * |s.im|) := by
          rw [← Real.exp_add]; congr 2; dsimp only [A]; ring
      _ ≤ M_tot * Real.exp (A * Real.exp (1 * |s.im|)) :=
          mul_le_mul_of_nonneg_left hexp_dom (by positivity)
  exact ⟨Z, ξ, ⟨hisZeta, hdiff_xi, hxi_eq, hfunc_eq, hstrip⟩⟩

end

end ArtinLayerB
end

section
-- DedekindExplicitFormula.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean 4.33.1 name for the product rule is logDeriv_mul. -/


/-!
# Target 1 Layer B (`ARTIN-B4`): ERH Dedekind Chebyshev Explicit Formula

Proves the ERH-conditional Dedekind Chebyshev error bound
`|psiDedekind K x - x| ≤ C₀ · √x · ([K : ℚ] · (log x)^4 + (log x)^3 · log |discr K|)`
for every number field `K` and every `x ≥ 2`, with an explicit universal constant `C₀`
independent of `K` and `x`, directly from `ERH.ExtendedRiemannHypothesis K` and
`HasConvexDedekindZeta K Z C` (or `HasCompletedDedekindZeta K Z ξ`):
1. Removable singularity `zetaReg K Z` holomorphic and nowhere zero on `{s | 1/2 < s.re}`.
2. Holomorphic logarithm on `ball (2 + t * I) (3 / 2)` via `DifferentiableOn.isExactOn_ball`.
3. Vertical logarithmic-derivative bound `‖logDeriv (zetaReg K Z) (σ + t * I)‖ ≤ C' / (σ - 1/2)^2`
   via `Complex.borelCaratheodory_zero` + `Complex.norm_deriv_le_div_of_mapsTo_ball`.
4. Exact 2nd-order Cesàro Mellin inversion identities (`mellinInv_mellin_eq`), 2nd finite
   difference `Δ2`, pole-free Cauchy rectangle shift to `σ = 1/2 + 1 / log x`
   (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), and two-regime tail bound.
-/



open Complex Filter MeasureTheory Metric NumberField Set
open scoped BigOperators Topology Interval

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Regularized Dedekind zeta `zetaReg K Z` on `{s | 1/2 < s.re}` -/

section RegularizedZeta

variable (K : Type*) [Field K] [NumberField K]

/-- Regularized Dedekind zeta `(s - 1) * Z s`, filled continuously at `s = 1` by the residue
`NumberField.dedekindZeta_residue K`. -/
def zetaReg (Z : ℂ → ℂ) (s : ℂ) : ℂ :=
  if s = 1 then (NumberField.dedekindZeta_residue K : ℂ) else (s - 1) * Z s

lemma zetaReg_of_ne_one (Z : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    zetaReg K Z s = (s - 1) * Z s := by simp only [zetaReg, hs, ↓reduceIte]

lemma zetaReg_one (Z : ℂ → ℂ) :
    zetaReg K Z 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
  simp only [zetaReg, ↓reduceIte]

/-- Under `HasConvexDedekindZeta K Z C`, `zetaReg K Z` is holomorphic on `{s | 1/2 < s.re}`
(removing the simple pole at `s = 1`). -/
theorem differentiableOn_zetaReg {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C) :
    DifferentiableOn ℂ (zetaReg K Z) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  -- First show differentiability at `s = 1` via `differentiableOn_update_limUnder_of_bddAbove`.
  have hdiff_compl : DifferentiableOn ℂ (fun s : ℂ => (s - 1) * Z s) (ball (1 : ℂ) (1 / 4) \ {1}) :=
    fun s hs =>
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (hconv.isZeta.1.differentiableAt
          (isOpen_compl_singleton.mem_nhds hs.2))).differentiableWithinAt
  have hbdd : BddAbove (norm ∘ (fun s : ℂ => (s - 1) * Z s) '' (ball (1 : ℂ) (1 / 4) \ {1})) := by
    set B : ℝ := Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
      (Module.finrank ℚ K : ℝ) * Real.log 3))
    refine ⟨B, ?_⟩
    rintro _ ⟨s, ⟨hs_ball, hs1⟩, rfl⟩
    simp only [Function.comp_apply]
    have hdist : ‖s - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using mem_ball.mp hs_ball
    have hre_sub : |s.re - 1| < 1 / 4 :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (s - 1)) hdist
    have him_sub : |s.im| < 1 / 4 :=
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (s - 1)) hdist
    have hlo : (1 / 2 : ℝ) ≤ s.re := by linarith [(abs_lt.mp hre_sub).1]
    have hhi : s.re ≤ 7 / 2 := by linarith [(abs_lt.mp hre_sub).2]
    calc ‖(s - 1) * Z s‖
        ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
            (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 2))) :=
          hconv.bound s hlo hhi hs1
      _ ≤ B := by
          refine Real.exp_le_exp.mpr ?_
          have hC := hconv.C_pos.le
          have hlog_le : Real.log (|s.im| + 2) ≤ Real.log 3 :=
            Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
          gcongr
  have hupd_diff : DifferentiableOn ℂ
      (Function.update (fun s : ℂ => (s - 1) * Z s) 1
        (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s)))
      (ball (1 : ℂ) (1 / 4)) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) hdiff_compl hbdd
  have hupd_at1 : DifferentiableAt ℂ
      (Function.update (fun s : ℂ => (s - 1) * Z s) 1
        (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s))) 1 :=
    hupd_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  -- Identify `limUnder (𝓝[≠] 1) ((s - 1) * Z s)` with `dedekindZeta_residue K`.
  have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s) =
      (NumberField.dedekindZeta_residue K : ℂ) := by
    let u := Function.update (fun s : ℂ => (s - 1) * Z s) 1
      (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s))
    have h1 : Tendsto (fun x : ℝ => u (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (u 1)) := by
      have hc := hupd_at1.continuousAt.tendsto
      have hofR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hc.comp hofR
    have h2 : Tendsto (fun x : ℝ => u (x : ℂ)) (𝓝[>] (1 : ℝ))
        (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
      refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      have hx1 : (x : ℂ) ≠ 1 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      simp only [u, Function.update_of_ne hx1]
      rw [hconv.isZeta.2 (x : ℂ) (by simpa using hx)]
    have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq := tendsto_nhds_unique h1 h2
    simpa [u] using heq
  have hdiff_at1 : DifferentiableAt ℂ (zetaReg K Z) 1 := by
    have heq : zetaReg K Z =
        Function.update (fun s : ℂ => (s - 1) * Z s) 1
          (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s)) := by
      ext s
      by_cases hs : s = 1
      · subst hs; simp [zetaReg, hlim_eq]
      · simp [zetaReg, hs]
    rw [heq]
    exact hupd_at1
  intro s _hs
  by_cases hs1 : s = 1
  · subst hs1; exact hdiff_at1.differentiableWithinAt
  · have hZat : DifferentiableAt ℂ Z s :=
      hconv.isZeta.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
    have hmul : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * Z w) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul hZat
    have hev : zetaReg K Z =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * Z w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
      have hw1 : w ≠ 1 := hw
      simp only [zetaReg, hw1, ↓reduceIte]
    exact (hmul.congr_of_eventuallyEq hev).differentiableWithinAt

lemma norm_zetaReg_le {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    {s : ℂ} (hlo : (1 / 2 : ℝ) ≤ s.re) (hhi : s.re ≤ 7 / 2) :
    ‖zetaReg K Z s‖ ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
      (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 2))) := by
  by_cases hs1 : s = 1
  · subst hs1
    have hcont : ContinuousAt (zetaReg K Z) 1 :=
      ((differentiableOn_zetaReg K hconv).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
    have htend_l : Tendsto (fun x : ℝ => ‖zetaReg K Z (x : ℂ)‖) (𝓝[>] (1 : ℝ))
        (𝓝 ‖zetaReg K Z 1‖) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (continuous_norm.continuousAt.tendsto.comp hcont.tendsto).comp h1
    have hle_ev : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
        ‖zetaReg K Z (x : ℂ)‖ ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ) * Real.log (|(1 : ℂ).im| + 2))) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
      have hx1 : (x : ℂ) ≠ 1 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith [hx.1]
      rw [zetaReg_of_ne_one K Z hx1]
      simpa using hconv.bound (x : ℂ) (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) hx1
    have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend_l hle_ev
  · rw [zetaReg_of_ne_one K Z hs1]
    exact hconv.bound s hlo hhi hs1

theorem zetaReg_ne_zero {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    zetaReg K Z s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [zetaReg_one]
    exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  · rw [zetaReg_of_ne_one K Z hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1)
      (isDedekindZeta_ne_zero_of_ERH K hconv.isZeta hERH hs hs1)

lemma logDeriv_zetaReg_eq_add {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    logDeriv (zetaReg K Z) s = (s - 1)⁻¹ + logDeriv Z s := by
  have hev : zetaReg K Z =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * Z w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
    have hw1 : w ≠ 1 := hw
    simp only [zetaReg, hw1, ↓reduceIte]
  have h1 := (logDeriv_congr_nhds hev).eq_of_nhds
  have hZat : DifferentiableAt ℂ Z s :=
    hconv.isZeta.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
  have hZne : Z s ≠ 0 := isDedekindZeta_ne_zero_of_ERH K hconv.isZeta hERH hs hs1
  rw [h1, logDeriv_mul (f := fun w : ℂ => w - 1) (g := Z) s (sub_ne_zero.mpr hs1) hZne
    (differentiableAt_id.sub (differentiableAt_const 1)) hZat]
  congr 1
  rw [logDeriv_apply]
  have hd : deriv (fun w : ℂ => w - 1) s = 1 :=
    (hasDerivAt_id s |>.sub_const (1 : ℂ)).deriv
  rw [hd, one_div]

/-! ### Part 2: Holomorphic logarithm on a disk and Borel-Carathéodory + Schwarz bound -/

/-- Any nonvanishing holomorphic function `f` on an open disk `ball c R` admits a holomorphic
logarithm `L` normalized by `L c = 0`, `HasDerivAt L (logDeriv f z) z`, and
`(L z).re = Real.log ‖f z‖ - Real.log ‖f c‖`. -/
theorem exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt L (logDeriv f z) z) ∧
      (∀ z ∈ ball c R, (L z).re = Real.log ‖f z‖ - Real.log ‖f c‖) := by
  have hld_diff : DifferentiableOn ℂ (logDeriv f) (ball c R) := by
    have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball c R) := hf.deriv isOpen_ball
    intro z hz
    have h1 := (hderiv_diff z hz).div (hf z hz) (hne z hz)
    exact h1.congr (fun w _ => logDeriv_apply f w) (logDeriv_apply f z)
  obtain ⟨L₀, hL₀⟩ := hld_diff.isExactOn_ball
  let L : ℂ → ℂ := fun z => L₀ z - L₀ c
  have hL_deriv : ∀ z ∈ ball c R, HasDerivAt L (logDeriv f z) z := fun z hz =>
    (hL₀ z hz).sub_const (L₀ c)
  have hq_const : ∀ z ∈ ball c R, f z * Complex.exp (-L z) = f c := by
    have hq_deriv : ∀ z ∈ ball c R, HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have hfz : HasDerivAt f (deriv f z) z :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hexp : HasDerivAt (fun w => Complex.exp (-L w))
          (Complex.exp (-L z) * (-logDeriv f z)) z :=
        ((hL_deriv z hz).neg).cexp
      have hmul := hfz.mul hexp
      have hzero : deriv f z * Complex.exp (-L z) +
          f z * (Complex.exp (-L z) * -logDeriv f z) = 0 := by
        rw [logDeriv_apply]
        have hfne := hne z hz
        field_simp
        ring
      rwa [hzero] at hmul
    intro z hz
    have heq := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (f := fun w => f w * Complex.exp (-L w))
      (fun w hw => (hq_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [(hq_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_ball.uniqueDiffWithinAt hw)]
        ext; simp)
      hz (mem_ball_self hR)
    simpa [L] using heq
  refine ⟨L, by simp [L], hL_deriv, fun z hz => ?_⟩
  have heq : f z = f c * Complex.exp (L z) := by
    have h1 := hq_const z hz
    calc f z = (f z * Complex.exp (-L z)) * Complex.exp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = f c * Complex.exp (L z) := by rw [h1]
  have hnorm : ‖f z‖ = ‖f c‖ * Real.exp (L z).re := by
    rw [heq, norm_mul, Complex.norm_exp]
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr (hne c (mem_ball_self hR))
  have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr (hne z hz)
  have hlog := congr_arg Real.log hnorm
  rw [Real.log_mul hfc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- **Borel-Carathéodory + Schwarz vertical bound on `logDeriv (zetaReg K Z)` under ERH**:
for all `1/2 < σ ≤ 2` and all `t : ℝ`,
`‖logDeriv (zetaReg K Z) (σ + t * I)‖ ≤ 48 * (C + 1) * (log |d_K| + n * log(|t|+2)) / (σ-1/2)^2`. -/
theorem norm_logDeriv_zetaReg_le {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) < σ) (hσ_hi : σ ≤ 2)
    (t : ℝ) :
    ‖logDeriv (zetaReg K Z) (σ + t * I)‖ ≤
      48 * (C + 1) * (Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ) * Real.log (|t| + 2)) / (σ - 1 / 2) ^ 2 := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))
  set D : ℝ := |(NumberField.discr K : ℝ)|
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  set c : ℂ := 2 + t * I
  set R : ℝ := 3 / 2
  have hball_sub : ball c R ⊆ {w : ℂ | (1 / 2 : ℝ) < w.re} := by
    intro w hw
    have hdist : ‖w - c‖ < 3 / 2 := by simpa [dist_eq_norm, R] using mem_ball.mp hw
    have hre : |w.re - 2| < 3 / 2 := by
      have h1 := Complex.abs_re_le_norm (w - c)
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist
    simp only [Set.mem_ofPred_eq]
    linarith [(abs_lt.mp hre).1]
  obtain ⟨L, hLc, hL_deriv, hL_re⟩ := exists_holomorphic_log_on_ball (by norm_num : (0 : ℝ) < R)
    ((differentiableOn_zetaReg K hconv).mono hball_sub)
    (fun w hw => zetaReg_ne_zero K hconv hERH (hball_sub hw))
  -- Lower bound `‖zetaReg K Z c‖ ≥ exp (-n)` at `c = 2 + t * I`.
  have hc_ne1 : c ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp [c] at this
  have hfc_lb : Real.exp (-n) ≤ ‖zetaReg K Z c‖ := by
    rw [zetaReg_of_ne_one K Z hc_ne1, norm_mul, hconv.isZeta.2 c (by simp [c])]
    have hcm1 : (1 : ℝ) ≤ ‖c - 1‖ := by
      have hre : (c - 1).re = 1 := by simp [c]; norm_num
      have := Complex.abs_re_le_norm (c - 1)
      rw [hre] at this; simpa using this
    calc Real.exp (-n) = 1 * Real.exp (-n) := (one_mul _).symm
      _ ≤ ‖c - 1‖ * ‖NumberField.dedekindZeta K c‖ :=
        mul_le_mul hcm1 (norm_dedekindZeta_ge_exp_neg_finrank K t) (by positivity) (norm_nonneg _)
  have hlog_fc : -Real.log ‖zetaReg K Z c‖ ≤ n := by
    have h := Real.log_le_log (Real.exp_pos (-n)) hfc_lb
    rw [Real.log_exp] at h
    linarith
  -- Upper bound `(L w).re ≤ M` on `ball c R`.
  set M : ℝ := 2 * (C + 1) * (Real.log D + n * Real.log (|t| + 2))
  have hM_pos : 0 < M := by
    have hC := hconv.C_pos
    have : 0 < Real.log D + n * Real.log (|t| + 2) := by nlinarith
    positivity
  have hL_re_le : ∀ w ∈ ball c R, (L w).re ≤ M := by
    intro w hw
    have hdist : ‖w - c‖ < 3 / 2 := by simpa [dist_eq_norm, R] using mem_ball.mp hw
    have hre : |w.re - 2| < 3 / 2 := by
      have h1 := Complex.abs_re_le_norm (w - c)
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist
    have him : |w.im - t| < 3 / 2 := by
      have h1 := Complex.abs_im_le_norm (w - c)
      have h2 : (w - c).im = w.im - t := by simp [c]
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist
    have hlo : (1 / 2 : ℝ) ≤ w.re := by linarith [(abs_lt.mp hre).1]
    have hhi : w.re ≤ 7 / 2 := by linarith [(abs_lt.mp hre).2]
    have hfw_pos : 0 < ‖zetaReg K Z w‖ :=
      norm_pos_iff.mpr (zetaReg_ne_zero K hconv hERH (hball_sub hw))
    have hlog_fw : Real.log ‖zetaReg K Z w‖ ≤
        C * (Real.log D + n * Real.log (|w.im| + 2)) := by
      have h := Real.log_le_log hfw_pos (norm_zetaReg_le K hconv hlo hhi)
      rwa [Real.log_exp] at h
    have hwim_le : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + |w.im - t| := by
        have := abs_sub_abs_le_abs_sub w.im t; linarith
      linarith [abs_nonneg t]
    have hlog_wim : Real.log (|w.im| + 2) ≤ 2 * Real.log (|t| + 2) := by
      have h1 : Real.log (|w.im| + 2) ≤ Real.log (2 * (|t| + 2)) :=
        Real.log_le_log (by linarith [abs_nonneg w.im]) hwim_le
      rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg t])] at h1
      have h2 : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      linarith
    have hC := hconv.C_pos.le
    rw [hL_re w hw]
    have h1 : Real.log ‖zetaReg K Z w‖ ≤ C * (Real.log D + 2 * n * Real.log (|t| + 2)) := by
      calc Real.log ‖zetaReg K Z w‖
          ≤ C * (Real.log D + n * Real.log (|w.im| + 2)) := hlog_fw
        _ ≤ C * (Real.log D + n * (2 * Real.log (|t| + 2))) := by gcongr
        _ = C * (Real.log D + 2 * n * Real.log (|t| + 2)) := by ring
    have hn_le : n ≤ 2 * n * Real.log (|t| + 2) := by nlinarith
    nlinarith
  -- Apply `Complex.borelCaratheodory_zero` to `z ↦ L (c + z)` on `ball 0 R`.
  have hBC : ∀ w ∈ ball c R, ‖L w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := by
    intro w hw
    have hdiff_shift : DifferentiableOn ℂ (fun z => L (c + z)) (ball 0 R) := by
      intro z hz
      have hmem : c + z ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hz
      exact ((hL_deriv (c + z) hmem).comp z
        ((hasDerivAt_id z).const_add c)).differentiableAt.differentiableWithinAt
    have hmaps : Set.MapsTo (fun z => L (c + z)) (ball 0 R) {z : ℂ | z.re ≤ M} := by
      intro z hz
      exact hL_re_le (c + z) (by simpa [mem_ball, dist_eq_norm] using hz)
    have hzw : w - c ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := Complex.borelCaratheodory_zero hM_pos hdiff_shift hmaps (by norm_num) hzw
      (by simpa using hLc)
    simpa [add_sub_cancel] using h
  -- Apply Schwarz's derivative bound `norm_deriv_le_div_of_mapsTo_ball` on `ball s δ`.
  set s : ℂ := σ + t * I
  set δ : ℝ := (σ - 1 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hsc : ‖s - c‖ = 2 - σ := by
    have h1 : s - c = ((σ - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s, c]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hsub_s : ball s δ ⊆ ball c R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have htri : ‖w - c‖ ≤ ‖w - s‖ + ‖s - c‖ := by
      have : w - c = (w - s) + (s - c) := by ring
      rw [this]; exact norm_add_le _ _
    dsimp only [R, δ] at *; linarith [hsc]
  have hL_on_s : ∀ w ∈ ball s δ, ‖L w‖ ≤ 3 * M / δ := by
    intro w hw
    have hwc_ball := hsub_s hw
    have hwc_lt : ‖w - c‖ < R - δ := by
      rw [mem_ball, dist_eq_norm] at hw
      have htri : ‖w - c‖ ≤ ‖w - s‖ + ‖s - c‖ := by
        have : w - c = (w - s) + (s - c) := by ring
        rw [this]; exact norm_add_le _ _
      dsimp only [R, δ] at *; linarith [hsc]
    have hden_gt : δ < R - ‖w - c‖ := by linarith
    calc ‖L w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := hBC w hwc_ball
      _ ≤ 2 * M * R / δ := by
          have h1 : 2 * M * ‖w - c‖ ≤ 2 * M * R := by nlinarith [mem_ball.mp hwc_ball]
          have h2 : 2 * M * ‖w - c‖ / (R - ‖w - c‖) ≤ 2 * M * R / (R - ‖w - c‖) :=
            div_le_div_of_nonneg_right h1 (by linarith)
          exact h2.trans (div_le_div_of_nonneg_left (by positivity) hδ_pos hden_gt.le)
      _ = 3 * M / δ := by simp only [R]; ring
  have hmaps_s : Set.MapsTo L (ball s δ) (closedBall (L s) (6 * M / δ)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hL_on_s w hw
    have h2 := hL_on_s s (mem_ball_self hδ_pos)
    calc ‖L w - L s‖ ≤ ‖L w‖ + ‖L s‖ := norm_sub_le _ _
      _ ≤ 3 * M / δ + 3 * M / δ := add_le_add h1 h2
      _ = 6 * M / δ := by ring
  have hdiff_L_s : DifferentiableOn ℂ L (ball s δ) := fun w hw =>
    (hL_deriv w (hsub_s hw)).differentiableAt.differentiableWithinAt
  have hschwarz := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_L_s hmaps_s hδ_pos
  have hderiv_eq : deriv L s = logDeriv (zetaReg K Z) s :=
    (hL_deriv s (hsub_s (mem_ball_self hδ_pos))).deriv
  rw [hderiv_eq] at hschwarz
  calc ‖logDeriv (zetaReg K Z) s‖ ≤ (6 * M / δ) / δ := hschwarz
    _ = 48 * (C + 1) * (Real.log D + n * Real.log (|t| + 2)) / (σ - 1 / 2) ^ 2 := by
        simp only [M, δ]
        field_simp
        ring

end RegularizedZeta

/-! ### Part 3: Exact 2nd-order Cesàro Mellin inversion identities (`σ = 2`) -/

section MellinCesaro

/-- Rational 2nd-order Cesàro Mellin kernel `(s * (s + 1) * (s + 2))⁻¹`. -/
def ker3 (s : ℂ) : ℂ :=
  (s * (s + 1) * (s + 2))⁻¹

lemma norm_ker3_le {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re) :
    ‖ker3 s‖ ≤ 1 / ((1 / 2 : ℝ) * (1 + s.im ^ 2)) := by
  unfold ker3
  rw [norm_inv, norm_mul, norm_mul, one_div]
  have hs0 : (1 / 2 : ℝ) ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [abs_of_nonneg (by linarith)] at this
    exact hre.trans this
  have hs1 : Real.sqrt (1 + s.im ^ 2) ≤ ‖s + 1‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith
  have hs2 : Real.sqrt (1 + s.im ^ 2) ≤ ‖s + 2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
    nlinarith
  have hprod : (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
    have hsq : 1 + s.im ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
      calc 1 + s.im ^ 2 = Real.sqrt (1 + s.im ^ 2) * Real.sqrt (1 + s.im ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ ‖s + 1‖ * ‖s + 2‖ := mul_le_mul hs1 hs2 (by positivity) (norm_nonneg _)
    calc (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s‖ * (‖s + 1‖ * ‖s + 2‖) :=
          mul_le_mul hs0 hsq (by positivity) (norm_nonneg _)
      _ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by ring
  exact inv_anti₀ (by positivity) hprod

private lemma integral_Ioc_zero_one_cpow {w : ℂ} (hw : -1 < w.re) :
    (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ w) = (w + 1)⁻¹ := by
  have h1 : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ w) =
      ((1 : ℂ) ^ (w + 1) - (0 : ℂ) ^ (w + 1)) / (w + 1) :=
    integral_cpow (Or.inl hw)
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  have hw1 : w + 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have h0 : (0 : ℂ) ^ (w + 1) = 0 := Complex.zero_cpow hw1
  rw [h0, Complex.one_cpow, sub_zero, one_div] at h1
  exact h1

/-- Exact Mellin inversion of `ker3`:
`mellinInv 2 ker3 y = if y < 1 then ((1 - y)^2 / 2 : ℂ) else 0` for all `y > 0`. -/
theorem mellinInv_ker3 {y : ℝ} (hy : 0 < y) :
    mellinInv 2 ker3 y = if y < 1 then (((1 - y) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
  let φ : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then (((1 - t) ^ 2 / 2 : ℝ) : ℂ) else 0
  have hφ_eq_y : φ y = if y < 1 then (((1 - y) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
    simp [φ, Set.mem_Ioo, hy]
  rw [← hφ_eq_y]
  have hmellin_eq : ∀ s : ℂ, 0 < s.re → mellin φ s = ker3 s := by
    intro s hs
    have hsplit : mellin φ s = ∫ t : ℝ in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ) := by
      unfold mellin
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hzero : ∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • φ t =
          ∫ t : ℝ in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
        congr 1; ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · have ht0 : t ∈ Ioi (0 : ℝ) := ht.1
          rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
          simp only [φ, ht, ↓reduceIte, smul_eq_mul]
        · by_cases ht0 : t ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]
            simp only [φ, ht, ↓reduceIte, smul_zero]
          · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
      exact hzero
    rw [hsplit]
    have hexp : ∀ t ∈ Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) - 2 * (t : ℂ) ^ s + (t : ℂ) ^ (s + 1)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      have hp1 : (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0, sub_add_cancel]
      have hp2 : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (s + 1) := by
        rw [sq, ← mul_assoc, hp1]
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0]
      push_cast
      linear_combination (1 / 2 : ℂ) * (-2 * hp1 + hp2)
    rw [setIntegral_congr_fun measurableSet_Ioc hexp, integral_const_mul]
    have hi0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ s) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by linarith)).1
    have hi2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi01 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) - 2 * (t : ℂ) ^ s) (Ioc 0 1) :=
      hi0.sub (hi1.const_mul 2)
    rw [integral_add hi01 hi2, integral_sub hi0 (hi1.const_mul 2),
      integral_const_mul, integral_Ioc_zero_one_cpow (by simp; linarith),
      integral_Ioc_zero_one_cpow (by linarith), integral_Ioc_zero_one_cpow (by simp; linarith)]
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs2 : s + 2 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    unfold ker3
    rw [sub_add_cancel, show s + 1 + 1 = s + 2 by ring]
    field_simp
    ring
  have hcongr : mellinInv 2 ker3 y = mellinInv 2 (mellin φ) y := by
    unfold mellinInv
    congr 2
    ext t
    simp only [Complex.ofReal_ofNat]
    rw [hmellin_eq (2 + t * I) (by simp)]
  rw [hcongr]
  refine mellinInv_mellin_eq 2 φ hy ?_ ?_ ?_
  · -- `MellinConvergent φ 2`
    unfold MellinConvergent
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ))
        (Icc 0 1) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      have : (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1)) = fun t : ℝ => (t : ℂ) := by
        ext t; norm_num
      rw [this]; fun_prop
    have hint_Ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ioo 0 1) := by
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht => ?_)
        measurableSet_Ioo
      simp only [φ, ht, ↓reduceIte, smul_eq_mul]
    have hzero : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ici 1) := by
      refine (integrableOn_zero (s := Ici (1 : ℝ))).congr_fun (fun t ht => ?_) measurableSet_Ici
      have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr ht h.2
      simp only [φ, hnot, ↓reduceIte, smul_zero]
    have hunion : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h; by_cases h1 : t < 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hunion]
    exact hint_Ioc.union hzero
  · -- `VerticalIntegrable (mellin φ) 2`
    unfold VerticalIntegrable
    have hdom : Integrable (fun t : ℝ => (1 / ((1 / 2 : ℝ) * (1 + t ^ 2)))) := by
      have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using h1.const_mul (2 : ℝ)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hcont : Continuous (fun t : ℝ => ker3 (2 + t * I)) := by
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      have heq : (fun t : ℝ => mellin φ (((2 : ℝ) : ℂ) + t * I)) =
          fun t : ℝ => ker3 (2 + t * I) := by
        ext t; simp only [Complex.ofReal_ofNat]; exact hmellin_eq (2 + t * I) (by simp)
      rw [heq]; exact hcont.aestronglyMeasurable
    · simp only [Complex.ofReal_ofNat]
      rw [hmellin_eq (2 + t * I) (by simp)]
      simpa using norm_ker3_le (s := 2 + t * I) (by simp; norm_num)
  · -- `ContinuousAt φ y` for `y > 0`
    rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hev : φ =ᶠ[𝓝 y] fun t : ℝ => (((1 - t) ^ 2 / 2 : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hy, hy1⟩] with t ht
        simp only [φ, ht, ↓reduceIte]
      exact (Continuous.continuousAt (by fun_prop)).congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (Real.sqrt (2 * ε)),
        lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
        fun t ht => ?_⟩
      have ht_dist : |t - 1| < min (1 / 2) (Real.sqrt (2 * ε)) := by simpa [Real.dist_eq] using ht
      have hφ1 : φ 1 = 0 := by simp [φ]
      rw [hφ1, dist_zero_right]
      by_cases hmem : t ∈ Ioo (0 : ℝ) 1
      · have hnn : (0 : ℝ) ≤ (1 - t) ^ 2 / 2 := by positivity
        simp only [φ, hmem, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hnn]
        have hlt : |1 - t| < Real.sqrt (2 * ε) := by
          rw [abs_sub_comm]; exact lt_of_lt_of_le ht_dist (min_le_right _ _)
        have hneg : -Real.sqrt (2 * ε) < |1 - t| := by
          linarith [abs_nonneg (1 - t), Real.sqrt_nonneg (2 * ε)]
        have hsq : (1 - t) ^ 2 < 2 * ε := by
          calc (1 - t) ^ 2 = |1 - t| ^ 2 := (sq_abs _).symm
            _ < (Real.sqrt (2 * ε)) ^ 2 := sq_lt_sq' hneg hlt
            _ = 2 * ε := Real.sq_sqrt (by positivity)
        linarith
      · simp only [φ, hmem, ↓reduceIte, norm_zero, hε]
    · have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy1] with t ht
        have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt ht) h.2
        simp only [φ, hnot, ↓reduceIte]
      exact continuousAt_const.congr hev.symm

/-- Exact Mellin inversion of the pole term `(s - 1)⁻¹ * ker3 s`:
`mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) y = if y < 1 then (1 - y)^3 / (6 * y) else 0`. -/
theorem mellinInv_ker3_mainTerm {y : ℝ} (hy : 0 < y) :
    mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) y =
      if y < 1 then (((1 - y) ^ 3 / (6 * y) : ℝ) : ℂ) else 0 := by
  let φ : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) else 0
  have hφ_eq_y : φ y = if y < 1 then (((1 - y) ^ 3 / (6 * y) : ℝ) : ℂ) else 0 := by
    simp [φ, Set.mem_Ioo, hy]
  rw [← hφ_eq_y]
  have hmellin_eq : ∀ s : ℂ, 1 < s.re → mellin φ s = (s - 1)⁻¹ * ker3 s := by
    intro s hs
    have hsplit : mellin φ s = ∫ t : ℝ in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) := by
      unfold mellin
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have ht0 : t ∈ Ioi (0 : ℝ) := ht.1
        rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
        simp only [φ, ht, ↓reduceIte, smul_eq_mul]
      · by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]
          simp only [φ, ht, ↓reduceIte, smul_zero]
        · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
    rw [hsplit]
    have hexp : ∀ t ∈ Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) =
        (1 / 6 : ℂ) * ((t : ℂ) ^ (s - 2) - 3 * (t : ℂ) ^ (s - 1) +
          3 * (t : ℂ) ^ s - (t : ℂ) ^ (s + 1)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      have htm1 : (t : ℂ) ^ (s - 1) / (t : ℂ) = (t : ℂ) ^ (s - 2) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg_one (t : ℂ), ← Complex.cpow_add _ _ ht0]
        congr 1; ring
      have hp1 : (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0, sub_add_cancel]
      have hp2 : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (s + 1) := by
        rw [sq, ← mul_assoc, hp1]
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0]
      push_cast
      rw [← htm1, ← hp1, ← hp2]
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hexp, integral_const_mul]
    have hi_m2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi_m1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ s) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by linarith)).1
    have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi_a : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2) - 3 * (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      hi_m2.sub (hi_m1.const_mul 3)
    have hi_b : IntegrableOn (fun t : ℝ =>
        (t : ℂ) ^ (s - 2) - 3 * (t : ℂ) ^ (s - 1) + 3 * (t : ℂ) ^ s) (Ioc 0 1) :=
      hi_a.add (hi0.const_mul 3)
    rw [integral_sub hi_b hi1, integral_add hi_a (hi0.const_mul 3),
      integral_sub hi_m2 (hi_m1.const_mul 3), integral_const_mul, integral_const_mul,
      integral_Ioc_zero_one_cpow (by simp; linarith),
      integral_Ioc_zero_one_cpow (by simp; linarith),
      integral_Ioc_zero_one_cpow (by linarith),
      integral_Ioc_zero_one_cpow (by simp; linarith)]
    have hsm1 : s - 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs2 : s + 2 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    unfold ker3
    rw [show s - 2 + 1 = s - 1 by ring, sub_add_cancel, show s + 1 + 1 = s + 2 by ring]
    field_simp
    ring
  have hcongr : mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) y = mellinInv 2 (mellin φ) y := by
    unfold mellinInv
    congr 2
    ext t
    simp only [Complex.ofReal_ofNat]
    rw [hmellin_eq (2 + t * I) (by simp)]
  rw [hcongr]
  refine mellinInv_mellin_eq 2 φ hy ?_ ?_ ?_
  · unfold MellinConvergent
    have hcont : ContinuousOn (fun t : ℝ => (((1 - t) ^ 3 / 6 : ℝ) : ℂ)) (Icc 0 1) := by fun_prop
    have hint_Ioo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ioo 0 1) := by
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht => ?_)
        measurableSet_Ioo
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      simp only [φ, ht, ↓reduceIte, smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
      push_cast
      field_simp
    have hzero : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ici 1) := by
      refine (integrableOn_zero (s := Ici (1 : ℝ))).congr_fun (fun t ht => ?_) measurableSet_Ici
      have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr ht h.2
      simp only [φ, hnot, ↓reduceIte, smul_zero]
    have hunion : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h; by_cases h1 : t < 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hunion]
    exact hint_Ioo.union hzero
  · unfold VerticalIntegrable
    have hdom : Integrable (fun t : ℝ => (1 / ((1 / 2 : ℝ) * (1 + t ^ 2)))) := by
      have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using h1.const_mul (2 : ℝ)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hcont : Continuous (fun t : ℝ => ((2 + t * I) - 1)⁻¹ * ker3 (2 + t * I)) := by
        unfold ker3
        refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
          (Continuous.inv₀ (by fun_prop) fun t => ?_)
        · intro h; have := congr_arg Complex.re h; simp at this; norm_num at this
        · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
            (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      have heq : (fun t : ℝ => mellin φ (((2 : ℝ) : ℂ) + t * I)) =
          fun t : ℝ => ((2 + t * I) - 1)⁻¹ * ker3 (2 + t * I) := by
        ext t; simp only [Complex.ofReal_ofNat]; exact hmellin_eq (2 + t * I) (by simp)
      rw [heq]; exact hcont.aestronglyMeasurable
    · simp only [Complex.ofReal_ofNat]
      rw [hmellin_eq (2 + t * I) (by simp), norm_mul, norm_inv]
      have hge1 : (1 : ℝ) ≤ ‖(2 + t * I) - 1‖ := by
        have := Complex.abs_re_le_norm ((2 + t * I) - 1)
        have hre : ((2 + t * I) - 1).re = 1 := by simp; norm_num
        rw [hre] at this; simpa using this
      calc ‖(2 + t * I) - 1‖⁻¹ * ‖ker3 (2 + t * I)‖
          ≤ 1 * ‖ker3 (2 + t * I)‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge1) (norm_nonneg _)
        _ = ‖ker3 (2 + t * I)‖ := one_mul _
        _ ≤ 1 / ((1 / 2 : ℝ) * (1 + t ^ 2)) := by
            simpa using norm_ker3_le (s := 2 + t * I) (by simp; norm_num)
  · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hev : φ =ᶠ[𝓝 y] fun t : ℝ => (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hy, hy1⟩] with t ht
        simp only [φ, ht, ↓reduceIte]
      have hc : ContinuousAt (fun t : ℝ => (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ)) y := by
        refine Complex.continuous_ofReal.continuousAt.comp ?_
        exact ((continuousAt_const.sub continuousAt_id).pow 3).div
          (continuousAt_const.mul continuousAt_id) (by positivity)
      exact hc.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (Real.sqrt (3 * ε)),
        lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
        fun t ht => ?_⟩
      have ht_dist : |t - 1| < min (1 / 2) (Real.sqrt (3 * ε)) := by simpa [Real.dist_eq] using ht
      have hφ1 : φ 1 = 0 := by simp [φ]
      rw [hφ1, dist_zero_right]
      by_cases hmem : t ∈ Ioo (0 : ℝ) 1
      · have ht_lo : (1 / 2 : ℝ) < t := by
          have := lt_of_lt_of_le ht_dist (min_le_left _ _)
          linarith [(abs_lt.mp this).1]
        have h1mt_nonneg : 0 ≤ 1 - t := by linarith [hmem.2]
        have h1mt_le1 : 1 - t ≤ 1 := by linarith [hmem.1]
        have hnn : (0 : ℝ) ≤ (1 - t) ^ 3 / (6 * t) := by positivity
        simp only [φ, hmem, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hnn]
        have hlt : |1 - t| < Real.sqrt (3 * ε) := by
          rw [abs_sub_comm]; exact lt_of_lt_of_le ht_dist (min_le_right _ _)
        have hneg : -Real.sqrt (3 * ε) < |1 - t| := by
          linarith [abs_nonneg (1 - t), Real.sqrt_nonneg (3 * ε)]
        have hsq : (1 - t) ^ 2 < 3 * ε := by
          calc (1 - t) ^ 2 = |1 - t| ^ 2 := (sq_abs _).symm
            _ < (Real.sqrt (3 * ε)) ^ 2 := sq_lt_sq' hneg hlt
            _ = 3 * ε := Real.sq_sqrt (by positivity)
        have hcube : (1 - t) ^ 3 ≤ (1 - t) ^ 2 := by nlinarith
        have hden : (3 : ℝ) < 6 * t := by linarith
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      · simp only [φ, hmem, ↓reduceIte, norm_zero, hε]
    · have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy1] with t ht
        have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt ht) h.2
        simp only [φ, hnot, ↓reduceIte]
      exact continuousAt_const.congr hev.symm

end MellinCesaro

/-! ### Part 4: Second-order Cesàro sum, 2nd finite difference, and contour shift -/

section ExplicitFormula

variable (K : Type*) [Field K] [NumberField K]

/-- Second-order Cesàro Chebyshev sum `ψ₂(K, x) = (1 / 2) ∑_{n < x} Λ_K(n) * (x - n)^2`. -/
def psi2 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n * (x - n) ^ 2

/-- Second finite difference of `ker3`:
`diffKernel x s = ((x + 2)^(s + 2) - 2 * (x + 1)^(s + 2) + x^(s + 2)) * ker3 s`. -/
def diffKernel (x : ℝ) (s : ℂ) : ℂ :=
  (((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)) * ker3 s

lemma psi2_eq_integral {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z) {x : ℝ} (hx : 0 < x) :
    ((psi2 K x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv Z (2 + y * I)) * (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  -- On `Re s = 2`, `-logDeriv Z s = LSeries Λ_K s = ∑' n, LSeries.term Λ_K s n`.
  have hld : ∀ y : ℝ, -logDeriv Z (2 + y * I) =
      ∑' n : ℕ, LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 + y * I) n := by
    intro y
    have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : Z =ᶠ[𝓝 (2 + y * I)] NumberField.dedekindZeta K := by
      filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 + y * I).re)] with w hw
      exact hZ.2 w hw
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_dedekindZeta_eq_neg_LSeries K (by simp : (1 : ℝ) < (2 + y * I).re), neg_neg]
    rfl
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 + y * I) n *
      (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)
  have hker_int : Integrable (fun y : ℝ => ‖ker3 (2 + y * I)‖) := by
    have hdom : Integrable (fun y : ℝ => (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using
        (integrable_inv_one_add_sq.const_mul (2 : ℝ))
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hcont : Continuous (fun y : ℝ => ‖ker3 (2 + y * I)‖) := by
        refine continuous_norm.comp ?_
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using norm_ker3_le (s := 2 + y * I) (by simp; norm_num)
  have hF_norm : ∀ n y, ‖F n y‖ =
      (if n = 0 then 0 else dedekindVonMangoldt K n * (n : ℝ) ^ (-2 : ℝ)) *
        x ^ (4 : ℝ) * ‖ker3 (2 + y * I)‖ := by
    intro n y
    simp only [F, norm_mul]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (dedekindVonMangoldt_nonneg K n),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
      norm_num
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have hcont : Continuous (F n) := by
      by_cases hn : n = 0
      · simp [F, hn]; exact continuous_const
      · have h1 : Continuous (fun y : ℝ =>
            LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 + y * I) n) := by
          simp only [LSeries.term_of_ne_zero hn]
          refine continuous_const.div ?_ (fun y => Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Nat.cast_ne_zero.mpr hn)))
          exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
        have h2 : Continuous (fun y : ℝ => (x : ℂ) ^ ((2 + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hx0)
        have h3 : Continuous (fun y : ℝ => ker3 (2 + y * I)) := by
          unfold ker3
          refine Continuous.inv₀ (by fun_prop) fun t => ?_
          refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
            (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
        exact (h1.mul h2).mul h3
    refine (hker_int.const_mul
      ((if n = 0 then 0 else dedekindVonMangoldt K n * (n : ℝ) ^ (-2 : ℝ)) * x ^ (4 : ℝ))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [hF_norm n y, mul_assoc]
  have hF_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖F n y‖) := by
    have hS2 : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else dedekindVonMangoldt K n * (n : ℝ) ^ (-2 : ℝ)) := by
      have hL := (lSeriesSummable_dedekindVonMangoldt K (s := (2 : ℂ)) (by simp)).norm
      refine hL.congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (dedekindVonMangoldt_nonneg K n),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.re_ofNat,
          Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    have hconst := (hS2.mul_right (x ^ (4 : ℝ))).mul_right (∫ y : ℝ, ‖ker3 (2 + y * I)‖)
    refine hconst.congr fun n => ?_
    simp_rw [hF_norm n, integral_const_mul]
  have hswap : ∫ y : ℝ, (-logDeriv Z (2 + y * I)) * (x : ℂ) ^ ((2 + y * I) + 2) *
      ker3 (2 + y * I) = ∑' n : ℕ, ∫ y : ℝ, F n y := by
    have hpt : (fun y : ℝ => (-logDeriv Z (2 + y * I)) * (x : ℂ) ^ ((2 + y * I) + 2) *
        ker3 (2 + y * I)) = fun y : ℝ => ∑' n : ℕ, F n y := by
      ext y
      rw [hld y, ← tsum_mul_right, ← tsum_mul_right]
    rw [hpt, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  rw [hswap, Complex.real_smul, ← tsum_mul_left]
  simp_rw [← Complex.real_smul]
  -- Evaluate each `n`-th term via `mellinInv_ker3` at `y = n / x`!
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F n y) =
      if (n : ℝ) < x then (((1 / 2 : ℝ) * (dedekindVonMangoldt K n * (x - n) ^ 2) : ℝ) : ℂ)
      else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [F, LSeries.term_zero, zero_mul, integral_zero, smul_zero, Nat.cast_zero, hx,
        ↓reduceIte, dedekindVonMangoldt_zero, zero_mul, mul_zero, Complex.ofReal_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnx_pos : 0 < (n : ℝ) / x := div_pos hn_pos hx
      have hterm_eq : (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F n y) =
          (dedekindVonMangoldt K n : ℂ) * (x : ℂ) ^ 2 * mellinInv 2 ker3 ((n : ℝ) / x) := by
        unfold mellinInv
        rw [Complex.real_smul, Complex.real_smul]
        conv_rhs =>
          rw [← mul_assoc, mul_comm ((dedekindVonMangoldt K n : ℂ) * (x : ℂ) ^ 2),
            mul_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [F, LSeries.term_of_ne_zero hn, smul_eq_mul]
        set s : ℂ := 2 + y * I
        have hcpow : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s / (n : ℂ) ^ s := by
          have hn0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          have hnx0 : (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx_pos.ne'
          rw [Complex.cpow_def_of_ne_zero hnx0, Complex.cpow_def_of_ne_zero hx0,
            Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast n,
            ← Complex.ofReal_log hnx_pos.le, ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hn_pos.le, Real.log_div hn_pos.ne' hx.ne',
            ← Complex.exp_sub]
          congr 1; push_cast; ring
        have hx2 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ 2 * (x : ℂ) ^ s := by
          rw [Complex.cpow_add _ _ hx0, Complex.cpow_two, mul_comm]
        simp only [Complex.ofReal_ofNat]
        rw [hcpow, hx2]
        ring
      rw [hterm_eq, mellinInv_ker3 hnx_pos]
      have hlt_iff : (n : ℝ) / x < 1 ↔ (n : ℝ) < x := div_lt_one hx
      simp only [hlt_iff]
      split_ifs with hlt
      · push_cast
        have hx0c : (x : ℂ) ≠ 0 := hx0
        field_simp
      · simp
  simp_rw [hterm_eval]
  rw [tsum_eq_sum (s := Finset.range ⌈x⌉₊) (fun n hn => by
    have hge : x ≤ (n : ℝ) := by
      have : ⌈x⌉₊ ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      exact (Nat.le_ceil x).trans (by exact_mod_cast this)
    simp [not_lt.mpr hge])]
  unfold psi2
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  simp [hlt]

lemma mainTerm_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    (((x - 1) ^ 3 / 6 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, ((2 + y * I) - 1)⁻¹ * (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hinv_pos : 0 < 1 / x := one_div_pos.mpr hx_pos
  have h1 := mellinInv_ker3_mainTerm hinv_pos
  have hmul : (x : ℂ) ^ 2 * mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) (1 / x) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, ((2 + y * I) - 1)⁻¹ * (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
    unfold mellinInv
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm ((x : ℂ) ^ 2),
      mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Complex.ofReal_ofNat]
    set s : ℂ := 2 + y * I
    have hcpow : ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
      have hinv0 : ((1 / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hinv_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hinv0, Complex.cpow_def_of_ne_zero hx0,
        ← Complex.ofReal_log hinv_pos.le, ← Complex.ofReal_log hx_pos.le,
        one_div, Real.log_inv]
      congr 1; push_cast; ring
    have hx2 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ 2 * (x : ℂ) ^ s := by
      rw [Complex.cpow_add _ _ hx0, Complex.cpow_two, mul_comm]
    simp only [smul_eq_mul, hcpow, hx2]
    ring
  rw [← hmul, h1]
  by_cases hgt : 1 < x
  · have hlt1 : 1 / x < 1 := (div_lt_one hx_pos).mpr hgt
    simp only [hlt1, ↓reduceIte]
    push_cast
    field_simp
  · have hx1 : x = 1 := le_antisymm (not_lt.mp hgt) hx
    subst hx1
    simp

/-- Exact integral formula for the 2nd finite difference `Δ₂ ψ₂(K, x) - x` on `Re s = 2`. -/
theorem diff2_psi2_sub_eq_integral {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 1 ≤ x) :
    ((psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) * diffKernel x (2 + y * I) := by
  have hpoly : ((x + 2 - 1) ^ 3 / 6 - 2 * ((x + 1 - 1) ^ 3 / 6) + (x - 1) ^ 3 / 6 : ℝ) = x := by
    ring
  have hI_int : ∀ u : ℝ, 0 < u →
      Integrable (fun y : ℝ =>
        (-logDeriv Z (2 + y * I)) * (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) := by
    intro u hu
    have hZ_bdd : ∀ y : ℝ, ‖logDeriv Z (2 + y * I)‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 : ℂ) n‖ := by
      intro y
      have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hev : Z =ᶠ[𝓝 (2 + y * I)] NumberField.dedekindZeta K := by
        filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 + y * I).re)] with w hw
        exact hconv.isZeta.2 w hw
      rw [(logDeriv_congr_nhds hev).eq_of_nhds,
        logDeriv_dedekindZeta_eq_neg_LSeries K (by simp : (1 : ℝ) < (2 + y * I).re), norm_neg]
      unfold LSeries
      have hS := lSeriesSummable_dedekindVonMangoldt K (s := (2 + y * I)) (by simp)
      refine (norm_tsum_le_tsum_norm hS.norm).trans ?_
      refine le_of_eq (tsum_congr fun n => ?_)
      by_cases hn : n = 0
      · simp [hn]
      · simp [LSeries.term_of_ne_zero hn,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    set B := ∑' n : ℕ, ‖LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 : ℂ) n‖
    have hdom : Integrable (fun y : ℝ => B * u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
      have h1 := integrable_inv_one_add_sq.const_mul (B * u ^ (4 : ℝ) * 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      have hy0 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      field_simp
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hcont_ld : Continuous (fun y : ℝ => -logDeriv Z (2 + y * I)) := by
        have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hdiff : DifferentiableOn ℂ (logDeriv Z) {s : ℂ | (1 : ℝ) < s.re} := by
          have hZdiff : DifferentiableOn ℂ Z {s : ℂ | (1 : ℝ) < s.re} :=
            hconv.isZeta.1.mono fun s hs => by
              intro h; subst h; simp at hs
          intro s hs
          have hs1 : (1 : ℝ) < s.re := hs
          have h1 := ((hZdiff.deriv hopen) s hs).div (hZdiff s hs)
            (isDedekindZeta_ne_zero_of_ERH K hconv.isZeta hERH (by linarith)
              (by intro h; subst h; simp at hs1))
          exact h1.congr (fun w _ => logDeriv_apply Z w) (logDeriv_apply Z s)
        exact (hdiff.continuousOn.comp_continuous (by fun_prop) (fun y => by simp)).neg
      have hcont_pow : Continuous (fun y : ℝ => (u : ℂ) ^ ((2 + y * I) + 2)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
      have hcont_ker : Continuous (fun y : ℝ => ker3 (2 + y * I)) := by
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      exact ((hcont_ld.mul hcont_pow).mul hcont_ker).aestronglyMeasurable
    · simp only [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre4 : ((2 + y * I) + 2).re = 4 := by simp; norm_num
      rw [hre4]
      have hB := hZ_bdd y
      have hker : ‖ker3 (2 + y * I)‖ ≤ 1 / ((1 / 2 : ℝ) * (1 + y ^ 2)) := by
        simpa using norm_ker3_le (s := 2 + y * I) (by simp; norm_num)
      have hB0 : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
      have hu0 : 0 ≤ u ^ (4 : ℝ) := by positivity
      gcongr
  have hM_int : ∀ u : ℝ, 0 < u →
      Integrable (fun y : ℝ =>
        ((2 + y * I) - 1)⁻¹ * (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) := by
    intro u hu
    have hdom : Integrable (fun y : ℝ => u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
      have h1 := integrable_inv_one_add_sq.const_mul (u ^ (4 : ℝ) * 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      have hy0 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      field_simp
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have h1 : Continuous (fun y : ℝ => ((2 + y * I) - 1)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun y h => by
          have := congr_arg Complex.re h; simp at this; norm_num at this
      have h2 : Continuous (fun y : ℝ => (u : ℂ) ^ ((2 + y * I) + 2)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
      have h3 : Continuous (fun y : ℝ => ker3 (2 + y * I)) := by
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      exact ((h1.mul h2).mul h3).aestronglyMeasurable
    · simp only [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre4 : ((2 + y * I) + 2).re = 4 := by simp; norm_num
      rw [hre4]
      have hge1 : (1 : ℝ) ≤ ‖(2 + y * I) - 1‖ := by
        have := Complex.abs_re_le_norm ((2 + y * I) - 1)
        have hre : ((2 + y * I) - 1).re = 1 := by simp; norm_num
        rw [hre] at this; simpa using this
      calc ‖(2 + y * I) - 1‖⁻¹ * u ^ (4 : ℝ) * ‖ker3 (2 + y * I)‖
          ≤ 1 * u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2))) := by
            gcongr
            · exact inv_le_one_of_one_le₀ hge1
            · simpa using norm_ker3_le (s := 2 + y * I) (by simp; norm_num)
        _ = u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2))) := by ring
  have hsub_u : ∀ u : ℝ, 1 ≤ u →
      ((psi2 K u - (u - 1) ^ 3 / 6 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) *
          (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
    intro u hu
    rw [Complex.ofReal_sub, psi2_eq_integral K hconv.isZeta (by linarith),
      mainTerm_eq_integral hu, ← smul_sub, ← integral_sub (hI_int u (by linarith))
        (hM_int u (by linarith))]
    congr 2
    ext y
    have hne1 : (2 + y * I : ℂ) ≠ 1 := by
      intro h; have := congr_arg Complex.re h; simp at this
    rw [logDeriv_zetaReg_eq_add K hconv hERH (by simp; norm_num) hne1]
    ring
  have hsub_int : ∀ u : ℝ, 1 ≤ u →
      Integrable (fun y : ℝ => (-logDeriv (zetaReg K Z) (2 + y * I)) *
        (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) := by
    intro u hu
    refine ((hI_int u (by linarith)).sub (hM_int u (by linarith))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.sub_apply]
    have hne1 : (2 + y * I : ℂ) ≠ 1 := by
      intro h; have := congr_arg Complex.re h; simp at this
    rw [logDeriv_zetaReg_eq_add K hconv hERH (by simp; norm_num) hne1]
    ring
  have hlhs : ((psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x : ℝ) : ℂ) =
      ((psi2 K (x + 2) - (x + 2 - 1) ^ 3 / 6 : ℝ) : ℂ) -
      2 * ((psi2 K (x + 1) - (x + 1 - 1) ^ 3 / 6 : ℝ) : ℂ) +
      ((psi2 K x - (x - 1) ^ 3 / 6 : ℝ) : ℂ) := by
    rw [← hpoly]; push_cast; ring
  rw [hlhs, hsub_u (x + 2) (by linarith), hsub_u (x + 1) (by linarith), hsub_u x hx]
  rw [show (2 : ℂ) * ((1 / (2 * Real.pi) : ℝ) •
      ∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) *
        ((x + 1 : ℝ) : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) =
      (1 / (2 * Real.pi) : ℝ) •
      ∫ y : ℝ, 2 * ((-logDeriv (zetaReg K Z) (2 + y * I)) *
        ((x + 1 : ℝ) : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) by
    rw [integral_const_mul, Complex.real_smul, Complex.real_smul]; ring]
  have hsub12 : Integrable (fun y : ℝ =>
      (-logDeriv (zetaReg K Z) (2 + y * I)) * ((x + 2 : ℝ) : ℂ) ^ ((2 + y * I) + 2) *
        ker3 (2 + y * I) -
      2 * ((-logDeriv (zetaReg K Z) (2 + y * I)) * ((x + 1 : ℝ) : ℂ) ^ ((2 + y * I) + 2) *
        ker3 (2 + y * I))) :=
    (hsub_int (x + 2) (by linarith)).sub ((hsub_int (x + 1) (by linarith)).const_mul 2)
  rw [← smul_sub, ← smul_add,
    ← integral_sub (hsub_int (x + 2) (by linarith)) ((hsub_int (x + 1) (by linarith)).const_mul 2),
    ← integral_add hsub12 (hsub_int x hx)]
  congr 2
  ext y
  unfold diffKernel
  ring

/-- Large-`|y|` bound on `diffKernel x s` from triangle inequality. -/
lemma norm_diffKernel_le_large {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hre : (0 : ℝ) < s.re) (hy : s.im ≠ 0) :
    ‖diffKernel x s‖ ≤ 4 * (x + 2) ^ (s.re + 2) / |s.im| ^ 3 := by
  unfold diffKernel ker3
  rw [norm_mul, norm_inv, norm_mul, norm_mul]
  have h1 : ‖((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)‖ ≤
      4 * (x + 2) ^ (s.re + 2) := by
    have hre2 : (s + 2).re = s.re + 2 := by simp
    have ha : ‖((x + 2 : ℝ) : ℂ) ^ (s + 2)‖ = (x + 2) ^ (s.re + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre2]
    have hb : ‖((x + 1 : ℝ) : ℂ) ^ (s + 2)‖ ≤ (x + 2) ^ (s.re + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre2]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hc : ‖(x : ℂ) ^ (s + 2)‖ ≤ (x + 2) ^ (s.re + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre2]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc ‖((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)‖
        ≤ ‖((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2)‖ + ‖(x : ℂ) ^ (s + 2)‖ :=
          norm_add_le _ _
      _ ≤ ‖((x + 2 : ℝ) : ℂ) ^ (s + 2)‖ + ‖2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2)‖ +
            ‖(x : ℂ) ^ (s + 2)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (x + 2) ^ (s.re + 2) + 2 * (x + 2) ^ (s.re + 2) + (x + 2) ^ (s.re + 2) := by
          rw [ha, norm_mul, Complex.norm_ofNat]; linarith
      _ = 4 * (x + 2) ^ (s.re + 2) := by ring
  have hs0 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs1 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hs2 : |s.im| ≤ ‖s + 2‖ := by simpa using Complex.abs_im_le_norm (s + 2)
  have hden : |s.im| ^ 3 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
    have hp : 0 < |s.im| := abs_pos.mpr hy
    calc |s.im| ^ 3 = |s.im| * |s.im| * |s.im| := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ :=
        mul_le_mul (mul_le_mul hs0 hs1 hp.le (norm_nonneg _)) hs2 hp.le (by positivity)
  rw [← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) h1 (pow_pos (abs_pos.mpr hy) 3) hden

/-- Small/medium-`|y|` bound on `diffKernel x s` via 2x Fundamental Theorem of Calculus:
`‖diffKernel x s‖ ≤ (x + 2)^(s.re) / ‖s‖` for all `s` with `0 < s.re` and `x > 0`. -/
lemma norm_diffKernel_le_small {x : ℝ} (hx : 0 < x) {s : ℂ} (hre : (0 : ℝ) < s.re) :
    ‖diffKernel x s‖ ≤ (x + 2) ^ s.re / ‖s‖ := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; linarith
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hs2 : s + 2 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  -- Inner FTC: `∫ v in 0..1, (x + u + v)^s = ((x + u + 1)^(s + 1) - (x + u)^(s + 1)) / (s + 1)`.
  have hinner : ∀ u : ℝ, 0 ≤ u →
      (∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s) =
      (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1) := by
    intro u hu
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ) ^ (s + 1) / (s + 1))
          (((x + u + v : ℝ) : ℂ) ^ s) v := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hpos : 0 < x + u + v := by linarith [hv.1]
      have hlin : HasDerivAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ)) 1 v := by
        have h1 : HasDerivAt (fun w : ℝ => x + u + w) 1 v := (hasDerivAt_id v).const_add (x + u)
        simpa using h1.ofReal_comp
      have hpow : HasDerivAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ) ^ (s + 1))
          ((s + 1) * ((x + u + v : ℝ) : ℂ) ^ ((s + 1) - 1) * 1) v :=
        (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hpos]))).hasDerivAt.comp v hlin
      have hdiv := hpow.div_const (s + 1)
      simpa [mul_div_cancel_left₀ _ hs1] using hdiv
    have hcont : ContinuousOn (fun v : ℝ => ((x + u + v : ℝ) : ℂ) ^ s) (Set.uIcc 0 1) := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hpos : 0 < x + u + v := by linarith [hv.1]
      have hc : ContinuousAt (fun z : ℂ => z ^ s) ((x + u + v : ℝ) : ℂ) :=
        continuousAt_cpow_const (Or.inl (by simp [hpos]))
      have hlin_c : ContinuousAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ)) v := by fun_prop
      exact (hc.comp (g := fun z : ℂ => z ^ s)
        (f := fun w : ℝ => ((x + u + w : ℝ) : ℂ)) hlin_c).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [sub_div]
  -- Outer FTC: `∫ u in 0..1, ((x + u + 1)^(s+1) - (x + u)^(s+1)) / (s+1)`.
  have houter :
      (∫ u : ℝ in (0 : ℝ)..1,
        (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1)) =
      (((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)) /
        ((s + 1) * (s + 2)) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun w : ℝ =>
          (((x + w + 1 : ℝ) : ℂ) ^ (s + 2) - ((x + w : ℝ) : ℂ) ^ (s + 2)) /
            ((s + 1) * (s + 2)))
          ((((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1)) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos1 : 0 < x + u + 1 := by linarith [hu.1]
      have hpos0 : 0 < x + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ) ^ (s + 2))
          ((s + 2) * ((x + u + 1 : ℝ) : ℂ) ^ (s + 1)) u := by
        have hlin : HasDerivAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ)) 1 u := by
          have h1 : HasDerivAt (fun w : ℝ => x + w + 1) 1 u :=
            ((hasDerivAt_id u).const_add x).add_const 1
          simpa using h1.ofReal_comp
        have hpow : HasDerivAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ) ^ (s + 2))
            ((s + 2) * ((x + u + 1 : ℝ) : ℂ) ^ ((s + 2) - 1) * 1) u :=
          (Complex.hasStrictDerivAt_cpow_const (c := s + 2)
            (Or.inl (by simp [hpos1]))).hasDerivAt.comp u hlin
        rw [mul_one, show (s + 2) - 1 = s + 1 by ring] at hpow
        exact hpow
      have hd0 : HasDerivAt (fun w : ℝ => ((x + w : ℝ) : ℂ) ^ (s + 2))
          ((s + 2) * ((x + u : ℝ) : ℂ) ^ (s + 1)) u := by
        have hlin : HasDerivAt (fun w : ℝ => ((x + w : ℝ) : ℂ)) 1 u := by
          have h1 : HasDerivAt (fun w : ℝ => x + w) 1 u := (hasDerivAt_id u).const_add x
          simpa using h1.ofReal_comp
        have hpow : HasDerivAt (fun w : ℝ => ((x + w : ℝ) : ℂ) ^ (s + 2))
            ((s + 2) * ((x + u : ℝ) : ℂ) ^ ((s + 2) - 1) * 1) u :=
          (Complex.hasStrictDerivAt_cpow_const (c := s + 2)
            (Or.inl (by simp [hpos0]))).hasDerivAt.comp u hlin
        rw [mul_one, show (s + 2) - 1 = s + 1 by ring] at hpow
        exact hpow
      have hsub := (hd1.sub hd0).div_const ((s + 1) * (s + 2))
      have hsimp : ((s + 2) * ((x + u + 1 : ℝ) : ℂ) ^ (s + 1) -
            (s + 2) * ((x + u : ℝ) : ℂ) ^ (s + 1)) / ((s + 1) * (s + 2)) =
          (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1) := by
        field_simp
      rwa [hsimp] at hsub
    have hcont : ContinuousOn (fun u : ℝ =>
        (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1))
        (Set.uIcc 0 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos1 : 0 < x + u + 1 := by linarith [hu.1]
      have hpos0 : 0 < x + u := by linarith [hu.1]
      have hc1 : ContinuousAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ) ^ (s + 1)) u :=
        (continuousAt_cpow_const (Or.inl (by simp [hpos1]))).comp
          (by fun_prop : ContinuousAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ)) u)
      have hc0 : ContinuousAt (fun w : ℝ => ((x + w : ℝ) : ℂ) ^ (s + 1)) u :=
        (continuousAt_cpow_const (Or.inl (by simp [hpos0]))).comp
          (by fun_prop : ContinuousAt (fun w : ℝ => ((x + w : ℝ) : ℂ)) u)
      exact ((hc1.sub hc0).div_const _).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h1 : x + 1 + 1 = x + 2 := by ring
    have h2 : x + 0 + 1 = x + 1 := by ring
    have h3 : x + 0 = x := by ring
    rw [h1, h2, h3]
    field_simp
    ring
  have hdk_eq : diffKernel x s =
      s⁻¹ * ∫ u : ℝ in (0 : ℝ)..1, ∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s := by
    have hcongr : (∫ u : ℝ in (0 : ℝ)..1, ∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s) =
        ∫ u : ℝ in (0 : ℝ)..1,
          (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact hinner u hu.1
    rw [hcongr, houter]
    unfold diffKernel ker3
    field_simp
  rw [hdk_eq, norm_mul, norm_inv, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
  have hbound_outer : ‖∫ u : ℝ in (0 : ℝ)..1,
      ∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s‖ ≤
      (x + 2) ^ s.re * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hbound_inner : ‖∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s‖ ≤
        (x + 2) ^ s.re * |1 - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le zero_le_one] at hv
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1, hv.1])]
      exact Real.rpow_le_rpow (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2]) hre.le
    simpa using hbound_inner
  simpa using hbound_outer

/-- Contour shift of `(-logDeriv (zetaReg K Z) s) * diffKernel x s` from `Re s = 2` to any
`1/2 < σ ≤ 2`, via `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
theorem vertical_integral_shift_eq {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 1 ≤ x)
    {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) < σ) (hσ_hi : σ ≤ 2) :
    (∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) * diffKernel x (2 + y * I)) =
      ∫ y : ℝ, (-logDeriv (zetaReg K Z) (σ + y * I)) * diffKernel x (σ + y * I) := by
  let H : ℂ → ℂ := fun s => (-logDeriv (zetaReg K Z) s) * diffKernel x s
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    have hld_diff : DifferentiableOn ℂ (logDeriv (zetaReg K Z)) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      have hg := differentiableOn_zetaReg K hconv
      intro s hs
      have h1 := ((hg.deriv hopen) s hs).div (hg s hs) (zetaReg_ne_zero K hconv hERH hs)
      exact h1.congr (fun w _ => logDeriv_apply (zetaReg K Z) w) (logDeriv_apply (zetaReg K Z) s)
    have hdk_diff : DifferentiableOn ℂ (diffKernel x) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      unfold diffKernel ker3
      intro s hs
      have h1 : DifferentiableAt ℂ (fun w : ℂ => ((x + 2 : ℝ) : ℂ) ^ (w + 2)) s :=
        (differentiableAt_id.add (differentiableAt_const 2)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
      have h2 : DifferentiableAt ℂ (fun w : ℂ => ((x + 1 : ℝ) : ℂ) ^ (w + 2)) s :=
        (differentiableAt_id.add (differentiableAt_const 2)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
      have h3 : DifferentiableAt ℂ (fun w : ℂ => (x : ℂ) ^ (w + 2)) s :=
        (differentiableAt_id.add (differentiableAt_const 2)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
      have hden : s * (s + 1) * (s + 2) ≠ 0 := by
        have hs_re : (1 / 2 : ℝ) < s.re := hs
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; linarith)
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w * (w + 1) * (w + 2))⁻¹) s :=
        (((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
          (differentiableAt_id.add (differentiableAt_const 2))).inv hden)
      exact (((h1.sub (h2.const_mul 2)).add h3).mul h4).differentiableWithinAt
    exact hld_diff.neg.mul hdk_diff
  -- Uniform strip bound on `σ ≤ u ≤ 2`, `y : ℝ`: `‖H (u + y * I)‖ ≤ M_s / (1 + y^2)`.
  set D : ℝ := |(NumberField.discr K : ℝ)|
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set A_s : ℝ := 48 * (C + 1) * (Real.log D + n) / (σ - 1 / 2) ^ 2
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hH_strip : ∀ u : ℝ, σ ≤ u → u ≤ 2 → ∀ y : ℝ, 1 ≤ |y| →
      ‖H (u + y * I)‖ ≤
        (48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2) *
          (|y| + 2) / |y| ^ 3 := by
    intro u hu_lo hu_hi y hy1
    have hld := norm_logDeriv_zetaReg_le K hconv hERH (by linarith : (1 / 2 : ℝ) < u) hu_hi y
    have hdk := norm_diffKernel_le_large hx (s := u + y * I) (by simp; linarith)
      (by simp; intro h; rw [h, abs_zero] at hy1; linarith)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hdk
    have hlog_le : Real.log (|y| + 2) ≤ |y| + 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg y] : (0 : ℝ) < |y| + 2)
      linarith
    have h1_le_y2 : (1 : ℝ) ≤ |y| + 2 := by linarith [abs_nonneg y]
    have hlog_comb : Real.log D + n * Real.log (|y| + 2) ≤ (Real.log D + n) * (|y| + 2) := by
      have h1 : Real.log D ≤ Real.log D * (|y| + 2) := le_mul_of_one_le_right hlogD_nonneg h1_le_y2
      have h2 : n * Real.log (|y| + 2) ≤ n * (|y| + 2) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      linarith
    have hden_le : (σ - 1 / 2) ^ 2 ≤ (u - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hld' : ‖logDeriv (zetaReg K Z) (u + y * I)‖ ≤
        48 * (C + 1) * (Real.log D + n) * (|y| + 2) / (σ - 1 / 2) ^ 2 := by
      have hC := hconv.C_pos.le
      calc ‖logDeriv (zetaReg K Z) (u + y * I)‖
          ≤ 48 * (C + 1) * (Real.log D + n * Real.log (|y| + 2)) / (u - 1 / 2) ^ 2 := hld
        _ ≤ 48 * (C + 1) * ((Real.log D + n) * (|y| + 2)) / (σ - 1 / 2) ^ 2 := by
            have hnum : 48 * (C + 1) * (Real.log D + n * Real.log (|y| + 2)) ≤
                48 * (C + 1) * ((Real.log D + n) * (|y| + 2)) := by gcongr
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
        _ = 48 * (C + 1) * (Real.log D + n) * (|y| + 2) / (σ - 1 / 2) ^ 2 := by ring
    have hpow_le : (x + 2) ^ (u + 2) ≤ (x + 2) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hdk' : ‖diffKernel x (u + y * I)‖ ≤ 4 * (x + 2) ^ (4 : ℝ) / |y| ^ 3 :=
      hdk.trans (div_le_div_of_nonneg_right (by gcongr) (by positivity))
    have hC1 : 0 ≤ C + 1 := by linarith [hconv.C_pos]
    have hdn : 0 ≤ Real.log D + n := add_nonneg hlogD_nonneg (Nat.cast_nonneg _)
    calc ‖H (u + y * I)‖ = ‖logDeriv (zetaReg K Z) (u + y * I)‖ * ‖diffKernel x (u + y * I)‖ := by
          simp [H]
      _ ≤ (48 * (C + 1) * (Real.log D + n) * (|y| + 2) / (σ - 1 / 2) ^ 2) *
            (4 * (x + 2) ^ (4 : ℝ) / |y| ^ 3) :=
          mul_le_mul hld' hdk' (norm_nonneg _) (by positivity)
      _ = (48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2) *
            (|y| + 2) / |y| ^ 3 := by ring
  -- Integrability of `y ↦ H (u + y * I)` for `u ∈ {σ, 2}`.
  have hH_int : ∀ u : ℝ, σ ≤ u → u ≤ 2 → Integrable (fun y : ℝ => H (u + y * I)) := by
    intro u hu_lo hu_hi
    have hcont : Continuous (fun y : ℝ => H (u + y * I)) :=
      hH_diff.continuousOn.comp_continuous (by fun_prop) (fun y => by simp; linarith)
    set K₀ : ℝ := 48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2
    have hK₀ : 0 ≤ K₀ := by have := hconv.C_pos.le; positivity
    have hdom_tail : IntegrableOn (fun y : ℝ => H (u + y * I)) {y : ℝ | 1 ≤ |y|} := by
      have hdom : IntegrableOn (fun y : ℝ => 6 * K₀ * (1 + y ^ 2)⁻¹) {y : ℝ | 1 ≤ |y|} :=
        (integrable_inv_one_add_sq.const_mul (6 * K₀)).integrableOn
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
        with y hy
      have hy1 : 1 ≤ |y| := hy
      have h1 := hH_strip u hu_lo hu_hi y hy1
      have h2 : (|y| + 2) / |y| ^ 3 ≤ 6 * (1 + y ^ 2)⁻¹ := by
        have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
        have hy_pos : 0 < |y| := by linarith
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (|y| - 1)]
      calc ‖H (u + y * I)‖ ≤ K₀ * (|y| + 2) / |y| ^ 3 := h1
        _ = K₀ * ((|y| + 2) / |y| ^ 3) := by ring
        _ ≤ K₀ * (6 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 hK₀
        _ = 6 * K₀ * (1 + y ^ 2)⁻¹ := by ring
    have hdom_mid : IntegrableOn (fun y : ℝ => H (u + y * I)) (Icc (-1) 1) :=
      hcont.continuousOn.integrableOn_Icc
    have huniv : (Set.univ : Set ℝ) = Icc (-1) 1 ∪ {y : ℝ | 1 ≤ |y|} := by
      ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
      by_cases h : |y| ≤ 1
      · exact Or.inl (abs_le.mp h)
      · exact Or.inr (le_of_not_ge h)
    rw [← integrableOn_univ, huniv]
    exact hdom_mid.union hdom_tail
  -- Cauchy rectangle identity on `[σ, 2] × [-T, T]` for `T ≥ 1`.
  have hrect : ∀ T : ℝ, 1 ≤ T →
      (∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I)) =
      I * ((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))) := by
    intro T _hT
    have hsub : ([[σ, 2]] ×ℂ [[-T, T]]) ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      rintro s ⟨hsre, _⟩
      rw [Set.uIcc_of_le hσ_hi] at hsre
      simp only [Set.mem_ofPred_eq]
      linarith [hsre.1]
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      (σ + (-T) * I) (2 + T * I) (by
        have hre1 : (σ + (-T) * I).re = σ := by simp
        have hre2 : (2 + T * I).re = 2 := by simp
        have him1 : (σ + (-T) * I).im = -T := by simp
        have him2 : (2 + T * I).im = T := by simp
        rw [hre1, hre2, him1, him2]
        exact hH_diff.mono hsub)
    have hre1 : (σ + (-T) * I).re = σ := by simp
    have hre2 : (2 + T * I).re = 2 := by simp
    have him1 : (σ + (-T) * I).im = -T := by simp
    have him2 : (2 + T * I).im = T := by simp
    rw [hre1, hre2, him1, him2] at h0
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at h0
    have h1 : I * ((∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I))) =
        -((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))) := by
      linear_combination h0
    have h2 := congr_arg (fun z => (-I) * z) h1
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h2
    linear_combination h2
  -- As `T → ∞`, the LHS tends to `(∫ H(2+yi)) - (∫ H(σ+yi))` while the RHS tends to `0`.
  have hlhs_tend : Tendsto (fun T : ℝ =>
      (∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I)))
      atTop (𝓝 ((∫ y : ℝ, H (2 + y * I)) - (∫ y : ℝ, H (σ + y * I)))) :=
    (intervalIntegral_tendsto_integral (hH_int 2 hσ_hi le_rfl)
      tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (hH_int σ le_rfl hσ_hi) tendsto_neg_atTop_atBot tendsto_id)
  have hrhs_tend : Tendsto (fun T : ℝ =>
      I * ((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))))
      atTop (𝓝 0) := by
    set K₀ : ℝ := 48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2
    have hK₀ : 0 ≤ K₀ := by have := hconv.C_pos.le; positivity
    have hbound : ∀ T : ℝ, 1 ≤ T →
        ‖I * ((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I)))‖ ≤
        6 * K₀ * (2 - σ) / T ^ 2 := by
      intro T hT
      have hhor : ∀ sgn : ℝ, |sgn| = T →
          ‖∫ u : ℝ in σ..2, H (u + sgn * I)‖ ≤ 3 * K₀ * (2 - σ) / T ^ 2 := by
        intro sgn hsgn
        have h1 : ‖∫ u : ℝ in σ..2, H (u + sgn * I)‖ ≤ (3 * K₀ / T ^ 2) * |2 - σ| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
          rw [Set.uIoc_of_le hσ_hi] at hu
          have hst := hH_strip u hu.1.le hu.2 sgn (by rw [hsgn]; exact hT)
          rw [hsgn] at hst
          have hT2 : (T + 2) / T ^ 3 ≤ 3 / T ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc ‖H (u + sgn * I)‖ ≤ K₀ * (T + 2) / T ^ 3 := hst
            _ = K₀ * ((T + 2) / T ^ 3) := by ring
            _ ≤ K₀ * (3 / T ^ 2) := mul_le_mul_of_nonneg_left hT2 hK₀
            _ = 3 * K₀ / T ^ 2 := by ring
        rw [abs_of_nonneg (by linarith)] at h1
        linarith [show (3 * K₀ / T ^ 2) * (2 - σ) = 3 * K₀ * (2 - σ) / T ^ 2 by ring]
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖(∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))‖
          ≤ ‖∫ u : ℝ in σ..2, H (u + (-T) * I)‖ + ‖∫ u : ℝ in σ..2, H (u + T * I)‖ :=
            norm_sub_le _ _
        _ ≤ 3 * K₀ * (2 - σ) / T ^ 2 + 3 * K₀ * (2 - σ) / T ^ 2 := by
            have hneg := hhor (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
            simp only [Complex.ofReal_neg] at hneg
            exact add_le_add hneg (hhor T (abs_of_pos (by linarith)))
        _ = 6 * K₀ * (2 - σ) / T ^ 2 := by ring
    refine squeeze_zero_norm' (a := fun T : ℝ => 6 * K₀ * (2 - σ) / T ^ 2) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
      exact hbound T hT
    · have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
      simpa [div_eq_mul_inv] using hinv.const_mul (6 * K₀ * (2 - σ))
  have hcongr : Tendsto (fun T : ℝ =>
      (∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I)))
      atTop (𝓝 0) :=
    hrhs_tend.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
      exact (hrect T hT).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlhs_tend hcongr)

/-- Monotonicity sandwich for the 2nd finite difference of `psi2`:
`psiDedekind K x ≤ psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x ≤ psiDedekind K (x + 2)`. -/
lemma psiDedekind_le_diff2_psi2_le {x : ℝ} (_hx : 0 ≤ x) :
    psiDedekind K x ≤ psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x ∧
    psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x ≤ psiDedekind K (x + 2) := by
  set N := ⌈x + 2⌉₊
  have hle0 : ⌈x⌉₊ ≤ N := Nat.ceil_mono (by linarith)
  have hle1 : ⌈x + 1⌉₊ ≤ N := Nat.ceil_mono (by linarith)
  have hexpand : ∀ u : ℝ, ⌈u⌉₊ ≤ N →
      psi2 K u = ∑ n ∈ Finset.range N,
        dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (u - n)) ^ 2) := by
    intro u hu
    unfold psi2
    rw [Finset.mul_sum]
    have hcongr : ∑ n ∈ Finset.range ⌈u⌉₊, (1 / 2 : ℝ) * (dedekindVonMangoldt K n * (u - n) ^ 2) =
        ∑ n ∈ Finset.range ⌈u⌉₊, dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (u - n)) ^ 2) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : (n : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
      rw [max_eq_right (by linarith)]; ring
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono hu) fun n _ hn => ?_
    have hge : u ≤ (n : ℝ) :=
      (Nat.le_ceil u).trans (by exact_mod_cast (not_lt.mp (by simpa using hn)))
    rw [max_eq_left (by linarith)]; ring
  rw [hexpand (x + 2) le_rfl, hexpand (x + 1) hle1, hexpand x hle0, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpsi_x : psiDedekind K x = ∑ n ∈ Finset.range N,
      if (n : ℝ) < x then dedekindVonMangoldt K n else 0 := by
    unfold psiDedekind
    have hcongr : ∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n =
        ∑ n ∈ Finset.range ⌈x⌉₊, if (n : ℝ) < x then dedekindVonMangoldt K n else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
      simp [hlt]
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono hle0) fun n _ hn => ?_
    have hge : x ≤ (n : ℝ) :=
      (Nat.le_ceil x).trans (by exact_mod_cast (not_lt.mp (by simpa using hn)))
    simp [not_lt.mpr hge]
  have hpsi_x2 : psiDedekind K (x + 2) = ∑ n ∈ Finset.range N, dedekindVonMangoldt K n := rfl
  rw [hpsi_x, hpsi_x2]
  constructor
  · refine Finset.sum_le_sum fun n _ => ?_
    have hΛ := dedekindVonMangoldt_nonneg K n
    set w : ℝ := (1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2 -
      2 * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2) + (1 / 2 : ℝ) * (max 0 (x - n)) ^ 2
    have hterm : dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2) -
        2 * (dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2)) +
        dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x - n)) ^ 2) =
        dedekindVonMangoldt K n * w := by simp only [w]; ring
    rw [hterm]
    split_ifs with hlt
    · have hw1 : w = 1 := by
        simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x - n)]
        ring
      rw [hw1, mul_one]
    · refine mul_nonneg hΛ ?_
      by_cases h1 : (n : ℝ) < x + 1
      · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
          max_eq_left (by linarith : x - n ≤ 0)]
        nlinarith [not_lt.mp hlt]
      · simp only [w, max_eq_left (by linarith : x + 1 - n ≤ 0),
          max_eq_left (by linarith : x - n ≤ 0)]
        ring_nf; positivity
  · refine Finset.sum_le_sum fun n _ => ?_
    have hΛ := dedekindVonMangoldt_nonneg K n
    set w : ℝ := (1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2 -
      2 * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2) + (1 / 2 : ℝ) * (max 0 (x - n)) ^ 2
    have hterm : dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2) -
        2 * (dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2)) +
        dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x - n)) ^ 2) =
        dedekindVonMangoldt K n * w := by simp only [w]; ring
    rw [hterm]
    suffices hw : w ≤ 1 by nlinarith
    by_cases h0 : (n : ℝ) ≤ x
    · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
        max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
        max_eq_right (by linarith : (0 : ℝ) ≤ x - n)]
      linarith
    · by_cases h1 : (n : ℝ) ≤ x + 1
      · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
          max_eq_left (by linarith : x - n ≤ 0)]
        nlinarith
      · by_cases h2 : (n : ℝ) ≤ x + 2
        · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
            max_eq_left (by linarith : x + 1 - n ≤ 0),
            max_eq_left (by linarith : x - n ≤ 0)]
          nlinarith
        · simp only [w, max_eq_left (by linarith : x + 2 - n ≤ 0),
            max_eq_left (by linarith : x + 1 - n ≤ 0),
            max_eq_left (by linarith : x - n ≤ 0)]
          norm_num

lemma psiDedekind_add_two_sub_le {x : ℝ} (hx : 2 ≤ x) :
    psiDedekind K (x + 2) - psiDedekind K x ≤
      3 * (Module.finrank ℚ K : ℝ) * Real.log (x + 2) := by
  have hle : ⌈x⌉₊ ≤ ⌈x + 2⌉₊ := Nat.ceil_mono (by linarith)
  have hcard : ⌈x + 2⌉₊ - ⌈x⌉₊ ≤ 3 := by
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌈x + 2⌉₊ : ℝ) < (x + 2) + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (⌈x + 2⌉₊ : ℝ) < (⌈x⌉₊ : ℝ) + 3 := by linarith
    have h4 : ⌈x + 2⌉₊ < ⌈x⌉₊ + 3 := by exact_mod_cast h3
    omega
  unfold psiDedekind
  have hdiff : (∑ n ∈ Finset.range ⌈x + 2⌉₊, dedekindVonMangoldt K n) -
      (∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n) =
      ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈x + 2⌉₊, dedekindVonMangoldt K n := by
    rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  rw [hdiff]
  calc (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈x + 2⌉₊, dedekindVonMangoldt K n)
      ≤ ∑ _n ∈ Finset.Ico ⌈x⌉₊ ⌈x + 2⌉₊, (Module.finrank ℚ K : ℝ) * Real.log (x + 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_lo : ⌈x⌉₊ ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_hi : n < ⌈x + 2⌉₊ := (Finset.mem_Ico.mp hn).2
        have hn1 : 1 ≤ n := by
          have : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
            intro h; have := Nat.le_ceil x; rw [h] at this; simp at this; linarith)
          omega
        have hn_lt : (n : ℝ) < x + 2 := Nat.lt_ceil.mp hn_hi
        exact (dedekindVonMangoldt_le K hn1).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hn_lt.le) (Nat.cast_nonneg _))
    _ = ((⌈x + 2⌉₊ - ⌈x⌉₊ : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log (x + 2)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ 3 * ((Module.finrank ℚ K : ℝ) * Real.log (x + 2)) := by
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
        · exact_mod_cast hcard
    _ = 3 * (Module.finrank ℚ K : ℝ) * Real.log (x + 2) := by ring

private lemma integral_mid_bound {x B₀ L₀ : ℝ} (hx : 2 ≤ x) (hB₀ : 0 ≤ B₀) (hL₀ : 0 ≤ L₀) :
    let g_mid : ℝ → ℝ := fun y =>
      if |y| ≤ x then B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|)) else 0
    Integrable g_mid ∧ (∫ y : ℝ, g_mid y) ≤ B₀ * L₀ * (144 * Real.sqrt x * Real.log x) := by
  intro g_mid
  have hcont : ContinuousOn (fun y : ℝ => B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|))) (Icc (-x) x) :=
    ContinuousOn.mul continuousOn_const
      (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => by linarith [abs_nonneg y])
  have hg_eq : g_mid = Set.indicator (Icc (-x) x)
      (fun y : ℝ => B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|))) := by
    ext y; simp only [g_mid, Set.indicator, Set.mem_Icc, ← abs_le]
  have hint : Integrable g_mid := by
    rw [hg_eq]
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨hint, ?_⟩
  rw [hg_eq, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul]
  have hcont_f : Continuous (fun y : ℝ => 36 * Real.sqrt x / (1 + |y|)) :=
    Continuous.div continuous_const (by fun_prop) fun y => by linarith [abs_nonneg y]
  have heven : (∫ y : ℝ in -x..x, 36 * Real.sqrt x / (1 + |y|)) =
      2 * ∫ y : ℝ in (0 : ℝ)..x, 36 * Real.sqrt x / (1 + y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (-x) 0) (hcont_f.intervalIntegrable 0 x)]
    have hneg : (∫ y : ℝ in -x..0, 36 * Real.sqrt x / (1 + |y|)) =
        ∫ y : ℝ in (0 : ℝ)..x, 36 * Real.sqrt x / (1 + |y|) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
        (f := fun y : ℝ => 36 * Real.sqrt x / (1 + |y|))
      simpa [abs_neg] using h.symm
    rw [hneg, two_mul]
    congr 1 <;>
    · refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonneg hy.1]
  rw [heven]
  have hlog_int : (∫ y : ℝ in (0 : ℝ)..x, 36 * Real.sqrt x / (1 + y)) =
      36 * Real.sqrt x * Real.log (1 + x) := by
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => 36 * Real.sqrt x * Real.log (1 + t))
          (36 * Real.sqrt x / (1 + y)) y := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
      have h2 := (h1.log (by linarith [hy.1])).const_mul (36 * Real.sqrt x)
      simpa [div_eq_mul_inv] using h2
    have hcont0 : ContinuousOn (fun y : ℝ => 36 * Real.sqrt x / (1 + y)) (Set.uIcc 0 x) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun y hy => by
        rw [Set.uIcc_of_le (by linarith)] at hy; linarith [hy.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont0.intervalIntegrable]
    simp [Real.log_one]
  rw [hlog_int]
  have hlog1x : Real.log (1 + x) ≤ 2 * Real.log x := by
    have h1 : Real.log (1 + x) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  calc B₀ * L₀ * (2 * (36 * Real.sqrt x * Real.log (1 + x)))
      ≤ B₀ * L₀ * (2 * (36 * Real.sqrt x * (2 * Real.log x))) := by gcongr
    _ = B₀ * L₀ * (144 * Real.sqrt x * Real.log x) := by ring

private lemma integral_tail_bound {x B₀ L₀ n : ℝ} (hx : 2 ≤ x) :
    let g_tail : ℝ → ℝ := fun y =>
      if x < |y| then
        B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ / |y| ^ 3 + n / (x * |y| ^ 2))
      else 0
    Integrable g_tail ∧ (∫ y : ℝ, g_tail y) ≤ B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n) := by
  intro g_tail
  have hp3 : IntegrableOn (fun y : ℝ => y ^ (-3 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  have hp2 : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  have hval3 : (∫ y : ℝ in Ioi x, y ^ (-3 : ℝ)) = 1 / (2 * x ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    have h1 : (-3 : ℝ) + 1 = -2 := by norm_num
    rw [h1, Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp
  have hval2 : (∫ y : ℝ in Ioi x, y ^ (-2 : ℝ)) = 1 / x := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    field_simp
  let f_pos : ℝ → ℝ := fun y =>
    B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ * y ^ (-3 : ℝ) + (n / x) * y ^ (-2 : ℝ))
  have hf_pos_int : IntegrableOn f_pos (Ioi x) :=
    ((hp3.const_mul L₀).add (hp2.const_mul (n / x))).const_mul _
  have hf_pos_val : (∫ y : ℝ in Ioi x, f_pos y) =
      B₀ * (192 * Real.sqrt x) * (L₀ / 2 + n) := by
    simp only [f_pos]
    rw [integral_const_mul, integral_add (hp3.const_mul L₀) (hp2.const_mul (n / x)),
      integral_const_mul, integral_const_mul, hval3, hval2]
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have hgt_eq : g_tail =
      Set.indicator (Ioi x) f_pos + Set.indicator (Iio (-x)) (fun y => f_pos (-y)) := by
    ext y
    by_cases hp : y ∈ Ioi x
    · have hxp : x < y := hp
      have hnot : y ∉ Iio (-x) := fun h => by simp only [Set.mem_Iio] at h; linarith
      have hy_pos : 0 < y := by linarith
      simp only [g_tail, Pi.add_apply, Set.indicator_of_mem hp,
        Set.indicator_of_notMem hnot, add_zero, f_pos, abs_of_pos hy_pos, hxp, ↓reduceIte]
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hy_pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    · by_cases hn' : y ∈ Iio (-x)
      · have hxn : y < -x := hn'
        have hy_neg : 0 < -y := by linarith
        have hlt : x < -y := by linarith
        simp only [g_tail, Pi.add_apply, Set.indicator_of_notMem hp,
          Set.indicator_of_mem hn', zero_add, f_pos, abs_of_neg (by linarith : y < 0),
          hlt, ↓reduceIte]
        rw [Real.rpow_neg hy_neg.le, Real.rpow_neg hy_neg.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      · have habs : ¬x < |y| := by
          intro h; rcases lt_or_ge y 0 with h0 | h0
          · rw [abs_of_neg h0] at h; exact hn' (by simp only [Set.mem_Iio]; linarith)
          · rw [abs_of_nonneg h0] at h; exact hp h
        simp only [g_tail, habs, ↓reduceIte, Pi.add_apply, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem hn', add_zero]
  have hf_neg_int : IntegrableOn (fun y => f_pos (-y)) (Iio (-x)) := by
    have h1 : IntegrableOn (fun y => f_pos (-y)) (Iic (-x)) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun y : ℝ => -y := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, neg_neg, neg_preimage, neg_Iic, neg_neg]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf_pos_int
    exact h1.mono_set Iio_subset_Iic_self
  have hf_neg_val : (∫ y : ℝ in Iio (-x), f_pos (-y)) = ∫ y : ℝ in Ioi x, f_pos y := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, integral_comp_neg_Iic, neg_neg]
  have hint1 := hf_pos_int.integrable_indicator measurableSet_Ioi
  have hint2 := hf_neg_int.integrable_indicator measurableSet_Iio
  refine ⟨by rw [hgt_eq]; exact hint1.add hint2, ?_⟩
  rw [hgt_eq]
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iio, hf_neg_val, hf_pos_val]
  exact le_of_eq (by ring)

/-- **Main Theorem (`ARTIN-B4`, ERH Dedekind Chebyshev Explicit Formula)**:
for every `[NumberField K]`, `HasConvexDedekindZeta K Z C`, `ERH.ExtendedRiemannHypothesis K`,
and `x ≥ 2`,
`|psiDedekind K x - x| ≤ 30000*(C+1)*√x*([K:ℚ]*(log x)^4 + (log x)^3*log |discr K|)`. -/
theorem psiDedekind_sub_id_le {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 2 ≤ x) :
    |psiDedekind K x - x| ≤
      30000 * (C + 1) * Real.sqrt x *
        ((Module.finrank ℚ K : ℝ) * (Real.log x) ^ 4 +
          (Real.log x) ^ 3 * Real.log |(NumberField.discr K : ℝ)|) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))
  set D : ℝ := |(NumberField.discr K : ℝ)|
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogx_gt : (2 / 3 : ℝ) < Real.log x :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set σ : ℝ := 1 / 2 + 1 / Real.log x
  have hσ_lo : (1 / 2 : ℝ) < σ := by simp only [σ]; linarith [one_div_pos.mpr hlogx_pos]
  have hσ_hi : σ ≤ 2 := by
    simp only [σ]
    have h1 : 1 / Real.log x < 3 / 2 := by
      rw [div_lt_iff₀ hlogx_pos]; linarith
    linarith
  have hσ_sub : σ - 1 / 2 = 1 / Real.log x := by simp only [σ]; ring
  -- Step 1: Bound `|Δ₂ ψ₂(K, x) - x|` by the vertical integral on `Re s = σ`.
  have hint_eq : ((psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv (zetaReg K Z) (σ + y * I)) * diffKernel x (σ + y * I) := by
    rw [diff2_psi2_sub_eq_integral K hconv hERH (by linarith),
      vertical_integral_shift_eq K hconv hERH (by linarith) hσ_lo hσ_hi]
  have hdiff2_bound : |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x| ≤
      (1 / (2 * Real.pi)) *
        ∫ y : ℝ, ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖ := by
    have hnorm := congr_arg norm hint_eq
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))] at hnorm
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext y; simp
  -- Step 2: Elementary growth bounds at `σ = 1/2 + 1 / log x`.
  have hx2_pow_σ : (x + 2) ^ σ ≤ 12 * Real.sqrt x := by
    have hx2_le : x + 2 ≤ 2 * x := by linarith
    have h1 : (x + 2) ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by linarith) hx2_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    have h2pow : (2 : ℝ) ^ σ ≤ 4 := by
      calc (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_hi
        _ = 4 := by norm_num
    have hxpow : x ^ σ = Real.sqrt x * Real.exp 1 := by
      simp only [σ]
      rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (by linarith), mul_one_div_cancel hlogx_pos.ne']
    have he_le : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc (x + 2) ^ σ ≤ (2 : ℝ) ^ σ * x ^ σ := h1
      _ = (2 : ℝ) ^ σ * (Real.sqrt x * Real.exp 1) := by rw [hxpow]
      _ ≤ 4 * (Real.sqrt x * 3) := by gcongr
      _ = 12 * Real.sqrt x := by ring
  have hlog_x2_le : Real.log (x + 2) ≤ 3 * Real.log x := by
    have h1 : Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  -- Step 3: Dominate the integrand on `|y| ≤ x` and `|y| > x` by integrable `g_mid + g_tail`.
  set B₀ : ℝ := 48 * (C + 1) * (Real.log x) ^ 2
  have hB₀ : 0 ≤ B₀ := by have := hconv.C_pos.le; positivity
  set L₀ : ℝ := Real.log D + n * (3 * Real.log x)
  have hL₀ : 0 ≤ L₀ := by positivity
  let g_mid : ℝ → ℝ := fun y =>
    if |y| ≤ x then B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|)) else 0
  let g_tail : ℝ → ℝ := fun y =>
    if x < |y| then
      B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ / |y| ^ 3 + n / (x * |y| ^ 2))
    else 0
  have hdom_pt : ∀ y : ℝ,
      ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖ ≤
      g_mid y + g_tail y := by
    intro y
    have hld := norm_logDeriv_zetaReg_le K hconv hERH hσ_lo hσ_hi y
    rw [hσ_sub, one_div, inv_pow, div_inv_eq_mul] at hld
    have hld' : ‖logDeriv (zetaReg K Z) (σ + y * I)‖ ≤
        B₀ * (Real.log D + n * Real.log (|y| + 2)) := by
      dsimp only [B₀, D, n]
      linarith [hld, show 48 * (C + 1) * (Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ) * Real.log (|y| + 2)) * (Real.log x) ^ 2 =
        48 * (C + 1) * (Real.log x) ^ 2 * (Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ) * Real.log (|y| + 2)) by ring]
    by_cases hy : |y| ≤ x
    · simp only [g_mid, g_tail, hy, not_lt.mpr hy, ↓reduceIte, add_zero]
      have hdk := norm_diffKernel_le_small (by linarith : (0 : ℝ) < x) (s := σ + y * I)
        (by simp; linarith)
      have hre_σ : (σ + y * I).re = σ := by simp
      rw [hre_σ] at hdk
      have hnorm_lb : (1 + |y|) / 3 ≤ ‖σ + y * I‖ := by
        have hsq : ‖σ + y * I‖ ^ 2 = σ ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hge : ((1 + |y|) / 3) ^ 2 ≤ ‖σ + y * I‖ ^ 2 := by
          rw [hsq]
          have h1 : |y| ^ 2 = y ^ 2 := sq_abs y
          nlinarith only [abs_nonneg y, hσ_lo, h1, sq_nonneg (|y| - 1 / 8)]
        nlinarith only [hge, norm_nonneg (σ + y * I), abs_nonneg y]
      have hdk' : ‖diffKernel x (σ + y * I)‖ ≤ 36 * Real.sqrt x / (1 + |y|) := by
        calc ‖diffKernel x (σ + y * I)‖
            ≤ (x + 2) ^ σ / ‖σ + y * I‖ := hdk
          _ ≤ (12 * Real.sqrt x) / ((1 + |y|) / 3) :=
              div_le_div₀ (by positivity) hx2_pow_σ (by positivity) hnorm_lb
          _ = 36 * Real.sqrt x / (1 + |y|) := by
              have h1y : (1 : ℝ) + |y| ≠ 0 := by positivity
              field_simp; ring
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log x :=
        (Real.log_le_log (by linarith [abs_nonneg y]) (by linarith)).trans hlog_x2_le
      have hL_y : Real.log D + n * Real.log (|y| + 2) ≤ L₀ := by
        dsimp only [L₀]; gcongr
      exact mul_le_mul (hld'.trans (by gcongr)) hdk' (norm_nonneg _) (by positivity)
    · have hy_gt : x < |y| := not_le.mp hy
      simp only [g_mid, g_tail, hy, hy_gt, ↓reduceIte, zero_add]
      have hy_ne : y ≠ 0 := fun h => by rw [h, abs_zero] at hy_gt; linarith
      have hdk := norm_diffKernel_le_large (by linarith : (1 : ℝ) ≤ x) (s := σ + y * I)
        (by simp; linarith) (by simp [hy_ne])
      have hre_σ : (σ + y * I).re = σ := by simp
      have him_σ : (σ + y * I).im = y := by simp
      rw [hre_σ, him_σ] at hdk
      have hx2_pow2 : (x + 2) ^ (σ + 2) ≤ 48 * x ^ 2 * Real.sqrt x := by
        rw [Real.rpow_add (by linarith),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hsq : (x + 2) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hx]
        calc (x + 2) ^ σ * (x + 2) ^ 2 ≤ (12 * Real.sqrt x) * (4 * x ^ 2) :=
              mul_le_mul hx2_pow_σ hsq (by positivity) (by positivity)
          _ = 48 * x ^ 2 * Real.sqrt x := by ring
      have hdk' : ‖diffKernel x (σ + y * I)‖ ≤ 192 * x ^ 2 * Real.sqrt x / |y| ^ 3 := by
        calc ‖diffKernel x (σ + y * I)‖ ≤ 4 * (x + 2) ^ (σ + 2) / |y| ^ 3 := hdk
          _ ≤ 4 * (48 * x ^ 2 * Real.sqrt x) / |y| ^ 3 := by gcongr
          _ = 192 * x ^ 2 * Real.sqrt x / |y| ^ 3 := by ring
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log x + |y| / x := by
        have h1 : Real.log (|y| + 2) = Real.log (x + 2) + Real.log ((|y| + 2) / (x + 2)) := by
          rw [Real.log_div (by linarith [abs_nonneg y]) (by linarith)]; ring
        have h2 : Real.log ((|y| + 2) / (x + 2)) ≤ (|y| + 2) / (x + 2) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith [abs_nonneg y]) (by linarith))
        have h3 : (|y| + 2) / (x + 2) - 1 ≤ |y| / x := by
          rw [div_sub_one (by linarith only [hx] : x + 2 ≠ 0),
            div_le_div_iff₀ (by linarith only [hx]) (by linarith only [hx])]
          nlinarith only [hx, abs_nonneg y]
        linarith only [h1, h2, h3, hlog_x2_le]
      have hL_y : Real.log D + n * Real.log (|y| + 2) ≤ L₀ + n * (|y| / x) := by
        dsimp only [L₀]
        have hn0 : 0 ≤ n := by linarith only [hn_ge1]
        have hm := mul_le_mul_of_nonneg_left hlog_y hn0
        linarith only [hm]
      calc ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖
          ≤ (B₀ * (L₀ + n * (|y| / x))) * (192 * x ^ 2 * Real.sqrt x / |y| ^ 3) :=
            mul_le_mul (hld'.trans (by gcongr)) hdk' (norm_nonneg _) (by positivity)
        _ = B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ / |y| ^ 3 + n / (x * |y| ^ 2)) := by
            have hy0 : |y| ≠ 0 := abs_ne_zero.mpr hy_ne
            have hx0 : x ≠ 0 := by linarith
            field_simp
  -- Step 4: Integrate `g_mid` and `g_tail` explicitly via helper lemmas!
  have hg_mid_int := integral_mid_bound hx hB₀ hL₀
  have hg_tail_int := integral_tail_bound (B₀ := B₀) (L₀ := L₀) (n := n) hx
  -- Step 5: Combine the integral bound with the monotonicity sandwich!
  have hint_prod_le : (∫ y : ℝ, ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖) ≤
      B₀ * L₀ * (144 * Real.sqrt x * Real.log x) + B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n) := by
    have hcont_l : Continuous (fun y : ℝ =>
        ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖) := by
      have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hg := differentiableOn_zetaReg K hconv
      have hld_diff : DifferentiableOn ℂ (logDeriv (zetaReg K Z)) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
        intro s hs
        exact (((hg.deriv hopen) s hs).div (hg s hs) (zetaReg_ne_zero K hconv hERH hs)).congr
          (fun w _ => logDeriv_apply (zetaReg K Z) w) (logDeriv_apply (zetaReg K Z) s)
      have h1 : Continuous (fun y : ℝ => ‖logDeriv (zetaReg K Z) (σ + y * I)‖) :=
        continuous_norm.comp (hld_diff.continuousOn.comp_continuous (by fun_prop)
          (fun y => by simp; linarith))
      have h2 : Continuous (fun y : ℝ => ‖diffKernel x (σ + y * I)‖) := by
        refine continuous_norm.comp ?_
        unfold diffKernel ker3
        have ha : Continuous (fun y : ℝ => ((x + 2 : ℝ) : ℂ) ^ ((σ + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hb : Continuous (fun y : ℝ => ((x + 1 : ℝ) : ℂ) ^ ((σ + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hc : Continuous (fun y : ℝ => (x : ℂ) ^ ((σ + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hd : Continuous (fun y : ℝ => ((σ + y * I) * ((σ + y * I) + 1) *
            ((σ + y * I) + 2))⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun y => by
            refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
              (intro h; have := congr_arg Complex.re h; simp at this; linarith)
        exact ((ha.sub (hb.const_mul 2)).add hc).mul hd
      exact h1.mul h2
    have hint_l : Integrable (fun y : ℝ =>
        ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖) := by
      refine (hg_mid_int.1.add hg_tail_int.1).mono' hcont_l.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hdom_pt y
    calc (∫ y : ℝ, ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖)
        ≤ ∫ y : ℝ, (g_mid y + g_tail y) :=
          integral_mono hint_l (hg_mid_int.1.add hg_tail_int.1) hdom_pt
      _ = (∫ y : ℝ, g_mid y) + (∫ y : ℝ, g_tail y) := integral_add hg_mid_int.1 hg_tail_int.1
      _ ≤ B₀ * L₀ * (144 * Real.sqrt x * Real.log x) + B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n) :=
          add_le_add hg_mid_int.2 hg_tail_int.2
  have hpi : (1 / (2 * Real.pi) : ℝ) ≤ 1 / 6 := by
    have := Real.pi_gt_three
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hdiff2_num : |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x| ≤
      29000 * (C + 1) * Real.sqrt x *
        (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
    have h1 := hdiff2_bound.trans (mul_le_mul_of_nonneg_left hint_prod_le (by positivity))
    have h2 : (1 / (2 * Real.pi)) * (B₀ * L₀ * (144 * Real.sqrt x * Real.log x) +
        B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n)) ≤
        (1 / 6 : ℝ) * (B₀ * L₀ * (144 * Real.sqrt x * Real.log x) +
        B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n)) :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    have h3 : (1 / 6 : ℝ) * (B₀ * L₀ * (144 * Real.sqrt x * Real.log x) +
        B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n)) =
        (C + 1) * Real.sqrt x *
          (1152 * (Real.log x) ^ 3 * Real.log D + 3456 * n * (Real.log x) ^ 4 +
           1536 * (Real.log x) ^ 2 * Real.log D + 4608 * n * (Real.log x) ^ 3 +
           3072 * n * (Real.log x) ^ 2) := by
      simp only [B₀, L₀]; ring
    have hC1 : 0 ≤ C + 1 := by linarith [hconv.C_pos]
    have hpow23 : (Real.log x) ^ 2 ≤ (3 / 2 : ℝ) * (Real.log x) ^ 3 := by
      have : (2 / 3 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by
        calc (2 / 3 : ℝ) * (Real.log x) ^ 2 ≤ Real.log x * (Real.log x) ^ 2 :=
              mul_le_mul_of_nonneg_right hlogx_gt.le (sq_nonneg _)
          _ = (Real.log x) ^ 3 := by ring
      linarith
    have hpow34 : (Real.log x) ^ 3 ≤ (3 / 2 : ℝ) * (Real.log x) ^ 4 := by
      have : (2 / 3 : ℝ) * (Real.log x) ^ 3 ≤ (Real.log x) ^ 4 := by
        calc (2 / 3 : ℝ) * (Real.log x) ^ 3 ≤ Real.log x * (Real.log x) ^ 3 :=
              mul_le_mul_of_nonneg_right hlogx_gt.le (by positivity)
          _ = (Real.log x) ^ 4 := by ring
      linarith
    have hpow24 : (Real.log x) ^ 2 ≤ (9 / 4 : ℝ) * (Real.log x) ^ 4 := by linarith
    refine (h1.trans h2).trans ?_
    rw [h3]
    have hinner_le :
        1152 * (Real.log x) ^ 3 * Real.log D + 3456 * n * (Real.log x) ^ 4 +
        1536 * (Real.log x) ^ 2 * Real.log D + 4608 * n * (Real.log x) ^ 3 +
        3072 * n * (Real.log x) ^ 2 ≤
        29000 * (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
      have hD0 := hlogD_nonneg
      have hn0 : 0 ≤ n := by linarith only [hn_ge1]
      have h23D : (Real.log x) ^ 2 * Real.log D ≤ (3 / 2 : ℝ) * ((Real.log x) ^ 3 * Real.log D) :=
        by nlinarith only [hpow23, hD0]
      have h34n : n * (Real.log x) ^ 3 ≤ (3 / 2 : ℝ) * (n * (Real.log x) ^ 4) :=
        by nlinarith only [hpow34, hn0]
      have h24n : n * (Real.log x) ^ 2 ≤ (9 / 4 : ℝ) * (n * (Real.log x) ^ 4) :=
        by nlinarith only [hpow24, hn0]
      have h4n0 : 0 ≤ n * (Real.log x) ^ 4 := by positivity
      have h3D0 : 0 ≤ (Real.log x) ^ 3 * Real.log D := by positivity
      linarith only [h23D, h34n, h24n, h4n0, h3D0]
    have hmul := mul_le_mul_of_nonneg_left hinner_le (mul_nonneg hC1 (Real.sqrt_nonneg x))
    linarith [show 29000 * (C + 1) * Real.sqrt x *
        (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) =
      (C + 1) * Real.sqrt x *
        (29000 * (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D)) by ring]
  -- Finish via `psiDedekind K x ≤ Δ₂ ψ₂(K, x) ≤ psiDedekind K (x + 2)`.
  obtain ⟨hsand_lo, hsand_hi⟩ := psiDedekind_le_diff2_psi2_le K (by linarith : (0 : ℝ) ≤ x)
  have hgap := psiDedekind_add_two_sub_le K hx
  have hgap_le : 3 * n * Real.log (x + 2) ≤
      1000 * (C + 1) * Real.sqrt x *
        (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
    have hn0 : 0 ≤ n := by linarith only [hn_ge1]
    have h1 : 3 * n * Real.log (x + 2) ≤ 9 * n * Real.log x := by
      nlinarith only [hlog_x2_le, hn0]
    have hsqx : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hx])
    have hC1 : (1 : ℝ) ≤ C + 1 := by linarith only [hconv.C_pos]
    have hlog14 : Real.log x ≤ 4 * (Real.log x) ^ 4 := by
      have h2 : (4 / 9 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx_gt]
      have h3 : (8 / 27 : ℝ) ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_gt, h2]
      nlinarith only [hlogx_pos, h3]
    have hterm : 9 * n * Real.log x ≤ 1000 * n * (Real.log x) ^ 4 := by
      nlinarith only [hlog14, hn0, hlogx_pos]
    have hterm2 : 1000 * n * (Real.log x) ^ 4 ≤
        1000 * (C + 1) * Real.sqrt x *
          (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
      have hnonneg : 0 ≤ (Real.log x) ^ 3 * Real.log D := by positivity
      have hprod : (1 : ℝ) ≤ (C + 1) * Real.sqrt x := by nlinarith only [hC1, hsqx]
      have hbase : 0 ≤ n * (Real.log x) ^ 4 := by positivity
      nlinarith only [hprod, hbase, hnonneg]
    linarith only [h1, hterm, hterm2]
  have hdiff_abs : |psiDedekind K x - x| ≤
      |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x| +
        (psiDedekind K (x + 2) - psiDedekind K x) := by
    rw [abs_le]
    have hd_abs := abs_le.mp (le_refl |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x|)
    constructor <;> linarith only [hsand_lo, hsand_hi, hd_abs.1, hd_abs.2]
  linarith only [hdiff_abs, hdiff2_num, hgap, hgap_le]

/-- Corollary from `HasCompletedDedekindZeta` (output of `ARTIN-B3`) with universal constant
`C₀ = 570000` independent of `K` and `x`. -/
theorem psiDedekind_sub_id_le_of_completed {Z ξ : ℂ → ℂ}
    (hcomp : HasCompletedDedekindZeta K Z ξ)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 2 ≤ x) :
    |psiDedekind K x - x| ≤
      570000 * Real.sqrt x *
        ((Module.finrank ℚ K : ℝ) * (Real.log x) ^ 4 +
          (Real.log x) ^ 3 * Real.log |(NumberField.discr K : ℝ)|) := by
  have h := psiDedekind_sub_id_le K (hasConvexDedekindZeta_of_completed K hcomp) hERH hx
  linarith [show (30000 : ℝ) * (18 + 1) = 570000 by norm_num]

end ExplicitFormula

end

end ArtinLayerB
end

section
-- PrimeWeights.lean, adapted to a single source.
/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean 4.33.1 port: use the equivalent ite_eq_right_iff.mpr. -/

/-!
# Prime-weight comparison extracted for Wilson
Source: https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/FormalConjecturesProofs/Artin/ERHReduction.lean
Credit: Skyler Niedzielski, Lean proof of Hooley's theorem, port by Mark Vladimir Prizmic.
Changes for this local proof: keep the first comparison only, remove unused imports,
and make the degree at one and the prime-weight estimate public. The original
bodies are retained. Apache 2.0 license included in LICENSE-APACHE-NIEDZIELSKI.
-/
open ArtinLayerA Complex Filter NumberField Topology
open scoped BigOperators Classical
namespace ArtinLayerB
noncomputable section
private lemma kummerField_isGalois (a : ℤ) (k : ℕ) : IsGalois ℚ (KummerField a k) :=
  by
    have : Polynomial.IsSplittingField ℚ (KummerField a k) (Polynomial.X ^ k - Polynomial.C (a : ℚ)) :=
      Polynomial.IsSplittingField.splittingField _
    have : Normal ℚ (KummerField a k) :=
      Normal.of_isSplittingField (Polynomial.X ^ k - Polynomial.C (a : ℚ))
    exact IsGalois.mk

theorem kummerDeg_one (a : ℤ) : kummerDeg a 1 = 1 := by
  unfold kummerDeg
  set P : Polynomial ℚ := Polynomial.X ^ 1 - Polynomial.C (a : ℚ)
  have hP_ne : P ≠ 0 := by
    simpa [P, pow_one] using Polynomial.X_sub_C_ne_zero (a : ℚ)
  have htop : (⊤ : Subalgebra ℚ P.SplittingField) = ⊥ := by
    have hs : Algebra.adjoin ℚ (P.rootSet P.SplittingField) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet P
    rw [← hs, eq_bot_iff, Algebra.adjoin_le_iff]
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hP_ne] at hx
    simp only [P, Polynomial.aeval_sub, pow_one, Polynomial.aeval_X,
      Polynomial.aeval_C, sub_eq_zero] at hx
    rw [hx]
    exact Algebra.mem_bot.mpr ⟨(a : ℚ), rfl⟩
  have hsurj : Function.Surjective (Algebra.linearMap ℚ P.SplittingField) := fun v => by
    have hv : v ∈ (⊥ : Subalgebra ℚ P.SplittingField) := htop ▸ Algebra.mem_top
    rcases Algebra.mem_bot.mp hv with ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  have heq := LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective (Algebra.linearMap ℚ P.SplittingField)
      ⟨RingHom.injective (algebraMap ℚ P.SplittingField), hsurj⟩)
  rw [← heq, Module.finrank_self]

private lemma mem_primesOverFinset_iff_isMaximal (L : Type*) [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 L)) :
    P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L) ↔
      P.IsMaximal ∧ (p : 𝓞 L) ∈ P := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  rw [IsDedekindDomain.mem_primesOverFinset_iff hne]
  constructor
  · rintro ⟨hP, hlies⟩
    have hmem : (p : 𝓞 L) ∈ P := by
      simpa using (Ideal.liesOver_span_iff hP.ne_top hpZ).mp hlies
    have hbot : P ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact hp.ne_zero (by exact_mod_cast hmem)
    exact ⟨hP.isMaximal hbot, hmem⟩
  · rintro ⟨hP, hmem⟩
    exact ⟨hP.isPrime, (Ideal.liesOver_span_iff hP.ne_top hpZ).mpr (by simpa using hmem)⟩

private lemma card_primesOverFinset_mul (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)).card *
      ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L)) = Module.finrank ℚ L := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal hne
  rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hne,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/ℚ),
    IsGaloisGroup.card_eq_finrank Gal(L/ℚ) ℚ L]

open Classical in
private lemma dedekindVonMangoldt_kummer_prime {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    dedekindVonMangoldt (KummerField a k) p =
      if splitsInKummer a k p then (kummerDeg a k : ℝ) * Real.log (p : ℝ) else 0 := by
  let L := KummerField a k
  have : IsGalois ℚ L := kummerField_isGalois a k
  let S : Finset (Ideal (𝓞 L)) := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)
  have hiff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      (∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p) ↔ Ideal.absNorm v.asIdeal = p := by
    intro v
    constructor
    · rintro ⟨m, hm1, hm⟩
      have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_of_heightOne L v
      have hdvd : Ideal.absNorm v.asIdeal ∣ p := by
        rw [← hm]; exact dvd_pow_self _ (by omega)
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
    · intro heq; exact ⟨1, le_rfl, by simpa using heq⟩
  -- Compute the sum over `v : HeightOneSpectrum (𝓞 L)` by restricting to `S.filter (absNorm = p)`.
  let T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :=
    (S.filter fun P => Ideal.absNorm P = p).attach.map
      ⟨fun ⟨P, hP⟩ =>
        have hP' := Finset.mem_filter.mp hP
        have hmax := ((mem_primesOverFinset_iff_isMaximal L hp P).mp hP'.1).1
        have hne : P ≠ ⊥ := by
          intro hb
          have hmem := ((mem_primesOverFinset_iff_isMaximal L hp P).mp hP'.1).2
          rw [hb, Ideal.mem_bot] at hmem
          exact hp.ne_zero (by exact_mod_cast hmem)
        ⟨P, hmax.isPrime, hne⟩,
       fun ⟨P₁, _⟩ ⟨P₂, _⟩ h => by
         have hEq : P₁ = P₂ := congr_arg IsDedekindDomain.HeightOneSpectrum.asIdeal h
         exact Subtype.ext hEq⟩
  unfold dedekindVonMangoldt
  rw [tsum_eq_sum (s := T) (fun v hv => by
    have hnot : ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p := by
      rw [hiff]
      intro hnorm
      apply hv
      rw [Finset.mem_map]
      have hmemS : v.asIdeal ∈ S :=
        (mem_primesOverFinset_iff_isMaximal L hp v.asIdeal).mpr
          ⟨v.isMaximal, mem_of_absNorm_eq_prime hnorm⟩
      refine ⟨⟨v.asIdeal, Finset.mem_filter.mpr ⟨hmemS, hnorm⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact IsDedekindDomain.HeightOneSpectrum.ext rfl
    simp only [hnot, ↓reduceIte])]
  have hsum_T : (∑ v ∈ T, if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((S.filter fun P => Ideal.absNorm P = p).card : ℝ) * Real.log (p : ℝ) := by
    have hcongr : (∑ v ∈ T, if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p then
          Real.log (Ideal.absNorm v.asIdeal) else 0) =
        ∑ _v ∈ T, Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_map] at hv
      rcases hv with ⟨⟨P, hP⟩, _, hv_eq⟩
      have hasId : v.asIdeal = P := by rw [← hv_eq]; rfl
      have hnorm : Ideal.absNorm v.asIdeal = p := by
        rw [hasId]; exact (Finset.mem_filter.mp hP).2
      rw [hiff, hnorm]
      simp
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_map, Finset.card_attach]
  rw [hsum_T]
  have hcard : (S.filter fun P => Ideal.absNorm P = p).card =
      if splitsInKummer a k p then kummerDeg a k else 0 := by
    split_ifs with hs
    · rw [Finset.filter_true_of_mem]
      · have h := card_primesOverFinset_mul L hp
        obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime L hp
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have : P.IsPrime := hPmax.isPrime
        have : P.LiesOver (Ideal.span {(p : ℤ)}) :=
          (Ideal.liesOver_span_iff hPmax.ne_top hpZ).mpr (by simpa using hpP)
        have he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) = 1 := by
          rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(L/ℚ)]
          have : Algebra.IsUnramifiedAt ℤ P :=
            (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hpZ).mp
              (not_dvd_discr_kummerField ha0 hk hp hpk hpa) P hPmax.isPrime (by simpa using hpP)
          exact Ideal.ramificationIdx_eq_one P ℤ
        have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L) = 1 := by
          rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(L/ℚ)]
          have hn := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
          rw [Int.natAbs_natCast, absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hs hPmax hpP] at hn
          exact Nat.pow_right_injective hp.two_le (hn.trans (pow_one p).symm)
        rw [he, hf, mul_one, mul_one] at h
        exact h
      · intro P hP
        obtain ⟨hmax, hmem⟩ := (mem_primesOverFinset_iff_isMaximal L hp P).mp hP
        exact absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hs hmax hmem
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP hnorm
      obtain ⟨hmax, -⟩ := (mem_primesOverFinset_iff_isMaximal L hp P).mp hP
      exact hs ((splitsInKummer_iff_exists_absNorm_eq ha0 hk hp hpk hpa).mpr ⟨P, hmax, hnorm⟩)
  rw [hcard]
  split_ifs <;> simp

private lemma sum_log_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
  have hprod_le : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ N.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
  exact Real.log_le_log hprod_pos hprod_le

theorem psiDedekind_div_sub_sum_log_split_le {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {x : ℕ} (hx : 2 ≤ x) :
    |psiDedekind (KummerField a k) (x : ℝ) / (kummerDeg a k : ℝ) -
      ∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)| ≤
      4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 +
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
  classical
  let L := KummerField a k
  set n : ℝ := (kummerDeg a k : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hpsi_eq : psiDedekind L (x : ℝ) / n =
      ∑ m ∈ Finset.range x, dedekindVonMangoldt L m / n := by
    unfold psiDedekind
    rw [Nat.ceil_natCast, Finset.sum_div]
  have hsplit_eq : (∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) =
      ∑ m ∈ Finset.range x, if splitsInKummer a k m then Real.log (m : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [hpsi_eq, hsplit_eq, ← Finset.sum_sub_distrib]
  -- Pointwise: every term in `Finset.range x` is `≥ 0` and vanishes on good primes (`p ∤ k * a`)!
  have hterm_nn : ∀ m ∈ Finset.range x,
      0 ≤ dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0) := by
    intro m _
    split_ifs with hsp
    · have hmp : m.Prime := hsp.1
      have hma : ¬((m : ℤ) ∣ a) := hsp.2.1
      have hmk : ¬(m ∣ k) := by
        intro hd
        have h1 : m ∣ m - 1 := dvd_trans hd hsp.2.2.1
        have h2 : m ∣ 1 := (Nat.dvd_sub_iff_right hmp.pos dvd_rfl).mp h1
        exact hmp.not_dvd_one h2
      rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hmk hma]
      simp only [hsp, ↓reduceIte]
      have : n * Real.log (m : ℝ) / n = Real.log (m : ℝ) := mul_div_cancel_left₀ _ hn_pos.ne'
      linarith
    · rw [sub_zero]
      exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
  rw [abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
  -- Partition `Finset.range x` into: (good primes), (bad primes `p ∣ k * a.natAbs`), (non-primes).
  let badP : Finset ℕ := (k * a.natAbs).primeFactors
  let nonP : Finset ℕ := (Finset.range x).filter fun m =>
    ¬m.Prime ∧ dedekindVonMangoldt L m ≠ 0
  have hsub : (Finset.range x).filter (fun m =>
      dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0) ⊆
      badP ∪ nonP := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmx, hne⟩
    rw [Finset.mem_union]
    by_cases hmp : m.Prime
    · left
      have hbad : m ∣ k ∨ (m : ℤ) ∣ a := by
        by_contra hgood
        push Not at hgood
        apply hne
        rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hgood.1 hgood.2]
        split_ifs
        · rw [mul_div_cancel_left₀ _ hn_pos.ne', sub_self]
        · simp
      have ha_pos : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      refine Nat.mem_primeFactors.mpr ⟨hmp, ?_, Nat.mul_ne_zero (by omega) ha_pos⟩
      rcases hbad with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp h2) _
    · right
      refine Finset.mem_filter.mpr ⟨hmx, hmp, fun h0 => hne ?_⟩
      have hnot : ¬splitsInKummer a k m := fun hs => hmp hs.1
      simp [h0, hnot]
  have hsum_le : (∑ m ∈ Finset.range x,
        (dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
      (∑ p ∈ badP, Real.log (p : ℝ)) + ∑ m ∈ nonP, Real.log (x : ℝ) := by
    have hfilt : (∑ m ∈ Finset.range x,
          (dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) =
        ∑ m ∈ (Finset.range x).filter (fun m =>
          dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : dedekindVonMangoldt L m / n -
          (if splitsInKummer a k m then Real.log (m : ℝ) else 0) = 0
      · simp [h]
      · simp [h]
    rw [hfilt]
    have h1 : (∑ m ∈ (Finset.range x).filter (fun m =>
          dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
        ∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      split_ifs with hsp
      · have hmp : m.Prime := hsp.1
        have hma : ¬((m : ℤ) ∣ a) := hsp.2.1
        have hmk : ¬(m ∣ k) := by
          intro hd
          exact hmp.not_dvd_one ((Nat.dvd_sub_iff_right hmp.pos dvd_rfl).mp
            (dvd_trans hd hsp.2.2.1))
        rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hmk hma]
        have hdiv : (kummerDeg a k : ℝ) * Real.log (m : ℝ) / n = Real.log (m : ℝ) :=
          mul_div_cancel_left₀ _ hn_pos.ne'
        simp only [hsp, ↓reduceIte, hdiv, sub_self, le_rfl]
      · rw [sub_zero]
        exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
    have h2 : (∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
        (∑ p ∈ badP, dedekindVonMangoldt L p / n) + ∑ m ∈ nonP, dedekindVonMangoldt L m / n := by
      have hunion := Finset.sum_union_inter (s₁ := badP) (s₂ := nonP)
        (f := fun m => dedekindVonMangoldt L m / n -
          (if splitsInKummer a k m then Real.log (m : ℝ) else 0))
      have hinter_nn : 0 ≤ ∑ m ∈ badP ∩ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
        refine Finset.sum_nonneg fun m hm => ?_
        have hnp : ¬m.Prime := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2.1
        have hnot : ¬splitsInKummer a k m := fun hs => hnp hs.1
        simp only [hnot, ↓reduceIte, sub_zero]
        exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
      have hdrop : ∀ s : Finset ℕ, (∑ m ∈ s,
            (dedekindVonMangoldt L m / n -
              (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
          ∑ m ∈ s, dedekindVonMangoldt L m / n := fun s =>
        Finset.sum_le_sum fun m _ => by
          split_ifs with hsp
          · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hsp.1.one_lt.le)
            linarith
          · linarith
      linarith [hdrop badP, hdrop nonP]
    have hbad_le : (∑ p ∈ badP, dedekindVonMangoldt L p / n) ≤ ∑ p ∈ badP, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact dedekindVonMangoldt_le L hp1
    have hnon_le : (∑ m ∈ nonP, dedekindVonMangoldt L m / n) ≤ ∑ m ∈ nonP, Real.log (x : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmx, _, hne⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact absurd (dedekindVonMangoldt_zero L) hne
        · exact hpos
      have hm_le_x : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_range.mp hmx).le
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact (dedekindVonMangoldt_le L hm1).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm1) hm_le_x) hn_pos.le)
    linarith
  -- Bound the bad-prime sum by `log (2 * k * (|a| + 1))`.
  have hbad_bound : (∑ p ∈ badP, Real.log (p : ℝ)) ≤
      Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
    have hka_pos : 1 ≤ k * a.natAbs := Nat.mul_pos hk (Int.natAbs_pos.mpr ha0)
    refine (sum_log_primeFactors_le (k * a.natAbs) hka_pos).trans ?_
    refine Real.log_le_log (by exact_mod_cast hka_pos) ?_
    push_cast
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have haR : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Bound `nonP.card ≤ 4 * √x * log x` (every `m ∈ nonP` is `p^r` with `p ≤ √x`, `2 ≤ r ≤ log₂ x`).
  have hnon_card : (nonP.card : ℝ) ≤ 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    let P : Finset ℕ := Finset.Icc 2 (Nat.sqrt x)
    let E : Finset ℕ := Finset.Icc 2 (Nat.log 2 x)
    have hcov : nonP ⊆ (P ×ˢ E).image (fun pr => pr.1 ^ pr.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmx, hnotP, hne⟩
      have hmx' : m < x := Finset.mem_range.mp hmx
      have hex : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m := by
        by_contra hno
        apply hne
        unfold dedekindVonMangoldt
        have hzero : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
            (if ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m then
              Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := fun v =>
          ite_eq_right_iff.mpr fun h => absurd ⟨v, h⟩ hno
        simp_rw [hzero, tsum_zero]
      rcases hex with ⟨v, r, hr1, hr_eq⟩
      set p : Nat.Primes := primeUnder L v
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : v.asIdeal.IsPrime := v.isPrime
      have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
        ⟨(under_eq_span_primeUnder L v).symm⟩
      set f : ℕ := v.asIdeal.inertiaDeg ℤ
      have hf1 : 1 ≤ f := v.asIdeal.inertiaDeg_pos ℤ
      have hnorm_v : Ideal.absNorm v.asIdeal = (p : ℕ) ^ f := by
        simpa [f] using (Ideal.natAbs_pow_inertiaDeg ((p : ℕ) : ℤ) v.asIdeal).symm
      have hm_pow : (p : ℕ) ^ (f * r) = m := by rw [pow_mul, ← hnorm_v, hr_eq]
      have hfr2 : 2 ≤ f * r := by
        by_contra hlt
        have hfr1 : f * r = 1 := by nlinarith
        rw [hfr1, pow_one] at hm_pow
        exact hnotP (hm_pow ▸ p.prop)
      have hp_le : (p : ℕ) ≤ Nat.sqrt x := by
        rw [Nat.le_sqrt]
        calc (p : ℕ) * (p : ℕ) = (p : ℕ) ^ 2 := (sq _).symm
          _ ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_right p.prop.pos hfr2
          _ = m := hm_pow
          _ ≤ x := hmx'.le
      have hfr_le : f * r ≤ Nat.log 2 x := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ (f * r) ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_left p.prop.two_le _
          _ = m := hm_pow
          _ ≤ x := hmx'.le
      rw [Finset.mem_image]
      exact ⟨((p : ℕ), f * r), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.prop.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hfr2, hfr_le⟩⟩, hm_pow⟩
    have hcard_nat : nonP.card ≤ Nat.sqrt x * Nat.log 2 x := by
      calc nonP.card ≤ ((P ×ˢ E).image (fun pr => pr.1 ^ pr.2)).card := Finset.card_le_card hcov
        _ ≤ (P ×ˢ E).card := Finset.card_image_le
        _ = P.card * E.card := Finset.card_product P E
        _ ≤ Nat.sqrt x * Nat.log 2 x := by
            have hP : P.card ≤ Nat.sqrt x := by simp [P]
            have hE : E.card ≤ Nat.log 2 x := by simp [E]
            exact Nat.mul_le_mul hP hE
    have hsqrt_le : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le x
    have hlog2_le : (Nat.log 2 x : ℝ) ≤ 4 * Real.log (x : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    calc (nonP.card : ℝ) ≤ (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ Real.sqrt (x : ℝ) * (4 * Real.log (x : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring
  have hnon_sum :
      (∑ _m ∈ nonP, Real.log (x : ℝ)) ≤ 4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (nonP.card : ℝ) * Real.log (x : ℝ)
        ≤ (4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_right hnon_card hlogx_pos.le
      _ = 4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by ring
  linarith

end
end ArtinLayerB
end
section
section Fields
/-! # The splitting field of X^r − 10 for prime r
A valuation at 2 gives degree r for one root. A ratio of two distinct
roots supplies a primitive r-th root of unity and degree r−1.
The two coprime divisors force the required lower bound.
-/
open Polynomial Module NumberField
open scoped IntermediateField
noncomputable section
namespace WilsonInterval.Kummer

def poly (r : ℕ) : ℚ[X] := X^r - C 10

lemma irreducible {r : ℕ} (hr : r.Prime) : Irreducible (poly r) := by
  refine X_pow_sub_C_irreducible_of_prime hr ?_
  intro a h
  have hv := congrArg (padicValRat 2) h
  have h10 : padicValNat 2 10 = 1 := by
    have lo : 1 ≤ padicValNat 2 10 := (padicValNat_dvd_iff_le (by decide : 10 ≠ 0)).mp (by decide)
    have hi : ¬ 2 ≤ padicValNat 2 10 := mt (padicValNat_dvd_iff_le (by decide : 10 ≠ 0)).mpr (by decide)
    omega
  rw [padicValRat.pow, show (10:ℚ) = ((10:ℕ):ℚ) by norm_num, padicValRat.of_nat, h10,
    Nat.cast_one] at hv
  have hdiv : (r:ℤ) ∣ 1 := ⟨_,hv.symm⟩
  exact hr.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hdiv))

lemma sep {r : ℕ} (hr : r.Prime) : (poly r).Separable :=
  (irreducible hr).separable

lemma root_eq {r : ℕ} {K : Type} [Field K] [NumberField K] {a : K}
    (ha : a ∈ (poly r).rootSet K) : a^r = 10 := by
  simpa [poly,sub_eq_zero] using (mem_rootSet.mp ha).2

variable {r : ℕ} {K : Type} [Field K] [NumberField K]

lemma root_ne {a : K} (hr : r.Prime) (ha : a ^ r = 10) : a ≠ 0 := by
  rintro rfl
  rw [zero_pow hr.ne_zero] at ha
  norm_num at ha

lemma pair (hr : r.Prime) (K : Type) [Field K] [NumberField K]
    [IsSplittingField ℚ K (poly r)] :
    ∃ a w : K, a^r = 10 ∧ IsPrimitiveRoot w r := by
  have hc := card_rootSet_eq_natDegree (sep hr) (IsSplittingField.splits K (poly r))
  rw [show (poly r).natDegree = r from natDegree_X_pow_sub_C] at hc
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp (hc.symm ▸ hr.one_lt : 1 < Fintype.card ((poly r).rootSet K))
  have ha := root_eq a.property
  have hb := root_eq b.property
  have ane := root_ne hr ha
  have h : (b.val / a.val)^r = 1 := by rw [div_pow,ha,hb,div_self (by norm_num)]
  refine ⟨a,b.val / a.val,ha,⟨h,?_⟩⟩
  intro i hi
  by_contra hn
  have he := (pow_eq_one_iff_of_coprime (hr.coprime_iff_not_dvd.mpr hn)).mp ⟨h,hi⟩
  exact hab (Subtype.ext ((div_eq_one_iff_eq ane).mp he).symm)

lemma degree_lower (hr : r.Prime) {a w : K} (ha : a^r = 10) (hw : IsPrimitiveRoot w r) :
    r*(r-1) ≤ finrank ℚ K := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have ha' : (poly r) = minpoly ℚ a :=
    minpoly.eq_of_irreducible_of_monic (irreducible hr) (by simp [poly,ha])
      (monic_X_pow_sub_C _ hr.ne_zero)
  have hw' := hw.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hr.pos)
  have da := Module.finrank_dvd_finrank_right ℚ ℚ⟮a⟯ K
  have dw := Module.finrank_dvd_finrank_right ℚ ℚ⟮w⟯ K
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), ← ha',
    poly,natDegree_X_pow_sub_C] at da
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral w), ← hw',
    natDegree_cyclotomic,Nat.totient_prime hr] at dw
  have co : r.Coprime (r-1) := (Nat.coprime_self_sub_right hr.one_le).mpr (Nat.coprime_one_right _)
  exact Nat.le_of_dvd Module.finrank_pos (co.mul_dvd_of_dvd_of_dvd da dw)

end WilsonInterval.Kummer
end
end Fields
end

noncomputable section
open Finset Real
namespace WilsonInterval
def scale (n : ℕ) : ℝ := n * log 10
def reciprocal (r : ℕ) : ℝ := 1 / ((r:ℝ) * (r-1:ℝ))
end WilsonInterval
namespace WilsonEffective
open WilsonInterval Classical
def first (L : ℝ) := Nat.primesLE ⌊exp (0.462*L)⌋₊
lemma first_iff {L : ℝ} {r : ℕ} :
    r ∈ first L ↔ (r:ℝ) ≤ exp (0.462*L) ∧ r.Prime := by
  rw [first,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le]
lemma scale_lower {n : ℕ} (hn : 500 ≤ n) : 1150 ≤ scale n := by
  have h : (500:ℝ) ≤ n := by exact_mod_cast hn
  have b : (2.3:ℝ) ≤ log 10 := by
    rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,log_five_gt_d9]
  exact (by norm_num : (1150:ℝ) ≤ 500*2.3).trans (mul_le_mul h b (by norm_num) (by positivity))

def oneCost (L : ℝ) := 4000000 * exp (L/2) * L^4
def passes (r p : ℕ) : Prop :=
  p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1

def cut (r t : ℕ) := ∑ p ∈ (range t).filter (passes r), log (p:ℝ)
/-- Only the lower estimate for the trivial exponent and upper estimates for
prime exponents are used. Each sum stops strictly before the indicated integer. -/
def Accurate (n : ℕ) : Prop :=
  exp (scale n) - oneCost (scale n) ≤ cut 1 (2*10^n) - cut 1 (10^n) ∧
  ∀ r ∈ first (scale n),
    cut r (2*10^n) - cut r (10^n) ≤ exp (scale n)*reciprocal r + oneCost (scale n)

lemma scale_exp (n : ℕ) : exp (scale n) = (10:ℝ)^n := by
  rw [scale,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 10)]


end WilsonEffective
end
section
/-!
# Numerical comparison of the two explicit errors

The exponent cut is exp(0.462 L). Its field contributes a logarithmic
discriminant at most L times the degree. Both endpoints lie in [X, 2X].
The error for the prime powers is included.
-/
open Real
noncomputable section
namespace WilsonEffective

lemma log_parameter {L : ℝ} (hl : 1150 ≤ L) {r : ℕ} (hr : 1 ≤ r)
    (hsmall : (r:ℝ) ≤ exp (0.462*L)) : log (22*(r:ℝ)) ≤ L/2 := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  rw [log_mul (by norm_num) rp.ne']
  linarith [(log_le_iff_le_exp rp).mpr hsmall,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<22)]

lemma weight_error {L t d D R P S : ℝ} (hl : 1150 ≤ L)
    (lo : exp L ≤ t) (hi : t ≤ 2*exp L) (hd : 0 < d)
    (hD : D ≤ 2*d*R) (hR : R ≤ L/2)
    (hpsi : |P - t| ≤ 570000 * √t * (d * (log t)^4 + (log t)^3 * D))
    (hgap : |P / d - S| ≤ 4 * √t * (log t)^2 + R) :
    |S - t/d| ≤ 2000000 * exp (L/2) * L^4 := by
  have lp : 0 < L := by linarith
  have ep := exp_pos (L/2)
  have le := (exp_pos _).trans_le lo
  have h0 := log_nonneg ((one_le_exp lp.le).trans lo)
  have ht : log t ≤ 1.001*L := by
    apply (log_le_log le hi).trans
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith [log_two_lt_d9]
  have hs : √t ≤ 1.5*exp (L/2) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow, sq (exp _),← exp_add, add_halves]
    linarith [exp_pos L]
  have dd : D ≤ d*L := by linarith only [hD,mul_le_mul_of_nonneg_left hR hd.le]
  have plc : |P/d - t/d| ≤ 1800000*exp (L/2)*L^4 := by
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    apply hpsi.trans
    calc
      _ ≤ 570000 * √t * (d * (log t)^4 + (log t)^3 * (d*L)) := by gcongr
      _ ≤ 570000 * (1.5*exp (L/2)) * (d * (1.001*L)^4 + (1.001*L)^3 * (d*L)) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ d*exp (L/2)*L^4 by positivity]
  have rem : |P/d - S| ≤ 200000*exp (L/2)*L^4 := by
    have ha : L^2 ≤ L^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb : L ≤ L^4 := le_self_pow₀ (by linarith) (by norm_num)
    have hc : L^4 ≤ exp (L/2) * L^4 :=
      le_mul_of_one_le_left (by positivity) (one_le_exp (by linarith))
    apply hgap.trans
    calc
      _ ≤ 4 * (1.5*exp (L/2)) * (1.001*L)^2 + L/2 := by gcongr
      _ ≤ _ := by linarith only [hb,hc,mul_le_mul_of_nonneg_left ha ep.le,
          show 0 ≤ exp (L/2)*L^4 by positivity]
  rw [abs_le] at rem plc ⊢
  constructor <;> linarith only [rem.1,rem.2,plc.1,plc.2]

end WilsonEffective
end
end

section
/-!
# A uniform estimate at both endpoints of every remaining decade

This uses the explicit estimate on the Dedekind Chebyshev function,
not a limit with an unspecified starting point. The strict endpoint
convention in the two prime sums agrees with the prime-ideal result.

Source: https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda
Credit: Skyler Niedzielski for the explicit formula, analytic continuation,
Kummer discriminant bound and splitting comparison, port by Mark Vladimir Prizmic.
The prime-weight comparison is isolated in PrimeWeights.lean with its source credit.
-/

open Finset Real ArtinLayerA ArtinLayerB WilsonInterval WilsonInterval.Kummer
noncomputable section
namespace WilsonEffective
open Classical

/-- Only these radical fields are used in the argument. -/
def ZetaInput : Prop := ∀ r : ℕ, r = 1 ∨ r.Prime → ERH.ExtendedRiemannHypothesis (KummerField 10 r)

lemma field_degree {r : ℕ} (hr : r.Prime) : r*(r-1) ≤ kummerDeg 10 r := by
  let K := KummerField 10 r
  let : Polynomial.IsSplittingField ℚ K (poly r) := by
    unfold poly
    rw [← show ((10:ℤ):ℚ) = 10 by norm_num]
    exact Polynomial.IsSplittingField.splittingField _
  obtain ⟨a,w,ha,hw⟩ := pair hr K
  exact degree_lower hr ha hw

lemma at_endpoint (hz : ZetaInput) {L : ℝ} (hl : 1150 ≤ L)
    {r t : ℕ} (sel : r = 1 ∨ r.Prime) (hr : 1 ≤ r) (hu : (r:ℝ) ≤ exp (0.462*L))
    (lo : exp L ≤ (t:ℝ)) (hi : (t:ℝ) ≤ 2*exp L) :
    |cut r t - (t:ℝ)/(kummerDeg 10 r:ℝ)| ≤ 2000000*exp (L/2)*L^4 := by
  have t2 : (2:ℝ) ≤ t := by linarith [add_one_le_exp L]
  have htn : 2 ≤ t := by exact_mod_cast t2
  let K := KummerField 10 r
  have hd : (0:ℝ) < kummerDeg 10 r :=
    Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K))
  obtain ⟨Z,ξ,comp⟩ := exists_hasCompletedDedekindZeta K
  have hpsi := psiDedekind_sub_id_le_of_completed K comp (hz r sel) t2
  have hD := log_abs_discr_kummerField_le (by decide : (10:ℤ) ≠ 0) hr
  have hgap := psiDedekind_div_sub_sum_log_split_le (by decide : (10:ℤ) ≠ 0) hr htn
  have eq : (2:ℝ)*r*((Int.natAbs 10:ℝ)+1) = 22*r := by norm_num;ring
  rw [eq] at hgap hD
  exact weight_error hl lo hi hd hD (log_parameter hl hr hu) hpsi hgap

theorem two_endpoints (hz : ZetaInput) {n r : ℕ} (hn : 500 ≤ n)
    (sel : r = 1 ∨ r.Prime) (hr : 1 ≤ r) (hu : (r:ℝ) ≤ exp (0.462*scale n)) :
    |cut r (2*10^n) - cut r (10^n) - exp (scale n)/(kummerDeg 10 r:ℝ)| ≤ oneCost (scale n) := by
  have hl := scale_lower hn
  have e : (↑(10^n:ℕ):ℝ) = exp (scale n) := by rw [scale_exp];push_cast;rfl
  have f : (↑(2*10^n:ℕ):ℝ) = 2*exp (scale n) := by rw [Nat.cast_mul,e,Nat.cast_ofNat]
  have xp := exp_pos (scale n)
  have a := at_endpoint hz hl sel hr hu e.ge (by rw [e];linarith)
  have b := at_endpoint hz hl sel hr hu (by rw [f];linarith : exp (scale n) ≤ (↑(2*10^n:ℕ):ℝ)) f.le
  rw [e,abs_le] at a
  rw [f,mul_div_assoc,abs_le] at b
  unfold oneCost
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem accurate_of_zeta (hz : ZetaInput) (n : ℕ) (hn : 500 ≤ n) : Accurate n := by
  have hl := scale_lower hn
  constructor
  · have h := two_endpoints hz hn (r:=1) (Or.inl rfl) le_rfl (by push_cast; exact one_le_exp (by linarith))
    rw [kummerDeg_one,Nat.cast_one,div_one,abs_le] at h
    linarith only [h.1]
  intro r hr
  obtain ⟨hu,pr⟩ := first_iff.mp hr
  have t := (abs_le.mp (two_endpoints hz hn (Or.inr pr) pr.one_le hu)).2
  have rd : (r:ℝ)*(r-1:ℝ) ≤ (kummerDeg 10 r:ℝ) := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (field_degree pr)
    rwa [Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_one] at h
  have rp : (1:ℝ) < r := by exact_mod_cast pr.one_lt
  have b : exp (scale n)/(kummerDeg 10 r:ℝ) ≤ exp (scale n)*reciprocal r := by
    rw [reciprocal,mul_one_div]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) rd
  linarith only [t,b]

end WilsonEffective
end
end

open scoped Classical in
lemma WilsonEffective.directCut (r t : ℕ) :
    (∑ p ∈ (Finset.range t).filter (fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1),
        Real.log (p:ℝ)) = WilsonEffective.cut r t := by
  unfold WilsonEffective.cut
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, WilsonEffective.passes]

theorem convertCounts : (∀ n : ℕ, 500 ≤ n →
    let L : ℝ := n * Real.log 10
    let err := 4000000 * Real.exp (L/2) * L^4
    let cut := fun r t : ℕ =>
      ∑ p ∈ (Finset.range t).filter (fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1),
        Real.log (p:ℝ)
    Real.exp L - err ≤ cut 1 (2*10^n) - cut 1 (10^n) ∧
    ∀ r ∈ Nat.primesLE ⌊Real.exp (0.462*L)⌋₊,
      cut r (2*10^n) - cut r (10^n) ≤ Real.exp L * (1 / ((r:ℝ)*(r-1:ℝ))) + err) ↔
    ∀ n, 500 ≤ n → WilsonEffective.Accurate n := by
  simp only [WilsonEffective.directCut]
  rfl

theorem OMA.solution : OMA.R_oeis_a205989_R2.H3 := by
  intro hz
  apply convertCounts.mpr
  exact WilsonEffective.accurate_of_zeta (fun r sel => hz r sel)

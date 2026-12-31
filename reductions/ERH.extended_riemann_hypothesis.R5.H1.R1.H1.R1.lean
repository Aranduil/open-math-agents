import OMAReductions.R_ERH_extended_riemann_hypothesis_R5_H1_R1
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-
# Aramata (1933) Dedekind Zeta Divisibility Reduction for ERH (`R5.H1.R1.H1.R1`)

Reduces `ERH.extended_riemann_hypothesis.R5.H1.R1.H1` (Aramata-Brauer zero transfer: for any
number field `K₀` of degree `[K₀ : ℚ] ≤ 2` embedding into a Galois number field `L / ℚ`, every
critical-strip zero of `ζ_{K₀}` is also a zero of `ζ_L`) to the entirety of nontrivial 1D cyclic
Artin L-functions (Hecke 1917/1920), split cleanly by extension degree:
- `H1`: Entirety of nontrivial 1D cyclic Artin L-functions for quadratic extensions `[L : E] = 2`.
- `H2`: Entirety of nontrivial 1D cyclic Artin L-functions for cyclic extensions `2 < [L : E]`.

Inside `main`, we prove unconditionally in stock Mathlib:
1. **Aramata's 1933 positive-coefficient character identity:** for every finite group `G`,
   `|G| (reg_G - 1_G) = ∑_{C ≤ G cyclic} ∑_{χ ≠ 1} m(C, χ) Ind_C^G(χ)` with nonnegative integer
   multiplicities `m(C, χ) = φ(|C|) - ∑_{⟨y⟩ = C} χ(y) ∈ ℕ` (proved via Möbius inversion on
   roots of unity).
2. **Euler product of Dedekind zeta:** `NumberField.dedekindZeta K s = ∏'_p (1 - N(p)^{-s})⁻¹`
   for `Re s > 1`.
3. **Mackey local Frobenius/inertia identity (all primes, ramified and unramified):** at every
   nonzero prime `q` of `𝓞 K₀` and every `m ≥ 1`, the inertia-averaged induced character
   `|I|⁻¹ ∑_{h ∈ I} Ind_C^G(χ)(φ^m h)` matches `∑_{p | q, f(p/q) | m} f(p/q) a_p(χ)^{m/f(p/q)}`.
4. **Global factorization & zero transfer:** exponentiating the summed log-series yields
   `ζ_L(s)^|G| = ζ_{K₀}(s)^|G| * ∏_{C, χ ≠ 1} L(s, χ)^{m(C, χ)}` for `Re s > 1`. Analytic
   uniqueness on `ℂ \ {1}` extends this identity to `{1}ᶜ`, so `Z_K(s) = 0 → Z_L(s) = 0`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R5_H1_R1_H1_R1

open NumberField Ideal IsDedekindDomain
open scoped Classical nonZeroDivisors Pointwise

section Helpers

-- ### Part 1: Analytic Continuation Uniqueness on `{1}ᶜ`

private lemma eqOn_compl_one_of_eq_on_re_gt_one {Z₁ Z₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ Z₁ {1}ᶜ) (h₂ : DifferentiableOn ℂ Z₂ {1}ᶜ)
    (heq : ∀ s : ℂ, 1 < s.re → Z₁ s = Z₂ s) :
    ∀ s : ℂ, s ≠ 1 → Z₁ s = Z₂ s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected
  have han₁ : AnalyticOnNhd ℂ Z₁ {1}ᶜ := h₁.analyticOnNhd hopen
  have han₂ : AnalyticOnNhd ℂ Z₂ {1}ᶜ := h₂.analyticOnNhd hopen
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have hev : Z₁ =ᶠ[nhds (2 : ℂ)] Z₂ := by
    have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2U : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
    exact Filter.eventually_of_mem (hU.mem_nhds h2U) heq
  intro s hs
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hconn h2mem hev hs

-- ### Part 2: Finite Cyclic Characters & Aramata's 1933 Positive-Coefficient Identity

private lemma norm_char_eq_one {H : Type*} [Group H] [Fintype H] (χ : H →* ℂ) (h : H) :
    ‖χ h‖ = 1 := by
  have hpow : χ h ^ Fintype.card H = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hnorm : ‖χ h‖ ^ Fintype.card H = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hnn : 0 ≤ ‖χ h‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ h‖ ^ Fintype.card H < 1 := pow_lt_one₀ hnn hlt hpos.ne'
    linarith
  · have : 1 < ‖χ h‖ ^ Fintype.card H := one_lt_pow₀ hgt hpos.ne'
    linarith

private lemma char_sum_subgroup {H : Type*} [Group H] [Fintype H] (χ : H →* ℂ) :
    ∑ h : H, χ h = if χ = 1 then (Fintype.card H : ℂ) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · have hex : ∃ g : H, χ g ≠ 1 := by
      by_contra hall
      push Not at hall
      apply h1; ext x; exact hall x
    obtain ⟨g, hg⟩ := hex
    have hshift : χ g * ∑ h : H, χ h = ∑ h : H, χ h := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      simp [map_mul]
    have h0 : (χ g - 1) * ∑ h : H, χ h = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hg)

private lemma geom_sum_root_of_unity {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) :
    ∑ k ∈ Finset.range n, ζ ^ k = if ζ = 1 then (n : ℂ) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · have hmul : (ζ - 1) * ∑ k ∈ Finset.range n, ζ ^ k = ζ ^ n - 1 := by
      rw [mul_comm]; exact geom_sum_mul ζ n
    rw [hζ, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)

private lemma pow_inj_of_lt_orderOf {C : Type*} [Group C] {g : C} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (hab : g ^ a = g ^ b) : a = b := by
  have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

private lemma orderOf_eq_card_of_zpowers {C : Type*} [Group C] [Fintype C]
    {g : C} (hg : ∀ x : C, x ∈ Subgroup.zpowers g) : orderOf g = Fintype.card C := by
  rw [← Fintype.card_zpowers]
  refine Fintype.card_congr
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, hg x⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

private noncomputable def cyclicEquiv {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) :
    Multiplicative (ZMod (Fintype.card C)) ≃* C :=
  let n : ℕ := Fintype.card C
  let f : Multiplicative (ZMod n) →* C :=
    { toFun := fun a => g ^ (Multiplicative.toAdd a).val
      map_one' := by
        have : (Multiplicative.toAdd (1 : Multiplicative (ZMod n))).val = 0 := by simp
        rw [this, pow_zero]
      map_mul' := fun a b => by
        have : NeZero n := ⟨Fintype.card_pos.ne'⟩
        change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hord : orderOf g = n := orderOf_eq_card_of_zpowers hg
        set s : ℕ := (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val
        have : g ^ (s % orderOf g) = g ^ s := pow_mod_orderOf g s
        simpa [hord] using this }
  MulEquiv.ofBijective f
    ⟨by
        intro a b hab
        have : NeZero n := ⟨Fintype.card_pos.ne'⟩
        have hord : orderOf g = n := orderOf_eq_card_of_zpowers hg
        have hlt1 : (Multiplicative.toAdd a).val < orderOf g := by
          rw [hord]; exact (Multiplicative.toAdd a).val_lt
        have hlt2 : (Multiplicative.toAdd b).val < orderOf g := by
          rw [hord]; exact (Multiplicative.toAdd b).val_lt
        have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val :=
          pow_inj_of_lt_orderOf hlt1 hlt2 hab
        exact Multiplicative.toAdd.injective (ZMod.val_injective n hval),
      by
        intro x
        obtain ⟨m, rfl⟩ := hg x
        have : NeZero n := ⟨Fintype.card_pos.ne'⟩
        have hord : orderOf g = n := orderOf_eq_card_of_zpowers hg
        refine ⟨Multiplicative.ofAdd (m : ZMod n), ?_⟩
        change g ^ ((m : ZMod n).val : ℕ) = g ^ m
        rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp)⟩

private noncomputable def cyclicCharOfIdx {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (k : Fin (Fintype.card C)) : C →* ℂ :=
  let n : ℕ := Fintype.card C
  let e : Multiplicative (ZMod n) ≃* C := cyclicEquiv g hg
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
  { toFun := fun x => ζ ^ (Multiplicative.toAdd (e.symm x)).val
    map_one' := by simp
    map_mul' := fun x y => by
      have : NeZero n := ⟨Fintype.card_pos.ne'⟩
      rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
      have hζn : ζ ^ n = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
            (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn0]
        rw [harg]
        exact Complex.exp_nat_mul_two_pi_mul_I k.val
      have hmod : ∀ a : ℕ, ζ ^ (a % n) = ζ ^ a := fun a => by
        conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hζn, one_pow, one_mul]
      exact hmod _ }

private lemma cyclicCharOfIdx_apply_pow {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (k : Fin (Fintype.card C)) (j : ℕ) :
    cyclicCharOfIdx g hg k (g ^ j) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (Fintype.card C : ℂ)) ^ j := by
  have hn : 0 < Fintype.card C := Fintype.card_pos
  have : NeZero (Fintype.card C) := ⟨hn.ne'⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (Fintype.card C : ℂ))
  have h1 : cyclicCharOfIdx g hg k g = ζ := by
    have he1 : (cyclicEquiv g hg).symm g = Multiplicative.ofAdd (1 : ZMod (Fintype.card C)) := by
      rw [MulEquiv.symm_apply_eq]
      symm
      change g ^ (1 : ZMod (Fintype.card C)).val = g
      by_cases h1n : Fintype.card C = 1
      · have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp h1n.le
        have hg1 : g = 1 := Subsingleton.elim g 1
        rw [hg1, one_pow]
      · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
    change ζ ^ (Multiplicative.toAdd ((cyclicEquiv g hg).symm g)).val = ζ
    rw [he1]
    change ζ ^ (1 : ZMod (Fintype.card C)).val = ζ
    by_cases h1n : Fintype.card C = 1
    · have hk0 : k.val = 0 := by omega
      have hζ1 : ζ = 1 := by simp [ζ, hk0]
      rw [hζ1, one_pow]
    · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
  rw [map_pow, h1]

private lemma cyclicCharOfIdx_eq_one_iff {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (k : Fin (Fintype.card C)) :
    cyclicCharOfIdx g hg k = 1 ↔ k.val = 0 := by
  constructor
  · intro h1
    have hval := congrArg (fun f : C →* ℂ => f g) h1
    have hpow := cyclicCharOfIdx_apply_pow g hg k 1
    rw [pow_one, pow_one] at hpow
    rw [hpow, MonoidHom.one_apply] at hval
    rw [Complex.exp_eq_one_iff] at hval
    obtain ⟨m, hm⟩ := hval
    have hn0 : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hkm : (k.val : ℂ) = (m : ℂ) * (Fintype.card C : ℂ) := by
      apply mul_left_cancel₀ h2piI
      apply mul_right_cancel₀ (inv_ne_zero hn0)
      calc (2 * Real.pi * Complex.I) * (k.val : ℂ) * (Fintype.card C : ℂ)⁻¹
          = 2 * Real.pi * Complex.I * (k.val : ℂ) / (Fintype.card C : ℂ) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I) * ((m : ℂ) * (Fintype.card C : ℂ)) * (Fintype.card C : ℂ)⁻¹ := by
            field_simp [hn0]
    have hkmZ : (k.val : ℤ) = m * (Fintype.card C : ℤ) := by exact_mod_cast hkm
    have hltZ : (k.val : ℤ) < (Fintype.card C : ℤ) := by exact_mod_cast k.isLt
    have hm0 : m = 0 := by nlinarith
    subst hm0
    have : (k.val : ℤ) = 0 := by simpa using hkmZ
    exact_mod_cast this
  · intro hk0
    ext x
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, g ^ j = x := by
      obtain ⟨m, rfl⟩ := hg x
      have : NeZero (Fintype.card C) := ⟨Fintype.card_pos.ne'⟩
      refine ⟨(m : ZMod (Fintype.card C)).val, ?_⟩
      have hord : orderOf g = Fintype.card C := orderOf_eq_card_of_zpowers hg
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp)
    rw [cyclicCharOfIdx_apply_pow, hk0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
      one_pow, MonoidHom.one_apply]

private lemma sum_cyclicCharOfIdx_eq {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (x : C) :
    ∑ k : Fin (Fintype.card C), cyclicCharOfIdx g hg k x =
      if x = 1 then (Fintype.card C : ℂ) else 0 := by
  have hn : 0 < Fintype.card C := Fintype.card_pos
  have : NeZero (Fintype.card C) := ⟨hn.ne'⟩
  have hord : orderOf g = Fintype.card C := by
    rw [← Fintype.card_zpowers]
    refine Fintype.card_congr
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, hg y⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨j, hjlt, rfl⟩ : ∃ j < Fintype.card C, g ^ j = x := by
    obtain ⟨m, rfl⟩ := hg x
    refine ⟨(m : ZMod (Fintype.card C)).val, (m : ZMod (Fintype.card C)).val_lt, ?_⟩
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (Fintype.card C : ℂ))
  have hterm : ∀ k : Fin (Fintype.card C), cyclicCharOfIdx g hg k (g ^ j) = ω ^ k.val := by
    intro k
    rw [cyclicCharOfIdx_apply_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k)]
  have hωn : ω ^ Fintype.card C = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hn0 : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : (Fintype.card C : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (Fintype.card C : ℂ)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn0]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I j
  rw [geom_sum_root_of_unity hωn]
  have hiff : ω = 1 ↔ g ^ j = 1 := by
    constructor
    · intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hn0 : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hjm : (j : ℂ) = (m : ℂ) * (Fintype.card C : ℂ) := by
        apply mul_left_cancel₀ h2piI
        apply mul_right_cancel₀ (inv_ne_zero hn0)
        calc (2 * Real.pi * Complex.I) * (j : ℂ) * (Fintype.card C : ℂ)⁻¹
            = 2 * Real.pi * Complex.I * (j : ℂ) / (Fintype.card C : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * ((m : ℂ) * (Fintype.card C : ℂ)) * (Fintype.card C : ℂ)⁻¹ := by
              field_simp [hn0]
      have hjmZ : (j : ℤ) = m * (Fintype.card C : ℤ) := by exact_mod_cast hjm
      have hjltZ : (j : ℤ) < (Fintype.card C : ℤ) := by exact_mod_cast hjlt
      have hm0 : m = 0 := by nlinarith
      subst hm0
      have hj0 : j = 0 := by exact_mod_cast (show (j : ℤ) = 0 by simpa using hjmZ)
      rw [hj0, pow_zero]
    · intro h1
      have hj0 : j = 0 := by
        have hdvd : Fintype.card C ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one h1
        exact Nat.eq_zero_of_dvd_of_lt hdvd hjlt
      simp [ω, hj0]
  by_cases h : g ^ j = 1
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hω => h (hiff.mp hω)), if_neg h]

private lemma ramanujan_sum_is_int {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ^ n = 1) :
    ∃ z : ℤ, ∑ a ∈ (Finset.range n).filter (fun a => Nat.Coprime a n), ζ ^ a = (z : ℂ) ∧
      z ≤ (Nat.totient n : ℤ) := by
  have hS : ∀ d : ℕ, d ∣ n →
      ∃ s : ℤ, ∑ a ∈ (Finset.range n).filter (fun a => d ∣ a), ζ ^ a = (s : ℂ) := by
    intro d hd
    obtain ⟨q, hq⟩ := hd
    have hdpos : 0 < d := by
      by_contra h0; push Not at h0
      have : d = 0 := by omega
      rw [this, zero_mul] at hq; omega
    have hqpos : 0 < q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hbij : ∑ a ∈ (Finset.range n).filter (fun a => d ∣ a), ζ ^ a =
        ∑ j ∈ Finset.range q, (ζ ^ d) ^ j := by
      symm
      refine Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range]
        have hjlt := Finset.mem_range.mp hj
        exact ⟨by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hjlt hdpos, dvd_mul_right d j⟩
      · intro j₁ _ j₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hdpos heq
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_range] at ha
        obtain ⟨j, rfl⟩ := ha.2
        have hjlt : j < q := by
          rw [hq] at ha
          exact lt_of_mul_lt_mul_left ha.1 (Nat.zero_le d)
        exact ⟨j, Finset.mem_range.mpr hjlt, rfl⟩
      · intro j _
        rw [pow_mul]
    rw [hbij]
    have hζdq : (ζ ^ d) ^ q = 1 := by rw [← pow_mul, ← hq, hζ]
    rw [geom_sum_root_of_unity hζdq]
    split_ifs
    · exact ⟨(q : ℤ), by simp⟩
    · exact ⟨0, by simp⟩
  have hmob : ∀ a : ℕ, (if Nat.Coprime a n then (1 : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd a n).divisors, (ArithmeticFunction.moebius d : ℂ) := by
    intro a
    have hgcd_ne : Nat.gcd a n ≠ 0 := by
      intro h0
      have : n = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    have h2 : ∑ d ∈ (Nat.gcd a n).divisors, (ArithmeticFunction.moebius d : ℤ) =
        if Nat.gcd a n = 1 then 1 else 0 := by
      have := ArithmeticFunction.moebius_mul_coe_zeta
      have hev := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd a n)) this
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hev
      rw [Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius x : ℤ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at hev
      have hsum_eq : ∑ d ∈ (Nat.gcd a n).divisors, (ArithmeticFunction.moebius d : ℤ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd a n / d) =
          ∑ d ∈ (Nat.gcd a n).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hdiv_ne : Nat.gcd a n / d ≠ 0 := by
          intro h0
          have : d * (Nat.gcd a n / d) = Nat.gcd a n := Nat.mul_div_cancel' hdvd
          rw [h0, mul_zero] at this; exact hgcd_ne this.symm
        simp [ArithmeticFunction.zeta_apply, hdiv_ne]
      rw [hsum_eq] at hev
      exact hev
    change (if Nat.gcd a n = 1 then (1 : ℂ) else 0) = _
    have h2C : ∑ d ∈ (Nat.gcd a n).divisors, (ArithmeticFunction.moebius d : ℂ) =
        if Nat.gcd a n = 1 then (1 : ℂ) else 0 := by
      have := congrArg (fun z : ℤ => (z : ℂ)) h2
      push_cast at this
      split_ifs at this ⊢ <;> simpa using this
    exact h2C.symm
  have hsum_eq : ∑ a ∈ (Finset.range n).filter (fun a => Nat.Coprime a n), ζ ^ a =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ a ∈ (Finset.range n).filter (fun a => d ∣ a), ζ ^ a := by
    rw [Finset.sum_filter]
    have h1 : ∑ a ∈ Finset.range n, (if Nat.Coprime a n then ζ ^ a else 0) =
        ∑ a ∈ Finset.range n, ∑ d ∈ n.divisors,
          if d ∣ a then (ArithmeticFunction.moebius d : ℂ) * ζ ^ a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (if Nat.Coprime a n then ζ ^ a else 0) =
        (if Nat.Coprime a n then (1 : ℂ) else 0) * ζ ^ a by split_ifs <;> simp, hmob a,
        Finset.sum_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq]
      exact ⟨fun ⟨⟨hda, hdn⟩, _⟩ => ⟨⟨hdn, hn.ne'⟩, hda⟩, fun ⟨⟨hdn, _⟩, hda⟩ => ⟨⟨hda, hdn⟩, by
        intro h0; exact hn.ne' (Nat.gcd_eq_zero_iff.mp h0).2⟩⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  choose s hs using fun d : n.divisors => hS d.1 (Nat.mem_divisors.mp d.2).1
  refine ⟨∑ d ∈ n.divisors.attach, ArithmeticFunction.moebius d.1 * s d, ?_, ?_⟩
  · rw [hsum_eq, ← Finset.sum_attach n.divisors]
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hs d]
  · set z : ℤ := ∑ d ∈ n.divisors.attach, ArithmeticFunction.moebius d.1 * s d
    have hz_eq : (z : ℂ) = ∑ a ∈ (Finset.range n).filter (fun a => Nat.Coprime a n), ζ ^ a := by
      rw [hsum_eq, ← Finset.sum_attach n.divisors]
      dsimp only [z]; push_cast
      exact Finset.sum_congr rfl fun d _ => by rw [hs d]
    have hnorm_ζ : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [pow_lt_one₀ (norm_nonneg ζ) hlt hn.ne']
      · linarith [one_lt_pow₀ hgt hn.ne']
    have hnorm_le : ‖(z : ℂ)‖ ≤ (Nat.totient n : ℝ) := by
      rw [hz_eq]
      calc ‖∑ a ∈ (Finset.range n).filter (fun a => Nat.Coprime a n), ζ ^ a‖
          ≤ ∑ a ∈ (Finset.range n).filter (fun a => Nat.Coprime a n), ‖ζ ^ a‖ := norm_sum_le _ _
        _ = ∑ _a ∈ (Finset.range n).filter (fun a => Nat.Coprime a n), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun a _ => by rw [norm_pow, hnorm_ζ, one_pow]
        _ = ((Finset.range n).filter (fun a => Nat.Coprime a n)).card := by simp
        _ = (Nat.totient n : ℝ) := by
            congr 1
            rw [Nat.totient_eq_card_coprime]
            congr 1
            ext a
            simp [Nat.coprime_comm]
    have hz_leR : (z : ℝ) ≤ (Nat.totient n : ℝ) := by
      have hre : (z : ℝ) ≤ |((z : ℤ) : ℝ)| := le_abs_self _
      have habs : |((z : ℤ) : ℝ)| = ‖(z : ℂ)‖ := by rw [Complex.norm_intCast]
      linarith
    exact_mod_cast hz_leR

private noncomputable def aramataMult {C : Type*} [Group C] [Fintype C]
    (g : C) (_hg : ∀ x : C, x ∈ Subgroup.zpowers g) (k : Fin (Fintype.card C)) : ℕ :=
  let n := Fintype.card C
  let ζ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
  have hζ : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
        (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn0]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k.val
  let z := (ramanujan_sum_is_int Fintype.card_pos hζ).choose
  ((Nat.totient n : ℤ) - z).toNat

private lemma aramataMult_cast {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (k : Fin (Fintype.card C)) :
    ((aramataMult g hg k : ℕ) : ℂ) =
      (Nat.totient (Fintype.card C) : ℂ) -
        ∑ y ∈ Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤),
          cyclicCharOfIdx g hg k y := by
  let n := Fintype.card C
  have hn : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn.ne'⟩
  have hord : orderOf g = n := by
    rw [← Fintype.card_zpowers]
    refine Fintype.card_congr
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, hg y⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
  have hζ : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
        (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn0]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k.val
  have hspec := (ramanujan_sum_is_int hn hζ).choose_spec
  set z := (ramanujan_sum_is_int hn hζ).choose
  have hnonneg : 0 ≤ (Nat.totient n : ℤ) - z := sub_nonneg.mpr hspec.2
  have hcast : ((aramataMult g hg k : ℕ) : ℂ) = (Nat.totient n : ℂ) - (z : ℂ) := by
    change (((((Nat.totient n : ℤ) - z).toNat : ℕ) : ℂ)) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, Int.cast_sub, Int.cast_natCast]
  rw [hcast, ← hspec.1]
  congr 1
  refine Finset.sum_bij (fun a _ => g ^ a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨m, rfl⟩ := hg y
    have hcop : Nat.Coprime a n := ha.2
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (a : ℤ) * u + (n : ℤ) * v = 1 :=
      ⟨Nat.gcdA a n, Nat.gcdB a n, by
        have h := Nat.gcd_eq_gcd_ab a n
        rw [hcop.gcd_eq_one, Nat.cast_one] at h
        exact h.symm⟩
    have hgpow : (g ^ a) ^ (u * m) = g ^ m := by
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (a : ℤ) * (u * m) = m - (n : ℤ) * (v * m) := by
        have h1 : ((a : ℤ) * u + (n : ℤ) * v) * m = 1 * m := congrArg (· * m) huv
        linarith
      rw [hexp, zpow_sub, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one]
      simp
    exact ⟨u * m, hgpow⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    exact pow_inj_of_lt_orderOf (by rw [hord]; exact ha₁.1) (by rw [hord]; exact ha₂.1) heq
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨m, rfl⟩ := hg y
    set a : ℕ := (m : ZMod n).val
    have halt : a < n := (m : ZMod n).val_lt
    have hga : g ^ a = g ^ m := by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
      have h1 : ((a : ℕ) : ZMod n) = (m : ZMod n) := ZMod.natCast_zmod_val _
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp [h1])
    have hcop : Nat.Coprime a n := by
      have hgmem : g ∈ Subgroup.zpowers (g ^ a) := by
        rw [hga, hy.2]; trivial
      obtain ⟨k, hk⟩ := hgmem
      change (g ^ a) ^ k = g at hk
      rw [← zpow_natCast, ← zpow_mul] at hk
      have h1 : g ^ ((a : ℤ) * k) = g ^ (1 : ℤ) := by simpa using hk
      rw [zpow_eq_zpow_iff_modEq, hord] at h1
      have hdvd : (n : ℤ) ∣ (a : ℤ) * k - 1 := Int.modEq_iff_dvd.mp h1.symm
      obtain ⟨q, hq⟩ := hdvd
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg1 : ((Nat.gcd a n : ℕ) : ℤ) ∣ 1 := by
        have hda : ((Nat.gcd a n : ℕ) : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a n)
        have hdn : ((Nat.gcd a n : ℕ) : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a n)
        have h1eq : (1 : ℤ) = (a : ℤ) * k - (n : ℤ) * q := by linarith
        rw [h1eq]
        exact dvd_sub (dvd_mul_of_dvd_left hda k) (dvd_mul_of_dvd_left hdn q)
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr halt, hcop⟩, hga⟩
  · intro a _
    rw [cyclicCharOfIdx_apply_pow]

private noncomputable def indChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂ) (x : G) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ t : G, if h : t * x * t⁻¹ ∈ H then χ ⟨t * x * t⁻¹, h⟩ else 0

private lemma aramataMult_zero {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) :
    aramataMult g hg ⟨0, Fintype.card_pos⟩ = 0 := by
  have hcast := aramataMult_cast g hg ⟨0, Fintype.card_pos⟩
  have h1 : cyclicCharOfIdx g hg ⟨0, Fintype.card_pos⟩ = 1 :=
    (cyclicCharOfIdx_eq_one_iff g hg ⟨0, Fintype.card_pos⟩).mpr rfl
  rw [h1] at hcast
  simp only [MonoidHom.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hcast
  have hcard : (Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤)).card =
      Nat.totient (Fintype.card C) := by
    have hn : 0 < Fintype.card C := Fintype.card_pos
    have : NeZero (Fintype.card C) := ⟨hn.ne'⟩
    have hord : orderOf g = Fintype.card C := by
      rw [← Fintype.card_zpowers]
      refine Fintype.card_congr
        { toFun := fun y => y.1
          invFun := fun y => ⟨y, hg y⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    rw [Nat.totient_eq_card_coprime]
    symm
    refine Finset.card_bij (fun a _ => g ^ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eq_top_iff]
      intro y _
      obtain ⟨m, rfl⟩ := hg y
      have hcop : Nat.Coprime a (Fintype.card C) := ha.2.symm
      obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (a : ℤ) * u + (Fintype.card C : ℤ) * v = 1 :=
        ⟨Nat.gcdA a (Fintype.card C), Nat.gcdB a (Fintype.card C), by
          have h := Nat.gcd_eq_gcd_ab a (Fintype.card C)
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h.symm⟩
      refine ⟨u * m, ?_⟩
      change (g ^ a) ^ (u * m) = g ^ m
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (a : ℤ) * (u * m) = m - (Fintype.card C : ℤ) * (v * m) := by
        have h1' : ((a : ℤ) * u + (Fintype.card C : ℤ) * v) * m = 1 * m := congrArg (· * m) huv
        linarith
      rw [hexp, zpow_sub, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one]
      simp
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      exact pow_inj_of_lt_orderOf (by rw [hord]; exact ha₁.1) (by rw [hord]; exact ha₂.1) heq
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨m, rfl⟩ := hg y
      set a : ℕ := (m : ZMod (Fintype.card C)).val
      have halt : a < Fintype.card C := (m : ZMod (Fintype.card C)).val_lt
      have hga : g ^ a = g ^ m := by
        rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
        have h1' : ((a : ℕ) : ZMod (Fintype.card C)) = (m : ZMod (Fintype.card C)) :=
          ZMod.natCast_zmod_val _
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp [h1'])
      have hcop : Nat.Coprime (Fintype.card C) a := by
        have hgmem : g ∈ Subgroup.zpowers (g ^ a) := by rw [hga, hy.2]; trivial
        obtain ⟨k, hk⟩ := hgmem
        change (g ^ a) ^ k = g at hk
        rw [← zpow_natCast, ← zpow_mul] at hk
        have h1' : g ^ ((a : ℤ) * k) = g ^ (1 : ℤ) := by simpa using hk
        rw [zpow_eq_zpow_iff_modEq, hord] at h1'
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h1'.symm
        rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        have hg1 : ((Nat.gcd a (Fintype.card C) : ℕ) : ℤ) ∣ 1 := by
          have hda : ((Nat.gcd a (Fintype.card C) : ℕ) : ℤ) ∣ (a : ℤ) :=
            Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
          have hdn : ((Nat.gcd a (Fintype.card C) : ℕ) : ℤ) ∣ (Fintype.card C : ℤ) :=
            Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
          have h1eq : (1 : ℤ) = (a : ℤ) * k - (Fintype.card C : ℤ) * q := by linarith
          rw [h1eq]
          exact dvd_sub (dvd_mul_of_dvd_left hda k) (dvd_mul_of_dvd_left hdn q)
        exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr halt, hcop⟩, hga⟩
  rw [hcard, sub_self] at hcast
  exact Nat.cast_eq_zero.mp hcast

private lemma sum_aramataMult_mul_char {C : Type*} [Group C] [Fintype C]
    (g : C) (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (u : C) :
    (Fintype.card C : ℂ)⁻¹ *
        ∑ k : Fin (Fintype.card C), ((aramataMult g hg k : ℕ) : ℂ) * cyclicCharOfIdx g hg k u =
      (if u = 1 then (Nat.totient (Fintype.card C) : ℂ) else 0) -
        (if Subgroup.zpowers u = ⊤ then 1 else 0) := by
  have hn0 : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hsum : ∑ k : Fin (Fintype.card C), ((aramataMult g hg k : ℕ) : ℂ) * cyclicCharOfIdx g hg k u =
      (Nat.totient (Fintype.card C) : ℂ) * ∑ k : Fin (Fintype.card C), cyclicCharOfIdx g hg k u -
        ∑ y ∈ Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤),
          ∑ k : Fin (Fintype.card C), cyclicCharOfIdx g hg k (y * u) := by
    simp_rw [aramataMult_cast, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, ← map_mul]
    exact Finset.sum_comm
  rw [hsum, sum_cyclicCharOfIdx_eq]
  have h2 : ∑ y ∈ Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤),
        ∑ k : Fin (Fintype.card C), cyclicCharOfIdx g hg k (y * u) =
      if Subgroup.zpowers u = ⊤ then (Fintype.card C : ℂ) else 0 := by
    simp_rw [sum_cyclicCharOfIdx_eq]
    have hmem_inv : Subgroup.zpowers u⁻¹ = Subgroup.zpowers u := by
      ext z
      simp only [Subgroup.mem_zpowers_iff]
      exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩⟩
    have hfilt : ∑ y ∈ Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤),
          (if y * u = 1 then (Fintype.card C : ℂ) else 0) =
        if u⁻¹ ∈ Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤) then
          (Fintype.card C : ℂ)
        else 0 := by
      rw [← Finset.sum_ite_eq' (Finset.univ.filter (fun y : C => Subgroup.zpowers y = ⊤)) u⁻¹
        (fun _ => (Fintype.card C : ℂ))]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : y * u = 1 ↔ y = u⁻¹ := by
        constructor
        · intro h; exact eq_inv_of_mul_eq_one_left h
        · intro h; rw [h, inv_mul_cancel]
      simp [hiff]
    simp only [hfilt, Finset.mem_filter, Finset.mem_univ, true_and, hmem_inv]
  rw [h2]
  split_ifs <;> field_simp [hn0] <;> ring

private lemma aramata_identity {G : Type*} [Group G] [Fintype G]
    (cycGen : ∀ C : Subgroup G, (∃ g : C, ∀ x : C, x ∈ Subgroup.zpowers g) →
      {g : C // ∀ x : C, x ∈ Subgroup.zpowers g})
    (x : G) :
    ∑ C ∈ (Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)).attach,
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0),
        ((aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
          (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k : ℕ) : ℂ) *
        indChar C.1 (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
          (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k) x =
      (Fintype.card G : ℂ) * ((if x = 1 then (Fintype.card G : ℂ) else 0) - 1) := by
  set cycSet : Finset (Subgroup G) :=
    Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
  have hterm : ∀ C : {C // C ∈ cycSet},
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0),
        ((aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
          (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k : ℕ) : ℂ) *
        indChar C.1 (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
          (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k) x =
      ∑ t : G, ((if t * x * t⁻¹ = 1 then (Nat.totient (Fintype.card C.1) : ℂ) else 0) -
        (if Subgroup.zpowers (t * x * t⁻¹) = C.1 then 1 else 0)) := by
    intro C
    have hCcyc : ∃ g : C.1, ∀ y : C.1, y ∈ Subgroup.zpowers g := (Finset.mem_filter.mp C.2).2
    set g := (cycGen C.1 hCcyc).1
    set hg := (cycGen C.1 hCcyc).2
    have hadd0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0),
          ((aramataMult g hg k : ℕ) : ℂ) * indChar C.1 (cyclicCharOfIdx g hg k) x =
        ∑ k : Fin (Fintype.card C.1),
          ((aramataMult g hg k : ℕ) : ℂ) * indChar C.1 (cyclicCharOfIdx g hg k) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · push Not at hk
        have hk0 : k = ⟨0, Fintype.card_pos⟩ := Fin.ext hk
        rw [hk0, aramataMult_zero, Nat.cast_zero, zero_mul]
    rw [hadd0]
    simp only [indChar]
    have hswap : ∑ k : Fin (Fintype.card C.1),
          ((aramataMult g hg k : ℕ) : ℂ) *
            ((Fintype.card C.1 : ℂ)⁻¹ *
              ∑ t : G, if h : t * x * t⁻¹ ∈ C.1 then cyclicCharOfIdx g hg k ⟨t * x * t⁻¹, h⟩ else 0) =
        ∑ t : G, (Fintype.card C.1 : ℂ)⁻¹ *
          ∑ k : Fin (Fintype.card C.1),
            ((aramataMult g hg k : ℕ) : ℂ) *
              (if h : t * x * t⁻¹ ∈ C.1 then cyclicCharOfIdx g hg k ⟨t * x * t⁻¹, h⟩ else 0) := by
      trans ∑ k : Fin (Fintype.card C.1), ∑ t : G,
          (Fintype.card C.1 : ℂ)⁻¹ * (((aramataMult g hg k : ℕ) : ℂ) *
            (if h : t * x * t⁻¹ ∈ C.1 then cyclicCharOfIdx g hg k ⟨t * x * t⁻¹, h⟩ else 0))
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, mul_comm ((aramataMult g hg k : ℕ) : ℂ), mul_assoc, Finset.mul_sum,
          Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hmem : t * x * t⁻¹ ∈ C.1
    · simp only [dif_pos hmem]
      rw [sum_aramataMult_mul_char]
      have h1 : (⟨t * x * t⁻¹, hmem⟩ : C.1) = 1 ↔ t * x * t⁻¹ = 1 := by
        simp [Subtype.ext_iff]
      have h2 : Subgroup.zpowers (⟨t * x * t⁻¹, hmem⟩ : C.1) = ⊤ ↔ Subgroup.zpowers (t * x * t⁻¹) = C.1 := by
        constructor
        · intro htop
          ext y
          constructor
          · intro hy
            obtain ⟨m, rfl⟩ := hy
            exact C.1.zpow_mem hmem m
          · intro hy
            have : (⟨y, hy⟩ : C.1) ∈ Subgroup.zpowers (⟨t * x * t⁻¹, hmem⟩ : C.1) := by rw [htop]; trivial
            obtain ⟨m, hm⟩ := this
            exact ⟨m, congrArg Subtype.val hm⟩
        · intro heq
          rw [eq_top_iff]
          intro ⟨y, hy⟩ _
          rw [← heq] at hy
          obtain ⟨m, hm⟩ := hy
          exact ⟨m, Subtype.ext hm⟩
      simp [h1, h2]
    · simp only [dif_neg hmem, mul_zero, Finset.sum_const_zero]
      have hne1 : t * x * t⁻¹ ≠ 1 := fun h => hmem (h ▸ C.1.one_mem)
      have hneC : Subgroup.zpowers (t * x * t⁻¹) ≠ C.1 := fun h =>
        hmem (h ▸ Subgroup.mem_zpowers (t * x * t⁻¹))
      simp [hne1, hneC]
  rw [Finset.sum_congr rfl fun C _ => hterm C, Finset.sum_attach cycSet (fun C =>
    ∑ t : G, ((if t * x * t⁻¹ = 1 then (Nat.totient (Fintype.card C) : ℂ) else 0) -
      (if Subgroup.zpowers (t * x * t⁻¹) = C then 1 else 0))), Finset.sum_comm]
  have hphi_sum : ∑ C ∈ cycSet, (Nat.totient (Fintype.card C) : ℂ) = (Fintype.card G : ℂ) := by
    have hnat : ∑ C ∈ cycSet, Nat.totient (Fintype.card C) = Fintype.card G := by
      have hcard_gen : ∀ C ∈ cycSet, Nat.totient (Fintype.card C) =
          (Finset.univ.filter (fun y : G => Subgroup.zpowers y = C)).card := by
        intro C hC
        have hCcyc : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g := (Finset.mem_filter.mp hC).2
        obtain ⟨g, hg⟩ := hCcyc
        have hn : 0 < Fintype.card C := Fintype.card_pos
        have : NeZero (Fintype.card C) := ⟨hn.ne'⟩
        have hord : orderOf g = Fintype.card C := by
          rw [← Fintype.card_zpowers]
          refine Fintype.card_congr
            { toFun := fun y => y.1
              invFun := fun y => ⟨y, hg y⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_bij (fun a _ => (g ^ a : C).1) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_range] at ha
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have htop : Subgroup.zpowers (g ^ a) = ⊤ := by
            rw [eq_top_iff]
            intro y _
            obtain ⟨m, rfl⟩ := hg y
            have hcop : Nat.Coprime a (Fintype.card C) := ha.2.symm
            obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (a : ℤ) * u + (Fintype.card C : ℤ) * v = 1 :=
              ⟨Nat.gcdA a (Fintype.card C), Nat.gcdB a (Fintype.card C), by
                have h := Nat.gcd_eq_gcd_ab a (Fintype.card C)
                rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm⟩
            refine ⟨u * m, ?_⟩
            change (g ^ a) ^ (u * m) = g ^ m
            rw [← zpow_natCast, ← zpow_mul]
            have hexp : (a : ℤ) * (u * m) = m - (Fintype.card C : ℤ) * (v * m) := by
              have h1' : ((a : ℤ) * u + (Fintype.card C : ℤ) * v) * m = 1 * m :=
                congrArg (· * m) huv
              linarith
            rw [hexp, zpow_sub, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one]
            simp
          ext z
          constructor
          · intro hz
            obtain ⟨m, rfl⟩ := hz
            exact C.zpow_mem (g ^ a).2 m
          · intro hz
            have : (⟨z, hz⟩ : C) ∈ Subgroup.zpowers (g ^ a) := by rw [htop]; trivial
            obtain ⟨m, hm⟩ := this
            exact ⟨m, congrArg Subtype.val hm⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
          exact pow_inj_of_lt_orderOf (by rw [hord]; exact ha₁.1) (by rw [hord]; exact ha₂.1) (Subtype.ext heq)
        · intro y hy
          rw [Finset.mem_filter] at hy
          have hyC : y ∈ C := hy.2 ▸ Subgroup.mem_zpowers y
          obtain ⟨m, hm⟩ := hg ⟨y, hyC⟩
          set a : ℕ := (m : ZMod (Fintype.card C)).val
          have halt : a < Fintype.card C := (m : ZMod (Fintype.card C)).val_lt
          have hga : g ^ a = ⟨y, hyC⟩ := by
            rw [← hm, ← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
            have h1' : ((a : ℕ) : ZMod (Fintype.card C)) = (m : ZMod (Fintype.card C)) :=
              ZMod.natCast_zmod_val _
            exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp [h1'])
          have hcop : Nat.Coprime (Fintype.card C) a := by
            have hgC : (g : G) ∈ Subgroup.zpowers y := by rw [hy.2]; exact g.2
            obtain ⟨k, hk⟩ := hgC
            have hkC : (g ^ a) ^ k = g := by
              apply Subtype.ext
              rw [hga]
              simpa using hk
            rw [← zpow_natCast, ← zpow_mul] at hkC
            have h1' : g ^ ((a : ℤ) * k) = g ^ (1 : ℤ) := by simpa using hkC
            rw [zpow_eq_zpow_iff_modEq, hord] at h1'
            obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h1'.symm
            rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
            have hg1 : ((Nat.gcd a (Fintype.card C) : ℕ) : ℤ) ∣ 1 := by
              have hda : ((Nat.gcd a (Fintype.card C) : ℕ) : ℤ) ∣ (a : ℤ) :=
                Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
              have hdn : ((Nat.gcd a (Fintype.card C) : ℕ) : ℤ) ∣ (Fintype.card C : ℤ) :=
                Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
              have h1eq : (1 : ℤ) = (a : ℤ) * k - (Fintype.card C : ℤ) * q := by linarith
              rw [h1eq]
              exact dvd_sub (dvd_mul_of_dvd_left hda k) (dvd_mul_of_dvd_left hdn q)
            exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr halt, hcop⟩, congrArg Subtype.val hga⟩
      rw [Finset.sum_congr rfl hcard_gen, ← Finset.card_biUnion]
      · have hunion : cycSet.biUnion (fun C => Finset.univ.filter (fun y : G => Subgroup.zpowers y = C)) =
            Finset.univ := by
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨Subgroup.zpowers y, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ⟨⟨y, Subgroup.mem_zpowers y⟩, fun ⟨z, hz⟩ => ?_⟩⟩
          obtain ⟨m, rfl⟩ := hz
          exact ⟨m, Subtype.ext rfl⟩
        rw [hunion, Finset.card_univ]
      · intro C₁ _ C₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rw [Finset.mem_filter] at hy₁ hy₂
        exact hne (hy₁.2.symm.trans hy₂.2)
    exact_mod_cast hnat
  have hinner : ∀ t : G,
      ∑ C ∈ cycSet, ((if t * x * t⁻¹ = 1 then (Nat.totient (Fintype.card C) : ℂ) else 0) -
        (if Subgroup.zpowers (t * x * t⁻¹) = C then 1 else 0)) =
      (if x = 1 then (Fintype.card G : ℂ) else 0) - 1 := by
    intro t
    rw [Finset.sum_sub_distrib]
    have hconj1 : t * x * t⁻¹ = 1 ↔ x = 1 := by
      constructor
      · intro h
        have h1 : t * x = t := by
          calc t * x = (t * x * t⁻¹) * t := by group
            _ = 1 * t := by rw [h]
            _ = t := one_mul t
        exact mul_left_cancel (a := t) (by rw [h1, mul_one])
      · intro h; rw [h, mul_one, mul_inv_cancel]
    have hfirst : ∑ C ∈ cycSet, (if t * x * t⁻¹ = 1 then (Nat.totient (Fintype.card C) : ℂ) else 0) =
        if x = 1 then (Fintype.card G : ℂ) else 0 := by
      by_cases hx : x = 1
      · simp [hx, hphi_sum]
      · simp [mt hconj1.mp hx, hx]
    have hmem_cyc : Subgroup.zpowers (t * x * t⁻¹) ∈ cycSet := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨⟨t * x * t⁻¹, Subgroup.mem_zpowers _⟩, fun ⟨z, hz⟩ => ?_⟩⟩
      obtain ⟨m, rfl⟩ := hz
      exact ⟨m, Subtype.ext rfl⟩
    have hsecond : ∑ C ∈ cycSet, (if Subgroup.zpowers (t * x * t⁻¹) = C then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_ite_eq cycSet (Subgroup.zpowers (t * x * t⁻¹)) (fun _ => (1 : ℂ)),
        if_pos hmem_cyc]
    rw [hfirst, hsecond]
  rw [Finset.sum_congr rfl fun t _ => hinner t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

-- ### Part 3: Dedekind Zeta Euler Product & Prime-Norm Summability

private noncomputable def heightOneToRatPrime (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : Nat.Primes :=
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  have hpZ_prime : pZ.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 E))
  have hpZ_ne : pZ ≠ ⊥ := by
    intro h0
    have hmem : (Ideal.absNorm 𝔮.asIdeal : ℤ) ∈ pZ := by
      rw [Ideal.mem_comap]
      simpa using Ideal.absNorm_mem 𝔮.asIdeal
    rw [h0, Ideal.mem_bot] at hmem
    have hne : Ideal.absNorm 𝔮.asIdeal ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff (I := 𝔮.asIdeal)).not.mpr 𝔮.ne_bot
    exact hne (Int.natCast_eq_zero.mp hmem)
  let g : ℤ := Submodule.IsPrincipal.generator pZ
  have hg_prime : Prime g := by
    have hspan : Ideal.span {g} = pZ := Ideal.span_singleton_generator pZ
    rw [← Ideal.span_singleton_prime (by
      intro hg0
      apply hpZ_ne
      rw [← hspan, hg0, Ideal.span_singleton_zero])]
    rwa [hspan]
  let p : ℕ := Int.natAbs g
  have hp_prime : Nat.Prime p := Int.prime_iff_natAbs_prime.mp hg_prime
  ⟨p, hp_prime⟩

private lemma heightOneToRatPrime_comap (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) :
    𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((heightOneToRatPrime E 𝔮).val : ℤ)} := by
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  change pZ = Ideal.span {(Int.natAbs (Submodule.IsPrincipal.generator pZ) : ℤ)}
  conv_lhs => rw [← Ideal.span_singleton_generator pZ]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs _)

private lemma absNorm_prime_ge_two (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : 2 ≤ Ideal.absNorm 𝔮.asIdeal := by
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  have : Finite (𝓞 E ⧸ 𝔮.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮.ne_bot
  have : Nontrivial (𝓞 E ⧸ 𝔮.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr 𝔮.isPrime.ne_top
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card (α := 𝓞 E ⧸ 𝔮.asIdeal)

private lemma summable_absNorm_rpow (E : Type) [Field E] [NumberField E] (r : ℝ) (hr : 1 < r) :
    Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)) := by
  have hZ : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have hZ' : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-r)) := by
    have h1 : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ r)⁻¹) :=
      hZ.comp_injective Subtype.val_injective
    exact h1.congr fun p => (Real.rpow_neg (Nat.cast_nonneg p.val) r).symm
  let toPrime : HeightOneSpectrum (𝓞 E) → Nat.Primes := heightOneToRatPrime E
  have hcomap_span : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((toPrime 𝔮).val : ℤ)} :=
    heightOneToRatPrime_comap E
  have habs_ge_p : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) ≤ ((toPrime 𝔮).val : ℝ) ^ (-r) := by
    intro 𝔮
    have : 𝔮.asIdeal.LiesOver (Ideal.span {((toPrime 𝔮).val : ℤ)}) := ⟨(hcomap_span 𝔮).symm⟩
    have : (Ideal.span {((toPrime 𝔮).val : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp (toPrime 𝔮).prop).irreducible
    have hpow : Ideal.absNorm 𝔮.asIdeal = (toPrime 𝔮).val ^ (𝔮.asIdeal.inertiaDeg ℤ) := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg' 𝔮.asIdeal (toPrime 𝔮).prop,
        Ideal.inertiaDeg'_eq_inertiaDeg]
    have hpos : 0 < 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.asIdeal.inertiaDeg_pos ℤ
    have hle : (toPrime 𝔮).val ≤ Ideal.absNorm 𝔮.asIdeal := by
      rw [hpow]
      exact Nat.le_self_pow hpos.ne' (toPrime 𝔮).val
    have hp_pos : (0 : ℝ) < ((toPrime 𝔮).val : ℝ) := by exact_mod_cast (toPrime 𝔮).prop.pos
    have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (toPrime 𝔮).prop.pos hle
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
      (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hle) (by linarith))
  refine summable_of_sum_le (fun 𝔮 => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r)) fun t => ?_
  let ps : Finset Nat.Primes := t.image toPrime
  calc ∑ 𝔮 ∈ t, (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
      = ∑ p ∈ ps, ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) _).symm
    _ ≤ ∑ p ∈ ps, ((Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcard : (t.filter (fun 𝔮 => toPrime 𝔮 = p)).card ≤ Module.finrank ℚ E := by
          let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
          have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
            (Nat.prime_iff_prime_int.mp p.prop).irreducible
          have hpZ_ne : pZ ≠ ⊥ := by
            intro h0
            have : (p.val : ℤ) ∈ (⊥ : Ideal ℤ) := h0 ▸ Ideal.subset_span (Set.mem_singleton _)
            exact p.prop.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp this))
          have hle_fin : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card ≤ Module.finrank ℚ E := by
            have : Fintype (pZ.primesOver (𝓞 E)) := Set.Finite.fintype (by
              have hset : pZ.primesOver (𝓞 E) = (IsDedekindDomain.primesOverFinset pZ (𝓞 E) : Set (Ideal (𝓞 E))) := by
                ext P; exact (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).symm
              rw [hset]; exact Finset.finite_toSet _)
            have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 E) (p := pZ)
            have hrank : Module.finrank ℤ (𝓞 E) = Module.finrank ℚ E := NumberField.RingOfIntegers.rank E
            rw [hrank] at hsum
            have hcard_eq : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card =
                Fintype.card (pZ.primesOver (𝓞 E)) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr (Equiv.subtypeEquivRight fun P => ?_)
              exact IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)
            rw [hcard_eq, ← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones]
            refine Finset.sum_le_sum fun P _ => ?_
            have : P.1.IsPrime := P.2.1
            have : P.1.LiesOver pZ := P.2.2
            exact Nat.mul_pos (P.1.ramificationIdx_pos ℤ) (P.1.inertiaDeg_pos ℤ)
          refine le_trans ?_ hle_fin
          refine Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal (fun 𝔮 h𝔮 => ?_)
            (fun _ _ _ _ h => HeightOneSpectrum.ext h)
          rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)]
          refine ⟨𝔮.isPrime, ⟨?_⟩⟩
          have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
          change Ideal.span {(p.val : ℤ)} = 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
          rw [← htp]
          exact (hcomap_span 𝔮).symm
        calc ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
            ≤ ∑ _𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (p.val : ℝ) ^ (-r) :=
              Finset.sum_le_sum fun 𝔮 h𝔮 => by
                have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
                simpa [htp] using habs_ge_p 𝔮
          _ = ((t.filter (fun 𝔮 => toPrime 𝔮 = p)).card : ℝ) * (p.val : ℝ) ^ (-r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (Module.finrank ℚ E : ℝ) * ∑ p ∈ ps, (p.val : ℝ) ^ (-r) := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_left (hZ'.sum_le_tsum ps fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)

private lemma summable_log_euler_of_norm_le_one (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ 𝔮, ‖a 𝔮‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) =>
        Complex.log (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹) ∧
      ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
        Complex.exp (Complex.log (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹) =
          (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹ := by
  have hsum_absNorm : Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re)) :=
    summable_absNorm_rpow E s.re hs
  have hnorm_term : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      ‖a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ ≤ (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) ∧
        ‖a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    intro 𝔮
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔮.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E 𝔮
    have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by linarith
    have hcpow : ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) := by
      rw [show (Ideal.absNorm 𝔮.asIdeal : ℂ) = ((Ideal.absNorm 𝔮.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
    have h1 : ‖a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ ≤ (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) := by
      rw [norm_mul, hcpow]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _) (ha 𝔮)
    have h2 : (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    exact ⟨h1, le_trans h1 h2⟩
  have hlog_sum : Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) =>
      Complex.log (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹) := by
    refine Summable.of_norm_bounded (g := fun 𝔮 => (3 / 2 : ℝ) * (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s.re))
      (hsum_absNorm.mul_left (3 / 2)) fun 𝔮 => ?_
    set z : ℂ := a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)
    have hz1 := (hnorm_term 𝔮).1
    have hz2 := (hnorm_term 𝔮).2
    have hlog_inv : Complex.log (1 - z)⁻¹ = -Complex.log (1 - z) := by
      have hsub : 1 - z = 1 + (-z) := by ring
      rw [hsub, Complex.log_inv]
      exact Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith))
    rw [hlog_inv, norm_neg]
    have hbd := Complex.norm_log_one_add_half_le_self (z := -z) (by rw [norm_neg]; exact hz2)
    have hsub : 1 + (-z) = 1 - z := by ring
    rw [hsub, norm_neg] at hbd
    exact le_trans hbd (mul_le_mul_of_nonneg_left hz1 (by norm_num))
  refine ⟨hlog_sum, fun 𝔮 => Complex.exp_log ?_⟩
  apply inv_ne_zero
  intro h0
  have h1 : ‖a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ = 1 := by
    have : a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one]
  linarith [(hnorm_term 𝔮).2]

private lemma tprod_euler_eq_exp_tsum_log (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ 𝔮, ‖a 𝔮‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    ∏' 𝔮 : HeightOneSpectrum (𝓞 E), (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹ =
      Complex.exp (∑' 𝔮 : HeightOneSpectrum (𝓞 E),
        Complex.log (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹) := by
  obtain ⟨hlog, hexp⟩ := summable_log_euler_of_norm_le_one E a ha s hs
  have hp := hlog.hasSum.cexp
  have hfun : (Complex.exp ∘ fun 𝔮 : HeightOneSpectrum (𝓞 E) =>
      Complex.log (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹) =
      fun 𝔮 => (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹ := funext hexp
  rw [hfun] at hp
  exact hp.tprod_eq

private lemma hasSum_log_one_sub_inv {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (Complex.log (1 - z)⁻¹) := by
  have hlog_inv : Complex.log (1 - z)⁻¹ = -Complex.log (1 - z) := by
    have hsub : 1 - z = 1 + (-z) := by ring
    rw [hsub, Complex.log_inv]
    exact Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hz))
  rw [hlog_inv]
  have h1 := Complex.hasSum_taylorSeries_neg_log hz
  have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ => z ^ n / (n : ℂ)) 1).mpr h1
  simpa using h2

private noncomputable def finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℕ :=
  ∏ p ∈ f.support, (Ideal.absNorm p.asIdeal) ^ (f p)

private lemma finsuppAbsNorm_pos (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : 0 < finsuppAbsNorm E f := by
  unfold finsuppAbsNorm
  refine Finset.prod_pos fun p _ => pow_pos ?_ _
  exact lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two E p)

private lemma finsuppAbsNorm_zero (E : Type) [Field E] [NumberField E] :
    finsuppAbsNorm E 0 = 1 := by
  simp [finsuppAbsNorm]

private lemma finsuppAbsNorm_single_add (E : Type) [Field E] [NumberField E]
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    finsuppAbsNorm E (Finsupp.single p k + f) =
      (Ideal.absNorm p.asIdeal) ^ k * finsuppAbsNorm E f := by
  have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
  unfold finsuppAbsNorm
  have hdisj : Disjoint (Finsupp.single p k).support f.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
    subst this; exact hpS (hf hx2)
  rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
  congr 1
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [Finsupp.support_single, hk, hfp]
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hxp : x ≠ p := fun h => hpS (h ▸ hf hx)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxp, zero_add]

private lemma coeIdeal_prod (E : Type) [Field E] [NumberField E] {ι : Type*}
    (s : Finset ι) (g : ι → Ideal (𝓞 E)) :
    ((∏ i ∈ s, g i : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      ∏ i ∈ s, (g i : FractionalIdeal (𝓞 E)⁰ E) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, FractionalIdeal.coeIdeal_mul, ih]

private noncomputable def idealFactorEquiv (E : Type) [Field E] [NumberField E] :
    (HeightOneSpectrum (𝓞 E) →₀ ℕ) ≃ {I : Ideal (𝓞 E) // I ≠ ⊥} where
  toFun f :=
    ⟨f.prod (fun p k => p.asIdeal ^ k), by
      rw [Finsupp.prod]
      intro h0
      rw [← Ideal.zero_eq_bot (R := 𝓞 E), Finset.prod_eq_zero_iff] at h0
      obtain ⟨p, _, hp0⟩ := h0
      exact pow_ne_zero (f p) (Ideal.zero_eq_bot (R := 𝓞 E) ▸ p.ne_bot) hp0⟩
  invFun I :=
    Finsupp.onFinset
      (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 E)⁰ E))).toFinset
      (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat)
      (fun p hp => by
        rw [Set.Finite.mem_toFinset]
        intro h0
        apply hp
        change (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat = 0
        rw [h0]; rfl)
  left_inv f := by
    ext p
    simp only [Finsupp.onFinset_apply, Finsupp.prod]
    have hcoe : ((∏ q ∈ f.support, q.asIdeal ^ f q : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
        ∏ q ∈ f.support, (q.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ f q := by
      rw [coeIdeal_prod]
      refine Finset.prod_congr rfl fun q _ => by rw [FractionalIdeal.coeIdeal_pow]
    rw [hcoe, FractionalIdeal.count_prod]
    · have hterm : ∀ q ∈ f.support,
          FractionalIdeal.count E p ((q.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ f q) =
            if q = p then (f q : ℤ) else 0 := by
        intro q _
        rw [FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hp : p ∈ f.support
      · rw [Finset.sum_ite_eq' f.support p (fun q => (f q : ℤ)), if_pos hp, Int.toNat_natCast]
      · rw [Finset.sum_ite_eq' f.support p (fun q => (f q : ℤ)), if_neg hp]
        exact (Finsupp.notMem_support_iff.mp hp).symm
    · intro q _
      exact pow_ne_zero _ ((FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 E) (K := E)).mpr q.ne_bot)
  right_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Finsupp.prod]
    have hI0 : (I.1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
      (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 E) (K := E)).mpr I.2
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization' E hI0
    apply FractionalIdeal.coeIdeal_injective (R := 𝓞 E) (K := E)
    dsimp only
    rw [coeIdeal_prod]
    simp only [Finsupp.onFinset_apply]
    set Sfin : Set (HeightOneSpectrum (𝓞 E)) :=
      {v : HeightOneSpectrum (𝓞 E) | FractionalIdeal.count E v (I.1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0}
    have hSfin : Sfin.Finite :=
      Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 E)⁰ E))
    have hmem_Sfin : ∀ p : HeightOneSpectrum (𝓞 E),
        (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat ≠ 0 → p ∈ hSfin.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply hp
      rw [h0]; rfl
    have hcoe_eq : ∏ x ∈ (Finsupp.onFinset hSfin.toFinset
          (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat) hmem_Sfin).support,
        ((x.asIdeal ^ (FractionalIdeal.count E x (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat : Ideal (𝓞 E)) :
          FractionalIdeal (𝓞 E)⁰ E) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 E),
          (v.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ FractionalIdeal.count E v (I.1 : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := hSfin.toFinset)
        (fun v hv => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          rw [Function.mem_mulSupport] at hv
          intro h0; apply hv; rw [h0, zpow_zero])]
      have hsupp_sub : (Finsupp.onFinset hSfin.toFinset
          (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat) hmem_Sfin).support ⊆
          hSfin.toFinset := by
        intro v hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hv
        exact hmem_Sfin v hv
      rw [Finset.prod_subset hsupp_sub]
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast,
          Int.toNat_of_nonneg (FractionalIdeal.count_coe_nonneg E v I.1)]
      · intro v _ hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply, not_not] at hv
        rw [hv, pow_zero]
        simp
    rw [hcoe_eq]
    exact hfac

private lemma absNorm_idealFactorEquiv (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) :
    Ideal.absNorm (idealFactorEquiv E f).1 = finsuppAbsNorm E f := by
  change Ideal.absNorm (f.prod fun p k => p.asIdeal ^ k) = _
  rw [Finsupp.prod, map_prod]
  unfold finsuppAbsNorm
  refine Finset.prod_congr rfl fun p _ => map_pow _ _ _

private noncomputable def finsuppInsertEquiv {α : Type*} [DecidableEq α]
    (p : α) (S : Finset α) (hpS : p ∉ S) :
    ℕ × {f : α →₀ ℕ // f.support ⊆ S} ≃ {f : α →₀ ℕ // f.support ⊆ insert p S} where
  toFun := fun ⟨k, ⟨f, hf⟩⟩ => ⟨Finsupp.single p k + f, by
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
    · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
      subst this; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hf hx2)⟩
  invFun := fun ⟨f, hf⟩ => ⟨f p, ⟨f - Finsupp.single p (f p), by
    intro x hx
    have hxp : x ≠ p := by
      intro heq; subst heq
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self] at hx
      exact hx rfl
    have hxf : x ∈ f.support := by
      rw [Finsupp.mem_support_iff] at hx ⊢
      rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxp, tsub_zero] at hx
    exact (Finset.mem_insert.mp (hf hxf)).resolve_left hxp⟩⟩
  left_inv := fun ⟨k, ⟨f, hf⟩⟩ => by
    have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
    apply Prod.ext
    · simp [hfp]
    · apply Subtype.ext; ext x
      by_cases hxp : x = p
      · subst hxp; simp [hfp]
      · simp [Finsupp.single_eq_of_ne hxp]
  right_inv := fun ⟨f, _⟩ => by
    apply Subtype.ext; ext x
    by_cases hxp : x = p
    · subst hxp; simp
    · simp

private lemma hasSum_finset_euler_real (E : Type) [Field E] [NumberField E]
    (r : ℝ) (hr : 1 < r) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        (finsuppAbsNorm E f.1 : ℝ) ^ (-r))
      (∏ q ∈ S, (1 - (Ideal.absNorm q.asIdeal : ℝ) ^ (-r))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext q; by_contra hne; exact Finset.notMem_empty q (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      (finsuppAbsNorm E f.1 : ℝ) ^ (-r))
    convert hu using 1
    change (1 : ℝ) = (finsuppAbsNorm E 0 : ℝ) ^ (-r)
    rw [finsuppAbsNorm_zero, Nat.cast_one, Real.one_rpow]
  | @insert q U hqU ihU =>
    rw [Finset.prod_insert hqU]
    have hq2 : (2 : ℝ) ≤ (Ideal.absNorm q.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E q
    have hqpos : (0 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := by linarith
    have hqlt : (Ideal.absNorm q.asIdeal : ℝ) ^ (-r) < 1 := by
      calc (Ideal.absNorm q.asIdeal : ℝ) ^ (-r)
          ≤ (2 : ℝ) ^ (-r) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hq2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℝ := fun k => ((Ideal.absNorm q.asIdeal : ℝ) ^ (-r)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ U} → ℝ :=
      fun f => (finsuppAbsNorm E f.1 : ℝ) ^ (-r)
    have hqg : HasSum α (1 - (Ideal.absNorm q.asIdeal : ℝ) ^ (-r))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.rpow_nonneg hqpos.le _) hqlt
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ U} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hqg.summable.norm ihU.summable.norm
    have hprod := HasSum.mul hqg ihU hmul_sum
    refine (finsuppInsertEquiv q U hqU).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E q U hqU k f hf
    change (finsuppAbsNorm E (Finsupp.single q k + f) : ℝ) ^ (-r) =
        ((Ideal.absNorm q.asIdeal : ℝ) ^ (-r)) ^ k * (finsuppAbsNorm E f : ℝ) ^ (-r)
    rw [hN_eq, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, mul_comm (k : ℝ), Real.rpow_mul hqpos.le,
      Real.rpow_natCast]

private lemma hasSum_finset_euler_complex (E : Type) [Field E] [NumberField E]
    (s : ℂ) (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
      (∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext p; by_contra hne; exact Finset.notMem_empty p (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
    convert hu using 1
    change (1 : ℂ) = (finsuppAbsNorm E 0 : ℂ) ^ (-s)
    rw [finsuppAbsNorm_zero, Nat.cast_one, Complex.one_cpow]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
    have hNpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
    have hlt1 : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [show (Ideal.absNorm p.asIdeal : ℂ) = ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
      calc (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℂ := fun k => ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} → ℂ :=
      fun f => (finsuppAbsNorm E f.1 : ℂ) ^ (-s)
    have hgeom : HasSum α (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt1
    have hnorm_sum_geom : Summable (fun k : ℕ => ‖α k‖) := by
      simp_rw [α, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hlt1
    have hnorm_sum_ih : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        ‖β f‖) := by
      refine (hasSum_finset_euler_real E s.re hs S).summable.congr fun f => ?_
      have hp : (0 : ℝ) < (finsuppAbsNorm E f.1 : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f.1
      change (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) = ‖(finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖
      rw [show (finsuppAbsNorm E f.1 : ℂ) = ((finsuppAbsNorm E f.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hnorm_sum_geom hnorm_sum_ih
    have hprod := HasSum.mul hgeom ih hmul_sum
    refine (finsuppInsertEquiv p S hpS).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E p S hpS k f hf
    change (finsuppAbsNorm E (Finsupp.single p k + f) : ℂ) ^ (-s) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k * (finsuppAbsNorm E f : ℂ) ^ (-s)
    rw [hN_eq, Nat.cast_mul, Nat.cast_pow]
    have hmul : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) * ((finsuppAbsNorm E f : ℝ) : ℂ) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ k) * (finsuppAbsNorm E f : ℂ) := by
      push_cast; rfl
    rw [← hmul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg _)]
    congr 1
    rw [← Complex.cpow_nat_mul]
    have h1 : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) =
        (((Ideal.absNorm p.asIdeal : ℝ) ^ (k : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_natCast]
    rw [h1, ← Complex.cpow_mul_ofReal_nonneg hNpos.le]
    push_cast; rfl

private lemma summable_finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (r : ℝ) (hr : 1 < r) :
    Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ => (finsuppAbsNorm E f : ℝ) ^ (-r)) := by
  have hsum_p := summable_absNorm_rpow E r hr
  refine summable_of_sum_le (fun f => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := Real.exp (∑' p : HeightOneSpectrum (𝓞 E), (3 / 2 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))) fun T => ?_
  let S : Finset (HeightOneSpectrum (𝓞 E)) := T.biUnion Finsupp.support
  have hsub : ∀ f ∈ T, f.support ⊆ S := fun f hf => Finset.subset_biUnion_of_mem Finsupp.support hf
  have hre := hasSum_finset_euler_real E r hr S
  have hT_le : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-r) ≤
      ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ := by
    let T' : Finset {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} :=
      T.attach.map ⟨fun f => ⟨f.1, hsub f.1 f.2⟩,
        fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have hsum_eq : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-r) =
        ∑ f ∈ T', (finsuppAbsNorm E f.1 : ℝ) ^ (-r) := by
      rw [Finset.sum_map, ← Finset.sum_attach T]
      rfl
    rw [hsum_eq, ← hre.tsum_eq]
    exact hre.summable.sum_le_tsum T' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine le_trans hT_le ?_
  have hprod_le : ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ ≤
      Real.exp (∑ p ∈ S, (3 / 2 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
    · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
      have hlt : (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) ≤ 1 / 2 := by
        calc (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
            ≤ (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      exact inv_nonneg.mpr (by linarith)
    · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
      set x : ℝ := (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
      have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
      have hx2 : x ≤ 1 / 2 := by
        calc x = (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := rfl
          _ ≤ (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have h1 : 1 ≤ Real.exp ((3 / 2 : ℝ) * x) * (1 - x) := by
        have hexp : 1 + (3 / 2 : ℝ) * x + ((3 / 2 : ℝ) * x) ^ 2 / 2 ≤ Real.exp ((3 / 2 : ℝ) * x) := by
          have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ (3 / 2 : ℝ) * x) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hpoly : 1 ≤ (1 + (3 / 2 : ℝ) * x + ((3 / 2 : ℝ) * x) ^ 2 / 2) * (1 - x) := by
          nlinarith
        exact le_trans hpoly (mul_le_mul_of_nonneg_right hexp (by linarith))
      exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr h1
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  exact (hsum_p.mul_left (3 / 2)).sum_le_tsum S (fun _ _ => by positivity)

private lemma hasProd_euler_finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun 𝔮 : HeightOneSpectrum (𝓞 E) =>
        (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹)
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℂ) ^ (-s)) := by
  have hnorm_cpow : ∀ f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
      ‖(finsuppAbsNorm E f : ℂ) ^ (-s)‖ = (finsuppAbsNorm E f : ℝ) ^ (-s.re) := by
    intro f
    have hp : (0 : ℝ) < (finsuppAbsNorm E f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f
    rw [show (finsuppAbsNorm E f : ℂ) = ((finsuppAbsNorm E f : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
  have hsum_norm : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      (finsuppAbsNorm E f : ℝ) ^ (-s.re)) := summable_finsuppAbsNorm E s.re hs
  have hsum_f : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ => (finsuppAbsNorm E f : ℂ) ^ (-s)) :=
    Summable.of_norm (hsum_norm.congr fun f => (hnorm_cpow f).symm)
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have htail := hsum_norm.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htail
  obtain ⟨T, hT⟩ := htail ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS => ?_⟩
  rw [dist_eq_norm, ← (hasSum_finset_euler_complex E s hs S).tsum_eq]
  have hsplit : ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℂ) ^ (-s) =
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) :=
    (hsum_f.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}).symm
  have hdiff : (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) -
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℂ) ^ (-s)) =
      -(∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hdiff, norm_neg]
  have hnorm_le : ‖∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    have hsub_norm : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S} =>
        ‖(finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖) :=
      hsum_f.norm.subtype {f | ¬ f.support ⊆ S}
    have h1 := norm_tsum_le_tsum_norm hsub_norm
    exact le_trans h1 (le_of_eq (tsum_congr fun f => hnorm_cpow f.1))
  have hsplitR :
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)) =
      ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℝ) ^ (-s.re) :=
    hsum_norm.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}
  have hT_sub : ∀ f ∈ T, f.support ⊆ S := fun f hf =>
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Finsupp.support hf) hS
  have hT_le_S : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-s.re) ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    let T' : Finset {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} :=
      T.attach.map ⟨fun f => ⟨f.1, hT_sub f.1 f.2⟩,
        fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have heq : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-s.re) =
        ∑ f ∈ T', (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
      rw [Finset.sum_map, ← Finset.sum_attach T]; rfl
    rw [heq]
    exact (hsum_norm.subtype _).sum_le_tsum T' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hT_dist := hT T le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (hsum_norm.sum_le_tsum T fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)), neg_sub] at hT_dist
  linarith

private lemma tsum_eq_tsum_fiber {α β : Type*} (f : α → ℂ) (π : α → β) (hf : Summable f) :
    ∑' a : α, f a = ∑' b : β, ∑' a : {a : α // π a = b}, f a.1 := by
  let e := Equiv.sigmaFiberEquiv π
  have hsum_sig : Summable (fun x : Σ b : β, {a : α // π a = b} => f x.2.1) :=
    e.summable_iff.mpr hf
  have h1 : ∑' x : Σ b : β, {a : α // π a = b}, f x.2.1 = ∑' a : α, f a := e.tsum_eq f
  rw [← h1]
  exact Summable.tsum_sigma' (fun b => hsum_sig.comp_injective sigma_mk_injective) hsum_sig

private lemma tsum_ideal_eq_dedekindZeta (E : Type) [Field E] [NumberField E]
    (s : ℂ) (hsum_I : Summable (fun I : {I : Ideal (𝓞 E) // I ≠ ⊥} => (Ideal.absNorm I.1 : ℂ) ^ (-s))) :
    NumberField.dedekindZeta E s =
      ∑' I : {I : Ideal (𝓞 E) // I ≠ ⊥}, (Ideal.absNorm I.1 : ℂ) ^ (-s) := by
  let g : {I : Ideal (𝓞 E) // I ≠ ⊥} → ℂ := fun I => (Ideal.absNorm I.1 : ℂ) ^ (-s)
  have hfib : ∑' I : {I : Ideal (𝓞 E) // I ≠ ⊥}, g I =
      ∑' n : ℕ, ∑' I : {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = n}, g I.1 :=
    tsum_eq_tsum_fiber g (fun I => Ideal.absNorm I.1) hsum_I
  change NumberField.dedekindZeta E s = ∑' I : {I : Ideal (𝓞 E) // I ≠ ⊥}, g I
  rw [hfib]
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term_zero]
    have : IsEmpty {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = 0} :=
      ⟨fun I => (Ideal.absNorm_eq_zero_iff).not.mpr I.1.2 I.2⟩
    exact tsum_empty.symm
  · rw [LSeries.term_of_ne_zero hn]
    have hfin : Finite {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
      have hfin0 : Finite {I : Ideal (𝓞 E) // Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Finite.of_injective (fun x : {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
        (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 E) // Ideal.absNorm I = n}))
        (fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    let : Fintype {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := Fintype.ofFinite _
    rw [tsum_fintype]
    have hconst : ∀ I : {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = n},
        g I.1 = (n : ℂ) ^ (-s) := fun I => by change (Ideal.absNorm I.1.1 : ℂ) ^ (-s) = _; rw [I.2]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_eq : Fintype.card {I : {I : Ideal (𝓞 E) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =
        Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = n} := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, fun h0 => hn (by rw [← x.2, h0, Ideal.absNorm_bot])⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq, Complex.cpow_neg, div_eq_mul_inv]

private lemma dedekindZeta_eq_eulerProduct (E : Type) [Field E] [NumberField E]
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta E s =
      ∏' 𝔮 : HeightOneSpectrum (𝓞 E), (1 - (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹ := by
  have hnorm_cpow : ∀ f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
      ‖(finsuppAbsNorm E f : ℂ) ^ (-s)‖ = (finsuppAbsNorm E f : ℝ) ^ (-s.re) := by
    intro f
    have hp : (0 : ℝ) < (finsuppAbsNorm E f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f
    rw [show (finsuppAbsNorm E f : ℂ) = ((finsuppAbsNorm E f : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
  have hsum_f : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ => (finsuppAbsNorm E f : ℂ) ^ (-s)) :=
    Summable.of_norm ((summable_finsuppAbsNorm E s.re hs).congr fun f => (hnorm_cpow f).symm)
  rw [(hasProd_euler_finsuppAbsNorm E s hs).tprod_eq]
  have hsum_f' : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      (Ideal.absNorm (idealFactorEquiv E f).1 : ℂ) ^ (-s)) :=
    hsum_f.congr fun f => by rw [absNorm_idealFactorEquiv]
  have hsum_I : Summable (fun I : {I : Ideal (𝓞 E) // I ≠ ⊥} => (Ideal.absNorm I.1 : ℂ) ^ (-s)) :=
    (idealFactorEquiv E).summable_iff.mp hsum_f'
  have htsum_eq : ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℂ) ^ (-s) =
      ∑' I : {I : Ideal (𝓞 E) // I ≠ ⊥}, (Ideal.absNorm I.1 : ℂ) ^ (-s) := by
    rw [← (idealFactorEquiv E).tsum_eq (fun I => (Ideal.absNorm I.1 : ℂ) ^ (-s))]
    exact tsum_congr fun f => by rw [absNorm_idealFactorEquiv]
  rw [htsum_eq]
  exact tsum_ideal_eq_dedekindZeta E s hsum_I

-- ### Part 4: Galois Decomposition, Inertia, Frobenius & Unified Mackey Local Log-Series Identity

private def isInInertia {K M : Type} [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] (τ : M ≃ₐ[K] M) (P : Ideal (𝓞 M)) : Prop :=
  ∀ x : 𝓞 M, τ • x - x ∈ P

private def isFrobeniusAt {K M : Type} [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] (σ : M ≃ₐ[K] M) (P : Ideal (𝓞 M)) (N : ℕ) : Prop :=
  ∀ x : 𝓞 M, σ • x - x ^ N ∈ P

private noncomputable def inertiaSubgroup (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M]
    (P : Ideal (𝓞 M)) : Subgroup (M ≃ₐ[K] M) where
  carrier := {τ | isInInertia τ P}
  one_mem' := fun x => by simp
  mul_mem' := fun {a b} ha hb x => by
    have hstab : ∀ y ∈ P, a • y ∈ P := fun y hy => by
      have : a • y = (a • y - y) + y := by ring
      rw [this]; exact P.add_mem (ha y) hy
    have h1 : a • (b • x - x) ∈ P := hstab _ (hb x)
    rw [smul_sub, ← mul_smul] at h1
    have : (a * b) • x - x = ((a * b) • x - a • x) + (a • x - x) := by ring
    rw [this]; exact P.add_mem h1 (ha x)
  inv_mem' := fun {a} ha x => by
    have hpow : ∀ n : ℕ, ∀ y : 𝓞 M, a ^ n • y - y ∈ P := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        have : a ^ (n + 1) • y - y = (a ^ n • (a • y) - a • y) + (a • y - y) := by
          rw [pow_succ, mul_smul]; ring
        rw [this]; exact P.add_mem (ih (a • y)) (ha y)
    have hpos : 0 < orderOf a := orderOf_pos a
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hinv]; exact hpow (orderOf a - 1) x

private lemma inertiaSubgroup_le_stabilizer (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M]
    (P : Ideal (𝓞 M)) :
    inertiaSubgroup K M P ≤ MulAction.stabilizer (M ≃ₐ[K] M) P := by
  intro τ hτ
  change τ • P = P
  have hle : ∀ a ∈ inertiaSubgroup K M P, a • P ≤ P := by
    intro a ha y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have h1 := ha (a⁻¹ • y)
    rw [smul_inv_smul] at h1
    have : y = (y - a⁻¹ • y) + a⁻¹ • y := by ring
    rw [this]; exact P.add_mem h1 hy
  apply le_antisymm (hle τ hτ)
  intro y hy
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact hle τ⁻¹ ((inertiaSubgroup K M P).inv_mem hτ) (Ideal.smul_mem_pointwise_smul _ _ _ hy)

private lemma isFrobeniusAt_stabilizes {K M : Type} [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M]
    (σ : M ≃ₐ[K] M) (P : Ideal (𝓞 M)) (N : ℕ) (hN : 0 < N)
    (hσ : isFrobeniusAt σ P N) : σ ∈ MulAction.stabilizer (M ≃ₐ[K] M) P := by
  change σ • P = P
  have hle : σ • P ≤ P := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have hx := hσ (σ⁻¹ • y)
    rw [smul_inv_smul] at hx
    have hpow : (σ⁻¹ • y) ^ N ∈ P := Ideal.pow_mem_of_mem P hy N hN
    have : y = (y - (σ⁻¹ • y) ^ N) + (σ⁻¹ • y) ^ N := by ring
    rw [this]; exact P.add_mem hx hpow
  apply le_antisymm hle
  have hpos : 0 < orderOf σ := orderOf_pos σ
  have hpow_le : ∀ n : ℕ, σ ^ n • P ≤ P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      exact hle (Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr (ih hy))
  have hinv_le : σ⁻¹ • P ≤ P := by
    have hinv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hinv]; exact hpow_le (orderOf σ - 1)
  intro y hy
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact hinv_le (Ideal.smul_mem_pointwise_smul _ _ _ hy)

private lemma exists_frobenius_at_prime (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 M)) [hP : P.IsPrime]
    (hcomap : P.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal) :
    ∃ σ : M ≃ₐ[K] M, isFrobeniusAt σ P (Ideal.absNorm 𝔭.asIdeal) := by
  have : P.LiesOver 𝔭.asIdeal := ⟨hcomap.symm⟩
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P 𝔭.asIdeal
  have : IsGaloisGroup (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) K M
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P
  have : Finite (𝓞 M ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne_bot
  let : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 M ⧸ P) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let : Field (𝓞 M ⧸ P) := Ideal.Quotient.field P
  let frob : (𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P)
  obtain ⟨⟨σ, _⟩, hσfrob⟩ :=
    Ideal.Quotient.stabilizerHom_surjective (M ≃ₐ[K] M) 𝔭.asIdeal P frob
  refine ⟨σ, fun x => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
  have h1 := congrArg (fun f : (𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P) =>
    f (Ideal.Quotient.mk P x)) hσfrob
  rw [Ideal.Quotient.stabilizerHom_apply] at h1
  change Ideal.Quotient.mk P (σ • x) = frob (Ideal.Quotient.mk P x) at h1
  rw [h1, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rfl

private lemma stabilizer_quot_abelian_and_card (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 M)) [hP : P.IsPrime]
    (hcomap : P.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal) :
    (∀ d₁ d₂ : M ≃ₐ[K] M,
      d₁ ∈ MulAction.stabilizer (M ≃ₐ[K] M) P →
      d₂ ∈ MulAction.stabilizer (M ≃ₐ[K] M) P →
      d₁ * d₂ * d₁⁻¹ * d₂⁻¹ ∈ inertiaSubgroup K M P) ∧
    (∀ d : M ≃ₐ[K] M, ∀ h : M ≃ₐ[K] M,
      d ∈ MulAction.stabilizer (M ≃ₐ[K] M) P →
      h ∈ inertiaSubgroup K M P →
      d * h * d⁻¹ ∈ inertiaSubgroup K M P) ∧
    (Fintype.card (MulAction.stabilizer (M ≃ₐ[K] M) P) =
      Fintype.card (inertiaSubgroup K M P) * 𝔭.asIdeal.inertiaDeg' P) := by
  have : P.LiesOver 𝔭.asIdeal := ⟨hcomap.symm⟩
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P 𝔭.asIdeal
  have : IsGaloisGroup (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) K M
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P
  have : Finite (𝓞 M ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne_bot
  let : Fintype (𝓞 K ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 M ⧸ P) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let : Field (𝓞 M ⧸ P) := Ideal.Quotient.field P
  let Ψ : MulAction.stabilizer (M ≃ₐ[K] M) P →* ((𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P)) :=
    Ideal.Quotient.stabilizerHom P 𝔭.asIdeal (M ≃ₐ[K] M)
  have hsurj : Function.Surjective Ψ := Ideal.Quotient.stabilizerHom_surjective (M ≃ₐ[K] M) 𝔭.asIdeal P
  have hker : ∀ d : MulAction.stabilizer (M ≃ₐ[K] M) P,
      d ∈ Ψ.ker ↔ d.1 ∈ inertiaSubgroup K M P := by
    intro d
    rw [MonoidHom.mem_ker]
    constructor
    · intro h1 x
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have h2 := congrArg (fun f : (𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P) =>
        f (Ideal.Quotient.mk P x)) h1
      simpa [Ψ, Ideal.Quotient.stabilizerHom_apply, MulAction.subgroup_smul_def] using h2
    · intro hI
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk P (d.1 • x) = Ideal.Quotient.mk P x
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hI x
  have hcomm : ∀ f g : (𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P), f * g = g * f := by
    intro f g
    obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P)).2 f
    obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P)).2 g
    rw [← pow_add, add_comm, pow_add]
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₂
    let D := MulAction.stabilizer (M ≃ₐ[K] M) P
    have hmem : d₁ * d₂ * d₁⁻¹ * d₂⁻¹ ∈ D :=
      D.mul_mem (D.mul_mem (D.mul_mem hd₁ hd₂) (D.inv_mem hd₁)) (D.inv_mem hd₂)
    rw [← hker ⟨d₁ * d₂ * d₁⁻¹ * d₂⁻¹, hmem⟩, MonoidHom.mem_ker]
    have hprod : (⟨d₁ * d₂ * d₁⁻¹ * d₂⁻¹, hmem⟩ : D) =
        ⟨d₁, hd₁⟩ * ⟨d₂, hd₂⟩ * ⟨d₁, hd₁⟩⁻¹ * ⟨d₂, hd₂⟩⁻¹ := by ext; rfl
    rw [hprod, map_mul, map_mul, map_mul, map_inv, map_inv,
      hcomm (Ψ ⟨d₁, hd₁⟩) (Ψ ⟨d₂, hd₂⟩)]
    group
  · intro d h hd hh
    let D := MulAction.stabilizer (M ≃ₐ[K] M) P
    have hhD : h ∈ D := inertiaSubgroup_le_stabilizer K M P hh
    have hmem : d * h * d⁻¹ ∈ D := D.mul_mem (D.mul_mem hd hhD) (D.inv_mem hd)
    rw [← hker ⟨d * h * d⁻¹, hmem⟩, MonoidHom.mem_ker]
    have hprod : (⟨d * h * d⁻¹, hmem⟩ : D) = ⟨d, hd⟩ * ⟨h, hhD⟩ * ⟨d, hd⟩⁻¹ := by ext; rfl
    have hhker : Ψ ⟨h, hhD⟩ = 1 := (hker ⟨h, hhD⟩).mpr hh
    rw [hprod, map_mul, map_mul, hhker, mul_one, map_inv, mul_inv_cancel]
  · have heq_quot := QuotientGroup.quotientKerEquivOfSurjective Ψ hsurj
    have hcard_gal : Fintype.card ((𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P)) =
        Module.finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P) := by
      rw [← Fintype.card_fin (Module.finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P))]
      exact (Fintype.card_of_bijective (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
        (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P))).symm
    have hcard_ker : Fintype.card Ψ.ker = Fintype.card (inertiaSubgroup K M P) := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1.1, (hker x.1).mp x.2⟩
          invFun := fun y => ⟨⟨y.1, inertiaSubgroup_le_stabilizer K M P y.2⟩,
            (hker ⟨y.1, inertiaSubgroup_le_stabilizer K M P y.2⟩).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hlag := Subgroup.card_mul_index Ψ.ker
    have hidx : Ψ.ker.index = Fintype.card ((𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ 𝔭.asIdeal] (𝓞 M ⧸ P)) := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr heq_quot.toEquiv
    have hinert : 𝔭.asIdeal.inertiaDeg' P = Module.finrank (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 M ⧸ P) :=
      Ideal.inertiaDeg'_algebraMap 𝔭.asIdeal P
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    rw [← hlag, hcard_ker, hidx, hcard_gal, hinert]

private lemma absNorm_eq_pow_inertiaDeg {K E : Type} [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] [FiniteDimensional K E]
    (q : HeightOneSpectrum (𝓞 K)) (p : HeightOneSpectrum (𝓞 E))
    (hcomap : p.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = q.asIdeal) :
    Ideal.absNorm p.asIdeal =
      (Ideal.absNorm q.asIdeal) ^ (q.asIdeal.inertiaDeg' p.asIdeal) := by
  have : p.asIdeal.LiesOver q.asIdeal := ⟨hcomap.symm⟩
  have : q.asIdeal.IsMaximal := q.isMaximal
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : Finite (𝓞 E ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let : Fintype (𝓞 K ⧸ q.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 E ⧸ p.asIdeal) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  let : Field (𝓞 E ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  have hinert : q.asIdeal.inertiaDeg' p.asIdeal = Module.finrank (𝓞 K ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal) :=
    Ideal.inertiaDeg'_algebraMap q.asIdeal p.asIdeal
  rw [hinert, Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  have : Module.Finite (𝓞 K ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal) := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank (K := 𝓞 K ⧸ q.asIdeal) (V := 𝓞 E ⧸ p.asIdeal)

private noncomputable def primeFiberFinset (K₀ E : Type) [Field K₀] [Field E]
    [NumberField K₀] [NumberField E] [Algebra K₀ E]
    (q : HeightOneSpectrum (𝓞 K₀)) : Finset (HeightOneSpectrum (𝓞 E)) :=
  (IsDedekindDomain.primesOverFinset q.asIdeal (𝓞 E)).attach.map
    ⟨fun (P : {I : Ideal (𝓞 E) // I ∈ IsDedekindDomain.primesOverFinset q.asIdeal (𝓞 E)}) =>
      ⟨P.1,
        ((IsDedekindDomain.mem_primesOverFinset_iff q.ne_bot (𝓞 E)).mp P.2).1,
        have : P.1.LiesOver q.asIdeal :=
          ((IsDedekindDomain.mem_primesOverFinset_iff q.ne_bot (𝓞 E)).mp P.2).2
        Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P.1⟩,
     fun _ _ h => Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)⟩

private lemma smul_pow_ringOfIntegers {K M : Type} [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M]
    (g : M ≃ₐ[K] M) (x : 𝓞 M) (n : ℕ) : g • (x ^ n) = (g • x) ^ n :=
  Subtype.ext (map_pow g x.1 n)

private lemma mem_primeFiberFinset (K₀ E : Type) [Field K₀] [Field E]
    [NumberField K₀] [NumberField E] [Algebra K₀ E]
    (q : HeightOneSpectrum (𝓞 K₀)) (p : HeightOneSpectrum (𝓞 E)) :
    p ∈ primeFiberFinset K₀ E q ↔ p.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 E)) = q.asIdeal := by
  simp only [primeFiberFinset, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨P, hP⟩, heq⟩
    have h1 := ((IsDedekindDomain.mem_primesOverFinset_iff q.ne_bot (𝓞 E)).mp hP).2
    have hPeq : P = p.asIdeal := congrArg HeightOneSpectrum.asIdeal heq
    rw [← hPeq]
    exact h1.over.symm
  · intro hcomap
    have hmem : p.asIdeal ∈ IsDedekindDomain.primesOverFinset q.asIdeal (𝓞 E) :=
      (IsDedekindDomain.mem_primesOverFinset_iff q.ne_bot (𝓞 E)).mpr ⟨p.isPrime, ⟨hcomap.symm⟩⟩
    exact ⟨⟨p.asIdeal, hmem⟩, HeightOneSpectrum.ext rfl⟩

private lemma abelian_local_eigenvalue_exists (E L : Type) [Field E] [Field L]
    [NumberField E] [NumberField L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    (hab : ∀ σ τ : L ≃ₐ[E] L, σ * τ = τ * σ)
    (χ : (L ≃ₐ[E] L) →* ℂ) :
    ∃ a : HeightOneSpectrum (𝓞 E) → ℂ,
      (∀ p : HeightOneSpectrum (𝓞 E), ‖a p‖ ≤ 1) ∧
      (∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L)),
        P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal →
        ∀ σ : L ≃ₐ[E] L, isFrobeniusAt σ P (Ideal.absNorm p.asIdeal) →
          ((∀ τ : L ≃ₐ[E] L, isInInertia τ P → χ τ = 1) → a p = χ σ) ∧
          ((∃ τ : L ≃ₐ[E] L, isInInertia τ P ∧ χ τ ≠ 1) → a p = 0)) := by
  have hchoice : ∀ p : HeightOneSpectrum (𝓞 E),
      ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal := by
    intro p
    have : p.asIdeal.IsMaximal := p.isMaximal
    obtain ⟨P, hPmax, hPlies⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) p.asIdeal
        (fun x hx => by
          rw [RingHom.mem_ker] at hx
          have h1 : algebraMap E L (x : E) = 0 := by
            change (algebraMap (𝓞 E) (𝓞 L) x : L) = 0; rw [hx]; rfl
          have hx0E : (x : E) = 0 := (algebraMap E L).injective (by rw [map_zero]; exact h1)
          have hx0 : x = 0 := Subtype.ext hx0E
          rw [hx0]; exact p.asIdeal.zero_mem)
    exact ⟨P, hPmax.isPrime, hPlies⟩
  let P₀ : HeightOneSpectrum (𝓞 E) → Ideal (𝓞 L) := fun p => (hchoice p).choose
  have hP₀_prime : ∀ p, (P₀ p).IsPrime := fun p => (hchoice p).choose_spec.1
  have hP₀_comap : ∀ p, (P₀ p).comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal :=
    fun p => (hchoice p).choose_spec.2
  have hσ₀ : ∀ p : HeightOneSpectrum (𝓞 E),
      ∃ σ : L ≃ₐ[E] L, isFrobeniusAt σ (P₀ p) (Ideal.absNorm p.asIdeal) := fun p => by
    have : (P₀ p).IsPrime := hP₀_prime p
    exact exists_frobenius_at_prime E L p (P₀ p) (hP₀_comap p)
  let σ₀ : HeightOneSpectrum (𝓞 E) → (L ≃ₐ[E] L) := fun p => (hσ₀ p).choose
  have hσ₀_frob : ∀ p, isFrobeniusAt (σ₀ p) (P₀ p) (Ideal.absNorm p.asIdeal) :=
    fun p => (hσ₀ p).choose_spec
  let a : HeightOneSpectrum (𝓞 E) → ℂ := fun p =>
    if ∀ τ : L ≃ₐ[E] L, isInInertia τ (P₀ p) → χ τ = 1 then χ (σ₀ p) else 0
  refine ⟨a, ?_, ?_⟩
  · intro p
    dsimp only [a]
    split_ifs
    · rw [norm_char_eq_one]
    · simp
  · intro p P hP hcomap σ hσ
    have : IsGaloisGroup (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) :=
      IsGaloisGroup.of_isFractionRing (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) E L
    have : (P₀ p).IsPrime := hP₀_prime p
    have : (P₀ p).LiesOver p.asIdeal := ⟨(hP₀_comap p).symm⟩
    have : P.LiesOver p.asIdeal := ⟨hcomap.symm⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal (P₀ p) P (L ≃ₐ[E] L)
    have hI_iff : ∀ τ : L ≃ₐ[E] L, isInInertia τ P ↔ isInInertia τ (P₀ p) := by
      intro τ
      rw [← hg]
      constructor
      · intro hτ x
        have h1 := hτ (g • x)
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
        have hcomm : g⁻¹ • (τ • (g • x) - g • x) = τ • x - x := by
          rw [smul_sub, ← mul_smul, ← mul_smul, hab g⁻¹ τ, mul_assoc, inv_mul_cancel, mul_one,
            inv_smul_smul]
        rwa [hcomm] at h1
      · intro hτ x
        have h1 := hτ (g⁻¹ • x)
        have h2 := Ideal.smul_mem_pointwise_smul g _ (P₀ p) h1
        have hcomm : g • (τ • (g⁻¹ • x) - g⁻¹ • x) = τ • x - x := by
          rw [smul_sub, ← mul_smul, ← mul_smul, hab g τ, mul_assoc, mul_inv_cancel, mul_one,
            smul_inv_smul]
        rwa [hcomm] at h2
    have hσ_at_P₀ : isFrobeniusAt σ (P₀ p) (Ideal.absNorm p.asIdeal) := by
      intro x
      have h1 := hσ (g • x)
      rw [← hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
      have hcomm : g⁻¹ • (σ • (g • x) - (g • x) ^ Ideal.absNorm p.asIdeal) =
          σ • x - x ^ Ideal.absNorm p.asIdeal := by
        rw [smul_sub, ← mul_smul, hab g⁻¹ σ, mul_smul, inv_smul_smul,
          smul_pow_ringOfIntegers, inv_smul_smul]
      rwa [hcomm] at h1
    have hdiff_I : (σ₀ p)⁻¹ * σ ∈ inertiaSubgroup E L (P₀ p) := by
      intro x
      have h1 := hσ_at_P₀ x
      have h2 := hσ₀_frob p x
      have hsub : σ • x - (σ₀ p) • x ∈ P₀ p := by
        have : σ • x - (σ₀ p) • x =
            (σ • x - x ^ Ideal.absNorm p.asIdeal) - ((σ₀ p) • x - x ^ Ideal.absNorm p.asIdeal) := by ring
        rw [this]; exact (P₀ p).sub_mem h1 h2
      have hstab : σ₀ p ∈ MulAction.stabilizer (L ≃ₐ[E] L) (P₀ p) :=
        isFrobeniusAt_stabilizes (σ₀ p) (P₀ p) (Ideal.absNorm p.asIdeal)
          (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two E p)) (hσ₀_frob p)
      have hinv_stab : (σ₀ p)⁻¹ • (P₀ p) = P₀ p := by
        have : (σ₀ p) • (P₀ p) = P₀ p := hstab
        have := congrArg (fun J => (σ₀ p)⁻¹ • J) this
        simpa [inv_smul_smul] using this.symm
      have h3 := Ideal.smul_mem_pointwise_smul (σ₀ p)⁻¹ _ (P₀ p) hsub
      rw [hinv_stab, smul_sub, inv_smul_smul, ← mul_smul] at h3
      exact h3
    constructor
    · intro htriv
      have htriv0 : ∀ τ : L ≃ₐ[E] L, isInInertia τ (P₀ p) → χ τ = 1 :=
        fun τ hτ => htriv τ ((hI_iff τ).mpr hτ)
      dsimp only [a]
      rw [if_pos htriv0]
      have h1 : χ ((σ₀ p)⁻¹ * σ) = 1 := htriv0 _ hdiff_I
      rw [map_mul, map_inv] at h1
      have hne : χ (σ₀ p) ≠ 0 := by
        intro h0
        have := norm_char_eq_one χ (σ₀ p)
        rw [h0, norm_zero] at this; norm_num at this
      exact (inv_mul_eq_one₀ hne).mp h1
    · intro ⟨τ, hτ, hχτ⟩
      dsimp only [a]
      rw [if_neg]
      intro hall
      exact hχτ (hall τ ((hI_iff τ).mp hτ))

private lemma mackey_local_log_identity (K₀ L : Type) [Field K₀] [Field L]
    [NumberField K₀] [NumberField L] [Algebra K₀ L] [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (C : Subgroup (L ≃ₐ[K₀] L)) (hCab : ∀ c₁ c₂ : C, c₁ * c₂ = c₂ * c₁)
    (χ : C →* ℂ)
    (q : HeightOneSpectrum (𝓞 K₀))
    (P₀ : Ideal (𝓞 L)) [hP₀_prime : P₀.IsPrime]
    (hP₀_comap : P₀.comap (algebraMap (𝓞 K₀) (𝓞 L)) = q.asIdeal)
    (φ : L ≃ₐ[K₀] L) (hφ : isFrobeniusAt φ P₀ (Ideal.absNorm q.asIdeal))
    (E : Type) [Field E] [NumberField E] [Algebra K₀ E] [Algebra E L] [IsScalarTower K₀ E L]
    [FiniteDimensional K₀ E] [FiniteDimensional E L] [IsGalois E L]
    (eC : C ≃* (L ≃ₐ[E] L))
    (heC_val : ∀ (c : C) (x : L), (eC c) x = c.1 x)
    (heC_mem : ∀ g : L ≃ₐ[K₀] L, g ∈ C ↔ ∀ x : E, g (algebraMap E L x) = algebraMap E L x)
    (a : HeightOneSpectrum (𝓞 E) → ℂ)
    (ha_spec : ∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L)),
      P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal →
      ∀ σ : L ≃ₐ[E] L, isFrobeniusAt σ P (Ideal.absNorm p.asIdeal) →
        ((∀ τ : L ≃ₐ[E] L, isInInertia τ P → χ (eC.symm τ) = 1) → a p = χ (eC.symm σ)) ∧
        ((∃ τ : L ≃ₐ[E] L, isInInertia τ P ∧ χ (eC.symm τ) ≠ 1) → a p = 0))
    (m : ℕ) (hm : 1 ≤ m) :
    (Fintype.card (inertiaSubgroup K₀ L P₀) : ℂ)⁻¹ *
        ∑ h : inertiaSubgroup K₀ L P₀, indChar C χ (φ ^ m * h.1) =
      ∑ p ∈ primeFiberFinset K₀ E q,
        if q.asIdeal.inertiaDeg' p.asIdeal ∣ m then
          (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
            a p ^ (m / q.asIdeal.inertiaDeg' p.asIdeal)
        else 0 := by
  let G := L ≃ₐ[K₀] L
  let D := MulAction.stabilizer G P₀
  let I := inertiaSubgroup K₀ L P₀
  have hq_max : q.asIdeal.IsMaximal := q.isMaximal
  have hP₀_lies : P₀.LiesOver q.asIdeal := ⟨hP₀_comap.symm⟩
  have hP₀_ne_bot : P₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P₀
  have hP₀_max : P₀.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P₀ q.asIdeal
  have : IsGaloisGroup G (𝓞 K₀) (𝓞 L) := IsGaloisGroup.of_isFractionRing G (𝓞 K₀) (𝓞 L) K₀ L
  have : IsGaloisGroup (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) E L
  have hcomap_tower : ∀ P : Ideal (𝓞 L),
      (P.comap (algebraMap (𝓞 E) (𝓞 L))).comap (algebraMap (𝓞 K₀) (𝓞 E)) =
        P.comap (algebraMap (𝓞 K₀) (𝓞 L)) := by
    intro P
    rw [Ideal.comap_comap]
    congr 1
    ext x
    change algebraMap E L (algebraMap K₀ E x.1) = algebraMap K₀ L x.1
    rw [← IsScalarTower.algebraMap_apply]
  let π : G → HeightOneSpectrum (𝓞 E) := fun t =>
    let Pt : Ideal (𝓞 L) := t • P₀
    have hPt_prime : Pt.IsPrime := by
      have : Pt = P₀.comap (MulSemiringAction.toRingEquiv G (𝓞 L) t⁻¹).toRingHom := by
        ext x; simp [Pt, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      rw [this]; exact Ideal.IsPrime.comap _
    have hPt_comap_q : Pt.comap (algebraMap (𝓞 K₀) (𝓞 L)) = q.asIdeal := by
      ext x
      simp only [Ideal.mem_comap, Pt, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hfix : t⁻¹ • (algebraMap (𝓞 K₀) (𝓞 L) x) = algebraMap (𝓞 K₀) (𝓞 L) x := by
        apply Subtype.ext
        change t⁻¹ (algebraMap K₀ L x.1) = algebraMap K₀ L x.1
        exact AlgEquiv.commutes t⁻¹ x.1
      rw [hfix, ← Ideal.mem_comap, hP₀_comap]
    let pI : Ideal (𝓞 E) := Pt.comap (algebraMap (𝓞 E) (𝓞 L))
    have hpI_prime : pI.IsPrime := Ideal.IsPrime.comap _
    have hpI_comap_q : pI.comap (algebraMap (𝓞 K₀) (𝓞 E)) = q.asIdeal := by
      dsimp only [pI]; rw [hcomap_tower, hPt_comap_q]
    have hpI_ne : pI ≠ ⊥ := by
      have : pI.LiesOver q.asIdeal := ⟨hpI_comap_q.symm⟩
      exact Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot pI
    ⟨pI, hpI_prime, hpI_ne⟩
  have hπ_mem : ∀ t : G, π t ∈ primeFiberFinset K₀ E q := by
    intro t
    rw [mem_primeFiberFinset]
    change ((t • P₀).comap (algebraMap (𝓞 E) (𝓞 L))).comap (algebraMap (𝓞 K₀) (𝓞 E)) = q.asIdeal
    rw [hcomap_tower]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hfix : t⁻¹ • (algebraMap (𝓞 K₀) (𝓞 L) x) = algebraMap (𝓞 K₀) (𝓞 L) x := by
      apply Subtype.ext
      change t⁻¹ (algebraMap K₀ L x.1) = algebraMap K₀ L x.1
      exact AlgEquiv.commutes t⁻¹ x.1
    rw [hfix, ← Ideal.mem_comap, hP₀_comap]
  have hLHS_swap : (Fintype.card I : ℂ)⁻¹ * ∑ h : I, indChar C χ (φ ^ m * h.1) =
      ∑ p ∈ primeFiberFinset K₀ E q,
        (Fintype.card I : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ *
          ∑ t ∈ Finset.univ.filter (fun t : G => π t = p),
            ∑ h : I, if hm_mem : t * (φ ^ m * h.1) * t⁻¹ ∈ C then
              χ ⟨t * (φ ^ m * h.1) * t⁻¹, hm_mem⟩ else 0 := by
    simp only [indChar]
    have h1 : (Fintype.card I : ℂ)⁻¹ * ∑ h : I, (Fintype.card C : ℂ)⁻¹ *
          ∑ t : G, (if hm_mem : t * (φ ^ m * h.1) * t⁻¹ ∈ C then
            χ ⟨t * (φ ^ m * h.1) * t⁻¹, hm_mem⟩ else 0) =
        (Fintype.card I : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ *
          ∑ t : G, ∑ h : I, (if hm_mem : t * (φ ^ m * h.1) * t⁻¹ ∈ C then
            χ ⟨t * (φ ^ m * h.1) * t⁻¹, hm_mem⟩ else 0) := by
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_comm]
    rw [h1]
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
      (t := primeFiberFinset K₀ E q)
      (g := π) (fun t _ => hπ_mem t)
      (f := fun t : G => ∑ h : I, if hm_mem : t * (φ ^ m * h.1) * t⁻¹ ∈ C then
        χ ⟨t * (φ ^ m * h.1) * t⁻¹, hm_mem⟩ else 0)).symm
    rw [hpart, Finset.mul_sum]
  rw [hLHS_swap]
  refine Finset.sum_congr rfl fun p hp_fib => ?_
  have hp_comap : p.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 E)) = q.asIdeal :=
    (mem_primeFiberFinset K₀ E q p).mp hp_fib
  have hex_t₀ : ∃ t₀ : G, π t₀ = p := by
    have : p.asIdeal.IsMaximal := p.isMaximal
    obtain ⟨P, hPmax, hPlies⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) p.asIdeal
        (fun x hx => by
          rw [RingHom.mem_ker] at hx
          have h1 : algebraMap E L (x : E) = 0 := by
            change (algebraMap (𝓞 E) (𝓞 L) x : L) = 0; rw [hx]; rfl
          have hx0E : (x : E) = 0 := (algebraMap E L).injective (by rw [map_zero]; exact h1)
          have hx0 : x = 0 := Subtype.ext hx0E
          rw [hx0]; exact p.asIdeal.zero_mem)
    have : P.IsPrime := hPmax.isPrime
    have hP_q : P.comap (algebraMap (𝓞 K₀) (𝓞 L)) = q.asIdeal := by
      rw [← hcomap_tower, hPlies, hp_comap]
    have : P.LiesOver q.asIdeal := ⟨hP_q.symm⟩
    obtain ⟨t₀, ht₀⟩ := Ideal.exists_smul_eq_of_isGaloisGroup q.asIdeal P₀ P G
    refine ⟨t₀, HeightOneSpectrum.ext ?_⟩
    change (t₀ • P₀).comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal
    rw [ht₀, hPlies]
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  let P : Ideal (𝓞 L) := t₀ • P₀
  have hP_prime : P.IsPrime := by
    have : P = P₀.comap (MulSemiringAction.toRingEquiv G (𝓞 L) t₀⁻¹).toRingHom := by
      ext x; simp [P, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [this]; exact Ideal.IsPrime.comap _
  have hP_comap_p : P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal := congrArg HeightOneSpectrum.asIdeal ht₀
  have hP_comap_q : P.comap (algebraMap (𝓞 K₀) (𝓞 L)) = q.asIdeal := by
    rw [← hcomap_tower, hP_comap_p, hp_comap]
  have hP_lies_p : P.LiesOver p.asIdeal := ⟨hP_comap_p.symm⟩
  have hP_lies_q : P.LiesOver q.asIdeal := ⟨hP_comap_q.symm⟩
  have hP_max : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P q.asIdeal
  have hc_smul_eq : ∀ (c : C) (x : 𝓞 L), (eC c) • x = c.1 • x := fun c x =>
    Subtype.ext (heC_val c x.1)
  have hc_ideal_eq : ∀ (c : C) (J : Ideal (𝓞 L)), (eC c) • J = c.1 • J := fun c J => by
    ext y
    simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : (eC c)⁻¹ • y = c.1⁻¹ • y := by
      rw [← map_inv]; exact hc_smul_eq c⁻¹ y
    rw [hinv]
  have hfib_iff : ∀ t : G, π t = p ↔ ∃ c : C, ∃ d : D, t = c.1 * t₀ * d.1 := by
    intro t
    constructor
    · intro ht
      have hPt_prime : (t • P₀).IsPrime := by
        have : t • P₀ = P₀.comap (MulSemiringAction.toRingEquiv G (𝓞 L) t⁻¹).toRingHom := by
          ext x; simp [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
        rw [this]; exact Ideal.IsPrime.comap _
      have hPt_p : (t • P₀).comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal :=
        congrArg HeightOneSpectrum.asIdeal ht
      have : (t • P₀).LiesOver p.asIdeal := ⟨hPt_p.symm⟩
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal P (t • P₀) (L ≃ₐ[E] L)
      let c : C := eC.symm σ
      have hcP : c.1 • P = t • P₀ := by
        rw [← hc_ideal_eq c P, MulEquiv.apply_symm_apply]; exact hσ
      have hd : t₀⁻¹ * c.1⁻¹ * t ∈ D := by
        change (t₀⁻¹ * c.1⁻¹ * t) • P₀ = P₀
        rw [mul_assoc, mul_smul, mul_smul, ← hcP, inv_smul_smul, inv_smul_smul]
      exact ⟨c, ⟨t₀⁻¹ * c.1⁻¹ * t, hd⟩, by group⟩
    · rintro ⟨c, d, rfl⟩
      apply HeightOneSpectrum.ext
      change ((c.1 * t₀ * d.1) • P₀).comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal
      have hdP : d.1 • P₀ = P₀ := d.2
      rw [mul_smul, mul_smul, hdP]
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hfix : c.1⁻¹ • algebraMap (𝓞 E) (𝓞 L) x = algebraMap (𝓞 E) (𝓞 L) x := by
        apply Subtype.ext
        exact (heC_mem c.1⁻¹).mp (C.inv_mem c.2) x.1
      rw [hfix, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← Ideal.mem_comap, hP_comap_p]
  -- Conjugated Frobenius `φP = t₀ * φ * t₀⁻¹` and inertia `IP = inertiaSubgroup K₀ L P`
  let φP : G := t₀ * φ * t₀⁻¹
  let DP : Subgroup G := MulAction.stabilizer G P
  let IP : Subgroup G := inertiaSubgroup K₀ L P
  have hφ_D : φ ∈ D := isFrobeniusAt_stabilizes φ P₀ (Ideal.absNorm q.asIdeal)
    (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)) hφ
  have hφP_frob : isFrobeniusAt φP P (Ideal.absNorm q.asIdeal) := by
    intro x
    have h1 := hφ (t₀⁻¹ • x)
    have h2 := Ideal.smul_mem_pointwise_smul t₀ _ P₀ h1
    have h3 : t₀ • (φ • (t₀⁻¹ • x) - (t₀⁻¹ • x) ^ Ideal.absNorm q.asIdeal) =
        φP • x - x ^ Ideal.absNorm q.asIdeal := by
      rw [smul_sub, ← mul_smul, ← mul_smul, smul_pow_ringOfIntegers, smul_inv_smul]
    rwa [h3] at h2
  have hI_conj : ∀ h : G, h ∈ I ↔ t₀ * h * t₀⁻¹ ∈ IP := by
    intro h
    constructor
    · intro hh x
      have h1 := hh (t₀⁻¹ • x)
      have h2 := Ideal.smul_mem_pointwise_smul t₀ _ P₀ h1
      have h3 : t₀ • (h • (t₀⁻¹ • x) - t₀⁻¹ • x) = (t₀ * h * t₀⁻¹) • x - x := by
        rw [smul_sub, ← mul_smul, ← mul_smul, smul_inv_smul]
      rwa [h3] at h2
    · intro hh x
      have h1 := hh (t₀ • x)
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
      have h3 : t₀⁻¹ • ((t₀ * h * t₀⁻¹) • (t₀ • x) - t₀ • x) = h • x - x := by
        rw [smul_sub, ← mul_smul, ← mul_smul, inv_smul_smul]
        congr 1; rw [show t₀⁻¹ * (t₀ * h * t₀⁻¹) * t₀ = h by group]
      rwa [h3] at h1
  have hD_conj : ∀ d : G, d ∈ D ↔ t₀ * d * t₀⁻¹ ∈ DP := by
    intro d
    change d • P₀ = P₀ ↔ (t₀ * d * t₀⁻¹) • (t₀ • P₀) = t₀ • P₀
    constructor
    · intro hd; rw [mul_smul, mul_smul, inv_smul_smul, hd]
    · intro hd
      rw [mul_smul, mul_smul, inv_smul_smul] at hd
      have := congrArg (fun J => t₀⁻¹ • J) hd
      simpa [inv_smul_smul] using this
  -- Every `t` in the fiber has the SAME inner inertia sum `∑_{h ∈ IP} χ̃(φP^m * h)`
  obtain ⟨hD_comm, hD_norm, hD_card⟩ := stabilizer_quot_abelian_and_card K₀ L q P₀ hP₀_comap
  have hconst_inner : ∀ t ∈ Finset.univ.filter (fun t : G => π t = p),
      (∑ h : I, if hm_mem : t * (φ ^ m * h.1) * t⁻¹ ∈ C then
          χ ⟨t * (φ ^ m * h.1) * t⁻¹, hm_mem⟩ else 0) =
        ∑ h : IP, if hm_mem : φP ^ m * h.1 ∈ C then
          χ ⟨φP ^ m * h.1, hm_mem⟩ else 0 := by
    intro t ht
    obtain ⟨c, d, rfl⟩ := (hfib_iff t).mp (Finset.mem_filter.mp ht).2
    have hφm_D : φ ^ m ∈ D := D.pow_mem hφ_D m
    have hcomm_I : φ ^ (- (m : ℤ)) * (d.1 * φ ^ m * d.1⁻¹) ∈ I := by
      have h1 : d.1 * φ ^ m * d.1⁻¹ * (φ ^ m)⁻¹ ∈ I := hD_comm d.1 (φ ^ m) d.2 hφm_D
      have h2 := hD_norm (φ ^ m)⁻¹ _ (D.inv_mem hφm_D) h1
      have heq : (φ ^ m)⁻¹ * (d.1 * φ ^ m * d.1⁻¹ * (φ ^ m)⁻¹) * (φ ^ m)⁻¹⁻¹ =
          φ ^ (-(m : ℤ)) * (d.1 * φ ^ m * d.1⁻¹) := by
        rw [inv_inv, zpow_neg, zpow_natCast]; group
      rwa [heq] at h2
    let eI : I ≃ IP :=
      { toFun := fun h =>
          let u : G := φ ^ (-(m : ℤ)) * (d.1 * φ ^ m * d.1⁻¹) * (d.1 * h.1 * d.1⁻¹)
          have hu : u ∈ I := I.mul_mem hcomm_I (hD_norm d.1 h.1 d.2 h.2)
          ⟨t₀ * u * t₀⁻¹, (hI_conj u).mp hu⟩
        invFun := fun h' =>
          let v : G := t₀⁻¹ * h'.1 * t₀
          have hv : v ∈ I := (hI_conj v).mpr (by rw [show t₀ * v * t₀⁻¹ = h'.1 by dsimp only [v]; group]; exact h'.2)
          let w : G := d.1⁻¹ * ((φ ^ (-(m : ℤ)) * (d.1 * φ ^ m * d.1⁻¹))⁻¹ * v) * d.1
          have hw : w ∈ I := by
            have h1 := hD_norm d.1⁻¹ _ (D.inv_mem d.2) (I.mul_mem (I.inv_mem hcomm_I) hv)
            simpa [w] using h1
          ⟨w, hw⟩
        left_inv := fun h => by
          apply Subtype.ext; dsimp only; group
        right_inv := fun h' => by
          apply Subtype.ext; dsimp only; group }
    refine Fintype.sum_equiv eI _ _ fun h => ?_
    have hconj_eq : (c.1 * t₀ * d.1) * (φ ^ m * h.1) * (c.1 * t₀ * d.1)⁻¹ =
        c.1 * (φP ^ m * (eI h).1) * c.1⁻¹ := by
      have hφP_pow_all : ∀ k : ℕ, φP ^ k = t₀ * φ ^ k * t₀⁻¹ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih]; dsimp only [φP]; group
      rw [hφP_pow_all m]
      change (c.1 * t₀ * d.1) * (φ ^ m * h.1) * (c.1 * t₀ * d.1)⁻¹ =
        c.1 * (t₀ * φ ^ m * t₀⁻¹ * (t₀ * (φ ^ (-(m : ℤ)) * (d.1 * φ ^ m * d.1⁻¹) *
          (d.1 * h.1 * d.1⁻¹)) * t₀⁻¹)) * c.1⁻¹
      rw [zpow_neg, zpow_natCast]
      group
    rw [hconj_eq]
    have hmem_iff : c.1 * (φP ^ m * (eI h).1) * c.1⁻¹ ∈ C ↔ φP ^ m * (eI h).1 ∈ C := by
      constructor
      · intro hmC
        have := C.mul_mem (C.mul_mem (C.inv_mem c.2) hmC) c.2
        simpa [mul_assoc] using this
      · intro hmC
        exact C.mul_mem (C.mul_mem c.2 hmC) (C.inv_mem c.2)
    by_cases hmem : φP ^ m * (eI h).1 ∈ C
    · rw [dif_pos (hmem_iff.mpr hmem), dif_pos hmem]
      have hsub : (⟨c.1 * (φP ^ m * (eI h).1) * c.1⁻¹, hmem_iff.mpr hmem⟩ : C) =
          c * ⟨φP ^ m * (eI h).1, hmem⟩ * c⁻¹ := by ext; rfl
      rw [hsub, hCab c ⟨φP ^ m * (eI h).1, hmem⟩, mul_assoc, mul_inv_cancel, mul_one]
    · rw [dif_neg (mt hmem_iff.mp hmem), dif_neg hmem]
  rw [Finset.sum_congr rfl hconst_inner, Finset.sum_const, nsmul_eq_mul]
  -- Exact double-coset fiber cardinality: `card(fiber) * card(C ⊓ DP) = card(C) * card(D)`
  have hfib_card : ((Finset.univ.filter (fun t : G => π t = p)).card : ℕ) *
      Fintype.card (C ⊓ DP : Subgroup G) = Fintype.card C * Fintype.card D := by
    let μ : C × D → G := fun x => x.1.1 * t₀ * x.2.1
    have hμ_mem : ∀ x : C × D, μ x ∈ Finset.univ.filter (fun t : G => π t = p) := fun x =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib_iff (μ x)).mpr ⟨x.1, x.2, rfl⟩⟩
    have hpart := (Finset.card_eq_sum_ones (Finset.univ : Finset (C × D))).trans
      (Finset.sum_fiberwise_of_maps_to (g := μ) (fun x _ => hμ_mem x) (fun _ => 1)).symm
    have hfib_each : ∀ t ∈ Finset.univ.filter (fun t : G => π t = p),
        ∑ _x ∈ Finset.univ.filter (fun x : C × D => μ x = t), 1 =
          Fintype.card (C ⊓ DP : Subgroup G) := by
      intro t ht
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      obtain ⟨c₀, d₀, rfl⟩ := (hfib_iff t).mp (Finset.mem_filter.mp ht).2
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨c, d⟩, hcd⟩ =>
            let u : G := c₀.1⁻¹ * c.1
            have huC : u ∈ C := C.mul_mem (C.inv_mem c₀.2) c.2
            have heq : c.1 * t₀ * d.1 = c₀.1 * t₀ * d₀.1 := (Finset.mem_filter.mp hcd).2
            have huD : t₀⁻¹ * u * t₀ ∈ D := by
              have : t₀⁻¹ * u * t₀ = d₀.1 * d.1⁻¹ := by
                dsimp only [u]
                have h1 : c₀.1⁻¹ * c.1 * t₀ = t₀ * d₀.1 * d.1⁻¹ := by
                  calc c₀.1⁻¹ * c.1 * t₀ = c₀.1⁻¹ * (c.1 * t₀ * d.1) * d.1⁻¹ := by group
                    _ = c₀.1⁻¹ * (c₀.1 * t₀ * d₀.1) * d.1⁻¹ := by rw [heq]
                    _ = t₀ * d₀.1 * d.1⁻¹ := by group
                calc t₀⁻¹ * (c₀.1⁻¹ * c.1) * t₀ = t₀⁻¹ * (c₀.1⁻¹ * c.1 * t₀) := by group
                  _ = t₀⁻¹ * (t₀ * d₀.1 * d.1⁻¹) := by rw [h1]
                  _ = d₀.1 * d.1⁻¹ := by group
              rw [this]; exact D.mul_mem d₀.2 (D.inv_mem d.2)
            have huDP : u ∈ DP := by
              have := (hD_conj (t₀⁻¹ * u * t₀)).mp huD
              simpa [mul_assoc] using this
            ⟨u, ⟨huC, huDP⟩⟩
          invFun := fun u =>
            let c : C := ⟨c₀.1 * u.1, C.mul_mem c₀.2 u.2.1⟩
            let d : D := ⟨(t₀⁻¹ * u.1⁻¹ * t₀) * d₀.1, by
              refine D.mul_mem ?_ d₀.2
              exact (hD_conj _).mpr (by simpa [mul_assoc] using DP.inv_mem u.2.2)⟩
            ⟨(c, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [μ, c, d]; group⟩⟩
          left_inv := fun ⟨⟨c, d⟩, hcd⟩ => by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; dsimp only; group
            · apply Subtype.ext
              have heq : c.1 * t₀ * d.1 = c₀.1 * t₀ * d₀.1 := (Finset.mem_filter.mp hcd).2
              dsimp only
              calc t₀⁻¹ * (c₀.1⁻¹ * c.1)⁻¹ * t₀ * d₀.1
                  = t₀⁻¹ * c.1⁻¹ * (c₀.1 * t₀ * d₀.1) := by group
                _ = t₀⁻¹ * c.1⁻¹ * (c.1 * t₀ * d.1) := by rw [← heq]
                _ = d.1 := by group
          right_inv := fun u => by apply Subtype.ext; dsimp only; group }
    rw [Finset.sum_congr rfl hfib_each, Finset.sum_const, smul_eq_mul] at hpart
    rw [Finset.card_univ, Fintype.card_prod] at hpart
    exact hpart.symm
  -- Residue degree tower & index ratio: `|D| * |C ⊓ IP| = f(p/q) * |C ⊓ DP| * |I|`
  let f₁ : ℕ := q.asIdeal.inertiaDeg' p.asIdeal
  let f₂ : ℕ := p.asIdeal.inertiaDeg' P
  let f₀ : ℕ := q.asIdeal.inertiaDeg' P
  have hf_tower : f₁ * f₂ = f₀ := by
    have : Finite (𝓞 K₀ ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
    have : Finite (𝓞 E ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P
    have : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne
    let : Field (𝓞 K₀ ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
    let : Field (𝓞 E ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
    have : p.asIdeal.LiesOver q.asIdeal := ⟨hp_comap.symm⟩
    have hf₁_eq : f₁ = Module.finrank (𝓞 K₀ ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal) :=
      Ideal.inertiaDeg'_algebraMap q.asIdeal p.asIdeal
    have hf₂_eq : f₂ = Module.finrank (𝓞 E ⧸ p.asIdeal) (𝓞 L ⧸ P) :=
      Ideal.inertiaDeg'_algebraMap p.asIdeal P
    have hf₀_eq : f₀ = Module.finrank (𝓞 K₀ ⧸ q.asIdeal) (𝓞 L ⧸ P) :=
      Ideal.inertiaDeg'_algebraMap q.asIdeal P
    have : IsScalarTower (𝓞 K₀ ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal) (𝓞 L ⧸ P) := by
      refine IsScalarTower.of_algebraMap_eq fun x => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk P (algebraMap (𝓞 K₀) (𝓞 L) r) =
        Ideal.Quotient.mk P (algebraMap (𝓞 E) (𝓞 L) (algebraMap (𝓞 K₀) (𝓞 E) r))
      congr 1; apply Subtype.ext
      change algebraMap K₀ L r.1 = algebraMap E L (algebraMap K₀ E r.1)
      rw [IsScalarTower.algebraMap_apply K₀ E L]
    rw [hf₁_eq, hf₂_eq, hf₀_eq]
    exact Module.finrank_mul_finrank (𝓞 K₀ ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal) (𝓞 L ⧸ P)
  have hDP_card : Fintype.card D = Fintype.card I * f₀ := by
    have h1 := (stabilizer_quot_abelian_and_card K₀ L q P hP_comap_q).2.2
    have heD : Fintype.card D = Fintype.card DP := Fintype.card_congr
      { toFun := fun d => ⟨t₀ * d.1 * t₀⁻¹, (hD_conj d.1).mp d.2⟩
        invFun := fun d => ⟨t₀⁻¹ * d.1 * t₀, (hD_conj _).mpr (by rw [show t₀ * (t₀⁻¹ * d.1 * t₀) * t₀⁻¹ = d.1 by group]; exact d.2)⟩
        left_inv := fun _ => by apply Subtype.ext; dsimp only; group
        right_inv := fun _ => by apply Subtype.ext; dsimp only; group }
    have heI : Fintype.card I = Fintype.card IP := Fintype.card_congr
      { toFun := fun h => ⟨t₀ * h.1 * t₀⁻¹, (hI_conj h.1).mp h.2⟩
        invFun := fun h => ⟨t₀⁻¹ * h.1 * t₀, (hI_conj _).mpr (by rw [show t₀ * (t₀⁻¹ * h.1 * t₀) * t₀⁻¹ = h.1 by group]; exact h.2)⟩
        left_inv := fun _ => by apply Subtype.ext; dsimp only; group
        right_inv := fun _ => by apply Subtype.ext; dsimp only; group }
    rw [heD, heI]; exact h1
  have hCDP_card : Fintype.card (C ⊓ DP : Subgroup G) =
      Fintype.card (C ⊓ IP : Subgroup G) * f₂ := by
    have h1 := (stabilizer_quot_abelian_and_card E L p P hP_comap_p).2.2
    have heD : Fintype.card (C ⊓ DP : Subgroup G) = Fintype.card (MulAction.stabilizer (L ≃ₐ[E] L) P) :=
      Fintype.card_congr
        { toFun := fun x => ⟨eC ⟨x.1, x.2.1⟩, by
            change (eC ⟨x.1, x.2.1⟩) • P = P
            rw [hc_ideal_eq]; exact x.2.2⟩
          invFun := fun σ => ⟨(eC.symm σ.1).1, (eC.symm σ.1).2, by
            change (eC.symm σ.1).1 • P = P
            rw [← hc_ideal_eq, MulEquiv.apply_symm_apply]; exact σ.2⟩
          left_inv := fun x => by apply Subtype.ext; simp
          right_inv := fun σ => by apply Subtype.ext; simp }
    have heI : Fintype.card (C ⊓ IP : Subgroup G) = Fintype.card (inertiaSubgroup E L P) :=
      Fintype.card_congr
        { toFun := fun x => ⟨eC ⟨x.1, x.2.1⟩, fun y => by
            rw [hc_smul_eq]; exact x.2.2 y⟩
          invFun := fun τ => ⟨(eC.symm τ.1).1, (eC.symm τ.1).2, fun y => by
            rw [← hc_smul_eq, MulEquiv.apply_symm_apply]; exact τ.2 y⟩
          left_inv := fun x => by apply Subtype.ext; simp
          right_inv := fun τ => by apply Subtype.ext; simp }
    rw [heD, heI]; exact h1
  -- Evaluate `∑ h : IP, if φP^m * h ∈ C then χ ... else 0`
  have hsum_IP :
      (∑ h : IP, if hm_mem : φP ^ m * h.1 ∈ C then χ ⟨φP ^ m * h.1, hm_mem⟩ else 0) =
        if f₁ ∣ m then (Fintype.card (C ⊓ IP : Subgroup G) : ℂ) * a p ^ (m / f₁) else 0 := by
    by_cases hdvd : f₁ ∣ m
    · rw [if_pos hdvd]
      obtain ⟨r, hr⟩ := hdvd
      have hf₁_pos : 0 < f₁ := by
        have : p.asIdeal.LiesOver q.asIdeal := ⟨hp_comap.symm⟩
        dsimp only [f₁]; rw [Ideal.inertiaDeg'_eq_inertiaDeg]
        exact p.asIdeal.inertiaDeg_pos (𝓞 K₀)
      have hr_pos : 1 ≤ r := by
        by_contra hr0; push Not at hr0
        have : r = 0 := by omega
        rw [this, mul_zero] at hr; omega
      have hdiv_eq : m / f₁ = r := by rw [hr, Nat.mul_div_cancel_left r hf₁_pos]
      rw [hdiv_eq]
      obtain ⟨ψ, hψ⟩ := exists_frobenius_at_prime E L p P hP_comap_p
      let ψC : C := eC.symm ψ
      have hφP_pow_frob : ∀ k : ℕ, isFrobeniusAt (φP ^ k) P ((Ideal.absNorm q.asIdeal) ^ k) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          have h1 := hφP_frob (x ^ (Ideal.absNorm q.asIdeal) ^ k)
          have h2 := ih x
          have hφP_stab : φP • P = P := isFrobeniusAt_stabilizes φP P (Ideal.absNorm q.asIdeal)
            (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)) hφP_frob
          have h3 := Ideal.smul_mem_pointwise_smul φP _ P h2
          rw [hφP_stab, smul_sub] at h3
          have heq : φP ^ (k + 1) • x - x ^ Ideal.absNorm q.asIdeal ^ (k + 1) =
              (φP • (φP ^ k • x) - φP • (x ^ Ideal.absNorm q.asIdeal ^ k)) +
              (φP • (x ^ Ideal.absNorm q.asIdeal ^ k) -
                (x ^ Ideal.absNorm q.asIdeal ^ k) ^ Ideal.absNorm q.asIdeal) := by
            rw [pow_succ', mul_smul, ← pow_mul, ← pow_succ]; ring
          rw [heq]; exact P.add_mem h3 h1
      have hψ_frob_G : isFrobeniusAt ψC.1 P ((Ideal.absNorm q.asIdeal) ^ f₁) := by
        intro x
        rw [← absNorm_eq_pow_inertiaDeg q p hp_comap, ← hc_smul_eq ψC x, MulEquiv.apply_symm_apply]
        exact hψ x
      have hdiff_IP : (φP ^ f₁)⁻¹ * ψC.1 ∈ IP := by
        intro x
        have h1 := hψ_frob_G x
        have h2 := hφP_pow_frob f₁ x
        have hsub : ψC.1 • x - (φP ^ f₁) • x ∈ P := by
          have : ψC.1 • x - (φP ^ f₁) • x =
              (ψC.1 • x - x ^ Ideal.absNorm q.asIdeal ^ f₁) -
              ((φP ^ f₁) • x - x ^ Ideal.absNorm q.asIdeal ^ f₁) := by ring
          rw [this]; exact P.sub_mem h1 h2
        have hstab : (φP ^ f₁) • P = P := DP.pow_mem (isFrobeniusAt_stabilizes φP P (Ideal.absNorm q.asIdeal)
          (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)) hφP_frob) f₁
        have hinv_stab : (φP ^ f₁)⁻¹ • P = P := by
          have := congrArg (fun J => (φP ^ f₁)⁻¹ • J) hstab
          simpa [inv_smul_smul] using this.symm
        have h3 := Ideal.smul_mem_pointwise_smul (φP ^ f₁)⁻¹ _ P hsub
        rw [hinv_stab, smul_sub, inv_smul_smul, ← mul_smul] at h3
        exact h3
      have hφP_D : φP ∈ DP := isFrobeniusAt_stabilizes φP P (Ideal.absNorm q.asIdeal)
        (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)) hφP_frob
      obtain ⟨_, hDP_norm, _⟩ := stabilizer_quot_abelian_and_card K₀ L q P hP_comap_q
      have hψr_in : (φP ^ m)⁻¹ * (ψC.1 ^ r) ∈ IP := by
        rw [hr, pow_mul]
        have hpow_step : ∀ k : ℕ, ((φP ^ f₁) ^ k)⁻¹ * (ψC.1 ^ k) ∈ IP := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have h1 := hDP_norm ((φP ^ f₁)⁻¹) _ (DP.inv_mem (DP.pow_mem hφP_D f₁)) ih
            have h2 := IP.mul_mem h1 hdiff_IP
            have h3 : (φP ^ f₁)⁻¹ * (((φP ^ f₁) ^ k)⁻¹ * ψC.1 ^ k) * (φP ^ f₁)⁻¹⁻¹ *
                ((φP ^ f₁)⁻¹ * ψC.1) = ((φP ^ f₁) ^ (k + 1))⁻¹ * ψC.1 ^ (k + 1) := by
              rw [inv_inv, pow_succ, pow_succ]; group
            rwa [h3] at h2
        exact hpow_step r
      have hbij : (∑ h : IP, if hm_mem : φP ^ m * h.1 ∈ C then χ ⟨φP ^ m * h.1, hm_mem⟩ else 0) =
          ∑ u : (C ⊓ IP : Subgroup G), χ (ψC ^ r * ⟨u.1, u.2.1⟩) := by
        have hfilt : (∑ h : IP, if hm_mem : φP ^ m * h.1 ∈ C then χ ⟨φP ^ m * h.1, hm_mem⟩ else 0) =
            ∑ h ∈ Finset.univ.filter (fun h : IP => φP ^ m * h.1 ∈ C),
              if hm_mem : φP ^ m * h.1 ∈ C then χ ⟨φP ^ m * h.1, hm_mem⟩ else 0 := by
          symm
          refine Finset.sum_filter_of_ne fun h _ hne => ?_
          by_contra hnc; exact hne (dif_neg hnc)
        rw [hfilt]
        refine Finset.sum_bij
          (fun h hh =>
            let hC : φP ^ m * h.1 ∈ C := (Finset.mem_filter.mp hh).2
            ⟨(ψC.1 ^ r)⁻¹ * (φP ^ m * h.1),
              C.mul_mem (C.inv_mem (C.pow_mem ψC.2 r)) hC,
              by
                have h1 := IP.mul_mem (IP.inv_mem hψr_in) h.2
                have h2 : ((φP ^ m)⁻¹ * ψC.1 ^ r)⁻¹ * h.1 = (ψC.1 ^ r)⁻¹ * (φP ^ m * h.1) := by group
                rwa [h2] at h1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro h₁ _ h₂ _ heq
          apply Subtype.ext
          have h1 : (ψC.1 ^ r)⁻¹ * (φP ^ m * h₁.1) = (ψC.1 ^ r)⁻¹ * (φP ^ m * h₂.1) :=
            congrArg Subtype.val heq
          exact mul_left_cancel (a := φP ^ m) (mul_left_cancel (a := (ψC.1 ^ r)⁻¹) h1)
        · intro u _
          let h : IP := ⟨(φP ^ m)⁻¹ * (ψC.1 ^ r) * u.1, IP.mul_mem hψr_in u.2.2⟩
          have hhC : φP ^ m * h.1 ∈ C := by
            have heq : φP ^ m * h.1 = ψC.1 ^ r * u.1 := by dsimp only [h]; group
            rw [heq]; exact C.mul_mem (C.pow_mem ψC.2 r) u.2.1
          refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhC⟩, ?_⟩
          apply Subtype.ext; dsimp only [h]; group
        · intro h hh
          have hC : φP ^ m * h.1 ∈ C := (Finset.mem_filter.mp hh).2
          rw [dif_pos hC]
          congr 1; apply Subtype.ext
          change φP ^ m * h.1 = (ψC ^ r * ⟨(ψC.1 ^ r)⁻¹ * (φP ^ m * h.1), _⟩ : C).1
          rw [Subgroup.coe_mul, Subgroup.coe_pow]; group
      rw [hbij]
      have hfactor : ∑ u : (C ⊓ IP : Subgroup G), χ (ψC ^ r * ⟨u.1, u.2.1⟩) =
          χ ψC ^ r * ∑ u : (C ⊓ IP : Subgroup G), χ ⟨u.1, u.2.1⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by rw [map_mul, map_pow]
      rw [hfactor]
      let χI : (C ⊓ IP : Subgroup G) →* ℂ :=
        χ.comp { toFun := fun u => ⟨u.1, u.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hsum_I_val : ∑ u : (C ⊓ IP : Subgroup G), χ ⟨u.1, u.2.1⟩ =
          if χI = 1 then (Fintype.card (C ⊓ IP : Subgroup G) : ℂ) else 0 :=
        char_sum_subgroup χI
      rw [hsum_I_val]
      have ha_p := ha_spec p P hP_prime hP_comap_p ψ hψ
      by_cases hχI : χI = 1
      · rw [if_pos hχI]
        have htriv : ∀ τ : L ≃ₐ[E] L, isInInertia τ P → χ (eC.symm τ) = 1 := by
          intro τ hτ
          have hu : (eC.symm τ).1 ∈ (C ⊓ IP : Subgroup G) :=
            ⟨(eC.symm τ).2, fun y => by rw [← hc_smul_eq, MulEquiv.apply_symm_apply]; exact hτ y⟩
          have := congrArg (fun f : (C ⊓ IP : Subgroup G) →* ℂ => f ⟨(eC.symm τ).1, hu⟩) hχI
          simpa [χI] using this
        rw [ha_p.1 htriv, mul_comm]
      · rw [if_neg hχI, mul_zero]
        have hntriv : ∃ τ : L ≃ₐ[E] L, isInInertia τ P ∧ χ (eC.symm τ) ≠ 1 := by
          have hex : ∃ u : (C ⊓ IP : Subgroup G), χI u ≠ 1 := by
            by_contra hall; push Not at hall
            apply hχI; ext u; exact hall u
          obtain ⟨u, hu⟩ := hex
          refine ⟨eC ⟨u.1, u.2.1⟩, fun y => ?_, ?_⟩
          · rw [hc_smul_eq]; exact u.2.2 y
          · simpa [χI] using hu
        rw [ha_p.2 hntriv, zero_pow (by omega : r ≠ 0), mul_zero]
    · rw [if_neg hdvd]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [dif_neg]
      intro hm_mem
      apply hdvd
      have : Finite (𝓞 K₀ ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
      have : Finite (𝓞 E ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
      let : Fintype (𝓞 K₀ ⧸ q.asIdeal) := Fintype.ofFinite _
      let : Fintype (𝓞 E ⧸ p.asIdeal) := Fintype.ofFinite _
      let : Field (𝓞 K₀ ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
      let : Field (𝓞 E ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      have : p.asIdeal.LiesOver q.asIdeal := ⟨hp_comap.symm⟩
      have hf₁_eq : f₁ = Module.finrank (𝓞 K₀ ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal) :=
        Ideal.inertiaDeg'_algebraMap q.asIdeal p.asIdeal
      let frobE := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K₀ ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal)
      have hordE : orderOf frobE = f₁ := by
        rw [hf₁_eq]
        exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (𝓞 K₀ ⧸ q.asIdeal) (𝓞 E ⧸ p.asIdeal)
      rw [← hordE]
      refine orderOf_dvd_of_pow_eq_one ?_
      ext y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hφP_pow_frob : ∀ k : ℕ, isFrobeniusAt (φP ^ k) P ((Ideal.absNorm q.asIdeal) ^ k) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          have h1 := hφP_frob (x ^ (Ideal.absNorm q.asIdeal) ^ k)
          have h2 := ih x
          have hφP_stab : φP • P = P := isFrobeniusAt_stabilizes φP P (Ideal.absNorm q.asIdeal)
            (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)) hφP_frob
          have h3 := Ideal.smul_mem_pointwise_smul φP _ P h2
          rw [hφP_stab, smul_sub] at h3
          have heq : φP ^ (k + 1) • x - x ^ Ideal.absNorm q.asIdeal ^ (k + 1) =
              (φP • (φP ^ k • x) - φP • (x ^ Ideal.absNorm q.asIdeal ^ k)) +
              (φP • (x ^ Ideal.absNorm q.asIdeal ^ k) -
                (x ^ Ideal.absNorm q.asIdeal ^ k) ^ Ideal.absNorm q.asIdeal) := by
            rw [pow_succ', mul_smul, ← pow_mul, ← pow_succ]; ring
          rw [heq]; exact P.add_mem h3 h1
      let x : 𝓞 L := algebraMap (𝓞 E) (𝓞 L) r
      have hfix : (φP ^ m * h.1) • x = x := Subtype.ext ((heC_mem (φP ^ m * h.1)).mp hm_mem r.1)
      have hpow_mem : (φP ^ m * h.1) • x - x ^ (Ideal.absNorm q.asIdeal) ^ m ∈ P := by
        have h1 := h.2 x
        have hφP_stab : (φP ^ m) • P = P := DP.pow_mem (isFrobeniusAt_stabilizes φP P (Ideal.absNorm q.asIdeal)
          (lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)) hφP_frob) m
        have h2 := Ideal.smul_mem_pointwise_smul (φP ^ m) _ P h1
        rw [hφP_stab, smul_sub, ← mul_smul] at h2
        have h3 := hφP_pow_frob m x
        have heq : (φP ^ m * h.1) • x - x ^ Ideal.absNorm q.asIdeal ^ m =
            ((φP ^ m * h.1) • x - φP ^ m • x) + (φP ^ m • x - x ^ Ideal.absNorm q.asIdeal ^ m) := by ring
        rw [heq]; exact P.add_mem h2 h3
      rw [hfix] at hpow_mem
      have hmem_p : r - r ^ (Ideal.absNorm q.asIdeal) ^ m ∈ p.asIdeal := by
        rw [← hP_comap_p, Ideal.mem_comap, map_sub, map_pow]
        exact hpow_mem
      change (frobE ^ m) (Ideal.Quotient.mk p.asIdeal r) = Ideal.Quotient.mk p.asIdeal r
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      have hcard_q : Fintype.card (𝓞 K₀ ⧸ q.asIdeal) = Ideal.absNorm q.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [hcard_q]
      dsimp only
      symm
      rw [← sub_eq_zero, ← RingHom.map_pow (Ideal.Quotient.mk p.asIdeal), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hmem_p
  rw [hsum_IP]
  by_cases hdvd : f₁ ∣ m
  · rw [if_pos hdvd, if_pos hdvd]
    have hI_ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hC_ne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hf₂_pos : 0 < f₂ := by
      dsimp only [f₂]; rw [Ideal.inertiaDeg'_eq_inertiaDeg]
      exact P.inertiaDeg_pos (𝓞 E)
    have hcard_rel : ((Finset.univ.filter (fun t : G => π t = p)).card : ℂ) *
          (Fintype.card (C ⊓ IP : Subgroup G) : ℂ) =
        (Fintype.card I : ℂ) * (Fintype.card C : ℂ) * (f₁ : ℂ) := by
      have hnat : (Finset.univ.filter (fun t : G => π t = p)).card *
            Fintype.card (C ⊓ IP : Subgroup G) * f₂ =
          Fintype.card I * Fintype.card C * f₁ * f₂ := by
        calc (Finset.univ.filter (fun t : G => π t = p)).card * Fintype.card (C ⊓ IP : Subgroup G) * f₂
            = (Finset.univ.filter (fun t : G => π t = p)).card *
                (Fintype.card (C ⊓ IP : Subgroup G) * f₂) := by ring
          _ = (Finset.univ.filter (fun t : G => π t = p)).card *
                Fintype.card (C ⊓ DP : Subgroup G) := by rw [← hCDP_card]
          _ = Fintype.card C * Fintype.card D := hfib_card
          _ = Fintype.card C * (Fintype.card I * f₀) := by rw [hDP_card]
          _ = Fintype.card C * (Fintype.card I * (f₁ * f₂)) := by rw [← hf_tower]
          _ = Fintype.card I * Fintype.card C * f₁ * f₂ := by ring
      have hnat' : (Finset.univ.filter (fun t : G => π t = p)).card *
            Fintype.card (C ⊓ IP : Subgroup G) =
          Fintype.card I * Fintype.card C * f₁ := Nat.eq_of_mul_eq_mul_right hf₂_pos hnat
      exact_mod_cast hnat'
    calc (Fintype.card I : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ *
          ((Finset.univ.filter (fun t : G => π t = p)).card *
            ((Fintype.card (C ⊓ IP : Subgroup G) : ℂ) * a p ^ (m / f₁)))
        = (Fintype.card I : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ *
            (((Finset.univ.filter (fun t : G => π t = p)).card : ℂ) *
              (Fintype.card (C ⊓ IP : Subgroup G) : ℂ)) * a p ^ (m / f₁) := by ring
      _ = (Fintype.card I : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ *
            ((Fintype.card I : ℂ) * (Fintype.card C : ℂ) * (f₁ : ℂ)) * a p ^ (m / f₁) := by
          rw [hcard_rel]
      _ = (f₁ : ℂ) * a p ^ (m / f₁) := by field_simp [hI_ne, hC_ne]
  · rw [if_neg hdvd, if_neg hdvd, mul_zero, mul_zero]

-- ### Part 5: Local-to-Global Aramata Dedekind Zeta Factorization

private lemma local_log_series_sum_eq (K₀ E : Type) [Field K₀] [Field E]
    [NumberField K₀] [NumberField E] [Algebra K₀ E] [FiniteDimensional K₀ E]
    (q : HeightOneSpectrum (𝓞 K₀)) (a : HeightOneSpectrum (𝓞 E) → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun k : ℕ =>
        (∑ p ∈ primeFiberFinset K₀ E q,
          if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
            (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
              a p ^ ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
          else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ)))
      (∑ p ∈ primeFiberFinset K₀ E q,
        Complex.log (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
  have hterm_sum : ∀ k : ℕ,
      (∑ p ∈ primeFiberFinset K₀ E q,
        if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
          (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
            a p ^ ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
        else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ)) =
      ∑ p ∈ primeFiberFinset K₀ E q,
        (if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
          (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
            a p ^ ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
        else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ)) :=
    fun k => Finset.sum_mul _ _ _
  simp_rw [hterm_sum]
  refine hasSum_sum fun p hp => ?_
  have hp_comap : p.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 E)) = q.asIdeal :=
    (mem_primeFiberFinset K₀ E q p).mp hp
  have : p.asIdeal.LiesOver q.asIdeal := ⟨hp_comap.symm⟩
  let f₁ : ℕ := q.asIdeal.inertiaDeg' p.asIdeal
  have hf₁_pos : 0 < f₁ := by
    dsimp only [f₁]; rw [Ideal.inertiaDeg'_eq_inertiaDeg]
    exact p.asIdeal.inertiaDeg_pos (𝓞 K₀)
  have hN_eq : Ideal.absNorm p.asIdeal = (Ideal.absNorm q.asIdeal) ^ f₁ :=
    absNorm_eq_pow_inertiaDeg q p hp_comap
  set z : ℂ := a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)
  have hz_lt1 : ‖z‖ < 1 := by
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
    have hNpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
    have hcpow : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) := by
      rw [show (Ideal.absNorm p.asIdeal : ℂ) = ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
    have h1 : ‖z‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) := by
      dsimp only [z]; rw [norm_mul, hcpow]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _) (ha p)
    have h2 : (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) < 1 := by
      calc (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
          ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    linarith
  have hlog := hasSum_log_one_sub_inv hz_lt1
  let ι : ℕ → ℕ := fun r => f₁ * (r + 1) - 1
  have hι_inj : Function.Injective ι := by
    intro r₁ r₂ heq
    dsimp only [ι] at heq
    have hp1 : 1 ≤ f₁ * (r₁ + 1) := Nat.mul_pos hf₁_pos (Nat.succ_pos _)
    have hp2 : 1 ≤ f₁ * (r₂ + 1) := Nat.mul_pos hf₁_pos (Nat.succ_pos _)
    have h1 : f₁ * (r₁ + 1) = f₁ * (r₂ + 1) := by omega
    have h2 := Nat.eq_of_mul_eq_mul_left hf₁_pos h1
    omega
  have hsupp : ∀ k : ℕ, k ∉ Set.range ι →
      (if f₁ ∣ (k + 1) then (f₁ : ℂ) * a p ^ ((k + 1) / f₁) else 0) *
        ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ)) = 0 := by
    intro k hk
    have hnd : ¬ f₁ ∣ (k + 1) := by
      intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 1 ≤ m := by
        by_contra hm0; push Not at hm0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      apply hk
      refine ⟨m - 1, ?_⟩
      dsimp only [ι]
      rw [Nat.sub_add_cancel hm_pos, ← hm, Nat.add_sub_cancel]
    simp [hnd]
  change HasSum (fun k : ℕ =>
      (if f₁ ∣ (k + 1) then (f₁ : ℂ) * a p ^ ((k + 1) / f₁) else 0) *
        ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ)))
    (Complex.log (1 - z)⁻¹)
  rw [← hι_inj.hasSum_iff hsupp]
  refine hlog.congr_fun fun r => ?_
  have hge1 : 1 ≤ f₁ * (r + 1) := Nat.mul_pos hf₁_pos (Nat.succ_pos _)
  have hadd1 : ι r + 1 = f₁ * (r + 1) := Nat.sub_add_cancel hge1
  have hdvd : f₁ ∣ ι r + 1 := ⟨r + 1, hadd1⟩
  have hdiv : (ι r + 1) / f₁ = r + 1 := by rw [hadd1, Nat.mul_div_cancel_left _ hf₁_pos]
  dsimp only [Function.comp_def]
  rw [if_pos hdvd, hdiv, hadd1]
  have hf₁_ne : (f₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf₁_pos.ne'
  have hNq_pos : (0 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two K₀ q)
  have hcpow_eq : ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ (r + 1) =
      (Ideal.absNorm q.asIdeal : ℂ) ^ (-((f₁ * (r + 1) : ℕ) : ℂ) * s) := by
    rw [hN_eq, Nat.cast_pow]
    have h1 : ((Ideal.absNorm q.asIdeal : ℂ) ^ f₁) ^ (-s) =
        (Ideal.absNorm q.asIdeal : ℂ) ^ (-(f₁ : ℂ) * s) := by
      have hcast : ((Ideal.absNorm q.asIdeal : ℂ) ^ f₁) =
          (((Ideal.absNorm q.asIdeal : ℝ) ^ (f₁ : ℝ) : ℝ) : ℂ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      rw [hcast, ← Complex.cpow_mul_ofReal_nonneg hNq_pos.le]
      push_cast; ring_nf
    rw [h1, ← Complex.cpow_nat_mul]
    congr 1; push_cast; ring
  dsimp only [z]
  rw [mul_pow, hcpow_eq, Nat.cast_mul]
  field_simp [hf₁_ne]

private noncomputable def primeDown (K₀ E : Type) [Field K₀] [Field E]
    [NumberField K₀] [NumberField E] [Algebra K₀ E]
    (p : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 K₀) :=
  let qI : Ideal (𝓞 K₀) := p.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 E))
  have hq_prime : qI.IsPrime := Ideal.IsPrime.comap _
  have hq_ne : qI ≠ ⊥ := by
    intro h0
    have hmem : (Ideal.absNorm p.asIdeal : 𝓞 K₀) ∈ qI := by
      rw [Ideal.mem_comap]
      have : algebraMap (𝓞 K₀) (𝓞 E) (Ideal.absNorm p.asIdeal : 𝓞 K₀) =
          (Ideal.absNorm p.asIdeal : 𝓞 E) := by simp
      rw [this]
      exact Ideal.absNorm_mem p.asIdeal
    rw [h0, Ideal.mem_bot] at hmem
    have hne : (Ideal.absNorm p.asIdeal : ℕ) ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff).not.mpr p.ne_bot
    have hK0 : (Ideal.absNorm p.asIdeal : K₀) = 0 := congrArg Subtype.val hmem
    exact hne (Nat.cast_eq_zero.mp hK0)
  ⟨qI, hq_prime, hq_ne⟩

private lemma summable_fiber_tsum {α β : Type} (f : α → ℂ) (π : α → β) (hf : Summable f) :
    Summable (fun b : β => ∑' a : {a : α // π a = b}, f a.1) := by
  have hnorm : Summable (fun a : α => ‖f a‖) := hf.norm
  have h1 : ∀ b : β, ∑' a : {a : α // π a = b}, ‖f a.1‖ =
      ∑' a : α, Set.indicator {a : α | π a = b} (fun a => ‖f a‖) a := fun b =>
    tsum_subtype {a : α | π a = b} (fun a => ‖f a‖)
  have hfib_le : ∀ s : Finset β, ∑ b ∈ s, ∑' a : {a : α // π a = b}, ‖f a.1‖ ≤ ∑' a : α, ‖f a‖ := by
    intro s
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun b _ => hnorm.indicator {a : α | π a = b})]
    refine Summable.tsum_le_tsum (fun a => ?_)
      (summable_sum fun b _ => hnorm.indicator {a : α | π a = b}) hnorm
    by_cases ha : π a ∈ s
    · rw [Finset.sum_eq_single (π a)
        (fun b _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
        (fun h => absurd ha h), Set.indicator_of_mem (show a ∈ {a_1 : α | π a_1 = π a} from rfl)]
    · have hzero : ∀ i ∈ s, {x : α | π x = i}.indicator (fun a => ‖f a‖) a = 0 :=
        fun i hi => Set.indicator_of_notMem (s := {x : α | π x = i}) (a := a)
          (fun (heq : π a = i) => ha (heq ▸ hi)) _
      rw [Finset.sum_eq_zero hzero]
      exact norm_nonneg _
  have hnorm_b : Summable (fun b : β => ∑' a : {a : α // π a = b}, ‖f a.1‖) :=
    summable_of_sum_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hfib_le
  exact Summable.of_norm_bounded hnorm_b fun b =>
    norm_tsum_le_tsum_norm (hnorm.subtype _)

private lemma summable_and_tsum_primeFiber_log (K₀ E : Type) [Field K₀] [Field E]
    [NumberField K₀] [NumberField E] [Algebra K₀ E] [FiniteDimensional K₀ E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun q : HeightOneSpectrum (𝓞 K₀) =>
      ∑ p ∈ primeFiberFinset K₀ E q, Complex.log (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) ∧
    (∑' q : HeightOneSpectrum (𝓞 K₀),
      ∑ p ∈ primeFiberFinset K₀ E q, Complex.log (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ =
    ∑' p : HeightOneSpectrum (𝓞 E), Complex.log (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
  let g : HeightOneSpectrum (𝓞 E) → ℂ := fun p =>
    Complex.log (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹
  have hsum : Summable g := (summable_log_euler_of_norm_le_one E a ha s hs).1
  have hfib_eq : ∀ q : HeightOneSpectrum (𝓞 K₀),
      ∑ p ∈ primeFiberFinset K₀ E q, g p = ∑' p : {p : HeightOneSpectrum (𝓞 E) // primeDown K₀ E p = q}, g p.1 := by
    intro q
    let e : {p : HeightOneSpectrum (𝓞 E) // primeDown K₀ E p = q} ≃ primeFiberFinset K₀ E q :=
      { toFun := fun ⟨p, hp⟩ => ⟨p, (mem_primeFiberFinset K₀ E q p).mpr (congrArg HeightOneSpectrum.asIdeal hp)⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, HeightOneSpectrum.ext ((mem_primeFiberFinset K₀ E q p).mp hp)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : ∑' p : {p : HeightOneSpectrum (𝓞 E) // primeDown K₀ E p = q}, g p.1 =
        ∑' p : primeFiberFinset K₀ E q, g p.1 := e.tsum_eq (fun p : primeFiberFinset K₀ E q => g p.1)
    rw [h1, tsum_fintype, ← Finset.sum_attach (primeFiberFinset K₀ E q)]
    rfl
  constructor
  · exact (summable_fiber_tsum g (primeDown K₀ E) hsum).congr fun q => (hfib_eq q).symm
  · change ∑' q : HeightOneSpectrum (𝓞 K₀), ∑ p ∈ primeFiberFinset K₀ E q, g p = ∑' p, g p
    rw [tsum_eq_tsum_fiber g (primeDown K₀ E) hsum]
    exact tsum_congr hfib_eq

private noncomputable def fixedFieldSubgroupEquiv {K₀ L : Type} [Field K₀] [Field L]
    [Algebra K₀ L] [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (C : Subgroup (L ≃ₐ[K₀] L)) :
    C ≃* (L ≃ₐ[IntermediateField.fixedField C] L) :=
  let E := IntermediateField.fixedField C
  let f : C →* (L ≃ₐ[E] L) :=
    { toFun := fun c =>
        { toFun := c.1
          invFun := c.1.symm
          left_inv := c.1.left_inv
          right_inv := c.1.right_inv
          map_mul' := c.1.map_mul'
          map_add' := c.1.map_add'
          commutes' := fun x => x.2 c }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  MulEquiv.ofBijective f
    ⟨fun a b h => Subtype.ext (AlgEquiv.ext fun x => congrArg (fun e : L ≃ₐ[E] L => e x) h),
     fun σ => by
       let σ0 : L ≃ₐ[K₀] L := σ.restrictScalars K₀
       have hmem : σ0 ∈ C := by
         rw [← IntermediateField.fixingSubgroup_fixedField C]
         intro ⟨x, hx⟩
         exact σ.commutes ⟨x, hx⟩
       exact ⟨⟨σ0, hmem⟩, by ext x; rfl⟩⟩

private lemma numberFieldOfIntermediate {K₀ L : Type} [Field K₀] [Field L]
    [NumberField L] [Algebra K₀ L] (E : IntermediateField K₀ L) : NumberField E :=
  { to_charZero := inferInstance
    to_finiteDimensional := Module.Finite.of_injective
      (IsScalarTower.toAlgHom ℚ E L).toLinearMap (algebraMap E L).injective }

private lemma aramata_local_log_eq (K₀ L : Type) [Field K₀] [Field L]
    [NumberField K₀] [NumberField L] [Algebra K₀ L] [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (cycGen : ∀ C : Subgroup (L ≃ₐ[K₀] L), (∃ g : C, ∀ x : C, x ∈ Subgroup.zpowers g) →
      {g : C // ∀ x : C, x ∈ Subgroup.zpowers g})
    (aOf : ∀ (C : Subgroup (L ≃ₐ[K₀] L)) (_ : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) (_ : k.val ≠ 0),
      HeightOneSpectrum (𝓞 (IntermediateField.fixedField C)) → ℂ)
    (ha_norm : ∀ C hC k hk p, ‖aOf C hC k hk p‖ ≤ 1)
    (ha_spec : ∀ C hC k hk (p : HeightOneSpectrum (𝓞 (IntermediateField.fixedField C))) (P : Ideal (𝓞 L)),
      P.IsPrime → P.comap (algebraMap (𝓞 (IntermediateField.fixedField C)) (𝓞 L)) = p.asIdeal →
      ∀ σ : L ≃ₐ[IntermediateField.fixedField C] L,
        have : NumberField (IntermediateField.fixedField C) := numberFieldOfIntermediate _
        isFrobeniusAt σ P (Ideal.absNorm p.asIdeal) →
          ((∀ τ : L ≃ₐ[IntermediateField.fixedField C] L, isInInertia τ P →
              cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                ((fixedFieldSubgroupEquiv C).symm τ) = 1) →
            aOf C hC k hk p = cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
              ((fixedFieldSubgroupEquiv C).symm σ)) ∧
          ((∃ τ : L ≃ₐ[IntermediateField.fixedField C] L, isInInertia τ P ∧
              cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                ((fixedFieldSubgroupEquiv C).symm τ) ≠ 1) →
            aOf C hC k hk p = 0))
    (q : HeightOneSpectrum (𝓞 K₀)) (s : ℂ) (hs : 1 < s.re) :
    let G := L ≃ₐ[K₀] L
    let cycSet : Finset (Subgroup G) :=
      Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
    (Fintype.card G : ℂ) *
        ∑ P ∈ primeFiberFinset K₀ L q, Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ =
      (Fintype.card G : ℂ) * Complex.log (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s))⁻¹ +
      ∑ C ∈ cycSet.attach,
        ∑ k ∈ (Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)).attach,
          ((aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
            (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k.1 : ℕ) : ℂ) *
            have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
            ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
              Complex.log (1 - aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 p *
                (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
  let G := L ≃ₐ[K₀] L
  let cycSet : Finset (Subgroup G) :=
    Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
  let mOf := fun (C : {C : Subgroup G // C ∈ cycSet}) (k : {k : Fin (Fintype.card C.1) // k.val ≠ 0}) =>
    aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1 (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k.1
  have : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨P₀, hP₀max, hP₀comap⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
      (fun x hx => by
        rw [RingHom.mem_ker] at hx
        have h1 : algebraMap K₀ L (x : K₀) = 0 := by
          change (algebraMap (𝓞 K₀) (𝓞 L) x : L) = 0; rw [hx]; rfl
        have hx0K : (x : K₀) = 0 := (algebraMap K₀ L).injective (by rw [map_zero]; exact h1)
        have hx0 : x = 0 := Subtype.ext hx0K
        rw [hx0]; exact q.asIdeal.zero_mem)
  have : P₀.IsPrime := hP₀max.isPrime
  obtain ⟨φ, hφ⟩ := exists_frobenius_at_prime K₀ L q P₀ hP₀comap
  let I := inertiaSubgroup K₀ L P₀
  have hterm_eq : ∀ k : ℕ,
      (Fintype.card G : ℂ) *
          ((∑ P ∈ primeFiberFinset K₀ L q,
            if q.asIdeal.inertiaDeg' P.asIdeal ∣ (k + 1) then
              (q.asIdeal.inertiaDeg' P.asIdeal : ℂ) *
                (1 : ℂ) ^ ((k + 1) / q.asIdeal.inertiaDeg' P.asIdeal)
            else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ))) =
      (Fintype.card G : ℂ) *
          (((Ideal.absNorm q.asIdeal : ℂ) ^ (-s)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) +
      ∑ C ∈ cycSet.attach,
        ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
          ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
            (have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
             (∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
              if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
                (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
                  aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2 p ^
                    ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
              else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ))) := by
    intro k
    let eBot : (⊥ : Subgroup G) ≃* (L ≃ₐ[L] L) :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (Subgroup.mem_bot.mp hx).symm
        right_inv := fun σ => by ext x; exact (AlgEquiv.commutes σ x).symm
        map_mul' := fun _ _ => by simp }
    have hmackey_L := mackey_local_log_identity K₀ L (⊥ : Subgroup G)
      (fun a b => by
        have ha : a = 1 := Subtype.ext (Subgroup.mem_bot.mp a.2)
        have hb : b = 1 := Subtype.ext (Subgroup.mem_bot.mp b.2)
        rw [ha, hb])
      1 q P₀ hP₀comap φ hφ L eBot
      (fun c x => by
        have hc : c.1 = 1 := Subgroup.mem_bot.mp c.2
        rw [hc]; rfl)
      (fun g => by
        rw [Subgroup.mem_bot]
        exact ⟨fun h x => by rw [h]; rfl, fun h => AlgEquiv.ext h⟩)
      (fun _ => 1)
      (fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun ⟨τ, _, hne⟩ => absurd rfl hne⟩)
      (k + 1) (Nat.succ_pos k)
    have hind_bot : ∀ x : G, indChar (⊥ : Subgroup G) 1 x =
        if x = 1 then (Fintype.card G : ℂ) else 0 := by
      intro x
      unfold indChar
      have hcard1C : ∀ inst : Fintype (⊥ : Subgroup G),
          ((@Fintype.card (⊥ : Subgroup G) inst : ℕ) : ℂ) = 1 := fun inst => by
        have hc : @Fintype.card (⊥ : Subgroup G) inst = 1 :=
          (@Fintype.card_eq_one_iff _ inst).mpr ⟨1, fun y => Subtype.ext (Subgroup.mem_bot.mp y.2)⟩
        rw [hc]; simp
      rw [hcard1C, inv_one, one_mul]
      have hiff : ∀ t : G, t * x * t⁻¹ ∈ (⊥ : Subgroup G) ↔ x = 1 := fun t => by
        rw [Subgroup.mem_bot]
        constructor
        · intro h
          have h1 : t * x = t := by
            calc t * x = (t * x * t⁻¹) * t := by group
              _ = 1 * t := by rw [h]
              _ = t := one_mul t
          exact mul_left_cancel (a := t) (by rw [h1, mul_one])
        · intro h; rw [h, mul_one, mul_inv_cancel]
      by_cases hx : x = 1
      · rw [if_pos hx]
        have h1 : ∀ t : G, (if h : t * x * t⁻¹ ∈ (⊥ : Subgroup G) then (1 : (⊥ : Subgroup G) →* ℂ) ⟨_, h⟩ else 0) = 1 :=
          fun t => by rw [dif_pos ((hiff t).mpr hx)]; rfl
        simp [hx]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun t _ => dif_neg (mt (hiff t).mp hx)
    simp_rw [hind_bot] at hmackey_L
    have hmackey_C : ∀ (C : {C : Subgroup G // C ∈ cycSet})
        (j : {j : Fin (Fintype.card C.1) // j.val ≠ 0}),
        (Fintype.card I : ℂ)⁻¹ * ∑ h : I,
          indChar C.1 (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
            (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 j.1) (φ ^ (k + 1) * h.1) =
        have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
        ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
          if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
            (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
              aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 j.2 p ^ ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
          else 0 := by
      intro C j
      let E := IntermediateField.fixedField C.1
      have : NumberField E := numberFieldOfIntermediate (IntermediateField.fixedField C.1)
      have hCab : ∀ c₁ c₂ : C.1, c₁ * c₂ = c₂ * c₁ := fun c₁ c₂ => by
        obtain ⟨m₁, rfl⟩ := (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 c₁
        obtain ⟨m₂, rfl⟩ := (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 c₂
        rw [← zpow_add, add_comm, zpow_add]
      exact mackey_local_log_identity K₀ L C.1 hCab
        (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
          (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 j.1)
        q P₀ hP₀comap φ hφ E (fixedFieldSubgroupEquiv C.1)
        (fun c x => rfl)
        (fun g => by
          constructor
          · intro hg x; exact x.2 ⟨g, hg⟩
          · intro hfix
            rw [← IntermediateField.fixingSubgroup_fixedField C.1]
            intro x; exact hfix x)
        (aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 j.2)
        (ha_spec C.1 (Finset.mem_filter.mp C.2).2 j.1 j.2)
        (k + 1) (Nat.succ_pos k)
    have havg : ∑ C ∈ cycSet.attach,
          ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
            ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
              ((Fintype.card I : ℂ)⁻¹ * ∑ h : I,
                indChar C.1 (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
                  (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 j.1) (φ ^ (k + 1) * h.1)) =
        (Fintype.card G : ℂ) *
          (((Fintype.card I : ℂ)⁻¹ * ∑ h : I,
              if φ ^ (k + 1) * h.1 = 1 then (Fintype.card G : ℂ) else 0) - 1) := by
      have hI_ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hsum_h := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl
        fun h _ => aramata_identity cycGen (φ ^ (k + 1) * h.1)
      have h1 := congrArg ((Fintype.card I : ℂ)⁻¹ * ·) hsum_h
      have hLHS_pull : (Fintype.card I : ℂ)⁻¹ *
            ∑ h : I, ∑ C ∈ cycSet.attach,
              ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0),
                ((aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
                  (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 j : ℕ) : ℂ) *
                indChar C.1 (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
                  (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 j) (φ ^ (k + 1) * h.1) =
          ∑ C ∈ cycSet.attach,
            ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
              ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
                ((Fintype.card I : ℂ)⁻¹ * ∑ h : I,
                  indChar C.1 (cyclicCharOfIdx (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
                    (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 j.1) (φ ^ (k + 1) * h.1)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [mOf]
        simp_rw [← Finset.mul_sum]
        ring
      have hRHS_pull : (Fintype.card I : ℂ)⁻¹ *
            ∑ h : I, (Fintype.card G : ℂ) *
              ((if φ ^ (k + 1) * h.1 = 1 then (Fintype.card G : ℂ) else 0) - 1) =
          (Fintype.card G : ℂ) *
            (((Fintype.card I : ℂ)⁻¹ * ∑ h : I,
                if φ ^ (k + 1) * h.1 = 1 then (Fintype.card G : ℂ) else 0) - 1) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        field_simp [hI_ne]
      rw [← hLHS_pull, ← hRHS_pull]
      exact h1
    rw [hmackey_L] at havg
    have havg' : ∑ C ∈ cycSet.attach,
          ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
            ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
              (have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
               ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
                if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
                  (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
                    aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2 p ^
                      ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
                else 0) =
        (Fintype.card G : ℂ) *
          ((∑ P ∈ primeFiberFinset K₀ L q,
            if q.asIdeal.inertiaDeg' P.asIdeal ∣ (k + 1) then
              (q.asIdeal.inertiaDeg' P.asIdeal : ℂ) *
                (1 : ℂ) ^ ((k + 1) / q.asIdeal.inertiaDeg' P.asIdeal)
            else 0) - 1) := by
      rw [← havg]
      refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hmackey_C C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩]
    have hpow_q : ((Ideal.absNorm q.asIdeal : ℂ) ^ (-s)) ^ (k + 1) =
        (Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow_q]
    set c := (Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ)
    have hmul := congrArg (· * c) havg'
    have hmulL : (∑ C ∈ cycSet.attach,
        ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
          ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
            (have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
             ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
              if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
                (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
                  aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2 p ^
                    ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
              else 0)) * c =
        ∑ C ∈ cycSet.attach,
          ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
            ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
              ((have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
                ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
                  if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
                    (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
                      aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2 p ^
                        ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
                  else 0) * c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmulL] at hmul
    linear_combination -hmul
  have hLHS_hs := (local_log_series_sum_eq K₀ L q (fun _ => 1) (fun _ => by simp) s hs).mul_left
    (Fintype.card G : ℂ)
  have hNq_lt1 : ‖(Ideal.absNorm q.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm q.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two K₀ q
    have hNpos : (0 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := by linarith
    rw [show (Ideal.absNorm q.asIdeal : ℂ) = ((Ideal.absNorm q.asIdeal : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
    calc (Ideal.absNorm q.asIdeal : ℝ) ^ (-s.re)
        ≤ (2 : ℝ) ^ (-s.re) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
      _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := by norm_num
  have hq_hs := (hasSum_log_one_sub_inv hNq_lt1).mul_left (Fintype.card G : ℂ)
  have hC_hs : HasSum (fun k : ℕ =>
      ∑ C ∈ cycSet.attach,
        ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card C.1) => j.val ≠ 0)).attach,
          ((mOf C ⟨j.1, (Finset.mem_filter.mp j.2).2⟩ : ℕ) : ℂ) *
            (have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
             (∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
              if q.asIdeal.inertiaDeg' p.asIdeal ∣ (k + 1) then
                (q.asIdeal.inertiaDeg' p.asIdeal : ℂ) *
                  aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2 p ^
                    ((k + 1) / q.asIdeal.inertiaDeg' p.asIdeal)
              else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ))))
      (∑ C ∈ cycSet.attach,
        ∑ k ∈ (Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)).attach,
          ((mOf C ⟨k.1, (Finset.mem_filter.mp k.2).2⟩ : ℕ) : ℂ) *
            have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
            ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
              Complex.log (1 - aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 p *
                (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
    refine hasSum_sum fun C _ => hasSum_sum fun j _ => ?_
    let E := IntermediateField.fixedField C.1
    have : NumberField E := numberFieldOfIntermediate (IntermediateField.fixedField C.1)
    exact (local_log_series_sum_eq K₀ E q
      (aOf C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2)
      (ha_norm C.1 (Finset.mem_filter.mp C.2).2 j.1 (Finset.mem_filter.mp j.2).2) s hs).mul_left _
  have hRHS_hs := hq_hs.add hC_hs
  have hLHS_hs' : HasSum (fun k : ℕ =>
      (Fintype.card G : ℂ) *
        ((∑ P ∈ primeFiberFinset K₀ L q,
          if q.asIdeal.inertiaDeg' P.asIdeal ∣ (k + 1) then
            (q.asIdeal.inertiaDeg' P.asIdeal : ℂ) *
              (1 : ℂ) ^ ((k + 1) / q.asIdeal.inertiaDeg' P.asIdeal)
          else 0) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-(k + 1 : ℕ) * s) / ((k + 1 : ℕ) : ℂ))))
      ((Fintype.card G : ℂ) *
        ∑ P ∈ primeFiberFinset K₀ L q, Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹) := by
    simpa [one_mul] using hLHS_hs
  exact hLHS_hs'.unique (hRHS_hs.congr_fun fun k => hterm_eq k)

private lemma tsum_double_linear_comb {α ι : Type} {κ : ι → Type}
    (c : ℂ) (S : Finset ι) (T : ∀ i, Finset (κ i)) (m : ∀ i, κ i → ℂ)
    (gL gK : α → ℂ) (gF : ∀ i, κ i → α → ℂ) (sumL : ℂ) (sumF : ∀ i, κ i → ℂ)
    (hK : Summable (fun a => c * gK a))
    (hF : ∀ i ∈ S, ∀ j ∈ T i, Summable (fun a => m i j * gF i j a))
    (heq : ∀ a, c * gL a = c * gK a + ∑ i ∈ S, ∑ j ∈ T i, m i j * gF i j a)
    (hsumL : ∑' a, gL a = sumL)
    (hsumF : ∀ i ∈ S, ∀ j ∈ T i, ∑' a, gF i j a = sumF i j) :
    c * sumL = c * ∑' a, gK a + ∑ i ∈ S, ∑ j ∈ T i, m i j * sumF i j := by
  have h1 : (∑' a, c * gL a) = ∑' a, (c * gK a + ∑ i ∈ S, ∑ j ∈ T i, m i j * gF i j a) :=
    tsum_congr heq
  rw [tsum_mul_left, hsumL,
    hK.tsum_add (summable_sum fun i hi => summable_sum fun j hj => hF i hi j hj),
    tsum_mul_left,
    Summable.tsum_finsetSum (fun i hi => summable_sum fun j hj => hF i hi j hj)] at h1
  rw [h1]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [Summable.tsum_finsetSum (fun j hj => hF i hi j hj)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [tsum_mul_left, hsumF i hi j hj]

private lemma exp_eq_of_log_eq {ι : Type} {κ : ι → Type} (S : Finset ι) (T : ∀ i, Finset (κ i))
    (n : ℕ) (m : ∀ i, κ i → ℕ) (zL zK : ℂ) (zF : ∀ i, κ i → ℂ)
    (ZL ZK : ℂ) (F : ∀ i, κ i → ℂ)
    (hlog : (n : ℂ) * zL = (n : ℂ) * zK + ∑ i ∈ S, ∑ j ∈ T i, ((m i j : ℕ) : ℂ) * zF i j)
    (hZL : Complex.exp zL = ZL) (hZK : Complex.exp zK = ZK)
    (hF : ∀ i ∈ S, ∀ j ∈ T i, Complex.exp (zF i j) = F i j) :
    ZL ^ n = ZK ^ n * ∏ i ∈ S, ∏ j ∈ T i, (F i j) ^ m i j := by
  have hexp := congrArg Complex.exp hlog
  rw [Complex.exp_nat_mul, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_sum, hZL, hZK] at hexp
  rw [hexp]
  refine congrArg (ZK ^ n * ·) (Finset.prod_congr rfl fun i hi => ?_)
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Complex.exp_nat_mul, hF i hi j hj]

private lemma aramata_global_eq_of_factors (K₀ L : Type) [Field K₀] [Field L]
    [NumberField K₀] [NumberField L] [Algebra K₀ L] [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (cycGen : ∀ C : Subgroup (L ≃ₐ[K₀] L), (∃ g : C, ∀ x : C, x ∈ Subgroup.zpowers g) →
      {g : C // ∀ x : C, x ∈ Subgroup.zpowers g})
    (aOf : ∀ (C : Subgroup (L ≃ₐ[K₀] L)) (_ : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) (_ : k.val ≠ 0),
      HeightOneSpectrum (𝓞 (IntermediateField.fixedField C)) → ℂ)
    (FOf : ∀ (C : Subgroup (L ≃ₐ[K₀] L)) (_ : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) (_ : k.val ≠ 0), ℂ → ℂ)
    (ha_norm : ∀ C hC k hk p, ‖aOf C hC k hk p‖ ≤ 1)
    (ha_spec : ∀ C hC k hk (p : HeightOneSpectrum (𝓞 (IntermediateField.fixedField C))) (P : Ideal (𝓞 L)),
      P.IsPrime → P.comap (algebraMap (𝓞 (IntermediateField.fixedField C)) (𝓞 L)) = p.asIdeal →
      ∀ σ : L ≃ₐ[IntermediateField.fixedField C] L,
        have : NumberField (IntermediateField.fixedField C) := numberFieldOfIntermediate _
        isFrobeniusAt σ P (Ideal.absNorm p.asIdeal) →
          ((∀ τ : L ≃ₐ[IntermediateField.fixedField C] L, isInInertia τ P →
              cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                ((fixedFieldSubgroupEquiv C).symm τ) = 1) →
            aOf C hC k hk p = cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
              ((fixedFieldSubgroupEquiv C).symm σ)) ∧
          ((∃ τ : L ≃ₐ[IntermediateField.fixedField C] L, isInInertia τ P ∧
              cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                ((fixedFieldSubgroupEquiv C).symm τ) ≠ 1) →
            aOf C hC k hk p = 0))
    (hF_eq : ∀ C hC k hk (s : ℂ), 1 < s.re →
      have : NumberField (IntermediateField.fixedField C) := numberFieldOfIntermediate _
      FOf C hC k hk s = ∏' p : HeightOneSpectrum (𝓞 (IntermediateField.fixedField C)),
        (1 - aOf C hC k hk p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
    (s : ℂ) (hs : 1 < s.re) :
    let G := L ≃ₐ[K₀] L
    let cycSet : Finset (Subgroup G) :=
      Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
    (NumberField.dedekindZeta L s) ^ Fintype.card G =
      (NumberField.dedekindZeta K₀ s) ^ Fintype.card G *
        ∏ C ∈ cycSet.attach,
          ∏ k ∈ (Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)).attach,
            (FOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 s) ^
              aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
                (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k.1 := by
  let G := L ≃ₐ[K₀] L
  let cycSet : Finset (Subgroup G) :=
    Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
  let T : ∀ C : {C : Subgroup G // C ∈ cycSet},
      Finset {k : Fin (Fintype.card C.1) // k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)} :=
    fun C => (Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)).attach
  let mN : ∀ C : {C : Subgroup G // C ∈ cycSet},
      {k : Fin (Fintype.card C.1) // k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)} → ℕ :=
    fun C k => aramataMult (cycGen C.1 (Finset.mem_filter.mp C.2).2).1
      (cycGen C.1 (Finset.mem_filter.mp C.2).2).2 k.1
  let gL : HeightOneSpectrum (𝓞 K₀) → ℂ := fun q =>
    ∑ P ∈ primeFiberFinset K₀ L q, Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹
  let gK : HeightOneSpectrum (𝓞 K₀) → ℂ := fun q =>
    Complex.log (1 - (Ideal.absNorm q.asIdeal : ℂ) ^ (-s))⁻¹
  let gF : ∀ C : {C : Subgroup G // C ∈ cycSet},
      {k : Fin (Fintype.card C.1) // k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)} →
      HeightOneSpectrum (𝓞 K₀) → ℂ := fun C k q =>
    have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
    ∑ p ∈ primeFiberFinset K₀ (IntermediateField.fixedField C.1) q,
      Complex.log (1 - aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 p *
        (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹
  let sumL : ℂ := ∑' P : HeightOneSpectrum (𝓞 L), Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹
  let sumF : ∀ C : {C : Subgroup G // C ∈ cycSet},
      {k : Fin (Fintype.card C.1) // k ∈ Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)} → ℂ :=
    fun C k =>
      have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
      ∑' p : HeightOneSpectrum (𝓞 (IntermediateField.fixedField C.1)),
        Complex.log (1 - aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 p *
          (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹
  have hsum_q : Summable (fun q => (Fintype.card G : ℂ) * gK q) := by
    have h1 := (summable_log_euler_of_norm_le_one K₀ (fun _ => 1) (fun _ => by simp) s hs).1
    have h2 : Summable gK := by simpa [gK, one_mul] using h1
    exact h2.mul_left _
  have hglobal_log : (Fintype.card G : ℂ) * sumL =
      (Fintype.card G : ℂ) * ∑' q, gK q +
      ∑ C ∈ cycSet.attach, ∑ k ∈ T C, ((mN C k : ℕ) : ℂ) * sumF C k :=
    tsum_double_linear_comb (Fintype.card G : ℂ) cycSet.attach T (fun C k => ((mN C k : ℕ) : ℂ))
      gL gK gF sumL sumF hsum_q
      (fun C _ k _ => by
        have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
        exact (summable_and_tsum_primeFiber_log K₀ (IntermediateField.fixedField C.1)
          (aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2)
          (ha_norm C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2) s hs).1.mul_left _)
      (fun q => aramata_local_log_eq K₀ L cycGen aOf ha_norm ha_spec q s hs)
      (by
        have h1 := (summable_and_tsum_primeFiber_log K₀ L (fun _ => 1) (fun _ => by simp) s hs).2
        simpa [gL, sumL, one_mul] using h1)
      (fun C _ k _ => by
        have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
        exact (summable_and_tsum_primeFiber_log K₀ (IntermediateField.fixedField C.1)
          (aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2)
          (ha_norm C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2) s hs).2)
  have hZL : Complex.exp sumL = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_eulerProduct L s hs]
    simpa [sumL, one_mul] using (tprod_euler_eq_exp_tsum_log L (fun _ => 1) (fun _ => by simp) s hs).symm
  have hZK : Complex.exp (∑' q, gK q) = NumberField.dedekindZeta K₀ s := by
    rw [dedekindZeta_eq_eulerProduct K₀ s hs]
    simpa [gK, one_mul] using (tprod_euler_eq_exp_tsum_log K₀ (fun _ => 1) (fun _ => by simp) s hs).symm
  exact exp_eq_of_log_eq cycSet.attach T (Fintype.card G) mN
    sumL (∑' q, gK q) sumF
    (NumberField.dedekindZeta L s) (NumberField.dedekindZeta K₀ s)
    (fun C k => FOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 s)
    hglobal_log hZL hZK
    (fun C _ k _ => by
      have : NumberField (IntermediateField.fixedField C.1) := numberFieldOfIntermediate _
      rw [hF_eq C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 s hs]
      exact (tprod_euler_eq_exp_tsum_log (IntermediateField.fixedField C.1)
        (aOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2)
        (ha_norm C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2) s hs).symm)

private lemma aramata_global_factorization (K₀ L : Type) [Field K₀] [Field L]
    [NumberField K₀] [NumberField L] [Algebra K₀ L] [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (h1 : ∀ (E L' : Type) [Field E] [Field L'] [NumberField E] [NumberField L'] [Algebra E L']
      [FiniteDimensional E L'] [IsGalois E L'],
      Module.finrank E L' = 2 →
      ∀ (χ : (L' ≃ₐ[E] L') →* ℂ), χ ≠ 1 →
        ∀ (a : HeightOneSpectrum (𝓞 E) → ℂ),
          (∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L')),
            P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L')) = p.asIdeal →
            ∀ (σ : L' ≃ₐ[E] L'), (∀ x : 𝓞 L', σ • x - x ^ Ideal.absNorm p.asIdeal ∈ P) →
              ((∀ τ : L' ≃ₐ[E] L', (∀ x : 𝓞 L', τ • x - x ∈ P) → χ τ = 1) → a p = χ σ) ∧
              ((∃ τ : L' ≃ₐ[E] L', (∀ x : 𝓞 L', τ • x - x ∈ P) ∧ χ τ ≠ 1) → a p = 0)) →
          ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
            ∀ s : ℂ, 1 < s.re →
              F s = ∏' p : HeightOneSpectrum (𝓞 E), (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
    (h2 : ∀ (E L' : Type) [Field E] [Field L'] [NumberField E] [NumberField L'] [Algebra E L']
      [FiniteDimensional E L'] [IsGalois E L'],
      2 < Module.finrank E L' →
      (∃ g : L' ≃ₐ[E] L', ∀ x : L' ≃ₐ[E] L', x ∈ Subgroup.zpowers g) →
      ∀ (χ : (L' ≃ₐ[E] L') →* ℂ), χ ≠ 1 →
        ∀ (a : HeightOneSpectrum (𝓞 E) → ℂ),
          (∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L')),
            P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L')) = p.asIdeal →
            ∀ (σ : L' ≃ₐ[E] L'), (∀ x : 𝓞 L', σ • x - x ^ Ideal.absNorm p.asIdeal ∈ P) →
              ((∀ τ : L' ≃ₐ[E] L', (∀ x : 𝓞 L', τ • x - x ∈ P) → χ τ = 1) → a p = χ σ) ∧
              ((∃ τ : L' ≃ₐ[E] L', (∀ x : 𝓞 L', τ • x - x ∈ P) ∧ χ τ ≠ 1) → a p = 0)) →
          ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
            ∀ s : ℂ, 1 < s.re →
              F s = ∏' p : HeightOneSpectrum (𝓞 E), (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, 1 < s.re →
        (NumberField.dedekindZeta L s) ^ Fintype.card (L ≃ₐ[K₀] L) =
          (NumberField.dedekindZeta K₀ s) ^ Fintype.card (L ≃ₐ[K₀] L) * F s := by
  let G := L ≃ₐ[K₀] L
  let cycSet : Finset (Subgroup G) :=
    Finset.univ.filter (fun C : Subgroup G => ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
  let cycGen : ∀ C : Subgroup G, (∃ g : C, ∀ x : C, x ∈ Subgroup.zpowers g) →
      {g : C // ∀ x : C, x ∈ Subgroup.zpowers g} :=
    fun _ h => ⟨h.choose, h.choose_spec⟩
  have hfactor_one : ∀ (C : Subgroup G) (hC : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) (_ : k.val ≠ 0),
      let E := IntermediateField.fixedField C
      have : NumberField E := numberFieldOfIntermediate (IntermediateField.fixedField C)
      ∃ (a : HeightOneSpectrum (𝓞 E) → ℂ) (F : ℂ → ℂ),
        (∀ p, ‖a p‖ ≤ 1) ∧
        (∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L)),
          P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal →
          ∀ σ : L ≃ₐ[E] L, isFrobeniusAt σ P (Ideal.absNorm p.asIdeal) →
            ((∀ τ : L ≃ₐ[E] L, isInInertia τ P →
                cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                  ((fixedFieldSubgroupEquiv C).symm τ) = 1) →
              a p = cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                ((fixedFieldSubgroupEquiv C).symm σ)) ∧
            ((∃ τ : L ≃ₐ[E] L, isInInertia τ P ∧
                cyclicCharOfIdx (cycGen C hC).1 (cycGen C hC).2 k
                  ((fixedFieldSubgroupEquiv C).symm τ) ≠ 1) →
              a p = 0)) ∧
        Differentiable ℂ F ∧
        ∀ s : ℂ, 1 < s.re →
          F s = ∏' p : HeightOneSpectrum (𝓞 E), (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
    intro C hC k hk
    let E := IntermediateField.fixedField C
    have : NumberField E := numberFieldOfIntermediate (IntermediateField.fixedField C)
    let eC := fixedFieldSubgroupEquiv C
    let g := (cycGen C hC).1
    let hg := (cycGen C hC).2
    let χC : C →* ℂ := cyclicCharOfIdx g hg k
    let χE : (L ≃ₐ[E] L) →* ℂ := χC.comp eC.symm.toMonoidHom
    have hCab : ∀ c₁ c₂ : C, c₁ * c₂ = c₂ * c₁ := fun c₁ c₂ => by
      obtain ⟨m₁, rfl⟩ := hg c₁
      obtain ⟨m₂, rfl⟩ := hg c₂
      rw [← zpow_add, add_comm, zpow_add]
    have hEab : ∀ σ τ : L ≃ₐ[E] L, σ * τ = τ * σ := fun σ τ => by
      rw [← eC.apply_symm_apply σ, ← eC.apply_symm_apply τ, ← map_mul, hCab, map_mul]
    have hEcyc : ∃ gE : L ≃ₐ[E] L, ∀ x : L ≃ₐ[E] L, x ∈ Subgroup.zpowers gE := by
      refine ⟨eC g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (eC.symm x)
      refine ⟨m, ?_⟩
      change (eC g) ^ m = x
      change g ^ m = eC.symm x at hm
      rw [← map_zpow, hm, MulEquiv.apply_symm_apply]
    have hχE_ne : χE ≠ 1 := by
      intro h1
      have hχC1 : χC = 1 := by
        ext c
        have := congrArg (fun f : (L ≃ₐ[E] L) →* ℂ => f (eC c)) h1
        simpa [χE] using this
      exact hk ((cyclicCharOfIdx_eq_one_iff g hg k).mp hχC1)
    obtain ⟨a, ha_norm, ha_spec⟩ := abelian_local_eigenvalue_exists E L hEab χE
    have hfinrank : Module.finrank E L = Fintype.card C := by
      have h1 : Fintype.card (L ≃ₐ[E] L) = Module.finrank E L := by
        rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank E L
      rw [← h1]
      exact (Fintype.card_congr eC.toEquiv).symm
    have hcard_ge2 : 2 ≤ Module.finrank E L := by
      rw [hfinrank]
      have hlt := k.isLt
      omega
    have hF_ex : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ s : ℂ, 1 < s.re →
          F s = ∏' p : HeightOneSpectrum (𝓞 E), (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
      by_cases hdeg2 : Module.finrank E L = 2
      · exact h1 E L hdeg2 χE hχE_ne a ha_spec
      · exact h2 E L (by omega) hEcyc χE hχE_ne a ha_spec
    obtain ⟨F, hF_diff, hF_eq⟩ := hF_ex
    exact ⟨a, F, ha_norm, ha_spec, hF_diff, hF_eq⟩
  let aOf := fun (C : Subgroup G) (hC : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) (hk : k.val ≠ 0) =>
    (hfactor_one C hC k hk).choose
  let FOf := fun (C : Subgroup G) (hC : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) (hk : k.val ≠ 0) =>
    (hfactor_one C hC k hk).choose_spec.choose
  let mOf := fun (C : Subgroup G) (hC : ∃ g : C, ∀ y : C, y ∈ Subgroup.zpowers g)
      (k : Fin (Fintype.card C)) =>
    aramataMult (cycGen C hC).1 (cycGen C hC).2 k
  let Ftot : ℂ → ℂ := fun s =>
    ∏ C ∈ cycSet.attach,
      ∏ k ∈ (Finset.univ.filter (fun k : Fin (Fintype.card C.1) => k.val ≠ 0)).attach,
        (FOf C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2 s) ^
          mOf C.1 (Finset.mem_filter.mp C.2).2 k.1
  refine ⟨Ftot, ?_, ?_⟩
  · intro s
    have hprod_diff : ∀ {ι : Type} (S : Finset ι) (g : ι → ℂ → ℂ),
        (∀ i ∈ S, DifferentiableAt ℂ (g i) s) →
        DifferentiableAt ℂ (fun z => ∏ i ∈ S, g i z) s := by
      intro ι S g hg
      induction S using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | @insert a S ha ih =>
        have hfun : (fun z => ∏ i ∈ insert a S, g i z) = (fun z => g a z * ∏ i ∈ S, g i z) := by
          ext z; exact Finset.prod_insert ha
        rw [hfun]
        exact (hg a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    refine hprod_diff cycSet.attach _ fun C _ => ?_
    refine hprod_diff _ _ fun k _ => ?_
    exact ((hfactor_one C.1 (Finset.mem_filter.mp C.2).2 k.1 (Finset.mem_filter.mp k.2).2).choose_spec.choose_spec.2.2.1 s).pow _
  · intro s hs
    exact aramata_global_eq_of_factors K₀ L cycGen aOf FOf
      (fun C hC k hk => (hfactor_one C hC k hk).choose_spec.choose_spec.1)
      (fun C hC k hk => (hfactor_one C hC k hk).choose_spec.choose_spec.2.1)
      (fun C hC k hk => (hfactor_one C hC k hk).choose_spec.choose_spec.2.2.2) s hs

end Helpers

/-- Hecke entirety for nontrivial 1-dimensional Artin L-functions of quadratic extensions
`[L : E] = 2` (Hecke 1917). -/
def H1 : Prop :=
  ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L],
    Module.finrank E L = 2 →
    ∀ (χ : (L ≃ₐ[E] L) →* ℂ), χ ≠ 1 →
      ∀ (a : HeightOneSpectrum (𝓞 E) → ℂ),
        (∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L)),
          P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal →
          ∀ (σ : L ≃ₐ[E] L), (∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm p.asIdeal ∈ P) →
            ((∀ τ : L ≃ₐ[E] L, (∀ x : 𝓞 L, τ • x - x ∈ P) → χ τ = 1) → a p = χ σ) ∧
            ((∃ τ : L ≃ₐ[E] L, (∀ x : 𝓞 L, τ • x - x ∈ P) ∧ χ τ ≠ 1) → a p = 0)) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
          ∀ s : ℂ, 1 < s.re →
            F s = ∏' p : HeightOneSpectrum (𝓞 E), (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹

/-- Hecke entirety for nontrivial 1-dimensional cyclic Artin L-functions of degree `2 < [L : E]`
(Hecke 1917/1920). -/
def H2 : Prop :=
  ∀ (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L],
    2 < Module.finrank E L →
    (∃ g : L ≃ₐ[E] L, ∀ x : L ≃ₐ[E] L, x ∈ Subgroup.zpowers g) →
    ∀ (χ : (L ≃ₐ[E] L) →* ℂ), χ ≠ 1 →
      ∀ (a : HeightOneSpectrum (𝓞 E) → ℂ),
        (∀ (p : HeightOneSpectrum (𝓞 E)) (P : Ideal (𝓞 L)),
          P.IsPrime → P.comap (algebraMap (𝓞 E) (𝓞 L)) = p.asIdeal →
          ∀ (σ : L ≃ₐ[E] L), (∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm p.asIdeal ∈ P) →
            ((∀ τ : L ≃ₐ[E] L, (∀ x : 𝓞 L, τ • x - x ∈ P) → χ τ = 1) → a p = χ σ) ∧
            ((∃ τ : L ≃ₐ[E] L, (∀ x : 𝓞 L, τ • x - x ∈ P) ∧ χ τ ≠ 1) → a p = 0)) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
          ∀ s : ℂ, 1 < s.re →
            F s = ∏' p : HeightOneSpectrum (𝓞 E), (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R5_H1_R1.H1 := by
  intro h1 h2 K₀ L _ _ _ _ _ _ ⟨φ⟩ Z_K Z_L hZK hZL s _ hs1 hZKs
  let : Algebra K₀ L := φ.toAlgebra
  have : IsScalarTower ℚ K₀ L :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ L q = φ (algebraMap ℚ K₀ q)
      rw [← RingHom.comp_apply, Subsingleton.elim (φ.comp (algebraMap ℚ K₀)) (algebraMap ℚ L)]
  have : FiniteDimensional K₀ L := Module.Finite.of_restrictScalars_finite ℚ K₀ L
  have : IsGalois K₀ L := IsGalois.tower_top_of_isGalois ℚ K₀ L
  obtain ⟨F, hF_diff, hF_eq⟩ := aramata_global_factorization K₀ L h1 h2
  let n : ℕ := Fintype.card (L ≃ₐ[K₀] L)
  have hdiff₁ : DifferentiableOn ℂ (fun z => Z_L z ^ n) {1}ᶜ :=
    fun z hz => (hZL.1 z hz).pow n
  have hdiff₂ : DifferentiableOn ℂ (fun z => Z_K z ^ n * F z) {1}ᶜ :=
    fun z hz => ((hZK.1 z hz).pow n).mul (hF_diff z).differentiableWithinAt
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → Z_L z ^ n = Z_K z ^ n * F z := by
    intro z hz
    rw [hZL.2 z hz, hZK.2 z hz]
    exact hF_eq z hz
  have hs_ne1 : s ≠ 1 := by
    intro h1s
    rw [h1s, Complex.one_re] at hs1
    linarith
  have hEq := eqOn_compl_one_of_eq_on_re_gt_one hdiff₁ hdiff₂ heq_gt1 s hs_ne1
  rw [hZKs, zero_pow Fintype.card_pos.ne', zero_mul] at hEq
  exact eq_zero_of_pow_eq_zero hEq

end OMA.R_ERH_extended_riemann_hypothesis_R5_H1_R1_H1_R1

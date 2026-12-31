import OMAReductions.R_ERH_extended_riemann_hypothesis_R5_H2_R1
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-
# Dedekind Quadratic Zeta Factorization Reduction for ERH ([L : ℚ] ≤ 2)

Reduces `ERH.extended_riemann_hypothesis.R5.H2.R1.H1` (analytic continuation of `ζ_L` and the
Extended Riemann Hypothesis for Galois number fields `L` of degree `[L : ℚ] ≤ 2`) to:
- `H1`: The classical Riemann Hypothesis for `riemannZeta`, and
- `H2`: The Generalized Riemann Hypothesis for nontrivial quadratic Dirichlet characters.

Inside `main`, we prove unconditionally in stock Mathlib:
1. For `[L : ℚ] = 1`, `ζ_L(s) = ζ(s)` on `Re(s) > 1`, yielding analytic continuation on `{1}ᶜ`.
2. For `[L : ℚ] = 2`, we construct a squarefree integer `d ≠ 0, 1` with `L = ℚ(√d)`, determine
   the ring of integers `𝓞 L = ℤ[θ]` explicitly, construct the nontrivial quadratic Kronecker
   character `χ_D : DirichletCharacter ℂ N` via `jacobiSym` and `ZMod.{χ₄, χ₈, χ₈'}`, establish
   the quadratic prime splitting law via quadratic reciprocity, prove ideal norm counts match
   the Dirichlet convolution `1 ⍟ χ_D`, and deduce Dedekind's factorization
   `NumberField.dedekindZeta L s = riemannZeta s * χ_D.LFunction s` for `Re(s) > 1`.
3. By analytic uniqueness on the connected open set `{1}ᶜ`, every critical-strip zero of `ζ_L`
   is a zero of either `riemannZeta` or `χ_D.LFunction`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1_H1_R1

open NumberField Ideal LSeries
open scoped Classical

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

-- ### Part 2: Degree-1 Case (`[L : ℚ] = 1`)

private lemma dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) :
    NumberField.dedekindZeta K = NumberField.dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  have hmap_norm : ∀ I : Ideal (𝓞 K), Ideal.absNorm (I.map r.toRingHom) = Ideal.absNorm I := by
    intro I
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    symm
    exact Nat.card_congr (Ideal.quotientEquiv I (I.map r.toRingHom) r rfl).toEquiv
  have hsymm_norm : ∀ J : Ideal (𝓞 L), Ideal.absNorm (J.map r.symm.toRingHom) = Ideal.absNorm J := by
    intro J
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    symm
    exact Nat.card_congr (Ideal.quotientEquiv J (J.map r.symm.toRingHom) r.symm rfl).toEquiv
  funext s
  unfold NumberField.dedekindZeta
  congr 1
  funext n
  congr 1
  apply Nat.card_congr
  refine
    { toFun := fun I => ⟨I.1.map r.toRingHom, (hmap_norm I.1).trans I.2⟩
      invFun := fun J => ⟨J.1.map r.symm.toRingHom, (hsymm_norm J.1).trans J.2⟩
      left_inv := fun I => Subtype.ext <| by
        dsimp only
        rw [Ideal.map_map]
        have hcomp : r.symm.toRingHom.comp r.toRingHom = RingHom.id (𝓞 K) := by
          ext x; simp
        rw [hcomp, Ideal.map_id]
      right_inv := fun J => Subtype.ext <| by
        dsimp only
        rw [Ideal.map_map]
        have hcomp : r.toRingHom.comp r.symm.toRingHom = RingHom.id (𝓞 L) := by
          ext x; simp
        rw [hcomp, Ideal.map_id] }

private lemma card_ideal_int_absNorm_eq (n : ℕ) (_hn : n ≠ 0) :
    Nat.card {I : Ideal ℤ // Ideal.absNorm I = n} = 1 := by
  have huniq : ∀ I : Ideal ℤ, Ideal.absNorm I = n → I = Ideal.span {(n : ℤ)} := by
    intro I hI
    have hgen : I = Ideal.span {Submodule.IsPrincipal.generator I} :=
      (Ideal.span_singleton_generator I).symm
    have habs : Ideal.absNorm I = (Submodule.IsPrincipal.generator I).natAbs := by
      conv_lhs => rw [hgen]
      rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply]
    have heq : (Submodule.IsPrincipal.generator I).natAbs = n := habs.symm.trans hI
    rw [hgen, ← heq]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs _)
  have hspan : Ideal.absNorm (Ideal.span {(n : ℤ)}) = n := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_self]
    simp
  let : Unique {I : Ideal ℤ // Ideal.absNorm I = n} :=
    { default := ⟨Ideal.span {(n : ℤ)}, hspan⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (huniq I hI) }
  exact Nat.card_unique

private lemma dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs]
  unfold NumberField.dedekindZeta
  apply LSeries_congr
  intro n hn
  have heq : Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal ℤ // Ideal.absNorm I = n} := by
    let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
    have hmap_norm : ∀ I : Ideal (𝓞 ℚ), Ideal.absNorm (I.map e.toRingHom) = Ideal.absNorm I := by
      intro I
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
        Submodule.cardQuot_apply]
      symm
      exact Nat.card_congr (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl).toEquiv
    have hsymm_norm : ∀ J : Ideal ℤ, Ideal.absNorm (J.map e.symm.toRingHom) = Ideal.absNorm J := by
      intro J
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
        Submodule.cardQuot_apply]
      symm
      exact Nat.card_congr (Ideal.quotientEquiv J (J.map e.symm.toRingHom) e.symm rfl).toEquiv
    apply Nat.card_congr
    refine
      { toFun := fun I => ⟨I.1.map e.toRingHom, (hmap_norm I.1).trans I.2⟩
        invFun := fun J => ⟨J.1.map e.symm.toRingHom, (hsymm_norm J.1).trans J.2⟩
        left_inv := fun I => Subtype.ext <| by
          dsimp only
          rw [Ideal.map_map]
          have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 ℚ) := by ext x; simp
          rw [hcomp, Ideal.map_id]
        right_inv := fun J => Subtype.ext <| by
          dsimp only
          rw [Ideal.map_map]
          have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id ℤ := by ext x; simp
          rw [hcomp, Ideal.map_id] }
  rw [heq, card_ideal_int_absNorm_eq n hn]
  simp

private lemma dedekindZeta_deg_one (L : Type) [Field L] [NumberField L]
    (h1 : Module.finrank ℚ L = 1) :
    ERH.IsDedekindZeta L riemannZeta := by
  have hbij : Function.Bijective (algebraMap ℚ L) := by
    refine ⟨(algebraMap ℚ L).injective, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Algebra.linearMap ℚ L) (by rw [Module.finrank_self, h1])).mp
      (algebraMap ℚ L).injective
  let e : ℚ ≃+* L := RingEquiv.ofBijective (algebraMap ℚ L) hbij
  refine ⟨fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt, fun s hs => ?_⟩
  rw [← dedekindZeta_eq_of_ringEquiv e]
  exact (dedekindZeta_rat_eq_riemannZeta hs).symm

-- ### Part 3: Quadratic Field Normal Form & Explicit Ring of Integers `𝓞 L`

private lemma exists_sqfree_gen_of_finrank_two (L : Type) [Field L] [NumberField L]
    (h2 : Module.finrank ℚ L = 2) :
    ∃ (d : ℤ) (α : L), d ≠ 0 ∧ d ≠ 1 ∧
      (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d)) ∧
      α ^ 2 = (d : L) ∧
      (∀ x : L, ∃! p : ℚ × ℚ, x = (p.1 : L) + (p.2 : L) * α) := by
  -- Find an element x ∉ range (algebraMap ℚ L)
  have hnot_surj : ¬ Function.Surjective (algebraMap ℚ L) := by
    intro hsurj
    have hbij : Function.Bijective (algebraMap ℚ L) := ⟨(algebraMap ℚ L).injective, hsurj⟩
    have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Algebra.linearMap ℚ L) hbij)
    rw [Module.finrank_self, h2] at hfin
    omega
  obtain ⟨x, hx⟩ : ∃ x : L, ∀ q : ℚ, algebraMap ℚ L q ≠ x := by
    by_contra h
    push Not at h
    exact hnot_surj h
  -- Show {1, x} is linearly independent over ℚ, hence spans L
  have hli_x : LinearIndependent ℚ ![((1 : ℚ) : L), x] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : L) + (c 1 : L) * x = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hx (-c 0 / c 1)
      have hneL : (c 1 : L) ≠ 0 := by exact_mod_cast hne
      apply mul_left_cancel₀ hneL
      rw [eq_ratCast, Rat.cast_div, Rat.cast_neg, mul_div_cancel₀ _ hneL]
      linear_combination -hsum
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact_mod_cast hsum
    intro i; fin_cases i <;> assumption
  let bx := basisOfLinearIndependentOfCardEqFinrank hli_x (by simp [h2])
  -- Write x^2 = c + b * x
  let c : ℚ := bx.repr (x ^ 2) 0
  let b : ℚ := bx.repr (x ^ 2) 1
  have hx2 : x ^ 2 = (c : L) + (b : L) * x := by
    have h := (bx.sum_repr (x ^ 2)).symm
    simpa [bx, Fin.sum_univ_two, Algebra.smul_def, c, b] using h
  -- Complete the square: y = 2 * x - b satisfies y^2 = q ∈ ℚ
  let y : L := 2 * x - (b : L)
  let q : ℚ := b ^ 2 + 4 * c
  have hy2 : y ^ 2 = (q : L) := by
    dsimp only [y, q]
    push_cast
    linear_combination 4 * hx2
  have hy_not_rat : ∀ r : ℚ, y ≠ (r : L) := by
    intro r hr
    apply hx ((r + b) / 2)
    rw [eq_ratCast]
    push_cast
    have : 2 * x = (r : L) + (b : L) := by linear_combination hr
    linear_combination -this / 2
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, sq_eq_zero_iff] at hy2
    exact hy_not_rat 0 (by simpa using hy2)
  -- Clear denominators: z = q.den * y satisfies z^2 = m ∈ ℤ \ {0}
  let m0 : ℤ := q.num * (q.den : ℤ)
  have hm0_ne : m0 ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hq0) (by exact_mod_cast q.pos.ne')
  let z0 : L := (q.den : L) * y
  have hz0_sq : z0 ^ 2 = (m0 : L) := by
    have hq_eq : (q : L) * ((q.den : L) ^ 2) = (m0 : L) := by
      have hrat : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      have hrat2 : q * ((q.den : ℚ) ^ 2) = (m0 : ℚ) := by
        dsimp only [m0]; push_cast; linear_combination (q.den : ℚ) * hrat
      exact_mod_cast hrat2
    dsimp only [z0]
    linear_combination (q.den : L) ^ 2 * hy2 + hq_eq
  have hz0_not_rat : ∀ r : ℚ, z0 ≠ (r : L) := by
    intro r hr
    apply hy_not_rat (r / q.den)
    have hdne : (q.den : L) ≠ 0 := by exact_mod_cast q.pos.ne'
    apply mul_left_cancel₀ hdne
    rw [Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ hdne]
    exact hr
  -- Strong induction on m.natAbs to extract a squarefree integer d
  have hex : ∀ n : ℕ, ∀ (m : ℤ) (z : L), m.natAbs = n → m ≠ 0 → z ^ 2 = (m : L) →
      (∀ r : ℚ, z ≠ (r : L)) →
      ∃ (d : ℤ) (α : L), d ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d)) ∧
        α ^ 2 = (d : L) ∧ (∀ r : ℚ, α ≠ (r : L)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m z hnat hmne hz2 hz_nrat
      by_cases hsqf : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ m)
      · exact ⟨m, z, hmne, hsqf, hz2, hz_nrat⟩
      · push Not at hsqf
        obtain ⟨p, hp, ⟨k, hk⟩⟩ := hsqf
        have hk_ne : k ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hk; exact hmne hk
        have hlt : k.natAbs < n := by
          rw [← hnat, hk, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hp2 : 1 < p ^ 2 := by nlinarith [hp.two_le]
          have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk_ne
          nlinarith
        have hpL : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine ih k.natAbs hlt k (z / (p : L)) rfl hk_ne ?_ ?_
        · rw [div_pow, hz2, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hpL)]
        · intro r hr
          apply hz_nrat (r * p)
          push_cast
          have := congrArg (fun u : L => u * (p : L)) hr
          simpa [div_mul_cancel₀ _ hpL] using this
  obtain ⟨d, α, hd0, hsqf, hα2, hα_nrat⟩ := hex m0.natAbs m0 z0 rfl hm0_ne hz0_sq hz0_not_rat
  have hd1 : d ≠ 1 := by
    intro h1
    rw [h1, Int.cast_one] at hα2
    rcases sq_eq_one_iff.mp hα2 with h | h
    · exact hα_nrat 1 (by simpa using h)
    · exact hα_nrat (-1) (by simpa using h)
  have hli_α : LinearIndependent ℚ ![((1 : ℚ) : L), α] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : L) + (c 1 : L) * α = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hα_nrat (-c 0 / c 1)
      have hneL : (c 1 : L) ≠ 0 := by exact_mod_cast hne
      apply mul_left_cancel₀ hneL
      rw [Rat.cast_div, Rat.cast_neg, mul_div_cancel₀ _ hneL]
      linear_combination hsum
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact_mod_cast hsum
    intro i; fin_cases i <;> assumption
  let bα := basisOfLinearIndependentOfCardEqFinrank hli_α (by simp [h2])
  refine ⟨d, α, hd0, hd1, hsqf, hα2, fun w => ?_⟩
  refine ⟨(bα.repr w 0, bα.repr w 1), ?_, ?_⟩
  · have h := (bα.sum_repr w).symm
    simpa [bα, Fin.sum_univ_two, Algebra.smul_def] using h
  · rintro ⟨r, s⟩ hw
    have h0 : ((r - bα.repr w 0 : ℚ) : L) + ((s - bα.repr w 1 : ℚ) : L) * α = 0 := by
      have h := (bα.sum_repr w).symm
      have h' : w = (bα.repr w 0 : L) + (bα.repr w 1 : L) * α := by
        simpa [bα, Fin.sum_univ_two, Algebra.smul_def] using h
      push_cast
      linear_combination h' - hw
    have hs : s - bα.repr w 1 = 0 := by
      by_contra hne
      apply hα_nrat (-(r - bα.repr w 0) / (s - bα.repr w 1))
      have hneL : ((s - bα.repr w 1 : ℚ) : L) ≠ 0 := by exact_mod_cast hne
      apply mul_left_cancel₀ hneL
      rw [Rat.cast_div, Rat.cast_neg, mul_div_cancel₀ _ hneL]
      linear_combination h0
    have hr : r - bα.repr w 0 = 0 := by
      rw [hs, Rat.cast_zero, zero_mul, add_zero] at h0
      exact_mod_cast h0
    exact Prod.ext (sub_eq_zero.mp hr) (sub_eq_zero.mp hs)

private lemma int_of_sq_mul_sqfree_eq_int {d : ℤ} (hsqf : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d))
    {q : ℚ} {k : ℤ} (hq : q ^ 2 * (d : ℚ) = (k : ℚ)) :
    ∃ v : ℤ, q = (v : ℚ) := by
  by_cases hden : q.den = 1
  · refine ⟨q.num, ?_⟩
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hden, Nat.cast_one, div_one]
  · exfalso
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hden
    have hmul : (q.num : ℤ) ^ 2 * d = k * (q.den : ℤ) ^ 2 := by
      have hq' : (q.num : ℚ) ^ 2 * (d : ℚ) = (k : ℚ) * (q.den : ℚ) ^ 2 := by
        have hnd : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
        linear_combination (q.den : ℚ) ^ 2 * hq + (q.num + q * q.den) * (d : ℚ) * hnd
      exact_mod_cast hq'
    have hp2_dvd : ((p : ℤ) ^ 2) ∣ (q.num : ℤ) ^ 2 * d := by
      rw [hmul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpdvd) 2) k
    have hcop : IsCoprime ((p : ℤ) ^ 2) ((q.num : ℤ) ^ 2) := by
      have hc : Nat.Coprime p q.num.natAbs :=
        (q.reduced.symm.coprime_dvd_left hpdvd)
      have hcZ : IsCoprime (p : ℤ) q.num := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using hc
      exact (hcZ.pow_left).pow_right
    exact hsqf p hp (hcop.dvd_of_dvd_mul_left hp2_dvd)

private lemma rat_isIntegral_int_iff (r : ℚ) :
    IsIntegral ℤ r ↔ ∃ n : ℤ, r = (n : ℚ) := by
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    exact isIntegral_intCast n

private lemma quad_int_coords_of_isIntegral {L : Type} [Field L] [NumberField L]
    {d : ℤ} {α : L} (_hd0 : d ≠ 0) (_hsqf : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d))
    (hα2 : α ^ 2 = (d : L))
    (huniq : ∀ x : L, ∃! p : ℚ × ℚ, x = (p.1 : L) + (p.2 : L) * α)
    {r s : ℚ} (hint : IsIntegral ℤ ((r : L) + (s : L) * α)) :
    (∃ u : ℤ, 2 * r = (u : ℚ)) ∧ (∃ k : ℤ, r ^ 2 - (d : ℚ) * s ^ 2 = (k : ℚ)) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hrL : IsIntegral ℤ ((r : ℚ) : L) := by simpa using hint
    have hrQ : IsIntegral ℤ r := by
      obtain ⟨P, hPmon, hPeval⟩ := hrL
      refine ⟨P, hPmon, ?_⟩
      apply (algebraMap ℚ L).injective
      rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ℚ L]
      exact hPeval
    obtain ⟨n, rfl⟩ := (rat_isIntegral_int_iff r).mp hrQ
    exact ⟨⟨2 * n, by push_cast; ring⟩, ⟨n ^ 2, by push_cast; ring⟩⟩
  · -- s ≠ 0: minimal polynomial of w = r + s*α over ℚ is X^2 - 2r X + (r^2 - d s^2)
    set w : L := (r : L) + (s : L) * α
    let Q : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C (2 * r) * Polynomial.X +
        Polynomial.C (r ^ 2 - (d : ℚ) * s ^ 2)
    have hdeg1 : (Polynomial.C (2 * r) * Polynomial.X).natDegree < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have hle : (Polynomial.C (2 * r) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
      omega
    have hdeg2 : (Polynomial.C (r ^ 2 - (d : ℚ) * s ^ 2) : Polynomial ℚ).natDegree <
        (Polynomial.X ^ 2 - Polynomial.C (2 * r) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1,
        Polynomial.natDegree_X_pow]
      norm_num
    have hQmon : Q.Monic :=
      ((Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hdeg1)).add_of_left
        (Polynomial.degree_lt_degree hdeg2)
    have hQeval : Polynomial.aeval w Q = 0 := by
      dsimp only [Q, w]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        eq_ratCast, Rat.cast_ofNat, Rat.cast_intCast]
      linear_combination (s : L) ^ 2 * hα2
    have hQdeg : Q.natDegree = 2 := by
      dsimp only [Q]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
    have hintQ : IsIntegral ℚ w := hint.tower_top
    have hmin_dvd : minpoly ℚ w ∣ Q := minpoly.dvd ℚ w hQeval
    have hmin_ge2 : 2 ≤ (minpoly ℚ w).natDegree := by
      by_contra hlt
      have hle1 : (minpoly ℚ w).natDegree ≤ 1 := by omega
      have hpos : 0 < (minpoly ℚ w).natDegree := minpoly.natDegree_pos hintQ
      have hdeg_eq1 : (minpoly ℚ w).natDegree = 1 := by omega
      have hmon := minpoly.monic hintQ
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hle1
      have hlead : (minpoly ℚ w).coeff 1 = 1 := by rw [← hdeg_eq1]; exact hmon.leadingCoeff
      rw [hlead, Polynomial.C_1, one_mul] at hlin
      have hroot : Polynomial.aeval w (minpoly ℚ w) = 0 := minpoly.aeval ℚ w
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hroot
      have hw_rat : w = ((-((minpoly ℚ w).coeff 0) : ℚ) : L) + ((0 : ℚ) : L) * α := by
        simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_neg]
        linear_combination hroot
      have huniq_eq : (r, s) = (-((minpoly ℚ w).coeff 0), 0) :=
        (huniq w).unique (show w = (r : L) + (s : L) * α from rfl) hw_rat
      exact hs0 (congrArg Prod.snd huniq_eq)
    have hmin_eq : minpoly ℚ w = Q := by
      have hQne : Q ≠ 0 := hQmon.ne_zero
      have hdeg_le : (minpoly ℚ w).natDegree ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hmin_dvd hQne
      have hdeg_eq : (minpoly ℚ w).natDegree = Q.natDegree := by omega
      obtain ⟨R, hR⟩ := hmin_dvd
      have hRne : R ≠ 0 := fun h0 => by rw [h0, mul_zero] at hR; exact hQne hR
      have hRdeg : R.natDegree = 0 := by
        have hsum := Polynomial.natDegree_mul (minpoly.ne_zero hintQ) hRne
        rw [← hR, hdeg_eq] at hsum; omega
      have hRlead : R.leadingCoeff = 1 := by
        have hl := congrArg Polynomial.leadingCoeff hR
        rw [hQmon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hintQ).leadingCoeff,
          one_mul] at hl
        exact hl.symm
      have hR1 : R = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hRdeg,
          show R.coeff 0 = R.leadingCoeff by rw [Polynomial.leadingCoeff, hRdeg], hRlead, map_one]
      rw [hR, hR1, mul_one]
    -- By Gauss's lemma, minpoly ℚ w is the map of minpoly ℤ w
    have hmap : (minpoly ℤ w).map (algebraMap ℤ ℚ) = minpoly ℚ w :=
      (minpoly.isIntegrallyClosed_eq_field_fractions ℚ L hint).symm
    rw [hmin_eq] at hmap
    refine ⟨⟨-((minpoly ℤ w).coeff 1), ?_⟩, ⟨(minpoly ℤ w).coeff 0, ?_⟩⟩
    · have hc := congrArg (fun f : Polynomial ℚ => f.coeff 1) hmap
      simp only [Polynomial.coeff_map, eq_intCast, Q, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      push_cast
      linarith
    · have hc := congrArg (fun f : Polynomial ℚ => f.coeff 0) hmap
      simp only [Polynomial.coeff_map, eq_intCast, Q, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.symm

private lemma quad_mod_four_parity_one {u v d k : ℤ} (h1 : d % 4 = 1) (heq : u ^ 2 - d * v ^ 2 = 4 * k) :
    (u - v) % 2 = 0 := by
  have h0 : (u ^ 2 - d * v ^ 2) % 4 = 0 := by omega
  have hu2 : u ^ 2 % 4 = (u % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
  have hv2 : v ^ 2 % 4 = (v % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
  have hdv : (d * v ^ 2) % 4 = (v % 4) ^ 2 % 4 := by rw [Int.mul_emod, h1, hv2, one_mul, Int.emod_emod]
  have hsub : (u ^ 2 - d * v ^ 2) % 4 = ((u % 4) ^ 2 % 4 - (v % 4) ^ 2 % 4) % 4 := by
    rw [Int.sub_emod, hu2, hdv]
  have hu_lt := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 4)
  have hu_nn := Int.emod_nonneg u (by norm_num : (4 : ℤ) ≠ 0)
  have hv_lt := Int.emod_lt_of_pos v (by norm_num : (0 : ℤ) < 4)
  have hv_nn := Int.emod_nonneg v (by norm_num : (4 : ℤ) ≠ 0)
  have h0' : ((u % 4) ^ 2 % 4 - (v % 4) ^ 2 % 4) % 4 = 0 := hsub.symm.trans h0
  rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
  rcases (show v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 by omega) with hv | hv | hv | hv <;>
    (rw [hu, hv] at h0'; norm_num at h0'; try omega)

private lemma quad_mod_four_parity_two_three {u v d k : ℤ} (hd23 : d % 4 = 2 ∨ d % 4 = 3)
    (heq : u ^ 2 - d * v ^ 2 = 4 * k) : u % 2 = 0 ∧ v % 2 = 0 := by
  have h0 : (u ^ 2 - d * v ^ 2) % 4 = 0 := by omega
  have hu2 : u ^ 2 % 4 = (u % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
  have hv2 : v ^ 2 % 4 = (v % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
  have hdv : (d * v ^ 2) % 4 = ((d % 4) * ((v % 4) ^ 2 % 4)) % 4 := by rw [Int.mul_emod, hv2]
  have hsub : (u ^ 2 - d * v ^ 2) % 4 = ((u % 4) ^ 2 % 4 - ((d % 4) * ((v % 4) ^ 2 % 4)) % 4) % 4 := by
    rw [Int.sub_emod, hu2, hdv]
  have hu_lt := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 4)
  have hu_nn := Int.emod_nonneg u (by norm_num : (4 : ℤ) ≠ 0)
  have hv_lt := Int.emod_lt_of_pos v (by norm_num : (0 : ℤ) < 4)
  have hv_nn := Int.emod_nonneg v (by norm_num : (4 : ℤ) ≠ 0)
  have h0' : ((u % 4) ^ 2 % 4 - ((d % 4) * ((v % 4) ^ 2 % 4)) % 4) % 4 = 0 := hsub.symm.trans h0
  rcases hd23 with hd | hd <;>
  rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
  rcases (show v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 by omega) with hv | hv | hv | hv <;>
    (rw [hd, hu, hv] at h0'; norm_num at h0'; try omega)

private lemma ringOfIntegers_quad_basis {L : Type} [Field L] [NumberField L]
    {d : ℤ} {α : L} (hd0 : d ≠ 0) (hsqf : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d))
    (hα2 : α ^ 2 = (d : L))
    (huniq : ∀ x : L, ∃! p : ℚ × ℚ, x = (p.1 : L) + (p.2 : L) * α) :
    let b₀ : ℤ := if d % 4 = 1 then -1 else 0
    let c₀ : ℤ := if d % 4 = 1 then (1 - d) / 4 else -d
    ∃ θ : 𝓞 L,
      θ ^ 2 + (b₀ : 𝓞 L) * θ + (c₀ : 𝓞 L) = 0 ∧
      (∀ w : 𝓞 L, ∃! ab : ℤ × ℤ, w = (ab.1 : 𝓞 L) + (ab.2 : 𝓞 L) * θ) := by
  intro b₀ c₀
  let θL : L := if d % 4 = 1 then ((1 : L) + α) / 2 else α
  have hθL_eq : θL ^ 2 + (b₀ : L) * θL + (c₀ : L) = 0 := by
    dsimp only [θL, b₀, c₀]
    split_ifs with h1
    · have hdiv : (4 : ℤ) * ((1 - d) / 4) = 1 - d := Int.mul_ediv_cancel' (by omega)
      have hdivL : (4 : L) * (((1 - d) / 4 : ℤ) : L) = (1 : L) - (d : L) := by exact_mod_cast hdiv
      push_cast
      linear_combination (hα2 + hdivL) / 4
    · push_cast
      linear_combination hα2
  have hθ_int : IsIntegral ℤ θL := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C b₀ * Polynomial.X + Polynomial.C c₀, ?_, ?_⟩
    · have hdeg1 : (Polynomial.C b₀ * Polynomial.X).natDegree < (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hle : (Polynomial.C b₀ * Polynomial.X).natDegree ≤ 1 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
        omega
      have hdeg2 : (Polynomial.C c₀ : Polynomial ℤ).natDegree <
          (Polynomial.X ^ 2 + Polynomial.C b₀ * Polynomial.X).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg1,
          Polynomial.natDegree_X_pow]
        norm_num
      exact ((Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hdeg1)).add_of_left
        (Polynomial.degree_lt_degree hdeg2)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
        Polynomial.eval₂_C]
      simpa using hθL_eq
  let θ : 𝓞 L := ⟨θL, hθ_int⟩
  have hθ_poly : θ ^ 2 + (b₀ : 𝓞 L) * θ + (c₀ : 𝓞 L) = 0 := by
    apply Subtype.ext
    change (θL : L) ^ 2 + (b₀ : L) * θL + (c₀ : L) = 0
    exact hθL_eq
  refine ⟨θ, hθ_poly, fun w => ?_⟩
  obtain ⟨⟨r, s⟩, hw_eq, _⟩ := huniq (w : L)
  have hw_int : IsIntegral ℤ ((r : L) + (s : L) * α) := hw_eq ▸ w.2
  obtain ⟨⟨u, hu⟩, ⟨k, hk⟩⟩ := quad_int_coords_of_isIntegral hd0 hsqf hα2 huniq hw_int
  have h2s_sq : (2 * s) ^ 2 * (d : ℚ) = ((u ^ 2 - 4 * k : ℤ) : ℚ) := by
    push_cast; linear_combination (u + 2 * r) * hu - 4 * hk
  obtain ⟨v, hv⟩ := int_of_sq_mul_sqfree_eq_int hsqf h2s_sq
  have huv_mod : u ^ 2 - d * v ^ 2 = 4 * k := by
    have hrat : ((u ^ 2 - d * v ^ 2 : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
      push_cast; linear_combination -(u + 2 * r) * hu + (2 * s + v) * (d : ℚ) * hv + 4 * hk
    exact_mod_cast hrat
  have hd_not0 : d % 4 ≠ 0 := by
    intro h0
    have h4 : (2 : ℤ) ^ 2 ∣ d := by omega
    exact hsqf 2 Nat.prime_two h4
  -- Existence of integer coordinates
  have hex_ab : ∃ ab : ℤ × ℤ, w = (ab.1 : 𝓞 L) + (ab.2 : 𝓞 L) * θ := by
    by_cases h1 : d % 4 = 1
    · have hpar : (u - v) % 2 = 0 := quad_mod_four_parity_one h1 huv_mod
      refine ⟨((u - v) / 2, v), Subtype.ext ?_⟩
      change (w : L) = (((u - v) / 2 : ℤ) : L) + (v : L) * θL
      rw [hw_eq]
      have hθ1 : θL = ((1 : L) + α) / 2 := if_pos h1
      rw [hθ1]
      have h2a : (2 : ℤ) * ((u - v) / 2) = u - v := Int.mul_ediv_cancel' (by omega)
      have h2aL : (2 : L) * (((u - v) / 2 : ℤ) : L) = (u : L) - (v : L) := by exact_mod_cast h2a
      have huL : (2 : L) * (r : L) = (u : L) := by exact_mod_cast hu
      have hvL : (2 : L) * (s : L) = (v : L) := by exact_mod_cast hv
      linear_combination (huL - h2aL + hvL * α) / 2
    · have hd23 : d % 4 = 2 ∨ d % 4 = 3 := by
        have := Int.emod_nonneg d (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 4)
        omega
      have h2uv : u % 2 = 0 ∧ v % 2 = 0 := quad_mod_four_parity_two_three hd23 huv_mod
      refine ⟨(u / 2, v / 2), Subtype.ext ?_⟩
      change (w : L) = ((u / 2 : ℤ) : L) + ((v / 2 : ℤ) : L) * θL
      rw [hw_eq, show θL = α from if_neg h1]
      have h2u : (2 : L) * ((u / 2 : ℤ) : L) = (u : L) := by
        exact_mod_cast Int.mul_ediv_cancel' (by omega : (2 : ℤ) ∣ u)
      have h2v : (2 : L) * ((v / 2 : ℤ) : L) = (v : L) := by
        exact_mod_cast Int.mul_ediv_cancel' (by omega : (2 : ℤ) ∣ v)
      have huL : (2 : L) * (r : L) = (u : L) := by exact_mod_cast hu
      have hvL : (2 : L) * (s : L) = (v : L) := by exact_mod_cast hv
      linear_combination (huL - h2u + (hvL - h2v) * α) / 2
  obtain ⟨ab, hab⟩ := hex_ab
  refine ⟨ab, hab, ?_⟩
  rintro ⟨a', b'⟩ hab'
  have heqL : ((a' - ab.1 : ℤ) : L) + ((b' - ab.2 : ℤ) : L) * θL = 0 := by
    have h1 := congrArg (fun z : 𝓞 L => (z : L)) (hab'.symm.trans hab)
    simp only [map_add, map_mul, map_intCast] at h1
    change (a' : L) + (b' : L) * θL = (ab.1 : L) + (ab.2 : L) * θL at h1
    push_cast
    linear_combination h1
  by_cases h1 : d % 4 = 1
  · rw [show θL = ((1 : L) + α) / 2 from if_pos h1] at heqL
    let p1 : ℚ × ℚ := (((a' - ab.1 : ℤ) : ℚ) + ((b' - ab.2 : ℤ) : ℚ) / 2, ((b' - ab.2 : ℤ) : ℚ) / 2)
    have h0 : (0 : L) = (p1.1 : L) + (p1.2 : L) * α := by
      dsimp only [p1]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
      linear_combination -heqL
    have h0' : (0 : L) = ((0 : ℚ) : L) + ((0 : ℚ) : L) * α := by simp
    have hpair : p1 = (0, 0) := (huniq 0).unique h0 h0'
    have hbQ : ((b' - ab.2 : ℤ) : ℚ) / 2 = 0 := congrArg Prod.snd hpair
    have hbZ : b' = ab.2 := by
      have : ((b' - ab.2 : ℤ) : ℚ) = 0 := by linarith
      have : b' - ab.2 = 0 := by exact_mod_cast this
      omega
    have haQ : ((a' - ab.1 : ℤ) : ℚ) + ((b' - ab.2 : ℤ) : ℚ) / 2 = 0 := congrArg Prod.fst hpair
    rw [hbQ, add_zero] at haQ
    have haZ : a' = ab.1 := by
      have : a' - ab.1 = 0 := by exact_mod_cast haQ
      omega
    exact Prod.ext haZ hbZ
  · rw [show θL = α from if_neg h1] at heqL
    let p1 : ℚ × ℚ := (((a' - ab.1 : ℤ) : ℚ), ((b' - ab.2 : ℤ) : ℚ))
    have h0 : (0 : L) = (p1.1 : L) + (p1.2 : L) * α := by
      dsimp only [p1]
      rw [Rat.cast_intCast, Rat.cast_intCast]
      exact heqL.symm
    have h0' : (0 : L) = ((0 : ℚ) : L) + ((0 : ℚ) : L) * α := by simp
    have hpair : p1 = (0, 0) := (huniq 0).unique h0 h0'
    have hbZ : b' = ab.2 := by
      have h1 : ((b' - ab.2 : ℤ) : ℚ) = 0 := congrArg Prod.snd hpair
      have : b' - ab.2 = 0 := by exact_mod_cast h1
      omega
    have haZ : a' = ab.1 := by
      have h1 : ((a' - ab.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst hpair
      have : a' - ab.1 = 0 := by exact_mod_cast h1
      omega
    exact Prod.ext haZ hbZ

-- ### Part 4: Kronecker Quadratic Dirichlet Character & Prime Splitting Law

private noncomputable def jacobiMulChar (m : ℕ) : DirichletCharacter ℤ m where
  toFun a := if IsUnit a then jacobiSym (a.val : ℤ) m else 0
  map_one' := by
    by_cases hm : m = 1
    · subst hm
      simp [jacobiSym.one_right]
    · simp only [isUnit_one, if_true]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have : NeZero m := ⟨hm0⟩
        have h1 : (1 : ZMod m).val = 1 := ZMod.val_one_eq_one_mod m ▸ Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.cast_one, jacobiSym.one_left]
  map_mul' a b := by
    by_cases ha : IsUnit a
    · by_cases hb : IsUnit b
      · have hab : IsUnit (a * b) := ha.mul hb
        simp only [ha, hb, hab, if_true]
        rw [← jacobiSym.mul_left]
        apply jacobiSym.mod_left'
        cases m with
        | zero => simp
        | succ k =>
          have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
          rw [ZMod.val_mul]
          norm_cast
          exact Nat.mod_mod _ _
      · have hab : ¬ IsUnit (a * b) := fun h => hb (isUnit_of_mul_isUnit_right h)
        simp [hb, hab]
    · have hab : ¬ IsUnit (a * b) := fun h => ha (isUnit_of_mul_isUnit_left h)
      simp [ha, hab]
  map_nonunit' a ha := by simp [ha]

private lemma jacobiMulChar_sq_eq_one {m : ℕ} (hm : Odd m) :
    jacobiMulChar m ^ 2 = 1 := by
  ext a
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  have ha : IsUnit (a : ZMod m) := a.isUnit
  change (if IsUnit (a : ZMod m) then jacobiSym ((a : ZMod m).val : ℤ) m else 0) ^ 2 = 1
  rw [if_pos ha]
  have hcop : Nat.Coprime (a : ZMod m).val m := by
    cases m with
    | zero => exact absurd hm (by decide)
    | succ k => exact (ZMod.isUnit_iff_coprime (a : ZMod (k + 1)).val (k + 1)).mp (by simp [ha])
  have hne : jacobiSym ((a : ZMod m).val : ℤ) m ≠ 0 := by
    intro h0
    have hgcd := ((jacobiSym.eq_zero_iff).mp h0).2
    have : Nat.gcd (a : ZMod m).val m = 1 := hcop
    have : ((a : ZMod m).val : ℤ).gcd m = 1 := by simpa [Int.gcd] using this
    omega
  rcases jacobiSym.trichotomy ((a : ZMod m).val : ℤ) m with h | h | h
  · exact absurd h hne
  · rw [h]; norm_num
  · rw [h]; norm_num

private lemma jacobiMulChar_apply_nat {m : ℕ} (hm : Odd m) (a : ℕ) :
    jacobiMulChar m (a : ZMod m) = jacobiSym (a : ℤ) m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have : NeZero m := ⟨hm0⟩
  by_cases hu : IsUnit (a : ZMod m)
  · have hdef : jacobiMulChar m (a : ZMod m) = jacobiSym ((a : ZMod m).val : ℤ) m := by
      dsimp only [jacobiMulChar]
      exact if_pos hu
    rw [hdef]
    apply jacobiSym.mod_left'
    rw [ZMod.val_natCast]
    exact_mod_cast Nat.mod_mod a m
  · have hdef : jacobiMulChar m (a : ZMod m) = 0 := by
      dsimp only [jacobiMulChar]
      exact if_neg hu
    rw [hdef]
    symm
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hm0, ?_⟩
    have hncop : ¬ Nat.Coprime a m := by
      rwa [← ZMod.isUnit_iff_coprime]
    change (a : ℤ).gcd m ≠ 1
    simpa [Int.gcd, Nat.Coprime] using hncop

private lemma exists_kronecker_char (d : ℤ) (_hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hsqf : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d)) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N),
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧
      (∀ (p : ℕ) [Fact p.Prime],
        if p = 2 then
          if d % 4 = 1 then
            χ (2 : ZMod N) = if d % 8 = 1 then 1 else -1
          else
            χ (2 : ZMod N) = 0
        else
          χ (p : ZMod N) = (legendreSym p d : ℂ)) := by
  have hd_not0 : d % 4 ≠ 0 := fun h0 => hsqf 2 Nat.prime_two (by omega)
  have liftC : ∀ {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℤ N),
      ψ ^ 2 = 1 → (∃ a : ZMod N, ψ a = -1) →
      let χ : DirichletCharacter ℂ N := ψ.ringHomComp (Int.castRingHom ℂ)
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ∀ n : ℕ, χ (n : ZMod N) = (ψ (n : ZMod N) : ℂ) := by
    intro N _ ψ hsq ⟨a, ha⟩
    refine ⟨?_, ?_, fun n => rfl⟩
    · intro h1
      have hval := congrArg (fun f : DirichletCharacter ℂ N => f a) h1
      change ((ψ a : ℤ) : ℂ) = (1 : DirichletCharacter ℂ N) a at hval
      rw [ha, Int.cast_neg, Int.cast_one] at hval
      by_cases hua : IsUnit a
      · rw [MulChar.one_apply hua] at hval; norm_num at hval
      · rw [MulChar.map_nonunit _ hua] at hval; norm_num at hval
    · ext x
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
      change ((ψ (x : ZMod N) : ℤ) : ℂ) ^ 2 = 1
      have hx := congrArg (fun f : DirichletCharacter ℤ N => f (x : ZMod N)) hsq
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hx
      rw [← Int.cast_pow, hx, Int.cast_one]
  have jacobi_exists_neg : ∀ {m : ℕ}, Odd m → 1 < m →
      (∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ m) → ∃ a : ZMod m, jacobiMulChar m a = -1 := by
    intro m hm h1m hmsqf
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd h1m.ne'
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2; rcases hm with ⟨k, hk⟩; omega
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one (F := ZMod q)
      (by rw [ZMod.ringChar_zmod_n]; exact hq_ne2)
    have hq2 : ¬ q ^ 2 ∣ m := hmsqf q hq
    obtain ⟨m', hm'⟩ := hqm
    have hm'_ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm'; omega
    have : NeZero m' := ⟨hm'_ne⟩
    have hcop : Nat.Coprime q m' := by
      rw [hq.coprime_iff_not_dvd]
      intro hd; apply hq2; rw [hm']; rcases hd with ⟨t, rfl⟩; exact ⟨t, by ring⟩
    obtain ⟨aN, haq, ham'⟩ := Nat.chineseRemainder hcop r.val 1
    refine ⟨(aN : ZMod m), ?_⟩
    rw [jacobiMulChar_apply_nat hm aN, hm', jacobiSym.mul_right]
    have h1 : jacobiSym (aN : ℤ) q = -1 := by
      rw [jacobiSym.mod_left' (show (aN : ℤ) % (q : ℤ) = (r.val : ℤ) % (q : ℤ) by exact_mod_cast haq)]
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
      simpa using hr
    have h2 : jacobiSym (aN : ℤ) m' = 1 := by
      rw [jacobiSym.mod_left' (show (aN : ℤ) % (m' : ℤ) = (1 : ℤ) % (m' : ℤ) by exact_mod_cast ham')]
      exact jacobiSym.one_left m'
    rw [h1, h2, mul_one]
  have jacobi_rec : ∀ (e : ℤ) (he_odd : Odd e.natAbs) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2),
      jacobiSym (p : ℤ) e.natAbs =
        (if e % 4 = 3 then ZMod.χ₄ (p : ZMod 4) else 1) * legendreSym p e := by
    intro e he_odd p hp hp2
    have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
    have hp13 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, hk⟩; omega
    have hmod : e.natAbs % 4 = 1 ∨ e.natAbs % 4 = 3 := by rcases he_odd with ⟨k, hk⟩; omega
    have hqr_val : jacobiSym (p : ℤ) e.natAbs =
        (if e.natAbs % 4 = 3 then ZMod.χ₄ (p : ZMod 4) else 1) * legendreSym p (e.natAbs : ℤ) := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      rcases hmod with h1 | h3
      · rw [if_neg (by omega), one_mul]
        exact jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd h1
      · rw [if_pos h3]
        rcases hp13 with hp1 | hp3
        · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul]
          exact jacobiSym.quadratic_reciprocity_one_mod_four hp1 he_odd
        · rw [ZMod.χ₄_nat_three_mod_four hp3, neg_one_mul]
          exact jacobiSym.quadratic_reciprocity_three_mod_four hp3 h3
    rw [hqr_val]
    by_cases he0 : 0 ≤ e
    · have he_eq : (e.natAbs : ℤ) = e := Int.natAbs_of_nonneg he0
      rw [he_eq]
      have : (e.natAbs % 4 = 3) ↔ (e % 4 = 3) := by omega
      simp [this]
    · push Not at he0
      have he_eq : (e.natAbs : ℤ) = -e := by omega
      rw [he_eq, show -e = (-1 : ℤ) * e by ring, legendreSym.mul, legendreSym.at_neg_one hp2]
      have h4sq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
        rcases hp13 with hp1 | hp3
        · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul]
        · rw [ZMod.χ₄_nat_three_mod_four hp3]; norm_num
      rcases hmod with h1 | h3
      · have he3 : e % 4 = 3 := by omega
        rw [if_neg (by omega), if_pos he3, one_mul]
      · have he1 : e % 4 = 1 := by omega
        rw [if_pos h3, if_neg (by omega), one_mul, ← mul_assoc, h4sq, one_mul]
  have hd_cases : d % 4 = 1 ∨ d % 4 = 3 ∨ d % 4 = 2 := by
    have := Int.emod_nonneg d (by norm_num : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 4)
    omega
  rcases hd_cases with hd1_4 | hd3_4 | hd2_4
  · have hodd : Odd d.natAbs := by
      have : d % 2 = 1 := by omega
      exact Int.odd_iff.mpr this |> Int.natAbs_odd.mpr
    have hgt1 : 1 < d.natAbs := by omega
    have : NeZero d.natAbs := ⟨by omega⟩
    let ψ : DirichletCharacter ℤ d.natAbs := jacobiMulChar d.natAbs
    have hsq : ψ ^ 2 = 1 := jacobiMulChar_sq_eq_one hodd
    have hmsqf : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ d.natAbs := fun q hq hdvd =>
      hsqf q hq (Int.natCast_dvd.mpr (by simpa [Int.natAbs_pow] using hdvd))
    obtain ⟨hne1, hχsq, hχnat⟩ := liftC ψ hsq (jacobi_exists_neg hodd hgt1 hmsqf)
    refine ⟨d.natAbs, inferInstance, ψ.ringHomComp (Int.castRingHom ℂ), hne1, hχsq, fun p hp => ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl, if_pos hd1_4]
      have h2eq : (2 : ZMod d.natAbs) = ((2 : ℕ) : ZMod d.natAbs) := by norm_cast
      rw [h2eq, hχnat 2]
      dsimp only [ψ]
      rw [jacobiMulChar_apply_nat hodd 2, Nat.cast_ofNat, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hodd2 : d.natAbs % 2 = 1 := Nat.odd_iff.mp hodd
      have h8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
      rcases h8 with h8 | h8
      · have hna : d.natAbs % 8 = 1 ∨ d.natAbs % 8 = 7 := by omega
        simp [hodd2, h8, hna]
      · have hna : ¬ (d.natAbs % 8 = 1 ∨ d.natAbs % 8 = 7) := by omega
        simp [hodd2, h8, hna]
    · rw [if_neg hp2, hχnat p]
      dsimp only [ψ]
      rw [jacobiMulChar_apply_nat hodd p, jacobi_rec d hodd p hp2, if_neg (by omega), one_mul]
  · have hodd : Odd d.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    have : NeZero (4 * d.natAbs) := ⟨by have := hodd.pos; omega⟩
    let ψ : DirichletCharacter ℤ (4 * d.natAbs) :=
      DirichletCharacter.changeLevel (dvd_mul_right 4 d.natAbs) ZMod.χ₄ *
        DirichletCharacter.changeLevel (dvd_mul_left d.natAbs 4) (jacobiMulChar d.natAbs)
    have hsq : ψ ^ 2 = 1 := by
      dsimp only [ψ]
      rw [mul_pow, ← map_pow, ← map_pow, jacobiMulChar_sq_eq_one hodd]
      have h4sq : ZMod.χ₄ ^ 2 = 1 := by
        ext x; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]; fin_cases x <;> decide
      rw [h4sq, map_one, map_one, mul_one]
    have hneg : ∃ a : ZMod (4 * d.natAbs), ψ a = -1 := by
      have hcop : Nat.Coprime 4 d.natAbs := by
        rcases hodd with ⟨k, hk⟩
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
      obtain ⟨aN, ha4, had⟩ := Nat.chineseRemainder hcop 3 1
      refine ⟨(aN : ZMod (4 * d.natAbs)), ?_⟩
      have ha_cop : IsCoprime (aN : ℤ) ((4 * d.natAbs : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_right
          (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ha4]; decide)
          (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, had]; simp))
      dsimp only [ψ]
      rw [MulChar.mul_apply,
        show (aN : ZMod (4 * d.natAbs)) = ((aN : ℤ) : ZMod (4 * d.natAbs)) by simp,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right 4 d.natAbs) ha_cop,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_left d.natAbs 4) ha_cop]
      simp only [Int.cast_natCast, jacobiMulChar_apply_nat hodd]
      have h1 : ZMod.χ₄ (aN : ZMod 4) = -1 := ZMod.χ₄_nat_three_mod_four ha4
      have h2 : jacobiSym (aN : ℤ) d.natAbs = 1 := by
        rw [jacobiSym.mod_left' (show (aN : ℤ) % (d.natAbs : ℤ) = (1 : ℤ) % (d.natAbs : ℤ) by exact_mod_cast had),
          jacobiSym.one_left]
      rw [h1, h2, mul_one]
    obtain ⟨hne1, hχsq, hχnat⟩ := liftC ψ hsq hneg
    refine ⟨4 * d.natAbs, inferInstance, ψ.ringHomComp (Int.castRingHom ℂ), hne1, hχsq, fun p hp => ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl, if_neg (by omega)]
      have h2eq : (2 : ZMod (4 * d.natAbs)) = ((2 : ℕ) : ZMod (4 * d.natAbs)) := by norm_cast
      rw [h2eq, hχnat 2]
      have hnu : ¬ IsUnit ((2 : ℕ) : ZMod (4 * d.natAbs)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have h2 : (2 : ℕ) ∣ Nat.gcd 2 (4 * d.natAbs) := Nat.dvd_gcd dvd_rfl (by omega)
        rw [hcop] at h2; omega
      rw [ψ.map_nonunit hnu, Int.cast_zero]
    · rw [if_neg hp2, hχnat p]
      by_cases hpd : p ∣ d.natAbs
      · have hnu : ¬ IsUnit (p : ZMod (4 * d.natAbs)) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hdvd : p ∣ Nat.gcd p (4 * d.natAbs) := Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hpd 4)
          rw [hcop] at hdvd; exact hp.out.not_dvd_one hdvd
        rw [ψ.map_nonunit hnu, Int.cast_zero]
        have h0 : (d : ZMod p) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact Int.natCast_dvd.mpr hpd
        rw [(legendreSym.eq_zero_iff p d).mpr h0, Int.cast_zero]
      · have hp_cop : IsCoprime (p : ℤ) ((4 * d.natAbs : ℕ) : ℤ) := by
          apply Nat.isCoprime_iff_coprime.mpr
          refine Nat.Coprime.mul_right ?_ (hp.out.coprime_iff_not_dvd.mpr hpd)
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact (hp.out.coprime_iff_not_dvd.mpr
            (by intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))).pow_right 2
        dsimp only [ψ]
        rw [MulChar.mul_apply,
          show (p : ZMod (4 * d.natAbs)) = ((p : ℤ) : ZMod (4 * d.natAbs)) by simp,
          DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right 4 d.natAbs) hp_cop,
          DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_left d.natAbs 4) hp_cop]
        simp only [Int.cast_natCast, jacobiMulChar_apply_nat hodd]
        rw [jacobi_rec d hodd p hp2, if_pos hd3_4, ← mul_assoc]
        have h4sq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
          have hp_odd := hp.out.odd_of_ne_two hp2
          have hp13 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, hk⟩; omega
          rcases hp13 with hp1 | hp3
          · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul]
          · rw [ZMod.χ₄_nat_three_mod_four hp3]; norm_num
        rw [h4sq, one_mul]
  · set e : ℤ := d / 2
    have hde : d = 2 * e := by omega
    have he_odd : Odd e.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    have : NeZero (8 * e.natAbs) := ⟨by have := he_odd.pos; omega⟩
    let base8 : DirichletCharacter ℤ 8 := if e % 4 = 1 then ZMod.χ₈ else ZMod.χ₈'
    let ψ : DirichletCharacter ℤ (8 * e.natAbs) :=
      DirichletCharacter.changeLevel (dvd_mul_right 8 e.natAbs) base8 *
        DirichletCharacter.changeLevel (dvd_mul_left e.natAbs 8) (jacobiMulChar e.natAbs)
    have hbase8_sq : base8 ^ 2 = 1 := by
      dsimp only [base8]; split_ifs
      · ext x; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]; fin_cases x <;> decide
      · ext x; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]; fin_cases x <;> decide
    have hsq : ψ ^ 2 = 1 := by
      dsimp only [ψ]
      rw [mul_pow, ← map_pow, ← map_pow, hbase8_sq, jacobiMulChar_sq_eq_one he_odd, map_one, map_one, mul_one]
    have hneg : ∃ a : ZMod (8 * e.natAbs), ψ a = -1 := by
      have hcop : Nat.Coprime 8 e.natAbs := by
        rcases he_odd with ⟨k, hk⟩
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
      obtain ⟨aN, ha8, hae⟩ := Nat.chineseRemainder hcop 5 1
      refine ⟨(aN : ZMod (8 * e.natAbs)), ?_⟩
      have ha_cop : IsCoprime (aN : ℤ) ((8 * e.natAbs : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_right
          (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ha8]; decide)
          (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hae]; simp))
      dsimp only [ψ]
      rw [MulChar.mul_apply,
        show (aN : ZMod (8 * e.natAbs)) = ((aN : ℤ) : ZMod (8 * e.natAbs)) by simp,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right 8 e.natAbs) ha_cop,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_left e.natAbs 8) ha_cop]
      simp only [Int.cast_natCast, jacobiMulChar_apply_nat he_odd]
      have h1 : base8 (aN : ZMod 8) = -1 := by
        have ha8' : aN % 8 = 5 := ha8
        dsimp only [base8]
        split_ifs
        · rw [ZMod.χ₈_nat_mod_eight, ha8']; decide
        · rw [ZMod.χ₈'_nat_eq_if_mod_eight, show aN % 2 = 1 by omega, ha8']; norm_num
      have h2 : jacobiSym (aN : ℤ) e.natAbs = 1 := by
        rw [jacobiSym.mod_left' (show (aN : ℤ) % (e.natAbs : ℤ) = (1 : ℤ) % (e.natAbs : ℤ) by exact_mod_cast hae),
          jacobiSym.one_left]
      rw [h1, h2, mul_one]
    obtain ⟨hne1, hχsq, hχnat⟩ := liftC ψ hsq hneg
    refine ⟨8 * e.natAbs, inferInstance, ψ.ringHomComp (Int.castRingHom ℂ), hne1, hχsq, fun p hp => ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl, if_neg (by omega)]
      have h2eq : (2 : ZMod (8 * e.natAbs)) = ((2 : ℕ) : ZMod (8 * e.natAbs)) := by norm_cast
      rw [h2eq, hχnat 2]
      have hnu : ¬ IsUnit ((2 : ℕ) : ZMod (8 * e.natAbs)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have h2 : (2 : ℕ) ∣ Nat.gcd 2 (8 * e.natAbs) := Nat.dvd_gcd dvd_rfl (by omega)
        rw [hcop] at h2; omega
      rw [ψ.map_nonunit hnu, Int.cast_zero]
    · rw [if_neg hp2, hχnat p]
      by_cases hpe : p ∣ e.natAbs
      · have hnu : ¬ IsUnit (p : ZMod (8 * e.natAbs)) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hdvd : p ∣ Nat.gcd p (8 * e.natAbs) := Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hpe 8)
          rw [hcop] at hdvd; exact hp.out.not_dvd_one hdvd
        rw [ψ.map_nonunit hnu, Int.cast_zero]
        have h0 : (d : ZMod p) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hde]
          exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpe) 2
        rw [(legendreSym.eq_zero_iff p d).mpr h0, Int.cast_zero]
      · have hp_cop : IsCoprime (p : ℤ) ((8 * e.natAbs : ℕ) : ℤ) := by
          apply Nat.isCoprime_iff_coprime.mpr
          refine Nat.Coprime.mul_right ?_ (hp.out.coprime_iff_not_dvd.mpr hpe)
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          exact (hp.out.coprime_iff_not_dvd.mpr
            (by intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))).pow_right 3
        dsimp only [ψ]
        rw [MulChar.mul_apply,
          show (p : ZMod (8 * e.natAbs)) = ((p : ℤ) : ZMod (8 * e.natAbs)) by simp,
          DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right 8 e.natAbs) hp_cop,
          DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_left e.natAbs 8) hp_cop]
        simp only [Int.cast_natCast, jacobiMulChar_apply_nat he_odd]
        rw [hde, legendreSym.mul, legendreSym.at_two hp2, jacobi_rec e he_odd p hp2]
        have he13 : e % 4 = 1 ∨ e % 4 = 3 := by
          have := Int.emod_nonneg e (by norm_num : (4 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos e (by norm_num : (0 : ℤ) < 4)
          omega
        dsimp only [base8]
        rcases he13 with he1 | he3
        · rw [if_pos he1, if_neg (by omega), one_mul]
        · rw [if_neg (by omega), if_pos he3]
          have h8' : ZMod.χ₈' (p : ZMod 8) = ZMod.χ₄ (p : ZMod 4) * ZMod.χ₈ (p : ZMod 8) := by
            simpa using ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (p : ℤ)
          rw [h8']
          have h4sq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
            have hp_odd := hp.out.odd_of_ne_two hp2
            have hp13 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, hk⟩; omega
            rcases hp13 with hp1 | hp3
            · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul]
            · rw [ZMod.χ₄_nat_three_mod_four hp3]; norm_num
          push_cast
          have h4sqC : (ZMod.χ₄ (p : ZMod 4) : ℂ) * (ZMod.χ₄ (p : ZMod 4) : ℂ) = 1 := by exact_mod_cast h4sq
          linear_combination (ZMod.χ₈ (p : ZMod 8) : ℂ) * (legendreSym p e : ℂ) * h4sqC

-- ### Part 5: Prime Ideal Splitting in `𝓞 L` & Ideal Norm Count = `1 ⍟ χ_D`

private lemma prime_splitting_quad {L : Type} [Field L] [NumberField L]
    {d : ℤ} {b₀ c₀ : ℤ} (hb₀ : b₀ = if d % 4 = 1 then -1 else 0)
    (hc₀ : c₀ = if d % 4 = 1 then (1 - d) / 4 else -d)
    (θ : 𝓞 L) (hθ_poly : θ ^ 2 + (b₀ : 𝓞 L) * θ + (c₀ : 𝓞 L) = 0)
    (hθ_basis : ∀ w : 𝓞 L, ∃! ab : ℤ × ℤ, w = (ab.1 : 𝓞 L) + (ab.2 : 𝓞 L) * θ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχp : ∀ (p : ℕ) [Fact p.Prime],
      if p = 2 then
        if d % 4 = 1 then χ (2 : ZMod N) = if d % 8 = 1 then 1 else -1 else χ (2 : ZMod N) = 0
      else χ (p : ZMod N) = (legendreSym p d : ℂ))
    (p : ℕ) (hp : p.Prime) :
    let pO : Ideal (𝓞 L) := Ideal.span {(p : 𝓞 L)}
    (χ (p : ZMod N) = 1 →
      ∃ P₁ P₂ : Ideal (𝓞 L), P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₁ ≠ P₂ ∧
        Ideal.absNorm P₁ = p ∧ Ideal.absNorm P₂ = p ∧ pO = P₁ * P₂) ∧
    (χ (p : ZMod N) = -1 →
      pO.IsMaximal ∧ Ideal.absNorm pO = p ^ 2) ∧
    (χ (p : ZMod N) = 0 →
      ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ Ideal.absNorm P = p ∧ pO = P ^ 2) := by
  intro pO
  have : Fact p.Prime := ⟨hp⟩
  -- Build the quotient isomorphism 𝓞 L ⧸ pO ≃+* (ZMod p)[X] ⧸ (fbar)
  let fbar : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 + Polynomial.C (b₀ : ZMod p) * Polynomial.X + Polynomial.C (c₀ : ZMod p)
  have h1 : (Polynomial.C (b₀ : ZMod p) * Polynomial.X).natDegree < (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hle : (Polynomial.C (b₀ : ZMod p) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    omega
  have h2 : (Polynomial.C (c₀ : ZMod p) : Polynomial (ZMod p)).natDegree <
      (Polynomial.X ^ 2 + Polynomial.C (b₀ : ZMod p) * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1,
      Polynomial.natDegree_X_pow]
    norm_num
  have hfbar_mon : fbar.Monic :=
    ((Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree h1)).add_of_left
      (Polynomial.degree_lt_degree h2)
  have hfbar_deg : fbar.natDegree = 2 := by
    dsimp only [fbar]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  -- Helper: RingHom from 𝓞 L →+* ZMod p for each root r of fbar
  have mk_hom : ∀ r : ZMod p, fbar.eval r = 0 →
      ∃ φ : 𝓞 L →+* ZMod p, Function.Surjective φ ∧
        φ θ = r ∧ ∀ w : 𝓞 L, φ w = 0 ↔ w ∈ Ideal.span {(p : 𝓞 L), θ - (r.val : 𝓞 L)} := by
    intro r hr
    let φFun : 𝓞 L → ZMod p := fun w =>
      let ab := (hθ_basis w).choose
      (ab.1 : ZMod p) + (ab.2 : ZMod p) * r
    have hφ_ab : ∀ a b : ℤ, φFun ((a : 𝓞 L) + (b : 𝓞 L) * θ) = (a : ZMod p) + (b : ZMod p) * r := by
      intro a b
      dsimp only [φFun]
      have hch := (hθ_basis ((a : 𝓞 L) + (b : 𝓞 L) * θ)).choose_spec
      have heq := hch.2 (a, b) rfl
      rw [← heq]
    have hφ_add : ∀ w₁ w₂ : 𝓞 L, φFun (w₁ + w₂) = φFun w₁ + φFun w₂ := by
      intro w₁ w₂
      obtain ⟨⟨a₁, b₁⟩, h₁, _⟩ := hθ_basis w₁
      obtain ⟨⟨a₂, b₂⟩, h₂, _⟩ := hθ_basis w₂
      rw [h₁, h₂, show ((a₁ : 𝓞 L) + (b₁ : 𝓞 L) * θ) + ((a₂ : 𝓞 L) + (b₂ : 𝓞 L) * θ) =
        (((a₁ + a₂ : ℤ) : 𝓞 L) + ((b₁ + b₂ : ℤ) : 𝓞 L) * θ) by push_cast; ring,
        hφ_ab, hφ_ab, hφ_ab]
      push_cast; ring
    have hφ_mul : ∀ w₁ w₂ : 𝓞 L, φFun (w₁ * w₂) = φFun w₁ * φFun w₂ := by
      intro w₁ w₂
      obtain ⟨⟨a₁, b₁⟩, h₁, _⟩ := hθ_basis w₁
      obtain ⟨⟨a₂, b₂⟩, h₂, _⟩ := hθ_basis w₂
      have hθsq : θ ^ 2 = -((b₀ : 𝓞 L) * θ) - (c₀ : 𝓞 L) := by linear_combination hθ_poly
      have hprod : ((a₁ : 𝓞 L) + (b₁ : 𝓞 L) * θ) * ((a₂ : 𝓞 L) + (b₂ : 𝓞 L) * θ) =
          (((a₁ * a₂ - b₁ * b₂ * c₀ : ℤ) : 𝓞 L) + ((a₁ * b₂ + b₁ * a₂ - b₁ * b₂ * b₀ : ℤ) : 𝓞 L) * θ) := by
        push_cast; linear_combination (b₁ : 𝓞 L) * (b₂ : 𝓞 L) * hθsq
      rw [h₁, h₂, hprod, hφ_ab, hφ_ab, hφ_ab]
      have hr2 : r ^ 2 + (b₀ : ZMod p) * r + (c₀ : ZMod p) = 0 := by
        simpa [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] using hr
      push_cast
      linear_combination -(b₁ : ZMod p) * (b₂ : ZMod p) * hr2
    let φ : 𝓞 L →+* ZMod p :=
      { toFun := φFun
        map_one' := by simpa using hφ_ab 1 0
        map_mul' := hφ_mul
        map_zero' := by simpa using hφ_ab 0 0
        map_add' := hφ_add }
    have hsurj : Function.Surjective φ := fun z =>
      ⟨(z.val : 𝓞 L), by
        have h := hφ_ab (z.val : ℤ) 0
        simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        simpa using h⟩
    have hφθ : φ θ = r := by
      have h := hφ_ab 0 1
      simpa [φ] using h
    refine ⟨φ, hsurj, hφθ, fun w => ?_⟩
    constructor
    · intro h0
      obtain ⟨⟨a, b⟩, rfl, _⟩ := hθ_basis w
      have h0' : (a : ZMod p) + (b : ZMod p) * r = 0 := by
        simpa [φ, hφ_ab] using h0
      have hdvd : (p : ℤ) ∣ (a + b * (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using h0'
      obtain ⟨k, hk⟩ := hdvd
      have hw_eq : (a : 𝓞 L) + (b : 𝓞 L) * θ =
          (k : 𝓞 L) * (p : 𝓞 L) + (b : 𝓞 L) * (θ - (r.val : 𝓞 L)) := by
        have hkO : (a : 𝓞 L) + (b : 𝓞 L) * (r.val : 𝓞 L) = (p : 𝓞 L) * (k : 𝓞 L) := by
          exact_mod_cast hk
        linear_combination hkO
      rw [hw_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · intro hw
      have hker : Ideal.span {(p : 𝓞 L), θ - (r.val : 𝓞 L)} ≤ RingHom.ker φ := by
        rw [Ideal.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · change φ (p : 𝓞 L) = 0; simp
        · change φ (θ - (r.val : 𝓞 L)) = 0; simp [hφθ]
      exact hker hw
  -- Helper: absNorm of pO is p^2
  have hpO_norm : Ideal.absNorm pO = p ^ 2 := by
    have hcard : Nat.card (𝓞 L ⧸ pO) = p ^ 2 := by
      let toZ : 𝓞 L → ZMod p × ZMod p := fun w =>
        let ab := (hθ_basis w).choose
        ((ab.1 : ZMod p), (ab.2 : ZMod p))
      have htoZ_wd : ∀ w₁ w₂ : 𝓞 L, (Submodule.quotientRel pO) w₁ w₂ → toZ w₁ = toZ w₂ := by
        intro w₁ w₂ hrel
        rw [Submodule.quotientRel_def] at hrel
        rw [Ideal.mem_span_singleton] at hrel
        obtain ⟨q, hq⟩ := hrel
        obtain ⟨⟨a₁, b₁⟩, h₁, _⟩ := hθ_basis w₁
        obtain ⟨⟨a₂, b₂⟩, h₂, _⟩ := hθ_basis w₂
        obtain ⟨⟨qa, qb⟩, hq', _⟩ := hθ_basis q
        have hdiff : w₁ - w₂ = (((p : ℤ) * qa : ℤ) : 𝓞 L) + (((p : ℤ) * qb : ℤ) : 𝓞 L) * θ := by
          rw [hq, hq']; push_cast; ring
        have hdiff2 : w₁ - w₂ = ((a₁ - a₂ : ℤ) : 𝓞 L) + ((b₁ - b₂ : ℤ) : 𝓞 L) * θ := by
          rw [h₁, h₂]; push_cast; ring
        have hpair : (a₁ - a₂, b₁ - b₂) = ((p : ℤ) * qa, (p : ℤ) * qb) :=
          (hθ_basis (w₁ - w₂)).unique hdiff2 hdiff
        have ha : a₁ - a₂ = p * qa := congrArg Prod.fst hpair
        have hb : b₁ - b₂ = p * qb := congrArg Prod.snd hpair
        have hch1 := (hθ_basis w₁).choose_spec.2 (a₁, b₁) h₁
        have hch2 := (hθ_basis w₂).choose_spec.2 (a₂, b₂) h₂
        dsimp only [toZ]
        rw [← hch1, ← hch2]
        ext
        · rw [← sub_eq_zero, ← Int.cast_sub, ha]; simp
        · rw [← sub_eq_zero, ← Int.cast_sub, hb]; simp
      let e : (𝓞 L ⧸ pO) ≃ ZMod p × ZMod p :=
        { toFun := fun q => Quotient.liftOn' q toZ htoZ_wd
          invFun := fun z => Ideal.Quotient.mk pO ((z.1.val : 𝓞 L) + (z.2.val : 𝓞 L) * θ)
          left_inv := fun wbar => by
            obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective wbar
            obtain ⟨⟨a, b⟩, hw, _⟩ := hθ_basis w
            have hch := (hθ_basis w).choose_spec.2 (a, b) hw
            change Ideal.Quotient.mk pO (((toZ w).1.val : 𝓞 L) + ((toZ w).2.val : 𝓞 L) * θ) =
              Ideal.Quotient.mk pO w
            dsimp only [toZ]
            rw [← hch, hw, Ideal.Quotient.eq, Ideal.mem_span_singleton]
            have ha : (p : ℤ) ∣ ((a : ZMod p).val : ℤ) - a := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
            have hb : (p : ℤ) ∣ ((b : ZMod p).val : ℤ) - b := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
            obtain ⟨ka, hka⟩ := ha
            obtain ⟨kb, hkb⟩ := hb
            refine ⟨(ka : 𝓞 L) + (kb : 𝓞 L) * θ, ?_⟩
            have hkaO : (((a : ZMod p).val : ℤ) : 𝓞 L) - (a : 𝓞 L) = (p : 𝓞 L) * (ka : 𝓞 L) := by
              exact_mod_cast hka
            have hkbO : (((b : ZMod p).val : ℤ) : 𝓞 L) - (b : 𝓞 L) = (p : 𝓞 L) * (kb : 𝓞 L) := by
              exact_mod_cast hkb
            have hkaO' : ((a : ZMod p).val : 𝓞 L) - (a : 𝓞 L) = (p : 𝓞 L) * (ka : 𝓞 L) := by simpa using hkaO
            have hkbO' : ((b : ZMod p).val : 𝓞 L) - (b : 𝓞 L) = (p : 𝓞 L) * (kb : 𝓞 L) := by simpa using hkbO
            linear_combination hkaO' + hkbO' * θ
          right_inv := fun ⟨z₁, z₂⟩ => by
            have hch := (hθ_basis (((z₁.val : ℤ) : 𝓞 L) + ((z₂.val : ℤ) : 𝓞 L) * θ)).choose_spec.2
              (z₁.val, z₂.val) rfl
            change toZ ((z₁.val : 𝓞 L) + (z₂.val : 𝓞 L) * θ) = (z₁, z₂)
            have hcast : ((z₁.val : 𝓞 L) + (z₂.val : 𝓞 L) * θ) =
                (((z₁.val : ℤ) : 𝓞 L) + ((z₂.val : ℤ) : 𝓞 L) * θ) := by simp
            dsimp only [toZ]
            rw [hcast, ← hch]
            ext <;> simp }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, sq]
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hcard]
  -- Helper: compute discriminant of fbar mod p and relate roots to χ(p)
  have hfbar_roots :
      (χ (p : ZMod N) = 1 → ∃ r₁ r₂ : ZMod p, r₁ ≠ r₂ ∧ fbar.eval r₁ = 0 ∧ fbar.eval r₂ = 0 ∧
        (r₁ + r₂ = -(b₀ : ZMod p)) ∧ r₁ * r₂ = (c₀ : ZMod p)) ∧
      (χ (p : ZMod N) = -1 → ∀ r : ZMod p, fbar.eval r ≠ 0) ∧
      (χ (p : ZMod N) = 0 → ∃ r : ZMod p, fbar.eval r = 0 ∧ 2 * r = -(b₀ : ZMod p) ∧ r ^ 2 = (c₀ : ZMod p)) := by
    have hχ_val := hχp p
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl] at hχ_val
      have h2eqN : ((2 : ℕ) : ZMod N) = (2 : ZMod N) := by norm_cast
      have hneg1_2 : ((-1 : ℤ) : ZMod 2) = (1 : ZMod 2) := by
        rw [Int.cast_neg, Int.cast_one]; exact CharTwo.neg_eq 1
      by_cases hd1 : d % 4 = 1
      · rw [if_pos hd1] at hχ_val
        have hb : (b₀ : ZMod 2) = 1 := by rw [hb₀, if_pos hd1]; exact hneg1_2
        have h8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
        rcases h8 with h8 | h8
        · rw [if_pos h8] at hχ_val
          have hc : (c₀ : ZMod 2) = 0 := by
            rw [hc₀, if_pos hd1, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
          refine ⟨fun _ => ⟨0, 1, zero_ne_one, ?_, ?_, ?_, ?_⟩,
            fun h => by rw [h2eqN, hχ_val] at h; norm_num at h,
            fun h => by rw [h2eqN, hχ_val] at h; norm_num at h⟩
          · simp [fbar, hb, hc]
          · simp only [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, hb, hc, one_pow, mul_one, add_zero]
            exact CharTwo.add_self_eq_zero (1 : ZMod 2)
          · rw [hb, zero_add, CharTwo.neg_eq]
          · rw [hc, zero_mul]
        · rw [if_neg (by omega)] at hχ_val
          have hc : (c₀ : ZMod 2) = 1 := by
            rw [hc₀, if_pos hd1]
            have hdvd : (2 : ℤ) ∣ ((1 - d) / 4 - 1) := by omega
            have h0 : (((1 - d) / 4 - 1 : ℤ) : ZMod 2) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
            push_cast at h0
            exact sub_eq_zero.mp h0
          refine ⟨fun h => by rw [h2eqN, hχ_val] at h; norm_num at h,
            fun _ r => ?_,
            fun h => by rw [h2eqN, hχ_val] at h; norm_num at h⟩
          have hr01 : r = 0 ∨ r = 1 := by
            have := r.val_lt
            by_cases h0 : r.val = 0
            · left; exact (ZMod.natCast_zmod_val r).symm.trans (by rw [h0]; rfl)
            · right; have h1 : r.val = 1 := by omega
              exact (ZMod.natCast_zmod_val r).symm.trans (by rw [h1]; rfl)
          rcases hr01 with rfl | rfl
          · simp [fbar, hb, hc]
          · simp only [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, hb, hc, one_pow, mul_one]
            rw [CharTwo.add_self_eq_zero, zero_add]
            exact one_ne_zero
      · rw [if_neg hd1] at hχ_val
        have hb : (b₀ : ZMod 2) = 0 := by rw [hb₀, if_neg hd1]; simp
        have hc : (c₀ : ZMod 2) = (d : ZMod 2) := by
          rw [hc₀, if_neg hd1]; simp [CharTwo.neg_eq]
        have hdz_sq : (d : ZMod 2) ^ 2 = (d : ZMod 2) := by
          have h01 : (d : ZMod 2) = 0 ∨ (d : ZMod 2) = 1 := by
            have := (d : ZMod 2).val_lt
            by_cases h0 : (d : ZMod 2).val = 0
            · left; exact (ZMod.natCast_zmod_val _).symm.trans (by rw [h0]; rfl)
            · right; have h1 : (d : ZMod 2).val = 1 := by omega
              exact (ZMod.natCast_zmod_val _).symm.trans (by rw [h1]; rfl)
          rcases h01 with h | h <;> rw [h] <;> simp
        refine ⟨fun h => by rw [h2eqN, hχ_val] at h; norm_num at h,
          fun h => by rw [h2eqN, hχ_val] at h; norm_num at h,
          fun _ => ⟨(d : ZMod 2), ?_, ?_, by rw [hc, hdz_sq]⟩⟩
        · simp only [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, hb, hc, zero_mul, add_zero, hdz_sq]
          exact CharTwo.add_self_eq_zero _
        · rw [hb, neg_zero]
          have h20 : (2 : ZMod 2) = 0 := rfl
          rw [h20, zero_mul]
    · rw [if_neg hp2] at hχ_val
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have h4ne : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
      -- Discriminant of fbar is b₀^2 - 4 c₀ = d (if d%4=1) or 4d (if d%4≠1)
      have hdisc_sq : ∀ x : ZMod p, (2 * x + (b₀ : ZMod p)) ^ 2 =
          4 * fbar.eval x + (if d % 4 = 1 then (d : ZMod p) else 4 * (d : ZMod p)) := by
        intro x
        simp only [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hb₀, hc₀]
        split_ifs with h1
        · have hdiv : (4 : ℤ) * ((1 - d) / 4) = 1 - d := Int.mul_ediv_cancel' (by omega)
          have hdivp : (4 : ZMod p) * (((1 - d) / 4 : ℤ) : ZMod p) = 1 - (d : ZMod p) := by
            simpa using congrArg (fun z : ℤ => (z : ZMod p)) hdiv
          push_cast; linear_combination -hdivp
        · push_cast; ring
      refine ⟨?_, ?_, ?_⟩
      · intro h1
        have hleg1 : legendreSym p d = 1 := by exact_mod_cast hχ_val.symm.trans h1
        have hne0 : (d : ZMod p) ≠ 0 := fun h0 => by
          have := (legendreSym.eq_zero_iff p d).mpr h0; omega
        have hsq : IsSquare (d : ZMod p) := (legendreSym.eq_one_iff p hne0).mp hleg1
        obtain ⟨t, ht⟩ := hsq
        let u : ZMod p := if d % 4 = 1 then t else 2 * t
        have hu2 : u ^ 2 = if d % 4 = 1 then (d : ZMod p) else 4 * (d : ZMod p) := by
          dsimp only [u]
          split_ifs
          · rw [sq, ← ht]
          · rw [mul_pow, show t ^ 2 = t * t from sq t, ← ht]; ring
        have hu_ne0 : u ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at hu2
          split_ifs at hu2
          · exact hne0 hu2.symm
          · exact mul_ne_zero h4ne hne0 hu2.symm
        let r₁ : ZMod p := (-(b₀ : ZMod p) + u) * (2 : ZMod p)⁻¹
        let r₂ : ZMod p := (-(b₀ : ZMod p) - u) * (2 : ZMod p)⁻¹
        have h2r₁ : 2 * r₁ + (b₀ : ZMod p) = u := by
          dsimp only [r₁]; rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]; ring
        have h2r₂ : 2 * r₂ + (b₀ : ZMod p) = -u := by
          dsimp only [r₂]; rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]; ring
        refine ⟨r₁, r₂, ?_, ?_, ?_, ?_, ?_⟩
        · intro heq
          have h12 : u = -u := h2r₁.symm.trans ((congrArg (fun z => 2 * z + (b₀ : ZMod p)) heq).trans h2r₂)
          have h2u : 2 * u = 0 := by linear_combination h12
          exact mul_ne_zero h2ne hu_ne0 h2u
        · have h := hdisc_sq r₁
          rw [h2r₁, hu2] at h
          apply mul_left_cancel₀ h4ne
          rw [mul_zero]; linear_combination -h
        · have h := hdisc_sq r₂
          rw [h2r₂, neg_sq, hu2] at h
          apply mul_left_cancel₀ h4ne
          rw [mul_zero]; linear_combination -h
        · apply mul_left_cancel₀ h2ne
          linear_combination h2r₁ + h2r₂
        · apply mul_left_cancel₀ h4ne
          have h12 : (2 * r₁ + (b₀ : ZMod p)) * (2 * r₂ + (b₀ : ZMod p)) = -u ^ 2 := by
            rw [h2r₁, h2r₂]; ring
          have hsum : r₁ + r₂ = -(b₀ : ZMod p) := by
            apply mul_left_cancel₀ h2ne; linear_combination h2r₁ + h2r₂
          have hdiff : (b₀ : ZMod p) ^ 2 - u ^ 2 = 4 * (c₀ : ZMod p) := by
            rw [hu2, hb₀, hc₀]
            split_ifs with h1
            · have hdiv : (4 : ℤ) * ((1 - d) / 4) = 1 - d := Int.mul_ediv_cancel' (by omega)
              have hdivp : (4 : ZMod p) * (((1 - d) / 4 : ℤ) : ZMod p) = 1 - (d : ZMod p) := by
                simpa using congrArg (fun z : ℤ => (z : ZMod p)) hdiv
              push_cast; linear_combination -hdivp
            · push_cast; ring
          linear_combination h12 - 2 * (b₀ : ZMod p) * hsum + hdiff
      · intro hm1 r hr
        have hlegm1 : legendreSym p d = -1 := by exact_mod_cast hχ_val.symm.trans hm1
        have hnsq : ¬ IsSquare (d : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hlegm1
        have hsq := hdisc_sq r
        rw [hr, mul_zero, zero_add] at hsq
        apply hnsq
        split_ifs at hsq
        · exact ⟨2 * r + (b₀ : ZMod p), by linear_combination -hsq⟩
        · refine ⟨(2 * r + (b₀ : ZMod p)) * (2 : ZMod p)⁻¹, ?_⟩
          apply mul_left_cancel₀ h4ne
          have hinv : (4 : ZMod p) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) = 1 := by
            calc (4 : ZMod p) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹)
                = (2 * (2 : ZMod p)⁻¹) * (2 * (2 : ZMod p)⁻¹) := by ring
              _ = 1 * 1 := by rw [mul_inv_cancel₀ h2ne]
              _ = 1 := one_mul 1
          linear_combination -hsq - (2 * r + (b₀ : ZMod p)) ^ 2 * hinv
      · intro h0
        have hleg0 : legendreSym p d = 0 := by exact_mod_cast hχ_val.symm.trans h0
        have hd0p : (d : ZMod p) = 0 := (legendreSym.eq_zero_iff p d).mp hleg0
        let r : ZMod p := -(b₀ : ZMod p) * (2 : ZMod p)⁻¹
        have h2r : 2 * r = -(b₀ : ZMod p) := by
          dsimp only [r]; rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
        have h4c : (b₀ : ZMod p) ^ 2 = 4 * (c₀ : ZMod p) := by
          rw [hb₀, hc₀]
          split_ifs with h1
          · have hdiv : (4 : ℤ) * ((1 - d) / 4) = 1 - d := Int.mul_ediv_cancel' (by omega)
            have hdivp : (4 : ZMod p) * (((1 - d) / 4 : ℤ) : ZMod p) = 1 - (d : ZMod p) := by
              simpa using congrArg (fun z : ℤ => (z : ZMod p)) hdiv
            push_cast; linear_combination -hdivp + hd0p
          · push_cast; linear_combination 4 * hd0p
        have hr2 : r ^ 2 = (c₀ : ZMod p) := by
          apply mul_left_cancel₀ h4ne
          linear_combination (2 * r - (b₀ : ZMod p)) * h2r + h4c
        refine ⟨r, ?_, h2r, hr2⟩
        simp only [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination r * h2r - hr2
  -- Helper: from a surjective hom φ : 𝓞 L →+* ZMod p, its kernel is maximal of absNorm p
  have ker_max_norm : ∀ (φ : 𝓞 L →+* ZMod p), Function.Surjective φ →
      (RingHom.ker φ).IsMaximal ∧ Ideal.absNorm (RingHom.ker φ) = p := by
    intro φ hsurj
    let e := RingHom.quotientKerEquivOfSurjective hsurj
    refine ⟨Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
      (e.toMulEquiv.isField (Field.toIsField (ZMod p))), ?_⟩
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv, Nat.card_zmod]
  -- Assemble the 3 splitting cases
  refine ⟨?_, ?_, ?_⟩
  · -- SPLIT
    intro h1
    obtain ⟨r₁, r₂, hne, hr₁, hr₂, hsum, hprod⟩ := hfbar_roots.1 h1
    obtain ⟨φ₁, hsurj₁, hφ₁θ, hker₁⟩ := mk_hom r₁ hr₁
    obtain ⟨φ₂, hsurj₂, hφ₂θ, hker₂⟩ := mk_hom r₂ hr₂
    let P₁ := RingHom.ker φ₁
    let P₂ := RingHom.ker φ₂
    have ⟨hP₁m, hP₁n⟩ := ker_max_norm φ₁ hsurj₁
    have ⟨hP₂m, hP₂n⟩ := ker_max_norm φ₂ hsurj₂
    have hP₁_eq : P₁ = Ideal.span {(p : 𝓞 L), θ - (r₁.val : 𝓞 L)} := by ext w; exact hker₁ w
    have hP₂_eq : P₂ = Ideal.span {(p : 𝓞 L), θ - (r₂.val : 𝓞 L)} := by ext w; exact hker₂ w
    have hPne : P₁ ≠ P₂ := by
      intro heq
      have hmem : θ - (r₁.val : 𝓞 L) ∈ P₂ := by
        rw [← heq, hP₁_eq]; exact Ideal.subset_span (by simp)
      have h0 : φ₂ (θ - (r₁.val : 𝓞 L)) = 0 := hmem
      simp only [map_sub, hφ₂θ, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at h0
      exact hne h0.symm
    have hmul_le : P₁ * P₂ ≤ pO := by
      rw [hP₁_eq, hP₂_eq, Ideal.span_mul_span]
      rw [Ideal.span_le]
      rintro x ⟨u, hu, v, hv, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · -- (θ - r₁)(θ - r₂) = θ² - (r₁+r₂)θ + r₁r₂ ≡ θ² + b₀θ + c₀ = 0 (mod p)
        have hs : (p : ℤ) ∣ ((r₁.val : ℤ) + (r₂.val : ℤ) + b₀) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination hsum
        have hp_c : (p : ℤ) ∣ ((r₁.val : ℤ) * (r₂.val : ℤ) - c₀) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination hprod
        obtain ⟨ks, hks⟩ := hs
        obtain ⟨kp, hkp⟩ := hp_c
        change (θ - (r₁.val : 𝓞 L)) * (θ - (r₂.val : 𝓞 L)) ∈ Ideal.span {(p : 𝓞 L)}
        rw [Ideal.mem_span_singleton]
        refine ⟨-(ks : 𝓞 L) * θ + (kp : 𝓞 L), ?_⟩
        have hksO : (r₁.val : 𝓞 L) + (r₂.val : 𝓞 L) + (b₀ : 𝓞 L) = (p : 𝓞 L) * (ks : 𝓞 L) := by
          exact_mod_cast hks
        have hkpO : (r₁.val : 𝓞 L) * (r₂.val : 𝓞 L) - (c₀ : 𝓞 L) = (p : 𝓞 L) * (kp : 𝓞 L) := by
          exact_mod_cast hkp
        linear_combination hθ_poly - θ * hksO + hkpO
    have hpO_eq : pO = P₁ * P₂ := by
      have hcop : IsCoprime P₁ P₂ :=
        Ideal.isCoprime_iff_sup_eq.mpr (IsMaximal.coprime_of_ne hP₁m hP₂m hPne)
      have hle1 : pO ≤ P₁ := by rw [hP₁_eq]; exact Ideal.span_mono (by simp)
      have hle2 : pO ≤ P₂ := by rw [hP₂_eq]; exact Ideal.span_mono (by simp)
      have hpO_le : pO ≤ P₁ * P₂ := by
        rw [Ideal.mul_eq_inf_of_isCoprime hcop]; exact le_inf hle1 hle2
      exact le_antisymm hpO_le hmul_le
    exact ⟨P₁, P₂, hP₁m, hP₂m, hPne, hP₁n, hP₂n, hpO_eq⟩
  · -- INERT
    intro hm1
    have hnoroot := hfbar_roots.2.1 hm1
    refine ⟨?_, hpO_norm⟩
    -- Show 𝓞 L ⧸ pO is a field by proving every nonzero element a + b θ mod p is invertible!
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨?_, mul_comm, ?_⟩
    · refine ⟨0, 1, ?_⟩
      intro h01
      have h1mem : (1 : 𝓞 L) ∈ pO := Ideal.Quotient.eq_zero_iff_mem.mp h01.symm
      have : pO = ⊤ := Ideal.eq_top_of_isUnit_mem pO h1mem isUnit_one
      rw [this, Ideal.absNorm_top] at hpO_norm
      have := hp.two_le; nlinarith
    · intro xbar hxne
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      obtain ⟨⟨a, b⟩, rfl, _⟩ := hθ_basis w
      set aZ : ZMod p := (a : ZMod p)
      set bZ : ZMod p := (b : ZMod p)
      have hnorm_ne : aZ ^ 2 - (b₀ : ZMod p) * aZ * bZ + (c₀ : ZMod p) * bZ ^ 2 ≠ 0 := by
        intro h0
        by_cases hb0 : bZ = 0
        · rw [hb0] at h0
          have ha0 : aZ = 0 := by
            have : aZ ^ 2 = 0 := by linear_combination h0
            exact eq_zero_of_pow_eq_zero this
          apply hxne
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          obtain ⟨ka, hka⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
          obtain ⟨kb, hkb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
          refine ⟨(ka : 𝓞 L) + (kb : 𝓞 L) * θ, ?_⟩
          have hkaO : (a : 𝓞 L) = (p : 𝓞 L) * (ka : 𝓞 L) := by exact_mod_cast hka
          have hkbO : (b : 𝓞 L) = (p : 𝓞 L) * (kb : 𝓞 L) := by exact_mod_cast hkb
          linear_combination hkaO + hkbO * θ
        · apply hnoroot (-aZ * bZ⁻¹)
          simp only [fbar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          apply mul_left_cancel₀ (pow_ne_zero 2 hb0)
          have hbi : bZ ^ 2 * (bZ⁻¹ ^ 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]
          have hbi1 : bZ * bZ⁻¹ = 1 := mul_inv_cancel₀ hb0
          linear_combination h0 + aZ ^ 2 * hbi - (b₀ : ZMod p) * aZ * bZ * hbi1
      set uZ : ZMod p := (aZ ^ 2 - (b₀ : ZMod p) * aZ * bZ + (c₀ : ZMod p) * bZ ^ 2)⁻¹
      -- Inverse of a + b θ is uZ * ((a - b₀ b) - b θ)
      let inv_a : ℤ := ((uZ * (aZ - (b₀ : ZMod p) * bZ)).val : ℤ)
      let inv_b : ℤ := ((uZ * (-bZ)).val : ℤ)
      refine ⟨Ideal.Quotient.mk pO ((inv_a : 𝓞 L) + (inv_b : 𝓞 L) * θ), ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk pO), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hθsq : θ ^ 2 = -((b₀ : 𝓞 L) * θ) - (c₀ : 𝓞 L) := by linear_combination hθ_poly
      have hprod_eq : ((a : 𝓞 L) + (b : 𝓞 L) * θ) * ((inv_a : 𝓞 L) + (inv_b : 𝓞 L) * θ) - 1 =
          (((a * inv_a - b * inv_b * c₀ - 1 : ℤ) : 𝓞 L) +
            ((a * inv_b + b * inv_a - b * inv_b * b₀ : ℤ) : 𝓞 L) * θ) := by
        push_cast; linear_combination (b : 𝓞 L) * (inv_b : 𝓞 L) * hθsq
      have h1_dvd : (p : ℤ) ∣ (a * inv_a - b * inv_b * c₀ - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hia : (inv_a : ZMod p) = uZ * (aZ - (b₀ : ZMod p) * bZ) := by
          dsimp only [inv_a]; simp
        have hib : (inv_b : ZMod p) = uZ * (-bZ) := by
          dsimp only [inv_b]; simp
        push_cast
        rw [hia, hib]
        have hu : (aZ ^ 2 - (b₀ : ZMod p) * aZ * bZ + (c₀ : ZMod p) * bZ ^ 2) * uZ = 1 :=
          mul_inv_cancel₀ hnorm_ne
        linear_combination hu
      have h2_dvd : (p : ℤ) ∣ (a * inv_b + b * inv_a - b * inv_b * b₀) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hia : (inv_a : ZMod p) = uZ * (aZ - (b₀ : ZMod p) * bZ) := by
          dsimp only [inv_a]; simp
        have hib : (inv_b : ZMod p) = uZ * (-bZ) := by
          dsimp only [inv_b]; simp
        push_cast
        rw [hia, hib]
        ring
      obtain ⟨k₁, hk₁⟩ := h1_dvd
      obtain ⟨k₂, hk₂⟩ := h2_dvd
      refine ⟨(k₁ : 𝓞 L) + (k₂ : 𝓞 L) * θ, ?_⟩
      rw [hprod_eq]
      have hk₁O : ((a * inv_a - b * inv_b * c₀ - 1 : ℤ) : 𝓞 L) = (p : 𝓞 L) * (k₁ : 𝓞 L) := by exact_mod_cast hk₁
      have hk₂O : ((a * inv_b + b * inv_a - b * inv_b * b₀ : ℤ) : 𝓞 L) = (p : 𝓞 L) * (k₂ : 𝓞 L) := by exact_mod_cast hk₂
      linear_combination hk₁O + hk₂O * θ
  · -- RAMIFIED
    intro h0
    obtain ⟨r, hr, h2r, hr2⟩ := hfbar_roots.2.2 h0
    obtain ⟨φ, hsurj, hφθ, hker⟩ := mk_hom r hr
    let P := RingHom.ker φ
    have ⟨hPm, hPn⟩ := ker_max_norm φ hsurj
    have hP_eq : P = Ideal.span {(p : 𝓞 L), θ - (r.val : 𝓞 L)} := by ext w; exact hker w
    have hP2_le : P ^ 2 ≤ pO := by
      rw [sq, hP_eq, Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨u, hu, v, hv, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hs : (p : ℤ) ∣ (2 * (r.val : ℤ) + b₀) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination h2r
        have hc : (p : ℤ) ∣ ((r.val : ℤ) ^ 2 - c₀) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination hr2
        obtain ⟨ks, hks⟩ := hs
        obtain ⟨kc, hkc⟩ := hc
        change (θ - (r.val : 𝓞 L)) * (θ - (r.val : 𝓞 L)) ∈ Ideal.span {(p : 𝓞 L)}
        rw [Ideal.mem_span_singleton]
        refine ⟨-(ks : 𝓞 L) * θ + (kc : 𝓞 L), ?_⟩
        have hksO : 2 * (r.val : 𝓞 L) + (b₀ : 𝓞 L) = (p : 𝓞 L) * (ks : 𝓞 L) := by exact_mod_cast hks
        have hkcO : (r.val : 𝓞 L) ^ 2 - (c₀ : 𝓞 L) = (p : 𝓞 L) * (kc : 𝓞 L) := by exact_mod_cast hkc
        linear_combination hθ_poly - θ * hksO + hkcO
    -- Since P² ≤ pO and both have absNorm p² (and pO ≠ ⊥), P² = pO!
    have hpO_ne : pO ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hpO_norm
      exact (pow_ne_zero 2 hp.ne_zero) hpO_norm.symm
    have hP2_eq : pO = P ^ 2 := by
      have hdvd : pO ∣ P ^ 2 := Ideal.dvd_iff_le.mpr hP2_le
      obtain ⟨J, hJ⟩ := hdvd
      have hnorm : Ideal.absNorm (P ^ 2) = p ^ 2 := by rw [map_pow, hPn]
      rw [hJ, map_mul, hpO_norm] at hnorm
      have hJn : Ideal.absNorm J = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using hnorm)
      have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJn
      rw [hJ, hJtop, Ideal.mul_top]
    exact ⟨P, hPm, hPn, hP2_eq⟩

private lemma ideal_coprime_of_absNorm_coprime {L : Type} [Field L] [NumberField L]
    {I J : Ideal (𝓞 L)} (hcop : Nat.Coprime (Ideal.absNorm I) (Ideal.absNorm J)) :
    IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  apply Ideal.absNorm_eq_one_iff.mp
  have h1 : Ideal.absNorm (I ⊔ J) ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le le_sup_left
  have h2 : Ideal.absNorm (I ⊔ J) ∣ Ideal.absNorm J :=
    Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h1 h2)

private lemma ideal_card_mul_of_coprime (L : Type) [Field L] [NumberField L]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = m} *
      Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  have hmem_abs : ∀ I : Ideal (𝓞 L), (Ideal.absNorm I : 𝓞 L) ∈ I := Ideal.absNorm_mem
  let mO : Ideal (𝓞 L) := Ideal.span {(m : 𝓞 L)}
  let nO : Ideal (𝓞 L) := Ideal.span {(n : 𝓞 L)}
  have hmn_cop : IsCoprime mO nO := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨(u : 𝓞 L) * (m : 𝓞 L), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      (v : 𝓞 L) * (n : 𝓞 L), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    exact_mod_cast huv
  have hspan_le : ∀ K : Ideal (𝓞 L), Ideal.absNorm K = m * n → mO * nO ≤ K := by
    intro K hK
    rw [Ideal.span_mul_span, Set.singleton_mul_singleton, Ideal.span_singleton_le_iff_mem]
    rw [← Nat.cast_mul, ← hK]
    exact hmem_abs K
  have hsplit : ∀ K : Ideal (𝓞 L), Ideal.absNorm K = m * n →
      K = (K ⊔ mO) * (K ⊔ nO) ∧ Ideal.absNorm (K ⊔ mO) = m ∧ Ideal.absNorm (K ⊔ nO) = n := by
    intro K hK
    have hcopK : IsCoprime (K ⊔ mO) (K ⊔ nO) :=
      Ideal.isCoprime_iff_sup_eq.mpr (by
        rw [sup_assoc, ← sup_assoc mO, sup_comm mO K, sup_assoc, Ideal.isCoprime_iff_sup_eq.mp hmn_cop,
          sup_top_eq, sup_top_eq])
    have hmul_eq : (K ⊔ mO) * (K ⊔ nO) = K := by
      apply le_antisymm
      · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
          (sup_le Ideal.mul_le_right (hspan_le K hK))
      · rw [Ideal.mul_eq_inf_of_isCoprime hcopK]; exact le_inf le_sup_left le_sup_left
    have hdvd_m : Ideal.absNorm (K ⊔ mO) ∣ m ^ Module.finrank ℚ L := by
      have h1 : Ideal.absNorm (K ⊔ mO) ∣ Ideal.absNorm mO :=
        Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      have h2 : Ideal.absNorm mO = m ^ Module.finrank ℚ L := by
        rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast]
        simp [NumberField.RingOfIntegers.rank]
      rwa [h2] at h1
    have hdvd_n : Ideal.absNorm (K ⊔ nO) ∣ n ^ Module.finrank ℚ L := by
      have h1 : Ideal.absNorm (K ⊔ nO) ∣ Ideal.absNorm nO :=
        Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      have h2 : Ideal.absNorm nO = n ^ Module.finrank ℚ L := by
        rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast]
        simp [NumberField.RingOfIntegers.rank]
      rwa [h2] at h1
    have hprod : Ideal.absNorm (K ⊔ mO) * Ideal.absNorm (K ⊔ nO) = m * n := by
      rw [← map_mul, hmul_eq, hK]
    have hcop1 : Nat.Coprime (Ideal.absNorm (K ⊔ mO)) n :=
      (hcop.pow_left _).coprime_dvd_left hdvd_m
    have hcop2 : Nat.Coprime (Ideal.absNorm (K ⊔ nO)) m :=
      (hcop.symm.pow_left _).coprime_dvd_left hdvd_n
    have hAm : Ideal.absNorm (K ⊔ mO) ∣ m :=
      hcop1.dvd_of_dvd_mul_right ⟨Ideal.absNorm (K ⊔ nO), hprod.symm⟩
    have hAn : Ideal.absNorm (K ⊔ nO) ∣ n :=
      hcop2.dvd_of_dvd_mul_right ⟨Ideal.absNorm (K ⊔ mO),
        (mul_comm n m).trans (hprod.symm.trans (mul_comm _ _))⟩
    have hAm_eq : Ideal.absNorm (K ⊔ mO) = m := by
      have hle1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hAm
      have hle2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hAn
      have hmpos := Nat.pos_of_ne_zero hm
      have hnpos := Nat.pos_of_ne_zero hn
      by_contra hne
      have hlt : Ideal.absNorm (K ⊔ mO) < m := lt_of_le_of_ne hle1 hne
      have hltp : Ideal.absNorm (K ⊔ mO) * Ideal.absNorm (K ⊔ nO) < m * n :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hle2) (Nat.mul_lt_mul_of_pos_right hlt hnpos)
      omega
    have hAn_eq : Ideal.absNorm (K ⊔ nO) = n := by
      rw [hAm_eq] at hprod
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hprod
    exact ⟨hmul_eq.symm, hAm_eq, hAn_eq⟩
  refine
    { toFun := fun ⟨K, hK⟩ =>
        (⟨K ⊔ mO, (hsplit K hK).2.1⟩, ⟨K ⊔ nO, (hsplit K hK).2.2⟩)
      invFun := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ =>
        ⟨I * J, by rw [map_mul, hI, hJ]⟩
      left_inv := fun ⟨K, hK⟩ => Subtype.ext (hsplit K hK).1.symm
      right_inv := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ => by
        have hI_le_mO : mO ≤ I := by
          rw [Ideal.span_singleton_le_iff_mem, ← hI]; exact hmem_abs I
        have hJ_le_nO : nO ≤ J := by
          rw [Ideal.span_singleton_le_iff_mem, ← hJ]; exact hmem_abs J
        have hJm_cop : J ⊔ mO = ⊤ :=
          eq_top_iff.mpr ((Ideal.isCoprime_iff_sup_eq.mp hmn_cop.symm).ge.trans (sup_le_sup_right hJ_le_nO mO))
        have hIn_cop : I ⊔ nO = ⊤ :=
          eq_top_iff.mpr ((Ideal.isCoprime_iff_sup_eq.mp hmn_cop).ge.trans (sup_le_sup_right hI_le_mO nO))
        have h1 : I * J ⊔ mO = I := by
          apply le_antisymm (sup_le Ideal.mul_le_left hI_le_mO)
          calc I = I * ⊤ := (Ideal.mul_top I).symm
            _ = I * (J ⊔ mO) := by rw [hJm_cop]
            _ = I * J ⊔ I * mO := Ideal.mul_sup _ _ _
            _ ≤ I * J ⊔ mO := sup_le_sup_left Ideal.mul_le_right _
        have h2 : I * J ⊔ nO = J := by
          apply le_antisymm (sup_le Ideal.mul_le_right hJ_le_nO)
          calc J = ⊤ * J := (Ideal.top_mul J).symm
            _ = (I ⊔ nO) * J := by rw [hIn_cop]
            _ = I * J ⊔ nO * J := Ideal.sup_mul _ _ _
            _ ≤ I * J ⊔ nO := sup_le_sup_left Ideal.mul_le_left _
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2) }

private lemma ideal_eq_pow_of_absNorm_prime_pow_one {L : Type} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (_hPm : P.IsMaximal)
    (_hPn : Ideal.absNorm P = p ∨ Ideal.absNorm P = p ^ 2)
    (hpO_dvd : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ → (p : 𝓞 L) ∈ Q → Q = P)
    {I : Ideal (𝓞 L)} {k : ℕ} (hI : Ideal.absNorm I = p ^ k) :
    ∃ e : ℕ, I = P ^ e := by
  have hIne : I ≠ ⊥ := by
    intro h0; rw [h0, Ideal.absNorm_bot] at hI
    exact (pow_ne_zero k hp.ne_zero) hI.symm
  have hfac := Ideal.prod_normalizedFactors_eq_self hIne
  have hallP : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P := by
    intro Q hQ
    have hQp : Q.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ)
    have hQne : Q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ).ne_zero
    have hQdvd : Q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
    have hQnorm : Ideal.absNorm Q ∣ p ^ k := by
      rw [← hI]; exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hQdvd)
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hQnorm
    apply hpO_dvd Q hQp hQne
    have hN_in : (Ideal.absNorm Q : 𝓞 L) ∈ Q := Ideal.absNorm_mem Q
    rw [ha, Nat.cast_pow] at hN_in
    exact hQp.mem_of_pow_mem a hN_in
  have hpow : ∀ s : Multiset (Ideal (𝓞 L)), (∀ Q ∈ s, Q = P) → s.prod = P ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons Q s ih =>
      intro hQs
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', hQs Q (Multiset.mem_cons_self Q s),
        ih (fun R hR => hQs R (Multiset.mem_cons_of_mem hR))]
  exact ⟨(UniqueFactorizationMonoid.normalizedFactors I).card, hfac.symm.trans (hpow _ hallP)⟩

private lemma ideal_eq_pow_mul_pow_of_split {L : Type} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) {P₁ P₂ : Ideal (𝓞 L)}
    (hpO_dvd : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ → (p : 𝓞 L) ∈ Q → Q = P₁ ∨ Q = P₂)
    {I : Ideal (𝓞 L)} {k : ℕ} (hI : Ideal.absNorm I = p ^ k) :
    ∃ e₁ e₂ : ℕ, I = P₁ ^ e₁ * P₂ ^ e₂ := by
  have hIne : I ≠ ⊥ := by
    intro h0; rw [h0, Ideal.absNorm_bot] at hI
    exact (pow_ne_zero k hp.ne_zero) hI.symm
  have hfac := Ideal.prod_normalizedFactors_eq_self hIne
  have hall : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P₁ ∨ Q = P₂ := by
    intro Q hQ
    have hQp : Q.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ)
    have hQne : Q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ).ne_zero
    have hQdvd : Q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
    have hQnorm : Ideal.absNorm Q ∣ p ^ k := by
      rw [← hI]; exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hQdvd)
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hQnorm
    apply hpO_dvd Q hQp hQne
    have hN_in : (Ideal.absNorm Q : 𝓞 L) ∈ Q := Ideal.absNorm_mem Q
    rw [ha, Nat.cast_pow] at hN_in
    exact hQp.mem_of_pow_mem a hN_in
  have hms : ∀ s : Multiset (Ideal (𝓞 L)), (∀ Q ∈ s, Q = P₁ ∨ Q = P₂) →
      ∃ e₁ e₂ : ℕ, s.prod = P₁ ^ e₁ * P₂ ^ e₂ := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _; exact ⟨0, 0, by simp⟩
    | cons Q s ih =>
      intro hQs
      obtain ⟨e₁, e₂, hs⟩ := ih (fun R hR => hQs R (Multiset.mem_cons_of_mem hR))
      rcases hQs Q (Multiset.mem_cons_self Q s) with rfl | rfl
      · refine ⟨e₁ + 1, e₂, ?_⟩
        rw [Multiset.prod_cons, hs, pow_succ']; ring
      · refine ⟨e₁, e₂ + 1, ?_⟩
        rw [Multiset.prod_cons, hs, pow_succ']; ring
  obtain ⟨e₁, e₂, hprod⟩ := hms (UniqueFactorizationMonoid.normalizedFactors I) hall
  exact ⟨e₁, e₂, hfac.symm.trans hprod⟩

private lemma card_ideal_prime_pow_split {L : Type} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) {P₁ P₂ : Ideal (𝓞 L)}
    (hP₁m : P₁.IsMaximal) (hP₂m : P₂.IsMaximal) (hPne : P₁ ≠ P₂)
    (hP₁n : Ideal.absNorm P₁ = p) (hP₂n : Ideal.absNorm P₂ = p)
    (hpO_eq : Ideal.span {(p : 𝓞 L)} = P₁ * P₂) (k : ℕ) :
    Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ k} = k + 1 := by
  have hpO_dvd : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ → (p : 𝓞 L) ∈ Q → Q = P₁ ∨ Q = P₂ := by
    intro Q hQp _ hpQ
    have hle : P₁ * P₂ ≤ Q := hpO_eq ▸ (Ideal.span_singleton_le_iff_mem Q).mpr hpQ
    rcases hQp.mul_le.mp hle with h | h
    · left; exact (hP₁m.eq_of_le hQp.ne_top h).symm
    · right; exact (hP₂m.eq_of_le hQp.ne_top h).symm
  have hP₁_ne_bot : P₁ ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hP₁n; exact hp.ne_zero hP₁n.symm
  rw [← Nat.card_fin (k + 1)]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun j : Fin (k + 1) =>
    ⟨P₁ ^ j.val * P₂ ^ (k - j.val), by
      rw [map_mul, map_pow, map_pow, hP₁n, hP₂n, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.2)]⟩) ⟨?_, ?_⟩
  · intro i j hij
    have heqI : P₁ ^ i.val * P₂ ^ (k - i.val) = P₁ ^ j.val * P₂ ^ (k - j.val) :=
      congrArg Subtype.val hij
    apply Fin.ext
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne hne
    have hle_case : ∀ a b : ℕ, a < b → a ≤ k → b ≤ k →
        P₁ ^ a * P₂ ^ (k - a) = P₁ ^ b * P₂ ^ (k - b) → False := by
      intro a b hab hak hbk heq
      have hP₁_cop : IsCoprime P₁ P₂ :=
        Ideal.isCoprime_iff_sup_eq.mpr (IsMaximal.coprime_of_ne hP₁m hP₂m hPne)
      have hpow_cop : IsCoprime P₁ (P₂ ^ (k - a)) := hP₁_cop.pow_right
      have hP₁_dvd : P₁ ∣ P₂ ^ (k - a) := by
        have h1 : P₁ ^ a * (P₁ ^ (b - a) * P₂ ^ (k - b)) = P₁ ^ a * P₂ ^ (k - a) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab.le, heq]
        have hcancel := mul_left_cancel₀ (pow_ne_zero a hP₁_ne_bot) h1
        have hb1 : 1 ≤ b - a := by omega
        refine ⟨P₁ ^ (b - a - 1) * P₂ ^ (k - b), ?_⟩
        rw [← hcancel, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hb1]
      have hle := Ideal.dvd_iff_le.mp hP₁_dvd
      have htop := Ideal.isCoprime_iff_sup_eq.mp hpow_cop
      rw [sup_eq_left.mpr hle] at htop
      exact hP₁m.ne_top htop
    rcases hlt_or with h | h
    · exact hle_case i.val j.val h (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) heqI
    · exact hle_case j.val i.val h (Nat.le_of_lt_succ j.2) (Nat.le_of_lt_succ i.2) heqI.symm
  · rintro ⟨I, hI⟩
    obtain ⟨e₁, e₂, rfl⟩ := ideal_eq_pow_mul_pow_of_split hp hpO_dvd hI
    have hsum : e₁ + e₂ = k := by
      rw [map_mul, map_pow, map_pow, hP₁n, hP₂n, ← pow_add] at hI
      exact Nat.pow_right_injective hp.two_le hI
    refine ⟨⟨e₁, by omega⟩, Subtype.ext ?_⟩
    change P₁ ^ e₁ * P₂ ^ (k - e₁) = P₁ ^ e₁ * P₂ ^ e₂
    rw [show k - e₁ = e₂ by omega]

private lemma card_ideal_prime_pow_inert {L : Type} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) (hPm : (Ideal.span {(p : 𝓞 L)}).IsMaximal)
    (hPn : Ideal.absNorm (Ideal.span {(p : 𝓞 L)}) = p ^ 2) (k : ℕ) :
    ((Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ k} : ℕ) : ℂ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j := by
  let P := Ideal.span {(p : 𝓞 L)}
  have hpO_dvd : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ → (p : 𝓞 L) ∈ Q → Q = P := fun Q hQp _ hpQ =>
    (hPm.eq_of_le hQp.ne_top ((Ideal.span_singleton_le_iff_mem Q).mpr hpQ)).symm
  by_cases hev : Even k
  · obtain ⟨m, rfl⟩ := hev
    have heq1 : Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ (m + m)} = 1 := by
      have hP_m : Ideal.absNorm (P ^ m) = p ^ (m + m) := by
        rw [map_pow, hPn, ← pow_mul, two_mul]
      let : Unique {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ (m + m)} :=
        { default := ⟨P ^ m, hP_m⟩
          uniq := fun ⟨I, hI⟩ => Subtype.ext <| by
            obtain ⟨e, rfl⟩ := ideal_eq_pow_of_absNorm_prime_pow_one hp hPm (Or.inr hPn) hpO_dvd hI
            rw [map_pow, hPn, ← pow_mul] at hI
            have h2e : 2 * e = m + m := Nat.pow_right_injective hp.two_le hI
            exact congrArg (P ^ ·) (by omega : e = m) }
      exact Nat.card_unique
    rw [heq1, Nat.cast_one]
    clear heq1 hpO_dvd hPm hPn P
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + (m + 1) + 1 = (m + m + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have h1 : (-1 : ℂ) ^ (m + m + 1) = -1 := by
        rw [← two_mul, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℂ) ^ (m + m + 1 + 1) = 1 := by
        rw [show m + m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      rw [h1, h2]; ring
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
    obtain ⟨m, rfl⟩ := hodd
    have hcard0 : Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ (2 * m + 1)} = 0 := by
      have : IsEmpty {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ (2 * m + 1)} :=
        ⟨fun ⟨I, hI⟩ => by
          obtain ⟨e, rfl⟩ := ideal_eq_pow_of_absNorm_prime_pow_one hp hPm (Or.inr hPn) hpO_dvd hI
          rw [map_pow, hPn, ← pow_mul] at hI
          have h2e : 2 * e = 2 * m + 1 := Nat.pow_right_injective hp.two_le hI
          omega⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [hcard0, Nat.cast_zero]
    clear hcard0 hpO_dvd hPm hPn P hev
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have h1 : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have h2 : (-1 : ℂ) ^ (2 * m + 1 + 1 + 1) = -1 := by
        rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [h1, h2]; ring

private lemma card_ideal_prime_pow_ramified {L : Type} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hPm : P.IsMaximal)
    (hPn : Ideal.absNorm P = p) (hpO_eq : Ideal.span {(p : 𝓞 L)} = P ^ 2) (k : ℕ) :
    Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ k} = 1 := by
  have hpO_dvd : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ → (p : 𝓞 L) ∈ Q → Q = P := by
    intro Q hQp _ hpQ
    have hle : P ^ 2 ≤ Q := hpO_eq ▸ (Ideal.span_singleton_le_iff_mem Q).mpr hpQ
    have hP_le : P ≤ Q := by
      rw [sq] at hle
      exact hQp.mul_le.mp hle |>.elim id id
    exact (hPm.eq_of_le hQp.ne_top hP_le).symm
  have hPk : Ideal.absNorm (P ^ k) = p ^ k := by rw [map_pow, hPn]
  let : Unique {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ k} :=
    { default := ⟨P ^ k, hPk⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext <| by
        obtain ⟨e, rfl⟩ := ideal_eq_pow_of_absNorm_prime_pow_one hp hPm (Or.inl hPn) hpO_dvd hI
        rw [map_pow, hPn] at hI
        have hek : e = k := Nat.pow_right_injective hp.two_le hI
        exact congrArg (P ^ ·) hek }
  exact Nat.card_unique

private lemma card_ideal_prime_pow_quad {L : Type} [Field L] [NumberField L]
    {d b₀ c₀ : ℤ} (hb₀ : b₀ = if d % 4 = 1 then -1 else 0)
    (hc₀ : c₀ = if d % 4 = 1 then (1 - d) / 4 else -d)
    (θ : 𝓞 L) (hθ_poly : θ ^ 2 + (b₀ : 𝓞 L) * θ + (c₀ : 𝓞 L) = 0)
    (hθ_basis : ∀ w : 𝓞 L, ∃! ab : ℤ × ℤ, w = (ab.1 : 𝓞 L) + (ab.2 : 𝓞 L) * θ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχsq : χ ^ 2 = 1)
    (hχp : ∀ (p : ℕ) [Fact p.Prime],
      if p = 2 then
        if d % 4 = 1 then χ (2 : ZMod N) = if d % 8 = 1 then 1 else -1 else χ (2 : ZMod N) = 0
      else χ (p : ZMod N) = (legendreSym p d : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ((Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p ^ k} : ℕ) : ℂ) =
      ∑ j ∈ Finset.range (k + 1), (χ (p : ZMod N)) ^ j := by
  have hspl := prime_splitting_quad hb₀ hc₀ θ hθ_poly hθ_basis χ hχp p hp
  have hval : χ (p : ZMod N) = 1 ∨ χ (p : ZMod N) = -1 ∨ χ (p : ZMod N) = 0 := by
    by_cases hu : IsUnit (p : ZMod N)
    · have hsq := congrArg (fun f : DirichletCharacter ℂ N => f (p : ZMod N)) hχsq
      rw [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply hu] at hsq
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (MulChar.map_nonunit χ hu))
  rcases hval with h1 | hm1 | h0
  · obtain ⟨P₁, P₂, hP₁m, hP₂m, hPne, hP₁n, hP₂n, hpO_eq⟩ := hspl.1 h1
    rw [card_ideal_prime_pow_split hp hP₁m hP₂m hPne hP₁n hP₂n hpO_eq k, h1]
    simp
  · obtain ⟨hPm, hPn⟩ := hspl.2.1 hm1
    rw [hm1]
    exact card_ideal_prime_pow_inert hp hPm hPn k
  · obtain ⟨P, hPm, hPn, hpO_eq⟩ := hspl.2.2 h0
    rw [card_ideal_prime_pow_ramified hp hPm hPn hpO_eq k, h0, Nat.cast_one, Finset.sum_range_succ']
    simp

-- ### Part 6: Dedekind Zeta Factorization for Quadratic Fields

private lemma quad_dedekindZeta_factorization (L : Type) [Field L] [NumberField L]
    (h2 : Module.finrank ℚ L = 2) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N),
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧
      ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta L s = riemannZeta s * χ.LFunction s := by
  obtain ⟨d, α, hd0, hd1, hsqf, hα2, huniq⟩ := exists_sqfree_gen_of_finrank_two L h2
  set b₀ : ℤ := if d % 4 = 1 then -1 else 0
  set c₀ : ℤ := if d % 4 = 1 then (1 - d) / 4 else -d
  obtain ⟨θ, hθ_poly, hθ_basis⟩ := ringOfIntegers_quad_basis hd0 hsqf hα2 huniq
  obtain ⟨N, hN, χ, hχne1, hχsq, hχp⟩ := exists_kronecker_char d hd0 hd1 hsqf
  -- Show ideal norm count = (1 ⍟ χ) n for every n ≥ 1 by strong induction + multiplicativity!
  have hcoeff : ∀ n : ℕ, n ≠ 0 →
      ((Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} : ℕ) : ℂ) =
        LSeries.convolution (1 : ℕ → ℂ) (fun k => (χ (k : ZMod N) : ℂ)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst h1
        have hcard1 : Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = 1} = 1 := by
          let : Unique {I : Ideal (𝓞 L) // Ideal.absNorm I = 1} :=
            { default := ⟨⊤, Ideal.absNorm_top⟩
              uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
          exact Nat.card_unique
        rw [hcard1, LSeries.convolution_def]
        simp [Nat.divisorsAntidiagonal_one]
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
        let k := n.factorization p
        have hkpos : 0 < k := hp.factorization_pos_of_dvd hn hpn
        let m := n / p ^ k
        have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
        have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hnm; exact hn hnm
        have hcop : Nat.Coprime (p ^ k) m := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left k
          intro hpm
          have hpk1 : p ^ (k + 1) ∣ n := by
            rw [hnm, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpm
          have hle := (hp.pow_dvd_iff_le_factorization hn).mp hpk1
          omega
        -- Compare both sides as multiplicative functions!
        have hconv_pk : LSeries.convolution (1 : ℕ → ℂ) (fun r => (χ (r : ZMod N) : ℂ)) (p ^ k) =
            ∑ j ∈ Finset.range (k + 1), (χ (p : ZMod N)) ^ j := by
          rw [LSeries.convolution_def]
          dsimp only
          simp only [Pi.one_apply, one_mul]
          rw [Nat.sum_divisorsAntidiagonal' (fun _ b => χ (b : ZMod N))]
          simp only [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk,
            Nat.cast_pow, map_pow]
        have hconv_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
            LSeries.convolution (1 : ℕ → ℂ) (fun r => (χ (r : ZMod N) : ℂ)) (a * b) =
              LSeries.convolution (1 : ℕ → ℂ) (fun r => (χ (r : ZMod N) : ℂ)) a *
              LSeries.convolution (1 : ℕ → ℂ) (fun r => (χ (r : ZMod N) : ℂ)) b := by
          intro a b ha hb hcab
          rw [LSeries.convolution_def]
          dsimp only
          simp only [Pi.one_apply, one_mul]
          rw [Nat.sum_divisorsAntidiagonal' (fun _ x => χ (x : ZMod N)),
            Nat.sum_divisorsAntidiagonal' (fun _ x => χ (x : ZMod N)),
            Nat.sum_divisorsAntidiagonal' (fun _ x => χ (x : ZMod N)),
            Finset.sum_mul_sum, ← Finset.sum_product']
          have hgcd_prod : ∀ x : ℕ, x ∣ a * b → Nat.gcd x a * Nat.gcd x b = x := by
            intro x hxdvd
            have hx0 : x ≠ 0 := fun h0 => mul_ne_zero ha hb (zero_dvd_iff.mp (h0 ▸ hxdvd))
            have hcop_g : Nat.Coprime (Nat.gcd x a) (Nat.gcd x b) :=
              (hcab.coprime_dvd_left (Nat.gcd_dvd_right x a)).coprime_dvd_right (Nat.gcd_dvd_right x b)
            have hd1 : Nat.gcd x a * Nat.gcd x b ∣ x :=
              hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x b)
            set ga := Nat.gcd x a
            set gb := Nat.gcd x b
            have hpos : 0 < ga := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hx0)
            obtain ⟨q, hq⟩ := Nat.gcd_dvd_left x a
            obtain ⟨r, hr⟩ := Nat.gcd_dvd_right x a
            have hqr_cop : Nat.Coprime q r := by
              have hg := Nat.gcd_mul_left ga q r
              rw [← hq, ← hr] at hg
              have : ga * 1 = ga * Nat.gcd q r := by rw [mul_one]; exact hg
              exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
            have hq_dvd_rb : q ∣ r * b := by
              obtain ⟨t, ht⟩ := hxdvd
              refine ⟨t, ?_⟩
              apply Nat.eq_of_mul_eq_mul_left hpos
              calc ga * (r * b) = (ga * r) * b := by ring
                _ = a * b := by rw [← hr]
                _ = x * t := ht
                _ = ga * (q * t) := by rw [hq, mul_assoc]
            have hq_dvd_b : q ∣ b := hqr_cop.dvd_of_dvd_mul_left hq_dvd_rb
            have hq_dvd_gb : q ∣ gb := Nat.dvd_gcd ⟨ga, by rw [mul_comm, ← hq]⟩ hq_dvd_b
            have hd2 : x ∣ ga * gb := by
              calc x = ga * q := hq
                _ ∣ ga * gb := mul_dvd_mul_left ga hq_dvd_gb
            exact Nat.dvd_antisymm hd1 hd2
          refine Finset.sum_bij (fun x _ => (Nat.gcd x a, Nat.gcd x b)) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_product]
            exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x a, ha⟩,
              Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x b, hb⟩⟩
          · intro x hx y hy hxy
            have hx' := hgcd_prod x (Nat.mem_divisors.mp hx).1
            have hy' := hgcd_prod y (Nat.mem_divisors.mp hy).1
            have h1 : Nat.gcd x a = Nat.gcd y a := congrArg Prod.fst hxy
            have h2 : Nat.gcd x b = Nat.gcd y b := congrArg Prod.snd hxy
            rw [← hx', ← hy', h1, h2]
          · rintro ⟨da, db⟩ hmem
            rw [Finset.mem_product] at hmem
            have hda := Nat.mem_divisors.mp hmem.1
            have hdb := Nat.mem_divisors.mp hmem.2
            refine ⟨da * db, Nat.mem_divisors.mpr ⟨mul_dvd_mul hda.1 hdb.1, mul_ne_zero ha hb⟩, ?_⟩
            ext
            · rw [mul_comm, (hcab.symm.coprime_dvd_left hdb.1).gcd_mul_left_cancel, Nat.gcd_eq_left hda.1]
            · rw [(hcab.coprime_dvd_left hda.1).gcd_mul_left_cancel, Nat.gcd_eq_left hdb.1]
          · intro x hx
            have hx' := hgcd_prod x (Nat.mem_divisors.mp hx).1
            conv_lhs => rw [← hx']
            rw [Nat.cast_mul, map_mul]
        have hlt : m < n := by
          have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hkpos.ne'
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          nlinarith
        rw [hnm, ideal_card_mul_of_coprime L (pow_ne_zero k hp.ne_zero) hm0 hcop,
          Nat.cast_mul, card_ideal_prime_pow_quad rfl rfl θ hθ_poly hθ_basis χ hχsq hχp p hp k,
          ih m hlt hm0, ← hconv_pk, ← hconv_mul (p ^ k) m (pow_ne_zero k hp.ne_zero) hm0 hcop]
  refine ⟨N, hN, χ, hχne1, hχsq, fun s hs => ?_⟩
  rw [← LSeries_one_eq_riemannZeta hs, DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)]
  unfold NumberField.dedekindZeta
  exact LSeries_congr (fun {n} hn => hcoeff n hn) s

end Helpers

/-- The classical Riemann Hypothesis for `riemannZeta`: every zero of `ζ(s)` in the critical strip
`0 < Re s < 1` lies on the critical line `Re s = 1 / 2`. -/
def H1 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- The Generalized Riemann Hypothesis for nontrivial quadratic Dirichlet characters: for every
modulus `N ≠ 0` and every `χ : DirichletCharacter ℂ N` with `χ ≠ 1` and `χ ^ 2 = 1`, every zero of
`χ.LFunction` in `0 < Re s < 1` lies on `Re s = 1 / 2`. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ ≠ 1 → χ ^ 2 = 1 → ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1.H1 := by
  intro hRH hQGRH L _ _ _ hdeg
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have h12 : Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 2 := by omega
  rcases h12 with h1 | h2
  · have hZ := dedekindZeta_deg_one L h1
    refine ⟨⟨riemannZeta, hZ⟩, fun Z hZ' s hs0 hs1 hZs => ?_⟩
    have hsne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; linarith
    have heq := eqOn_compl_one_of_eq_on_re_gt_one hZ'.1 hZ.1
      (fun z hz => (hZ'.2 z hz).trans (hZ.2 z hz).symm) s hsne1
    rw [heq] at hZs
    exact hRH s hs0 hs1 hZs
  · obtain ⟨N, hN, χ, hχne1, hχsq, hfac⟩ := quad_dedekindZeta_factorization L h2
    let Z_L : ℂ → ℂ := fun s => riemannZeta s * χ.LFunction s
    have hZ_diff : DifferentiableOn ℂ Z_L {1}ᶜ := fun s hs =>
      ((differentiableAt_riemannZeta hs).mul
        ((DirichletCharacter.differentiable_LFunction hχne1) s)).differentiableWithinAt
    have hZ : ERH.IsDedekindZeta L Z_L := ⟨hZ_diff, fun s hs => (hfac s hs).symm⟩
    refine ⟨⟨Z_L, hZ⟩, fun Z hZ' s hs0 hs1 hZs => ?_⟩
    have hsne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; linarith
    have heq := eqOn_compl_one_of_eq_on_re_gt_one hZ'.1 hZ.1
      (fun z hz => (hZ'.2 z hz).trans (hZ.2 z hz).symm) s hsne1
    rw [heq] at hZs
    rcases mul_eq_zero.mp hZs with hz1 | hz2
    · exact hRH s hs0 hs1 hz1
    · exact hQGRH N χ hχne1 hχsq s hs0 hs1 hz2

end OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1_H1_R1

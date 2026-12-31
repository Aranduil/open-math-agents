import OMAReductions.R_mo_292130_R1
import Mathlib
/-
本文件改编自 https://github.com/dgaz52/manin72 的 Mathproof 和 PaperLib，以及
https://github.com/TauCetiProject/TauCeti 。按 Apache License 2.0 发布。
为本题调整了依赖、定理接口和 Lean 版本，并移植到本项目的 Mathlib。
-/
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

open scoped NumberField

section
open Complex Polynomial Filter Asymptotics Bornology
namespace Differentiable
theorem isConst_of_isBigO_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : f =O[cocompact ℂ] (1 : ℂ → ℝ)) : ∀ z w, f z = f w :=
  hf.apply_eq_apply_of_bounded (hf.continuous.isBounded_range_iff_isBigO.2 hb)
/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
已移植到本题的 Mathlib 版本。
-/
theorem exists_eq_polynomial_eval_of_isBigO_pow {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, rfl⟩ := (hf.exists_eq_const_of_bounded <| hf.continuous.isBounded_range_iff_isBigO.2 <| by
      rw [← Metric.cobounded_eq_cocompact]
      refine hg.trans <| isBigO_of_le _ fun _ ↦ ?_
      simp)
    exact ⟨C c, by simp, by ext; simp⟩
  | succ n ih =>
    have h : (f · - f 0) =O[cobounded ℂ] (· ^ (n + 1)) := by
      refine hg.sub <| (isBigO_const_one ℂ (f 0) _).trans ?_
      simpa using isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le (n + 1))
    have key : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      refine ((isBigO_refl (·⁻¹) _).mul h).congr' ?_ ?_
      all_goals
        filter_upwards [eventually_ne_cobounded (0 : ℂ)]
        grind [dslope_of_ne, slope_def_field]
    obtain ⟨q, hqn, hq⟩ := ih (differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)) key
    refine ⟨X * q + C (f 0), ?_, ?_⟩
    · grw [natDegree_add_C, natDegree_mul_le, natDegree_X_le, hqn, add_comm]
    · ext z
      grind [sub_smul_dslope f 0 z, smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]


end Differentiable
namespace Polynomial
theorem isBigO_cobounded_pow_natDegree (p : Polynomial ℂ) :
    p.eval =O[cobounded ℂ] (· ^ p.natDegree) :=
  isEquivalent_cobounded_leading_monomial.isBigO.trans (isBigO_const_mul_self _ _ _)
end Polynomial
namespace Complex
/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
已移植到本题的 Mathlib 版本。
-/
theorem digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    digamma (s + n) = digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := fun h ↦
      hs (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]
    ring

/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
已移植到本题的 Mathlib 版本。
-/
theorem _root_.HasDerivAt.logDeriv_Gamma {g : ℂ → ℂ} {a s : ℂ} (hg : HasDerivAt g a s)
    (h : ∀ m : ℕ, g s ≠ -(m : ℂ)) :
    logDeriv (fun z ↦ Gamma (g z)) s = a * digamma (g s) := by
  rw [show (fun z ↦ Gamma (g z)) = Gamma ∘ g from rfl,
    logDeriv_comp (differentiableAt_Gamma _ h) hg.differentiableAt, hg.deriv, digamma_def]
  exact mul_comm _ _

end Complex
/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Sébastien Gouëzel,
  Rémy Degenne
已移植到本题的 Mathlib 版本。
-/
theorem Complex.logDeriv_const_cpow {a : ℂ} (ha : a ≠ 0) :
    logDeriv (fun z : ℂ ↦ a ^ z) = fun _ ↦ a.log := by
  ext z
  rw [logDeriv_apply, Complex.deriv_const_cpow (hasDerivAt_id' z).differentiableAt a, deriv_id'', mul_one]
  exact mul_div_cancel_right₀ _ (a.cpow_ne_zero_iff.mpr (Or.inl ha))

@[simp]
theorem Complex.logDeriv_const_cpow_neg {a : ℂ} (ha : a ≠ 0) :
    logDeriv (fun z : ℂ ↦ a ^ (-z)) = fun _ ↦ -a.log := by
  ext z
  have h := logDeriv_comp (f:=fun x : ℂ => a^x) (g:=fun x => -x) (x:=z)
    (by fun_prop (disch := exact Or.inl ha)) (by fun_prop)
  rw [Complex.logDeriv_const_cpow ha,deriv_neg] at h
  simpa using! h


theorem meromorphicOrderAt_const_smul_eq_meromorphicOrderAt {x : ℂ} {f : ℂ → ℂ} {s : ℂ}
    (hs : s ≠ 0) :
    meromorphicOrderAt (s • f) x = meromorphicOrderAt f x :=
  meromorphicOrderAt_smul_of_ne_zero (g:=fun _ => s) (f:=f) analyticAt_const hs
namespace Ring.HasFiniteQuotients
variable {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R] [IsDedekindDomain R] [Module.Free ℤ R]
open scoped nonZeroDivisors
theorem finite_absNorm_eq (B : ℕ) :
    {I : Ideal R | I.absNorm = B}.Finite :=
  (finite_absNorm_le B).subset fun _ h ↦ h.le
theorem finite_absNorm_le₀ (B : ℕ) :
    {I : (Ideal R)⁰ | Ideal.absNorm (I : Ideal R) ≤ B}.Finite :=
  (finite_absNorm_le B).preimage Subtype.val_injective.injOn
end Ring.HasFiniteQuotients
end
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
此处提取并移植适用于当前 Mathlib 的引理，已修改证明和依赖。
-/

-- TauCeti.RingTheory.DedekindDomain.Ideal.Basic
section
section
open scoped nonZeroDivisors
namespace Ideal
section CommSemiring
variable {R R' : Type*} [CommSemiring R] [CommSemiring R']
end CommSemiring
section RingEquivDedekind
variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
end RingEquivDedekind
section Multiplicity
variable {B : Type*} [CommRing B] [IsDedekindDomain B]
end Multiplicity
section NormalizedFactors
variable {B : Type*} [CommRing B] [IsDedekindDomain B]
end NormalizedFactors
section Injective
end Injective
end Ideal
namespace IsDedekindDomain.HeightOneSpectrum
section PrimeIdealPow
variable {R : Type*} [CommRing R] [IsDomain R]
def primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) : (Ideal R)⁰ :=
  ⟨P.asIdeal ^ e, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e P.ne_bot)⟩
@[simp]
theorem coe_primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) :
    (primeIdealPow P e : Ideal R) = P.asIdeal ^ e :=
  (rfl)
@[simp]
theorem primeIdealPow_zero (P : HeightOneSpectrum R) : P.primeIdealPow 0 = 1 :=
  Subtype.ext (by simp)
theorem primeIdealPow_one_injective :
    Function.Injective fun P : HeightOneSpectrum R ↦ primeIdealPow P 1 := fun P Q h ↦
  HeightOneSpectrum.asIdeal_injective
    (by simpa only [coe_primeIdealPow, pow_one] using
      congrArg (Subtype.val : (Ideal R)⁰ → Ideal R) h)
end PrimeIdealPow
theorem primeIdealPow_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) : Function.Injective (primeIdealPow P) := fun m n h ↦
  pow_injective_of_not_isUnit P.prime.not_isUnit P.prime.ne_zero
    (by simpa only [coe_primeIdealPow] using congrArg Subtype.val h)
section Comap
variable {B C : Type*} [CommRing B] [CommRing C]
end Comap
section RingEquivTransport
variable {R R' : Type*} [CommRing R] [CommRing R']
theorem asIdeal_equivOfRingEquiv_symm (e : R ≃+* R') (w : HeightOneSpectrum R') :
    ((equivOfRingEquiv e).symm w).asIdeal = Ideal.comap e w.asIdeal := rfl
end RingEquivTransport
section OfIrreducible
variable {R : Type*} [CommRing R] [DecompositionMonoid R]
end OfIrreducible
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
end IsDedekindDomain.HeightOneSpectrum
namespace Ideal
open _root_.IsDedekindDomain
variable {R : Type*} [CommRing R]
def IsPrimeTo (I : Ideal R) (S : Set (HeightOneSpectrum R)) : Prop :=
  I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I
variable {I J : Ideal R} {S T : Set (HeightOneSpectrum R)}
theorem isPrimeTo_iff : IsPrimeTo I S ↔ I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I := Iff.rfl
theorem IsPrimeTo.ne_bot (h : IsPrimeTo I S) : I ≠ ⊥ := h.1
theorem IsPrimeTo.not_dvd (h : IsPrimeTo I S) {𝔭 : HeightOneSpectrum R} (h𝔭 : 𝔭 ∈ S) :
    ¬ 𝔭.asIdeal ∣ I := h.2 𝔭 h𝔭
theorem IsPrimeTo.mono (hST : S ⊆ T) (h : IsPrimeTo I T) : IsPrimeTo I S :=
  ⟨h.ne_bot, fun _𝔭 h𝔭 ↦ h.not_dvd (hST h𝔭)⟩
variable [IsDedekindDomain R]
theorem eventually_isPrimeTo_compl (hI : I ≠ ⊥) :
    ∀ᶠ S : Finset (HeightOneSpectrum R) in Filter.atTop,
      IsPrimeTo I (S : Set (HeightOneSpectrum R))ᶜ := by
  classical
  have hfinite := Ideal.finite_factors hI
  filter_upwards [Filter.eventually_ge_atTop hfinite.toFinset] with S hS
  rw [isPrimeTo_iff]
  exact ⟨hI, fun P hP hPdvd ↦ hP (hS (hfinite.mem_toFinset.mpr hPdvd))⟩
@[simp]
theorem isPrimeTo_top : IsPrimeTo (⊤ : Ideal R) S := by
  refine ⟨top_ne_bot, fun 𝔭 _ hdvd ↦ 𝔭.prime.not_isUnit ?_⟩
  exact isUnit_of_dvd_one (by simpa [Ideal.one_eq_top] using hdvd)
@[simp]
theorem isPrimeTo_mul_iff : IsPrimeTo (I * J) S ↔ IsPrimeTo I S ∧ IsPrimeTo J S := by
  simp only [IsPrimeTo, ne_eq, Ideal.mul_eq_bot, not_or]
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨⟨h0.1, fun 𝔭 h𝔭 hdvd ↦ h 𝔭 h𝔭 (hdvd.mul_right _)⟩,
    ⟨h0.2, fun 𝔭 h𝔭 hdvd ↦ h 𝔭 h𝔭 (hdvd.mul_left _)⟩⟩, fun ⟨hI, hJ⟩ ↦ ⟨⟨hI.1, hJ.1⟩, ?_⟩⟩
  intro 𝔭 h𝔭 hdvd
  rcases 𝔭.prime.dvd_mul.mp hdvd with h | h
  · exact hI.2 𝔭 h𝔭 h
  · exact hJ.2 𝔭 h𝔭 h
@[simp]
theorem isPrimeTo_asIdeal_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo 𝔭.asIdeal S ↔ 𝔭 ∉ S := by
  refine ⟨fun h h𝔭 ↦ h.not_dvd h𝔭 dvd_rfl, fun h𝔭 ↦ ⟨𝔭.ne_bot, fun 𝔮 h𝔮 hdvd ↦ h𝔭 ?_⟩⟩
  exact HeightOneSpectrum.asIdeal_injective
    ((prime_dvd_prime_iff_eq 𝔮.prime 𝔭.prime).mp hdvd) ▸ h𝔮
theorem IsPrimeTo.induction_on {motive : Ideal R → Prop} (h : IsPrimeTo I S)
    (top : motive ⊤)
    (mul_prime : ∀ (𝔭 : HeightOneSpectrum R) (J : Ideal R), 𝔭 ∉ S →
      IsPrimeTo J S → motive J → motive (𝔭.asIdeal * J)) :
    motive I := by
  revert h
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h ↦ absurd rfl h.ne_bot
  | h₂ x hx => exact fun _ ↦ (Ideal.isUnit_iff.mp hx) ▸ top
  | h₃ J p _ hp ih =>
      intro hprime
      have hJ : IsPrimeTo J S := (isPrimeTo_mul_iff.mp hprime).2
      have hbad : HeightOneSpectrum.ofPrime hp ∉ S :=
        fun h ↦ hprime.2 _ h (dvd_mul_right p J)
      exact mul_prime (HeightOneSpectrum.ofPrime hp) J hbad hJ (ih hJ)
theorem IsPrimeTo.pow (h : IsPrimeTo I S) (n : ℕ) : IsPrimeTo (I ^ n) S := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact isPrimeTo_mul_iff.mpr ⟨ih, h⟩
@[simp]
theorem isPrimeTo_univ_iff : IsPrimeTo I Set.univ ↔ I = ⊤ := by
  refine ⟨fun h ↦ h.induction_on (motive := fun J => J = ⊤) rfl fun 𝔭 _ h𝔭 _ _ ↦ absurd (Set.mem_univ 𝔭) h𝔭, ?_⟩
  rintro rfl
  exact isPrimeTo_top
theorem isPrimeTo_compl_singleton_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo I {𝔭}ᶜ ↔ ∃ n : ℕ, I = 𝔭.asIdeal ^ n := by
  constructor
  · intro h
    refine h.induction_on (motive := fun J => ∃ n : ℕ, J = 𝔭.asIdeal ^ n) ⟨0, by simp⟩ ?_
    rintro 𝔮 J h𝔮 - ⟨n, rfl⟩
    rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at h𝔮
    exact ⟨n + 1, by rw [h𝔮, pow_succ']⟩
  · rintro ⟨n, rfl⟩
    exact (isPrimeTo_asIdeal_iff.mpr (by simp)).pow n
theorem IsPrimeTo.isRelPrime (hI : IsPrimeTo I S) (hJ : IsPrimeTo J Sᶜ) : IsRelPrime I J := by
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors
    (by simpa using hI.ne_bot)).mpr fun d hdI hdJ hd ↦ ?_
  have h𝔭 : HeightOneSpectrum.ofPrime hd ∉ Sᶜ := fun h ↦ hJ.not_dvd h hdJ
  exact hI.not_dvd (Set.notMem_compl_iff.mp h𝔭) hdI
theorem IsPrimeTo.exists_eq_pow_mul {𝔭 : HeightOneSpectrum R} (h : IsPrimeTo I (insert 𝔭 S)ᶜ) :
    ∃ (n : ℕ) (J : Ideal R), IsPrimeTo J Sᶜ ∧ I = 𝔭.asIdeal ^ n * J := by
  have hmax := 𝔭.isMaximal
  obtain ⟨Q, hQsup, heq⟩ := Ideal.eq_prime_pow_mul_coprime h.ne_bot 𝔭.asIdeal
  refine ⟨_, Q, ⟨fun hQ ↦ h.ne_bot (by rw [heq, hQ, Ideal.mul_bot]), fun 𝔮 h𝔮 hdvd ↦ ?_⟩, heq⟩
  
  
  refine h.not_dvd ?_ (by rw [heq]; exact hdvd.mul_left _)
  rw [Set.mem_compl_iff, Set.mem_insert_iff]
  rintro (rfl | h𝔮')
  · exact hmax.ne_top (by rwa [sup_eq_left.mpr (Ideal.le_of_dvd hdvd)] at hQsup)
  · exact h𝔮 h𝔮'
private theorem multiplicity_pow_mul {p J : Ideal R} (hp : p ≠ ⊥) (hJ : ¬ p ∣ J) (n : ℕ) :
    multiplicity p (p ^ n * J) = n := by
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun hdvd ↦ hJ ?_
  rw [pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (by simpa using hp))).mp hdvd
theorem eq_and_eq_of_pow_mul_eq_pow_mul {p : Ideal R} (hp : p ≠ ⊥) {m n : ℕ} {I J : Ideal R}
    (hI : ¬ p ∣ I) (hJ : ¬ p ∣ J) (h : p ^ m * I = p ^ n * J) : m = n ∧ I = J := by
  have hmn : m = n := by
    have hm := multiplicity_pow_mul hp hI m
    rw [h, multiplicity_pow_mul hp hJ n] at hm
    exact hm.symm
  refine ⟨hmn, ?_⟩
  subst hmn
  exact mul_left_cancel₀ (pow_ne_zero _ (by simpa using hp)) h
end Ideal
section DiscreteValuationRing
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
end DiscreteValuationRing
end
end

-- TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
section
namespace IsDedekindDomain.FiniteAdeleRing
open HeightOneSpectrum
open scoped RestrictedProduct
variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]
variable {R K}
@[simp] theorem one_apply (v : HeightOneSpectrum R) : (1 : FiniteAdeleRing R K) v = 1 := rfl
end IsDedekindDomain.FiniteAdeleRing
namespace IsDedekindDomain
open HeightOneSpectrum WithZero Topology
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]
namespace FiniteAdeleRing
end FiniteAdeleRing
end IsDedekindDomain
end

-- TauCeti.RingTheory.Frobenius
section
open nonZeroDivisors
open scoped Pointwise
namespace IsArithFrobAt
variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
  [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S} {σ : G}
theorem ne_bot [FaithfulSMul R S] [Infinite R] (H : IsArithFrobAt R σ Q) : Q ≠ ⊥ := by
  rintro rfl
  have := H.finite_quotient
  rw [Ideal.under_bot] at this
  exact not_finite_iff_infinite.mpr ‹_› (Finite.of_equiv _ (RingEquiv.quotientBot R).toEquiv)
end IsArithFrobAt
namespace Ideal
variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S]
end Ideal
end

-- TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
section
namespace NumberField.RingOfIntegers
variable {K L M : Type*} [Field K] [Field L] [Field M]
@[simp]
theorem mapRingEquiv_symm (e : K ≃+* L) : (mapRingEquiv e).symm = mapRingEquiv e.symm :=
  RingEquiv.ext fun _ ↦ RingOfIntegers.ext rfl
end NumberField.RingOfIntegers
namespace Ideal
open NumberField
variable {K L M : Type*} [Field K] [Field L] [Field M]
@[simp]
theorem comap_mapRingEquiv_eq_bot_iff (I : Ideal (𝓞 L)) (e : K ≃+* L) :
    Ideal.comap (_root_.NumberField.RingOfIntegers.mapRingEquiv e) I = ⊥ ↔ I = ⊥ := by
  rw [← Ideal.map_symm]
  exact Ideal.map_eq_bot_iff_of_injective (_root_.NumberField.RingOfIntegers.mapRingEquiv e).symm.injective
end Ideal
end

-- TauCeti.NumberTheory.NumberField.PrimeIdeal
section
open NumberField Ideal
open scoped NumberField nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
end NumberField
namespace TauCeti.NumberField
variable {K : Type*} [Field K] [NumberField K]
section HeightOne
variable {p : ℕ} [hp : Fact p.Prime]
open IsDedekindDomain
end HeightOne
theorem card_primesOverFinset_le_finrank {p : Ideal ℤ} [p.IsMaximal] :
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card ≤ Module.finrank ℚ K := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹p.IsMaximal› Int.not_isField
  calc
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card = ∑ _q : p.primesOver (𝓞 K), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset]
    _ ≤ ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ => Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q.1 ℤ).ne'
          (Ideal.inertiaDeg_pos q.1 ℤ).ne')
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
    _ = Module.finrank ℚ K := _root_.NumberField.RingOfIntegers.rank K
end TauCeti.NumberField
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
end NumberField
end

-- TauCeti.NumberTheory.NumberField.ResidueDegree
section
open IsDedekindDomain NumberField
open scoped NumberField
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]
noncomputable def rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Ideal.absNorm (Ideal.under ℤ 𝔭.asIdeal)
omit [NumberField K] in
theorem rationalPrimeBelow_def (𝔭 : HeightOneSpectrum (𝓞 K)) :
    rationalPrimeBelow 𝔭 = Ideal.absNorm (Ideal.under ℤ 𝔭.asIdeal) := by
  rw [rationalPrimeBelow]
omit [NumberField K] in
theorem under_eq_span_rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Ideal.under ℤ 𝔭.asIdeal = Ideal.span {(rationalPrimeBelow 𝔭 : ℤ)} := by
  rw [rationalPrimeBelow_def, Int.ideal_span_absNorm_eq_self]
omit [NumberField K] in
theorem prime_rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (rationalPrimeBelow 𝔭).Prime := by
  have : NeZero 𝔭.asIdeal := ⟨𝔭.ne_bot⟩
  exact Nat.absNorm_under_prime 𝔭.asIdeal
theorem absNorm_eq_rationalPrimeBelow_pow (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm 𝔭.asIdeal =
      rationalPrimeBelow 𝔭 ^ Ideal.inertiaDeg 𝔭.asIdeal ℤ :=
  (Ideal.absNorm_pow_inertiaDeg (Ideal.under ℤ 𝔭.asIdeal) 𝔭.asIdeal).symm
theorem card_filter_rationalPrimeBelow_le_finrank (F : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    (F.filter fun 𝔮 ↦ rationalPrimeBelow 𝔮 = m).card ≤
      Module.finrank ℚ K := by
  rcases Finset.eq_empty_or_nonempty
    (F.filter fun 𝔮 ↦ rationalPrimeBelow 𝔮 = m) with h | ⟨𝔭, h𝔭⟩
  · simp [h]
  
  have key : ∀ 𝔮 ∈ F.filter fun 𝔮 ↦ rationalPrimeBelow 𝔮 = m,
      Ideal.under ℤ 𝔮.asIdeal = Ideal.span {(m : ℤ)} := by
    intro 𝔮 h𝔮
    rw [← (Finset.mem_filter.mp h𝔮).2, under_eq_span_rationalPrimeBelow]
  have hspan : (Ideal.span {(m : ℤ)}).IsPrime := key 𝔭 h𝔭 ▸ Ideal.IsPrime.under ℤ 𝔭.asIdeal
  have hne : (Ideal.span {(m : ℤ)} : Ideal ℤ) ≠ ⊥ :=
    key 𝔭 h𝔭 ▸ Ideal.under_ne_bot (A := ℤ) 𝔭.ne_bot
  have : (Ideal.span {(m : ℤ)}).IsMaximal := hspan.isMaximal hne
  refine le_trans (Finset.card_le_card_of_injOn (fun 𝔮 ↦ 𝔮.asIdeal) (fun 𝔮 h𝔮 ↦ ?_)
    (fun 𝔮 _ 𝔮' _ h ↦ HeightOneSpectrum.ext h))
    (NumberField.card_primesOverFinset_le_finrank (K := K) (p := Ideal.span {(m : ℤ)}))
  exact (IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 K)).mpr ⟨𝔮.isPrime, ⟨(key 𝔮 h𝔮).symm⟩⟩
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor
section
namespace Complex
theorem neg_logTaylor_succ_neg_eq_sum (p : ℕ) (z : ℂ) :
    -logTaylor (p + 1) (-z) = ∑ k ∈ Finset.range p, z ^ (k + 1) / (k + 1) := by
  have hsign (j : ℕ) : (-1 : ℂ) ^ (j + 1) * (-z) ^ j = -z ^ j := by
    calc
      _ = -((-1 : ℂ) ^ j * (-z) ^ j) := by rw [pow_succ]; ring
      _ = -(((-1 : ℂ) * (-z)) ^ j) := by rw [mul_pow]
      _ = _ := by simp
  simp only [logTaylor, hsign, neg_div, ← Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_range_succ']
  simp
theorem hasDerivAt_neg_logTaylor_neg (p : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ -logTaylor (p + 1) (-w))
      (∑ j ∈ Finset.range p, z ^ j) z := by
  have h := ((hasDerivAt_logTaylor p (-z)).comp z (hasDerivAt_neg z)).neg
  simpa only [← mul_pow, neg_one_mul, neg_neg, mul_neg, mul_one, Function.comp_def] using! h
end Complex
end

-- TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
section
open scoped BigOperators
namespace Complex
noncomputable def weierstrassFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (-logTaylor (p + 1) (-z))
theorem weierstrassFactor_def (p : ℕ) (z : ℂ) :
    weierstrassFactor p z = (1 - z) * exp (-logTaylor (p + 1) (-z)) := by
  rfl
theorem weierstrassFactor_eq_mul_exp_sum (p : ℕ) (z : ℂ) :
    weierstrassFactor p z =
      (1 - z) * exp (∑ k ∈ Finset.range p, z ^ (k + 1) / (k + 1)) := by
  rw [weierstrassFactor_def, neg_logTaylor_succ_neg_eq_sum]
theorem weierstrassFactor_one_left (z : ℂ) :
    weierstrassFactor 1 z = (1 - z) * exp z := by
  simp [weierstrassFactor_eq_mul_exp_sum]
@[simp]
theorem weierstrassFactor_zero (p : ℕ) : weierstrassFactor p 0 = 1 := by
  simp [weierstrassFactor_def, logTaylor_at_zero]
@[simp]
theorem weierstrassFactor_one (p : ℕ) : weierstrassFactor p 1 = 0 := by
  simp [weierstrassFactor_def]
@[simp]
theorem weierstrassFactor_eq_zero_iff (p : ℕ) {z : ℂ} :
    weierstrassFactor p z = 0 ↔ z = 1 := by
  rw [weierstrassFactor_def, mul_eq_zero, or_iff_left (exp_ne_zero _), sub_eq_zero]
  exact eq_comm
theorem hasDerivAt_weierstrassFactor (p : ℕ) (z : ℂ) :
    HasDerivAt (weierstrassFactor p)
      (-z ^ p * exp (-logTaylor (p + 1) (-z))) z := by
  have h := ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul
    ((hasDerivAt_neg_logTaylor_neg p z).cexp)
  convert h using 1 <;> try rfl
  all_goals
    try dsimp only [Pi.sub_apply, id_eq]
    have hg := mul_neg_geom_sum z p
    linear_combination -exp (-logTaylor (p + 1) (-z)) * hg
theorem differentiable_weierstrassFactor (p : ℕ) :
    Differentiable ℂ (weierstrassFactor p) :=
  fun z ↦ (hasDerivAt_weierstrassFactor p z).differentiableAt
theorem analyticAt_weierstrassFactor (p : ℕ) (z : ℂ) :
    AnalyticAt ℂ (weierstrassFactor p) z := by
  exact (differentiable_weierstrassFactor p).analyticAt z
@[simp]
theorem deriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    deriv (weierstrassFactor p) z = -z ^ p * exp (-logTaylor (p + 1) (-z)) :=
  (hasDerivAt_weierstrassFactor p z).deriv
theorem analyticOrderAt_weierstrassFactor_one (p : ℕ) :
    analyticOrderAt (weierstrassFactor p) 1 = 1 := by
  apply (analyticAt_weierstrassFactor p 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (weierstrassFactor_one p)
  simp [deriv_weierstrassFactor]
theorem logDeriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    logDeriv (weierstrassFactor p) z = -z ^ p / (1 - z) := by
  rw [logDeriv_apply, deriv_weierstrassFactor, weierstrassFactor_def]
  exact mul_div_mul_right _ _ (exp_ne_zero _)
private noncomputable abbrev primaryFactorProfile (p : ℕ) (t : ℝ) : ℝ :=
  t ^ p * Real.exp (∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1))
private theorem norm_primaryFactor_derivative_smul_le (p : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖-(t • z) ^ p * exp (-logTaylor (p + 1) (-(t • z)))‖ ≤
      ‖z‖ ^ p * primaryFactorProfile p t := by
  have hs : (-logTaylor (p + 1) (-(t • z))).re ≤
      ∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1) := by
    rw [neg_logTaylor_succ_neg_eq_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      _ ≤ ‖(t • z) ^ (k + 1) / (k + 1 : ℂ)‖ := re_le_norm _
      _ = (t * ‖z‖) ^ (k + 1) / (k + 1 : ℝ) := by
        rw [norm_div, norm_pow, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
          ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]
      _ ≤ t ^ (k + 1) / (k + 1) := by
        gcongr
        exact mul_le_of_le_one_right ht hz
  calc
    _ ≤ ‖t • z‖ ^ p * Real.exp (∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1)) := by
      rw [norm_mul, norm_neg, norm_pow, norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
    _ = ‖z‖ ^ p * primaryFactorProfile p t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow]
      dsimp only [primaryFactorProfile]
      ring
private theorem mul_integral_deriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    z * ∫ t : ℝ in 0..1, deriv (weierstrassFactor p) (t • z) =
      weierstrassFactor p z - 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ deriv (weierstrassFactor p) (0 + t • z)) (Set.Icc 0 1) := by
    simp only [deriv_weierstrassFactor]
    unfold logTaylor
    fun_prop
  simpa only [zero_add, smul_eq_mul, weierstrassFactor_zero] using
    (intervalIntegral.integral_unitInterval_deriv_eq_sub
      (f := weierstrassFactor p) (f' := deriv (weierstrassFactor p)) (z₀ := 0) (z₁ := z)
      hcont (fun t _ ↦ (differentiable_weierstrassFactor p _).hasDerivAt))
private theorem integral_primaryFactorProfile (p : ℕ) :
    ∫ t : ℝ in 0..1, primaryFactorProfile p t = 1 := by
  have hd (t : ℝ) :
      -((t : ℂ) ^ p) * exp (-logTaylor (p + 1) (-(t : ℂ))) =
        -(primaryFactorProfile p t : ℂ) := by
    rw [neg_logTaylor_succ_neg_eq_sum]
    simp only [primaryFactorProfile, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_div ]
    push_cast
    ring
  have heq := mul_integral_deriv_weierstrassFactor p 1
  simp only [one_mul, real_smul, mul_one, weierstrassFactor_one,
    zero_sub, deriv_weierstrassFactor, hd, intervalIntegral.integral_neg,
    intervalIntegral.integral_ofReal, neg_inj] at heq
  exact_mod_cast heq
theorem norm_weierstrassFactor_sub_one_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖weierstrassFactor p z - 1‖ ≤ ‖z‖ ^ (p + 1) := by
  have hbound : ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 1 →
      ‖deriv (weierstrassFactor p) (t • z)‖ ≤ ‖z‖ ^ p * primaryFactorProfile p t := by
    filter_upwards with t ht
    rw [deriv_weierstrassFactor]
    exact norm_primaryFactor_derivative_smul_le p ht.1.le hz
  rw [← mul_integral_deriv_weierstrassFactor p z, norm_mul]
  calc
    _ ≤ ‖z‖ * ∫ t : ℝ in 0..1, ‖z‖ ^ p * primaryFactorProfile p t := by
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
        ((continuous_const.mul (by unfold primaryFactorProfile; fun_prop)).intervalIntegrable 0 1)
    _ = ‖z‖ ^ (p + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_primaryFactorProfile, mul_one, pow_succ']
theorem log_norm_weierstrassFactor_one_le (z : ℂ) :
    Real.log ‖weierstrassFactor 1 z‖ ≤ 2 * ‖z‖ := by
  by_cases hz : z = 1
  · subst z
    simp
  have h : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  rw [weierstrassFactor_one_left, norm_mul, norm_exp,
    Real.log_mul (ne_of_gt h) (Real.exp_ne_zero _), Real.log_exp]
  have hn : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
  have hl := Real.log_le_sub_one_of_pos h
  have hr := re_le_norm z
  linarith
theorem norm_weierstrassFactor_one_le_exp (z : ℂ) :
    ‖weierstrassFactor 1 z‖ ≤ Real.exp (2 * ‖z‖) := by
  rcases (norm_nonneg (weierstrassFactor 1 z)).eq_or_lt with h | h
  · rw [← h]
    positivity
  · rw [← Real.exp_log h]
    exact Real.exp_le_exp.mpr (log_norm_weierstrassFactor_one_le z)
theorem norm_weierstrassFactor_one_le_exp_sq (z : ℂ) :
    ‖weierstrassFactor 1 z‖ ≤ Real.exp (3 * ‖z‖ ^ 2) := by
  by_cases hz : ‖z‖ ≤ 1
  · calc
      _ ≤ ‖(1 : ℂ)‖ + ‖weierstrassFactor 1 z - 1‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖z‖ ^ 2 + 1 := by
        have hsharp : ‖weierstrassFactor 1 z - 1‖ ≤ ‖z‖ ^ 2 :=
          norm_weierstrassFactor_sub_one_le 1 hz
        simpa only [norm_one, add_comm] using add_le_add_left hsharp 1
      _ ≤ Real.exp (‖z‖ ^ 2) := Real.add_one_le_exp _
      _ ≤ Real.exp (3 * ‖z‖ ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖])
  · exact (norm_weierstrassFactor_one_le_exp z).trans
      (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z]))
end Complex
end

-- TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
section
open Filter Real
open scoped Topology
open Asymptotics Bornology
namespace TauCeti
variable {E : Type*} [SeminormedAddCommGroup E]
theorem isBigO_exp_mul_norm_rpow (c : ℝ) {a b : ℝ} (hab : a < b) :
    (fun s : E ↦ Real.exp (c * ‖s‖ ^ a)) =O[cobounded E] fun s ↦ Real.exp (‖s‖ ^ b) := by
  have h : ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ x ^ b := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop c,
      eventually_gt_atTop 0] with x hx hx0
    calc c * x ^ a ≤ x ^ (b - a) * x ^ a :=
          mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
      _ = x ^ b := by rw [← Real.rpow_add hx0, sub_add_cancel]
  refine Real.isBigO_exp_comp_exp_comp.2 (isBoundedUnder_of_eventually_le (a := 0) ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually h] with s hs
  simpa using hs
end TauCeti
namespace Real
theorem isLittleO_add_one_mul_log_add_two_rpow {p : ℝ} (hp : 1 < p) :
    (fun r : ℝ ↦ (1 + r) * log (2 + r)) =o[atTop] fun r ↦ r ^ p := by
  have hlin : (fun r : ℝ ↦ 1 + r) =O[atTop] fun r ↦ r := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  have hlog : (fun r : ℝ ↦ log (2 + r)) =O[atTop] log := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)),
      abs_of_nonneg (log_nonneg (by linarith))]
    calc
      log (2 + r) ≤ log (r * r) := log_le_log (by linarith) (by nlinarith)
      _ = 2 * log r := by rw [log_mul (by linarith) (by linarith)]; ring
  refine (hlin.mul_isLittleO (hlog.trans_isLittleO
    (isLittleO_log_rpow_atTop (sub_pos.mpr hp)))).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  calc
    r * r ^ (p - 1) = r ^ (1 + (p - 1)) := by rw [rpow_add hr, rpow_one]
    _ = r ^ p := by congr 1; ring
end Real
end

-- TauCeti.Analysis.Complex.GrowthOrder
section
open Complex Filter Asymptotics Bornology Topology
namespace TauCeti
def OrderLE (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ A' > A, f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A')
variable {f g : ℂ → ℂ} {A B : ℝ}
theorem orderLE_def :
    OrderLE f A ↔ ∀ A' > A, f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A') :=
  Iff.rfl
namespace OrderLE
theorem isBigO (h : OrderLE f A) {A' : ℝ} (hA' : A < A') :
    f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A') :=
  h A' hA'
end OrderLE
theorem _root_.Asymptotics.IsBigO.orderLE (hfg : f =O[cobounded ℂ] g) (hg : OrderLE g A) :
    OrderLE f A :=
  fun A' hA' ↦ hfg.trans (hg A' hA')
@[simp]
theorem orderLE_const (c : ℂ) (A : ℝ) : OrderLE (fun _ ↦ c) A := fun A' _ ↦
  (isBigO_const_one ℝ c _).trans <| isBigO_of_le _ fun s ↦ by
    simpa using Real.one_le_exp (Real.rpow_nonneg (norm_nonneg s) A')
namespace OrderLE
theorem mul (hf : OrderLE f A) (hg : OrderLE g A) : OrderLE (fun s ↦ f s * g s) A := by
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  refine ((hf _ h₁).mul (hg _ h₁)).trans <|
    (isBigO_exp_mul_norm_rpow 2 h₂).congr_left fun s ↦ ?_
  rw [← Real.exp_add, two_mul]
theorem const_mul (hf : OrderLE f A) (c : ℂ) : OrderLE (fun s ↦ c * f s) A :=
  (orderLE_const c A).mul hf
theorem isConst (h : OrderLE f A) (hf : Differentiable ℂ f) (hA : A < 0) : ∀ z w, f z = f w := by
  refine hf.isConst_of_isBigO_one ?_
  rw [← Metric.cobounded_eq_cocompact]
  refine (h 0 hA).trans <| (isBigO_const_one ℝ (Real.exp 1) _).congr_left fun s ↦ ?_
  rw [Real.rpow_zero]
end OrderLE
end TauCeti
end

-- TauCeti.Analysis.Complex.Liouville
section
open Set Filter Topology
namespace Differentiable
end Differentiable
open Complex Bornology Asymptotics
theorem Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : f =o[cobounded ℂ] (· ^ (n + 1))) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval := by
  obtain ⟨p, hp, rfl⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow h.isBigO
  refine ⟨p, Nat.le_of_lt_succ (hp.lt_of_ne fun hpn ↦ ?_), rfl⟩
  
  have hc : p.leadingCoeff ≠ 0 := by
    rw [Ne, Polynomial.leadingCoeff_eq_zero]
    rintro rfl
    simp at hpn
  have hlead : (· ^ (n + 1)) =O[cobounded ℂ] p.eval := by
    rw [← hpn]
    exact (isBigO_self_const_mul hc _ _).trans
      Polynomial.isEquivalent_cobounded_leading_monomial.symm.isBigO
  refine isLittleO_irrefl ?_ (hlead.trans_isLittleO h)
  exact (eventually_ne_cobounded (0 : ℂ)).frequently.mono fun z hz ↦ pow_ne_zero _ hz
theorem Differentiable.eq_affine_of_isLittleO_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : f =o[cobounded ℂ] (fun z ↦ z ^ 2)) :
    ∀ z, f z = f 0 + _root_.deriv f 0 * z := by
  obtain ⟨p, hp, rfl⟩ := hf.exists_eq_polynomial_eval_of_isLittleO_pow (n := 1) h
  have hlin : p.eval = fun z ↦ p.coeff 0 + p.coeff 1 * z := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
    funext z
    simp [add_comm]
  rw [hlin]
  intro z
  simp
end

-- TauCeti.Analysis.Complex.BranchLogRoot
section
namespace TauCeti
open Complex Set
private noncomputable def logBranch (a v : ℂ) : ℂ := a + Complex.log (v / Complex.exp a)
private theorem differentiableAt_logBranch {a v : ℂ} (h : v / Complex.exp a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (logBranch a) v :=
  ((differentiableAt_id.div_const _).clog h).const_add _
private theorem logBranch_exp {a w : ℂ} (h₁ : -Real.pi < (w - a).im) (h₂ : (w - a).im ≤ Real.pi) :
    logBranch a (Complex.exp w) = w := by
  rw [logBranch, ← Complex.exp_sub, Complex.log_exp h₁ h₂]
  ring
private theorem eventuallyEq_logBranch_comp {U : Set ℂ} (hU : IsOpen U) {L g : ℂ → ℂ}
    (hL : ContinuousOn L U) (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    L =ᶠ[nhds z₀] logBranch (L z₀) ∘ g := by
  set w₀ : ℂ := L z₀ with hw₀
  
  have hLat : ContinuousAt L z₀ := (hL.continuousAt (hU.mem_nhds hz₀))
  
  have hstrip : ∀ᶠ z in nhds z₀, |(L z - w₀).im| < Real.pi := by
    have hcont : ContinuousAt (fun z => |(L z - w₀).im|) z₀ := by
      exact (continuous_abs.comp Complex.continuous_im).continuousAt.comp
        (hLat.sub continuousAt_const)
    have hz : |(L z₀ - w₀).im| < Real.pi := by
      simp [hw₀, Real.pi_pos]
    exact hcont (Iio_mem_nhds hz)
  filter_upwards [hstrip, hU.mem_nhds hz₀] with z hz hzU
  have hgz : g z = Complex.exp (L z) := (hEq hzU).symm
  simp only [Function.comp_apply, hgz]
  exact (logBranch_exp (by linarith [abs_lt.mp hz |>.1]) (le_of_lt (abs_lt.mp hz).2)).symm
private theorem div_exp_mem_slitPlane {U : Set ℂ} {L g : ℂ → ℂ}
    (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    g z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
  rw [← hEq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
  exact Complex.one_mem_slitPlane
private theorem differentiableAt_of_continuousOn_exp_comp {U : Set ℂ} (hU : IsOpen U)
    {L g : ℂ → ℂ} (hL : ContinuousOn L U) (hEq : EqOn (Complex.exp ∘ L) g U)
    (hg : DifferentiableOn ℂ g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    DifferentiableAt ℂ L z₀ :=
  ((differentiableAt_logBranch (div_exp_mem_slitPlane hEq hz₀)).comp z₀
    ((hg z₀ hz₀).differentiableAt (hU.mem_nhds hz₀))).congr_of_eventuallyEq
    (eventuallyEq_logBranch_comp hU hL hEq hz₀)
theorem exists_differentiableOn_eqOn_exp_comp {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hU₀ : 0 ∉ g '' U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (Complex.exp ∘ f) g U := by
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z hz => ?_, hLeq⟩
  exact ((differentiableAt_of_continuousOn_exp_comp hUo hLc hLeq hg hz).differentiableWithinAt)
theorem deriv_eq_logDeriv_of_eqOn_exp_comp {U : Set ℂ} (hUo : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (h : EqOn (Complex.exp ∘ f) g U) {z : ℂ} (hz : z ∈ U) :
    deriv f z = logDeriv g z := by
  have hfz : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hUo.mem_nhds hz)
  have heq : (Complex.exp ∘ f) =ᶠ[nhds z] g :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ h hw
  rw [← (logDeriv_congr_nhds heq).eq_of_nhds, logDeriv_comp Complex.differentiableAt_exp hfz,
    Complex.logDeriv_exp]
  simp
end TauCeti
end

-- TauCeti.Analysis.Convex.SimplyConnected
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {s : Set E} {x : E}
protected theorem StarConvex.isSimplyConnected (h : StarConvex ℝ x s) (hne : s.Nonempty) :
    IsSimplyConnected s := by
  let _ : ContractibleSpace s := h.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible s
theorem Convex.isSimplyConnected {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) :
    IsSimplyConnected s := by
  let ⟨x, hx⟩ := hne
  exact (hs.starConvex hx).isSimplyConnected hne
end

-- TauCeti.Analysis.Complex.BorelCaratheodory
section
open Complex Filter Bornology Topology Asymptotics
theorem Differentiable.re_le_log_of_forall_mem_sphere_norm_cexp_le {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) {R B : ℝ} (hB : 0 < B)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖Complex.exp (H z)‖ ≤ B)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) : (H w).re ≤ Real.log B := by
  have hexp : Differentiable ℂ (fun z ↦ Complex.exp (H z)) := hH.cexp
  have he : ‖Complex.exp (H w)‖ ≤ B :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      ⟨hexp.differentiableOn, hexp.continuous.continuousOn⟩
      (fun z hz ↦ h z (Metric.frontier_ball_subset_sphere hz)) (subset_closure hw)
  rw [norm_exp] at he
  exact (Real.le_log_iff_exp_le hB).mpr he
theorem Differentiable.isBigO_of_cexp_isBigO {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {p : ℝ} (hp : 0 ≤ p)
    (h : (fun z ↦ Complex.exp (H z)) =O[cobounded ℂ] (fun z ↦ Real.exp (‖z‖ ^ p))) :
    H =O[cobounded ℂ] (fun z ↦ ‖z‖ ^ p) := by
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
  
  have hreal (R : ℝ) (hRL : L ≤ R) (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      (H w).re ≤ Real.log C + R ^ p := by
    have hlog : Real.log (C * Real.exp (R ^ p)) = Real.log C + R ^ p := by
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [← hlog]
    refine hH.re_le_log_of_forall_mem_sphere_norm_cexp_le (by positivity) (fun z hz ↦ ?_) hw
    have hzR : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hzL : L ≤ ‖z‖ := hzR ▸ hRL
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hzR] using hL hzL
  
  let A : ℝ := 2 * (|Real.log C| + 1) + 3 * ‖H 0‖
  apply Asymptotics.IsBigO.of_bound (A + 2 * 2 ^ p)
  filter_upwards [eventually_cobounded_le_norm (max L 1)] with z hz
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hzL : L ≤ 2 * ‖z‖ := by have := (le_max_left _ _).trans hz; linarith
  let M : ℝ := |Real.log C| + (2 * ‖z‖) ^ p + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMbound : Set.MapsTo H (Metric.ball 0 (2 * ‖z‖)) {w | w.re ≤ M} := by
    intro w hw
    have hr := hreal _ hzL w hw
    have habs := le_abs_self (Real.log C)
    rw [Set.mem_ofPred_eq]
    dsimp [M]
    linarith
  have hball : z ∈ Metric.ball 0 (2 * ‖z‖) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hbc := Complex.borelCaratheodory hM hH.differentiableOn hMbound
    (by positivity : 0 < 2 * ‖z‖) hball
  have hden : 2 * ‖z‖ - ‖z‖ = ‖z‖ := by ring
  rw [hden, mul_div_cancel_right₀ _ hz0.ne'] at hbc
  have hlast : ‖H 0‖ * (2 * ‖z‖ + ‖z‖) / ‖z‖ = 3 * ‖H 0‖ := by
    field_simp
    ring
  rw [hlast] at hbc
  
  have hM2 : 2 * M + 3 * ‖H 0‖ = A + 2 * 2 ^ p * ‖z‖ ^ p := by
    simp only [M, A, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z)]
    ring
  
  have hA : A ≤ A * ‖z‖ ^ p :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hz1 hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) p)]
  calc ‖H z‖ ≤ 2 * M + 3 * ‖H 0‖ := hbc
    _ = A + 2 * 2 ^ p * ‖z‖ ^ p := hM2
    _ ≤ A * ‖z‖ ^ p + 2 * 2 ^ p * ‖z‖ ^ p := by linarith
    _ = (A + 2 * 2 ^ p) * ‖z‖ ^ p := by ring
section DerivBound
open Metric
end DerivBound
end

-- TauCeti.Analysis.Complex.GrowthOrder.Exponential
section
open Complex Filter Bornology Topology Asymptotics
namespace TauCeti
theorem OrderLE.exists_eq_polynomial_eval_of_cexp {H : ℂ → ℂ} {ρ : ℝ}
    (h : OrderLE (fun z ↦ exp (H z)) ρ) (hH : Differentiable ℂ H) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊ρ⌋₊ ∧ H = P.eval := by
  have htop : max ρ 0 < (⌊ρ⌋₊ : ℝ) + 1 :=
    max_lt (Nat.lt_floor_add_one ρ) (by positivity)
  obtain ⟨p, hp, hpn⟩ := exists_between htop
  have hG := hH.isBigO_of_cexp_isBigO ((le_max_right ρ 0).trans hp.le)
    (h.isBigO ((le_max_left ρ 0).trans_lt hp))
  have hr : (fun r : ℝ ↦ r ^ p) =o[atTop] (fun r : ℝ ↦ r ^ (⌊ρ⌋₊ + 1)) := by
    have he := (isLittleO_exp_mul_rpow_of_lt 0 hpn).comp_tendsto Real.tendsto_log_atTop
    apply he.congr'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Function.comp_apply, Real.rpow_zero, mul_one, Real.rpow_def_of_pos hr,
        mul_comm p]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [Function.comp_apply, ← Real.rpow_natCast, Real.rpow_def_of_pos hr]
      congr 1
      push_cast
      ring
  have hlo : H =o[cobounded ℂ] (fun z : ℂ ↦ z ^ (⌊ρ⌋₊ + 1)) := by
    apply hG.trans_isLittleO
    rw [← isLittleO_norm_right]
    simpa only [Function.comp_def, norm_pow] using hr.comp_tendsto
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)
  exact hH.exists_eq_polynomial_eval_of_isLittleO_pow hlo
theorem OrderLE.eq_affine_of_cexp {H : ℂ → ℂ}
    (h : OrderLE (fun z ↦ exp (H z)) 1) (hH : Differentiable ℂ H) :
    ∀ z, H z = H 0 + deriv H 0 * z := by
  obtain ⟨P, hP, hHP⟩ := h.exists_eq_polynomial_eval_of_cexp hH
  apply hH.eq_affine_of_isLittleO_sq
  rw [hHP]
  exact P.isBigO_cobounded_pow_natDegree.trans_isLittleO
    (isLittleO_pow_pow_cobounded_of_lt (by simpa using Nat.lt_succ_of_le hP))
theorem OrderLE.exists_eq_cexp_polynomial_eval_of_forall_ne_zero {f : ℂ → ℂ} {ρ : ℝ}
    (h : OrderLE f ρ) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊ρ⌋₊ ∧ ∀ z, f z = exp (P.eval z) := by
  obtain ⟨H, hH, heq⟩ := exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.differentiableOn
    (by simpa only [Set.mem_image, Set.mem_univ, true_and, not_exists] using hf0)
  have he : (fun z ↦ exp (H z)) = f := funext fun z ↦ heq (Set.mem_univ z)
  obtain ⟨P, hP, hHP⟩ :=
    (he.symm ▸ h : OrderLE (fun z ↦ exp (H z)) ρ).exists_eq_polynomial_eval_of_cexp
      (differentiableOn_univ.mp hH)
  exact ⟨P, hP, fun z ↦ (heq (Set.mem_univ z)).symm.trans (congrArg exp (congrFun hHP z))⟩
theorem OrderLE.exists_eq_cexp_add_logDeriv_mul {f : ℂ → ℂ}
    (h : OrderLE f 1) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0) :
    ∃ a : ℂ, exp a = f 0 ∧ ∀ z, f z = exp (a + logDeriv f 0 * z) := by
  obtain ⟨P, _, hP⟩ := h.exists_eq_cexp_polynomial_eval_of_forall_ne_zero hf hf0
  have heq : Set.EqOn (fun z ↦ exp (P.eval z)) f Set.univ := fun z _ ↦ (hP z).symm
  have he : (fun z ↦ exp (P.eval z)) = f := funext fun z ↦ (hP z).symm
  have hPa := (he.symm ▸ h : OrderLE (fun z ↦ exp (P.eval z)) 1).eq_affine_of_cexp
    P.differentiable
  rw [deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_univ P.differentiable.differentiableOn heq
    (Set.mem_univ 0)] at hPa
  exact ⟨P.eval 0, (hP 0).symm,
    fun z ↦ (hP z).trans (congrArg exp (hPa z))⟩
theorem OrderLE.exists_eq_cexp_affine_of_forall_ne_zero {f : ℂ → ℂ}
    (h : OrderLE f 1) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0) :
    ∃ a b : ℂ, ∀ z, f z = exp (a + b * z) :=
  let ⟨a, _, ha⟩ := h.exists_eq_cexp_add_logDeriv_mul hf hf0
  ⟨a, logDeriv f 0, ha⟩
end TauCeti
end

-- TauCeti.Analysis.Meromorphic.Divisor
section
theorem MeromorphicOn.divisor_norm_sublevel_finite
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (R : ℝ) :
    {ρ : (divisor f Set.univ).support | ‖(ρ : 𝕜)‖ ≤ R}.Finite := by
  let d := divisor f Set.univ
  have hd := LocallyFiniteSupport.finite_inter_support_of_isCompact
    (Function.locallyFinsupp.locallyFiniteSupport d) (isCompact_closedBall 0 R)
  apply (Set.finite_image_iff (f := fun ρ : d.support ↦ (ρ : 𝕜))
    Subtype.coe_injective.injOn).mp
  apply hd.subset
  rintro z ⟨ρ, hρ, rfl⟩
  have hρ' : ‖(ρ : 𝕜)‖ ≤ R := hρ
  exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hρ', ρ.property⟩
theorem AnalyticOnNhd.tsum_divisor_subtype_le_sum_closedBall
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {R : ℝ}
    (hf : AnalyticOnNhd 𝕜 f Set.univ) (s : Set (MeromorphicOn.divisor f Set.univ).support)
    (hs : ∀ ρ ∈ s, ‖(ρ : 𝕜)‖ ≤ R) :
    (∑' ρ : s, (MeromorphicOn.divisor f Set.univ ρ.val : ℝ)) ≤
      ((∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z : ℤ) : ℝ) := by
  classical
  have hsfinite : s.Finite := (MeromorphicOn.divisor_norm_sublevel_finite f R).subset
    (fun ρ hρ ↦ by simpa only [Set.mem_ofPred_eq] using hs ρ hρ)
  let : Fintype s := hsfinite.fintype
  let D := MeromorphicOn.divisor f (Metric.closedBall 0 R)
  have hD : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall 0 R)
  have hcast : Function.HasFiniteSupport (fun z ↦ (D z : ℝ)) :=
    hD.subset (fun z hz h0 ↦ hz (by simp [h0]))
  have hball : AnalyticOnNhd 𝕜 f (Metric.closedBall 0 R) := fun z _ ↦ hf z (Set.mem_univ z)
  let e : s → 𝕜 := fun ρ ↦ (ρ.val : 𝕜)
  have hde (ρ : s) : D (e ρ) = MeromorphicOn.divisor f Set.univ ρ.val := by
    have hρ : ‖e ρ‖ ≤ R := hs ρ.val ρ.property
    rw [MeromorphicOn.divisor_apply hball.meromorphicOn
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hρ),
      MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ _)]
  calc
    _ ≤ ∑' z, (D z : ℝ) := by
      apply Summable.tsum_le_tsum_of_inj e
        (fun ρ σ hρσ ↦ Subtype.ext (Subtype.ext hρσ))
        (fun z _ ↦ by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hball z)
        (fun ρ ↦ by rw [hde ρ]) Summable.of_finite (summable_of_hasFiniteSupport hcast)
    _ = ∑ᶠ z, (D z : ℝ) := tsum_eq_finsum hcast
    _ = ((∑ᶠ z, D z : ℤ) : ℝ) := (map_finsum (Int.castRingHom ℝ) hD).symm
theorem MeromorphicOn.divisor_eq_analyticOrderNatAt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜} {z : 𝕜}
    (hm : MeromorphicOn f U) (hf : AnalyticAt 𝕜 f z) (hz : z ∈ U) :
    divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [hm.divisor_apply hz, hf.meromorphicOrderAt_eq, analyticOrderNatAt]
  cases analyticOrderAt f z <;> simp
open Set
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {U R K : Set 𝕜}
end

private lemma nfSumLe {f g : ℂ → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (h : ∀ x, f x ≤ g x) : ∑ᶠ x, f x ≤ ∑ᶠ x, g x := by
  classical
  let s := (hf.union hg).toFinset
  have a : Function.support f ⊆ (s : Set ℂ) := fun _ h => (hf.union hg).mem_toFinset.mpr (Or.inl h)
  have b : Function.support g ⊆ (s : Set ℂ) := fun _ h => (hf.union hg).mem_toFinset.mpr (Or.inr h)
  rw [finsum_eq_sum_of_support_subset _ a,finsum_eq_sum_of_support_subset _ b]
  exact Finset.sum_le_sum (fun i _ => h i)

-- TauCeti.Analysis.Complex.JensenFormula
section
open Metric MeromorphicOn Real
variable {c : ℂ} {r R : ℝ} {f : ℂ → ℂ}
private lemma divisor_mul_log_le (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (u : ℂ) :
    (divisor f (closedBall c r) u : ℝ) * log (R / r) ≤
      divisor f (closedBall c R) u * log (R * ‖c - u‖⁻¹) +
        if u = c then analyticOrderNatAt f c * log (R / r) else 0 := by
  have hR : 0 < R := hr.trans hrR
  have hrRball : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall hrR.le
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono hrRball
  by_cases huc : u = c
  · subst huc
    simp [hfr.meromorphicOn.divisor_eq_analyticOrderNatAt (hf u (mem_closedBall_self hR.le))
      (mem_closedBall_self hr.le)]
  simp only [huc, ↓reduceIte, add_zero]
  by_cases huR : u ∈ closedBall c R
  · have hnonneg : (0 : ℝ) ≤ divisor f (closedBall c R) u := mod_cast hf.divisor_nonneg u
    have hdist : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm huc))
    by_cases hur : u ∈ closedBall c r
    · rw [hfr.meromorphicOn.divisor_apply hur, ← hf.meromorphicOn.divisor_apply huR]
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hR hr) ?_) hnonneg
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hR.le hdist (by simpa [dist_eq_norm'] using hur)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur, Int.cast_zero, zero_mul]
      refine mul_nonneg hnonneg (log_nonneg ?_)
      rw [← div_eq_mul_inv, one_le_div hdist]
      simpa [dist_eq_norm'] using huR
  · have hur : u ∉ closedBall c r := fun h ↦ huR (hrRball h)
    simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huR]
private lemma sum_divisor_mul_log_le (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) * log (R / r) ≤
      ∑ᶠ u, divisor f (closedBall c R) u * log (R * ‖c - u‖⁻¹) +
        analyticOrderNatAt f c * log (R / r) := by
  set L := (analyticOrderNatAt f c : ℝ) * log (R / r)
  have hDr := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hDR := (divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hmul {D : ℂ → ℤ} (g : ℂ → ℝ) : (fun u ↦ (D u : ℝ) * g u).support ⊆ D.support :=
    (Function.support_mul_subset_left _ _).trans (Function.support_comp_subset Int.cast_zero _)
  have hite : (fun u : ℂ ↦ if u = c then L else 0).support ⊆ {c} := fun u hu ↦
    by_contra fun h ↦ hu (by simp [Set.mem_singleton_iff.not.1 h])
  have hsingle : ∑ᶠ u : ℂ, (if u = c then L else 0) = L := by
    rw [finsum_eq_single _ c fun u hu ↦ by simp [hu]]
    simp
  have hcast : ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) =
      ∑ᶠ u, (divisor f (closedBall c r) u : ℝ) := map_finsum (Int.castRingHom ℝ) hDr
  rw [hcast, finsum_mul, ← hsingle, ← finsum_add_distrib (hDR.subset (hmul _))
    ((Set.finite_singleton c).subset hite)]
  refine nfSumLe (hDr.subset (hmul _)) ((hDR.union (Set.finite_singleton c)).subset
    ((Function.support_add _ _).trans (Set.union_subset_union (hmul _) hite)))
    fun u ↦ divisor_mul_log_le hr hrR hf u
theorem AnalyticOnNhd.sum_divisor_le_analyticOrderNatAt_add {M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : analyticOrderAt f c ≠ ⊤) (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) ≤
      (analyticOrderNatAt f c : ℝ) + (Real.log (M / ‖meromorphicTrailingCoeffAt f c‖) -
        (analyticOrderNatAt f c : ℝ) * Real.log R) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hsphere : sphere c |R| ⊆ closedBall c R := by
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  have jensen := (abs_of_pos hR ▸ hf.meromorphicOn).circleAverage_log_norm hR.ne'
  rw [abs_of_pos hR, hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf c hcR) hcR,
    Int.cast_natCast] at jensen
  have havg : circleAverage (Real.log ‖f ·‖) c R ≤ Real.log M := by
    refine circleAverage_mono_on_of_le_circle
      (hf.mono hsphere).meromorphicOn.circleIntegrable_log_norm fun z hz ↦ ?_
    rcases eq_or_ne (f z) 0 with h | h
    · simpa [h] using log_nonneg hM
    · exact log_le_log (norm_pos_iff.2 h) (hbound z (abs_of_pos hR ▸ hz))
  have ha : 0 < ‖meromorphicTrailingCoeffAt f c‖ :=
    norm_pos_iff.2 <| (hf c hcR).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
      (by simpa [(hf c hcR).meromorphicOrderAt_eq] using hfc)
  have hsum := sum_divisor_mul_log_le hr hrR hf
  rw [log_div (by linarith) ha.ne', ← sub_le_iff_le_add', le_div_iff₀ (log_pos
    ((one_lt_div hr).2 hrR)), sub_mul]
  linarith
namespace AnalyticOnNhd
open Set
variable {z₀ : ℂ}
end AnalyticOnNhd
end

-- TauCeti.Analysis.Complex.GrowthOrder.Zero.Count
section
open Complex Filter Metric Bornology Topology
open scoped BigOperators
namespace TauCeti
variable {f : ℂ → ℂ} {A B : ℝ}
private theorem OrderLE.eventually_sum_divisor_le_of_nonneg (h : OrderLE f A)
    (hf : Differentiable ℂ f)
    (hfc : analyticOrderAt f 0 ≠ ⊤) (hAB : A < B) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) ≤ C * R ^ B := by
  obtain ⟨c, _, hb⟩ := (h.isBigO hAB).exists_pos
  obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
  let c' : ℝ := max c 1
  have hc' : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m : ℝ := analyticOrderNatAt f 0
  let a : ℂ := meromorphicTrailingCoeffAt f 0
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let C : ℝ := m + (|Real.log c' - Real.log ‖a‖| + 2 ^ B) / Real.log 2
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max L 1)] with R hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRL : L ≤ R := (le_max_left _ _).trans hR
  
  let M : ℝ := c' * Real.exp ((2 * R) ^ B)
  have hM : 1 ≤ M := by
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_exp (Real.rpow_nonneg (by positivity) _))
  have ha : AnalyticOnNhd ℂ f (closedBall 0 (2 * R)) := fun z _ ↦ hf.analyticAt z
  have hfM : ∀ z ∈ sphere (0 : ℂ) (2 * R), ‖f z‖ ≤ M := by
    intro z hz
    have hzR : ‖z‖ = 2 * R := by
      simpa only [mem_sphere_iff_norm, sub_zero] using hz
    have hzL : L ≤ ‖z‖ := by rw [hzR]; linarith
    have hbz : ‖f z‖ ≤ c * Real.exp ((2 * R) ^ B) := by
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hzR] using hL hzL
    exact hbz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  
  have hj := ha.sum_divisor_le_analyticOrderNatAt_add hR0 (by linarith) hM hfc hfM
  rw [mul_div_cancel_right₀ (2 : ℝ) (ne_of_gt hR0)] at hj
  have hanorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr <|
    (hf.analyticAt 0).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
      (by simpa [(hf.analyticAt 0).meromorphicOrderAt_eq] using hfc)
  have hlogM : Real.log (M / ‖a‖) =
      Real.log c' - Real.log ‖a‖ + (2 * R) ^ B := by
    rw [Real.log_div (by positivity : M ≠ 0) hanorm,
      Real.log_mul hc'.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hj' : ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) ≤
      m + Real.log (M / ‖a‖) / Real.log 2 := by
    refine hj.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hlog.le))
    exact sub_le_self _ (mul_nonneg hm (Real.log_nonneg (by linarith)))
  
  have hpow : 1 ≤ R ^ B := Real.one_le_rpow hR1 hB
  calc
    _ ≤ m + Real.log (M / ‖a‖) / Real.log 2 := hj'
    _ ≤ m * R ^ B + (|Real.log c' - Real.log ‖a‖| + 2 ^ B) * R ^ B /
        Real.log 2 := by
      apply add_le_add (by nlinarith [mul_le_mul_of_nonneg_left hpow hm])
      apply div_le_div_of_nonneg_right _ hlog.le
      rw [hlogM, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le]
      have habs := le_abs_self (Real.log c' - Real.log ‖a‖)
      have habsPow := mul_le_mul_of_nonneg_left hpow (abs_nonneg (Real.log c' - Real.log ‖a‖))
      nlinarith
    _ = C * R ^ B := by dsimp [C]; ring
theorem OrderLE.eventually_sum_divisor_le (h : OrderLE f A) (hf : Differentiable ℂ f)
    (hAB : A < B) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) ≤ C * R ^ B := by
  by_cases hzero : f = 0
  · subst f
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using Real.rpow_nonneg hR B
  have hfc : analyticOrderAt f 0 ≠ ⊤ :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (fun z ↦ hf.analyticAt z)).not.mpr hzero
  rcases le_or_gt 0 B with hB | hB
  · exact h.eventually_sum_divisor_le_of_nonneg hf hfc hAB hB
  · have hc := h.isConst hf (hAB.trans hB)
    have heq : f = fun _ : ℂ ↦ f 0 := funext fun z ↦ hc z 0
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [heq]
    simp only [MeromorphicOn.divisor_const, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      finsum_zero, Int.cast_zero, one_mul]
    exact Real.rpow_nonneg hR B
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Log.Base
section
namespace Real
variable {b x : ℝ} {m n : ℕ}
theorem pow_natFloor_logb_le_self (hb : 1 < b) (hx : 1 ≤ x) : b ^ ⌊logb b x⌋₊ ≤ x := by
  simpa only [rpow_natCast] using
    (le_logb_iff_rpow_le hb (zero_lt_one.trans_le hx)).mp (Nat.floor_le (logb_nonneg hb hx))
theorem lt_pow_natFloor_logb_add_one (hb : 1 < b) (hx : 0 < x) :
    x < b ^ (⌊logb b x⌋₊ + 1) := by
  rw [← rpow_natCast]
  apply (logb_lt_iff_lt_rpow hb hx).mp
  push_cast
  exact Nat.lt_floor_add_one (logb b x)
end Real
end

-- TauCeti.Analysis.SpecialFunctions.Pow.Real
section
open Filter Topology Asymptotics
namespace Real
theorem pow_succ_rpow_mul_pow_rpow {a : ℝ} (ha : 0 < a) (B C : ℝ) (n : ℕ) :
    (a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n := by
  rw [← rpow_natCast_mul ha.le, ← rpow_natCast_mul ha.le, ← rpow_add ha,
    ← rpow_mul_natCast ha.le, ← rpow_add ha]
  congr 1
  push_cast
  ring
end Real
namespace TauCeti
end TauCeti
end

-- TauCeti.Analysis.PSeries
section
namespace TauCeti
open Filter Topology
theorem summable_mul_rpow_of_count_growth {ι : Type*} (r w : ι → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hfinite : ∀ R : ℝ, {i | r i ≤ R}.Finite)
    {C B p : ℝ} (hp : 0 ≤ p) (hBp : B < p)
    (hcount : ∀ᶠ R : ℝ in atTop,
      (∑' i : {i | r i ≤ R}, w i) ≤ C * R ^ B) :
    Summable (fun i ↦ w i * (r i) ^ (-p)) := by
  classical
  
  let bin (i : ι) : ℕ := ⌊Real.logb 2 (r i)⌋₊
  have hb (i : ι) : (2 : ℝ) ^ bin i ≤ r i ∧ r i < (2 : ℝ) ^ (bin i + 1) :=
    ⟨Real.pow_natFloor_logb_le_self (by norm_num) (hr i),
      Real.lt_pow_natFloor_logb_add_one (by norm_num) (by linarith [hr i])⟩
  have hbinfinite (n : ℕ) : {i | bin i = n}.Finite :=
    (hfinite ((2 : ℝ) ^ (n + 1))).subset (fun i hi ↦ by
      have hi' : bin i = n := hi
      rw [Set.mem_ofPred_eq]
      simpa only [hi'] using (hb i).2.le)
  let (n : ℕ) : Fintype {i | bin i = n} := (hbinfinite n).fintype
  let (R : ℝ) : Fintype {i | r i ≤ R} := (hfinite R).fintype
  rw [summable_partition (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (by linarith [hr i]) _))
    (s := fun n ↦ {i | bin i = n}) (fun i ↦ ⟨bin i, rfl, fun n hn ↦ hn.symm⟩)]
  refine ⟨fun n ↦ Summable.of_finite, ?_⟩
  
  let q : ℝ := 2 ^ (B - p)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hBp)
  have hgeo := (summable_geometric_of_lt_one hq0 hq1).mul_left (C * 2 ^ B)
  apply hgeo.of_norm_bounded_eventually_nat
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually hcount] with n hn
  have hsum0 : 0 ≤ ∑' i : {i | bin i = n}, w i * (r i) ^ (-p) :=
    tsum_nonneg (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (by linarith [hr i]) _))
  rw [Real.norm_eq_abs, abs_of_nonneg hsum0]
  
  have hweight : (∑' i : {i | bin i = n}, w i) ≤
      ∑' i : {i | r i ≤ (2 : ℝ) ^ (n + 1)}, w i := by
    let e : {i | bin i = n} → {i | r i ≤ (2 : ℝ) ^ (n + 1)} :=
      fun i ↦ ⟨i, by
        have hi : bin i = n := i.property
        rw [Set.mem_ofPred_eq]
        simpa only [hi] using (hb i).2.le⟩
    apply Summable.tsum_le_tsum_of_inj e
      (fun i j h ↦ Subtype.ext (congrArg
        (fun t : {i | r i ≤ (2 : ℝ) ^ (n + 1)} ↦ (t : ι)) h))
      (fun i _ ↦ hw i) (fun i ↦ le_rfl) Summable.of_finite Summable.of_finite
  have hscale : ((2 : ℝ) ^ (n + 1)) ^ B * ((2 : ℝ) ^ n) ^ (-p) =
      2 ^ B * q ^ n := by
    simpa only [q, sub_eq_add_neg] using Real.pow_succ_rpow_mul_pow_rpow two_pos B (-p) n
  calc
    _ ≤ ∑' i : {i | bin i = n}, w i * ((2 : ℝ) ^ n) ^ (-p) := by
      apply Summable.tsum_le_tsum _ Summable.of_finite Summable.of_finite
      intro i
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hp)
      have hi : bin i = n := i.property
      simpa only [hi] using (hb i).1
    _ = (∑' i : {i | bin i = n}, w i) * ((2 : ℝ) ^ n) ^ (-p) := tsum_mul_right
    _ ≤ (C * ((2 : ℝ) ^ (n + 1)) ^ B) * ((2 : ℝ) ^ n) ^ (-p) :=
      mul_le_mul_of_nonneg_right (hweight.trans hn) (by positivity)
    _ = (C * 2 ^ B) * q ^ n := by rw [mul_assoc, hscale]; ring
end TauCeti
end

-- TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
section
open Filter Metric Topology
open scoped BigOperators
namespace TauCeti
theorem OrderLE.summable_divisor_mul_norm_rpow {f : ℂ → ℂ} {A p : ℝ}
    (h : OrderLE f A) (hf : Differentiable ℂ f) (hAp : A < p) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)) := by
  classical
  by_cases hp : 0 < p
  · let d := MeromorphicOn.divisor f Set.univ
    let r (ρ : d.support) : ℝ := max 1 ‖(ρ : ℂ)‖
    let w (ρ : d.support) : ℝ := d ρ
    have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
    have hw (ρ : d.support) : 0 ≤ w ρ := by
      dsimp only [w, d]
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa ρ
    have hfinite (R : ℝ) : {ρ : d.support | r ρ ≤ R}.Finite := by
      apply (MeromorphicOn.divisor_norm_sublevel_finite f R).subset
      intro ρ hρ
      simp only [Set.mem_ofPred_eq, r] at hρ ⊢
      exact (le_max_right _ _).trans hρ
    have hcompare (R : ℝ) : (∑' ρ : {ρ : d.support | r ρ ≤ R}, w ρ) ≤
        ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) := by
      have hsub : ∀ ρ : d.support, ρ ∈ {ρ | r ρ ≤ R} → ‖(ρ : ℂ)‖ ≤ R := by
        intro ρ hρ
        simp only [Set.mem_ofPred_eq, r] at hρ
        exact (le_max_right _ _).trans hρ
      simpa only [w, d] using
        hfa.tsum_divisor_subtype_le_sum_closedBall (R := R) {ρ : d.support | r ρ ≤ R} hsub
    
    let B : ℝ := (max A 0 + p) / 2
    have hAB : A < B := by
      have := le_max_left A 0
      have := max_lt hAp hp
      dsimp [B]
      linarith
    have hBp : B < p := by have := max_lt hAp hp; dsimp [B]; linarith
    obtain ⟨C, _, hC⟩ := h.eventually_sum_divisor_le hf hAB
    have hcount : ∀ᶠ R : ℝ in atTop,
        (∑' ρ : {ρ : d.support | r ρ ≤ R}, w ρ) ≤ C * R ^ B :=
      hC.mono (fun R hR ↦ (hcompare R).trans hR)
    have hs := summable_mul_rpow_of_count_growth r w (fun ρ ↦ le_max_left _ _) hw hfinite
      hp.le hBp hcount
    
    apply hs.congr_cofinite
    filter_upwards [(MeromorphicOn.divisor_norm_sublevel_finite f 1).eventually_cofinite_notMem]
      with ρ hρ
    have hρnorm : 1 ≤ ‖(ρ : ℂ)‖ := le_of_lt (lt_of_not_ge hρ)
    simp only [r, w, d, max_eq_right hρnorm]
  · have hA : A < 0 := hAp.trans_le (le_of_not_gt hp)
    have hc := h.isConst hf hA
    have heq : f = fun _ : ℂ ↦ f 0 := funext fun z ↦ hc z 0
    rw [heq]
    simp [MeromorphicOn.divisor_const]
end TauCeti
end

-- TauCeti.Analysis.Meromorphic.Identity
section
open Filter Set
open scoped Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : 𝕜 → E} {U : Set 𝕜} {x y : 𝕜}
theorem MeromorphicOn.eventuallyEq_of_isPreconnected
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) :
    f =ᶠ[𝓝[≠] y] g := by
  rw [eventuallyEq_iff_sub] at hfg ⊢
  apply meromorphicOrderAt_eq_top_iff.mp
  by_contra h
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hU hy hx h
    (meromorphicOrderAt_eq_top_iff.mpr hfg)
theorem MeromorphicNFOn.eqOn_of_isPreconnected
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) : EqOn f g U := by
  intro y hy
  exact ((hf hy).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hy) |>.mp
    (hf.meromorphicOn.eventuallyEq_of_isPreconnected hg.meromorphicOn hU hx hy hfg)).eq_of_nhds
end

-- TauCeti.Analysis.Meromorphic.Continuation
section
open Filter Set
open scoped Topology
namespace TauCeti
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℂ → E} {σ : ℝ}
theorem eventuallyEq_of_meromorphic_of_eqOn_halfPlane
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hfg : EqOn f g {s | σ < s.re}) (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  have hx : σ < ((σ + 1 : ℝ) : ℂ).re := by simp
  have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : f =ᶠ[𝓝 (((σ + 1 : ℝ) : ℂ))] g := by
    filter_upwards [hopen.mem_nhds hx] with s hs using hfg hs
  exact hf.meromorphicOn.eventuallyEq_of_isPreconnected hg.meromorphicOn
    isPreconnected_univ (mem_univ _) (mem_univ z) (heq.filter_mono nhdsWithin_le_nhds)
theorem eq_of_meromorphicNFOn_of_eqOn_halfPlane
    (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (hfg : EqOn f g {s | σ < s.re}) : f = g := by
  exact funext fun z ↦ hf.eqOn_of_isPreconnected hg isPreconnected_univ (mem_univ 0)
    (eventuallyEq_of_meromorphic_of_eqOn_halfPlane
      (meromorphicOn_univ.mp hf.meromorphicOn)
      (meromorphicOn_univ.mp hg.meromorphicOn) hfg 0) (mem_univ z)
noncomputable def meromorphicContinuation (σ : ℝ) (f : ℂ → E) : ℂ → E := by
  classical
  exact if h : ∃ g : ℂ → E, MeromorphicNFOn g univ ∧ EqOn g f {s | σ < s.re}
    then h.choose else 0
theorem meromorphicNFOn_meromorphicContinuation (σ : ℝ) (f : ℂ → E) :
    MeromorphicNFOn (meromorphicContinuation σ f) univ := by
  classical
  unfold meromorphicContinuation
  split_ifs with h
  · exact h.choose_spec.1
  · exact analyticOnNhd_const.meromorphicNFOn
theorem meromorphicContinuation_eqOn
    (h : ∃ g : ℂ → E, MeromorphicNFOn g univ ∧ EqOn g f {s | σ < s.re}) :
    EqOn (meromorphicContinuation σ f) f {s | σ < s.re} := by
  classical
  simpa only [meromorphicContinuation, dif_pos h] using h.choose_spec.2
theorem meromorphicContinuation_eq (hg : MeromorphicNFOn g univ)
    (hgf : EqOn g f {s | σ < s.re}) : meromorphicContinuation σ f = g := by
  exact eq_of_meromorphicNFOn_of_eqOn_halfPlane
    (meromorphicNFOn_meromorphicContinuation σ f) hg
    ((meromorphicContinuation_eqOn ⟨g, hg, hgf⟩).trans hgf.symm)
theorem toMeromorphicNFOn_apply_of_analyticAt (hf : Meromorphic f) {z : ℂ}
    (hz : AnalyticAt ℂ f z) : toMeromorphicNFOn f univ z = f z := by
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (mem_univ z),
    toMeromorphicNFAt_eq_self.mpr hz.meromorphicNFAt]
end TauCeti
end

-- TauCeti.MeasureTheory.Integral.Torus.ContinuousMap
section
open Complex MeasureTheory Metric Set
namespace TauCeti
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
private theorem integrable_torusBoundary (c : Fin n → ℂ) (R : Fin n → ℝ)
    (f : C((i : Fin n) → sphere (c i) |R i|, E)) :
    IntegrableOn (fun θ : Fin n → ℝ => (∏ i, (R i : ℂ) * exp (θ i * I) * I) •
      f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩))
      (Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) := by
  apply Continuous.integrableOn_Icc
  apply Continuous.smul (by fun_prop)
  apply f.continuous.comp
  exact continuous_pi fun i =>
    (((continuous_circleMap (c i) (R i)).comp (continuous_apply i)).subtype_mk _)
noncomputable def torusIntegralCLM (c : Fin n → ℂ) (R : Fin n → ℝ) :
    C((i : Fin n) → sphere (c i) |R i|, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
        (∏ i, (R i : ℂ) * exp (θ i * I) * I) •
          f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, smul_add]
        exact integral_add (integrable_torusBoundary c R f) (integrable_torusBoundary c R g)
      map_smul' := fun a f => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_comm _ a]
        exact integral_smul a _ }
    ((2 * Real.pi) ^ n * ∏ i, |R i|) fun f => by
      
      
      let v : ((i : Fin n) → sphere (c i) |R i|) → (Fin n → ℂ) := fun z i => z i
      have hv : Function.Injective v := fun x y h =>
        funext fun i => Subtype.ext (congrFun h i)
      let g := Function.extend v f 0
      have hg : ∀ θ, g (torusMap c R θ) =
          f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩) :=
        fun θ => hv.extend_apply f 0
          (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩)
      simpa only [torusIntegral, hg, LinearMap.coe_mk, AddHom.coe_mk] using
        (norm_torusIntegral_le_of_norm_le_const (c := c) (R := R) (f := g) (C := ‖f‖) (by
          intro θ
          rw [hg]
          exact f.norm_coe_le_norm _))
theorem torusIntegralCLM_apply (c : Fin n → ℂ) (R : Fin n → ℝ)
    (f : C((i : Fin n) → sphere (c i) |R i|, E)) :
    torusIntegralCLM c R f = ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
      (∏ i, (R i : ℂ) * exp (θ i * I) * I) •
        f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩) := (rfl)
theorem torusIntegralCLM_eq_torusIntegral (c : Fin n → ℂ) (R : Fin n → ℝ)
    (f : C((i : Fin n) → sphere (c i) |R i|, E)) (g : (Fin n → ℂ) → E)
    (hg : ∀ z, f z = g (fun i => z i)) :
    torusIntegralCLM c R f = ∯ z in T(c, R), g z := by
  simp only [torusIntegralCLM_apply, hg, torusIntegral]
end TauCeti
end

-- TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
section
open Filter Function Topology ContinuousLinearMap
namespace TauCeti
section Update
variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Finite ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : (∀ i, E i) → F} {y : ∀ i, E i}
theorem _root_.DifferentiableWithinAt.comp_update {s : Set (∀ i, E i)}
    (h : DifferentiableWithinAt 𝕜 f s y) (i : ι) {t : Set (E i)}
    (hst : Set.MapsTo (update y i) t s) :
    DifferentiableWithinAt 𝕜 (fun x => f (update y i x)) t (y i) := by
  have := Fintype.ofFinite ι
  refine DifferentiableWithinAt.comp (y i) ?_
    (hasFDerivAt_update (𝕜 := 𝕜) y (y i)).differentiableAt.differentiableWithinAt hst
  rwa [update_eq_self]
theorem _root_.DifferentiableAt.comp_update (h : DifferentiableAt 𝕜 f y) (i : ι) :
    DifferentiableAt 𝕜 (fun x => f (update y i x)) (y i) := by
  simpa only [differentiableWithinAt_univ] using
    h.differentiableWithinAt.comp_update i (Set.mapsTo_univ _ Set.univ)
end Update
section SumCompEval
variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}
end SumCompEval
section ProdCompEval
variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {φ : ι → 𝕜 → 𝕜}
  {y : ι → 𝕜}
end ProdCompEval
end TauCeti
end

-- TauCeti.Analysis.Complex.CauchyIntegralPolydisc
section
open Complex Filter Function MeasureTheory Metric Real Set Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
namespace TauCeti
section CauchyFormula
theorem torusMap_mem_pi_sphere {c : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 ≤ R i)
    (θ : Fin n → ℝ) : torusMap c R θ ∈ univ.pi fun i => sphere (c i) (R i) :=
  fun i _ => circleMap_mem_sphere (c i) (hR i) (θ i)
theorem continuous_torusMap (c : Fin n → ℂ) (R : Fin n → ℝ) :
    Continuous (torusMap c R) :=
  continuous_pi fun i => (continuous_circleMap (c i) (R i)).comp (continuous_apply i)
private theorem torusIntegrable_prod_sub_inv_smul {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ}
    {R : Fin n → ℝ} (hf : ContinuousOn f (univ.pi fun i => closedBall (c i) (R i)))
    (hw : w ∈ univ.pi fun i => ball (c i) (R i)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i))⁻¹ • f z) c R := by
  have hR : ∀ i, 0 ≤ R i := fun i => (pos_of_mem_ball (hw i trivial)).le
  have hmem := torusMap_mem_pi_sphere (c := c) hR
  refine Continuous.integrableOn_Icc (Continuous.smul ?_ ?_)
  · refine (continuous_finsetProd _ fun i _ => ?_).inv₀ fun θ => ?_
    · exact ((continuous_apply i).comp (continuous_torusMap c R)).sub continuous_const
    · refine Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h => ?_
      have h1 : dist (torusMap c R θ i) (c i) = R i := hmem θ i trivial
      have h2 : dist (w i) (c i) < R i := hw i trivial
      rw [h] at h1
      exact h2.ne h1
  · exact hf.comp_continuous (continuous_torusMap c R) fun θ i _ =>
      sphere_subset_closedBall (hmem θ i trivial)
theorem _root_.ContinuousOn.torusIntegral_prod_sub_inv_smul [CompleteSpace E]
    {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : Fin n → ℝ}
    (hc : ContinuousOn f (univ.pi fun i => closedBall (c i) (R i)))
    (hd : ∀ z ∈ univ.pi (fun i => closedBall (c i) (R i)), ∀ i, z i ∈ ball (c i) (R i) →
      DifferentiableAt ℂ (fun x => f (update z i x)) (z i))
    (hw : w ∈ univ.pi fun i => ball (c i) (R i)) :
    (∯ z in T(c, R), (∏ i, (z i - w i))⁻¹ • f z) = (2 * π * I) ^ n • f w := by
  induction n with
  | zero => simp [torusIntegral_dim0, Subsingleton.elim c w]
  | succ n ih =>
    have hR0 : 0 < R 0 := pos_of_mem_ball (hw 0 trivial)
    have hwt : Fin.tail w ∈ univ.pi fun i => ball (Fin.tail c i) (Fin.tail R i) :=
      fun i _ => hw i.succ trivial
    have hcons : ∀ x ∈ closedBall (c 0) (R 0),
        ∀ y ∈ univ.pi fun i => closedBall (Fin.tail c i) (Fin.tail R i),
        (Fin.cons x y : Fin (n + 1) → ℂ) ∈ univ.pi fun i => closedBall (c i) (R i) :=
      fun x hx y hy => by
        simp only [mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        exact ⟨hx, fun i => hy i trivial⟩
    
    
    have hinner : ∀ x ∈ sphere (c 0) (R 0),
        (∯ y in T(c ∘ Fin.succ, R ∘ Fin.succ),
          (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i))⁻¹ • f (Fin.cons x y)) =
          (2 * π * I) ^ n • ((x - w 0)⁻¹ • f (Fin.cons x (Fin.tail w))) := by
      intro x hx
      have hcx : ContinuousOn (fun y => f (Fin.cons x y))
          (univ.pi fun i => closedBall (Fin.tail c i) (Fin.tail R i)) :=
        hc.comp (by fun_prop) fun y hy => hcons x (sphere_subset_closedBall hx) y hy
      have hdx : ∀ y ∈ univ.pi (fun i => closedBall (Fin.tail c i) (Fin.tail R i)), ∀ i,
          y i ∈ ball (Fin.tail c i) (Fin.tail R i) →
          DifferentiableAt ℂ (fun x' => f (Fin.cons x (update y i x'))) (y i) :=
          fun y hy i hyi => by
        simpa only [Fin.cons_update, Fin.cons_succ] using
          hd _ (hcons x (sphere_subset_closedBall hx) y hy) i.succ hyi
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv, mul_smul]
      rw [torusIntegral_smul, smul_comm ((2 * π * I) ^ n)]
      congr 1
      exact ih hcx hdx hwt
    rw [torusIntegral_succ (torusIntegrable_prod_sub_inv_smul hc hw),
      circleIntegral.integral_congr hR0.le hinner, circleIntegral.integral_smul]
    
    have hmem : ∀ x ∈ closedBall (c 0) (R 0),
        (Fin.cons x (Fin.tail w) : Fin (n + 1) → ℂ) ∈ univ.pi fun i => closedBall (c i) (R i) :=
      fun x hx => hcons x hx _ fun i _ => ball_subset_closedBall (hwt i trivial)
    have hcw : ContinuousOn (fun x => f (Fin.cons x (Fin.tail w))) (closedBall (c 0) (R 0)) :=
      hc.comp (by fun_prop) hmem
    have hdw : ∀ x ∈ ball (c 0) (R 0) \ ∅,
        DifferentiableAt ℂ (fun x => f (Fin.cons x (Fin.tail w))) x := fun x hx => by
      simpa only [Fin.update_cons_zero, Fin.cons_zero] using
        hd _ (hmem x (ball_subset_closedBall hx.1)) 0 hx.1
    rw [circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty
      (hw 0 trivial) hcw hdw, Fin.cons_self_tail, smul_smul, pow_succ]
end CauchyFormula
section Analytic
variable {z : Fin n → ℂ} {R : ℝ}
private theorem analyticAt_of_continuousOn_closedBall_pi [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hR : 0 < R) (hc : ContinuousOn f (closedBall z R))
    (hd : ∀ y ∈ closedBall z R, ∀ i, y i ∈ ball (z i) R →
      DifferentiableAt ℂ (fun x => f (update y i x)) (y i)) :
    AnalyticAt ℂ f z := by
  rw [closedBall_pi z hR.le] at hc hd
  
  let F : C((i : Fin n) → sphere (z i) |R|, E) :=
    ⟨fun x => f fun i => x i, hc.comp_continuous (by fun_prop) fun x i _ =>
      sphere_subset_closedBall (by simpa only [abs_of_pos hR] using (x i).2)⟩
  let K : (Fin n → ℂ) → C((i : Fin n) → sphere (z i) |R|, ℂ) := fun w =>
    ∏ i, (⟨fun x => (x i : ℂ), by fun_prop⟩ - algebraMap ℂ _ (w i))
  have hKapply : ∀ w x, K w x = ∏ i, ((x i : ℂ) - w i) := fun w x => by
    simp [K, ContinuousMap.prod_apply]
  have hK : AnalyticAt ℂ K z := by
    refine Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.sub ?_
    exact ((algebraMapCLM ℂ C((i : Fin n) → sphere (z i) |R|, ℂ)).comp
      (ContinuousLinearMap.proj i)).analyticAt z
  have hunit : IsUnit (K z) := (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun x => by
    rw [hKapply]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      sub_ne_zero.2 (ne_of_mem_sphere (x i).2 (abs_pos.mpr hR.ne').ne')
  have hinv : AnalyticAt ℂ (fun w => Ring.inverse (K w)) z := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit.unit
    rw [hunit.unit_spec] at h
    exact h.comp hK
  
  let M : C((i : Fin n) → sphere (z i) |R|, ℂ) →L[ℂ]
      C((i : Fin n) → sphere (z i) |R|, E) :=
    { toFun := fun g => g • F
      map_add' := fun g h => by ext x; simp [add_smul]
      map_smul' := fun a g => by ext x; simp [mul_smul]
      cont := ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.smul (F.continuous.comp continuous_snd)) }
  let J := (torusIntegralCLM (E := E) z (fun _ => R)).comp M
  refine (((J.analyticAt _).comp hinv).const_smul
    (c := ((2 * π * I) ^ n)⁻¹)).congr ?_
  
  filter_upwards [hK.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit),
    ball_mem_nhds z hR] with w hw hwb
  rw [ball_pi z hR] at hwb
  have hinvw : ∀ x, Ring.inverse (K w) x = (∏ i, ((x i : ℂ) - w i))⁻¹ := fun x => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hKapply, ← ContinuousMap.mul_apply, Ring.inverse_mul_cancel _ hw,
      ContinuousMap.one_apply]
  have hJ : J (Ring.inverse (K w)) =
      ∯ ζ in T(z, fun _ => R), (∏ i, (ζ i - w i))⁻¹ • f ζ := by
    apply torusIntegralCLM_eq_torusIntegral
    intro x
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.smul_apply', hinvw, F, ContinuousMap.coe_mk]
  rw [Pi.smul_apply, Function.comp_apply, hJ,
    hc.torusIntegral_prod_sub_inv_smul hd hwb, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), one_smul]
end Analytic
section Osgood
variable [CompleteSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → E}
  {s : Set (ι → ℂ)} {z : ι → ℂ}
theorem _root_.ContinuousOn.analyticAt_of_differentiableAt_update (hc : ContinuousOn f s)
    (hs : s ∈ 𝓝 z) (hd : ∀ y ∈ s, ∀ i, DifferentiableAt ℂ (fun x => f (update y i x)) (y i)) :
    AnalyticAt ℂ f z := by
  
  let e := Fintype.equivFin ι
  let M := ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin (Fintype.card ι) => ℂ) e
  have hM : ∀ y, M.symm y = y ∘ e := fun y => funext (Equiv.piCongrLeft_symm_apply _ e y)
  obtain ⟨R, hR, hRs⟩ := nhds_basis_closedBall.mem_iff.1
    (M.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [M.symm_apply_apply]))
  have h : AnalyticAt ℂ (f ∘ M.symm) (M z) := by
    refine analyticAt_of_continuousOn_closedBall_pi hR
      (hc.comp M.symm.continuous.continuousOn fun y hy => hRs hy) fun y hy j _ => ?_
    simpa only [Function.comp_apply, hM, update_comp_equiv, Equiv.apply_symm_apply] using
      hd (M.symm y) (hRs hy) (e.symm j)
  have hf : (f ∘ M.symm) ∘ M = f := funext fun x => congrArg f (M.symm_apply_apply x)
  exact hf ▸ h.comp (M.analyticAt z)
end Osgood
section FiniteDimensional
variable [CompleteSpace E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {f : V → E} {s : Set V} {z : V}
theorem _root_.DifferentiableOn.analyticAt_of_finiteDimensional (hd : DifferentiableOn ℂ f s)
    (hs : s ∈ 𝓝 z) : AnalyticAt ℂ f z := by
  let e := (Module.finBasis ℂ V).equivFunL
  have hde : DifferentiableOn ℂ (f ∘ e.symm) (interior (e.symm ⁻¹' s)) :=
    (hd.comp e.symm.differentiableOn (mapsTo_preimage _ _)).mono interior_subset
  have h : AnalyticAt ℂ (f ∘ e.symm) (e z) :=
    hde.continuousOn.analyticAt_of_differentiableAt_update
      (interior_mem_nhds.2 (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)))
      fun y hy i => (hde.differentiableAt (isOpen_interior.mem_nhds hy)).comp_update i
  have hfe : (f ∘ e.symm) ∘ e = f := by
    ext x
    simp
  exact hfe ▸ h.comp (e.analyticAt z)
theorem _root_.AnalyticAt.star_star [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V]
    [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E] (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (star ∘ f ∘ star) (star z) := by
  have hstar : Tendsto star (𝓝 (star z)) (𝓝 z) := by
    simpa using (continuous_star (R := V)).tendsto (star z)
  refine DifferentiableOn.analyticAt_of_finiteDimensional (s := star ⁻¹' {y | AnalyticAt ℂ f y})
    (fun y hy => ?_) (hstar hf.eventually_analyticAt)
  simpa using (hy.differentiableAt.star_star).differentiableWithinAt
end FiniteDimensional
section Parametric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
section Integral
variable {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [MeasurableSpace α]
  [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
  {f : V × Y → E} {φ : α → Y} {g : α → ℂ} {K : Set Y}
end Integral
variable {f : V × ℂ → E} {c : ℂ} {R : ℝ}
variable [FiniteDimensional ℂ V]
end Parametric
end TauCeti
end

-- TauCeti.Analysis.Meromorphic.Conj
section
open ComplexConjugate Filter Topology
variable {f : ℂ → ℂ} {x : ℂ}
theorem AnalyticAt.conj_conj (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) (conj x) := by
  simpa only [Complex.star_def] using hf.star_star
@[simp]
theorem TauCeti.analyticAt_conj_conj_iff :
    AnalyticAt ℂ (conj ∘ f ∘ conj) x ↔ AnalyticAt ℂ f (conj x) :=
  ⟨fun hf ↦ by simpa [Function.comp_def] using hf.conj_conj, fun hf ↦ by
    simpa using hf.conj_conj⟩
theorem MeromorphicAt.conj_conj (hf : MeromorphicAt f x) :
    MeromorphicAt (conj ∘ f ∘ conj) (conj x) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, hn.conj_conj.congr (Eventually.of_forall fun z ↦ ?_)⟩
  simp
@[simp]
theorem TauCeti.meromorphicAt_conj_conj_iff :
    MeromorphicAt (conj ∘ f ∘ conj) x ↔ MeromorphicAt f (conj x) :=
  ⟨fun hf ↦ by simpa [Function.comp_def] using hf.conj_conj, fun hf ↦ by
    simpa using hf.conj_conj⟩
theorem Meromorphic.conj_conj (hf : Meromorphic f) : Meromorphic (conj ∘ f ∘ conj) :=
  fun _ ↦ TauCeti.meromorphicAt_conj_conj_iff.2 (hf _)
@[simp]
theorem TauCeti.meromorphicOrderAt_conj_conj :
    meromorphicOrderAt (conj ∘ f ∘ conj) x = meromorphicOrderAt f (conj x) := by
  by_cases hf : MeromorphicAt f (conj x)
  swap
  · rw [meromorphicOrderAt_of_not_meromorphicAt hf,
      meromorphicOrderAt_of_not_meromorphicAt (meromorphicAt_conj_conj_iff.not.2 hf)]
  
  have hconj : Tendsto conj (𝓝[≠] x) (𝓝[≠] (conj x)) :=
    Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin fun z hz ↦
      (starRingEnd ℂ).injective.ne hz
  cases h : meromorphicOrderAt f (conj x) with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff] at h ⊢
    filter_upwards [hconj.eventually h] with z hz
    simp [hz]
  | coe n =>
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 h
    refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_conj_conj_iff.2 hf)).2
      ⟨conj ∘ g ∘ conj, analyticAt_conj_conj_iff.2 hg, by simpa using hg0, ?_⟩
    filter_upwards [hconj.eventually hfg] with z hz
    simp [hz]
end

-- TauCeti.Analysis.Complex.SlitPlane
section
section
open Complex
open scoped NNReal
namespace TauCeti
theorem ofReal_add_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ∈ slitPlane := by
  refine (mem_slitPlane_iff.mp hz).imp (fun h ↦ ?_) (fun h ↦ by simpa using h)
  rw [add_re, ofReal_re]
  positivity
end TauCeti
namespace Complex
end Complex
end
end

-- TauCeti.Analysis.SpecialFunctions.Pow.Complex
section
section
open Complex ComplexConjugate Filter
open scoped Topology
namespace TauCeti
theorem ofReal_cpow_conj {r : ℝ} (hr : 0 ≤ r) (s : ℂ) :
    (r : ℂ) ^ conj s = conj ((r : ℂ) ^ s) := by
  rw [Complex.cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hr, Real.pi_pos.ne]), conj_ofReal]
end TauCeti
namespace Complex
end Complex
end
end

/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
已移植下列两条引理到本题使用的 Mathlib 版本。
-/
namespace Complex
open Real ComplexConjugate
lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hpi : (π : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg pi_pos.le]
    exact pi_pos.ne
  have h := cpow_conj (π : ℂ) (-s / 2) hpi
  rw [conj_ofReal] at h
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← h]
  congr 2 <;> simp [map_div₀, map_neg, map_ofNat]
lemma Gammaℂ_conj (s : ℂ) : Gammaℂ (conj s) = conj (Gammaℂ s) := by
  have h2pi : ((2 : ℂ) * π).arg ≠ π := by
    rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      arg_ofReal_of_nonneg (by positivity)]
    exact pi_pos.ne
  have h := cpow_conj ((2 : ℂ) * π) (-s) h2pi
  rw [map_mul, conj_ofReal, map_ofNat] at h
  rw [Gammaℂ_def, Gammaℂ_def, map_mul, map_mul, ← Gamma_conj, ← h, map_neg, map_ofNat]
end Complex

-- TauCeti.NumberTheory.LFunctions.Data.Basic
section
open Complex ComplexConjugate Filter Topology
namespace TauCeti.LFunctions
structure AnalyticLFunctionData where
  
  coeff : ℕ → ℂ
  
  conductor : ℕ+
  
  gammaR : Multiset ℂ
  
  gammaC : Multiset ℂ
  
  rootNumber : ℂ
  

  completed : ℂ → ℂ
  

  polarOrder : ℂ →₀ ℕ
namespace AnalyticLFunctionData
variable (d : AnalyticLFunctionData)
def degree : ℕ := d.gammaR.card + 2 * d.gammaC.card
theorem degree_def : d.degree = d.gammaR.card + 2 * d.gammaC.card := (rfl)
noncomputable def gammaFactor (s : ℂ) : ℂ :=
  (d.gammaR.map fun μ ↦ Gammaℝ (s + μ)).prod * (d.gammaC.map fun ν ↦ Gammaℂ (s + ν)).prod
theorem gammaFactor_def (s : ℂ) :
    d.gammaFactor s =
      (d.gammaR.map fun μ ↦ Gammaℝ (s + μ)).prod * (d.gammaC.map fun ν ↦ Gammaℂ (s + ν)).prod :=
  (rfl)
noncomputable def dual : AnalyticLFunctionData where
  coeff n := conj (d.coeff n)
  conductor := d.conductor
  gammaR := d.gammaR.map conj
  gammaC := d.gammaC.map conj
  rootNumber := conj d.rootNumber
  completed := conj ∘ d.completed ∘ conj
  polarOrder := d.polarOrder.mapDomain conj
@[simp]
theorem dual_conductor : d.dual.conductor = d.conductor := (rfl)
@[simp]
theorem dual_gammaR : d.dual.gammaR = d.gammaR.map conj := (rfl)
@[simp]
theorem dual_gammaC : d.dual.gammaC = d.gammaC.map conj := (rfl)
@[simp]
theorem dual_completed : d.dual.completed = conj ∘ d.completed ∘ conj := (rfl)
theorem dual_completed_apply (s : ℂ) : d.dual.completed s = conj (d.completed (conj s)) := (rfl)
@[simp]
theorem dual_polarOrder_apply (s : ℂ) : d.dual.polarOrder s = d.polarOrder (conj s) := by
  conv_lhs => rw [← Complex.conj_conj s]
  exact Finsupp.mapDomain_apply (starRingEnd ℂ).injective _ _
theorem gammaFactor_dual (s : ℂ) : d.dual.gammaFactor s = conj (d.gammaFactor (conj s)) := by
  simp [gammaFactor_def, map_multiset_prod, Multiset.map_map,
    ← Complex.Gammaℝ_conj, ← Complex.Gammaℂ_conj]
structure HasDirichletAgreement : Prop where
  coeff_one : d.coeff 1 = 1
  degree_pos : 0 < d.degree
  completed_eq : ∀ s : ℂ, 1 < s.re →
    d.completed s = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * LSeries d.coeff s
structure HasMeromorphicContinuation : Prop where
  meromorphic : Meromorphic d.completed
  meromorphicOrderAt_eq : ∀ p : ℂ, d.polarOrder p ≠ 0 →
    meromorphicOrderAt d.completed p = (-(d.polarOrder p : ℤ) : WithTop ℤ)
  analyticAt : ∀ p : ℂ, d.polarOrder p = 0 → AnalyticAt ℂ d.completed p
structure HasFunctionalEquation : Prop where
  norm_rootNumber : ‖d.rootNumber‖ = 1
  polarOrder_one_sub_conj : ∀ s : ℂ, d.polarOrder (1 - conj s) = d.polarOrder s
  completed_eq : ∀ s : ℂ, d.polarOrder s = 0 → d.polarOrder (1 - conj s) = 0 →
    d.completed s = d.rootNumber * d.dual.completed (1 - s)
variable {d}
theorem HasMeromorphicContinuation.dual (h : d.HasMeromorphicContinuation) :
    d.dual.HasMeromorphicContinuation where
  meromorphic := h.meromorphic.conj_conj
  meromorphicOrderAt_eq p hp := by
    rw [dual_polarOrder_apply] at hp ⊢
    rw [dual_completed, meromorphicOrderAt_conj_conj, h.meromorphicOrderAt_eq _ hp]
  analyticAt p hp := by
    rw [dual_polarOrder_apply] at hp
    rw [dual_completed, analyticAt_conj_conj_iff]
    exact h.analyticAt _ hp
theorem HasFunctionalEquation.eventuallyEq (h : d.HasFunctionalEquation) (s : ℂ) :
    d.completed =ᶠ[𝓝[≠] s] fun z ↦ d.rootNumber * d.dual.completed (1 - z) := by
  have hfin : (d.polarOrder.support : Set ℂ).Finite := d.polarOrder.support.finite_toSet
  have hfin' : ((fun z : ℂ ↦ 1 - conj z) ⁻¹' (d.polarOrder.support : Set ℂ)).Finite :=
    hfin.preimage (Function.Injective.injOn fun a b hab ↦
      (starRingEnd ℂ).injective (sub_right_injective hab))
  filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite univ_mem (hfin.union hfin').to_subtype]
    with z hz
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
    Set.mem_preimage, true_and, not_or, not_not] at hz
  exact h.completed_eq z hz.1 hz.2
end AnalyticLFunctionData
end TauCeti.LFunctions
end

-- TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
section
open ComplexConjugate Filter Topology Polynomial
namespace TauCeti.LFunctions.AnalyticLFunctionData
variable (d : AnalyticLFunctionData)
noncomputable def polarPolynomial : ℂ[X] :=
  d.polarOrder.prod fun p n ↦ (X - C p) ^ n
theorem polarPolynomial_def :
    d.polarPolynomial = d.polarOrder.prod fun p n ↦ (X - C p) ^ n := (rfl)
theorem polarPolynomial_eval (s : ℂ) :
    d.polarPolynomial.eval s = ∏ p ∈ d.polarOrder.support, (s - p) ^ d.polarOrder p := by
  classical
  simp [polarPolynomial_def, Finsupp.prod, Polynomial.eval_prod]
@[simp]
theorem meromorphicOrderAt_polarPolynomial (s : ℂ) :
    meromorphicOrderAt (fun z ↦ d.polarPolynomial.eval z) s = (d.polarOrder s : ℕ) := by
  classical
  simp_rw [polarPolynomial_eval]
  rw [meromorphicOrderAt_fun_prod (fun p _ ↦ by fun_prop)]
  rw [Finset.sum_eq_single s]
  · exact meromorphicOrderAt_pow_id_sub_const
  · intro p _ hps
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ (z - p) ^ d.polarOrder p) s := by fun_prop
    exact ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hps)))
  · intro hs
    simpa [Finsupp.notMem_support_iff.mp hs] using meromorphicOrderAt_const s (1 : ℂ)
@[simp]
theorem polarPolynomial_eval_eq_zero_iff (s : ℂ) :
    d.polarPolynomial.eval s = 0 ↔ d.polarOrder s ≠ 0 := by
  have ha := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) d.polarPolynomial s trivial
  apply not_iff_not.mp
  simpa using ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.symm
theorem natDegree_polarPolynomial :
    d.polarPolynomial.natDegree = ∑ p ∈ d.polarOrder.support, d.polarOrder p := by
  classical
  rw [polarPolynomial_def, Finsupp.prod,
    natDegree_prod_of_monic _ _ fun p _ ↦ (monic_X_sub_C p).pow _]
  simp [natDegree_pow]
theorem dual_polarPolynomial_eval (s : ℂ) :
    d.dual.polarPolynomial.eval s = conj (d.polarPolynomial.eval (conj s)) := by
  classical
  have hmap : d.dual.polarOrder = d.polarOrder.mapDomain conj := by
    ext p
    conv_rhs => rw [← Complex.conj_conj p]
    rw [dual_polarOrder_apply, Finsupp.mapDomain_apply (starRingEnd ℂ).injective]
  rw [polarPolynomial_def, hmap, Finsupp.prod_mapDomain_index_inj (starRingEnd ℂ).injective,
    polarPolynomial_eval, map_prod]
  simp [Finsupp.prod, Polynomial.eval_prod]
theorem HasFunctionalEquation.polarPolynomial_eval_one_sub {d : AnalyticLFunctionData}
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.polarPolynomial.eval (1 - s) =
      (-1) ^ d.polarPolynomial.natDegree * d.dual.polarPolynomial.eval s := by
  classical
  have hmap : d.dual.polarOrder = d.polarOrder.mapDomain (1 - ·) := by
    ext p
    have hord : d.dual.polarOrder (1 - (1 - p)) = d.polarOrder (1 - p) := by
      rw [dual_polarOrder_apply, map_sub, map_one, hfe.polarOrder_one_sub_conj]
    conv_rhs => rw [← sub_sub_cancel 1 p]
    rw [Finsupp.mapDomain_apply sub_right_injective, ← hord, sub_sub_cancel]
  rw [natDegree_polarPolynomial, polarPolynomial_def, polarPolynomial_def, hmap,
    Finsupp.prod_mapDomain_index_inj sub_right_injective, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← mul_pow]
  congr 1
  ring
noncomputable def entireCompletion : ℂ → ℂ :=
  toMeromorphicNFOn (fun s ↦ d.polarPolynomial.eval s * d.completed s) Set.univ
theorem entireCompletion_def : d.entireCompletion =
    toMeromorphicNFOn (fun s ↦ d.polarPolynomial.eval s * d.completed s) Set.univ := (rfl)
variable {d} (h : d.HasMeromorphicContinuation)
include h
private theorem meromorphic_polarPolynomial_mul :
    Meromorphic (fun s ↦ d.polarPolynomial.eval s * d.completed s) :=
  fun s ↦ (AnalyticOnNhd.eval_polynomial d.polarPolynomial s trivial).meromorphicAt.mul
    (h.meromorphic s)
theorem HasMeromorphicContinuation.entireCompletion_eventuallyEq (s : ℂ) :
    d.entireCompletion =ᶠ[𝓝[≠] s] fun z ↦ d.polarPolynomial.eval z * d.completed z := by
  rw [entireCompletion_def]
  exact (meromorphic_polarPolynomial_mul h).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ s)
theorem HasMeromorphicContinuation.meromorphicOrderAt_entireCompletion (s : ℂ) :
    meromorphicOrderAt d.entireCompletion s =
      meromorphicOrderAt d.completed s + (d.polarOrder s : ℕ) := by
  rw [meromorphicOrderAt_congr (h.entireCompletion_eventuallyEq s),
    fun_meromorphicOrderAt_mul
      (AnalyticOnNhd.eval_polynomial d.polarPolynomial s trivial).meromorphicAt (h.meromorphic s),
    meromorphicOrderAt_polarPolynomial, add_comm]
theorem HasMeromorphicContinuation.analyticAt_entireCompletion (s : ℂ) :
    AnalyticAt ℂ d.entireCompletion s := by
  have hnf := meromorphicNFOn_toMeromorphicNFOn
    (fun z ↦ d.polarPolynomial.eval z * d.completed z) Set.univ (Set.mem_univ s)
  apply hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [← entireCompletion_def, h.meromorphicOrderAt_entireCompletion]
  by_cases hs : d.polarOrder s = 0
  · simpa [hs] using (h.analyticAt s hs).meromorphicOrderAt_nonneg
  · rw [h.meromorphicOrderAt_eq s hs]
    simp
theorem HasMeromorphicContinuation.differentiable_entireCompletion :
    Differentiable ℂ d.entireCompletion :=
  fun s ↦ (h.analyticAt_entireCompletion s).differentiableAt
theorem HasMeromorphicContinuation.entireCompletion_eq {s : ℂ} (hs : d.polarOrder s = 0) :
    d.entireCompletion s = d.polarPolynomial.eval s * d.completed s := by
  rw [entireCompletion_def]
  exact toMeromorphicNFOn_apply_of_analyticAt (meromorphic_polarPolynomial_mul h)
    ((AnalyticOnNhd.eval_polynomial d.polarPolynomial s trivial).mul (h.analyticAt s hs))
theorem HasMeromorphicContinuation.entireCompletion_unique {F : ℂ → ℂ}
    (hF : Continuous F)
    (heq : ∀ s, d.polarOrder s = 0 → F s = d.polarPolynomial.eval s * d.completed s) :
    F = d.entireCompletion := by
  funext s
  apply Filter.EventuallyEq.eq_of_nhds
  apply (hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (h.analyticAt_entireCompletion s).continuousAt).mp
  have hfin := d.polarOrder.support.finite_toSet
  filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite (x := s) univ_mem hfin.to_subtype]
    with z hz
  have hz0 : d.polarOrder z = 0 := by simpa using hz.2
  rw [heq z hz0, h.entireCompletion_eq hz0]
theorem HasMeromorphicContinuation.meromorphicOrderAt_dual_entireCompletion_conj (s : ℂ) :
    meromorphicOrderAt d.dual.entireCompletion (conj s) =
      meromorphicOrderAt d.entireCompletion s := by
  rw [h.dual.meromorphicOrderAt_entireCompletion, h.meromorphicOrderAt_entireCompletion,
    dual_completed, TauCeti.meromorphicOrderAt_conj_conj, dual_polarOrder_apply,
    Complex.conj_conj]
theorem HasFunctionalEquation.meromorphicOrderAt_entireCompletion_one_sub
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    meromorphicOrderAt d.entireCompletion (1 - s) =
      meromorphicOrderAt d.dual.entireCompletion s := by
  have hε : d.rootNumber ≠ 0 := norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber])
  have hc : meromorphicOrderAt d.completed (1 - s) = meromorphicOrderAt d.dual.completed s := by
    rw [meromorphicOrderAt_congr (hfe.eventuallyEq (1 - s)),
      show (fun z ↦ d.rootNumber * d.dual.completed (1 - z)) =
        d.rootNumber • (d.dual.completed ∘ fun z ↦ 1 - z) by
          funext z; simp [Function.comp_def, smul_eq_mul],
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hε,
      meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp), sub_sub_cancel]
  rw [h.meromorphicOrderAt_entireCompletion, h.dual.meromorphicOrderAt_entireCompletion, hc,
    dual_polarOrder_apply, ← hfe.polarOrder_one_sub_conj (conj s), Complex.conj_conj]
theorem HasFunctionalEquation.meromorphicOrderAt_entireCompletion_one_sub_conj
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    meromorphicOrderAt d.entireCompletion (1 - conj s) =
      meromorphicOrderAt d.entireCompletion s := by
  rw [hfe.meromorphicOrderAt_entireCompletion_one_sub h,
    h.meromorphicOrderAt_dual_entireCompletion_conj]
theorem HasMeromorphicContinuation.dual_entireCompletion (s : ℂ) :
    d.dual.entireCompletion s = conj (d.entireCompletion (conj s)) := by
  have heq : (fun z ↦ conj (d.entireCompletion (conj z))) = d.dual.entireCompletion := by
    apply h.dual.entireCompletion_unique
    · exact Complex.continuous_conj.comp
        (h.differentiable_entireCompletion.continuous.comp Complex.continuous_conj)
    · intro z hz
      rw [dual_polarOrder_apply] at hz
      rw [h.entireCompletion_eq hz, map_mul, ← dual_polarPolynomial_eval, dual_completed_apply]
  exact (congrFun heq s).symm
theorem HasFunctionalEquation.entireCompletion_one_sub (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.entireCompletion (1 - s) =
      (-1) ^ d.polarPolynomial.natDegree * d.rootNumber * d.dual.entireCompletion s := by
  have heq : (fun z ↦ (-1) ^ d.polarPolynomial.natDegree * d.rootNumber *
      d.dual.entireCompletion (1 - z)) = d.entireCompletion := by
    apply h.entireCompletion_unique
    · exact continuous_const.mul
        (h.dual.differentiable_entireCompletion.continuous.comp
          (continuous_const.sub continuous_id))
    · intro z hz
      have hz' : d.dual.polarOrder (1 - z) = 0 := by
        rw [dual_polarOrder_apply, map_sub, map_one, hfe.polarOrder_one_sub_conj, hz]
      rw [h.dual.entireCompletion_eq hz',
        hfe.completed_eq z hz (by rw [hfe.polarOrder_one_sub_conj, hz])]
      have hp := hfe.polarPolynomial_eval_one_sub (1 - z)
      rw [sub_sub_cancel] at hp
      rw [hp]
      ring
  exact (congrFun heq (1 - s)).symm.trans (by rw [sub_sub_cancel])
theorem HasFunctionalEquation.entireCompletion_one_sub_eq_mul_conj_conj
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.entireCompletion (1 - s) =
      (-1) ^ d.polarPolynomial.natDegree * d.rootNumber *
        conj (d.entireCompletion (conj s)) := by
  rw [hfe.entireCompletion_one_sub h, h.dual_entireCompletion]
theorem HasFunctionalEquation.entireCompletion_eq_zero_iff_one_sub_conj
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.entireCompletion (1 - conj s) = 0 ↔ d.entireCompletion s = 0 := by
  have hc : (-1 : ℂ) ^ d.polarPolynomial.natDegree * d.rootNumber ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber]))
  rw [hfe.entireCompletion_one_sub_eq_mul_conj_conj h (conj s), Complex.conj_conj,
    mul_eq_zero, or_iff_right hc, map_eq_zero]
theorem HasFunctionalEquation.entireCompletion_ne_zero_of_re_nonpos
    (hfe : d.HasFunctionalEquation) (h1 : ∀ z : ℂ, 1 ≤ z.re → d.entireCompletion z ≠ 0)
    {s : ℂ} (hs : s.re ≤ 0) : d.entireCompletion s ≠ 0 :=
  mt (hfe.entireCompletion_eq_zero_iff_one_sub_conj h s).mpr <|
    h1 (1 - conj s) (by simp; linarith)
theorem HasFunctionalEquation.re_mem_Ioo_of_entireCompletion_eq_zero
    (hfe : d.HasFunctionalEquation) (h1 : ∀ z : ℂ, 1 ≤ z.re → d.entireCompletion z ≠ 0)
    {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) : ρ.re ∈ Set.Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hfe.entireCompletion_ne_zero_of_re_nonpos h h1 (not_lt.mp hle) hρ
  · by_contra hle
    exact h1 ρ (not_lt.mp hle) hρ
end TauCeti.LFunctions.AnalyticLFunctionData
end

-- TauCeti.NumberTheory.LFunctions.Data.Comparison
section
namespace TauCeti.LFunctions.AnalyticLFunctionData
structure EqOffZero (d e : AnalyticLFunctionData) : Prop where
  
  coeff_eq : ∀ n : ℕ, n ≠ 0 → d.coeff n = e.coeff n
  
  conductor_eq : d.conductor = e.conductor
  
  gammaR_eq : d.gammaR = e.gammaR
  
  gammaC_eq : d.gammaC = e.gammaC
  
  rootNumber_eq : d.rootNumber = e.rootNumber
  
  completed_eq : d.completed = e.completed
  
  polarOrder_eq : d.polarOrder = e.polarOrder
variable {d e f : AnalyticLFunctionData}
theorem EqOffZero.gammaFactor_eq (h : d.EqOffZero e) : d.gammaFactor = e.gammaFactor := by
  funext s
  simp only [gammaFactor_def, h.gammaR_eq, h.gammaC_eq]
end TauCeti.LFunctions.AnalyticLFunctionData
end

-- TauCeti.NumberTheory.LSeries.CoefficientGrowth
section
open Asymptotics Filter Finset
open scoped Topology
namespace LSeriesSummable
theorem isBigO_sum_norm {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f s)
    (hs : 0 ≤ s.re) :
    (fun n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ s.re := by
  refine isBigO_iff.mpr ⟨∑' k, ‖LSeries.term f s k‖, Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc
    ∑ k ∈ Icc 1 n, ‖f k‖
      = ∑ k ∈ Icc 1 n, ‖LSeries.term f s k‖ * (k : ℝ) ^ s.re := by
        apply sum_congr rfl
        intro k hk
        have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
        rw [LSeries.norm_term_eq, if_neg hk0, div_mul_cancel₀ _
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) _).ne']
    _ ≤ ∑ k ∈ Icc 1 n, ‖LSeries.term f s k‖ * (n : ℝ) ^ s.re := by
        apply sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast (mem_Icc.mp hk).2) hs)
          (norm_nonneg _)
    _ = (∑ k ∈ Icc 1 n, ‖LSeries.term f s k‖) * (n : ℝ) ^ s.re :=
        (sum_mul _ _ _).symm
    _ ≤ (∑' k, ‖LSeries.term f s k‖) * (n : ℝ) ^ s.re :=
        mul_le_mul_of_nonneg_right (h.norm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
end LSeriesSummable
namespace TauCeti.LSeries
theorem abscissaOfAbsConv_le_iff_sum_norm_isBigO {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    _root_.LSeries.abscissaOfAbsConv f ≤ (r : EReal) ↔
      ∀ t : ℝ, r < t →
        (fun n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ t := by
  constructor
  · intro h t ht
    have hsum : LSeriesSummable f (t : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (h.trans_lt (by exact_mod_cast ht))
    simpa using hsum.isBigO_sum_norm (by simpa using hr.trans ht.le)
  · intro h
    apply _root_.LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro t ht
    obtain ⟨u, hru, hut⟩ := exists_between ht
    exact LSeriesSummable_of_sum_norm_bigO (h u hru) (hr.trans hru.le) (by simpa using hut)
end TauCeti.LSeries
end

-- TauCeti.NumberTheory.LFunctions.Data.Growth
section
open Asymptotics Filter Finset
open scoped Topology
namespace TauCeti.LFunctions.AnalyticLFunctionData
def HasAverageCoefficientGrowth (d : AnalyticLFunctionData) : Prop :=
  ∀ t : ℝ, 1 < t →
    (fun n ↦ ∑ k ∈ Icc 1 n, ‖d.coeff k‖) =O[atTop] fun n ↦ (n : ℝ) ^ t
variable {d e : AnalyticLFunctionData}
theorem hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le :
    d.HasAverageCoefficientGrowth ↔ LSeries.abscissaOfAbsConv d.coeff ≤ 1 := by
  exact (TauCeti.LSeries.abscissaOfAbsConv_le_iff_sum_norm_isBigO zero_le_one).symm
theorem HasAverageCoefficientGrowth.LSeriesSummable (h : d.HasAverageCoefficientGrowth)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable d.coeff s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le.mp h).trans_lt (by exact_mod_cast hs))
end TauCeti.LFunctions.AnalyticLFunctionData
end

-- TauCeti.Analysis.Calculus.FDeriv.Multiset
section
variable {𝕜 E A ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  {m : Multiset ι} {f : ι → E → A} {x : E} {s : Set E}
theorem DifferentiableAt.fun_multisetProd (hf : ∀ i ∈ m, DifferentiableAt 𝕜 (f i) x) :
    DifferentiableAt 𝕜 (fun y ↦ (m.map fun i ↦ f i y).prod) x := by
  classical
  exact (HasFDerivAt.multiset_prod (fun i hi ↦ (hf i hi).hasFDerivAt)).differentiableAt
theorem Differentiable.fun_multisetProd (hf : ∀ i ∈ m, Differentiable 𝕜 (f i)) :
    Differentiable 𝕜 (fun x ↦ (m.map fun i ↦ f i x).prod) :=
  fun x ↦ DifferentiableAt.fun_multisetProd (fun i hi ↦ hf i hi x)
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
section
namespace Complex
theorem Gammaℂ_eq_zero_iff (z : ℂ) : Gammaℂ z = 0 ↔ ∃ n : ℕ, z = -(n : ℂ) := by
  simp [Gammaℂ_def, Real.pi_ne_zero, Gamma_eq_zero_iff]
end Complex
end

-- TauCeti.NumberTheory.LFunctions.GammaFactor.Basic
section
open Complex
namespace TauCeti.LFunctions.AnalyticLFunctionData
variable (d : AnalyticLFunctionData)
noncomputable def invGammaFactor (s : ℂ) : ℂ := (d.gammaFactor s)⁻¹
theorem invGammaFactor_def (s : ℂ) : d.invGammaFactor s = (d.gammaFactor s)⁻¹ := (rfl)
theorem invGammaFactor_eq_inv : d.invGammaFactor = d.gammaFactor⁻¹ := (rfl)
theorem invGammaFactor_eq_prod (s : ℂ) :
    d.invGammaFactor s = (d.gammaR.map fun μ ↦ (Gammaℝ (s + μ))⁻¹).prod *
      (d.gammaC.map fun ν ↦ (Gammaℂ (s + ν))⁻¹).prod := by
  simp only [invGammaFactor_def, gammaFactor_def, mul_inv, Multiset.prod_map_inv]
theorem differentiable_invGammaFactor : Differentiable ℂ d.invGammaFactor := by
  rw [funext (d.invGammaFactor_eq_prod)]
  apply Differentiable.mul
  · apply Differentiable.fun_multisetProd
    intro μ _
    exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const μ)
  · apply Differentiable.fun_multisetProd
    intro ν _
    exact differentiable_Gammaℂ_inv.comp (differentiable_id.add_const ν)
theorem analyticAt_invGammaFactor (s : ℂ) : AnalyticAt ℂ d.invGammaFactor s :=
  d.differentiable_invGammaFactor.analyticAt s
theorem analyticAt_gammaFactor {s : ℂ} (hs : d.gammaFactor s ≠ 0) :
    AnalyticAt ℂ d.gammaFactor s := by
  have h := (d.analyticAt_invGammaFactor s).inv (by simpa [invGammaFactor_def] using hs)
  rw [invGammaFactor_eq_inv, inv_inv] at h
  exact h
@[simp]
theorem invGammaFactor_eq_zero_iff (s : ℂ) :
    d.invGammaFactor s = 0 ↔ d.gammaFactor s = 0 := by
  rw [invGammaFactor_def, inv_eq_zero]
theorem gammaFactor_eq_zero_iff (s : ℂ) :
    d.gammaFactor s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
      (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  simp only [gammaFactor_def, mul_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map,
    Gammaℝ_eq_zero_iff, Gammaℂ_eq_zero_iff]
theorem invGammaFactor_eq_zero_iff_exists (s : ℂ) :
    d.invGammaFactor s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
      (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  rw [invGammaFactor_eq_zero_iff, gammaFactor_eq_zero_iff]
theorem invGammaFactor_mul_gammaFactor {s : ℂ} (hs : d.gammaFactor s ≠ 0) :
    d.invGammaFactor s * d.gammaFactor s = 1 := by
  rw [invGammaFactor_def, inv_mul_cancel₀ hs]
theorem meromorphicOrderAt_invGammaFactor (s : ℂ) :
    meromorphicOrderAt d.invGammaFactor s = -meromorphicOrderAt d.gammaFactor s := by
  rw [invGammaFactor_eq_inv]
  exact meromorphicOrderAt_inv
theorem invGammaFactor_dual (s : ℂ) :
    d.dual.invGammaFactor s = star (d.invGammaFactor (star s)) := by
  simp only [invGammaFactor_def, gammaFactor_dual, Complex.star_def, map_inv₀]
end TauCeti.LFunctions.AnalyticLFunctionData
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.Order
section
open Complex Filter Topology
namespace Complex
theorem hasDerivAt_inv_Gamma_neg_nat (n : ℕ) :
    HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) ((-1 : ℂ) ^ n * n.factorial) (-(n : ℂ)) := by
  let q : ℂ → ℂ := fun s ↦ (Gamma s)⁻¹
  have hq : Differentiable ℂ q := differentiable_one_div_Gamma
  have he : q = fun s ↦ s * q (s + 1) := funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  
  change HasDerivAt q ((-1 : ℂ) ^ n * n.factorial) (-(n : ℂ))
  induction n with
  | zero =>
    have hd := (hasDerivAt_id (0 : ℂ)).mul
      ((hq ((0 : ℂ) + 1)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const 1))
    rw [he]
    simpa [q, Function.comp_def, Pi.mul_def] using hd
  | succ n ih =>
    have hp : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
    have hi : HasDerivAt q ((-1 : ℂ) ^ n * n.factorial) (-((n + 1 : ℕ) : ℂ) + 1) := by
      rw [hp]
      exact ih
    have hd := (hasDerivAt_id (-((n + 1 : ℕ) : ℂ))).mul
      (hi.comp (-((n + 1 : ℕ) : ℂ)) ((hasDerivAt_id _).add_const 1))
    have hqn : q (-(n : ℂ)) = 0 := by simp [q, Gamma_eq_zero_iff]
    simp only [Function.comp_def, Pi.mul_def, id_eq, hp, hqn, one_mul, mul_one, zero_add] at hd
    rw [he]
    convert hd using 1 <;> try rfl
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
@[simp]
theorem analyticOrderAt_inv_Gamma_neg_nat (n : ℕ) :
    analyticOrderAt (fun s : ℂ ↦ (Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
  apply (differentiable_one_div_Gamma.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp [Gamma_neg_nat_eq_zero]
  · rw [(hasDerivAt_inv_Gamma_neg_nat n).deriv]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
@[simp]
theorem meromorphicOrderAt_Gamma_neg_nat (n : ℕ) :
    meromorphicOrderAt Gamma (-(n : ℂ)) = -1 := by
  have hq : meromorphicOrderAt (fun s : ℂ ↦ (Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
    rw [(differentiable_one_div_Gamma.analyticAt _).meromorphicOrderAt_eq,
      analyticOrderAt_inv_Gamma_neg_nat]
    simp
  rw [← Pi.inv_def, meromorphicOrderAt_inv] at hq
  have h := congrArg Neg.neg hq
  simpa only [neg_neg] using h
theorem analyticAt_Gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : AnalyticAt ℂ Gamma s := by
  have h := (differentiable_one_div_Gamma.analyticAt s).inv (inv_ne_zero (Gamma_ne_zero hs))
  simpa only [Pi.inv_def, inv_inv] using h
theorem meromorphicOrderAt_Gamma_of_ne_neg_nat {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : meromorphicOrderAt Gamma s = 0 := by
  have ha := analyticAt_Gamma hs
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (Gamma_ne_zero hs)]
  simp
theorem meromorphicOrderAt_Gamma_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt Gamma s = -1 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  classical
  by_cases hs : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hs
    simp [meromorphicOrderAt_Gamma_neg_nat]
  · rw [meromorphicOrderAt_Gamma_of_ne_neg_nat (not_exists.mp hs)]
    simp [hs]
@[simp]
theorem meromorphicOrderAt_Gammaℝ (s : ℂ) :
    meromorphicOrderAt Gammaℝ s = meromorphicOrderAt Gamma (s / 2) := by
  have he : Gammaℝ = (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) *
      (Gamma ∘ fun z : ℂ ↦ z / 2) := funext Gammaℝ_def
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s := by
    fun_prop (disch := exact Or.inl (by simpa using Real.pi_pos))
  have hn : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [he, meromorphicOrderAt_mul_of_ne_zero ha hn]
  apply meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop)
  simp
@[simp]
theorem meromorphicOrderAt_Gammaℂ (s : ℂ) :
    meromorphicOrderAt Gammaℂ s = meromorphicOrderAt Gamma s := by
  have he : Gammaℂ = (fun z : ℂ ↦ 2 * (2 * Real.pi : ℂ) ^ (-z)) * Gamma :=
    funext Gammaℂ_def
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ 2 * (2 * Real.pi : ℂ) ^ (-z)) s := by
    have hp : (2 * Real.pi : ℂ) ∈ slitPlane :=
      Or.inl (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    exact analyticAt_const.mul (analyticAt_const.cpow (by fun_prop) hp)
  have hn : 2 * (2 * Real.pi : ℂ) ^ (-s) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [he, meromorphicOrderAt_mul_of_ne_zero ha hn]
theorem meromorphicOrderAt_Gammaℝ_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt Gammaℝ s = -1 ↔ ∃ n : ℕ, s = -(2 * (n : ℂ)) := by
  rw [meromorphicOrderAt_Gammaℝ, meromorphicOrderAt_Gamma_eq_neg_one_iff]
  simp only [div_eq_iff (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul, mul_comm]
theorem meromorphicOrderAt_Gammaℂ_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt Gammaℂ s = -1 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  rw [meromorphicOrderAt_Gammaℂ, meromorphicOrderAt_Gamma_eq_neg_one_iff]
end Complex
namespace TauCeti
theorem meromorphicNFOn_Gammaℝ : MeromorphicNFOn Gammaℝ Set.univ :=
  meromorphicNFOn_inv.mp <| AnalyticOnNhd.meromorphicNFOn <|
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_Gammaℝ_inv
theorem meromorphicNFOn_Gammaℂ : MeromorphicNFOn Gammaℂ Set.univ :=
  meromorphicNFOn_inv.mp <| AnalyticOnNhd.meromorphicNFOn <|
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_Gammaℂ_inv
theorem meromorphic_Gammaℝ : Meromorphic Gammaℝ :=
  meromorphicOn_univ.mp meromorphicNFOn_Gammaℝ.meromorphicOn
theorem meromorphic_Gammaℂ : Meromorphic Gammaℂ :=
  meromorphicOn_univ.mp meromorphicNFOn_Gammaℂ.meromorphicOn
end TauCeti
namespace Complex
theorem meromorphicOrderAt_Gammaℝ_eq_zero_iff (s : ℂ) :
    meromorphicOrderAt Gammaℝ s = 0 ↔ Gammaℝ s ≠ 0 :=
  (TauCeti.meromorphicNFOn_Gammaℝ (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff
theorem meromorphicOrderAt_Gammaℂ_eq_zero_iff (s : ℂ) :
    meromorphicOrderAt Gammaℂ s = 0 ↔ Gammaℂ s ≠ 0 :=
  (TauCeti.meromorphicNFOn_Gammaℂ (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff
end Complex
end

-- TauCeti.Analysis.Meromorphic.Multiset
section
variable {𝕜 𝕜' ι : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {m : Multiset ι} {f : ι → 𝕜 → 𝕜'} {x : 𝕜} {U : Set 𝕜}
theorem MeromorphicAt.multisetProd (hf : ∀ i ∈ m, MeromorphicAt (f i) x) :
    MeromorphicAt (m.map f).prod x := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Pi.one_def]
    exact MeromorphicAt.const (1 : 𝕜') x
  | cons i m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf i (Multiset.mem_cons_self _ _)).mul
      (ih fun j hj ↦ hf j (Multiset.mem_cons_of_mem hj))
theorem MeromorphicAt.fun_multisetProd (hf : ∀ i ∈ m, MeromorphicAt (f i) x) :
    MeromorphicAt (fun z ↦ (m.map fun i ↦ f i z).prod) x := by
  convert MeromorphicAt.multisetProd hf using 1
  funext z
  simp only [Pi.multiset_prod_apply, Multiset.map_map, Function.comp_def]
theorem meromorphicOrderAt_multisetProd (hf : ∀ i ∈ m, MeromorphicAt (f i) x) :
    meromorphicOrderAt (m.map f).prod x = (m.map fun i ↦ meromorphicOrderAt (f i) x).sum := by
  induction m using Multiset.induction_on with
  | empty =>
    classical
    simp [Pi.one_def, meromorphicOrderAt_const]
  | cons i m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [meromorphicOrderAt_mul (hf i (Multiset.mem_cons_self _ _))
      (MeromorphicAt.multisetProd (fun j hj ↦ hf j (Multiset.mem_cons_of_mem hj))),
      ih (fun j hj ↦ hf j (Multiset.mem_cons_of_mem hj))]
theorem meromorphicOrderAt_fun_multisetProd (hf : ∀ i ∈ m, MeromorphicAt (f i) x) :
    meromorphicOrderAt (fun z ↦ (m.map fun i ↦ f i z).prod) x =
      (m.map fun i ↦ meromorphicOrderAt (f i) x).sum := by
  convert meromorphicOrderAt_multisetProd hf using 1
  congr 1
  funext z
  simp only [Pi.multiset_prod_apply, Multiset.map_map, Function.comp_def]
end

-- TauCeti.NumberTheory.LFunctions.GammaFactor.Order
section
open Complex
namespace TauCeti.LFunctions.AnalyticLFunctionData
variable (d : AnalyticLFunctionData)
private theorem sum_orders_eq_neg_countP {ι : Type*} (m : Multiset ι)
    (p : ι → Prop) [DecidablePred p]
    (f : ι → WithTop ℤ) (hf : ∀ i, f i = if p i then -1 else 0) :
    (m.map f).sum = (-(m.countP p : ℤ) : WithTop ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, hf, ih, Multiset.countP_cons]
    split_ifs <;> simp [Nat.cast_add, add_comm]
open Classical in
private theorem gammaR_order (z : ℂ) : meromorphicOrderAt Gammaℝ z =
    if (∃ n : ℕ, z = -(2 * (n : ℂ))) then -1 else 0 := by
  split_ifs with hz
  · exact (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff z).mpr hz
  · exact (meromorphicOrderAt_Gammaℝ_eq_zero_iff z).mpr
      (by rwa [Ne, Gammaℝ_eq_zero_iff])
open Classical in
private theorem gammaC_order (z : ℂ) : meromorphicOrderAt Gammaℂ z =
    if (∃ n : ℕ, z = -(n : ℂ)) then -1 else 0 := by
  split_ifs with hz
  · exact (meromorphicOrderAt_Gammaℂ_eq_neg_one_iff z).mpr hz
  · exact (meromorphicOrderAt_Gammaℂ_eq_zero_iff z).mpr
      (by rwa [Ne, Gammaℂ_eq_zero_iff])
theorem meromorphicOrderAt_gammaFactor (s : ℂ) :
    meromorphicOrderAt d.gammaFactor s =
      (d.gammaR.map fun μ ↦ meromorphicOrderAt Gammaℝ (s + μ)).sum +
        (d.gammaC.map fun ν ↦ meromorphicOrderAt Gammaℂ (s + ν)).sum := by
  have hR (μ : ℂ) : MeromorphicAt (fun z : ℂ ↦ Gammaℝ (z + μ)) s :=
    (TauCeti.meromorphic_Gammaℝ (s + μ)).comp_analyticAt (g := fun z : ℂ ↦ z + μ) (by fun_prop)
  have hC (ν : ℂ) : MeromorphicAt (fun z : ℂ ↦ Gammaℂ (z + ν)) s :=
    (TauCeti.meromorphic_Gammaℂ (s + ν)).comp_analyticAt (g := fun z : ℂ ↦ z + ν) (by fun_prop)
  have heq : d.gammaFactor = (fun z ↦ (d.gammaR.map fun μ ↦ Gammaℝ (z + μ)).prod) *
      (fun z ↦ (d.gammaC.map fun ν ↦ Gammaℂ (z + ν)).prod) := by
    funext z
    exact d.gammaFactor_def z
  rw [heq, meromorphicOrderAt_mul (MeromorphicAt.fun_multisetProd (fun μ _ ↦ hR μ))
    (MeromorphicAt.fun_multisetProd (fun ν _ ↦ hC ν)),
    meromorphicOrderAt_fun_multisetProd (fun μ _ ↦ hR μ),
    meromorphicOrderAt_fun_multisetProd (fun ν _ ↦ hC ν)]
  simp only [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
open Classical in
theorem meromorphicOrderAt_gammaFactor_eq_neg_count (s : ℂ) :
    meromorphicOrderAt d.gammaFactor s =
      (-((d.gammaR.countP fun μ ↦ ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) +
        (d.gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ))) : ℤ) := by
  rw [d.meromorphicOrderAt_gammaFactor,
    sum_orders_eq_neg_countP _ _ _ (fun μ ↦ gammaR_order (s + μ)),
    sum_orders_eq_neg_countP _ _ _ (fun ν ↦ gammaC_order (s + ν))]
  simp [add_comm]
open Classical in
theorem meromorphicOrderAt_invGammaFactor_eq_count (s : ℂ) :
    meromorphicOrderAt d.invGammaFactor s =
      (((d.gammaR.countP fun μ ↦ ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) +
        (d.gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ))) : ℕ) := by
  rw [d.meromorphicOrderAt_invGammaFactor, d.meromorphicOrderAt_gammaFactor_eq_neg_count]
  simp
open Classical in
theorem analyticOrderAt_invGammaFactor_eq_count (s : ℂ) :
    analyticOrderAt d.invGammaFactor s =
      (((d.gammaR.countP fun μ ↦ ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) +
        (d.gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ))) : ℕ) := by
  have hm := d.meromorphicOrderAt_invGammaFactor_eq_count s
  rw [(d.analyticAt_invGammaFactor s).meromorphicOrderAt_eq] at hm
  cases ho : analyticOrderAt d.invGammaFactor s with
  | top =>
    simp only [ho, ENat.map_top] at hm
    exact (WithTop.top_ne_coe hm).elim
  | coe n =>
    simp only [ho, ENat.map_natCast] at hm
    have hn : n = (d.gammaR.countP fun μ ↦ ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) +
        (d.gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ)) := by exact_mod_cast hm
    simp [hn]
end TauCeti.LFunctions.AnalyticLFunctionData
end

-- TauCeti.Analysis.Complex.FiniteOrder
section
open Complex Filter Asymptotics Bornology
namespace TauCeti
def IsFiniteOrder (f : ℂ → ℂ) : Prop := ∃ A : ℝ, OrderLE f A
variable {f g : ℂ → ℂ} {A : ℝ}
theorem isFiniteOrder_def : IsFiniteOrder f ↔ ∃ A : ℝ, OrderLE f A := Iff.rfl
namespace IsFiniteOrder
end IsFiniteOrder
end TauCeti
end

-- TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder
section
namespace TauCeti.LFunctions.AnalyticLFunctionData
abbrev IsFiniteOrder (d : AnalyticLFunctionData) : Prop :=
  TauCeti.IsFiniteOrder d.entireCompletion
variable {d e : AnalyticLFunctionData}
theorem isFiniteOrder_def : d.IsFiniteOrder ↔ ∃ A : ℝ, OrderLE d.entireCompletion A :=
  TauCeti.isFiniteOrder_def
end TauCeti.LFunctions.AnalyticLFunctionData
end

-- TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
section
open Real Filter Asymptotics Bornology Topology
namespace TauCeti
theorem orderLE_one_of_norm_le_exp_mul_log {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ s, ‖f s‖ ≤ exp (C * (1 + ‖s‖) * log (2 + ‖s‖))) : OrderLE f 1 := by
  rw [orderLE_def]
  intro p hp
  have ho := (Real.isLittleO_add_one_mul_log_add_two_rpow hp).const_mul_left C
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually ho.eventuallyLE] with s hs
  simp only [Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]
  apply (hf s).trans
  apply exp_le_exp.mpr
  have hpow : 0 ≤ ‖s‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [abs_of_nonneg hpow] at hs
  calc
    C * (1 + ‖s‖) * log (2 + ‖s‖) ≤ |C * ((1 + ‖s‖) * log (2 + ‖s‖))| := by
      simpa only [mul_assoc] using le_abs_self (C * ((1 + ‖s‖) * log (2 + ‖s‖)))
    _ ≤ ‖s‖ ^ p := hs
end TauCeti
end

-- TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
section
open Complex Set Filter Asymptotics Bornology
open scoped Topology
namespace TauCeti.PhragmenLindelof
theorem isBigO_exp_rpow_exp_exp_vertical_strip (a b A B : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun z : ℂ ↦ Real.exp (B * ‖z‖ ^ A))
      =O[comap (fun z : ℂ ↦ |z.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      (fun z ↦ Real.exp (Real.exp (c * |z.im|))) := by
  let p := max A 0
  let K := |a| + |b| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have htail := ((isLittleO_rpow_exp_pos_mul_atTop p hc).const_mul_left
    (|B| * K ^ p)).eventuallyLE
  have ht : Tendsto (fun z : ℂ ↦ |z.im|)
      (comap (fun z : ℂ ↦ |z.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)) atTop :=
    tendsto_comap.mono_left inf_le_left
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [ht.eventually htail, ht.eventually (eventually_ge_atTop 1),
    (eventually_mem_principal (re ⁻¹' Ioo a b)).filter_mono inf_le_right] with z hz ht hzab
  have hn : 1 ≤ ‖z‖ := ht.trans (abs_im_le_norm z)
  have hre : |z.re| ≤ |a| + |b| := by
    apply abs_le.mpr
    constructor <;> linarith [hzab.1, hzab.2, neg_abs_le a, le_abs_self b,
      abs_nonneg a, abs_nonneg b]
  have hnorm : ‖z‖ ≤ K * |z.im| := by
    have := norm_le_abs_re_add_abs_im z
    have := mul_le_mul_of_nonneg_left ht (add_nonneg (abs_nonneg a) (abs_nonneg b))
    dsimp [K]
    nlinarith
  have hexp : B * ‖z‖ ^ A ≤ Real.exp (c * |z.im|) := by
    calc
      B * ‖z‖ ^ A ≤ |B| * ‖z‖ ^ p :=
        mul_le_mul (le_abs_self B) (Real.rpow_le_rpow_of_exponent_le hn (le_max_left _ _))
          (Real.rpow_nonneg (norm_nonneg z) _) (abs_nonneg B)
      _ ≤ |B| * (K * |z.im|) ^ p := by gcongr
      _ = |B| * K ^ p * |z.im| ^ p := by rw [Real.mul_rpow hK.le (abs_nonneg _)]; ring
      _ ≤ Real.exp (c * |z.im|) := (le_abs_self _).trans (by simpa using hz)
  simpa only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp] using hexp
section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E]
end Seminormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {a b C : ℝ} {z : ℂ}
theorem vertical_strip_of_isBigO_exp_rpow (hab : a < b)
    (hd : DiffContOnCl ℂ f (re ⁻¹' Ioo a b))
    (hg : ∃ A B : ℝ, f =O[cobounded ℂ ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (ha : ∀ w : ℂ, w.re = a → ‖f w‖ ≤ C)
    (hb : ∀ w : ℂ, w.re = b → ‖f w‖ ≤ C)
    (hz : z.re ∈ Icc a b) : ‖f z‖ ≤ C := by
  obtain ⟨A, B, hg⟩ := hg
  let l := comap (fun w : ℂ ↦ |w.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)
  have ht : Tendsto (fun w : ℂ ↦ |w.im|) l atTop := tendsto_comap.mono_left inf_le_left
  have hn : Tendsto (fun w : ℂ ↦ ‖w‖) l atTop :=
    tendsto_atTop_mono (fun w ↦ abs_im_le_norm w) ht
  have hl : l ≤ cobounded ℂ := by
    exact tendsto_id'.mp (tendsto_norm_atTop_iff_cobounded.mp hn)
  have hπ : 0 < Real.pi / (b - a) := div_pos Real.pi_pos (sub_pos.mpr hab)
  let c := Real.pi / (b - a) / 2
  have hc : 0 < c := half_pos hπ
  have hc' : c < Real.pi / (b - a) := half_lt_self hπ
  exact _root_.PhragmenLindelof.vertical_strip hd
    ⟨c, hc', 1, by
      simpa only [one_mul, Function.comp_def] using
        (hg.mono (le_inf hl inf_le_right)).trans
          (isBigO_exp_rpow_exp_exp_vertical_strip a b A B hc)⟩ ha hb hz.1 hz.2
end TauCeti.PhragmenLindelof
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
section
namespace Complex
theorem logDeriv_Gammaℝ {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    logDeriv Gammaℝ s = digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
  have hh : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    apply hs n
    linear_combination 2 * hn
  have hp := ((hasDerivAt_id' s).neg.div_const 2).const_cpow
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  simp only [Pi.neg_apply] at hp
  have hne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by simp [Real.pi_ne_zero]
  have hlog : logDeriv (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s =
      -(Real.log Real.pi : ℂ) / 2 := by
    have hg := (hasDerivAt_id' s).neg.div_const 2
    simp only [Pi.neg_apply] at hg
    change logDeriv ((fun w : ℂ ↦ (Real.pi : ℂ) ^ w) ∘ (fun z : ℂ ↦ -z/2)) s = _
    rw [logDeriv_comp (f := fun w : ℂ ↦ (Real.pi : ℂ) ^ w)
      (g := fun z : ℂ ↦ -z / 2)
      (by fun_prop (disch := exact Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (by fun_prop), logDeriv_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero),
      hg.deriv, ← ofReal_log Real.pi_pos.le]
    ring
  rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) from
    funext Gammaℝ_def]
  rw [logDeriv_mul (f := fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z ↦ Gamma (z / 2)) s hne (Gamma_ne_zero hh) hp.differentiableAt
    ((differentiableAt_Gamma _ hh).comp s (by fun_prop)), hlog,
    ((hasDerivAt_id' s).div_const 2).logDeriv_Gamma hh]
  ring
theorem logDeriv_Gammaℂ {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    logDeriv Gammaℂ s = digamma s - (Real.log (2 * Real.pi) : ℂ) := by
  have hb : (2 : ℂ) * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  have hp := (hasDerivAt_id' s).neg.const_cpow (Or.inl hb)
  simp only [Pi.neg_apply] at hp
  have hne : ((2 : ℂ) * Real.pi) ^ (-s) ≠ 0 := by simp [hb]
  have hlog : logDeriv (fun z : ℂ ↦ ((2 : ℂ) * Real.pi) ^ (-z)) s =
      -(Real.log (2 * Real.pi) : ℂ) := by
    rw [logDeriv_const_cpow_neg hb]
    have hreal : Complex.log ((2 : ℂ) * Real.pi) = (Real.log (2 * Real.pi) : ℂ) := by
      rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_log (by positivity)]
    exact congrArg Neg.neg hreal
  have heq : Gammaℂ = fun z : ℂ ↦ 2 * (((2 : ℂ) * Real.pi) ^ (-z) * Gamma z) := by
    ext z
    rw [Gammaℂ_def]
    ring
  rw [heq, logDeriv_const_mul s 2 (by norm_num),
    logDeriv_mul (f := fun z : ℂ ↦ ((2 : ℂ) * Real.pi) ^ (-z))
      (g := Gamma) s hne (Gamma_ne_zero hs) hp.differentiableAt
      (differentiableAt_Gamma _ hs), hlog, ← digamma_def]
  ring
end Complex
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.Real
section
open Complex Filter Set Topology
namespace Real
noncomputable def digamma : ℝ → ℝ := logDeriv Gamma
theorem digamma_def : digamma = logDeriv Gamma := (rfl)
end Real
namespace Complex
private theorem real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m
  linarith
private theorem ofReal_ne_neg_nat {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
  intro m hm
  exact hx m (by exact_mod_cast hm)
theorem deriv_Gamma_ofReal {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    deriv Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
  have hpoles := ofReal_ne_neg_nat hx
  have hc := (differentiableAt_Gamma _ hpoles).hasDerivAt.comp_ofReal
  have hr := (Real.differentiableAt_Gamma hx).hasDerivAt.ofReal_comp
  have heq : (fun y : ℝ ↦ Gamma (y : ℂ)) = fun y ↦ (Real.Gamma y : ℂ) :=
    funext Gamma_ofReal
  rw [heq] at hc
  exact hc.unique hr
@[simp]
theorem digamma_ofReal {x : ℝ} :
    digamma (x : ℂ) = (Real.digamma x : ℂ) := by
  rw [Real.digamma_def]
  by_cases hx : ∀ m : ℕ, x ≠ -(m : ℝ)
  · rw [digamma_def, logDeriv_apply, deriv_Gamma_ofReal hx, Gamma_ofReal, logDeriv_apply,
      ofReal_div]
  · push Not at hx
    obtain ⟨m, rfl⟩ := hx
    simp [digamma_def, logDeriv_apply, Gamma_neg_nat_eq_zero, Real.Gamma_neg_nat_eq_zero]
end Complex
namespace Real
theorem hasDerivAt_log_Gamma {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    HasDerivAt (log ∘ Gamma) (digamma x) x := by
  simpa only [digamma_def, Function.comp_def, logDeriv_apply] using
    (differentiableAt_Gamma hx).hasDerivAt.log (Gamma_ne_zero hx)
theorem digamma_apply_add_one {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    digamma (x + 1) = digamma x + 1 / x := by
  apply Complex.ofReal_injective
  push_cast
  simpa [← Complex.digamma_ofReal, one_div] using
    Complex.digamma_apply_add_one (x : ℂ) (Complex.ofReal_ne_neg_nat hx)
private theorem log_Gamma_slope {x : ℝ} (hx : 0 < x) :
    slope (log ∘ Gamma) x (x + 1) = log x := by
  rw [slope_def_field, Function.comp_apply, Function.comp_apply,
    show x + 1 - x = 1 by ring, div_one,
    Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']
  ring
theorem digamma_le_log_le {x : ℝ} (hx : 0 < x) :
    digamma x ≤ log x ∧ log x ≤ digamma (x + 1) := by
  have hu := convexOn_log_Gamma.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith)
    (hasDerivAt_log_Gamma (Complex.real_ne_neg_nat_of_pos hx))
  have hl := convexOn_log_Gamma.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith)
    (hasDerivAt_log_Gamma (Complex.real_ne_neg_nat_of_pos (by linarith : 0 < x + 1)))
  rw [log_Gamma_slope hx] at hu hl
  exact ⟨hu, hl⟩
theorem abs_digamma_sub_log_le {x : ℝ} (hx : 0 < x) : |digamma x - log x| ≤ 1 / x := by
  obtain ⟨hu, hl⟩ := digamma_le_log_le hx
  rw [digamma_apply_add_one (Complex.real_ne_neg_nat_of_pos hx)] at hl
  rw [abs_le]
  constructor <;> linarith
end Real
namespace Complex
theorem norm_digamma_ofReal_sub_log_le {x : ℝ} (hx : 0 < x) :
    ‖digamma (x : ℂ) - log (x : ℂ)‖ ≤ x⁻¹ := by
  rw [digamma_ofReal, ← ofReal_log hx.le, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  simpa only [one_div] using Real.abs_digamma_sub_log_le hx
theorem isBigO_digamma_ofReal_sub_log :
    (fun x : ℝ ↦ digamma (x : ℂ) - log (x : ℂ)) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)] using
    norm_digamma_ofReal_sub_log_le hx
end Complex
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.Basic
section
open Filter Asymptotics Topology
open scoped Nat
namespace TauCeti
end TauCeti
namespace Real
end Real
namespace Complex
theorem ne_neg_natCast_of_re_pos {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    b ≠ -(n : ℂ) := by
  intro h
  have heq := congrArg re h
  simp only [neg_re, natCast_re] at heq
  linarith [n.cast_nonneg (α := ℝ)]
end Complex
namespace Real
end Real
namespace Complex
end Complex
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
section
open Complex Real Filter Set Topology Asymptotics
namespace Complex
private noncomputable def gaussTerm (s : ℂ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) + 1) - 1 / (s + n)
private theorem gaussTerm_eq {s : ℂ} {n : ℕ} (hsn : s + n ≠ 0) :
    gaussTerm s n = (s - 1) / (((n : ℂ) + 1) * (s + n)) := by
  rw [gaussTerm, div_sub_div _ _ n.cast_add_one_ne_zero hsn]
  ring
private theorem norm_natCast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
private theorem summable_gaussTerm (s : ℂ) : Summable (gaussTerm s) := by
  have hu : Summable (fun n : ℕ ↦ (2 * ‖s - 1‖) / (n : ℝ) ^ 2) := by
    exact ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
      (2 * ‖s - 1‖)).congr (fun n ↦ by ring)
  apply hu.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (2 * ⌈‖s‖⌉₊ + 1)] with n hn
  have hnR : (2 : ℝ) * (⌈‖s‖⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) ⌈‖s‖⌉₊]
  have hnorm : (n : ℝ) - ‖s‖ ≤ ‖s + n‖ := by
    simpa only [Complex.norm_natCast, add_comm] using norm_sub_le_norm_add (n : ℂ) s
  have hlow : (n : ℝ) / 2 ≤ ‖s + n‖ := by linarith [Nat.le_ceil ‖s‖]
  have hsn : s + n ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [gaussTerm_eq hsn, norm_div, norm_mul, norm_natCast_add_one]
  have hden : 0 < ((n : ℝ) + 1) * ‖s + n‖ :=
    mul_pos (by linarith) (by linarith)
  apply (div_le_div_iff₀ hden (by positivity : 0 < (n : ℝ) ^ 2)).mpr
  have hprod : (n : ℝ) ^ 2 / 2 ≤ ((n : ℝ) + 1) * ‖s + n‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (n : ℝ) + 1)]
  nlinarith only [mul_le_mul_of_nonneg_left hprod (norm_nonneg (s - 1))]
private theorem gaussTerm_sum (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (N : ℕ) :
    ∑ n ∈ Finset.range N, gaussTerm s n =
      digamma s + Real.eulerMascheroniConstant + digamma (N + 1) - digamma (s + N) := by
  rw [add_comm (N : ℂ) 1, digamma_apply_add_nat (ne_neg_natCast_of_re_pos (by norm_num)) N,
    digamma_apply_add_nat hs N, digamma_one]
  simp only [gaussTerm, Finset.sum_sub_distrib, add_comm (1 : ℂ), one_div]
  ring
private noncomputable def gaussSeries (s : ℂ) : ℂ :=
  -Real.eulerMascheroniConstant + ∑' n, gaussTerm s n
private theorem hasSumLocallyUniformlyOn_gaussTerm :
    HasSumLocallyUniformlyOn (fun n s ↦ gaussTerm s n)
      (fun s ↦ ∑' n, gaussTerm s n) {s : ℂ | 0 < s.re} := by
  apply hasSumLocallyUniformlyOn_of_forall_compact (isOpen_re_gt 0)
  intro K hKU hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let C := max (R + 1) 1
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hu : Summable (fun n : ℕ ↦ C / (n : ℝ) ^ 2) := by
    exact ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left C).congr
      (fun n ↦ by ring)
  apply HasSumUniformlyOn.of_norm_le_summable_eventually hu
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn s hs
  have hs0 : 0 < s.re := hKU hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnum' : ‖s - 1‖ ≤ C := by
    calc ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
         _ ≤ R + 1 := by simpa using add_le_add_right (hR s hs) 1
         _ ≤ C := le_max_left _ _
  have hden : (n : ℝ) ≤ ‖s + n‖ := by
    have h := Complex.re_le_norm (s + n)
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hsn : s + n ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [gaussTerm_eq hsn, norm_div, norm_mul, norm_natCast_add_one]
  apply (div_le_div_iff₀ (by nlinarith : 0 < ((n : ℝ) + 1) * ‖s + n‖)
    (by positivity : 0 < (n : ℝ) ^ 2)).mpr
  have hprod : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ‖s + n‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ (n : ℝ) + 1)]
  nlinarith only [mul_le_mul_of_nonneg_right hnum' (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_left hprod hC]
private theorem differentiableOn_gaussSeries :
    DifferentiableOn ℂ gaussSeries {s : ℂ | 0 < s.re} := by
  have hfinite (N : Finset ℕ) : DifferentiableOn ℂ
      (fun s ↦ ∑ n ∈ N, gaussTerm s n) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.fun_sum
    intro n _
    unfold gaussTerm
    apply DifferentiableOn.sub (by fun_prop)
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro s hs
    simpa only [ne_eq, add_eq_zero_iff_eq_neg] using ne_neg_natCast_of_re_pos hs n
  exact (hasSumLocallyUniformlyOn_gaussTerm.differentiableOn
    (Eventually.of_forall hfinite) (isOpen_re_gt 0)).const_add _
private theorem tendsto_psi_error :
    Tendsto (fun x : ℝ ↦ digamma (x : ℂ) - Complex.log (x : ℂ)) atTop (𝓝 0) :=
  isBigO_digamma_ofReal_sub_log.trans_tendsto tendsto_inv_atTop_zero
private theorem tendsto_digamma_nat_shift_diff {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ digamma ((N : ℝ) + 1) - digamma ((N : ℝ) + x)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have htx : Tendsto (fun N : ℕ ↦ (N : ℝ) + x) atTop atTop :=
    tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop
  have hlogs : Tendsto (fun N : ℕ ↦ Complex.log (((N : ℝ) + 1) : ℂ) -
      Complex.log (((N : ℝ) + x) : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) - Real.log ((N : ℝ) + x)) atTop
        (𝓝 0) := by
      simpa only [Function.comp_def, sub_sub_sub_cancel_right, sub_zero] using
        ((Real.tendsto_log_comp_add_sub_log 1).sub
          (Real.tendsto_log_comp_add_sub_log x)).comp tendsto_natCast_atTop_atTop
    have h := continuous_ofReal.continuousAt.tendsto.comp hr
    convert h using 1 <;> try simp only [Complex.ofReal_zero]
    ext N
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_sub, ofReal_log (by positivity), ofReal_log (by positivity)]
    simp only [Complex.ofReal_add, Complex.ofReal_one]
  have h := ((tendsto_psi_error.comp ht1).sub (tendsto_psi_error.comp htx)).add hlogs
  convert h using 1
  · ext N
    simp only [Function.comp_apply]
    push_cast
    ring
  · simp
private theorem digamma_ofReal_eq_gaussSeries {x : ℝ} (hx : 0 < x) :
    digamma (x : ℂ) = gaussSeries x := by
  have hs := ne_neg_natCast_of_re_pos (by simpa using hx : 0 < (x : ℂ).re)
  have ht : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, gaussTerm x n) atTop
      (𝓝 (digamma (x : ℂ) + Real.eulerMascheroniConstant)) := by
    have h := (tendsto_digamma_nat_shift_diff hx).const_add
      (digamma (x : ℂ) + Real.eulerMascheroniConstant)
    convert h using 1
    · ext N
      rw [gaussTerm_sum (x : ℂ) hs]
      push_cast
      rw [add_comm (x : ℂ) (N : ℂ)]
      ring
    · simp
  have he := tendsto_nhds_unique (summable_gaussTerm _).hasSum.tendsto_sum_nat ht
  dsimp [gaussSeries]
  rw [he]
  ring
private theorem analyticOnNhd_digamma_pos :
    AnalyticOnNhd ℂ digamma {s : ℂ | 0 < s.re} := by
  have hΓ : AnalyticOnNhd ℂ Gamma {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_re_gt 0)
    intro s hs
    exact (differentiableAt_Gamma s (ne_neg_natCast_of_re_pos hs)).differentiableWithinAt
  simpa only [digamma_def, logDeriv, Pi.div_def] using
    hΓ.deriv.div hΓ (fun s hs ↦ Gamma_ne_zero (ne_neg_natCast_of_re_pos hs))
private theorem digamma_eq_gaussSeries_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    digamma s = gaussSeries s := by
  let v : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  have hv : Tendsto v atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [v, add_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hn).const_add 1
  have hvc : Tendsto (fun n ↦ (v n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, ofReal_one] using continuous_ofReal.continuousAt.tendsto.comp hv
  have hvp : Tendsto (fun n ↦ (v n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hvc, Eventually.of_forall fun n ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have hr := congrArg Complex.re h
    simp only [ofReal_re, one_re, v] at hr
    have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), digamma z = gaussSeries z := by
    apply hvp.frequently
    exact (Eventually.of_forall fun n ↦ digamma_ofReal_eq_gaussSeries
      (show 0 < v n by dsimp [v]; positivity)).frequently
  exact (analyticOnNhd_digamma_pos.eqOn_of_preconnected_of_frequently_eq
    (differentiableOn_gaussSeries.analyticOnNhd (isOpen_re_gt 0))
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re})
    hfreq) hs
private theorem tendsto_inv_add_nat (s : ℂ) :
    Tendsto (fun N : ℕ ↦ (s + N)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-‖s‖) tendsto_natCast_atTop_atTop)
  simpa only [add_comm, Complex.norm_natCast, sub_eq_add_neg] using norm_sub_le_norm_add (n : ℂ) s
private theorem gaussSeries_add_one (s : ℂ) :
    gaussSeries (s + 1) = gaussSeries s + s⁻¹ := by
  have hsub := (summable_gaussTerm (s + 1)).sub (summable_gaussTerm s)
  have hfinite (N : ℕ) : ∑ n ∈ Finset.range N, (gaussTerm (s + 1) n - gaussTerm s n) =
      s⁻¹ - (s + N)⁻¹ := by
    have heq (n : ℕ) : gaussTerm (s + 1) n - gaussTerm s n =
        (s + n)⁻¹ - (s + (n + 1 : ℕ))⁻¹ := by
      simp only [gaussTerm, one_div, Nat.cast_add, Nat.cast_one]
      rw [add_right_comm s 1 (n : ℂ)]
      ring
    simp_rw [heq]
    simpa using Finset.sum_range_sub' (fun n : ℕ ↦ (s + n)⁻¹) N
  have ht : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (gaussTerm (s + 1) n - gaussTerm s n)) atTop (𝓝 (s⁻¹)) := by
    simp_rw [hfinite]
    simpa using tendsto_const_nhds.sub (tendsto_inv_add_nat s)
  have hsum : ∑' n, (gaussTerm (s + 1) n - gaussTerm s n) = s⁻¹ :=
    tendsto_nhds_unique hsub.hasSum.tendsto_sum_nat ht
  rw [(summable_gaussTerm (s + 1)).tsum_sub (summable_gaussTerm s)] at hsum
  dsimp [gaussSeries]
  linear_combination hsum
private theorem gaussSeries_add_nat (s : ℂ) (N : ℕ) :
    gaussSeries (s + N) = gaussSeries s + ∑ n ∈ Finset.range N, (s + n)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, gaussSeries_add_one,
      ih, Finset.sum_range_succ]
    ring
private theorem digamma_eq_gaussSeries_regular {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    digamma s = gaussSeries s := by
  let N := ⌈1 - s.re⌉₊
  have hpos : 0 < (s + N).re := by
    simp only [add_re, natCast_re]
    have hN := Nat.le_ceil (1 - s.re)
    dsimp only [N]
    linarith
  have h := digamma_eq_gaussSeries_of_re_pos hpos
  rw [digamma_apply_add_nat hs N, gaussSeries_add_nat s N] at h
  exact add_right_cancel h
theorem summable_gaussSeries (s : ℂ) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / (s + n)) := summable_gaussTerm s
theorem digamma_eq_gaussSeries {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    digamma s = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n)) := by
  simpa only [gaussSeries, gaussTerm] using digamma_eq_gaussSeries_regular hs
end Complex
end

-- TauCeti.Analysis.SpecificLimits.WeightedGeometric
section
open NNReal
namespace TauCeti
theorem summable_mul_norm_pow_succ {ι E : Type*} [SeminormedAddGroup E] {r : ι → E} {w : ι → ℝ}
    (hbd : ∃ ε > 0, ∀ᶠ i in Filter.cofinite, w i ≠ 0 → ‖r i‖ ≤ 1 - ε)
    (hwr : Summable fun i ↦ w i * ‖r i‖) (h1 : ∀ i, w i ≠ 0 → ‖r i‖ < 1) :
    Summable fun ie : ι × ℕ ↦ w ie.1 * ‖r ie.1‖ ^ (ie.2 + 1) := by
  obtain ⟨ε, hε, hfar⟩ := hbd
  
  
  set S := (Filter.eventually_cofinite.1 hfar).toFinset
  set δ : ℝ := max (1 - ε) (S.sup fun i ↦ ‖r i‖₊ : ℝ≥0)
  have hδ1 : δ < 1 := max_lt (by linarith) <| by
    exact_mod_cast (Finset.sup_lt_iff (by simp)).2 fun i hi ↦ by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, _root_.not_imp] at hi
      exact_mod_cast h1 i hi.1
  have hδ (i) (hi : w i ≠ 0) : ‖r i‖ ≤ δ := by
    by_cases hS : i ∈ S
    · exact le_max_of_le_right (by exact_mod_cast Finset.le_sup (f := fun i ↦ ‖r i‖₊) hS)
    · exact le_max_of_le_left (by simpa [S, hi] using hS)
  have hδ0 : 0 ≤ δ := le_max_of_le_right (by positivity)
  
  refine (Summable.mul_of_nonneg (summable_abs_iff.2 hwr)
    (summable_geometric_of_lt_one hδ0 hδ1) (fun _ ↦ abs_nonneg _)
    fun _ ↦ pow_nonneg hδ0 _).of_norm_bounded fun ⟨i, e⟩ ↦ ?_
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h]
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm, pow_succ', ← mul_assoc]
  gcongr
  exact hδ i h
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
section
namespace Complex
theorem summable_taylorSeries_neg_log {ι : Type*} {r : ι → ℂ} (hr : Summable r)
    (h1 : ∀ i, ‖r i‖ < 1) :
    Summable fun ie : ι × ℕ ↦ r ie.1 ^ (ie.2 + 1) / ((ie.2 : ℂ) + 1) := by
  
  
  have hhalf : ∀ᶠ i in Filter.cofinite, ‖r i‖ ≤ 1 / 2 :=
    hr.tendsto_cofinite_zero.norm.eventually_le_const (by norm_num)
  have hbd : ∃ ε > 0, ∀ᶠ i in Filter.cofinite, (1 : ℝ) ≠ 0 → ‖r i‖ ≤ 1 - ε :=
    ⟨1 / 2, by norm_num, by filter_upwards [hhalf] with i hi _; linarith⟩
  have hmaj : Summable fun ie : ι × ℕ ↦ ‖r ie.1‖ ^ (ie.2 + 1) := by
    simpa using TauCeti.summable_mul_norm_pow_succ (w := fun _ ↦ (1 : ℝ)) hbd
      (by simpa using hr.norm) (fun i _ ↦ h1 i)
  refine hmaj.of_norm_bounded ?_
  rintro ⟨i, e⟩
  rw [norm_div, norm_pow]
  refine div_le_self (by positivity) ?_
  have hcast : ((e : ℂ) + 1) = ((e + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_natCast]
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le e)
theorem summable_of_summable_neg_log_one_sub {ι : Type*} {r : ι → ℂ} (h1 : ∀ i, r i ≠ 1)
    (hg : Summable fun i ↦ -Complex.log (1 - r i)) : Summable r := by
  refine Summable.of_norm_bounded_eventually (hg.norm.mul_left 2) ?_
  have hlim := tendsto_zero_iff_norm_tendsto_zero.1 hg.tendsto_cofinite_zero
  filter_upwards [hlim.eventually_le_const one_pos] with i hi
  have hne : 1 - r i ≠ 0 := sub_ne_zero.2 (h1 i).symm
  have h2 := Complex.norm_exp_sub_one_le (x := Complex.log (1 - r i)) (by simpa using hi)
  rw [Complex.exp_log hne, show 1 - r i - 1 = -r i by ring, norm_neg] at h2
  simpa using h2
theorem tsum_taylorSeries_neg_log {ι : Type*} {r : ι → ℂ} (h1 : ∀ i, ‖r i‖ < 1) :
    ∑' ie : ι × ℕ, r ie.1 ^ (ie.2 + 1) / ((ie.2 : ℂ) + 1) = ∑' i, -Complex.log (1 - r i) := by
  have hfib : ∀ i, HasSum (fun e : ℕ ↦ r i ^ (e + 1) / ((e : ℂ) + 1))
      (-Complex.log (1 - r i)) := fun i ↦ hasSum_taylorSeries_neg_log' (h1 i)
  by_cases hg : Summable fun i ↦ -Complex.log (1 - r i)
  · 
    have hr := summable_of_summable_neg_log_one_sub (fun i h ↦ (h1 i).ne (by simp [h])) hg
    exact ((summable_taylorSeries_neg_log hr h1).hasSum.prod_fiberwise hfib).tsum_eq.symm
  · rw [tsum_eq_zero_of_not_summable hg]
    refine tsum_eq_zero_of_not_summable fun hS ↦ hg ?_
    exact (hS.hasSum.prod_fiberwise hfib).summable
end Complex
end

-- TauCeti.Analysis.SpecialFunctions.Integrals.Basic
section
open scoped Nat
namespace TauCeti
end TauCeti
namespace Real
open Set intervalIntegral in
theorem integral_one_div_add_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ t : ℝ in 0..b, 1 / (a + t) ^ 2 = a⁻¹ - (a + b)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 b) :
      HasDerivAt (fun u : ℝ ↦ -(a + u)⁻¹) (1 / (a + t) ^ 2) t := by
    rw [uIcc_of_le hb] at ht
    have h := (((hasDerivAt_id t).const_add a).inv
      (by linarith [ht.1] : a + t ≠ 0)).neg
    convert h using 1 <;> try rfl
    all_goals simp [id,neg_div]
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (a + t) ^ 2) (Icc 0 b) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht ↦ pow_ne_zero _ (by linarith [ht.1] : a + t ≠ 0))
  simpa [sub_eq_add_neg, add_comm] using integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc hb)
end Real
end

-- TauCeti.Analysis.Complex.SectorBounds
section
open Complex Real
namespace Complex
theorem mul_norm_add_le_norm_add_ofReal {s : ℂ} {c t : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : 0 ≤ t)
    (hs : (2 * c - 1) * ‖s‖ ≤ s.re) :
    c * (‖s‖ + t) ≤ ‖s + t‖ := by
  have hsq : ‖s + t‖ ^ 2 = ‖s‖ ^ 2 + 2 * t * s.re + t ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, ofReal_re, add_im, ofReal_im, add_zero]
    ring
  have h : c * (‖s‖ + t) ^ 2 ≤ ‖s + t‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg (‖s‖ - t)),
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * t)]
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have h2 : (c * (‖s‖ + t)) ^ 2 ≤ ‖s + t‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc2 (sq_nonneg (‖s‖ + t))]
  nlinarith [norm_nonneg (s + t)]
theorem mul_norm_add_le_norm_add_ofReal_of_abs_arg_le {s : ℂ} {δ t : ℝ}
    (hδ : 0 < δ) (hs : |s.arg| ≤ Real.pi - δ) (ht : 0 ≤ t) :
    ((1 - Real.cos δ) / 2) * (‖s‖ + t) ≤ ‖s + t‖ := by
  apply mul_norm_add_le_norm_add_ofReal
  · linarith [Real.cos_le_one δ]
  · linarith [Real.neg_one_le_cos δ]
  · exact ht
  · have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s.arg)
      (by linarith : Real.pi - δ ≤ Real.pi) hs
    rw [Real.cos_abs, Real.cos_pi_sub] at hcos
    have h := mul_le_mul_of_nonneg_left hcos (norm_nonneg s)
    rw [norm_mul_cos_arg] at h
    nlinarith
theorem mem_slitPlane_of_abs_arg_lt {s : ℂ} (hs : |s.arg| < Real.pi) (hs0 : s ≠ 0) :
    s ∈ slitPlane :=
  mem_slitPlane_iff_arg.mpr ⟨fun h ↦ by rw [h, abs_of_pos Real.pi_pos] at hs; exact hs.false, hs0⟩
theorem mem_slitPlane_of_abs_arg_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : |s.arg| ≤ Real.pi - δ)
    (hs0 : s ≠ 0) : s ∈ slitPlane :=
  mem_slitPlane_of_abs_arg_lt (by linarith) hs0
end Complex
end

-- TauCeti.Analysis.Calculus.Deriv.Fract
section
open Set Filter
namespace Int
theorem continuous_fract_sq_sub_fract : Continuous fun t : ℝ ↦ fract t ^ 2 - fract t :=
  ContinuousOn.comp_fract'' (f := fun x : ℝ ↦ x ^ 2 - x) (by fun_prop) (by norm_num)
theorem hasDerivWithinAt_fract_sq_sub_fract (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ fract u ^ 2 - fract u) (2 * fract t - 1) (Ioi t) t := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u - ⌊t⌋) ^ 2 - (u - ⌊t⌋)) (2 * fract t - 1) t := by
    have h := (((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ)).pow 2).sub
      ((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ))
    refine h.congr_deriv ?_
    rw [← self_sub_floor]
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [← self_sub_floor])
  filter_upwards [Ioo_mem_nhdsGT (lt_floor_add_one t)] with u hu
  have hfl : ⌊u⌋ = ⌊t⌋ := by
    rw [floor_eq_iff]
    exact ⟨(floor_le t).trans hu.1.le, hu.2⟩
  rw [← self_sub_floor, hfl]
theorem abs_fract_sq_sub_fract_le (t : ℝ) : |fract t ^ 2 - fract t| ≤ 1 / 4 := by
  have h0 := fract_nonneg t
  have h1 := fract_lt_one t
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (fract t - 1 / 2)]
end Int
end

-- TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
section
open Real Set
namespace TauCeti
theorem one_sub_cos_pos {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 2 * π) : 0 < 1 - cos θ :=
  sub_pos.2 <| (cos_le_one θ).lt_of_ne fun h ↦
    h₀.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h₁).1 h)
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
section
open Complex Real Filter Set Topology MeasureTheory intervalIntegral Asymptotics
namespace Complex
private theorem add_ofReal_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    s + t ∈ slitPlane := by
  simpa only [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht
private theorem add_ofReal_ne_zero {s : ℂ} (hs : s ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    s + t ≠ 0 :=
  slitPlane_ne_zero (add_ofReal_mem_slitPlane hs ht)
private theorem add_natCast_ne_zero {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) : s + N ≠ 0 := by
  simpa only [ofReal_natCast] using add_ofReal_ne_zero hs (Nat.cast_nonneg N)
private theorem nonpole_of_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) :
    ∀ n : ℕ, s ≠ -(n : ℂ) := by
  intro n hn
  rcases mem_slitPlane_iff.mp hs with h | h
  · rw [hn, neg_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact h (by simp [hn])
private theorem hasDerivAt_inv_add_ofReal {s : ℂ} {t : ℝ} (hs : s + t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (s + (u : ℂ))⁻¹) (-1 / (s + t) ^ 2) t := by
  simpa using (((hasDerivAt_id (t : ℂ)).const_add s).inv hs).comp_ofReal
private theorem hasDerivAt_log_add_ofReal {s : ℂ} {t : ℝ} (hs : s + t ∈ slitPlane) :
    HasDerivAt (fun u : ℝ ↦ Complex.log (s + (u : ℂ))) ((s + t)⁻¹) t := by
  simpa using ((Complex.hasDerivAt_log hs).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_add s)).comp_ofReal
private theorem continuousOn_inv_add_ofReal_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ((s + (t : ℂ)) ^ 2)⁻¹) (Icc 0 (N : ℝ)) :=
  ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2).inv₀
    fun _ ht ↦ pow_ne_zero _ (add_ofReal_ne_zero hs ht.1)
private theorem continuousOn_add_one_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ((t : ℂ) + 1) / (s + t) ^ 2) (Icc 0 (N : ℝ)) :=
  (continuous_ofReal.continuousOn.add continuousOn_const).div
    ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2)
    fun _ ht ↦ pow_ne_zero _ (add_ofReal_ne_zero hs ht.1)
private theorem intervalIntegrable_fract_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) volume 0 N := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg N)]
  simp only [div_eq_mul_inv]
  apply (continuousOn_inv_add_ofReal_sq hs N).integrableOn_Icc.bdd_mul
  · exact (continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)] using
        (Int.fract_lt_one t).le
private theorem integral_add_one_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((t : ℂ) + 1) / (s + t) ^ 2 =
      Complex.log (s + N) + (s - 1) / (s + N) - (Complex.log s + (s - 1) / s) := by
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 (N : ℝ)) :
      HasDerivAt (fun u : ℝ ↦ Complex.log (s + (u : ℂ)) + (s - 1) / (s + u))
        (((t : ℂ) + 1) / (s + t) ^ 2) t := by
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    have h := (hasDerivAt_log_add_ofReal (add_ofReal_mem_slitPlane hs ht.1)).add
      ((hasDerivAt_inv_add_ofReal (add_ofReal_ne_zero hs ht.1)).const_mul (s - 1))
    convert h using 1 <;> try rfl
    all_goals field_simp <;> ring
  simpa only [Complex.ofReal_zero, add_zero, Complex.ofReal_natCast] using
    integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_add_one_div_add_sq hs N).intervalIntegrable_of_Icc (Nat.cast_nonneg N))
private theorem sum_inv_add_eq_sub_integral_floor {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ = (s + N)⁻¹ * ((N : ℂ) + 1) -
      ∫ t in Ioc (0 : ℝ) N, -1 / (s + t) ^ 2 * ((⌊t⌋₊ : ℂ) + 1) := by
  let f : ℝ → ℂ := fun t ↦ (s + (t : ℂ))⁻¹
  have hd (t : ℝ) (ht : t ∈ Icc 0 (N : ℝ)) : HasDerivAt f (-1 / (s + t) ^ 2) t :=
    hasDerivAt_inv_add_ofReal (add_ofReal_ne_zero hs ht.1)
  have hc : ContinuousOn (fun t : ℝ ↦ -1 / (s + t) ^ 2) (Icc 0 (N : ℝ)) := by
    simpa only [div_eq_mul_inv] using (continuousOn_inv_add_ofReal_sq hs N).const_mul (-1)
  have hA := sum_mul_eq_sub_integral_mul' (fun _ : ℕ ↦ (1 : ℂ)) N
    (fun t ht ↦ (hd t ht).differentiableAt)
    (hc.integrableOn_Icc.congr_fun (fun t ht ↦ (hd t ht).deriv.symm) measurableSet_Icc)
  have hsum (m : ℕ) : ∑ _ ∈ Finset.Icc 0 m, (1 : ℂ) = (m : ℂ) + 1 := by simp
  simp only [hsum, mul_one] at hA
  rw [setIntegral_congr_fun measurableSet_Ioc
    (fun t ht ↦ by rw [(hd t (Ioc_subset_Icc_self ht)).deriv])] at hA
  dsimp [f] at hA
  rw [hA]
private theorem integral_floor_eq_neg_add_integral_fract {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t in Ioc (0 : ℝ) N, -1 / (s + t) ^ 2 * ((⌊t⌋₊ : ℂ) + 1) =
      -(∫ t : ℝ in 0..(N : ℝ), ((t : ℂ) + 1) / (s + t) ^ 2) +
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 := by
  rw [← integral_of_le (Nat.cast_nonneg N), ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add]
  · refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    have hfloor : (⌊t⌋₊ : ℂ) + ((Int.fract t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
      congr 1
      rw [natCast_floor_eq_intCast_floor ht.1, Int.floor_add_fract]
    linear_combination -((s + (t : ℂ)) ^ 2)⁻¹ * hfloor
  · exact ((continuousOn_add_one_div_add_sq hs N).intervalIntegrable_of_Icc
      (Nat.cast_nonneg N)).neg
  · exact intervalIntegrable_fract_div_add_sq hs N
theorem sum_inv_add_eq_log_sub_integral_fract {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ = Complex.log (s + N) - Complex.log s + s⁻¹ -
      ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 := by
  rw [sum_inv_add_eq_sub_integral_floor hs N, integral_floor_eq_neg_add_integral_fract hs N,
    integral_add_one_div_add_sq hs N]
  have hrat : (s + N)⁻¹ * (N + 1) + (s - 1) / (s + N) - (s - 1) / s = s⁻¹ := by
    field_simp [slitPlane_ne_zero hs, add_natCast_ne_zero hs N]
    ring
  linear_combination hrat
private theorem norm_integral_fract_div_add_sq_le {s : ℂ} (hs : s ∈ slitPlane) {c : ℝ}
    (hc : 0 < c) (hden : ∀ t : ℝ, 0 ≤ t → c * (‖s‖ + t) ≤ ‖s + t‖) (N : ℕ) :
    ‖∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2‖ ≤
      1 / (c ^ 2 * ‖s‖) := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hg : ContinuousOn (fun t : ℝ ↦ 1 / (c ^ 2 * (‖s‖ + t) ^ 2))
      (Icc 0 (N : ℝ)) :=
    continuousOn_const.div (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).pow 2))
      (fun t ht ↦ mul_ne_zero (pow_ne_zero _ hc.ne') (pow_ne_zero _ (by linarith [ht.1])))
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2‖ ≤ 1 / (c ^ 2 * (‖s‖ + t) ^ 2) := by
    rw [norm_div, norm_pow]
    have hn : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)] using
        (Int.fract_lt_one t).le
    have hpos : 0 < c ^ 2 * (‖s‖ + t) ^ 2 := by positivity
    have hsq : c ^ 2 * (‖s‖ + t) ^ 2 ≤ ‖s + t‖ ^ 2 := by
      nlinarith only [sq_le_sq₀ (by positivity : 0 ≤ c * (‖s‖ + t))
        (norm_nonneg (s + t)) |>.mpr (hden t ht)]
    exact (div_le_div_of_nonneg_right hn (sq_nonneg _)).trans
      (one_div_le_one_div_of_le hpos hsq)
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (Nat.cast_nonneg N)
    (Eventually.of_forall fun t ht ↦ hnorm t ht.1.le)
    (hg.intervalIntegrable_of_Icc (Nat.cast_nonneg N))
  refine hb.trans ?_
  have heq : (fun t : ℝ ↦ 1 / (c ^ 2 * (‖s‖ + t) ^ 2)) =
      fun t ↦ (c ^ 2)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by
    funext t
    simp only [mul_inv_rev, one_div]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    Real.integral_one_div_add_sq hs0 (Nat.cast_nonneg N)]
  have hN : 0 ≤ (‖s‖ + (N : ℝ))⁻¹ := by positivity
  calc
    (c ^ 2)⁻¹ * (‖s‖⁻¹ - (‖s‖ + (N : ℝ))⁻¹) ≤ (c ^ 2)⁻¹ * ‖s‖⁻¹ := by
      gcongr
      exact sub_le_self _ hN
    _ = 1 / (c ^ 2 * ‖s‖) := by ring
private theorem tendsto_log_add_natCast_sub_log {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - (Real.log ((N : ℝ) + 2) : ℂ))
      atTop (𝓝 0) := by
  have hiR : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hi : Tendsto (fun N : ℕ ↦ ((N : ℂ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_ofNat,
      ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp hiR
  let z : ℕ → ℂ := fun N ↦ 1 + (s - 2) * ((N : ℂ) + 2)⁻¹
  have hz : Tendsto z atTop (𝓝 (1 : ℂ)) := by
    simpa only [z, mul_zero, add_zero] using (hi.const_mul (s - 2)).const_add 1
  have hl := (Complex.hasDerivAt_log
    (by simp [mem_slitPlane_iff] : (1 : ℂ) ∈ slitPlane)).continuousAt.tendsto.comp hz
  have heq (N : ℕ) : s + N = z N * (((N : ℝ) + 2 : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    have hn : (N : ℂ) + 2 ≠ 0 := by
      intro hn
      have h := congrArg Complex.re hn
      norm_num at h
      linarith [Nat.cast_nonneg (α := ℝ) N]
    field_simp
    ring
  have hnz (N : ℕ) : z N ≠ 0 := by
    intro h
    exact add_natCast_ne_zero hs N ((heq N).trans (by rw [h, zero_mul]))
  convert hl using 1
  · ext N
    rw [heq N, Complex.log_mul_ofReal ((N : ℝ) + 2) (by positivity) (z N) (hnz N)]
    dsimp only [Function.comp_apply]
    ring
  · simp
private theorem tendsto_sum_Icc_gaussSeries {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 0 N, (1 / ((n : ℂ) + 1) - 1 / (s + n)))
      atTop (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
  have hreg := nonpole_of_mem_slitPlane hs
  have hsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n)) =
      digamma s + Real.eulerMascheroniConstant := by
    linear_combination -(Complex.digamma_eq_gaussSeries hreg)
  have ht := (Complex.summable_gaussSeries s).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  rw [hsum] at ht
  simpa only [Function.comp_def, Nat.range_succ_eq_Icc_zero] using ht
private theorem tendsto_digamma_natCast_add_two_sub_log :
    Tendsto (fun N : ℕ ↦ digamma ((N : ℝ) + 2) - (Real.log ((N : ℝ) + 2) : ℂ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ ↦ (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h := (isBigO_digamma_ofReal_sub_log.trans_tendsto tendsto_inv_atTop_zero).comp hN
  convert h using 1
  ext N
  dsimp only [Function.comp_apply]
  rw [← ofReal_log (by positivity : 0 ≤ (N : ℝ) + 2)]
  push_cast
  rfl
private theorem sum_Icc_gaussSeries_eq (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, (1 / ((n : ℂ) + 1) - 1 / (s + n)) =
      digamma ((N : ℝ) + 2) + Real.eulerMascheroniConstant -
        ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ := by
  have h := digamma_apply_add_nat (nonpole_of_mem_slitPlane one_mem_slitPlane) (N + 1)
  simp only [digamma_one, Nat.cast_add, Nat.cast_one] at h
  rw [show (1 : ℂ) + (N + 1) = (N : ℂ) + 2 by ring] at h
  simp only [Finset.sum_sub_distrib, ← Nat.range_succ_eq_Icc_zero, one_div]
  push_cast
  simp_rw [add_comm (1 : ℂ)] at h
  linear_combination -h
private theorem tendsto_log_add_sub_sum_inv_add {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹)
      atTop (𝓝 (digamma s)) := by
  have h := ((((tendsto_sum_Icc_gaussSeries hs).add (tendsto_log_add_natCast_sub_log hs)).sub
    tendsto_digamma_natCast_add_two_sub_log).sub_const (Real.eulerMascheroniConstant : ℂ))
  convert h using 1
  · ext N
    rw [sum_Icc_gaussSeries_eq s N]
    ring
  · simp
private theorem norm_digamma_sub_log_le_of_mul_norm_add_le {s : ℂ} (hs : s ∈ slitPlane) {c : ℝ}
    (hc : 0 < c) (hden : ∀ t : ℝ, 0 ≤ t → c * (‖s‖ + t) ≤ ‖s + t‖) :
    ‖digamma s - Complex.log s‖ ≤ (1 + (c ^ 2)⁻¹) / ‖s‖ := by
  apply le_of_tendsto ((tendsto_log_add_sub_sum_inv_add hs).sub_const (Complex.log s)).norm
  apply Eventually.of_forall
  intro N
  rw [sum_inv_add_eq_log_sub_integral_fract hs N]
  have heq : Complex.log (s + N) -
      (Complex.log (s + N) - Complex.log s + s⁻¹ -
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) - Complex.log s =
      (∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) - s⁻¹ := by ring
  rw [heq]
  calc
    _ ≤ ‖∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2‖ + ‖s⁻¹‖ :=
      norm_sub_le _ _
    _ ≤ 1 / (c ^ 2 * ‖s‖) + ‖s⁻¹‖ := by
      exact _root_.add_le_add (norm_integral_fract_div_add_sq_le hs hc hden N) (le_refl ‖s⁻¹‖)
    _ = (1 + (c ^ 2)⁻¹) / ‖s‖ := by rw [norm_inv]; ring
theorem norm_digamma_sub_log_le_of_abs_arg_le {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hs : |s.arg| ≤ Real.pi - δ) :
    ‖digamma s - Complex.log s‖ ≤ (1 + 4 / (1 - Real.cos δ) ^ 2) / ‖s‖ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [digamma_def, logDeriv_apply]
  have hslit := mem_slitPlane_of_abs_arg_le hδ hs hs0
  have hc : 0 < (1 - Real.cos δ) / 2 :=
    half_pos (TauCeti.one_sub_cos_pos hδ (by linarith [Real.pi_pos]))
  have h := norm_digamma_sub_log_le_of_mul_norm_add_le hslit hc
    (fun t ht ↦ mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ hs ht)
  convert h using 1
  have heq : (((1 - Real.cos δ) / 2) ^ 2)⁻¹ = 4 / (1 - Real.cos δ) ^ 2 := by
    field_simp
    norm_num
  rw [heq]
private theorem integral_inv_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ = s⁻¹ - (s + N)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (N : ℝ)) :
      HasDerivAt (fun u : ℝ ↦ -(s + (u : ℂ))⁻¹) (((s + (t : ℂ)) ^ 2)⁻¹) t := by
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    convert (hasDerivAt_inv_add_ofReal (add_ofReal_ne_zero hs ht.1)).neg using 1 <;> try rfl
    all_goals ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_inv_add_ofReal_sq hs N).intervalIntegrable_of_Icc (Nat.cast_nonneg N))]
  simp only [ofReal_natCast, ofReal_zero, add_zero]
  ring
private theorem integral_fract_sub_half_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2 =
      2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
  let u : ℝ → ℂ := fun t ↦ (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ ((s + (t : ℂ)) ^ 2)⁻¹
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hvd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v (-2 / (s + t) ^ 3) t := by
    have hne := add_ofReal_ne_zero hs ht
    have h := (((hasDerivAt_id (t : ℂ)).const_add s).pow 2).inv (pow_ne_zero 2 hne)
    refine HasDerivAt.congr_deriv (f := v) h.comp_ofReal ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  have hcont3 : ContinuousOn (fun t : ℝ ↦ -2 / (s + (t : ℂ)) ^ 3) (Icc 0 (N : ℝ)) :=
    continuousOn_const.div ((continuousOn_const.add continuous_ofReal.continuousOn).pow 3)
      fun t ht ↦ pow_ne_zero _ (add_ofReal_ne_zero hs ht.1)
  have hu'int : IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t - 1 / 2 : ℝ) : ℂ)) volume 0 N := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hN).2 ?_
    refine Measure.integrableOn_of_bounded (μ := volume) (M := 1) measure_Icc_lt_top.ne
      ((continuous_ofReal.measurable.comp
        (measurable_fract.sub measurable_const)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  have hibp := integral_deriv_mul_eq_sub_of_hasDeriv_right (u := u) (v := v)
    (u' := fun t ↦ ((Int.fract t - 1 / 2 : ℝ) : ℂ)) (v' := fun t ↦ -2 / (s + t) ^ 3)
    (continuous_ofReal.comp (Int.continuous_fract_sq_sub_fract.div_const 2)).continuousOn
    (fun t ht ↦ by
      rw [uIcc_of_le hN] at ht
      exact (hvd t ht.1).continuousAt.continuousWithinAt)
    (fun t _ ↦ ((Int.hasDerivWithinAt_fract_sq_sub_fract t).div_const 2).ofReal_comp.congr_deriv
      (by push_cast; ring))
    (fun t ht ↦ by
      rw [min_eq_left hN] at ht
      exact (hvd t ht.1.le).hasDerivWithinAt)
    hu'int (hcont3.intervalIntegrable_of_Icc hN)
  have hu0 : u 0 = 0 := by simp [u]
  have huN : u N = 0 := by simp [u]
  rw [hu0, huN, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add] at hibp
  · have hrw : ∫ t : ℝ in 0..(N : ℝ), u t * (-2 / (s + t) ^ 3) =
        -2 * ∫ t : ℝ in 0..(N : ℝ), u t / (s + t) ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ ↦ ?_
      ring
    rw [hrw] at hibp
    have hl : ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2 =
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) * v t := by
      refine integral_congr fun t _ ↦ ?_
      simp only [v, div_eq_mul_inv]
    rw [hl]
    linear_combination hibp
  · exact hu'int.mul_continuousOn (fun t ht ↦ by
      rw [uIcc_of_le hN] at ht
      exact (hvd t ht.1).continuousAt.continuousWithinAt)
  · exact (hcont3.intervalIntegrable_of_Icc hN).continuousOn_mul
      (continuous_ofReal.comp (Int.continuous_fract_sq_sub_fract.div_const 2)).continuousOn
private theorem norm_integral_fract_kernel_le {s : ℂ} (hs : s ∈ slitPlane) {c : ℝ}
    (hc : 0 < c) (hden : ∀ t : ℝ, 0 ≤ t → c * (‖s‖ + t) ≤ ‖s + t‖) (N : ℕ) :
    ‖∫ t : ℝ in 0..(N : ℝ), (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3‖ ≤
      1 / (8 * c ^ 3 * ‖s‖ ^ 2) := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hg : ContinuousOn (fun t : ℝ ↦ (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2))
      (Icc 0 (N : ℝ)) :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht ↦ pow_ne_zero _ (by linarith [ht.1])))
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖(((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3‖ ≤
        (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hcube : c ^ 3 * (‖s‖ + t) ^ 3 ≤ ‖s + t‖ ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hden t ht) 3
    have hpos : 0 < c ^ 3 * (‖s‖ + t) ^ 3 := by positivity
    calc
      _ ≤ (1 / 8) / (c ^ 3 * (‖s‖ + t) ^ 3) :=
        div_le_div₀ (by norm_num)
          (by rw [abs_div, abs_two]; linarith [Int.abs_fract_sq_sub_fract_le t]) hpos hcube
      _ ≤ (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by
        rw [div_div, show c ^ 3 * (‖s‖ + t) ^ 3 = c ^ 3 * (‖s‖ + t) * (‖s‖ + t) ^ 2 by ring]
        have h1 : c ^ 3 * ‖s‖ ≤ c ^ 3 * (‖s‖ + t) := by gcongr; linarith
        calc
          1 / (8 * (c ^ 3 * (‖s‖ + t) * (‖s‖ + t) ^ 2))
              ≤ 1 / (8 * (c ^ 3 * ‖s‖ * (‖s‖ + t) ^ 2)) := by gcongr
          _ = (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by
            field_simp
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hN
    (Eventually.of_forall fun t ht ↦ hnorm t ht.1.le) (hg.intervalIntegrable_of_Icc hN)
  refine hb.trans ?_
  rw [intervalIntegral.integral_const_mul, Real.integral_one_div_add_sq hs0 hN]
  have hN' : 0 ≤ (‖s‖ + (N : ℝ))⁻¹ := by positivity
  calc
    (8 * c ^ 3 * ‖s‖)⁻¹ * (‖s‖⁻¹ - (‖s‖ + (N : ℝ))⁻¹) ≤ (8 * c ^ 3 * ‖s‖)⁻¹ * ‖s‖⁻¹ := by
      gcongr
      exact sub_le_self _ hN'
    _ = 1 / (8 * c ^ 3 * ‖s‖ ^ 2) := by
      field_simp
private theorem integral_fract_div_add_sq_sub_inv_two_mul {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    (∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) - (2 * s)⁻¹ =
      -(2 * (s + N))⁻¹ + 2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hsplit : ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      (∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2) +
        (1 / 2 : ℂ) * ∫ t : ℝ in 0..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine integral_congr fun t _ ↦ ?_
      push_cast
      ring
    · have h := intervalIntegrable_fract_div_add_sq hs N
      have h2 := ((continuousOn_inv_add_ofReal_sq hs N).intervalIntegrable_of_Icc (μ := volume)
        hN).const_mul (1 / 2 : ℂ)
      refine (h.sub h2).congr fun t _ ↦ ?_
      push_cast
      ring
    · exact ((continuousOn_inv_add_ofReal_sq hs N).intervalIntegrable_of_Icc (μ := volume)
        hN).const_mul _
  rw [hsplit, integral_fract_sub_half_div_add_sq hs N, integral_inv_add_sq hs N]
  field_simp [slitPlane_ne_zero hs, add_natCast_ne_zero hs N]
  ring
private theorem norm_digamma_sub_log_add_inv_two_mul_le_of_mul_norm_add_le {s : ℂ}
    (hs : s ∈ slitPlane) {c : ℝ} (hc : 0 < c)
    (hden : ∀ t : ℝ, 0 ≤ t → c * (‖s‖ + t) ≤ ‖s + t‖) :
    ‖digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ 1 / (4 * c ^ 3 * ‖s‖ ^ 2) := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hlim := (((tendsto_log_add_sub_sum_inv_add hs).sub_const (Complex.log s)).add_const
    (2 * s)⁻¹).norm
  have hb : Tendsto (fun N : ℕ ↦ 1 / (4 * c ^ 3 * ‖s‖ ^ 2) + (2 * c * (‖s‖ + N))⁻¹) atTop
      (𝓝 (1 / (4 * c ^ 3 * ‖s‖ ^ 2) + 0)) := by
    refine tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ?_)
    refine Tendsto.const_mul_atTop (by positivity) ?_
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  rw [add_zero] at hb
  refine le_of_tendsto_of_tendsto' hlim hb fun N ↦ ?_
  have heq : Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ - Complex.log s +
      (2 * s)⁻¹ = -(2 * (s + N))⁻¹ + 2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
    rw [sum_inv_add_eq_log_sub_integral_fract hs N,
      ← integral_fract_div_add_sq_sub_inv_two_mul hs N]
    ring
  rw [heq]
  have hsN := hden N (Nat.cast_nonneg N)
  calc
    _ ≤ ‖(2 * (s + N))⁻¹‖ + 2 * (1 / (8 * c ^ 3 * ‖s‖ ^ 2)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_two]
      gcongr
      exact norm_integral_fract_kernel_le hs hc hden N
    _ ≤ (2 * c * (‖s‖ + N))⁻¹ + 2 * (1 / (8 * c ^ 3 * ‖s‖ ^ 2)) := by
      gcongr
      rw [norm_inv, norm_mul, Complex.norm_two, mul_assoc]
      gcongr
      simpa only [ofReal_natCast] using hsN
    _ = _ := by ring
theorem norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hs : |s.arg| ≤ Real.pi - δ) :
    ‖digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ 2 / ((1 - Real.cos δ) ^ 3 * ‖s‖ ^ 2) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [digamma_def, logDeriv_apply]
  have hslit := mem_slitPlane_of_abs_arg_le hδ hs hs0
  have hc : 0 < (1 - Real.cos δ) / 2 :=
    half_pos (TauCeti.one_sub_cos_pos hδ (by linarith [Real.pi_pos]))
  have h := norm_digamma_sub_log_add_inv_two_mul_le_of_mul_norm_add_le hslit hc
    (fun t ht ↦ mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ hs ht)
  convert h using 1
  field_simp
  ring
end Complex
end

-- TauCeti.Topology.PathComponent
section
open scoped unitInterval
open Topology
namespace TauCeti
variable {X : Type*} [TopologicalSpace X] (x₀ : X)
section Homeomorph
variable {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
end Homeomorph
structure PathComponentBasepoints (X : Type*) [TopologicalSpace X] where
  
  point : ZerothHomotopy X → X
  
  mk_point : ∀ c, ZerothHomotopy.mk (point c) = c
noncomputable def PathComponentBasepoints.choose (X : Type*) [TopologicalSpace X] :
    PathComponentBasepoints X :=
  ⟨Function.surjInv ZerothHomotopy.mk_surjective, Function.surjInv_eq _⟩
end TauCeti
end

-- TauCeti.Analysis.Complex.ContinuousLog.Basic
section
section
namespace TauCeti
open Metric Set
open scoped Real
variable {X : Type*} [TopologicalSpace X] {g g' : X → ℂ} {S T : Set X}
def HasContinuousLogOn (g : X → ℂ) (S : Set X) : Prop :=
  ∃ h : X → ℂ, ContinuousOn h S ∧ EqOn (fun x => Complex.exp (h x)) g S
theorem HasContinuousLogOn.ne_zero (h : HasContinuousLogOn g S) {x : X} (hx : x ∈ S) : g x ≠ 0 := by
  obtain ⟨u, -, hu⟩ := h
  rw [← hu hx]
  exact Complex.exp_ne_zero _
theorem HasContinuousLogOn.continuousOn (h : HasContinuousLogOn g S) : ContinuousOn g S := by
  obtain ⟨u, hc, hu⟩ := h
  exact (Complex.continuous_exp.comp_continuousOn hc).congr fun _ hx => (hu hx).symm
theorem eq_of_isPreconnected_of_forall_exp_eq_one {P : Set ℂ} (hP : IsPreconnected P)
    (h : ∀ w ∈ P, Complex.exp w = 1) {w₁ w₂ : ℂ} (h₁ : w₁ ∈ P) (h₂ : w₂ ∈ P) : w₁ = w₂ := by
  
  
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {1}) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ⟨ball y π, isOpen_ball, ?_⟩
    have hy1 : Complex.exp y = 1 := Set.mem_singleton_iff.mp hy
    refine subset_antisymm (fun z hz => ?_) ?_
    · have hz1 : Complex.exp z = 1 := hz.2
      have hsub : Complex.exp (z - y) = 1 := by rw [Complex.exp_sub, hz1, hy1, div_one]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsub
      have hlt : ‖z - y‖ < π := by
        rw [← dist_eq_norm]
        exact mem_ball.mp hz.1
      have him : |(z - y).im| ≤ ‖z - y‖ := Complex.abs_im_le_norm _
      have hval : (z - y).im = 2 * π * n := by
        rw [hn]
        simp [mul_comm]
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
        rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
        nlinarith [Real.pi_pos]
      have hzy : z - y = 0 := by rw [hn, hn0]; simp
      simpa [sub_eq_zero] using hzy
    · rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨mem_ball_self Real.pi_pos, hy⟩
  exact hP.constant_of_mapsTo hdisc continuousOn_id (fun w hw => h w hw) h₁ h₂
variable {K : Set ℂ} {a b w w' : ℂ}
end TauCeti
end
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.Log
section
namespace TauCeti
open Complex Set
private theorem exists_normalized_logGamma :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
      EqOn (Complex.exp ∘ L) Complex.Gamma slitPlane ∧ L 2 = 0 := by
  have hpole {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) : z ≠ -(n : ℂ) := by
    rintro rfl
    have hneg := (Complex.neg_ofReal_mem_slitPlane (x := (n : ℝ))).mp hz
    exact (Nat.cast_nonneg n).not_gt hneg
  have hsc : IsSimplyConnected slitPlane := by
    let : ContractibleSpace slitPlane :=
      starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, he⟩ := exists_differentiableOn_eqOn_exp_comp hsc isOpen_slitPlane
    (fun z hz => (Complex.differentiableAt_Gamma z
      (hpole hz)).differentiableWithinAt)
    (by rintro ⟨z, hz, hzero⟩
        exact Complex.Gamma_ne_zero (hpole hz) hzero)
  have htwo : Complex.exp (L 2) = 1 := by
    simpa using (he (ofNat_mem_slitPlane 2))
  refine ⟨fun z => L z - L 2, hL.sub_const _, fun z hz => ?_, sub_self _⟩
  simpa [Complex.exp_sub, htwo] using he hz
noncomputable def logGamma : ℂ → ℂ := Classical.choose exists_normalized_logGamma
theorem differentiableOn_logGamma : DifferentiableOn ℂ logGamma slitPlane :=
  (Classical.choose_spec exists_normalized_logGamma).1
@[simp]
theorem exp_logGamma {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.exp (logGamma z) = Complex.Gamma z :=
  (Classical.choose_spec exists_normalized_logGamma).2.1 hz
@[simp]
theorem logGamma_two : logGamma 2 = 0 :=
  (Classical.choose_spec exists_normalized_logGamma).2.2
theorem logGamma_re {z : ℂ} (hz : z ∈ slitPlane) :
    (logGamma z).re = Real.log ‖Complex.Gamma z‖ := by
  rw [← exp_logGamma hz, Complex.norm_exp, Real.log_exp]
@[simp]
theorem logGamma_ofReal {x : ℝ} (hx : 0 < x) :
    logGamma x = (Real.log (Real.Gamma x) : ℂ) := by
  let d : ℝ → ℂ := fun t => logGamma t - (Real.log (Real.Gamma t) : ℂ)
  have hc : ContinuousOn d (Ioi 0) := by
    exact (differentiableOn_logGamma.continuousOn.comp continuous_ofReal.continuousOn
      (fun t ht => ofReal_mem_slitPlane.mpr ht)).sub
      (continuous_ofReal.comp_continuousOn
        (Real.differentiableOn_Gamma_Ioi.continuousOn.log
          (fun t ht => (Real.Gamma_pos_of_pos ht).ne')))
  have he : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (d t) = 1 := by
    intro t ht
    simp only [d, Complex.exp_sub, exp_logGamma (ofReal_mem_slitPlane.mpr ht),
      Complex.Gamma_ofReal, ← Complex.ofReal_exp,
      Real.exp_log (Real.Gamma_pos_of_pos ht), div_self (ofReal_ne_zero.mpr
        (Real.Gamma_pos_of_pos ht).ne')]
  have hd : d x = d 2 :=
    eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_Ioi.image d hc)
      (by rintro _ ⟨t, ht, rfl⟩; exact he t ht) ⟨x, hx, rfl⟩ ⟨2, by norm_num, rfl⟩
  have hd2 : d 2 = 0 := by simp [d]
  exact sub_eq_zero.mp (hd.trans hd2)
theorem deriv_logGamma {z : ℂ} (hz : z ∈ slitPlane) :
    deriv logGamma z = Complex.digamma z := by
  exact deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_slitPlane differentiableOn_logGamma
    (fun _ hw => exp_logGamma hw) hz
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
section
open Complex Real Filter Set Topology Asymptotics Bornology
namespace Stirling
theorem tendsto_log_factorial_sub_stirling :
    Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ) -
      (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) + Real.log (2 * π) / 2))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ ↦ Real.log (stirlingSeq n)) atTop (𝓝 (Real.log √π)) :=
    (continuousAt_log (by positivity)).tendsto.comp tendsto_stirlingSeq_sqrt_pi
  have hm : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 1) :=
    (tendsto_mul_log_one_add_div_atTop 1).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have h := ((continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp
      ((tendsto_one_div_atTop_nhds_zero_nat).const_add (1 : ℝ)))
    simpa [Function.comp_def] using h
  have hlim := ((hs.sub_const (Real.log π / 2)).sub hm).sub (hl.const_mul (1 / 2)) |>.add_const 1
  rw [Real.log_sqrt pi_pos.le] at hlim
  simp only [mul_zero, sub_zero] at hlim
  rw [show Real.log π / 2 - Real.log π / 2 - 1 + 1 = 0 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [log_stirlingSeq_formula, show (1 : ℝ) + 1 / n = (n + 1) / n by field_simp,
    Real.log_div (by positivity) hn0.ne', Real.log_mul two_ne_zero hn0.ne',
    Real.log_div hn0.ne' (exp_pos 1).ne', Real.log_exp, Real.log_mul two_ne_zero pi_ne_zero]
  ring
end Stirling
namespace TauCeti
private noncomputable def stirlingError (s : ℂ) : ℂ :=
  logGamma s - ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * π) / 2 : ℝ))
private theorem stirlingError_apply (s : ℂ) :
    stirlingError s = logGamma s - ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * π) / 2 : ℝ)) :=
  rfl
private theorem hasDerivAt_stirlingError {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt stirlingError (digamma z - Complex.log z + (2 * z)⁻¹) z := by
  have hz0 := slitPlane_ne_zero hz
  have hL : HasDerivAt logGamma (digamma z) z := by
    rw [← deriv_logGamma hz]
    exact (differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have hlog := Complex.hasDerivAt_log hz
  have h := hL.sub ((((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).mul hlog).sub
    (hasDerivAt_id z) |>.add_const ((Real.log (2 * π) / 2 : ℝ) : ℂ))
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring
private theorem stirlingConst_nonneg {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    0 ≤ 2 / (1 - Real.cos δ) ^ 3 :=
  div_nonneg zero_le_two (pow_nonneg (one_sub_cos_pos hδ (by linarith)).le 3)
private theorem norm_stirlingError_real_mul_sub_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
    (hs : |s.arg| ≤ π - δ) (hs0 : s ≠ 0) {l : ℝ} (hl : 1 ≤ l) :
    ‖stirlingError (l * s) - stirlingError s‖ ≤ 2 / (1 - Real.cos δ) ^ 3 / ‖s‖ := by
  set K := 2 / (1 - Real.cos δ) ^ 3
  have hK : 0 ≤ K := stirlingConst_nonneg hδ hδπ
  have hmem {x : ℝ} (hx : 0 < x) : (x : ℂ) * s ∈ slitPlane := by
    refine mem_slitPlane_of_abs_arg_le hδ ?_ (mul_ne_zero (ofReal_ne_zero.mpr hx.ne') hs0)
    rwa [arg_real_mul s hx]
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y : ℝ ↦ stirlingError (y * s) - stirlingError s)
      (s * (digamma (x * s) - Complex.log (x * s) + (2 * (x * s))⁻¹)) x := by
    have hm : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * s) s x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.mul_const s
    have hc := (hasDerivAt_stirlingError (hmem hx)).comp x hm
    simpa [mul_comm] using hc.sub_const (stirlingError s)
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun y : ℝ ↦ stirlingError (y * s) - stirlingError s) (a := 1) (b := l)
    (B := fun y ↦ K / ‖s‖ * (1 - y⁻¹)) (B' := fun y ↦ K / ‖s‖ * (y ^ 2)⁻¹)
    (fun y hy ↦ (hd (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd (by linarith [hy.1])).hasDerivWithinAt)
    (by simp)
    (fun y hy ↦ (continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_inv₀ (by linarith [hy.1])))).continuousWithinAt)
    (fun y hy ↦ by
      have h := ((hasDerivAt_inv (by linarith [hy.1] : y ≠ 0)).const_sub 1).const_mul (K / ‖s‖)
      simpa using h.hasDerivWithinAt)
    (fun y hy ↦ by
      have hy0 : 0 < y := by linarith [hy.1]
      have hz := (norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le hδ hδπ
        (show |((y : ℂ) * s).arg| ≤ π - δ by rwa [arg_real_mul s hy0])).trans_eq
        (div_div _ _ _).symm
      rw [norm_mul, norm_real, Real.norm_of_nonneg hy0.le] at hz
      rw [norm_mul]
      calc
        ‖s‖ * ‖digamma (y * s) - Complex.log (y * s) + (2 * (y * s))⁻¹‖ ≤
            ‖s‖ * (K / (y * ‖s‖) ^ 2) := by gcongr
        _ = K / ‖s‖ * (y ^ 2)⁻¹ := by field_simp)
    (right_mem_Icc.mpr hl)
  refine hbound.trans ?_
  have : 0 ≤ l⁻¹ := inv_nonneg.mpr (by linarith)
  calc
    K / ‖s‖ * (1 - l⁻¹) ≤ K / ‖s‖ * 1 := by gcongr; linarith
    _ = K / ‖s‖ := mul_one _
private theorem norm_stirlingError_arc_sub_le {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) {r θ : ℝ}
    (hr : 0 < r) (hθ : |θ| ≤ π - δ) :
    ‖stirlingError (r * exp (θ * I)) - stirlingError r‖ ≤
      2 / (1 - Real.cos δ) ^ 3 / r * |θ| := by
  set K := 2 / (1 - Real.cos δ) ^ 3
  set S : Set ℝ := Icc (-(π - δ)) (π - δ)
  have hargS {φ : ℝ} (hφ : φ ∈ S) : ((r : ℂ) * exp (φ * I)).arg = φ := by
    rw [arg_real_mul _ hr, arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [hφ.1, hφ.2]
  have hmemS {φ : ℝ} (hφ : φ ∈ S) : (r : ℂ) * exp (φ * I) ∈ slitPlane := by
    refine mem_slitPlane_of_abs_arg_le hδ ?_ (mul_ne_zero (ofReal_ne_zero.mpr hr.ne')
      (Complex.exp_ne_zero _))
    rw [hargS hφ, abs_le]
    exact ⟨hφ.1, hφ.2⟩
  have hd {φ : ℝ} (hφ : φ ∈ S) : HasDerivAt (fun ψ : ℝ ↦ stirlingError (r * exp (ψ * I)))
      ((digamma (r * exp (φ * I)) - Complex.log (r * exp (φ * I)) +
        (2 * (r * exp (φ * I)))⁻¹) * (r * exp (φ * I) * I)) φ := by
    have he : HasDerivAt (fun ψ : ℝ ↦ (r : ℂ) * exp (ψ * I)) (r * exp (φ * I) * I) φ := by
      have h := ((hasDerivAt_id (φ : ℂ)).mul_const I).cexp.comp_ofReal.const_mul (r : ℂ)
      simpa [mul_assoc] using h
    exact (hasDerivAt_stirlingError (hmemS hφ)).comp φ he
  have hS : Convex ℝ S := convex_Icc _ _
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith, by linarith⟩
  have hθS : θ ∈ S := abs_le.mp hθ
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun ψ : ℝ ↦ stirlingError (r * exp (ψ * I))) (C := K / r)
    (fun φ hφ ↦ (hd hφ).hasDerivWithinAt) (fun φ hφ ↦ by
      have hz := (norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le hδ hδπ
        (s := r * exp (φ * I)) (by rw [hargS hφ, abs_le]; exact ⟨hφ.1, hφ.2⟩)).trans_eq
        (div_div _ _ _).symm
      have hn : ‖(r : ℂ) * exp (φ * I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hr.le, mul_one]
      rw [hn] at hz
      rw [norm_mul, norm_mul, hn, norm_I, mul_one]
      calc
        _ ≤ K / r ^ 2 * r := by gcongr
        _ = K / r := by field_simp) hS h0 hθS
  simpa [Real.norm_eq_abs] using hmv
private theorem tendsto_stirlingError_natCast_add_one :
    Tendsto (fun n : ℕ ↦ stirlingError ((n : ℝ) + 1 : ℝ)) atTop (𝓝 0) := by
  have h := (continuous_ofReal.tendsto 0).comp Stirling.tendsto_log_factorial_sub_stirling
  rw [ofReal_zero] at h
  refine h.congr fun n ↦ ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [Function.comp_apply, stirlingError_apply, logGamma_ofReal hn, Real.Gamma_nat_eq_factorial,
    ← ofReal_log hn.le]
  push_cast
  ring
private theorem ofReal_div_norm_mul_self {s : ℂ} (hs0 : s ≠ 0) (R : ℝ) :
    ((R / ‖s‖ : ℝ) : ℂ) * s = (R : ℂ) * exp (s.arg * I) := by
  have hr' : (‖s‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs0)
  calc ((R / ‖s‖ : ℝ) : ℂ) * s = ((R / ‖s‖ : ℝ) : ℂ) * (‖s‖ * exp (s.arg * I)) :=
        congrArg _ (norm_mul_exp_arg_mul_I s).symm
    _ = (R : ℂ) * exp (s.arg * I) := by
      push_cast
      field_simp
private theorem norm_stirlingError_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
    (hs : |s.arg| ≤ π - δ) (hs0 : s ≠ 0) :
    ‖stirlingError s‖ ≤ 2 / (1 - Real.cos δ) ^ 3 / ‖s‖ := by
  set K := 2 / (1 - Real.cos δ) ^ 3
  set r := ‖s‖
  have hr : 0 < r := norm_pos_iff.mpr hs0
  have hint : Tendsto (fun n : ℕ ↦ ‖stirlingError ((n : ℝ) + 1 : ℝ)‖) atTop (𝓝 0) := by
    simpa using tendsto_stirlingError_natCast_add_one.norm
  have hlim : Tendsto (fun n : ℕ ↦ K / r + K / ((n : ℝ) + 1) * π +
      ‖stirlingError ((n : ℝ) + 1 : ℝ)‖) atTop (𝓝 (K / r + 0 * π + 0)) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).mul_const π)).add hint
  simp only [zero_mul, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
  have hn1 : r ≤ (n : ℝ) + 1 := by linarith [Nat.le_ceil r, (Nat.cast_le (α := ℝ)).mpr hn]
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  set l := ((n : ℝ) + 1) / r
  have hl : 1 ≤ l := (one_le_div hr).mpr hn1
  
  have h1 := norm_stirlingError_real_mul_sub_le hδ hδπ hs hs0 hl
  have h2 := norm_stirlingError_arc_sub_le hδ hδπ hn0 hs
  rw [← ofReal_div_norm_mul_self hs0] at h2
  have htri : ‖stirlingError s‖ ≤ ‖stirlingError (l * s) - stirlingError s‖ +
      ‖stirlingError (l * s) - stirlingError ((n : ℝ) + 1 : ℝ)‖ +
      ‖stirlingError ((n : ℝ) + 1 : ℝ)‖ := by
    have h := norm_add₃_le (a := -(stirlingError (l * s) - stirlingError s))
      (b := stirlingError (l * s) - stirlingError ((n : ℝ) + 1 : ℝ))
      (c := stirlingError ((n : ℝ) + 1 : ℝ))
    rw [norm_neg] at h
    convert h using 2 <;> try rfl
    all_goals ring
  have hK : 0 ≤ K / ((n : ℝ) + 1) := div_nonneg (stirlingConst_nonneg hδ hδπ) hn0.le
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (abs_arg_le_pi s) hK)
  linarith
theorem norm_logGamma_sub_stirling_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
    (hs : |s.arg| ≤ π - δ) (hs0 : s ≠ 0) :
    ‖logGamma s - ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * π) / 2 : ℝ))‖ ≤
      2 / ((1 - Real.cos δ) ^ 3 * ‖s‖) := by
  rw [← div_div, ← stirlingError_apply]
  exact norm_stirlingError_le hδ hδπ hs hs0
theorem abs_log_norm_Gamma_sub_stirling_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
    (hs : |s.arg| ≤ π - δ) (hs0 : s ≠ 0) :
    |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * π) / 2)| ≤ 2 / ((1 - Real.cos δ) ^ 3 * ‖s‖) := by
  refine le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans
    (norm_logGamma_sub_stirling_le hδ hδπ hs hs0))
  congr 1
  rw [sub_re, logGamma_re (mem_slitPlane_of_abs_arg_le hδ hs hs0)]
  simp only [sub_re, add_re, mul_re, log_re, log_im, ofReal_re, sub_im, one_div, inv_re,
    normSq_ofNat, re_ofNat]
  norm_num
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Basic
section
namespace TauCeti
open NumberField nonZeroDivisors
variable (K : Type*) [Field K]
abbrev IdealArithmeticFunction := (Ideal (𝓞 K))⁰ → ℂ
namespace IdealArithmeticFunction
variable {K}
structure IsMultiplicative (f : IdealArithmeticFunction K) : Prop where
  
  map_one : f 1 = 1
  
  map_mul_of_isRelPrime {I J : (Ideal (𝓞 K))⁰}
    (hIJ : IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K))) : f (I * J) = f I * f J
section Factorization
open IsDedekindDomain (HeightOneSpectrum)
variable {f : IdealArithmeticFunction K}
theorem IsMultiplicative.map_prod [DecompositionMonoid (Ideal (𝓞 K))] (hf : f.IsMultiplicative)
    {ι : Type*} (g : ι → (Ideal (𝓞 K))⁰)
    (s : Finset ι) (hs : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (g i : Ideal (𝓞 K)) (g j)) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.map_one
  | insert i s hi ih =>
      have hrel : IsRelPrime ((g i : Ideal (𝓞 K)))
          ((∏ j ∈ s, g j : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
        rw [Submonoid.coe_finsetProd]
        exact IsRelPrime.prod_right fun j hj ↦
          hs (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, hf.map_mul_of_isRelPrime hrel,
        ih (hs.mono (by rw [Finset.coe_insert]; exact Set.subset_insert i s))]
variable [NumberField K]
end Factorization
noncomputable def zeroExtend (f : IdealArithmeticFunction K) : Ideal (𝓞 K) → ℂ := fun I =>
  Function.extend Subtype.val f 0 I
private theorem zeroExtend_eq_extend (f : IdealArithmeticFunction K) :
    f.zeroExtend = Function.extend Subtype.val f 0 := (rfl)
def restrict (g : Ideal (𝓞 K) → ℂ) : IdealArithmeticFunction K := fun I => g I
@[simp]
theorem restrict_apply (g : Ideal (𝓞 K) → ℂ) (I : (Ideal (𝓞 K))⁰) : restrict g I = g I := by
  simp [restrict]
@[simp]
theorem zeroExtend_bot (f : IdealArithmeticFunction K) : f.zeroExtend ⊥ = 0 := by
  simp [zeroExtend]
@[simp]
theorem zeroExtend_of_ne (f : IdealArithmeticFunction K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    f.zeroExtend I = f ⟨I, by simpa using hI⟩ := by
  rw [zeroExtend]
  exact Function.extend_val_apply (by simpa using hI)
@[simp]
theorem zeroExtend_restrict {g : Ideal (𝓞 K) → ℂ} (hg : g ⊥ = 0) :
    (restrict g).zeroExtend = g := by
  funext I
  by_cases hI : I = ⊥
  · simpa [hI] using hg.symm
  · simp [hI]
theorem zeroExtend_injective :
    Function.Injective (zeroExtend : IdealArithmeticFunction K → Ideal (𝓞 K) → ℂ) :=
  Function.extend_injective
    (f := (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K))) Subtype.val_injective
      (0 : Ideal (𝓞 K) → ℂ)
@[simp]
theorem zeroExtend_zero : zeroExtend (0 : IdealArithmeticFunction K) = 0 := by
  funext I
  by_cases h : I = ⊥
  · simp [h]
  · rw [zeroExtend_of_ne _ h]; rfl
@[simp]
theorem zeroExtend_neg (f : IdealArithmeticFunction K) : zeroExtend (-f) = -f.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_neg (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f 0)
@[simp]
theorem zeroExtend_sub (f g : IdealArithmeticFunction K) :
    zeroExtend (f - g) = f.zeroExtend - g.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_sub (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f g 0 0)
@[simp]
theorem zeroExtend_mul (f g : IdealArithmeticFunction K) :
    zeroExtend (f * g) = f.zeroExtend * g.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_mul (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f g 0 0)

end IdealArithmeticFunction
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
section
namespace TauCeti
open scoped nonZeroDivisors NumberField ComplexOrder
variable (K : Type*) [Field K] [NumberField K]
theorem finite_normFiber (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}.Finite := by
  exact (Ring.HasFiniteQuotients.finite_absNorm_eq n).preimage Subtype.val_injective.injOn
noncomputable def normFiber (n : ℕ) : Finset ((Ideal (𝓞 K))⁰) :=
  (finite_normFiber K n).toFinset
@[simp]
theorem mem_normFiber {I : (Ideal (𝓞 K))⁰} {n : ℕ} :
    I ∈ normFiber K n ↔ Ideal.absNorm (I : Ideal (𝓞 K)) = n := by
  simp [normFiber]
theorem coe_normFiber (n : ℕ) :
    (normFiber K n : Set ((Ideal (𝓞 K))⁰))
      = (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n} := by
  ext I
  simp
@[simp]
theorem normFiber_zero : normFiber K 0 = ∅ := by
  ext I
  rw [mem_normFiber]
  constructor
  · intro hI
    exact mem_nonZeroDivisors_iff_ne_zero.mp I.property (Ideal.absNorm_eq_zero_iff.mp hI) |>.elim
  · simp
@[simp]
theorem normFiber_one : normFiber K 1 = {1} := by
  ext I
  simp [Ideal.absNorm_eq_one_iff, Subtype.ext_iff]
noncomputable def normCoeff : IdealArithmeticFunction K →ₗ[ℂ] ArithmeticFunction ℂ where
  toFun f :=
    { toFun n := ∑ᶠ I ∈ {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}, f I
      map_zero' := by
        apply finsum_mem_eq_zero_of_forall_eq_zero
        intro I hI
        exact
          (mem_nonZeroDivisors_iff_ne_zero.mp I.property (Ideal.absNorm_eq_zero_iff.mp hI)).elim }
  map_add' f g := by
    ext n
    simp only [Pi.add_apply]
    exact finsum_mem_add_distrib (finite_normFiber K n)
  map_smul' c f := by
    ext n
    simp only [Pi.smul_apply]
    exact (DistribSMul.toAddMonoidHom ℂ c).map_finsum_mem f (finite_normFiber K n) |>.symm
theorem normCoeff_apply (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff K f n =
      ∑ᶠ I ∈ {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}, f I :=
  (rfl)
theorem normCoeff_eq_sum_normFiber (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff K f n = ∑ I ∈ normFiber K n, f I := by
  rw [normCoeff_apply, finsum_mem_eq_finite_toFinset_sum _ (finite_normFiber K n)]
  simp only [normFiber]
@[simp]
theorem normCoeff_apply_one (f : IdealArithmeticFunction K) : normCoeff K f 1 = f 1 := by
  rw [normCoeff_eq_sum_normFiber, normFiber_one]
  simp
theorem norm_normCoeff_eq_sum_norm_of_nonneg (f : IdealArithmeticFunction K) (hf : ∀ I, 0 ≤ f I)
    (n : ℕ) : ‖normCoeff K f n‖ = ∑ I ∈ normFiber K n, ‖f I‖ := by
  have h : normCoeff K f n = ((∑ I ∈ normFiber K n, ‖f I‖ : ℝ) : ℂ) := by
    rw [normCoeff_eq_sum_normFiber]
    push_cast
    exact Finset.sum_congr rfl fun I _ ↦ Complex.eq_coe_norm_of_nonneg (hf I)
  rw [h, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
section
namespace TauCeti
open scoped nonZeroDivisors NumberField ComplexOrder
variable (K : Type*) [Field K] [NumberField K]
noncomputable def idealTerm (f : IdealArithmeticFunction K) (s : ℂ) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s
theorem idealTerm_def (f : IdealArithmeticFunction K) (s : ℂ) (I : (Ideal (𝓞 K))⁰) :
    idealTerm K f s I = f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
  (rfl)
@[simp]
theorem norm_idealTerm (f : IdealArithmeticFunction K) (s : ℂ) (I : (Ideal (𝓞 K))⁰) :
    ‖idealTerm K f s I‖ = ‖f I‖ / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re := by
  rw [idealTerm_def, norm_div,
    Complex.norm_natCast_cpow_of_pos (Ideal.absNorm_pos_of_nonZeroDivisors I)]
theorem norm_idealTerm_le_of_re_le_re (f : IdealArithmeticFunction K) {s s' : ℂ}
    (h : s.re ≤ s'.re) (I : (Ideal (𝓞 K))⁰) :
    ‖idealTerm K f s' I‖ ≤ ‖idealTerm K f s I‖ := by
  have h₁ : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have _ : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re :=
    Real.rpow_pos_of_pos (by linarith) _
  simp only [norm_idealTerm]
  gcongr
theorem summable_idealTerm_of_re_le_re {f : IdealArithmeticFunction K} {s s' : ℂ}
    (h : s.re ≤ s'.re) (hf : Summable (idealTerm K f s)) : Summable (idealTerm K f s') := by
  rw [← summable_norm_iff] at hf ⊢
  exact hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_idealTerm_le_of_re_le_re K f h)
theorem summable_idealTerm_iff_of_re_eq_re {f : IdealArithmeticFunction K} {s s' : ℂ}
    (h : s.re = s'.re) : Summable (idealTerm K f s) ↔ Summable (idealTerm K f s') :=
  ⟨summable_idealTerm_of_re_le_re K h.le, summable_idealTerm_of_re_le_re K h.ge⟩
theorem summable_log_absNorm_mul_norm_idealTerm_of_re_lt_re
    {f : IdealArithmeticFunction K} {s s' : ℂ}
    (h : s.re < s'.re) (hs : Summable (idealTerm K f s)) :
    Summable fun I : (Ideal (𝓞 K))⁰ ↦
      Real.log (Ideal.absNorm (I : Ideal (𝓞 K))) * ‖idealTerm K f s' I‖ := by
  have hδ : 0 < s'.re - s.re := sub_pos.2 h
  refine Summable.of_nonneg_of_le (fun I ↦ ?_) (fun I ↦ ?_)
    ((summable_norm_iff.2 hs).mul_left (s'.re - s.re)⁻¹)
  · have h1 : (1:ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
    exact mul_nonneg (Real.log_nonneg h1) (norm_nonneg _)
  · have hN : (0:ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
    rw [norm_idealTerm, norm_idealTerm]
    
    
    have hlog := Real.log_le_rpow_div hN.le hδ
    rw [Real.rpow_sub hN] at hlog
    calc Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
            * (‖f I‖ / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s'.re)
        ≤ ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s'.re
            / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re / (s'.re - s.re))
            * (‖f I‖ / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s'.re) := by
          gcongr
      _ = (s'.re - s.re)⁻¹ * (‖f I‖ / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re) := by
          field_simp
theorem term_normCoeff_eq_sum_normFiber (f : IdealArithmeticFunction K) (s : ℂ) (n : ℕ) :
    LSeries.term (normCoeff K f) s n = ∑ I ∈ normFiber K n, idealTerm K f s I := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, normCoeff_eq_sum_normFiber, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [idealTerm_def, (mem_normFiber K).mp hI]
private theorem term_normCoeff (f : IdealArithmeticFunction K) (s : ℂ) :
    LSeries.term (normCoeff K f) s = fun n ↦
      ∑' I : (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n},
        idealTerm K f s I := by
  funext n
  rw [← coe_normFiber, Finset.tsum_subtype' (normFiber K n) (idealTerm K f s)]
  exact term_normCoeff_eq_sum_normFiber K f s n
theorem regroupByNorm {f : IdealArithmeticFunction K} {s L : ℂ} (h : HasSum (idealTerm K f s) L) :
    LSeriesHasSum (normCoeff K f) s L := by
  simpa only [LSeriesHasSum, term_normCoeff] using
    h.tsum_fiberwise fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))
theorem LSeriesSummable_normCoeff {f : IdealArithmeticFunction K} {s : ℂ}
    (h : Summable (idealTerm K f s)) : LSeriesSummable (normCoeff K f) s :=
  LSeriesHasSum.LSeriesSummable (regroupByNorm K h.hasSum)
theorem LSeries_normCoeff {f : IdealArithmeticFunction K} {s : ℂ}
    (h : Summable (idealTerm K f s)) :
    LSeries (normCoeff K f) s = ∑' I, idealTerm K f s I :=
  LSeriesHasSum.LSeries_eq (regroupByNorm K h.hasSum)
noncomputable def idealAbscissaOfAbsConv (f : IdealArithmeticFunction K) : EReal :=
  sInf <| Real.toEReal '' {x : ℝ | Summable (idealTerm K f x)}
theorem idealAbscissaOfAbsConv_def (f : IdealArithmeticFunction K) :
    idealAbscissaOfAbsConv K f = sInf (Real.toEReal '' {x : ℝ | Summable (idealTerm K f x)}) :=
  (rfl)
theorem exists_summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re
    {f : IdealArithmeticFunction K} {s : ℂ} (hs : idealAbscissaOfAbsConv K f < s.re) :
    ∃ y : ℝ, Summable (idealTerm K f y) ∧ y < s.re := by
  simpa [idealAbscissaOfAbsConv, sInf_lt_iff] using hs
theorem summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re {f : IdealArithmeticFunction K} {s : ℂ}
    (hs : idealAbscissaOfAbsConv K f < s.re) : Summable (idealTerm K f s) := by
  obtain ⟨y, hy, hys⟩ := exists_summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re K hs
  exact summable_idealTerm_of_re_le_re K (Complex.ofReal_re y ▸ hys.le) hy
theorem idealAbscissaOfAbsConv_le {f : IdealArithmeticFunction K} {s : ℂ}
    (h : Summable (idealTerm K f s)) : idealAbscissaOfAbsConv K f ≤ s.re :=
  sInf_le ⟨s.re, summable_idealTerm_of_re_le_re K (by simp) h, rfl⟩
private theorem tsum_norm_idealTerm_fiber (f : IdealArithmeticFunction K)
    (hf : ∀ n, ‖normCoeff K f n‖ = ∑ I ∈ normFiber K n, ‖f I‖) (x : ℝ) (n : ℕ) :
    ∑' I : (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n},
        ‖idealTerm K f x I‖ = ‖LSeries.term (normCoeff K f) x n‖ := by
  rw [← coe_normFiber, Finset.tsum_subtype' (normFiber K n) fun I ↦ ‖idealTerm K f x I‖]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hf n, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [norm_idealTerm, (mem_normFiber K).mp hI]
theorem summable_idealTerm_of_norm_normCoeff_eq_sum_norm (f : IdealArithmeticFunction K)
    (hf : ∀ n, ‖normCoeff K f n‖ = ∑ I ∈ normFiber K n, ‖f I‖) {s : ℂ}
    (h : LSeriesSummable (normCoeff K f) s) : Summable (idealTerm K f s) := by
  rw [summable_idealTerm_iff_of_re_eq_re K (s' := (s.re : ℂ)) (by simp)]
  replace h : LSeriesSummable (normCoeff K f) (s.re : ℂ) := h.of_re_le_re (by simp)
  refine Summable.of_norm ?_
  rw [summable_partition (f := fun I ↦ ‖idealTerm K f (s.re : ℂ) I‖) (fun _ ↦ norm_nonneg _)
    (s := fun n ↦ (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n})
    fun I ↦ ⟨Ideal.absNorm (I : Ideal (𝓞 K)), rfl, fun _ hn ↦ hn.symm⟩]
  refine ⟨fun n ↦ ?_, ?_⟩
  · have : Finite ((fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n}) :=
      (finite_normFiber K n).to_subtype
    exact Summable.of_finite
  · exact (summable_norm_iff.mpr h).congr fun n ↦
      (tsum_norm_idealTerm_fiber K f hf s.re n).symm
theorem summable_idealTerm_of_nonneg (f : IdealArithmeticFunction K) (hf : ∀ I, 0 ≤ f I) {s : ℂ}
    (h : LSeriesSummable (normCoeff K f) s) : Summable (idealTerm K f s) :=
  summable_idealTerm_of_norm_normCoeff_eq_sum_norm K f
    (norm_normCoeff_eq_sum_norm_of_nonneg K f hf) h
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Deriv
section
namespace TauCeti
open Complex
open scoped nonZeroDivisors NumberField
variable (K : Type*) [Field K] [NumberField K]
theorem hasDerivAt_idealTerm (f : IdealArithmeticFunction K) (I : (Ideal (𝓞 K))⁰) (s : ℂ) :
    HasDerivAt (fun z ↦ idealTerm K f z I)
      (-(Complex.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) * idealTerm K f s I)) s := by
  have hn : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 :=
    (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  
  
  have h := LSeries.hasDerivAt_term (fun _ ↦ f I) (Ideal.absNorm (I : Ideal (𝓞 K))) s
  simp only [LSeries.term_of_ne_zero hn, LSeries.logMul] at h
  simpa [idealTerm_def, mul_div_assoc] using h
namespace IdealArithmeticFunction
variable {K}
end IdealArithmeticFunction
open IdealArithmeticFunction
namespace IdealArithmeticFunction
end IdealArithmeticFunction
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
section
namespace TauCeti
open NumberField IsDedekindDomain nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
structure MultiplicativeIdealWeight (K : Type*) [Field K] [NumberField K] where
  
  toMonoidWithZeroHom : Ideal (𝓞 K) →*₀ ℂ
  
  finite_setOf_apply_eq_zero :
    {𝔭 : HeightOneSpectrum (𝓞 K) | toMonoidWithZeroHom 𝔭.asIdeal = 0}.Finite
namespace MultiplicativeIdealWeight
instance : FunLike (MultiplicativeIdealWeight K) (Ideal (𝓞 K)) ℂ where
  coe χ := χ.toMonoidWithZeroHom
  coe_injective χ ψ h := by
    cases χ; cases ψ
    congr 1
    exact DFunLike.coe_injective h
instance : MonoidWithZeroHomClass (MultiplicativeIdealWeight K) (Ideal (𝓞 K)) ℂ where
  map_zero χ := χ.toMonoidWithZeroHom.map_zero
  map_one χ := χ.toMonoidWithZeroHom.map_one
  map_mul χ := χ.toMonoidWithZeroHom.map_mul
theorem ext {χ ψ : MultiplicativeIdealWeight K} (h : ∀ I, χ I = ψ I) : χ = ψ :=
  DFunLike.ext _ _ h
@[simp]
theorem apply_bot (χ : MultiplicativeIdealWeight K) : χ ⊥ = 0 := map_zero χ
@[simp]
theorem apply_top (χ : MultiplicativeIdealWeight K) : χ ⊤ = 1 := by
  simpa using map_one χ
def badPrimes (χ : MultiplicativeIdealWeight K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | χ 𝔭.asIdeal = 0}
@[simp]
theorem mem_badPrimes {χ : MultiplicativeIdealWeight K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ χ.badPrimes ↔ χ 𝔭.asIdeal = 0 := Iff.rfl
theorem finite_badPrimes (χ : MultiplicativeIdealWeight K) : χ.badPrimes.Finite :=
  χ.finite_setOf_apply_eq_zero
abbrev IsGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) : Prop :=
  Ideal.IsPrimeTo I χ.badPrimes
theorem apply_ne_zero_iff_isGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ I ≠ 0 ↔ χ.IsGood I := by
  constructor
  · intro h
    apply Ideal.isPrimeTo_iff.mpr
    constructor
    · exact fun hbot ↦ h (by simp [hbot])
    · intro 𝔭 h𝔭 ⟨J, hJ⟩
      apply h
      rw [hJ, map_mul, mem_badPrimes.mp h𝔭, zero_mul]
  · intro hI
    refine hI.induction_on (motive:=fun J => χ J ≠ 0) (by rw [← Ideal.one_eq_top, map_one];simp) fun 𝔭 J h𝔭 _ ih ↦ ?_
    exact (map_mul χ _ _).trans_ne (mul_ne_zero h𝔭 ih)
theorem apply_eq_zero_iff_not_isGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ I = 0 ↔ ¬ χ.IsGood I := by
  rw [← not_ne_iff, χ.apply_ne_zero_iff_isGood]
section Operations
variable {S : Set (HeightOneSpectrum (𝓞 K))}
noncomputable instance : Mul (MultiplicativeIdealWeight K) where
  mul χ ψ :=
    { toMonoidWithZeroHom := χ.toMonoidWithZeroHom * ψ.toMonoidWithZeroHom
      finite_setOf_apply_eq_zero := by
        refine (χ.finite_badPrimes.union ψ.finite_badPrimes).subset fun 𝔭 h𝔭 ↦ ?_
        
        
        have hzero : χ 𝔭.asIdeal * ψ 𝔭.asIdeal = 0 :=
          (MonoidHom.mul_apply χ.toMonoidWithZeroHom.toMonoidHom
            ψ.toMonoidWithZeroHom.toMonoidHom 𝔭.asIdeal).symm.trans h𝔭
        exact mul_eq_zero.mp hzero }
@[simp]
theorem mul_apply (χ ψ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    (χ * ψ) I = χ I * ψ I := (rfl)
noncomputable instance : One (MultiplicativeIdealWeight K) where
  one :=
    { toMonoidWithZeroHom := 1
      finite_setOf_apply_eq_zero := by
        refine Set.finite_empty.subset fun 𝔭 h𝔭 ↦ ?_
        exact 𝔭.ne_bot (MonoidWithZeroHom.one_apply_eq_zero_iff.mp h𝔭) }
@[simp]
theorem one_apply (I : Ideal (𝓞 K)) :
    (1 : MultiplicativeIdealWeight K) I = if I = ⊥ then 0 else 1 :=
  MonoidWithZeroHom.one_apply_def I
@[simp]
theorem badPrimes_mul (χ ψ : MultiplicativeIdealWeight K) :
    (χ * ψ).badPrimes = χ.badPrimes ∪ ψ.badPrimes := by
  ext 𝔭
  simp [badPrimes, mul_eq_zero]
def conj (χ : MultiplicativeIdealWeight K) : MultiplicativeIdealWeight K where
  toMonoidWithZeroHom := ((starRingEnd ℂ) : ℂ →+* ℂ).toMonoidWithZeroHom.comp
    χ.toMonoidWithZeroHom
  finite_setOf_apply_eq_zero := χ.finite_badPrimes.subset fun 𝔭 h𝔭 ↦ by
    simpa [badPrimes, MonoidWithZeroHom.comp_apply] using! h𝔭
@[simp]
theorem conj_apply (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ.conj I = starRingEnd ℂ (χ I) := (rfl)
@[simp]
theorem badPrimes_conj (χ : MultiplicativeIdealWeight K) : χ.conj.badPrimes = χ.badPrimes := by
  ext 𝔭
  simp [badPrimes]
@[simp]
theorem conj_conj (χ : MultiplicativeIdealWeight K) : χ.conj.conj = χ := by
  apply MultiplicativeIdealWeight.ext
  intro I
  simp
end Operations
def toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) : IdealArithmeticFunction K :=
  IdealArithmeticFunction.restrict χ
@[simp]
theorem toIdealArithmeticFunction_apply (χ : MultiplicativeIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ I :=
  IdealArithmeticFunction.restrict_apply _ I
theorem isMultiplicative_toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) :
    χ.toIdealArithmeticFunction.IsMultiplicative := by
  constructor <;> simp <;> rw [← Ideal.one_eq_top, map_one]
@[simp]
theorem zeroExtend_toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) :
    χ.toIdealArithmeticFunction.zeroExtend = ⇑χ :=
  IdealArithmeticFunction.zeroExtend_restrict χ.apply_bot
theorem toIdealArithmeticFunction_injective :
    Function.Injective
      (toIdealArithmeticFunction : MultiplicativeIdealWeight K → IdealArithmeticFunction K) := by
  intro χ ψ h
  exact DFunLike.coe_injective (by
    rw [← zeroExtend_toIdealArithmeticFunction χ, ← zeroExtend_toIdealArithmeticFunction ψ, h])
@[simp]
theorem toIdealArithmeticFunction_one :
    (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction = 1 := by
  ext I
  have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]

end MultiplicativeIdealWeight
abbrev UnitaryIdealWeight (K : Type*) [Field K] [NumberField K] : Type _ :=
  {χ : MultiplicativeIdealWeight K //
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭 ∉ χ.badPrimes → ‖χ 𝔭.asIdeal‖ = 1}
namespace UnitaryIdealWeight
theorem norm_eq_one (χ : UnitaryIdealWeight K) {I : Ideal (𝓞 K)} (hI : χ.1.IsGood I) :
    ‖χ.1 I‖ = 1 := by
  refine hI.induction_on (motive:=fun J => ‖χ.1 J‖ = 1) (by rw [← Ideal.one_eq_top,map_one,norm_one]) fun 𝔭 J h𝔭 _ ih ↦ ?_
  rw [map_mul, norm_mul, χ.2 𝔭 h𝔭, ih, one_mul]
theorem norm_le_one (χ : UnitaryIdealWeight K) (I : Ideal (𝓞 K)) : ‖χ.1 I‖ ≤ 1 := by
  by_cases hI : χ.1.IsGood I
  · exact (norm_eq_one χ hI).le
  · rw [(MultiplicativeIdealWeight.apply_eq_zero_iff_not_isGood χ.1 I).mpr hI, norm_zero]
    exact zero_le_one
end UnitaryIdealWeight
namespace UnitaryIdealWeight
noncomputable instance : One (UnitaryIdealWeight K) :=
  ⟨1, fun 𝔭 _ ↦ by simp [MultiplicativeIdealWeight.one_apply, 𝔭.ne_bot]⟩
@[simp]
theorem val_one : (1 : UnitaryIdealWeight K).1 = 1 := rfl
noncomputable instance : Mul (UnitaryIdealWeight K) where
  mul χ ψ :=
    ⟨χ.1 * ψ.1, fun 𝔭 h𝔭 ↦ by
      rw [MultiplicativeIdealWeight.badPrimes_mul, Set.mem_union, not_or] at h𝔭
      rw [TauCeti.MultiplicativeIdealWeight.mul_apply, norm_mul, χ.2 𝔭 h𝔭.1, ψ.2 𝔭 h𝔭.2,
        one_mul]⟩
@[simp]
theorem val_mul (χ ψ : UnitaryIdealWeight K) : (χ * ψ).1 = χ.1 * ψ.1 := rfl
def conj (χ : UnitaryIdealWeight K) : UnitaryIdealWeight K :=
  ⟨χ.1.conj, fun 𝔭 h𝔭 ↦ by
    rw [MultiplicativeIdealWeight.badPrimes_conj] at h𝔭
    simpa using χ.2 𝔭 h𝔭⟩
@[simp]
theorem val_conj (χ : UnitaryIdealWeight K) : (conj χ).1 = χ.1.conj := (rfl)
@[simp]
theorem conj_conj (χ : UnitaryIdealWeight K) : conj (conj χ) = χ := Subtype.ext <| by simp

def toIdealArithmeticFunction (χ : UnitaryIdealWeight K) : IdealArithmeticFunction K :=
  χ.1.toIdealArithmeticFunction
@[simp]
theorem toIdealArithmeticFunction_apply (χ : UnitaryIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ.1 I :=
  MultiplicativeIdealWeight.toIdealArithmeticFunction_apply χ.1 I
end UnitaryIdealWeight
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
section
namespace TauCeti
open Filter
open scoped nonZeroDivisors NumberField Topology ComplexOrder
variable (K : Type*) [Field K] [NumberField K]
theorem finite_setOf_absNorm_real_le (x : ℝ) :
    {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊x⌋₊).subset fun _ hI ↦ Nat.le_floor hI
theorem card_absNorm_real_le_mono {x y : ℝ} (h : x ≤ y) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} ≤
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y} := by
  have : Finite {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y} :=
    (finite_setOf_absNorm_real_le K y).to_subtype
  refine Nat.card_le_card_of_injective (fun I ↦ ⟨I.1, I.2.trans h⟩) fun a b hab ↦ ?_
  injection hab with hab'
  exact Subtype.ext hab'
theorem one_le_card_absNorm_real_le {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
  have hfin : Finite {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} :=
    (finite_setOf_absNorm_real_le K x).to_subtype
  have hne : Nonempty {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} :=
    ⟨⟨1, by simpa using hx⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨hne, hfin⟩)
structure IdealCountingLinearBounds where
  
  lower : ℝ
  
  upper : ℝ
  
  lower_pos : 0 < lower
  
  upper_pos : 0 < upper
  
  le_card (x : ℝ) (hx : 1 ≤ x) :
    lower * x ≤ Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}
  
  card_le (x : ℝ) (hx : 1 ≤ x) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) ≤ upper * x
private theorem exists_le_card_and_card_le_of_le :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      NumberField.dedekindZeta_residue K / 2 * x ≤
          Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} ∧
        (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) ≤
          (NumberField.dedekindZeta_residue K + 1) * x := by
  set r : ℝ := NumberField.dedekindZeta_residue K with hr
  have hpos : 0 < r := NumberField.dedekindZeta_residue_pos K
  have htend : Tendsto (fun x : ℝ ↦
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x)
      atTop (𝓝 r) := by
    rw [hr, NumberField.dedekindZeta_residue_def]
    exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (((htend.eventually_const_lt (by linarith : r / 2 < r)).and
      (htend.eventually_lt_const (by linarith : r < r + 1))).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max X₀ 1, le_max_right _ _, fun x hx ↦ ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hX₀ x ((le_max_left X₀ 1).trans hx)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one h₃
  exact ⟨(le_div_iff₀ hxpos).mp h₁.le, (div_le_iff₀ hxpos).mp h₂.le⟩
private theorem inv_mul_le_card_of_le_of_le {X x : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) :
    X⁻¹ * x ≤ Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} :=
  le_trans (inv_mul_le_one_of_le₀ hxX (zero_le_one.trans (hx.trans hxX)))
    (by exact_mod_cast one_le_card_absNorm_real_le K hx)
theorem idealCount_linearBounds : Nonempty (IdealCountingLinearBounds K) := by
  set r : ℝ := NumberField.dedekindZeta_residue K
  have hpos : 0 < r := NumberField.dedekindZeta_residue_pos K
  obtain ⟨X, hX1, hmain⟩ := exists_le_card_and_card_le_of_le K
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  set M : ℝ :=
    (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} : ℝ) with hM
  have hupos : (0 : ℝ) < max (r + 1) M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨{
    lower := min (r / 2) X⁻¹
    upper := max (r + 1) M
    lower_pos := lt_min (by linarith) (inv_pos.mpr hXpos)
    upper_pos := hupos
    le_card := ?_
    card_le := ?_ }⟩
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rcases le_or_gt X x with hxX | hxX
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hxpos.le) (hmain x hxX).1
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hxpos.le)
        (inv_mul_le_card_of_le_of_le K hx hxX.le)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rcases le_or_gt X x with hxX | hxX
    · exact le_trans (hmain x hxX).2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le)
    · have h1 : (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ)
          ≤ M := by rw [hM]; exact_mod_cast card_absNorm_real_le_mono K hxX.le
      exact h1.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hupos.le hx))
theorem norm_normCoeff_one (n : ℕ) :
    ‖normCoeff K (1 : IdealArithmeticFunction K) n‖ = (normFiber K n).card := by
  rw [normCoeff_eq_sum_normFiber]
  simp
theorem sum_norm_normCoeff_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ‖normCoeff K (1 : IdealArithmeticFunction K) k‖
      = Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (n : ℝ)} := by
  classical
  have hfin := finite_setOf_absNorm_real_le K (n : ℝ)
  have key : hfin.toFinset.card = ∑ k ∈ Finset.Icc 1 n, (normFiber K k).card := by
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
      (t := Finset.Icc 1 n) (fun I hI ↦ ?_) |>.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Ideal.absNorm_pos_of_nonZeroDivisors I, ?_⟩
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hI
      exact_mod_cast hI
    · congr 1
      ext I
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_normFiber]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rw [h]
      exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hcard : Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (n : ℝ)}
      = hfin.toFinset.card := Nat.card_eq_card_finite_toFinset hfin
  rw [hcard, key, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ norm_normCoeff_one K k
theorem isBigO_sum_norm_normCoeff_one :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖normCoeff K (1 : IdealArithmeticFunction K) k‖)
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
  obtain ⟨b⟩ := idealCount_linearBounds K
  refine Asymptotics.IsBigO.of_bound b.upper ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [sum_norm_normCoeff_one, Real.rpow_one, Real.norm_natCast, Real.norm_natCast]
  exact b.card_le n h1
theorem abscissaOfAbsConv_normCoeff_one_le :
    LSeries.abscissaOfAbsConv (normCoeff K (1 : IdealArithmeticFunction K)) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy ↦ ?_
  exact LSeriesSummable_of_sum_norm_bigO (isBigO_sum_norm_normCoeff_one K) zero_le_one
    (by simpa using hy)
private theorem sum_Ioc_norm_normCoeff_one (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, ‖normCoeff K (1 : IdealArithmeticFunction K) k‖
      = Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (n : ℝ)} := by
  
  have hinterval : Finset.Icc 1 n = Finset.Ioc 0 n := by
    simpa only [Nat.succ_eq_succ] using Finset.Icc_succ_left_eq_Ioc 0 n
  rw [← sum_norm_normCoeff_one, hinterval]
private theorem lower_mul_sub_upper_mul_le_sum_Ioc_norm_normCoeff_one
    (b : IdealCountingLinearBounds K) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    b.lower * ((m * N : ℕ) : ℝ) - b.upper * (N : ℝ) ≤
      ∑ k ∈ Finset.Ioc N (m * N), ‖normCoeff K (1 : IdealArithmeticFunction K) k‖ := by
  have hNM : N ≤ m * N := Nat.le_mul_of_pos_left N (lt_of_lt_of_le zero_lt_one hm)
  have hsplit : (∑ k ∈ Finset.Ioc 0 N, ‖normCoeff K (1 : IdealArithmeticFunction K) k‖)
      + ∑ k ∈ Finset.Ioc N (m * N), ‖normCoeff K (1 : IdealArithmeticFunction K) k‖
      = ∑ k ∈ Finset.Ioc 0 (m * N), ‖normCoeff K (1 : IdealArithmeticFunction K) k‖ :=
    Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hNM
  have hlow : b.lower * ((m * N : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Ioc 0 (m * N), ‖normCoeff K (1 : IdealArithmeticFunction K) k‖ := by
    rw [sum_Ioc_norm_normCoeff_one]
    exact b.le_card _ (by exact_mod_cast Nat.lt_of_lt_of_le hN hNM)
  have hup : (∑ k ∈ Finset.Ioc 0 N, ‖normCoeff K (1 : IdealArithmeticFunction K) k‖)
      ≤ b.upper * (N : ℝ) := by
    rw [sum_Ioc_norm_normCoeff_one]
    exact b.card_le _ (by exact_mod_cast hN)
  linarith
private theorem sum_Ioc_norm_normCoeff_one_div_le_sum_Ioc_norm_term {m N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Ioc N (m * N), ‖normCoeff K (1 : IdealArithmeticFunction K) k‖) /
        ((m * N : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Ioc N (m * N),
        ‖LSeries.term (normCoeff K (1 : IdealArithmeticFunction K)) 1 k‖ := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  rw [LSeries.norm_term_eq]
  simp only [Complex.one_re, if_neg hk0, Real.rpow_one]
  refine div_le_div_of_nonneg_left (norm_nonneg _) hkpos ?_
  exact_mod_cast hk2
private theorem lower_div_two_le_sum_Ioc_norm_term (b : IdealCountingLinearBounds K) {m N : ℕ}
    (hm : 2 * b.upper / b.lower ≤ (m : ℝ)) (hN : 1 ≤ N) :
    b.lower / 2 ≤ ∑ k ∈ Finset.Ioc N (m * N),
      ‖LSeries.term (normCoeff K (1 : IdealArithmeticFunction K)) 1 k‖ := by
  have hmpos : (0 : ℝ) < m :=
    lt_of_lt_of_le (div_pos (by linarith [b.upper_pos]) b.lower_pos) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  have hupperm : b.upper / m ≤ b.lower / 2 := by
    rw [div_le_div_iff₀ hmpos two_pos]
    have := (div_le_iff₀ b.lower_pos).mp hm
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (m * N : ℕ) := by positivity
  refine le_trans ?_ (sum_Ioc_norm_normCoeff_one_div_le_sum_Ioc_norm_term K hN)
  rw [le_div_iff₀ hMpos]
  have hcast : ((m * N : ℕ) : ℝ) = (m : ℝ) * (N : ℝ) := by push_cast; ring
  have hkey : b.lower / 2 * ((m : ℝ) * N) ≤ b.lower * ((m : ℝ) * N) - b.upper * N := by
    have h2 : b.upper * (N : ℝ) ≤ b.lower / 2 * ((m : ℝ) * N) := by
      have := mul_le_mul_of_nonneg_right hupperm (le_of_lt hNpos)
      rw [div_mul_eq_mul_div, div_le_iff₀ hmpos] at this
      nlinarith
    nlinarith [b.lower_pos]
  calc b.lower / 2 * ((m * N : ℕ) : ℝ) = b.lower / 2 * ((m : ℝ) * N) := by rw [hcast]
    _ ≤ b.lower * ((m : ℝ) * N) - b.upper * N := hkey
    _ = b.lower * ((m * N : ℕ) : ℝ) - b.upper * N := by rw [hcast]
    _ ≤ ∑ k ∈ Finset.Ioc N (m * N), ‖normCoeff K (1 : IdealArithmeticFunction K) k‖ :=
      lower_mul_sub_upper_mul_le_sum_Ioc_norm_normCoeff_one K b hm1 hN
theorem not_LSeriesSummable_normCoeff_one :
    ¬ LSeriesSummable (normCoeff K (1 : IdealArithmeticFunction K)) 1 := by
  intro hsum
  obtain ⟨b⟩ := idealCount_linearBounds K
  set g : ℕ → ℝ := fun n ↦ ‖LSeries.term (normCoeff K (1 : IdealArithmeticFunction K)) 1 n‖
    with hgdef
  have hgsum : Summable g := summable_norm_iff.mpr hsum
  have hgnn : ∀ n, 0 ≤ g n := fun n ↦ norm_nonneg _
  set m : ℕ := ⌈2 * b.upper / b.lower⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hmR : 2 * b.upper / b.lower ≤ (m : ℝ) := by
    rw [hmdef]
    push_cast
    linarith [Nat.le_ceil (2 * b.upper / b.lower)]
  
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ioc 0 N, g k) atTop (𝓝 (∑' k, g k)) := by
    have hg0 : g 0 = 0 := by simp [hgdef]
    refine (hgsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    rw [Function.comp_apply, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.add_one_pos N), hg0, zero_add,
      Finset.Ico_add_one_add_one_eq_Ioc]
  have htail : Tendsto (fun N : ℕ ↦ (∑' k, g k) - ∑ k ∈ Finset.Ioc 0 N, g k) atTop (𝓝 0) := by
    simpa using hpartial.const_sub (∑' k, g k)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((htail.eventually_lt_const (by linarith [b.lower_pos] : (0 : ℝ) < b.lower / 2)).and
      (eventually_ge_atTop 1))
  obtain ⟨h1, h2⟩ := hN N le_rfl
  have hNM : N ≤ m * N := Nat.le_mul_of_pos_left N (lt_of_lt_of_le zero_lt_one hm1)
  have hle : ∑ k ∈ Finset.Ioc N (m * N), g k ≤ (∑' k, g k) - ∑ k ∈ Finset.Ioc 0 N, g k := by
    have hsplit : (∑ k ∈ Finset.Ioc 0 N, g k) + ∑ k ∈ Finset.Ioc N (m * N), g k
        = ∑ k ∈ Finset.Ioc 0 (m * N), g k :=
      Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hNM
    have hbound : ∑ k ∈ Finset.Ioc 0 (m * N), g k ≤ ∑' k, g k :=
      hgsum.sum_le_tsum _ (fun k _ ↦ hgnn k)
    linarith
  linarith [lower_div_two_le_sum_Ioc_norm_term K b hmR h2]
@[simp]
theorem abscissaOfAbsConv_normCoeff_one :
    LSeries.abscissaOfAbsConv (normCoeff K (1 : IdealArithmeticFunction K)) = 1 := by
  refine le_antisymm (abscissaOfAbsConv_normCoeff_one_le K) ?_
  by_contra h
  exact not_LSeriesSummable_normCoeff_one K
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := 1) (by simpa using not_le.mp h))
@[simp]
theorem LSeriesSummable_normCoeff_one_iff {s : ℂ} :
    LSeriesSummable (normCoeff K (1 : IdealArithmeticFunction K)) s ↔ 1 < s.re := by
  refine ⟨fun h ↦ ?_, fun h ↦ LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_⟩
  · have h1 : (1 : ℝ) ≤ s.re := by
      have hle := h.abscissaOfAbsConv_le
      rw [abscissaOfAbsConv_normCoeff_one K] at hle
      exact_mod_cast hle
    rcases h1.lt_or_eq with h2 | h2
    · exact h2
    · exact absurd
        ((LSeriesSummable_iff_of_re_eq_re (s' := 1) (by rw [Complex.one_re, ← h2])).mp h)
        (not_LSeriesSummable_normCoeff_one K)
  · rw [abscissaOfAbsConv_normCoeff_one K]
    exact_mod_cast h
theorem summable_idealTerm_one_iff {K : Type*} [Field K] [NumberField K] {s : ℂ} :
    Summable (idealTerm K (1 : IdealArithmeticFunction K) s) ↔ 1 < s.re := by
  refine ⟨fun h ↦ (LSeriesSummable_normCoeff_one_iff K).mp (LSeriesSummable_normCoeff K h),
    fun h ↦ ?_⟩
  exact summable_idealTerm_of_nonneg K 1 (fun _ ↦ zero_le_one)
    ((LSeriesSummable_normCoeff_one_iff K).mpr h)
theorem summable_idealTerm_of_bounded_of_one_lt_re {K : Type*} [Field K] [NumberField K]
    {f : IdealArithmeticFunction K} {C : ℝ} (hf : ∀ I : (Ideal (𝓞 K))⁰, ‖f I‖ ≤ C) {s : ℂ}
    (hs : 1 < s.re) : Summable (idealTerm K f s) := by
  refine Summable.of_norm_bounded
    (g := fun I ↦ C * ‖idealTerm K (1 : IdealArithmeticFunction K) s I‖)
    (((summable_idealTerm_one_iff.mpr hs).norm).mul_left C) fun I ↦ ?_
  rw [norm_idealTerm, norm_idealTerm]
  have hpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re :=
    Real.rpow_pos_of_pos (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I) _
  have hone : ‖(1 : IdealArithmeticFunction K) I‖ = 1 := by simp
  rw [hone, mul_one_div]
  gcongr
  exact hf I
theorem summable_idealTerm_of_unitary_of_one_lt_re {K : Type*} [Field K] [NumberField K]
    (χ : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm K χ.toIdealArithmeticFunction s) := by
  refine summable_idealTerm_of_bounded_of_one_lt_re (C := 1) (fun I ↦ ?_) hs
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
  exact χ.norm_le_one _
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
section
namespace TauCeti
open scoped nonZeroDivisors NumberField
namespace IdealArithmeticFunction
variable {K : Type*} [Field K]
open Classical in
noncomputable def delta : IdealArithmeticFunction K := fun A => if A = 1 then 1 else 0
@[simp]
theorem delta_one : delta (1 : (Ideal (𝓞 K))⁰) = 1 := by
  simp [delta]
@[simp]
theorem delta_of_ne_one {A : (Ideal (𝓞 K))⁰} (hA : A ≠ 1) : delta A = 0 := by
  simp [delta, hA]
end IdealArithmeticFunction
variable {K : Type*} [Field K] [NumberField K]
namespace Ideal
theorem finite_setOf_mul_eq (A : (Ideal (𝓞 K))⁰) :
    {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ | p.1 * p.2 = A}.Finite := by
  let hfin : Fintype {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd _ (nonZeroDivisors.coe_ne_zero A)
  have hdvd : {I : Ideal (𝓞 K) | I ∣ (A : Ideal (𝓞 K))}.Finite :=
    Set.Finite.ofFinset
      (Finset.univ.image (Subtype.val : {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} → _))
      (by simp)
  
  refine Set.Finite.of_finite_image (f := fun p => ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
    (hdvd.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.2 : Ideal (𝓞 K)), by simpa using congrArg Subtype.val hp.symm⟩
  · rintro p hp q hq hpq
    have h1 : p.1 = q.1 := Subtype.ext hpq
    have h2 : p.2 = q.2 := by
      refine mul_left_cancel (a := p.1) ?_
      rw [hp, ← hq, h1]
    exact Prod.ext h1 h2
noncomputable def divisorsAntidiagonal (A : (Ideal (𝓞 K))⁰) :
    Finset ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) :=
  (finite_setOf_mul_eq A).toFinset
@[simp]
theorem mem_divisorsAntidiagonal {A : (Ideal (𝓞 K))⁰} {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰} :
    p ∈ divisorsAntidiagonal A ↔ p.1 * p.2 = A := by
  simp [divisorsAntidiagonal]
end Ideal
namespace IdealArithmeticFunction
noncomputable def convolution (f g : IdealArithmeticFunction K) : IdealArithmeticFunction K :=
  fun A => ∑ p ∈ Ideal.divisorsAntidiagonal A, f p.1 * g p.2
@[simp]
theorem convolution_apply (f g : IdealArithmeticFunction K) (A : (Ideal (𝓞 K))⁰) :
    convolution f g A = ∑ p ∈ Ideal.divisorsAntidiagonal A, f p.1 * g p.2 :=
  (rfl)
end IdealArithmeticFunction
variable (K : Type*) [Field K] [NumberField K]
@[simp]
theorem normCoeff_delta : normCoeff K IdealArithmeticFunction.delta = 1 := by
  classical
  ext n
  by_cases hn : n = 1
  · subst n
    rw [normCoeff_apply_one, IdealArithmeticFunction.delta_one]
    simp
  · simp only [normCoeff_eq_sum_normFiber, ArithmeticFunction.one_apply, hn]
    apply Finset.sum_eq_zero
    intro I hI
    apply IdealArithmeticFunction.delta_of_ne_one
    intro hI_one
    subst I
    have hnorm := (mem_normFiber K).mp hI
    exact hn (by simpa using hnorm.symm)
@[simp]
theorem normCoeff_convolution (f g : IdealArithmeticFunction K) :
    normCoeff K (f.convolution g) = normCoeff K f * normCoeff K g := by
  ext n
  rcases n with _ | n
  · simp
  simp only [normCoeff_eq_sum_normFiber, IdealArithmeticFunction.convolution_apply,
    ArithmeticFunction.mul_apply, Finset.sum_mul_sum, Finset.sum_sigma']
  
  
  refine Finset.sum_nbij'
    (fun ⟨_, p⟩ ↦
      ⟨(Ideal.absNorm (p.1 : Ideal (𝓞 K)), Ideal.absNorm (p.2 : Ideal (𝓞 K))),
        ⟨p.1, p.2⟩⟩)
    (fun ⟨_d, ⟨B, C⟩⟩ ↦ ⟨B * C, (B, C)⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_sigma, mem_normFiber, Ideal.mem_divisorsAntidiagonal,
      Nat.mem_divisorsAntidiagonal] <;>
    aesop (add simp [map_mul])
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
section
open scoped nonZeroDivisors NumberField
open IsDedekindDomain (HeightOneSpectrum)
namespace IsDedekindDomain.HeightOneSpectrum
variable {K : Type*} [Field K]
theorem absNorm_primeIdealPow [NumberField K] (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    Ideal.absNorm (primeIdealPow P e : Ideal (𝓞 K)) = Ideal.absNorm P.asIdeal ^ e := by
  rw [coe_primeIdealPow, map_pow]
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti
namespace IdealArithmeticFunction
variable {K : Type*} [Field K]
noncomputable def localPowerSeries (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ f (P.primeIdealPow n)
@[simp]
theorem coeff_localPowerSeries (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    PowerSeries.coeff n (localPowerSeries f P) =
      f (P.primeIdealPow n) := by
  simp only [localPowerSeries, PowerSeries.coeff_mk]
@[simp]
theorem constantCoeff_localPowerSeries (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) :
    (localPowerSeries f P).constantCoeff = f 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_localPowerSeries, P.primeIdealPow_zero]
noncomputable def localArithmeticFactor [NumberField K] (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  ArithmeticFunction.ofPowerSeries (Ideal.absNorm P.asIdeal) (localPowerSeries f P)
theorem localArithmeticFactor_def [NumberField K] (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) :
    localArithmeticFactor f P =
      ArithmeticFunction.ofPowerSeries (Ideal.absNorm P.asIdeal) (localPowerSeries f P) := by
  rw [localArithmeticFactor]
section NumberField
variable [NumberField K]
@[simp]
theorem localArithmeticFactor_apply_pow (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    localArithmeticFactor f P (Ideal.absNorm P.asIdeal ^ n) =
      f (P.primeIdealPow n) := by
  rw [localArithmeticFactor, ArithmeticFunction.ofPowerSeries_apply_pow
    (NumberField.HeightOneSpectrum.one_lt_absNorm P)]
  exact coeff_localPowerSeries f P n
@[simp]
theorem localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) {m : ℕ}
    (hm : ¬ ∃ n : ℕ, Ideal.absNorm P.asIdeal ^ n = m) :
    localArithmeticFactor f P m = 0 := by
  rw [localArithmeticFactor, ArithmeticFunction.ofPowerSeries_apply
    (NumberField.HeightOneSpectrum.one_lt_absNorm P),
    Function.extend_apply' _ _ _ (by simpa using hm), Pi.zero_apply]
theorem isMultiplicative_localArithmeticFactor
    {f : IdealArithmeticFunction K} (hf : f 1 = 1)
    (P : HeightOneSpectrum (𝓞 K)) :
    (localArithmeticFactor f P).IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · obtain ⟨p, n, hn, _hpP, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
    exact ⟨p, n, hp.prime, hn, hnorm.symm⟩
  · simpa using hf
theorem isMultiplicative_eulerProduct {f : IdealArithmeticFunction K} (hf : f 1 = 1) :
    (ArithmeticFunction.eulerProduct f.localArithmeticFactor).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_eulerProduct _ (isMultiplicative_localArithmeticFactor hf)
theorem tendsTo_eulerProduct_localArithmeticFactor (f : IdealArithmeticFunction K)
    (hf : f 1 = 1) (n : ℕ) :
    ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
      (∏ P ∈ S, localArithmeticFactor f P) n =
        ArithmeticFunction.eulerProduct f.localArithmeticFactor n := by
  simp_rw [localArithmeticFactor_def]
  exact
    ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (fun P : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm P.asIdeal)
      (fun P ↦ localPowerSeries f P)
      (fun P ↦ (constantCoeff_localPowerSeries f P).trans hf) n
end NumberField
section IsDedekindDomain
variable [IsDedekindDomain (𝓞 K)]
end IsDedekindDomain
noncomputable def supportedPart (f : IdealArithmeticFunction K)
    (S : Set (HeightOneSpectrum (𝓞 K))) : IdealArithmeticFunction K :=
  Set.indicator {A : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ} f
variable {f : IdealArithmeticFunction K} {S : Set (HeightOneSpectrum (𝓞 K))}
  {A : (Ideal (𝓞 K))⁰}
@[simp]
theorem supportedPart_apply_of_isPrimeTo_compl (hA : Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ) :
    supportedPart f S A = f A :=
  Set.indicator_of_mem
    (s := {A : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ}) hA f
@[simp]
theorem supportedPart_apply_of_not_isPrimeTo_compl (hA : ¬ Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ) :
    supportedPart f S A = 0 :=
  Set.indicator_of_notMem
    (s := {A : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ}) hA f
theorem isPrimeTo_compl_of_supportedPart_apply_ne_zero (hA : supportedPart f S A ≠ 0) :
    Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ :=
  not_not.mp fun h ↦ hA (supportedPart_apply_of_not_isPrimeTo_compl h)
section IsDedekindDomain
variable [IsDedekindDomain (𝓞 K)]
@[simp]
theorem supportedPart_empty (f : IdealArithmeticFunction K) :
    supportedPart f ∅ = f 1 • delta := by
  funext A
  have hiff : Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (∅ : Set (HeightOneSpectrum (𝓞 K)))ᶜ ↔ A = 1 := by
    rw [Set.compl_empty, Ideal.isPrimeTo_univ_iff, ← Ideal.one_eq_top]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rcases eq_or_ne A 1 with rfl | hA
  · simp
  · simp [supportedPart_apply_of_not_isPrimeTo_compl fun h ↦ hA (hiff.mp h),
      delta_of_ne_one hA]
private theorem exists_eq_pow_of_supportedPart_singleton_apply_ne_zero
    {P : HeightOneSpectrum (𝓞 K)} {I : (Ideal (𝓞 K))⁰} (hI : supportedPart f {P} I ≠ 0) :
    ∃ m : ℕ, (I : Ideal (𝓞 K)) = P.asIdeal ^ m :=
  Ideal.isPrimeTo_compl_singleton_iff.mp (isPrimeTo_compl_of_supportedPart_apply_ne_zero hI)
end IsDedekindDomain
variable [NumberField K]
private theorem supportedPart_mul_eq_zero_of_ne {P : HeightOneSpectrum (𝓞 K)} (hPS : P ∈ Sᶜ)
    {A B C : (Ideal (𝓞 K))⁰} {n : ℕ} (hB : Ideal.IsPrimeTo (B : Ideal (𝓞 K)) Sᶜ)
    (hC : (C : Ideal (𝓞 K)) = P.asIdeal ^ n)
    (hA : (A : Ideal (𝓞 K)) = P.asIdeal ^ n * (B : Ideal (𝓞 K))) :
    ∀ p ∈ Ideal.divisorsAntidiagonal A, p ≠ (B, C) →
      supportedPart f S p.1 * supportedPart f {P} p.2 = 0 := by
  intro p hp hne
  by_contra hp0
  have h1 := isPrimeTo_compl_of_supportedPart_apply_ne_zero (left_ne_zero_of_mul hp0)
  obtain ⟨m, h2⟩ :=
    exists_eq_pow_of_supportedPart_singleton_apply_ne_zero (right_ne_zero_of_mul hp0)
  have hmul : (p.1 : Ideal (𝓞 K)) * (p.2 : Ideal (𝓞 K)) = (A : Ideal (𝓞 K)) := by
    rw [← Submonoid.coe_mul, Ideal.mem_divisorsAntidiagonal.mp hp]
  have heq : P.asIdeal ^ m * (p.1 : Ideal (𝓞 K)) = P.asIdeal ^ n * (B : Ideal (𝓞 K)) := by
    rw [← h2, mul_comm, hmul, hA]
  obtain ⟨rfl, hval⟩ :=
    Ideal.eq_and_eq_of_pow_mul_eq_pow_mul P.ne_bot (h1.not_dvd hPS) (hB.not_dvd hPS) heq
  exact hne (Prod.ext (Subtype.ext hval) (Subtype.ext (h2.trans hC.symm)))
private theorem isPrimeTo_compl_insert_of_supportedPart_mul_ne_zero
    {P : HeightOneSpectrum (𝓞 K)} {A : (Ideal (𝓞 K))⁰} {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰}
    (hp : p ∈ Ideal.divisorsAntidiagonal A)
    (hp0 : supportedPart f S p.1 * supportedPart f {P} p.2 ≠ 0) :
    Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (insert P S)ᶜ := by
  have h1 := isPrimeTo_compl_of_supportedPart_apply_ne_zero (left_ne_zero_of_mul hp0)
  obtain ⟨m, h2⟩ :=
    exists_eq_pow_of_supportedPart_singleton_apply_ne_zero (right_ne_zero_of_mul hp0)
  rw [← congrArg Subtype.val (Ideal.mem_divisorsAntidiagonal.mp hp), Submonoid.coe_mul]
  refine Ideal.isPrimeTo_mul_iff.mpr
    ⟨h1.mono (Set.compl_subset_compl.mpr (Set.subset_insert P S)), ?_⟩
  rw [h2]
  exact (Ideal.isPrimeTo_asIdeal_iff.mpr (by simp)).pow m
theorem supportedPart_insert (hf : f.IsMultiplicative) {P : HeightOneSpectrum (𝓞 K)}
    (hP : P ∉ S) :
    supportedPart f (insert P S) = convolution (supportedPart f S) (supportedPart f {P}) := by
  have hPS : P ∈ Sᶜ := Set.mem_compl hP
  funext A
  rw [convolution_apply]
  by_cases hA : Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (insert P S)ᶜ
  · obtain ⟨n, J, hJ, hAJ⟩ := hA.exists_eq_pow_mul (𝔭 := P)
    obtain ⟨B, rfl⟩ : ∃ B : (Ideal (𝓞 K))⁰, (B : Ideal (𝓞 K)) = J :=
      ⟨⟨J, mem_nonZeroDivisors_of_ne_zero (by simpa using hJ.ne_bot)⟩, rfl⟩
    have hCP : Ideal.IsPrimeTo ((P.primeIdealPow n : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
        ({P} : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
      Ideal.isPrimeTo_compl_singleton_iff.mpr ⟨n, P.coe_primeIdealPow n⟩
    have hBC : B * P.primeIdealPow n = A :=
      Subtype.ext (by rw [Submonoid.coe_mul, P.coe_primeIdealPow, mul_comm, ← hAJ])
    rw [Finset.sum_eq_single_of_mem (B, P.primeIdealPow n)
        (Ideal.mem_divisorsAntidiagonal.mpr hBC)
        (supportedPart_mul_eq_zero_of_ne hPS hJ (P.coe_primeIdealPow n) hAJ),
      supportedPart_apply_of_isPrimeTo_compl hA, supportedPart_apply_of_isPrimeTo_compl hJ,
      supportedPart_apply_of_isPrimeTo_compl hCP,
      ← hf.map_mul_of_isRelPrime
        ((hJ.mono (Set.singleton_subset_iff.mpr hPS)).isRelPrime hCP), hBC]
  · rw [supportedPart_apply_of_not_isPrimeTo_compl hA]
    exact (Finset.sum_eq_zero fun p hp ↦ not_not.mp fun hp0 ↦
      hA (isPrimeTo_compl_insert_of_supportedPart_mul_ne_zero hp hp0)).symm
@[simp]
theorem normCoeff_supportedPart_singleton (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) :
    normCoeff K (supportedPart f {P}) = localArithmeticFactor f P := by
  have h2 : 2 ≤ Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
  ext n
  rw [normCoeff_eq_sum_normFiber]
  by_cases hn : ∃ k : ℕ, Ideal.absNorm P.asIdeal ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    have hCmem : P.primeIdealPow k ∈ normFiber K (Ideal.absNorm P.asIdeal ^ k) := by
      rw [mem_normFiber, P.coe_primeIdealPow, map_pow]
    have hother : ∀ I ∈ normFiber K (Ideal.absNorm P.asIdeal ^ k), I ≠ P.primeIdealPow k →
        supportedPart f ({P} : Set (HeightOneSpectrum (𝓞 K))) I = 0 := by
      intro I hI hIC
      by_contra hI0
      obtain ⟨j, hj⟩ := exists_eq_pow_of_supportedPart_singleton_apply_ne_zero hI0
      have hjk : Ideal.absNorm P.asIdeal ^ j = Ideal.absNorm P.asIdeal ^ k := by
        rw [← map_pow, ← hj]
        exact (mem_normFiber K).mp hI
      exact hIC (Subtype.ext (by rw [hj, P.coe_primeIdealPow, Nat.pow_right_injective h2 hjk]))
    rw [Finset.sum_eq_single_of_mem (P.primeIdealPow k) hCmem hother,
      supportedPart_apply_of_isPrimeTo_compl
        (Ideal.isPrimeTo_compl_singleton_iff.mpr ⟨k, P.coe_primeIdealPow k⟩),
      localArithmeticFactor_apply_pow]
  · rw [localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq f P hn]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    by_contra hI0
    obtain ⟨j, hj⟩ := exists_eq_pow_of_supportedPart_singleton_apply_ne_zero hI0
    exact hn ⟨j, by rw [← map_pow, ← hj]; exact (mem_normFiber K).mp hI⟩
theorem normCoeff_supportedPart (hf : f.IsMultiplicative)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    normCoeff K (supportedPart f (S : Set (HeightOneSpectrum (𝓞 K))))
      = ∏ P ∈ S, localArithmeticFactor f P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.coe_empty, supportedPart_empty, hf.map_one, one_smul, normCoeff_delta,
        Finset.prod_empty]
  | insert P S hPS ih =>
      rw [Finset.coe_insert, supportedPart_insert hf (by simpa using hPS), normCoeff_convolution,
        ih, normCoeff_supportedPart_singleton, Finset.prod_insert hPS, mul_comm]
theorem eventually_normCoeff_supportedPart_eq (f : IdealArithmeticFunction K) (n : ℕ) :
    ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
      normCoeff K (supportedPart f (S : Set (HeightOneSpectrum (𝓞 K)))) n =
        normCoeff K f n := by
  filter_upwards [(Filter.eventually_all_finset (normFiber K n)).mpr
    fun A _ ↦ Ideal.eventually_isPrimeTo_compl (nonZeroDivisors.coe_ne_zero A)] with S hS
  rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber]
  exact Finset.sum_congr rfl fun A hA ↦ supportedPart_apply_of_isPrimeTo_compl (hS A hA)
theorem normCoeff_eq_eulerProduct (hf : f.IsMultiplicative) :
    normCoeff K f = ArithmeticFunction.eulerProduct f.localArithmeticFactor := by
  ext n
  obtain ⟨S, hcoeff, hprod⟩ := ((eventually_normCoeff_supportedPart_eq f n).and
    (tendsTo_eulerProduct_localArithmeticFactor f hf.map_one n)).exists
  rw [normCoeff_supportedPart hf S] at hcoeff
  exact hcoeff.symm.trans hprod
theorem IsMultiplicative.normCoeff (hf : f.IsMultiplicative) : (normCoeff K f).IsMultiplicative :=
  normCoeff_eq_eulerProduct hf ▸ isMultiplicative_eulerProduct hf.map_one
end IdealArithmeticFunction
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
section
namespace TauCeti
open scoped nonZeroDivisors NumberField
open IsDedekindDomain (HeightOneSpectrum)
structure EulerProductData (K : Type*) [Field K] [NumberField K] where
  
  toIdealArithmeticFunction : IdealArithmeticFunction K
  
  isMultiplicative : toIdealArithmeticFunction.IsMultiplicative
namespace EulerProductData
variable {K : Type*} [Field K] [NumberField K]
instance : CoeFun (EulerProductData K) fun _ ↦ ((Ideal (𝓞 K))⁰) → ℂ where
  coe := EulerProductData.toIdealArithmeticFunction
noncomputable def localArithmeticFactor (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  D.toIdealArithmeticFunction.localArithmeticFactor P
theorem localArithmeticFactor_eq (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) :
    D.localArithmeticFactor P = D.toIdealArithmeticFunction.localArithmeticFactor P :=
  (rfl)
@[simp]
theorem localArithmeticFactor_apply_pow (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    D.localArithmeticFactor P (Ideal.absNorm P.asIdeal ^ n) =
      D (P.primeIdealPow n) :=
  IdealArithmeticFunction.localArithmeticFactor_apply_pow D.toIdealArithmeticFunction P n
@[simp]
theorem localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) {m : ℕ}
    (hm : ¬ ∃ n : ℕ, Ideal.absNorm P.asIdeal ^ n = m) :
    D.localArithmeticFactor P m = 0 :=
  IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq
    D.toIdealArithmeticFunction P hm
noncomputable def ofMultiplicativeIdealWeight (χ : MultiplicativeIdealWeight K) :
    EulerProductData K where
  toIdealArithmeticFunction := χ.toIdealArithmeticFunction
  isMultiplicative := χ.isMultiplicative_toIdealArithmeticFunction
@[simp]
theorem toIdealArithmeticFunction_ofMultiplicativeIdealWeight (χ : MultiplicativeIdealWeight K) :
    (ofMultiplicativeIdealWeight χ).toIdealArithmeticFunction = χ.toIdealArithmeticFunction := by
  funext I
  rfl
@[simp]
theorem ofMultiplicativeIdealWeight_apply (χ : MultiplicativeIdealWeight K)
    (I : (Ideal (𝓞 K))⁰) : ofMultiplicativeIdealWeight χ I = χ I := by
  exact MultiplicativeIdealWeight.toIdealArithmeticFunction_apply χ I
noncomputable instance : One (EulerProductData K) where
  one := ofMultiplicativeIdealWeight 1
@[simp]
theorem one_apply (I : (Ideal (𝓞 K))⁰) : (1 : EulerProductData K) I = 1 := by
  have hone : (1 : EulerProductData K) = ofMultiplicativeIdealWeight 1 := rfl
  rw [hone, ofMultiplicativeIdealWeight_apply]
  have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  simp [MultiplicativeIdealWeight.one_apply, hI]
end EulerProductData
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
section
open scoped NumberField
open IsDedekindDomain (HeightOneSpectrum)
namespace IsDedekindDomain.HeightOneSpectrum
variable {K : Type*} [Field K] [NumberField K]
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti
open scoped nonZeroDivisors ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
namespace EulerProductData
open IdealArithmeticFunction
variable (D : EulerProductData K) {s : ℂ}
noncomputable def eulerFactor (D : EulerProductData K) (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  LSeries (D.localArithmeticFactor P) s
theorem eulerFactor_def (D : EulerProductData K) (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    D.eulerFactor P s = LSeries (D.localArithmeticFactor P) s := by
  rw [eulerFactor]
theorem eulerFactor_eq_tsum (D : EulerProductData K) (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    D.eulerFactor P s =
      ∑' e : ℕ, idealTerm K D.toIdealArithmeticFunction s
        (P.primeIdealPow e) := by
  have hsupp : Function.support
      (fun n : ℕ ↦ (D.localArithmeticFactor P n : ℂ) / (n : ℂ) ^ s) ⊆
      Set.range fun e : ℕ ↦ Ideal.absNorm P.asIdeal ^ e := by
    intro n hn
    simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hn
    by_contra hpow
    exact hn.1 (D.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq P hpow)
  rw [eulerFactor_def, LSeries_def₀ (by simp),
    ← (Nat.pow_right_injective
      (NumberField.HeightOneSpectrum.one_lt_absNorm P)).tsum_eq hsupp]
  refine tsum_congr fun e ↦ ?_
  rw [localArithmeticFactor_apply_pow, idealTerm_def,
    P.absNorm_primeIdealPow]
end EulerProductData
namespace IdealArithmeticFunction
variable {f : IdealArithmeticFunction K} {s : ℂ}
theorem idealTerm_supportedPart (f : IdealArithmeticFunction K)
    (S : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    idealTerm K (supportedPart f S) s =
      Set.indicator {I : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (I : Ideal (𝓞 K)) Sᶜ}
        (idealTerm K f s) := by
  funext I
  by_cases hI : I ∈ {I : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (I : Ideal (𝓞 K)) Sᶜ}
  · rw [Set.indicator_of_mem hI, idealTerm_def, idealTerm_def,
      supportedPart_apply_of_isPrimeTo_compl hI]
  · rw [Set.indicator_of_notMem hI, idealTerm_def,
      supportedPart_apply_of_not_isPrimeTo_compl hI, zero_div]
theorem norm_idealTerm_supportedPart_le (f : IdealArithmeticFunction K)
    (S : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) (I : (Ideal (𝓞 K))⁰) :
    ‖idealTerm K (supportedPart f S) s I‖ ≤ ‖idealTerm K f s I‖ := by
  rw [idealTerm_supportedPart]
  exact norm_indicator_le_norm_self _ _
theorem summable_idealTerm_supportedPart (hs : Summable (idealTerm K f s))
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    Summable (idealTerm K (supportedPart f S) s) := by
  rw [idealTerm_supportedPart]
  exact hs.indicator _
theorem LSeriesSummable_localArithmeticFactor (hs : Summable (idealTerm K f s))
    (P : HeightOneSpectrum (𝓞 K)) :
    LSeriesSummable (localArithmeticFactor f P) s := by
  rw [← normCoeff_supportedPart_singleton f P]
  exact LSeriesSummable_normCoeff K (summable_idealTerm_supportedPart hs _)
theorem coe_normCoeff_supportedPart_empty (hf : f 1 = 1) :
    ⇑(normCoeff K (supportedPart f (∅ : Set (HeightOneSpectrum (𝓞 K))))) = LSeries.delta := by
  rw [supportedPart_empty, hf, one_smul, normCoeff_delta]
  funext n
  simp [ArithmeticFunction.one_apply, LSeries.delta]
theorem summable_idealTerm_primeIdealPow_one (hs : Summable (idealTerm K f s)) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦ idealTerm K f s (P.primeIdealPow 1) :=
  hs.comp_injective HeightOneSpectrum.primeIdealPow_one_injective
end IdealArithmeticFunction
namespace EulerProductData
open IdealArithmeticFunction
variable (D : EulerProductData K) {s : ℂ}
theorem LSeriesSummable_localArithmeticFactor
    (hs : Summable (idealTerm K D.toIdealArithmeticFunction s))
    (P : HeightOneSpectrum (𝓞 K)) :
    LSeriesSummable (D.localArithmeticFactor P) s := by
  rw [D.localArithmeticFactor_eq]
  exact IdealArithmeticFunction.LSeriesSummable_localArithmeticFactor hs P
theorem LSeriesSummable_normCoeff_supportedPart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ P ∈ S, LSeriesSummable (D.localArithmeticFactor P) s) :
    LSeriesSummable (normCoeff K (supportedPart D.toIdealArithmeticFunction
      (S : Set (HeightOneSpectrum (𝓞 K))))) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.coe_empty, coe_normCoeff_supportedPart_empty D.isMultiplicative.map_one]
      refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [LSeries.term_delta, hn]
  | insert P S hPS ih =>
      rw [Finset.coe_insert, supportedPart_insert D.isMultiplicative (by simpa using hPS),
        normCoeff_convolution, normCoeff_supportedPart_singleton]
      refine ArithmeticFunction.LSeriesSummable_mul
        (ih fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)) ?_
      rw [← D.localArithmeticFactor_eq P]
      exact hS P (Finset.mem_insert_self P S)
theorem LSeries_normCoeff_supportedPart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ P ∈ S, LSeriesSummable (D.localArithmeticFactor P) s) :
    LSeries (normCoeff K (supportedPart D.toIdealArithmeticFunction
      (S : Set (HeightOneSpectrum (𝓞 K))))) s = ∏ P ∈ S, D.eulerFactor P s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.coe_empty, coe_normCoeff_supportedPart_empty D.isMultiplicative.map_one,
        LSeries_delta, Pi.one_apply, Finset.prod_empty]
  | insert P S hPS ih =>
      have hSsum := D.LSeriesSummable_normCoeff_supportedPart S
        fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)
      have hPsum : LSeriesSummable
          (normCoeff K (supportedPart D.toIdealArithmeticFunction
            ({P} : Set (HeightOneSpectrum (𝓞 K))))) s := by
        rw [normCoeff_supportedPart_singleton, ← D.localArithmeticFactor_eq P]
        exact hS P (Finset.mem_insert_self P S)
      rw [Finset.coe_insert, supportedPart_insert D.isMultiplicative (by simpa using hPS),
        normCoeff_convolution, ArithmeticFunction.LSeries_mul' hSsum hPsum,
        ih fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ),
        normCoeff_supportedPart_singleton,
        Finset.prod_insert hPS, mul_comm]
      rw [eulerFactor_def, localArithmeticFactor_eq]
theorem hasProd_eulerFactor (hs : Summable (idealTerm K D.toIdealArithmeticFunction s)) :
    HasProd (fun P ↦ D.eulerFactor P s)
      (LSeries (normCoeff K D.toIdealArithmeticFunction) s) := by
  have key : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∏ P ∈ S, D.eulerFactor P s =
        ∑' I, idealTerm K (supportedPart D.toIdealArithmeticFunction
          (S : Set (HeightOneSpectrum (𝓞 K)))) s I := by
    intro S
    rw [← D.LSeries_normCoeff_supportedPart S
        fun P _ ↦ D.LSeriesSummable_localArithmeticFactor hs P,
      LSeries_normCoeff K (summable_idealTerm_supportedPart hs _)]
  rw [HasProd, SummationFilter.unconditional_filter, LSeries_normCoeff K hs]
  simp only [key]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun I ↦ ‖idealTerm K D.toIdealArithmeticFunction s I‖)
    (summable_norm_iff.mpr hs) (fun I ↦ ?_) (Filter.Eventually.of_forall fun S I ↦ ?_)
  · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ideal.eventually_isPrimeTo_compl (nonZeroDivisors.coe_ne_zero I)] with S hS
    rw [idealTerm_def, idealTerm_def, supportedPart_apply_of_isPrimeTo_compl hS]
  · exact norm_idealTerm_supportedPart_le D.toIdealArithmeticFunction _ s I
end EulerProductData
namespace MultiplicativeIdealWeight
open IdealArithmeticFunction
variable (χ : MultiplicativeIdealWeight K) {s : ℂ}
@[simp]
theorem idealTerm_toIdealArithmeticFunction_primeIdealPow (P : HeightOneSpectrum (𝓞 K)) (e : ℕ)
    (s : ℂ) :
    idealTerm K χ.toIdealArithmeticFunction s (P.primeIdealPow e) =
      (χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s) ^ e := by
  rw [idealTerm_def, toIdealArithmeticFunction_apply,
    P.absNorm_primeIdealPow, P.coe_primeIdealPow,
    map_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul, div_pow]
theorem norm_div_lt_one_of_summable_idealTerm
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s))
    (P : HeightOneSpectrum (𝓞 K)) :
    ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s‖ < 1 := by
  rw [← summable_geometric_iff_norm_lt_one]
  exact (hs.comp_injective P.primeIdealPow_injective).congr fun e ↦
    idealTerm_toIdealArithmeticFunction_primeIdealPow χ P e s
theorem summable_div_of_summable_idealTerm
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s :=
  (IdealArithmeticFunction.summable_idealTerm_primeIdealPow_one hs).congr fun P ↦ by
    simp [idealTerm_toIdealArithmeticFunction_primeIdealPow χ P 1 s]
theorem one_sub_div_ne_zero_of_summable_idealTerm
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) (P : HeightOneSpectrum (𝓞 K)) :
    1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s ≠ 0 := fun h ↦ by
  have hlt := norm_div_lt_one_of_summable_idealTerm χ hs P
  rw [sub_eq_zero] at h
  rw [← h] at hlt
  simp at hlt
theorem eulerFactor_ofMultiplicativeIdealWeight
    (P : HeightOneSpectrum (𝓞 K))
    (hP : ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s‖ < 1) :
    (EulerProductData.ofMultiplicativeIdealWeight χ).eulerFactor P s =
      (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ := by
  rw [EulerProductData.eulerFactor_eq_tsum,
    EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight,
    tsum_congr fun e ↦ idealTerm_toIdealArithmeticFunction_primeIdealPow χ P e s]
  exact tsum_geometric_of_norm_lt_one hP
theorem hasProd_eulerFactor (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦
        (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹)
      (LSeries (normCoeff K χ.toIdealArithmeticFunction) s) := by
  have hfun : (fun P : HeightOneSpectrum (𝓞 K) ↦
      (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹) =
      fun P ↦ (EulerProductData.ofMultiplicativeIdealWeight χ).eulerFactor P s :=
    funext fun P ↦ (eulerFactor_ofMultiplicativeIdealWeight χ P
      (norm_div_lt_one_of_summable_idealTerm χ hs P)).symm
  rw [hfun]
  have hprod := (EulerProductData.ofMultiplicativeIdealWeight χ).hasProd_eulerFactor
    (s := s) (by
      simpa only [EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight] using hs)
  simpa only [EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight] using hprod
end MultiplicativeIdealWeight
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
section
namespace TauCeti
open Complex IsDedekindDomain
open scoped NumberField
namespace MultiplicativeIdealWeight
open IdealArithmeticFunction
variable {K : Type*} [Field K] [NumberField K] (χ : MultiplicativeIdealWeight K) {s : ℂ}
theorem summable_neg_log_one_sub
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      -log (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)) :=
  (Summable.clog_one_sub (χ.summable_div_of_summable_idealTerm hs)).neg
theorem exp_tsum_neg_log_one_sub_eq_LSeries
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    exp (∑' P : HeightOneSpectrum (𝓞 K),
        -log (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)) =
      LSeries (normCoeff K χ.toIdealArithmeticFunction) s := by
  have hne := χ.one_sub_div_ne_zero_of_summable_idealTerm hs
  have H := (χ.summable_neg_log_one_sub hs).hasSum.cexp.tprod_eq
  simp only [Function.comp_apply, exp_neg, exp_log (hne _)] at H
  exact H.symm.trans (χ.hasProd_eulerFactor hs).tprod_eq
theorem tsum_prime_pow_eq_tsum_neg_log_one_sub
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1) =
      ∑' P : HeightOneSpectrum (𝓞 K),
        -log (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s) :=
  tsum_taylorSeries_neg_log
    (r := fun P : HeightOneSpectrum (𝓞 K) ↦ χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)
    (χ.norm_div_lt_one_of_summable_idealTerm hs)
theorem exp_tsum_prime_pow_eq_LSeries
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    exp (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1)) =
      LSeries (normCoeff K χ.toIdealArithmeticFunction) s := by
  rw [χ.tsum_prime_pow_eq_tsum_neg_log_one_sub hs, χ.exp_tsum_neg_log_one_sub_eq_LSeries hs]
end MultiplicativeIdealWeight
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
section
namespace TauCeti
open Complex IsDedekindDomain
open scoped nonZeroDivisors NumberField
namespace EulerProductData
open IdealArithmeticFunction
variable {K : Type*} [Field K] [NumberField K] (D : EulerProductData K)
end EulerProductData
namespace MultiplicativeIdealWeight
open IdealArithmeticFunction
variable {K : Type*} [Field K] [NumberField K] (χ : MultiplicativeIdealWeight K)
theorem hasDerivAt_prime_pow_taylor_term (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z) ^ (e + 1)
        / ((e : ℂ) + 1))
      (-(Complex.log (Ideal.absNorm P.asIdeal : ℂ)
        * (χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s) ^ (e + 1))) s := by
  have hne : ((e : ℂ) + 1) ≠ 0 := by
    have : ((e : ℂ) + 1) = ((e + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast Nat.succ_ne_zero e
  have hterm : ∀ z : ℂ, (χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z) ^ (e + 1)
      = idealTerm K χ.toIdealArithmeticFunction z (P.primeIdealPow (e + 1)) := fun z ↦
    (idealTerm_toIdealArithmeticFunction_primeIdealPow χ P (e + 1) z).symm
  have hlog : Complex.log ((Ideal.absNorm ((P.primeIdealPow (e + 1) : (Ideal (𝓞 K))⁰) :
        Ideal (𝓞 K))) : ℂ)
      = ((e : ℂ) + 1) * Complex.log (Ideal.absNorm P.asIdeal : ℂ) := by
    rw [P.absNorm_primeIdealPow, ← Complex.natCast_log, ← Complex.natCast_log]
    push_cast [Real.log_pow]
    ring
  have hval : -(Complex.log (Ideal.absNorm P.asIdeal : ℂ)
        * idealTerm K χ.toIdealArithmeticFunction s (P.primeIdealPow (e + 1)))
      = -(Complex.log ((Ideal.absNorm ((P.primeIdealPow (e + 1) : (Ideal (𝓞 K))⁰) :
            Ideal (𝓞 K))) : ℂ)
          * idealTerm K χ.toIdealArithmeticFunction s (P.primeIdealPow (e + 1)))
        / ((e : ℂ) + 1) := by
    rw [hlog]
    field_simp
  simp_rw [hterm]
  rw [hval]
  exact (hasDerivAt_idealTerm K χ.toIdealArithmeticFunction
    (P.primeIdealPow (e + 1)) s).div_const ((e : ℂ) + 1)
theorem norm_log_mul_prime_pow_le (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) {σ₀ : ℝ} {z : ℂ}
    (hz : σ₀ ≤ z.re) :
    ‖-(Complex.log (Ideal.absNorm P.asIdeal : ℂ)
        * (χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z) ^ (e + 1))‖
      ≤ Real.log (Ideal.absNorm P.asIdeal)
          * ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (σ₀ : ℂ)‖ ^ (e + 1) := by
  have hlogpos : 0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).le)
  have hlog : ‖Complex.log (Ideal.absNorm P.asIdeal : ℂ)‖
      = Real.log (Ideal.absNorm P.asIdeal) := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hlogpos]
  have hmono : ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z‖
      ≤ ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (σ₀ : ℂ)‖ := by
    have := norm_idealTerm_le_of_re_le_re K χ.toIdealArithmeticFunction
      (s := (σ₀ : ℂ)) (s' := z) (by simpa using hz) (P.primeIdealPow 1)
    simpa [idealTerm_toIdealArithmeticFunction_primeIdealPow] using this
  rw [norm_neg, norm_mul, norm_pow, hlog]
  gcongr
theorem summable_log_absNorm_mul_norm_prime_pow {s s' : ℂ} (h : s.re < s'.re)
    (hs : Summable (idealTerm K χ.toIdealArithmeticFunction s)) :
    Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal)
        * ‖χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s'‖ ^ (pe.2 + 1) := by
  have hs' : Summable (idealTerm K χ.toIdealArithmeticFunction s') :=
    summable_idealTerm_of_re_le_re K h.le hs
  have hwr : Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      Real.log (Ideal.absNorm P.asIdeal)
        * ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s'‖ := by
    refine ((summable_log_absNorm_mul_norm_idealTerm_of_re_lt_re K h hs).comp_injective
      HeightOneSpectrum.primeIdealPow_one_injective).congr fun P ↦ ?_
    have hP : 0 < Ideal.absNorm P.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm P
      omega
    simp only [Function.comp_apply, norm_idealTerm, HeightOneSpectrum.coe_primeIdealPow, pow_one,
      toIdealArithmeticFunction_apply, norm_div, Complex.norm_natCast_cpow_of_pos hP]
  have hhalf : ∀ᶠ P : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s'‖ ≤ 1 / 2 :=
    (χ.summable_div_of_summable_idealTerm hs').tendsto_cofinite_zero.norm.eventually_le_const
      (by norm_num)
  refine summable_mul_norm_pow_succ ?_ hwr ?_
  · exact ⟨1 / 2, by norm_num, by filter_upwards [hhalf] with P hP _; linarith⟩
  · exact fun P _ ↦ χ.norm_div_lt_one_of_summable_idealTerm hs' P
theorem hasDerivAt_tsum_prime_pow {s : ℂ}
    (hs : idealAbscissaOfAbsConv K χ.toIdealArithmeticFunction < s.re) :
    HasDerivAt (fun z : ℂ ↦ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1))
      (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)
          * (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1))) s := by
  obtain ⟨s₀, hs₀, hs₀s⟩ : ∃ y : ℝ, Summable (idealTerm K χ.toIdealArithmeticFunction y)
      ∧ y < s.re := by simpa [idealAbscissaOfAbsConv_def, sInf_lt_iff] using hs
  obtain ⟨σ₀, hσ₁₀, hσ₀s⟩ := exists_between hs₀s
  have hu : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal)
        * ‖χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ₀ : ℂ)‖ ^ (pe.2 + 1) :=
    χ.summable_log_absNorm_mul_norm_prime_pow (s := (s₀ : ℂ)) (s' := (σ₀ : ℂ))
      (by simpa using hσ₁₀) hs₀
  have hsum : Summable (idealTerm K χ.toIdealArithmeticFunction s) :=
    summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re K hs
  have hy₀ := Complex.summable_taylorSeries_neg_log
    (r := fun P : HeightOneSpectrum (𝓞 K) ↦
      χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)
    (χ.summable_div_of_summable_idealTerm hsum)
    (χ.norm_div_lt_one_of_summable_idealTerm hsum)
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) ↦
      (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1))
    (g' := fun (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) ↦
      -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)
        * (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1)))
    (t := {z : ℂ | σ₀ < z.re}) (y₀ := s)
    hu (isOpen_lt continuous_const continuous_re)
    (convex_halfSpace_re_gt σ₀).isPreconnected
    (fun pe z _ ↦ χ.hasDerivAt_prime_pow_taylor_term pe.1 pe.2 z)
    (fun pe z hz ↦ χ.norm_log_mul_prime_pow_le pe.1 pe.2 (le_of_lt hz))
    hσ₀s hy₀ hσ₀s
theorem logDeriv_LSeries_eq_tsum_prime_pow {s : ℂ}
    (hs : idealAbscissaOfAbsConv K χ.toIdealArithmeticFunction < s.re) :
    logDeriv (LSeries (normCoeff K χ.toIdealArithmeticFunction)) s
      = ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)
          * (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)) := by
  obtain ⟨y, hy, hys⟩ : ∃ y : ℝ, Summable (idealTerm K χ.toIdealArithmeticFunction y)
      ∧ y < s.re := by simpa [idealAbscissaOfAbsConv_def, sInf_lt_iff] using hs
  set U : Set ℂ := {z : ℂ | y < z.re} with hU
  set f : ℂ → ℂ := fun z ↦ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
    (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1) with hf
  have hmem : ∀ z ∈ U, idealAbscissaOfAbsConv K χ.toIdealArithmeticFunction < z.re := by
    intro z hz
    rw [hU, Set.mem_ofPred_eq] at hz
    exact lt_of_le_of_lt (by simpa using idealAbscissaOfAbsConv_le K hy) (by exact_mod_cast hz)
  have hsU : s ∈ U := by rw [hU, Set.mem_ofPred_eq]; exact hys
  have hUo : IsOpen U := by rw [hU]; exact isOpen_lt continuous_const continuous_re
  have hderiv : ∀ z ∈ U, HasDerivAt f
      (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)
          * (χ pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1))) z := by
    intro z hz
    rw [hf]
    exact χ.hasDerivAt_tsum_prime_pow (hmem z hz)
  have hdiff : DifferentiableOn ℂ f U := fun z hz ↦
    (hderiv z hz).differentiableAt.differentiableWithinAt
  have heq : Set.EqOn (Complex.exp ∘ f) (LSeries (normCoeff K χ.toIdealArithmeticFunction)) U := by
    intro z hz
    rw [Function.comp_apply, hf]
    exact χ.exp_tsum_prime_pow_eq_LSeries
      (summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re K (hmem z hz))
  rw [← deriv_eq_logDeriv_of_eqOn_exp_comp hUo hdiff heq hsU, (hderiv s hsU).deriv]
end MultiplicativeIdealWeight
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
section
open Asymptotics Filter IsDedekindDomain NumberField
open scoped NumberField
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]
theorem sum_comp_rationalPrimeBelow_le {g : ℕ → ℝ} {F : Finset (HeightOneSpectrum (𝓞 K))}
    {T : Finset ℕ} (hg : ∀ m ∈ T, 0 ≤ g m) (hFT : ∀ 𝔭 ∈ F, rationalPrimeBelow 𝔭 ∈ T) :
    ∑ 𝔭 ∈ F, g (rationalPrimeBelow 𝔭) ≤ Module.finrank ℚ K * ∑ m ∈ T, g m := by
  rw [← Finset.sum_fiberwise_of_maps_to' hFT g, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (mod_cast card_filter_rationalPrimeBelow_le_finrank F m) (hg m hm)
theorem sum_comp_rationalPrimeBelow_le_finrank_mul_tsum {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m)
    (hsum : Summable g) (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ 𝔭 ∈ F, g (rationalPrimeBelow 𝔭) ≤ Module.finrank ℚ K * ∑' m : ℕ, g m :=
  (sum_comp_rationalPrimeBelow_le (fun m _ ↦ hg m)
        fun _ ↦ Finset.mem_image_of_mem rationalPrimeBelow).trans
    (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun m _ ↦ hg m) (Nat.cast_nonneg _))
end TauCeti
end

-- TauCeti.MeasureTheory.Function.LocallyIntegrable
section
open MeasureTheory Set TopologicalSpace
namespace MeasureTheory.LocallyIntegrableOn
variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [IsOrderedAddMonoid F]
  {μ : Measure X} {s : Set X} {f g : X → F}
end MeasureTheory.LocallyIntegrableOn
namespace MeasureTheory
end MeasureTheory
namespace MeasureTheory
variable {E F : Type*} [MeasurableSpace E] [AddGroup E] [TopologicalSpace E]
  [ContinuousAdd E] [BorelSpace E]
  [TopologicalSpace F] [ContinuousENorm F] {mu : Measure E} [mu.IsAddRightInvariant]
  {Omega V : Set E} {u : E → F} {h : E}
end MeasureTheory
namespace MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ESeminormedAddMonoid F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Set E} {u : E → F} {R : ℝ}
end MeasureTheory
namespace MeasureTheory
end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
section RelativelyCompactSubdomains
variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [LocallyCompactSpace X] [RegularSpace X] {f : X → ε} {Ω : Opens X}
end RelativelyCompactSubdomains
end MeasureTheory
namespace MeasureTheory.LocallyIntegrableOn
section CompactLocalization
open Filter Topology
variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [AddZeroClass E]
  [ContinuousAdd E] [OpensMeasurableSpace E] [TopologicalSpace F]
  [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {μ : Measure E} {u : E → F} {s K : Set E}
end CompactLocalization
section OrderIntervals
variable {X ε : Type*} [MeasurableSpace X] [TopologicalSpace X] [Preorder X] [CompactIccSpace X]
  [TopologicalSpace ε] [ContinuousENorm ε] [PseudoMetrizableSpace ε] {μ : Measure X} {f : X → ε}
  {a : X}
end OrderIntervals
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
section ExtendByZero
variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [PseudoMetrizableSpace ε]
  {f : X → ε} {s K : Set X}
end ExtendByZero
section RelativeExtension
variable [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {f : X → F} {s t K : Set X}
end RelativeExtension
end MeasureTheory.LocallyIntegrableOn
namespace MeasureTheory.LocallyIntegrable
variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f : X → E}
end MeasureTheory.LocallyIntegrable
namespace MeasureTheory.LocallyIntegrable
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
end MeasureTheory.LocallyIntegrable
namespace MeasureTheory.Lp
variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {s : Set X} [IsLocallyFiniteMeasure (μ.restrict s)] [NormedAddCommGroup E]
  {p : ENNReal}
theorem locallyIntegrableOn (g : Lp E p (μ.restrict s)) (hp : 1 ≤ p) :
    LocallyIntegrableOn g s μ := by
  intro x _
  obtain ⟨U, hU, hgU⟩ := ((Lp.memLp g).locallyIntegrable hp) x
  refine ⟨s ∩ U, inter_mem_nhdsWithin s hU, ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (inter_subset_left (s := s) (t := U))]
  exact Integrable.mono_measure hgU (Measure.restrict_mono inter_subset_right le_rfl)
end MeasureTheory.Lp
section ContinuousOn
variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]
end ContinuousOn
namespace MeasureTheory.LocallyIntegrableOn
variable {X A B : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : Set X} {u : X → A}
  {g : A → B} {C : NNReal}
end MeasureTheory.LocallyIntegrableOn
namespace MeasureTheory.LocallyIntegrableOn
variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {s : Set X} {f : X → 𝕜} {g : X → E}
end MeasureTheory.LocallyIntegrableOn
namespace MeasureTheory.LocallyIntegrableOn
variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [LocallyCompactSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X} {s : Set X}
end MeasureTheory.LocallyIntegrableOn
namespace MeasureTheory.LocallyIntegrableOn
variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [SecondCountableTopologyEither X 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {μ : Measure X} {s : Set X} {f : X → E} {g : X → 𝕜}
end MeasureTheory.LocallyIntegrableOn
namespace MeasureTheory
section CompactlySupportedSmul
variable {E F 𝕜 : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [T2Space E] [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [SecondCountableTopologyEither E 𝕜] {μ : Measure E}
end CompactlySupportedSmul
section RadonNikodym
variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end RadonNikodym
end MeasureTheory
end

-- TauCeti.RingTheory.NormTrace.Prod
section
namespace TauCeti
section Lmul
variable {K : Type*} [CommSemiring K]
variable {A B : Type*} [Semiring A] [Semiring B] [Algebra K A] [Algebra K B]
theorem Algebra.lmul_prod (x : A × B) :
    Algebra.lmul K (A × B) x =
      LinearMap.prodMap (Algebra.lmul K A x.1) (Algebra.lmul K B x.2) :=
  LinearMap.ext fun _ ↦ rfl
end Lmul
section Norm
variable {K : Type*} [CommRing K]
variable {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
@[simp]
theorem Algebra.norm_prod [Module.Free K A] [Module.Finite K A] [Module.Free K B]
    [Module.Finite K B] (x : A × B) :
    Algebra.norm K x = Algebra.norm K x.1 * Algebra.norm K x.2 := by
  rw [Algebra.norm_apply, Algebra.lmul_prod, LinearMap.det_prodMap, Algebra.norm_apply,
    Algebra.norm_apply]
end Norm
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Pow.NNReal
section
open scoped ENNReal NNReal Topology
namespace ENNReal
theorem rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ z = -w := ⟨-z, neg_nonneg.mpr hz, (neg_neg z).symm⟩
  rw [rpow_neg, rpow_neg]
  exact ENNReal.inv_le_inv.mpr (rpow_le_rpow hxy hw)
end ENNReal
namespace NNReal
end NNReal
namespace TauCeti
end TauCeti
end
end


private theorem logDeriv_fun_comp {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f (g x)) (hg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f (g z)) x = logDeriv f (g x) * deriv g x :=
  logDeriv_comp hf hg

-- PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.Hadamard
section
open Complex ComplexConjugate Filter Metric Bornology Topology Asymptotics
open scoped BigOperators

namespace TauCeti.LFunctions

private theorem real_exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hx' : ‖(x : ℂ)‖ ≤ 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have h := Complex.norm_exp_sub_one_le (x := (x : ℂ)) hx'
  have hnorm : ‖Complex.exp (x : ℂ) - 1‖ = Real.exp x - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0))]
  rwa [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h

private theorem real_exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 + 2 * t := by linarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * t)
  have hinv : Real.exp (-2 * t) ≤ (1 + 2 * t)⁻¹ := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    exact inv_anti₀ hpos hexp
  exact hinv.trans ((inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith))

private theorem norm_weierstrassFactorOne_le_exp_rpow {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (w : ℂ) : ‖Complex.weierstrassFactor 1 w‖ ≤ Real.exp (3 * ‖w‖ ^ p) := by
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · refine (Complex.norm_weierstrassFactor_one_le_exp_sq w).trans (Real.exp_le_exp.mpr ?_)
    gcongr
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [show p ≠ 0 by linarith]
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw0) hw hp2
  · refine (Complex.norm_weierstrassFactor_one_le_exp w).trans (Real.exp_le_exp.mpr ?_)
    have hpow : ‖w‖ ≤ ‖w‖ ^ p := by simpa using Real.rpow_le_rpow_of_exponent_le hw.le hp1
    linarith [norm_nonneg w]

private theorem exp_neg_le_norm_weierstrassFactorOne {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    Real.exp (-6 * ‖w‖ ^ 2) ≤ ‖Complex.weierstrassFactor 1 w‖ := by
  have hsub : ‖Complex.weierstrassFactor 1 w - 1‖ ≤ ‖w‖ ^ 2 :=
    Complex.norm_weierstrassFactor_sub_one_le 1 (hw.trans (by norm_num))
  have htri := norm_sub_norm_le (1 : ℂ) (Complex.weierstrassFactor 1 w)
  rw [norm_one, norm_sub_rev] at htri
  calc Real.exp (-6 * ‖w‖ ^ 2)
      = Real.exp (-2 * (3 * ‖w‖ ^ 2)) := by ring_nf
    _ ≤ 1 - 3 * ‖w‖ ^ 2 :=
        real_exp_neg_two_mul_le_one_sub (by positivity) (by nlinarith [norm_nonneg w])
    _ ≤ ‖Complex.weierstrassFactor 1 w‖ := by nlinarith [sq_nonneg ‖w‖]

private theorem norm_pow_sub_one_le (u : ℂ) (m : ℕ) :
    ‖(1 + u) ^ m - 1‖ ≤ Real.exp ((m : ℝ) * ‖u‖) - 1 := by
  simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using
    Finset.norm_prod_one_add_sub_one_le (Finset.range m) (fun _ ↦ u)

private theorem real_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at hlog
  rw [le_div_iff₀ hδ]
  linarith

private theorem analyticOrderAt_ne_top_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt]
  exact hne

private theorem meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (z : ℂ) :
    meromorphicOrderAt f z = (analyticOrderNatAt f z : WithTop ℤ) := by
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, analyticOrderNatAt,
    ← ENat.natCast_toNat (analyticOrderAt_ne_top_of_differentiable hf hne z)]
  simp

private theorem exists_div_pow_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) :
    ∃ f₀ : ℂ → ℂ, Differentiable ℂ f₀ ∧ f₀ 0 ≠ 0 ∧ TauCeti.OrderLE f₀ 1 ∧
      (∀ z : ℂ, f z = z ^ (analyticOrderNatAt f 0) * f₀ z) ∧
      (∀ ρ : ℂ, ρ ≠ 0 → analyticOrderNatAt f₀ ρ = analyticOrderNatAt f ρ) := by
  set m₀ : ℕ := analyticOrderNatAt f 0
  have hpow_an (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m₀) z := by fun_prop
  set q : ℂ → ℂ := f / fun w : ℂ ↦ w ^ m₀
  have hqm : MeromorphicOn q Set.univ :=
    MeromorphicOn.div (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
      (fun z _ ↦ (hpow_an z).meromorphicAt)
  set f₀ : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hf₀_nf : MeromorphicNFOn f₀ Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hord_pow (z : ℂ) :
      meromorphicOrderAt (fun w : ℂ ↦ w ^ m₀) z = if z = 0 then (m₀ : WithTop ℤ) else 0 := by
    by_cases hz : z = 0
    · subst hz
      have heq : (fun w : ℂ ↦ w ^ m₀) = fun x : ℂ ↦ (x - 0) ^ m₀ := by ext w; simp
      rw [heq, if_pos rfl]
      exact meromorphicOrderAt_pow_id_sub_const
    · simp [hz, (hpow_an z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (pow_ne_zero m₀ hz)]
  have hord_f₀ (z : ℂ) :
      meromorphicOrderAt f₀ z = if z = 0 then 0 else (analyticOrderNatAt f z : WithTop ℤ) := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hpow_an z).meromorphicAt,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne z, hord_pow z]
    split_ifs with hz
    · subst hz; simp [m₀]
    · simp
  have hf₀_an (z : ℂ) : AnalyticAt ℂ f₀ z :=
    (hf₀_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [hord_f₀ z]; split_ifs <;> simp)
  have hf₀_diff : Differentiable ℂ f₀ := fun z ↦ (hf₀_an z).differentiableAt
  have hf₀_0 : f₀ 0 ≠ 0 :=
    (hf₀_nf (Set.mem_univ 0)).meromorphicOrderAt_eq_zero_iff.mp (by simp [hord_f₀ 0])
  have hf₀_eq_mul (z : ℂ) : f z = z ^ m₀ * f₀ z := by
    have hne0 : ∀ᶠ w in 𝓝[≠] z, w ≠ 0 := by
      by_cases hz : z = 0
      · subst hz; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)
    have hev : f =ᶠ[𝓝[≠] z] fun w ↦ w ^ m₀ * f₀ w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hne0]
        with w hw hw0
      change f w = w ^ m₀ * toMeromorphicNFOn q Set.univ w
      rw [hw]
      simp only [q, Pi.div_apply, mul_div_cancel₀ _ (pow_ne_zero m₀ hw0)]
    exact (((hf.analyticAt z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((hpow_an z).mul (hf₀_an z)).continuousAt)).mp hev).eq_of_nhds
  have hf₀_bigO : f₀ =O[cobounded ℂ] f := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm 1] with z hz1
    have heq := congrArg norm (hf₀_eq_mul z)
    rw [norm_mul, norm_pow] at heq
    rw [one_mul, heq]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz1)
  have hf₀_ord : ∀ ρ : ℂ, ρ ≠ 0 → analyticOrderNatAt f₀ ρ = analyticOrderNatAt f ρ := by
    intro ρ hρ
    have hm := hord_f₀ ρ
    rw [if_neg hρ, meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf₀_diff
      (fun h ↦ hf₀_0 (by simp [h])) ρ] at hm
    exact_mod_cast WithTop.coe_inj.mp hm
  exact ⟨f₀, hf₀_diff, hf₀_0, hf₀_bigO.orderLE ho, hf₀_eq_mul, hf₀_ord⟩

private theorem divisor_eq_analyticOrderNatAt_univ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ) :
    MeromorphicOn.divisor f Set.univ ρ = (analyticOrderNatAt f ρ : ℤ) :=
  MeromorphicOn.divisor_eq_analyticOrderNatAt (fun z _ ↦ (hf.analyticAt z).meromorphicAt)
    (hf.analyticAt ρ) (Set.mem_univ ρ)

private theorem summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (_hf0 : f 0 ≠ 0) (ho : TauCeti.OrderLE f 1) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p)) := by
  have hind : Summable (Set.indicator (MeromorphicOn.divisor f Set.univ).support
      (fun ρ : ℂ ↦ (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖ρ‖ ^ (-p))) :=
    summable_subtype_iff_indicator.mp (ho.summable_divisor_mul_norm_rpow hf hp)
  refine hind.congr fun ρ ↦ ?_
  by_cases hρ : ρ ∈ (MeromorphicOn.divisor f Set.univ).support
  · simp [Set.indicator_of_mem hρ, divisor_eq_analyticOrderNatAt_univ hf ρ]
  · rw [Set.indicator_of_notMem hρ]
    have h0 : MeromorphicOn.divisor f Set.univ ρ = 0 := Function.notMem_support.mp hρ
    rw [divisor_eq_analyticOrderNatAt_univ hf ρ] at h0
    have hm0 : analyticOrderNatAt f ρ = 0 := by exact_mod_cast h0
    simp [hm0]

private theorem summable_analyticOrderNatAt_mul_norm_rpow {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : ℂ ↦
      if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p)) := by
  obtain ⟨f₀, hf₀, hf₀0, ho₀, _, hord⟩ := exists_div_pow_zero hf hne ho
  refine (summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf₀ hf₀0 ho₀ hp).congr fun ρ ↦ ?_
  by_cases hρ : ρ = 0
  · subst hρ
    have hm0 : analyticOrderNatAt f₀ 0 = 0 := by
      rw [analyticOrderNatAt, (hf₀.analyticAt 0).analyticOrderAt_eq_zero.mpr hf₀0]; simp
    simp [hm0]
  · simp [hρ, hord ρ hρ]

private theorem finite_zeros_in_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ) :
    {ρ : ℂ | analyticOrderNatAt f ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite := by
  have hd : ((fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ)) ''
      {ρ : (MeromorphicOn.divisor f Set.univ).support | ‖(ρ : ℂ)‖ ≤ R}).Finite :=
    Set.Finite.image _ (MeromorphicOn.divisor_norm_sublevel_finite f R)
  refine hd.subset fun ρ ⟨hm, hnorm⟩ ↦ ⟨⟨ρ, ?_⟩, hnorm, rfl⟩
  rw [Function.mem_support, divisor_eq_analyticOrderNatAt_univ hf ρ]
  exact_mod_cast hm

noncomputable def canonicalProductOne (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' ρ : ℂ,
    if ρ = 0 then (1 : ℂ) else (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ)

theorem canonicalProductOne_def (f : ℂ → ℂ) (z : ℂ) :
    canonicalProductOne f z =
      ∏' ρ : ℂ, if ρ = 0 then (1 : ℂ)
        else (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
  (rfl)

@[simp]
theorem canonicalProductOne_zero (f : ℂ → ℂ) : canonicalProductOne f 0 = 1 := by
  simp [canonicalProductOne_def]

@[simp]
theorem canonicalProductOne_const {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    canonicalProductOne (fun _ : ℂ ↦ c) z = 1 := by
  have hm (ρ : ℂ) : analyticOrderNatAt (fun _ : ℂ ↦ c) ρ = 0 := by
    rw [analyticOrderNatAt, analyticAt_const.analyticOrderAt_eq_zero.mpr hc]; simp
  simp [canonicalProductOne_def, hm]

private noncomputable def canonicalFactor (f : ℂ → ℂ) (ρ z : ℂ) : ℂ :=
  if ρ = 0 then (1 : ℂ) else (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ)

private theorem differentiable_canonicalFactor (f : ℂ → ℂ) (ρ : ℂ) :
    Differentiable ℂ (canonicalFactor f ρ) := by
  by_cases hρ : ρ = 0
  · subst hρ
    have heq : canonicalFactor f 0 = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [canonicalFactor]
    rw [heq]; exact differentiable_const 1
  · have heq : canonicalFactor f ρ =
        fun z ↦ (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
      funext fun z ↦ by simp [canonicalFactor, hρ]
    rw [heq]
    exact ((Complex.differentiable_weierstrassFactor 1).comp
      (differentiable_id.div_const ρ)).pow _

private theorem summable_canonicalMajorant {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) (c : ℝ) :
    Summable (fun ρ : ℂ ↦
      if ρ = 0 then (0 : ℝ) else c * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ)) := by
  have hsum2 := summable_analyticOrderNatAt_mul_norm_rpow hf hne ho (by norm_num : (1 : ℝ) < 2)
  refine (hsum2.mul_left c).congr fun ρ ↦ ?_
  by_cases hρ : ρ = 0 <;> simp [hρ, mul_assoc]

private theorem eventually_norm_canonicalFactor_sub_one_le {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (R : ℝ) :
    ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖canonicalFactor f ρ z - 1‖ ≤
        if ρ = 0 then (0 : ℝ)
        else 6 * (max R 0) ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hsum2 := summable_analyticOrderNatAt_mul_norm_rpow hf hne ho (by norm_num : (1 : ℝ) < 2)
  have hsmall : ∀ᶠ ρ : ℂ in cofinite,
      3 * R' ^ 2 *
        (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ)) ≤ 1 := by
    have ht := hsum2.tendsto_cofinite_zero.const_mul (3 * R' ^ 2)
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hsmall, (finite_zeros_in_closedBall hf R').eventually_cofinite_notMem]
    with ρ hρ_small hρ_far z hz
  by_cases hρ0 : ρ = 0
  · simp [canonicalFactor, hρ0]
  by_cases hm0 : analyticOrderNatAt f ρ = 0
  · simp [canonicalFactor, hρ0, hm0]
  have hρR : R' < ‖ρ‖ := by
    by_contra hle; exact hρ_far ⟨hm0, not_lt.mp hle⟩
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hzR' : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
  have hw1 : ‖z / ρ‖ ≤ 1 := by
    rw [norm_div, div_le_one hρpos]; exact hzR'.trans hρR.le
  have hu : ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖ ≤ 3 * R' ^ 2 * ‖ρ‖ ^ (-2 : ℝ) := by
    calc ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖
        ≤ 3 * ‖z / ρ‖ ^ 2 :=
          (Complex.norm_weierstrassFactor_sub_one_le 1 hw1).trans (by nlinarith [sq_nonneg ‖z / ρ‖])
      _ = 3 * ‖z‖ ^ 2 * ‖ρ‖ ^ (-2 : ℝ) := by
          rw [norm_div, div_pow, Real.rpow_neg hρpos.le, Real.rpow_two, div_eq_mul_inv, mul_assoc]
      _ ≤ 3 * R' ^ 2 * ‖ρ‖ ^ (-2 : ℝ) := by gcongr
  have hprod_le : (analyticOrderNatAt f ρ : ℝ) * ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖ ≤
      3 * R' ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (analyticOrderNatAt f ρ))
    linarith
  rw [if_neg hρ0] at hρ_small
  simp only [canonicalFactor, if_neg hρ0]
  have hstep := norm_pow_sub_one_le (Complex.weierstrassFactor 1 (z / ρ) - 1)
    (analyticOrderNatAt f ρ)
  rw [add_sub_cancel] at hstep
  calc ‖Complex.weierstrassFactor 1 (z / ρ) ^ analyticOrderNatAt f ρ - 1‖
      ≤ Real.exp ((analyticOrderNatAt f ρ : ℝ) *
          ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖) - 1 := hstep
    _ ≤ 2 * ((analyticOrderNatAt f ρ : ℝ) * ‖Complex.weierstrassFactor 1 (z / ρ) - 1‖) :=
        real_exp_sub_one_le_two_mul (by positivity) (by linarith)
    _ ≤ 6 * R' ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by linarith

private theorem hasProdLocallyUniformlyOn_family {g : ℂ → ℂ → ℂ} {u : ℂ → ℝ} (R : ℝ)
    (hu : Summable u) (hg_diff : ∀ ρ : ℂ, Differentiable ℂ (g ρ))
    (hbd : ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ closedBall (0 : ℂ) R, ‖g ρ z - 1‖ ≤ u ρ) :
    HasProdLocallyUniformlyOn g (fun z ↦ ∏' ρ : ℂ, g ρ z) (ball (0 : ℂ) R) := by
  have hbd' : ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ ball (0 : ℂ) R, ‖g ρ z - 1‖ ≤ u ρ :=
    hbd.mono fun _ h z hz ↦ h z (ball_subset_closedBall hz)
  have hprod := Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball hu hbd'
    (fun ρ ↦ ((hg_diff ρ).continuous.sub continuous_const).continuousOn)
  have h1 : (fun ρ z ↦ 1 + (g ρ z - 1)) = g := by ext ρ z; ring
  have h2 : (fun z ↦ ∏' ρ : ℂ, (1 + (g ρ z - 1))) = fun z ↦ ∏' ρ : ℂ, g ρ z := by
    funext z; exact tprod_congr fun ρ ↦ by ring
  rwa [h1, h2] at hprod

private theorem differentiable_tprod_family {g : ℂ → ℂ → ℂ}
    (hg_diff : ∀ ρ : ℂ, Differentiable ℂ (g ρ))
    (hloc : ∀ R : ℝ, HasProdLocallyUniformlyOn g (fun z ↦ ∏' ρ : ℂ, g ρ z) (ball (0 : ℂ) R)) :
    Differentiable ℂ (fun z ↦ ∏' ρ : ℂ, g ρ z) := by
  intro z
  have hdo : DifferentiableOn ℂ (fun ζ ↦ ∏' ρ : ℂ, g ρ ζ) (ball (0 : ℂ) (‖z‖ + 1)) := by
    refine (hloc (‖z‖ + 1)).differentiableOn (Eventually.of_forall fun s ↦ ?_) isOpen_ball
    have hfun (ρ : ℂ) : DifferentiableOn ℂ (g ρ) (ball (0 : ℂ) (‖z‖ + 1)) :=
      (hg_diff ρ).differentiableOn
    fun_prop
  exact hdo.differentiableAt (isOpen_ball.mem_nhds (by simp [mem_ball]))

private theorem hasProdLocallyUniformlyOn_canonicalFactor {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (R : ℝ) :
    HasProdLocallyUniformlyOn (canonicalFactor f) (canonicalProductOne f) (ball (0 : ℂ) R) := by
  have h := hasProdLocallyUniformlyOn_family R
    (summable_canonicalMajorant hf hne ho (6 * (max R 0) ^ 2))
    (differentiable_canonicalFactor f) (eventually_norm_canonicalFactor_sub_one_le hf hne ho R)
  have hP : (fun z ↦ ∏' ρ : ℂ, canonicalFactor f ρ z) = canonicalProductOne f := by
    funext z; simp [canonicalProductOne_def, canonicalFactor]
  rwa [hP] at h

private theorem summable_norm_canonicalFactor_sub_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (z : ℂ) :
    Summable (fun ρ : ℂ ↦ ‖canonicalFactor f ρ z - 1‖) := by
  refine (summable_canonicalMajorant hf hne ho (6 * (max ‖z‖ 0) ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_norm_canonicalFactor_sub_one_le hf hne ho ‖z‖] with ρ hρ
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    hρ z (mem_closedBall_zero_iff.mpr le_rfl)

theorem multipliable_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) (z : ℂ) :
    Multipliable (fun ρ : ℂ ↦ if ρ = 0 then (1 : ℂ) else
      (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ)) := by
  simpa only [add_sub_cancel, canonicalFactor] using
    multipliable_one_add_of_summable (summable_norm_canonicalFactor_sub_one hf hne ho z)

theorem differentiable_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) : Differentiable ℂ (canonicalProductOne f) := by
  have hP : (fun z ↦ ∏' ρ : ℂ, canonicalFactor f ρ z) = canonicalProductOne f := by
    funext z; simp [canonicalProductOne_def, canonicalFactor]
  rw [← hP]
  refine differentiable_tprod_family (differentiable_canonicalFactor f) fun R ↦ ?_
  rw [hP]
  exact hasProdLocallyUniformlyOn_canonicalFactor hf hne ho R

private theorem canonicalProductOne_eq_mul_compl {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) (w : ℂ) :
    ∃ P_w : ℂ → ℂ, Differentiable ℂ P_w ∧ P_w w ≠ 0 ∧
      ∀ z : ℂ, canonicalProductOne f z = canonicalFactor f w z * P_w z := by
  classical
  let g : ℂ → ℂ → ℂ := fun ρ z ↦ if ρ = w then 1 else canonicalFactor f ρ z
  have hg_diff (ρ : ℂ) : Differentiable ℂ (g ρ) := by
    by_cases hρ : ρ = w
    · have heq : g ρ = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [g, hρ]
      rw [heq]; exact differentiable_const 1
    · have heq : g ρ = canonicalFactor f ρ := funext fun _ ↦ by simp [g, hρ]
      rw [heq]; exact differentiable_canonicalFactor f ρ
  have hg_bd (R : ℝ) : ∀ᶠ ρ : ℂ in cofinite, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖g ρ z - 1‖ ≤
        if ρ = 0 then (0 : ℝ)
        else 6 * (max R 0) ^ 2 * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
    filter_upwards [eventually_norm_canonicalFactor_sub_one_le hf hne ho R] with ρ hρ z hz
    by_cases hρw : ρ = w
    · simp only [g, if_pos hρw, sub_self, norm_zero]
      split_ifs <;> positivity
    · simpa [g, hρw] using hρ z hz
  have hPw_diff : Differentiable ℂ (fun z ↦ ∏' ρ : ℂ, g ρ z) :=
    differentiable_tprod_family hg_diff fun R ↦
      hasProdLocallyUniformlyOn_family R
        (summable_canonicalMajorant hf hne ho (6 * (max R 0) ^ 2)) hg_diff (hg_bd R)
  have hg_norm_sum (z : ℂ) : Summable (fun ρ : ℂ ↦ ‖g ρ z - 1‖) := by
    have hu := summable_canonicalMajorant hf hne ho (6 * (max ‖z‖ 0) ^ 2)
    refine hu.of_norm_bounded_eventually ?_
    filter_upwards [hg_bd ‖z‖] with ρ hρ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hρ z (mem_closedBall_zero_iff.mpr le_rfl)
  have hPw_ne : ∏' ρ : ℂ, g ρ w ≠ 0 := by
    have hne_all (ρ : ℂ) : 1 + (g ρ w - 1) ≠ 0 := by
      rw [add_sub_cancel]
      by_cases hρw : ρ = w
      · simp [g, hρw]
      · simp only [g, if_neg hρw, canonicalFactor]
        by_cases hρ0 : ρ = 0
        · simp [hρ0]
        · simp only [if_neg hρ0]
          refine pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun hdiv ↦ ?_)
          exact hρw ((div_eq_one_iff_eq hρ0).mp hdiv).symm
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne_all (hg_norm_sum w)
  refine ⟨fun z ↦ ∏' ρ : ℂ, g ρ z, hPw_diff, hPw_ne, fun z ↦ ?_⟩
  have hm_upd : Multipliable (Function.update (fun ρ ↦ canonicalFactor f ρ z) w 1) := by
    have heq : Function.update (fun ρ ↦ canonicalFactor f ρ z) w 1 = fun ρ ↦ 1 + (g ρ z - 1) := by
      funext ρ; by_cases hρw : ρ = w <;> simp [Function.update, g, hρw]
    rw [heq]
    exact multipliable_one_add_of_summable (hg_norm_sum z)
  simpa only [canonicalProductOne_def, canonicalFactor, g] using
    Multipliable.tprod_eq_mul_tprod_ite' w hm_upd

theorem analyticOrderNatAt_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) {ρ : ℂ} (hρ : ρ ≠ 0) :
    analyticOrderNatAt (canonicalProductOne f) ρ = analyticOrderNatAt f ρ := by
  obtain ⟨P_ρ, hP_diff, hP_ne, hfac⟩ := canonicalProductOne_eq_mul_compl hf hne ho ρ
  have heq : canonicalProductOne f = canonicalFactor f ρ * P_ρ := funext hfac
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z / ρ) ρ := by fun_prop
  have hwf_ord : analyticOrderAt (fun z : ℂ ↦ Complex.weierstrassFactor 1 (z / ρ)) ρ = 1 := by
    have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := Complex.weierstrassFactor 1)
      (g := fun z : ℂ ↦ z / ρ) hlin (by rw [deriv_div_const, deriv_id'']; exact one_div_ne_zero hρ)
    rwa [div_self hρ, Complex.analyticOrderAt_weierstrassFactor_one 1] at hcomp
  have hcf_ord : analyticOrderAt (canonicalFactor f ρ) ρ = (analyticOrderNatAt f ρ : ENat) := by
    have hcf_eq : canonicalFactor f ρ =
        (fun z ↦ Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
      funext fun z ↦ by simp [canonicalFactor, hρ]
    rw [hcf_eq, analyticOrderAt_pow (f := fun z ↦ Complex.weierstrassFactor 1 (z / ρ))
      ((Complex.analyticAt_weierstrassFactor 1 _).comp hlin) (analyticOrderNatAt f ρ),
      hwf_ord, nsmul_eq_mul, mul_one]
  have htot : analyticOrderAt (canonicalProductOne f) ρ = (analyticOrderNatAt f ρ : ENat) := by
    rw [heq, analyticOrderAt_mul ((differentiable_canonicalFactor f ρ).analyticAt ρ)
      (hP_diff.analyticAt ρ), hcf_ord, (hP_diff.analyticAt ρ).analyticOrderAt_eq_zero.mpr hP_ne,
      add_zero]
  rw [analyticOrderNatAt, htot, ENat.toNat_natCast]

theorem canonicalProductOne_ne_zero_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) {z : ℂ} (hz : f z ≠ 0) : canonicalProductOne f z ≠ 0 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · obtain ⟨P_z, _, hP_ne, hfac⟩ := canonicalProductOne_eq_mul_compl hf hne ho z
    have hm0 : analyticOrderNatAt f z = 0 := by
      rw [analyticOrderNatAt, (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hz]; simp
    rw [hfac z]
    simpa [canonicalFactor, hz0, hm0] using hP_ne

theorem orderLE_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (ho : TauCeti.OrderLE f 1) : TauCeti.OrderLE (canonicalProductOne f) 1 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  set p : ℝ := (1 + min A' 2) / 2
  have hp1 : 1 < p := by have := lt_min hA' (by norm_num : (1 : ℝ) < 2); dsimp [p]; linarith
  have hp2 : p ≤ 2 := by have := min_le_right A' 2; dsimp [p]; linarith
  have hpA' : p < A' := by have := min_le_left A' 2; dsimp [p]; linarith
  have hsum := summable_analyticOrderNatAt_mul_norm_rpow hf hne ho hp1
  set M : ℝ := ∑' ρ : ℂ, if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p)
  have hbound (z : ℂ) : ‖canonicalProductOne f z‖ ≤ Real.exp ((3 * M) * ‖z‖ ^ p) := by
    have hmult := multipliable_canonicalProductOne hf hne ho z
    have hprod_norm :
        Tendsto (fun s : Finset ℂ ↦ ∏ ρ ∈ s, ‖canonicalFactor f ρ z‖)
          (SummationFilter.unconditional ℂ).filter (𝓝 ‖canonicalProductOne f z‖) := by
      rw [canonicalProductOne_def]
      exact (hmult.hasProd.norm).congr fun s ↦ by simp [canonicalFactor]
    refine le_of_tendsto hprod_norm (Eventually.of_forall fun s ↦ ?_)
    have hterm (ρ : ℂ) : ‖canonicalFactor f ρ z‖ ≤
        Real.exp (3 * ‖z‖ ^ p *
          (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) := by
      by_cases hρ : ρ = 0
      · simp [canonicalFactor, hρ]
      · simp only [canonicalFactor, if_neg hρ, norm_pow]
        have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
        have hdiv_rpow : ‖z / ρ‖ ^ p = ‖z‖ ^ p * ‖ρ‖ ^ (-p) := by
          rw [norm_div, div_eq_mul_inv, Real.mul_rpow (norm_nonneg z) (inv_nonneg.mpr hρpos.le),
            Real.inv_rpow hρpos.le, Real.rpow_neg hρpos.le]
        calc ‖Complex.weierstrassFactor 1 (z / ρ)‖ ^ analyticOrderNatAt f ρ
            ≤ (Real.exp (3 * ‖z / ρ‖ ^ p)) ^ analyticOrderNatAt f ρ :=
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_weierstrassFactorOne_le_exp_rpow hp1.le hp2 (z / ρ)) _
          _ = Real.exp ((analyticOrderNatAt f ρ : ℝ) * (3 * (‖z‖ ^ p * ‖ρ‖ ^ (-p)))) := by
              rw [← Real.exp_nat_mul, hdiv_rpow]
          _ = Real.exp (3 * ‖z‖ ^ p * ((analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) := by ring_nf
    calc ∏ ρ ∈ s, ‖canonicalFactor f ρ z‖
        ≤ ∏ ρ ∈ s, Real.exp (3 * ‖z‖ ^ p *
            (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) :=
          Finset.prod_le_prod (fun ρ _ ↦ norm_nonneg _) (fun ρ _ ↦ hterm ρ)
      _ = Real.exp (3 * ‖z‖ ^ p * ∑ ρ ∈ s,
            (if ρ = 0 then (0 : ℝ) else (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-p))) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp ((3 * M) * ‖z‖ ^ p) := by
          rw [show (3 * M) * ‖z‖ ^ p = 3 * ‖z‖ ^ p * M by ring]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact hsum.sum_le_tsum s fun ρ _ ↦ by split_ifs <;> positivity
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (3 * M) hpA')
  simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using hbound z

private theorem exists_avoiding_radius {a b : ℝ} (hab : a < b) (T : Finset ℝ) :
    ∃ r ∈ Set.Ioo a b, ∀ t ∈ T, (b - a) / (2 * (T.card + 1 : ℝ)) ≤ |r - t| := by
  classical
  set n : ℕ := T.card
  set δ : ℝ := (b - a) / (n + 1 : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have havoid : ∃ j : Fin (n + 1), ∀ t ∈ T,
      ¬ (a + (j : ℝ) * δ < t ∧ t < a + ((j : ℝ) + 1) * δ) := by
    by_contra h
    push Not at h
    let φ : Fin (n + 1) → T := fun j ↦ ⟨(h j).choose, (h j).choose_spec.1⟩
    have hφ_in (j : Fin (n + 1)) :
        a + (j : ℝ) * δ < (φ j : ℝ) ∧ (φ j : ℝ) < a + ((j : ℝ) + 1) * δ :=
      (h j).choose_spec.2
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hjeq
      by_contra hne
      have hval : (φ j₁ : ℝ) = (φ j₂ : ℝ) := congrArg Subtype.val hjeq
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : ((j₁ : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hle hδ.le
        linarith [(hφ_in j₁).2, (hφ_in j₂).1]
      · have hle : ((j₂ : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hle hδ.le
        linarith [(hφ_in j₂).2, (hφ_in j₁).1]
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨j, hj⟩ := havoid
  refine ⟨a + ((j : ℝ) + 1 / 2) * δ, ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)], ?_⟩,
    fun t ht ↦ ?_⟩
  · have hjle : (j : ℝ) + 1 / 2 < (n + 1 : ℝ) := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      linarith
    have hmul : ((j : ℝ) + 1 / 2) * δ < (n + 1 : ℝ) * δ := mul_lt_mul_of_pos_right hjle hδ
    have hprod : (n + 1 : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) (by positivity)
    linarith
  · have hnot := hj t ht
    rw [not_and_or, not_lt, not_lt] at hnot
    have hhalf : (b - a) / (2 * (n + 1 : ℝ)) = δ / 2 := by
      dsimp [δ]; rw [div_div, mul_comm (2 : ℝ)]
    rw [hhalf]
    rcases hnot with hle | hge
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

private theorem norm_outer_canonicalProductOne_ge {f₀ : ℂ → ℂ} {p r : ℝ} (hp2 : p < 2)
    (hrpos : 0 < r) (hm0 : analyticOrderNatAt f₀ 0 = 0)
    (hsum_p : Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)))
    {S_in : Finset ℂ} {z : ℂ} (hz_norm : ‖z‖ = r)
    (hfar : ∀ ρ : ℂ, ρ ∉ S_in → analyticOrderNatAt f₀ ρ ≠ 0 → 4 * r ≤ ‖ρ‖)
    (hmult_out : Multipliable ((fun ρ ↦ canonicalFactor f₀ ρ z) ∘ (↑) : ↑(S_in : Set ℂ)ᶜ → ℂ)) :
    Real.exp (-6 * (∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)) * r ^ p) ≤
      ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖ := by
  have hprod_norm :
      Tendsto (fun t : Finset ↑(S_in : Set ℂ)ᶜ ↦ ∏ ρ ∈ t, ‖canonicalFactor f₀ ρ z‖)
        (SummationFilter.unconditional ↑(S_in : Set ℂ)ᶜ).filter
        (𝓝 ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖) :=
    (hmult_out.hasProd.norm).congr fun t ↦ by simp
  refine ge_of_tendsto hprod_norm (Eventually.of_forall fun t ↦ ?_)
  have hterm (ρ : ↑(S_in : Set ℂ)ᶜ) :
      Real.exp (-6 * r ^ p * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p))) ≤
        ‖canonicalFactor f₀ ρ z‖ := by
    by_cases hm : analyticOrderNatAt f₀ ρ = 0
    · simp [canonicalFactor, hm]
    · have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ hm (h ▸ hm0)
      have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hρfar : 4 * r ≤ ‖(ρ : ℂ)‖ := hfar ρ ρ.2 hm
      have hw14 : ‖z / (ρ : ℂ)‖ ≤ 1 / 4 := by
        rw [norm_div, hz_norm, div_le_div_iff₀ hρpos (by norm_num : (0 : ℝ) < 4)]; linarith
      have hwpos : 0 < ‖z / (ρ : ℂ)‖ := by rw [norm_div, hz_norm]; exact div_pos hrpos hρpos
      have hrpow_le : ‖z / (ρ : ℂ)‖ ^ 2 ≤ ‖z / (ρ : ℂ)‖ ^ p := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hwpos (hw14.trans (by norm_num)) hp2.le
      have hdiv_rpow : ‖z / (ρ : ℂ)‖ ^ p = r ^ p * ‖(ρ : ℂ)‖ ^ (-p) := by
        rw [norm_div, hz_norm, div_eq_mul_inv, Real.mul_rpow hrpos.le (inv_nonneg.mpr hρpos.le),
          Real.inv_rpow hρpos.le, Real.rpow_neg hρpos.le]
      have hwf : Real.exp (-6 * (r ^ p * ‖(ρ : ℂ)‖ ^ (-p))) ≤
          ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ :=
        (Real.exp_le_exp.mpr (by rw [← hdiv_rpow]; linarith)).trans
          (exp_neg_le_norm_weierstrassFactorOne hw14)
      simp only [canonicalFactor, if_neg hρ0, norm_pow]
      calc Real.exp (-6 * r ^ p * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)))
          = (Real.exp (-6 * (r ^ p * ‖(ρ : ℂ)‖ ^ (-p)))) ^ analyticOrderNatAt f₀ ρ := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ ^ analyticOrderNatAt f₀ ρ :=
              pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
  have hsum_le : ∑ ρ ∈ t, (analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p) ≤
      ∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p) := by
    have heq : ∑ ρ ∈ t, (analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p) =
        ∑ ρ ∈ t.map (Function.Embedding.subtype _), (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p) := by
      rw [Finset.sum_map]; rfl
    rw [heq]
    exact hsum_p.sum_le_tsum _ fun ρ _ ↦ by positivity
  calc Real.exp (-6 * (∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)) * r ^ p)
      ≤ Real.exp (-6 * r ^ p * ∑ ρ ∈ t, (analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 6 * r ^ p)
        linarith
    _ = ∏ ρ ∈ t, Real.exp (-6 * r ^ p * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p))) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ ρ ∈ t, ‖canonicalFactor f₀ ρ z‖ :=
        Finset.prod_le_prod (fun ρ _ ↦ Real.exp_nonneg _) (fun ρ _ ↦ hterm ρ)

private theorem norm_weierstrassFactorOne_div_ge {p r c : ℝ} (hp1 : 1 < p) (hrpos : 0 < r)
    (hc : 0 < c) {z ρ : ℂ} (hz : ‖z‖ = r) (hρ0 : ρ ≠ 0) (hρlt : ‖ρ‖ < 4 * r)
    (h1sub : c⁻¹ ≤ ‖1 - z / ρ‖) :
    Real.exp (-(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log c)) ≤
      ‖Complex.weierstrassFactor 1 (z / ρ)‖ := by
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hexp_ge : Real.exp (-(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p))) ≤ Real.exp (z / ρ).re := by
    refine Real.exp_le_exp.mpr ?_
    have hre : -‖z / ρ‖ ≤ (z / ρ).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have hpow1 : 1 ≤ (4 * r / ‖ρ‖) ^ (p - 1) :=
      Real.one_le_rpow ((one_le_div hρpos).mpr hρlt.le) (by linarith)
    have hnorm_le : ‖z / ρ‖ ≤ 4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) := by
      rw [norm_div, hz]
      have hfac : (4 * r / ‖ρ‖) ^ (p - 1) =
          4 ^ (p - 1) * (r ^ (p - 1) * ‖ρ‖ ^ (-(p - 1))) := by
        rw [mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
          div_eq_mul_inv, Real.mul_rpow hrpos.le (inv_nonneg.mpr hρpos.le),
          Real.inv_rpow hρpos.le, Real.rpow_neg hρpos.le]
      have hrp : r * r ^ (p - 1) = r ^ p := by
        rw [mul_comm, ← Real.rpow_add_one hrpos.ne']; ring_nf
      have hρp : ‖ρ‖⁻¹ * ‖ρ‖ ^ (-(p - 1)) = ‖ρ‖ ^ (-p) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hρpos]; ring_nf
      calc r / ‖ρ‖ = (r / ‖ρ‖) * 1 := (mul_one _).symm
        _ ≤ (r / ‖ρ‖) * (4 * r / ‖ρ‖) ^ (p - 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = 4 ^ (p - 1) * (r * r ^ (p - 1)) * (‖ρ‖⁻¹ * ‖ρ‖ ^ (-(p - 1))) := by
            rw [hfac, div_eq_mul_inv]; ring
        _ = 4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) := by rw [hrp, hρp]
    linarith
  rw [Complex.weierstrassFactor_one_left, norm_mul, Complex.norm_exp,
    show -(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log c) =
      -Real.log c + -(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p)) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hc]
  exact mul_le_mul h1sub hexp_ge (Real.exp_nonneg _) (norm_nonneg _)

private theorem exists_circle_lower_bound_canonicalProductOne {f₀ : ℂ → ℂ}
    (hf₀ : Differentiable ℂ f₀) (hf₀0 : f₀ 0 ≠ 0) (ho : TauCeti.OrderLE f₀ 1)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R → ∃ r ∈ Set.Ioo R (2 * R),
      ∀ z ∈ sphere (0 : ℂ) r, Real.exp (-C * r ^ p) ≤ ‖canonicalProductOne f₀ z‖ := by
  classical
  have hne : f₀ ≠ 0 := fun h ↦ hf₀0 (by simp [h])
  have hm0 : analyticOrderNatAt f₀ 0 = 0 := by
    rw [analyticOrderNatAt, (hf₀.analyticAt 0).analyticOrderAt_eq_zero.mpr hf₀0]; simp
  set q : ℝ := (1 + p) / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hsum_q := summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf₀ hf₀0 ho hq1
  have hsum_p := summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf₀ hf₀0 ho hp1
  set M_q : ℝ := ∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q)
  set M_p : ℝ := ∑' ρ : ℂ, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)
  have hMq : 0 ≤ M_q := tsum_nonneg fun ρ ↦ by positivity
  have hMp : 0 ≤ M_p := tsum_nonneg fun ρ ↦ by positivity
  set δ : ℝ := (p - q) / q
  have hδ : 0 < δ := div_pos (sub_pos.mpr hqp) hq0
  set C₂ : ℝ := 16 * (8 ^ q * M_q + 1)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  set C₃ : ℝ := 8 ^ q * M_q * (C₂ ^ δ / δ)
  have hC₃ : 0 ≤ C₃ := by positivity
  set C : ℝ := 6 * M_p + 4 ^ (p - 1) * M_p + C₃ + 1
  refine ⟨C, by positivity, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set S₈ : Finset ℂ := (finite_zeros_in_closedBall hf₀ (8 * R)).toFinset
  have hS₈_mem {ρ : ℂ} : ρ ∈ S₈ ↔ analyticOrderNatAt f₀ ρ ≠ 0 ∧ ‖ρ‖ ≤ 8 * R := by simp [S₈]
  have hS₈_sum : ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ) ≤ 8 ^ q * M_q * R ^ q := by
    have hterm (ρ : ℂ) (hρ : ρ ∈ S₈) : (analyticOrderNatAt f₀ ρ : ℝ) ≤
        (8 * R) ^ q * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q)) := by
      have ⟨hm, hnorm⟩ := hS₈_mem.mp hρ
      have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr (fun h ↦ hm (h ▸ hm0))
      have h1 : 1 ≤ (8 * R) ^ q * ‖ρ‖ ^ (-q) := by
        rw [Real.rpow_neg hρpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hρpos q)]
        exact Real.rpow_le_rpow hρpos.le hnorm hq0.le
      calc (analyticOrderNatAt f₀ ρ : ℝ) = (analyticOrderNatAt f₀ ρ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (analyticOrderNatAt f₀ ρ : ℝ) * ((8 * R) ^ q * ‖ρ‖ ^ (-q)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (8 * R) ^ q * ((analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q)) := by ring
    calc ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ)
        ≤ (8 * R) ^ q * ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-q) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (8 * R) ^ q * M_q :=
          mul_le_mul_of_nonneg_left (hsum_q.sum_le_tsum S₈ fun ρ _ ↦ by positivity) (by positivity)
      _ = 8 ^ q * M_q * R ^ q := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hRpos.le]; ring
  set T : Finset ℝ := S₈.image norm
  have hT_card : (T.card : ℝ) ≤ 8 ^ q * M_q * R ^ q := by
    have hcard_le : (S₈.card : ℝ) ≤ ∑ ρ ∈ S₈, (analyticOrderNatAt f₀ ρ : ℝ) := by
      have h1 : (S₈.card : ℝ) = ∑ _ρ ∈ S₈, (1 : ℝ) := by simp
      rw [h1]
      exact Finset.sum_le_sum fun ρ hρ ↦ by exact_mod_cast Nat.pos_of_ne_zero (hS₈_mem.mp hρ).1
    exact ((Nat.cast_le.mpr Finset.card_image_le).trans hcard_le).trans hS₈_sum
  obtain ⟨r, ⟨hrR, hr2R⟩, hr_avoid⟩ := exists_avoiding_radius (show R < 2 * R by linarith) T
  have hrpos : 0 < r := hRpos.trans hrR
  refine ⟨r, ⟨hrR, hr2R⟩, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
  set S_in : Finset ℂ := S₈.filter fun ρ ↦ ‖ρ‖ < 4 * r
  have hmult_in :
      Multipliable ((fun ρ ↦ canonicalFactor f₀ ρ z) ∘ (↑) : ↥(S_in : Set ℂ) → ℂ) :=
    Multipliable.of_finite
  have hmult_out :
      Multipliable ((fun ρ ↦ canonicalFactor f₀ ρ z) ∘ (↑) : ↥(S_in : Set ℂ)ᶜ → ℂ) := by
    have hsub := (summable_norm_canonicalFactor_sub_one hf₀ hne ho z).subtype (· ∈ (S_in : Set ℂ)ᶜ)
    simpa only [Function.comp_def, add_sub_cancel] using multipliable_one_add_of_summable hsub
  have hsplit : canonicalProductOne f₀ z =
      (∏ ρ ∈ S_in, canonicalFactor f₀ ρ z) *
        (∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z) := by
    have h := Multipliable.tprod_mul_tprod_compl (s := (S_in : Set ℂ)) hmult_in hmult_out
    have hfin : (∏' x : ↥(S_in : Set ℂ), canonicalFactor f₀ x z) =
        ∏ ρ ∈ S_in, canonicalFactor f₀ ρ z :=
      S_in.tprod_subtype' (fun ρ ↦ canonicalFactor f₀ ρ z)
    rw [hfin] at h
    simpa only [canonicalProductOne_def, canonicalFactor] using h.symm
  have hout : Real.exp (-6 * M_p * r ^ p) ≤ ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖ := by
    refine norm_outer_canonicalProductOne_ge hp2 hrpos hm0 hsum_p hz_norm (fun ρ hρ hm ↦ ?_)
      hmult_out
    by_contra hlt
    push Not at hlt
    exact hρ (Finset.mem_filter.mpr ⟨hS₈_mem.mpr ⟨hm, by linarith⟩, hlt⟩)
  have hCR_pos : 0 < C₂ * R ^ q := mul_pos hC₂_pos (Real.rpow_pos_of_pos hRpos q)
  have hCR_ge1 : 1 ≤ C₂ * R ^ q := by
    have hRq : 1 ≤ R ^ q := Real.one_le_rpow hR hq0.le
    have hC₂_ge : 16 ≤ C₂ := by
      have h8 : 0 ≤ (8 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) q
      dsimp [C₂]; nlinarith
    nlinarith
  have hterm_in (ρ : ℂ) (hρ : ρ ∈ S_in) :
      Real.exp (-((analyticOrderNatAt f₀ ρ : ℝ) *
        (4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q)))) ≤
        ‖canonicalFactor f₀ ρ z‖ := by
    have ⟨hρ8, hρlt⟩ := Finset.mem_filter.mp hρ
    have hρ0 : ρ ≠ 0 := fun h ↦ (hS₈_mem.mp hρ8).1 (h ▸ hm0)
    have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
    have hdiff_ge : R / (2 * (T.card + 1 : ℝ)) ≤ ‖z - ρ‖ := by
      have hav := hr_avoid ‖ρ‖ (Finset.mem_image.mpr ⟨ρ, hρ8, rfl⟩)
      rw [show 2 * R - R = R by ring] at hav
      exact hav.trans (by rw [← hz_norm]; exact abs_norm_sub_norm_le z ρ)
    have h1sub : (C₂ * R ^ q)⁻¹ ≤ ‖1 - z / ρ‖ := by
      have heq1 : ‖1 - z / ρ‖ = ‖z - ρ‖ / ‖ρ‖ := by
        rw [show (1 : ℂ) - z / ρ = -(z - ρ) / ρ by field_simp [hρ0]; ring, norm_div, norm_neg]
      rw [heq1]
      have hden : 16 * (T.card + 1 : ℝ) ≤ C₂ * R ^ q := by
        have hRq : 1 ≤ R ^ q := Real.one_le_rpow hR hq0.le
        dsimp [C₂]; nlinarith
      have hden_pos : 0 < 16 * (T.card + 1 : ℝ) := by positivity
      calc (C₂ * R ^ q)⁻¹ ≤ (16 * (T.card + 1 : ℝ))⁻¹ := inv_anti₀ hden_pos hden
        _ ≤ R / (8 * r * (T.card + 1 : ℝ)) := by
            rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
        _ ≤ ‖z - ρ‖ / (4 * r) := by
            rw [show R / (8 * r * (T.card + 1 : ℝ)) = (R / (2 * (T.card + 1 : ℝ))) / (4 * r) by
              rw [div_div]; congr 1; ring]
            exact div_le_div_of_nonneg_right hdiff_ge (by positivity)
        _ ≤ ‖z - ρ‖ / ‖ρ‖ := div_le_div_of_nonneg_left (norm_nonneg _) hρpos hρlt.le
    have hwf := norm_weierstrassFactorOne_div_ge hp1 hrpos hCR_pos hz_norm hρ0 hρlt h1sub
    simp only [canonicalFactor, if_neg hρ0, norm_pow]
    calc Real.exp (-((analyticOrderNatAt f₀ ρ : ℝ) *
            (4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q))))
        = (Real.exp (-(4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q)))) ^
            analyticOrderNatAt f₀ ρ := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ‖Complex.weierstrassFactor 1 (z / ρ)‖ ^ analyticOrderNatAt f₀ ρ :=
            pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
  have hlog_le : Real.log (C₂ * R ^ q) ≤ (C₂ ^ δ / δ) * R ^ (p - q) := by
    have h1 := real_log_le_rpow_div hCR_pos hδ
    have hpow : (C₂ * R ^ q) ^ δ = C₂ ^ δ * R ^ (p - q) := by
      rw [Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hRpos.le q), ← Real.rpow_mul hRpos.le,
        show q * δ = p - q from mul_div_cancel₀ (p - q) hq0.ne']
    rwa [hpow, mul_div_right_comm] at h1
  have hsum_in_m : ∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ) ≤ 8 ^ q * M_q * R ^ q :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans hS₈_sum
  have hprod_log : (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ)) * Real.log (C₂ * R ^ q) ≤
      C₃ * r ^ p := by
    have hRqp : R ^ q * R ^ (p - q) = R ^ p := by rw [← Real.rpow_add hRpos]; ring_nf
    calc (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ)) * Real.log (C₂ * R ^ q)
        ≤ (8 ^ q * M_q * R ^ q) * ((C₂ ^ δ / δ) * R ^ (p - q)) :=
          mul_le_mul hsum_in_m hlog_le (Real.log_nonneg hCR_ge1) (by positivity)
      _ = C₃ * R ^ p := by rw [← hRqp]; dsimp [C₃]; ring
      _ ≤ C₃ * r ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le hrR.le hp0.le) hC₃
  have hin : Real.exp (-(4 ^ (p - 1) * M_p + C₃) * r ^ p) ≤
      ∏ ρ ∈ S_in, ‖canonicalFactor f₀ ρ z‖ := by
    have hsum_in_p : ∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p) ≤ M_p :=
      hsum_p.sum_le_tsum S_in fun ρ _ ↦ by positivity
    calc Real.exp (-(4 ^ (p - 1) * M_p + C₃) * r ^ p)
        ≤ Real.exp (-(4 ^ (p - 1) * r ^ p *
              (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ) * ‖ρ‖ ^ (-p)) +
            (∑ ρ ∈ S_in, (analyticOrderNatAt f₀ ρ : ℝ)) * Real.log (C₂ * R ^ q))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_left hsum_in_p (by positivity : 0 ≤ 4 ^ (p - 1) * r ^ p)
          linarith
      _ = ∏ ρ ∈ S_in, Real.exp (-((analyticOrderNatAt f₀ ρ : ℝ) *
            (4 ^ (p - 1) * r ^ p * ‖ρ‖ ^ (-p) + Real.log (C₂ * R ^ q)))) := by
          rw [← Real.exp_sum]; congr 1
          rw [Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ ≤ ∏ ρ ∈ S_in, ‖canonicalFactor f₀ ρ z‖ :=
          Finset.prod_le_prod (fun ρ _ ↦ Real.exp_nonneg _) hterm_in
  rw [hsplit, norm_mul, norm_prod]
  calc Real.exp (-C * r ^ p)
      ≤ Real.exp (-(4 ^ (p - 1) * M_p + C₃) * r ^ p) * Real.exp (-6 * M_p * r ^ p) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hrpos p
        dsimp [C]; nlinarith
    _ ≤ (∏ ρ ∈ S_in, ‖canonicalFactor f₀ ρ z‖) *
          ‖∏' ρ : ↑(S_in : Set ℂ)ᶜ, canonicalFactor f₀ ρ z‖ :=
        mul_le_mul hin hout (Real.exp_nonneg _) (Finset.prod_nonneg fun ρ _ ↦ norm_nonneg _)

theorem exists_hadamard_factorization_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) :
    ∃ A B : ℂ, ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z := by
  obtain ⟨f₀, hf₀, hf₀0, ho₀, hmul, hord⟩ := exists_div_pow_zero hf hne ho
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf₀0 (by simp [h])
  have hP_eq : canonicalProductOne f₀ = canonicalProductOne f := by
    funext z
    rw [canonicalProductOne_def, canonicalProductOne_def]
    exact tprod_congr fun ρ ↦ by by_cases hρ : ρ = 0 <;> simp [hρ, hord]
  set P : ℂ → ℂ := canonicalProductOne f₀
  have hP_diff : Differentiable ℂ P := differentiable_canonicalProductOne hf₀ hf₀_ne ho₀
  have hP_ne : P ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by have h0 := congrFun h 0; simpa [P] using h0.symm)
  set q : ℂ → ℂ := f₀ / P
  have hqm : MeromorphicOn q Set.univ :=
    MeromorphicOn.div (fun z _ ↦ (hf₀.analyticAt z).meromorphicAt)
      (fun z _ ↦ (hP_diff.analyticAt z).meromorphicAt)
  set g : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hg_nf : MeromorphicNFOn g Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hord_g (z : ℂ) : meromorphicOrderAt g z = 0 := by
    have hord_eq : analyticOrderNatAt P z = analyticOrderNatAt f₀ z := by
      by_cases hz : z = 0
      · subst hz
        have hP0 : analyticOrderNatAt P 0 = 0 := by
          rw [analyticOrderNatAt, (hP_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp [P])]
          simp
        have hf0 : analyticOrderNatAt f₀ 0 = 0 := by
          rw [analyticOrderNatAt, (hf₀.analyticAt 0).analyticOrderAt_eq_zero.mpr hf₀0]; simp
        rw [hP0, hf0]
      · exact analyticOrderNatAt_canonicalProductOne hf₀ hf₀_ne ho₀ hz
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      meromorphicOrderAt_div (hf₀.analyticAt z).meromorphicAt (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf₀ hf₀_ne z,
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hP_diff hP_ne z, hord_eq]
    simp
  have hg_an (z : ℂ) : AnalyticAt ℂ g z :=
    (hg_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hord_g z])
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z).differentiableAt
  have hg_ne (z : ℂ) : g z ≠ 0 :=
    (hg_nf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hord_g z)
  have hf₀_fac (z : ℂ) : f₀ z = g z * P z := by
    have hP_ev : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 :=
      (hP_diff.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦
        analyticOrderAt_ne_top_of_differentiable hP_diff hP_ne z (analyticOrderAt_eq_top.mpr hzero)
    have hev : f₀ =ᶠ[𝓝[≠] z] fun w ↦ g w * P w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hP_ev]
        with w hw hPw
      change f₀ w = toMeromorphicNFOn q Set.univ w * P w
      rw [hw]
      simp only [q, Pi.div_apply, div_mul_cancel₀ _ hPw]
    exact (((hf₀.analyticAt z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((hg_an z).mul (hP_diff.analyticAt z)).continuousAt)).mp hev).eq_of_nhds
  have hg_ord : TauCeti.OrderLE g 1 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    set p : ℝ := (1 + min A' 2) / 2
    have hp1 : 1 < p := by have := lt_min hA' (by norm_num : (1 : ℝ) < 2); dsimp [p]; linarith
    have hp2 : p < 2 := by have := min_le_right A' 2; dsimp [p]; linarith
    have hpA' : p < A' := by have := min_le_left A' 2; dsimp [p]; linarith
    obtain ⟨C, hC, hcircle⟩ := exists_circle_lower_bound_canonicalProductOne hf₀ hf₀0 ho₀ hp1 hp2
    obtain ⟨C₁, hC₁, hb⟩ := (ho₀.isBigO hp1).exists_pos
    obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
    set K : ℝ := (1 + C) * 2 ^ p
    have hg_bound : g =O[cobounded ℂ] fun w : ℂ ↦ Real.exp (K * ‖w‖ ^ p) := by
      refine IsBigO.of_bound C₁ ?_
      filter_upwards [eventually_cobounded_le_norm (max L 1)] with w hw
      have hw1 : 1 ≤ ‖w‖ := (le_max_right L 1).trans hw
      obtain ⟨r, ⟨hwr, hr2w⟩, hPlow⟩ := hcircle ‖w‖ hw1
      have hrpos : 0 < r := (zero_lt_one.trans_le hw1).trans hwr
      have hbound_sphere : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ C₁ * Real.exp (K * ‖w‖ ^ p) := by
        intro z hz
        have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
        have hfz : ‖f₀ z‖ ≤ C₁ * Real.exp (r ^ p) := by
          have h := hL (hz_norm.symm ▸ ((le_max_left L 1).trans hw).trans hwr.le)
          simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hz_norm] using h
        have hPz : Real.exp (-C * r ^ p) ≤ ‖P z‖ := hPlow z hz
        have hPz_pos : 0 < ‖P z‖ := (Real.exp_pos _).trans_le hPz
        have hdiv : ‖g z‖ = ‖f₀ z‖ / ‖P z‖ :=
          (eq_div_iff hPz_pos.ne').mpr (by rw [hf₀_fac z, norm_mul])
        rw [hdiv, div_le_iff₀ hPz_pos]
        have hr2p : r ^ p ≤ 2 ^ p * ‖w‖ ^ p := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg w)]
          exact Real.rpow_le_rpow hrpos.le hr2w.le (by linarith)
        calc ‖f₀ z‖ ≤ C₁ * Real.exp (r ^ p) := hfz
          _ = C₁ * Real.exp ((1 + C) * r ^ p) * Real.exp (-C * r ^ p) := by
                rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ C₁ * Real.exp (K * ‖w‖ ^ p) * ‖P z‖ := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le)
                  hPz (Real.exp_nonneg _) (by positivity)
                dsimp [K]; nlinarith
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r)
        Metric.isBounded_ball ⟨hg_diff.differentiableOn, hg_diff.continuous.continuousOn⟩
        (fun z hz ↦ hbound_sphere z (Metric.frontier_ball_subset_sphere hz))
        (subset_closure (by simpa [mem_ball] using hwr))
      simpa only [Real.norm_eq_abs, Real.abs_exp] using hmax
    exact hg_bound.trans (TauCeti.isBigO_exp_mul_norm_rpow K hpA')
  obtain ⟨A, B, hg_exp⟩ := hg_ord.exists_eq_cexp_affine_of_forall_ne_zero hg_diff hg_ne
  exact ⟨A, B, fun z ↦ by rw [hmul z, hf₀_fac z, hg_exp z, hP_eq, mul_assoc]⟩

theorem summable_logDeriv_hadamard_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹)) := by
  refine Summable.of_norm_bounded_eventually (summable_canonicalMajorant hf hne ho (2 * ‖s‖)) ?_
  filter_upwards [(finite_zeros_in_closedBall hf (2 * ‖s‖)).eventually_cofinite_notMem]
    with ρ hρ_far
  by_cases hρ0 : ρ = 0
  · simp [hρ0]
  by_cases hm0 : analyticOrderNatAt f ρ = 0
  · simp [hρ0, hm0]
  have hρgt : 2 * ‖s‖ < ‖ρ‖ := by
    by_contra hle; exact hρ_far ⟨hm0, not_lt.mp hle⟩
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hsρ_ge : ‖ρ‖ / 2 ≤ ‖s - ρ‖ := by
    have htri := norm_sub_norm_le ρ s; rw [norm_sub_rev] at htri; linarith
  have hsρ_ne : s - ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have halg : (s - ρ)⁻¹ + ρ⁻¹ = s / ((s - ρ) * ρ) := by field_simp [hsρ_ne, hρ0]; ring
  simp only [if_neg hρ0, norm_mul, Complex.norm_natCast, halg, norm_div]
  calc (analyticOrderNatAt f ρ : ℝ) * (‖s‖ / (‖s - ρ‖ * ‖ρ‖))
      ≤ (analyticOrderNatAt f ρ : ℝ) * (‖s‖ / (‖ρ‖ / 2 * ‖ρ‖)) := by gcongr
    _ = 2 * ‖s‖ * (analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hρpos.le, Real.rpow_two]; field_simp [hρpos.ne']

private theorem logDeriv_canonicalProductOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s : ℂ} (hs : f s ≠ 0) :
    logDeriv (canonicalProductOne f) s =
      ∑' ρ : ℂ, if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) := by
  have hm_s : analyticOrderNatAt f s = 0 := by
    rw [analyticOrderNatAt, (hf.analyticAt s).analyticOrderAt_eq_zero.mpr hs]; simp
  have hterm (ρ : ℂ) : logDeriv (canonicalFactor f ρ) s =
      if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) := by
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have heq : canonicalFactor f 0 = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [canonicalFactor]
      simp [heq]
    by_cases hρs : ρ = s
    · subst hρs
      have heq : canonicalFactor f ρ = fun _ ↦ (1 : ℂ) :=
        funext fun _ ↦ by simp [canonicalFactor, hρ0, hm_s]
      simp [heq, hρ0, hm_s]
    · have heq : canonicalFactor f ρ =
          fun z ↦ (Complex.weierstrassFactor 1 (z / ρ)) ^ (analyticOrderNatAt f ρ) :=
        funext fun z ↦ by simp [canonicalFactor, hρ0]
      have hdiff1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.weierstrassFactor 1 (z / ρ)) s :=
        ((Complex.differentiable_weierstrassFactor 1).comp (differentiable_id.div_const ρ)) s
      rw [heq, if_neg hρ0, logDeriv_fun_pow hdiff1,
        logDeriv_fun_comp (f := Complex.weierstrassFactor 1) (g := fun z : ℂ ↦ z / ρ)
          (Complex.differentiable_weierstrassFactor 1 _) (differentiable_id.div_const ρ s),
        Complex.logDeriv_weierstrassFactor 1, pow_one, deriv_div_const, deriv_id'']
      have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρs)
      have h1div : (1 : ℂ) - s / ρ ≠ 0 := fun h0 ↦
        hρs ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h0).symm).symm
      congr 1; field_simp [hρ0, hsρ, h1div]; ring
  have hne_fac (ρ : ℂ) : canonicalFactor f ρ s ≠ 0 := by
    by_cases hρ0 : ρ = 0
    · simp [canonicalFactor, hρ0]
    by_cases hρs : ρ = s
    · subst hρs; simp [canonicalFactor, hρ0, hm_s]
    · simp only [canonicalFactor, if_neg hρ0]
      exact pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun hdiv ↦
        hρs ((div_eq_one_iff_eq hρ0).mp hdiv).symm)
  have hld := logDeriv_tprod_eq_tsum (s := ball (0 : ℂ) (‖s‖ + 1)) isOpen_ball
    (by simp [mem_ball]) hne_fac
    (fun ρ ↦ (differentiable_canonicalFactor f ρ).differentiableOn)
    ((summable_logDeriv_hadamard_orderOne hf hne ho s).congr fun ρ ↦ (hterm ρ).symm)
    ⟨_, hasProdLocallyUniformlyOn_canonicalFactor hf hne ho (‖s‖ + 1)⟩
    (by simpa only [canonicalProductOne_def, canonicalFactor] using
      canonicalProductOne_ne_zero_of_ne_zero hf hne ho hs)
  have hP_eq : (fun z ↦ ∏' ρ : ℂ, canonicalFactor f ρ z) = canonicalProductOne f :=
    funext fun z ↦ by simp [canonicalProductOne_def, canonicalFactor]
  rw [hP_eq] at hld
  exact hld.trans (tsum_congr hterm)

theorem logDeriv_hadamard_orderOne {f : ℂ → ℂ} {A B : ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfac : ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z)
    {s : ℂ} (hs : f s ≠ 0) :
    deriv f s / f s = (analyticOrderNatAt f 0 : ℂ) * s⁻¹ + B +
      ∑' ρ : ℂ, if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) := by
  have hs_pow : s ^ (analyticOrderNatAt f 0) ≠ 0 := fun h0 ↦
    hs (by rw [hfac s, h0, zero_mul, zero_mul])
  have hP_ne : canonicalProductOne f s ≠ 0 := canonicalProductOne_ne_zero_of_ne_zero hf hne ho hs
  have hP_diff : Differentiable ℂ (canonicalProductOne f) :=
    differentiable_canonicalProductOne hf hne ho
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (A + B * z)) :=
    ((differentiable_const A).add ((differentiable_const B).mul differentiable_id)).cexp
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ z ^ (analyticOrderNatAt f 0)) :=
    differentiable_id.pow _
  have hld_exp : logDeriv (fun z : ℂ ↦ Complex.exp (A + B * z)) s = B := by
    have hlin : HasDerivAt (fun z : ℂ ↦ A + B * z) (0 + B * 1) s :=
      (hasDerivAt_const s A).add ((hasDerivAt_id s).const_mul B)
    rw [zero_add, mul_one] at hlin
    rw [logDeriv_apply, hlin.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hld_pow : logDeriv (fun z : ℂ ↦ z ^ (analyticOrderNatAt f 0)) s =
      (analyticOrderNatAt f 0 : ℂ) * s⁻¹ := by
    rw [logDeriv_pow, div_eq_mul_inv]
  have hf_eq : f = fun z ↦
      (z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z)) * canonicalProductOne f z :=
    funext hfac
  conv_lhs =>
    rw [← logDeriv_apply, hf_eq,
      logDeriv_mul (f := fun z ↦ z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z))
        (g := canonicalProductOne f) s (mul_ne_zero hs_pow (Complex.exp_ne_zero _)) hP_ne
        (hpow_diff.mul hexp_diff s) (hP_diff s),
      logDeriv_mul (f := fun z ↦ z ^ (analyticOrderNatAt f 0))
        (g := fun z ↦ Complex.exp (A + B * z)) s hs_pow (Complex.exp_ne_zero _)
        (hpow_diff s) (hexp_diff s)]
  rw [hld_pow, hld_exp, logDeriv_canonicalProductOne hf hne ho hs]

theorem hasSum_logDeriv_hadamard_orderOne {f : ℂ → ℂ} {A B : ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfac : ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z)
    {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹))
      (deriv f s / f s - (analyticOrderNatAt f 0 : ℂ) * s⁻¹ - B) := by
  rw [(summable_logDeriv_hadamard_orderOne hf hne ho s).hasSum_iff]
  linear_combination -(logDeriv_hadamard_orderOne hf hne ho hfac hs)

theorem re_logDeriv_hadamard_orderOne {f : ℂ → ℂ} {A B : ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfac : ∀ z : ℂ,
      f z = z ^ (analyticOrderNatAt f 0) * Complex.exp (A + B * z) * canonicalProductOne f z)
    {s : ℂ} (hs : f s ≠ 0) :
    Summable (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt f ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re) ∧
      (deriv f s / f s).re = (analyticOrderNatAt f 0 : ℝ) * (s⁻¹).re + B.re +
        ∑' ρ : ℂ, if ρ = 0 then (0 : ℝ)
          else (analyticOrderNatAt f ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re := by
  have hhs := (hasSum_logDeriv_hadamard_orderOne hf hne ho hfac hs).map Complex.reCLM
    Complex.reCLM.continuous
  have hfn : (Complex.reCLM ∘ fun ρ : ℂ ↦ if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹)) =
      fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt f ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re :=
    funext fun ρ ↦ by by_cases hρ : ρ = 0 <;> simp [hρ]
  rw [hfn] at hhs
  refine ⟨hhs.summable, ?_⟩
  have hval := hhs.tsum_eq
  simp only [Complex.reCLM_apply, sub_re, mul_re, natCast_re, natCast_im, zero_mul,
    sub_zero] at hval
  linarith

theorem logDeriv_sub_logDeriv_hadamard_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s₁ s₂ : ℂ} (hs₁ : f s₁ ≠ 0) (hs₂ : f s₂ ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹)) ∧
      deriv f s₁ / f s₁ - deriv f s₂ / f s₂ =
        ∑' ρ : ℂ, (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹) := by
  obtain ⟨A, B, hfac⟩ := exists_hadamard_factorization_orderOne hf hne ho
  have hsub := (hasSum_logDeriv_hadamard_orderOne hf hne ho hfac hs₁).sub
    (hasSum_logDeriv_hadamard_orderOne hf hne ho hfac hs₂)
  have hfn : (fun ρ : ℂ ↦
      (if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ + ρ⁻¹)) -
      (if ρ = 0 then (0 : ℂ) else (analyticOrderNatAt f ρ : ℂ) * ((s₂ - ρ)⁻¹ + ρ⁻¹))) =
      fun ρ : ℂ ↦ if ρ = 0 then (0 : ℂ)
        else (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹) := by
    funext ρ
    by_cases hρ : ρ = 0
    · simp [hρ]
    · simp only [if_neg hρ]; ring
  rw [hfn] at hsub
  have hfull : Summable (fun ρ : ℂ ↦
      (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹)) := by
    refine hsub.summable.congr_cofinite ?_
    filter_upwards [(Set.finite_singleton (0 : ℂ)).eventually_cofinite_notMem] with ρ hρ
    simp [show ρ ≠ 0 by simpa using hρ]
  refine ⟨hfull, ?_⟩
  rw [hfull.tsum_eq_add_tsum_ite (0 : ℂ), hsub.tsum_eq]
  simp only [sub_zero]; ring

theorem re_logDeriv_sub_re_logDeriv_hadamard_orderOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s₁ s₂ : ℂ} (hs₁ : f s₁ ≠ 0) (hs₂ : f s₂ ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (((s₁ - ρ)⁻¹).re - ((s₂ - ρ)⁻¹).re)) ∧
      (deriv f s₁ / f s₁).re - (deriv f s₂ / f s₂).re =
        ∑' ρ : ℂ, (analyticOrderNatAt f ρ : ℝ) * (((s₁ - ρ)⁻¹).re - ((s₂ - ρ)⁻¹).re) := by
  obtain ⟨hsum, heq⟩ := logDeriv_sub_logDeriv_hadamard_orderOne hf hne ho hs₁ hs₂
  have hhs := hsum.hasSum.map Complex.reCLM Complex.reCLM.continuous
  have hfn : (Complex.reCLM ∘ fun ρ : ℂ ↦
        (analyticOrderNatAt f ρ : ℂ) * ((s₁ - ρ)⁻¹ - (s₂ - ρ)⁻¹)) =
      fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (((s₁ - ρ)⁻¹).re - ((s₂ - ρ)⁻¹).re) :=
    funext fun ρ ↦ by simp
  rw [hfn] at hhs
  refine ⟨hhs.summable, ?_⟩
  rw [← sub_re, heq, ← Complex.reCLM_apply, ← hhs.tsum_eq]

theorem entireCompletion_dual_eq {d : AnalyticLFunctionData} (hmc : d.HasMeromorphicContinuation)
    (s : ℂ) : d.dual.entireCompletion s = conj (d.entireCompletion (conj s)) := by
  have hpoly (z : ℂ) : d.dual.polarPolynomial.eval z = conj (d.polarPolynomial.eval (conj z)) := by
    rw [AnalyticLFunctionData.polarPolynomial_eval, AnalyticLFunctionData.polarPolynomial_eval,
      map_prod]
    refine Finset.prod_bij (fun p _ ↦ conj p) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
      (fun q hq ↦ ⟨conj q, by simpa using hq, Complex.conj_conj q⟩)
      (fun p _ ↦ by simp [AnalyticLFunctionData.dual_polarOrder_apply])
  have hcont : Continuous (fun z : ℂ ↦ conj (d.entireCompletion (conj z))) :=
    Complex.continuous_conj.comp
      (hmc.differentiable_entireCompletion.continuous.comp Complex.continuous_conj)
  have heq := hmc.dual.entireCompletion_unique hcont fun z hz ↦ by
    have hz' : d.polarOrder (conj z) = 0 := by simpa using hz
    rw [hmc.entireCompletion_eq hz', map_mul, ← hpoly z, AnalyticLFunctionData.dual_completed_apply]
  exact (congrFun heq s).symm

theorem entireCompletion_one_sub {d : AnalyticLFunctionData} (hmc : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.entireCompletion (1 - s) =
      ((-1 : ℂ) ^ (∑ p ∈ d.polarOrder.support, d.polarOrder p) * d.rootNumber) *
        d.dual.entireCompletion s := by
  set deg : ℕ := ∑ p ∈ d.polarOrder.support, d.polarOrder p
  have hord1 (z : ℂ) : d.polarOrder (1 - z) = d.dual.polarOrder z := by
    rw [AnalyticLFunctionData.dual_polarOrder_apply]
    simpa [Complex.conj_conj] using hfe.polarOrder_one_sub_conj (conj z)
  have hpoly (z : ℂ) :
      d.polarPolynomial.eval (1 - z) = (-1 : ℂ) ^ deg * d.dual.polarPolynomial.eval z := by
    rw [AnalyticLFunctionData.polarPolynomial_eval, AnalyticLFunctionData.polarPolynomial_eval]
    have hbij : ∏ p ∈ d.polarOrder.support, (1 - z - p) ^ d.polarOrder p =
        ∏ q ∈ d.dual.polarOrder.support, (-(z - q)) ^ d.dual.polarOrder q := by
      refine Finset.prod_bij (fun p _ ↦ 1 - p) ?_ (fun _ _ _ _ h ↦ sub_right_injective h) ?_ ?_
      · intro p hp
        simp only [Finsupp.mem_support_iff, ← hord1, sub_sub_cancel] at hp ⊢; exact hp
      · intro q hq
        refine ⟨1 - q, ?_, sub_sub_cancel 1 q⟩
        simp only [Finsupp.mem_support_iff, hord1] at hq ⊢; exact hq
      · intro p _
        rw [← hord1, sub_sub_cancel]; congr 1; ring
    have hdeg : ∑ q ∈ d.dual.polarOrder.support, d.dual.polarOrder q = deg :=
      Finset.sum_bij (fun q _ ↦ conj q) (fun q hq ↦ by simpa using hq)
        (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
        (fun p hp ↦ ⟨conj p, by simpa using hp, Complex.conj_conj p⟩)
        (fun q _ ↦ by simp [AnalyticLFunctionData.dual_polarOrder_apply])
    rw [hbij, ← hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ ↦ by rw [← mul_pow, neg_one_mul]
  have hcontL : Continuous (fun z : ℂ ↦ d.entireCompletion (1 - z)) :=
    hmc.differentiable_entireCompletion.continuous.comp (continuous_const.sub continuous_id)
  have hcontR : Continuous (fun z : ℂ ↦ ((-1 : ℂ) ^ deg * d.rootNumber) *
      d.dual.entireCompletion z) :=
    continuous_const.mul hmc.dual.differentiable_entireCompletion.continuous
  have hfin : (d.dual.polarOrder.support : Set ℂ).Finite := d.dual.polarOrder.support.finite_toSet
  have hev : (fun z : ℂ ↦ d.entireCompletion (1 - z)) =ᶠ[𝓝[≠] s]
      fun z : ℂ ↦ ((-1 : ℂ) ^ deg * d.rootNumber) * d.dual.entireCompletion z := by
    filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite (x := s) univ_mem hfin.to_subtype] with z hz
    have hz0 : d.dual.polarOrder z = 0 := by simpa using hz.2
    have h1z0 : d.polarOrder (1 - z) = 0 := (hord1 z).trans hz0
    have hconj0 : d.polarOrder (1 - conj (1 - z)) = 0 := by
      rw [hfe.polarOrder_one_sub_conj, h1z0]
    rw [hmc.entireCompletion_eq h1z0, hmc.dual.entireCompletion_eq hz0, hpoly z,
      hfe.completed_eq (1 - z) h1z0 hconj0, sub_sub_cancel]
    ring
  exact ((hcontL.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hcontR.continuousAt).mp hev).eq_of_nhds

theorem entireCompletion_one_sub_conj {d : AnalyticLFunctionData}
    (hmc : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (s : ℂ) :
    d.entireCompletion (1 - conj s) =
      ((-1 : ℂ) ^ (∑ p ∈ d.polarOrder.support, d.polarOrder p) * d.rootNumber) *
        conj (d.entireCompletion s) := by
  rw [entireCompletion_one_sub hmc hfe (conj s), entireCompletion_dual_eq hmc (conj s),
    Complex.conj_conj]

theorem logDeriv_entireCompletion_one_sub_conj {d : AnalyticLFunctionData}
    (hmc : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (s : ℂ) :
    logDeriv d.entireCompletion (1 - conj s) = -conj (logDeriv d.entireCompletion s) := by
  have hc_ne : (-1 : ℂ) ^ (∑ p ∈ d.polarOrder.support, d.polarOrder p) * d.rootNumber ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber]))
  have h1 (z : ℂ) : logDeriv d.entireCompletion (1 - z) = -logDeriv d.dual.entireCompletion z := by
    have hsub : logDeriv (fun w : ℂ ↦ d.entireCompletion (1 - w)) z =
        -logDeriv d.entireCompletion (1 - z) := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, neg_div]
    rw [← neg_neg (logDeriv d.entireCompletion (1 - z)), ← hsub,
      funext (entireCompletion_one_sub hmc hfe), logDeriv_const_mul z _ hc_ne]
  have h2 : logDeriv d.dual.entireCompletion (conj s) = conj (logDeriv d.entireCompletion s) := by
    have hdual : d.dual.entireCompletion = conj ∘ d.entireCompletion ∘ conj :=
      funext (entireCompletion_dual_eq hmc)
    rw [hdual, logDeriv_apply, logDeriv_apply, deriv_conj_conj]
    simp
  rw [h1 (conj s), h2]

theorem summable_re_inv_of_bdd_re {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (ho : TauCeti.OrderLE f 1) (hre : ∃ M : ℝ, ∀ ρ : ℂ, f ρ = 0 → |ρ.re| ≤ M) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ⁻¹).re) := by
  obtain ⟨M, hM⟩ := hre
  have hsum2 := summable_analyticOrderNatAt_mul_norm_rpow_of_ne_zero hf hf0 ho
    (by norm_num : (1 : ℝ) < 2)
  refine Summable.of_norm_bounded (hsum2.mul_left (max M 0)) fun ρ ↦ ?_
  by_cases hm : analyticOrderNatAt f ρ = 0
  · simp only [hm, Nat.cast_zero, zero_mul, norm_zero]; positivity
  · have hfz : f ρ = 0 := by
      by_contra hne
      exact hm (by rw [analyticOrderNatAt, (hf.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne]; simp)
    have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr (fun h ↦ hf0 (h ▸ hfz))
    have hinv_re : |(ρ⁻¹).re| = |ρ.re| * ‖ρ‖ ^ (-2 : ℝ) := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq, abs_div, abs_of_nonneg (sq_nonneg ‖ρ‖),
        div_eq_mul_inv, Real.rpow_neg hρpos.le, Real.rpow_two]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hinv_re]
    have hMρ : |ρ.re| ≤ max M 0 := (hM ρ hfz).trans (le_max_left M 0)
    calc (analyticOrderNatAt f ρ : ℝ) * (|ρ.re| * ‖ρ‖ ^ (-2 : ℝ))
        ≤ (analyticOrderNatAt f ρ : ℝ) * (max M 0 * ‖ρ‖ ^ (-2 : ℝ)) := by gcongr
      _ = max M 0 * ((analyticOrderNatAt f ρ : ℝ) * ‖ρ‖ ^ (-2 : ℝ)) := by ring

theorem summable_re_inv_entireCompletion {d : AnalyticLFunctionData}
    (hmc : d.HasMeromorphicContinuation) (ho : TauCeti.OrderLE d.entireCompletion 1)
    (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re) :=
  summable_re_inv_of_bdd_re hmc.differentiable_entireCompletion h0 ho
    ⟨1, fun ρ hρ ↦ abs_le.mpr ⟨by linarith [(hstrip ρ hρ).1], (hstrip ρ hρ).2⟩⟩

theorem re_hadamardB_eq_neg_tsum {d : AnalyticLFunctionData} {A B : ℂ}
    (hmc : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (ho : TauCeti.OrderLE d.entireCompletion 1) (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hfac : ∀ z : ℂ, d.entireCompletion z =
      z ^ (analyticOrderNatAt d.entireCompletion 0) * Complex.exp (A + B * z) *
        canonicalProductOne d.entireCompletion z) :
    B.re = - ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
  have hf := hmc.differentiable_entireCompletion
  have hne : d.entireCompletion ≠ 0 := fun h ↦ h0 (by simp [h])
  have hm0 : analyticOrderNatAt d.entireCompletion 0 = 0 := by
    rw [analyticOrderNatAt, (hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]; simp
  have h1_ne : d.entireCompletion 1 ≠ 0 := by
    have hsym := entireCompletion_one_sub_conj hmc hfe 0
    simp only [map_zero, sub_zero] at hsym
    rw [hsym]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber])))
      (by simpa using h0)
  have hld0 := logDeriv_hadamard_orderOne hf hne ho hfac h0
  have hsum0 : (∑' ρ : ℂ, if ρ = 0 then (0 : ℂ)
      else (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((0 - ρ)⁻¹ + ρ⁻¹)) = 0 :=
    (tsum_congr fun ρ ↦ by by_cases hρ : ρ = 0 <;> simp [hρ]).trans tsum_zero
  rw [hm0, Nat.cast_zero, zero_mul, zero_add, hsum0, add_zero] at hld0
  have hfe0 := logDeriv_entireCompletion_one_sub_conj hmc hfe 0
  simp only [map_zero, sub_zero, logDeriv_apply] at hfe0
  rw [hld0] at hfe0
  have hre1_fe : (deriv d.entireCompletion 1 / d.entireCompletion 1).re = -B.re := by
    simpa using congrArg Complex.re hfe0
  obtain ⟨_, hre1_had⟩ := re_logDeriv_hadamard_orderOne hf hne ho hfac h1_ne
  rw [hm0, Nat.cast_zero, zero_mul, zero_add] at hre1_had
  have hsum_inv := summable_re_inv_entireCompletion hmc ho h0 hstrip
  let e : ℂ ≃ ℂ :=
    { toFun := fun ρ ↦ 1 - conj ρ, invFun := fun ρ ↦ 1 - conj ρ,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  have hord_sym (ρ : ℂ) :
      analyticOrderNatAt d.entireCompletion (1 - conj ρ) =
        analyticOrderNatAt d.entireCompletion ρ := by
    have hm := hfe.meromorphicOrderAt_entireCompletion_one_sub_conj hmc ρ
    rw [meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne (1 - conj ρ),
      meromorphicOrderAt_eq_analyticOrderNatAt_of_differentiable hf hne ρ] at hm
    exact_mod_cast WithTop.coe_inj.mp hm
  have hinv_sym (ρ : ℂ) : ((1 - conj ρ)⁻¹).re = ((1 - ρ)⁻¹).re := by
    rw [show (1 - conj ρ)⁻¹ = conj ((1 - ρ)⁻¹) by simp, Complex.conj_re]
  have hsum_one_sub :
      Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹).re) :=
    (hsum_inv.comp_injective e.injective).congr fun ρ ↦ by
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hord_sym ρ, hinv_sym ρ]
  have htsum_one_sub :
      (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹).re) =
        ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
    rw [← e.tsum_eq (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re)]
    exact tsum_congr fun ρ ↦ by simp only [e, Equiv.coe_fn_mk, hord_sym ρ, hinv_sym ρ]
  have hcongr : (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹ + ρ⁻¹).re) =
      fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((1 - ρ)⁻¹).re +
        (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [hm0]
    · simp only [if_neg hρ, add_re, mul_add]
  rw [hcongr, hsum_one_sub.tsum_add hsum_inv, htsum_one_sub] at hre1_had
  linarith

theorem re_logDeriv_entireCompletion_eq_tsum {d : AnalyticLFunctionData}
    (hmc : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (ho : TauCeti.OrderLE d.entireCompletion 1) (h0 : d.entireCompletion 0 ≠ 0)
    (hstrip : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {s : ℂ} (hs : d.entireCompletion s ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) ∧
      (deriv d.entireCompletion s / d.entireCompletion s).re =
        ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have hf := hmc.differentiable_entireCompletion
  have hne : d.entireCompletion ≠ 0 := fun h ↦ h0 (by simp [h])
  have hm0 : analyticOrderNatAt d.entireCompletion 0 = 0 := by
    rw [analyticOrderNatAt, (hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]; simp
  obtain ⟨A, B, hfac⟩ := exists_hadamard_factorization_orderOne hf hne ho
  obtain ⟨hsum_pair, hre_had⟩ := re_logDeriv_hadamard_orderOne hf hne ho hfac hs
  have hB := re_hadamardB_eq_neg_tsum hmc hfe ho h0 hstrip hfac
  have hsum_inv := summable_re_inv_entireCompletion hmc ho h0 hstrip
  have hpair_eq : (fun ρ : ℂ ↦ if ρ = 0 then (0 : ℝ)
        else (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹ + ρ⁻¹).re) =
      fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re +
        (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (ρ⁻¹).re := by
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [hm0]
    · simp only [if_neg hρ, add_re, mul_add]
  rw [hpair_eq] at hsum_pair hre_had
  have hsum_s :
      Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re) := by
    simpa only [add_sub_cancel_right] using hsum_pair.sub hsum_inv
  refine ⟨hsum_s, ?_⟩
  rw [hm0, Nat.cast_zero, zero_mul, zero_add, hsum_s.tsum_add hsum_inv, hB] at hre_had
  linarith

end TauCeti.LFunctions
end

-- PaperLib.NumberTheory.LSeries.Uncompleted
section
open Complex ComplexConjugate Filter Topology

namespace PaperLib.LSeries

open TauCeti.LFunctions

private lemma meromorphicNFAt_conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicNFAt f (conj x)) :
    MeromorphicNFAt (conj ∘ f ∘ conj) x := by
  rw [meromorphicNFAt_iff_analyticAt_or] at hf ⊢
  rcases hf with ha | ⟨hm, ho, hz⟩
  · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr ha)
  · exact Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hm,
      by simpa only [TauCeti.meromorphicOrderAt_conj_conj] using ho,
      by simp [Function.comp_apply, hz]⟩

private lemma toMeromorphicNFOn_univ_conj_conj (f : ℂ → ℂ) (s : ℂ) :
    toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ s =
      conj (toMeromorphicNFOn f Set.univ (conj s)) := by
  by_cases hf : Meromorphic f
  · have hfc : Meromorphic (conj ∘ f ∘ conj) := hf.conj_conj
    have hnf1 : MeromorphicNFOn (toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ) Set.univ :=
      meromorphicNFOn_toMeromorphicNFOn _ _
    have hnf2 : MeromorphicNFOn (conj ∘ toMeromorphicNFOn f Set.univ ∘ conj) Set.univ :=
      fun z _ ↦ meromorphicNFAt_conj_conj
        (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ _))
    have hev1 : toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ =ᶠ[𝓝[≠] s] (conj ∘ f ∘ conj) :=
      hfc.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)
    have hconj : Tendsto conj (𝓝[≠] s) (𝓝[≠] (conj s)) :=
      Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin fun z hz ↦
        (starRingEnd ℂ).injective.ne hz
    have hev2 : (conj ∘ toMeromorphicNFOn f Set.univ ∘ conj) =ᶠ[𝓝[≠] s] (conj ∘ f ∘ conj) := by
      filter_upwards [hconj.eventually
          (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (conj s)))]
        with z hz
      simp [Function.comp_apply, hz]
    exact (((hnf1 (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hnf2 (Set.mem_univ s))).mp (hev1.trans hev2.symm)).eq_of_nhds
  · have hnf : ¬ MeromorphicOn f Set.univ := fun h ↦ hf (meromorphicOn_univ.mp h)
    have hnfc : ¬ MeromorphicOn (conj ∘ f ∘ conj) Set.univ := by
      intro hc
      apply hf
      intro z
      simpa only [Complex.conj_conj] using
        TauCeti.meromorphicAt_conj_conj_iff.mp (meromorphicOn_univ.mp hc (conj z))
    simp [toMeromorphicNFOn_of_not_meromorphicOn hnf, toMeromorphicNFOn_of_not_meromorphicOn hnfc]

private lemma analyticAt_conductor_cpow_neg_div_two (d : AnalyticLFunctionData) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s := by
  have hpos : 0 < (((d.conductor : ℕ) : ℂ).re) := by exact_mod_cast d.conductor.pos
  fun_prop (disch := exact Or.inl hpos)

noncomputable def lFunction (d : AnalyticLFunctionData) : ℂ → ℂ :=
  toMeromorphicNFOn
    (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s) Set.univ

theorem lFunction_def (d : AnalyticLFunctionData) :
    lFunction d =
      toMeromorphicNFOn
        (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s)
        Set.univ :=
  (rfl)

theorem meromorphicNFOn_lFunction (d : AnalyticLFunctionData) :
    MeromorphicNFOn (lFunction d) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ _

theorem meromorphic_lFunction (d : AnalyticLFunctionData) : Meromorphic (lFunction d) :=
  meromorphicOn_univ.mp (meromorphicNFOn_lFunction d).meromorphicOn

theorem meromorphicOn_lFunction (d : AnalyticLFunctionData) {U : Set ℂ} :
    MeromorphicOn (lFunction d) U :=
  (meromorphic_lFunction d).meromorphicOn

theorem EqOffZero.lFunction_eq {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    lFunction d = lFunction e := by
  have hγ : d.invGammaFactor = e.invGammaFactor := by
    funext s
    rw [AnalyticLFunctionData.invGammaFactor_def, AnalyticLFunctionData.invGammaFactor_def,
      h.gammaFactor_eq]
  simp only [lFunction_def, h.conductor_eq, hγ, h.completed_eq]

theorem dual_lFunction (d : AnalyticLFunctionData) (s : ℂ) :
    lFunction d.dual s = conj (lFunction d (conj s)) := by
  let raw : ℂ → ℂ :=
    fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z
  have hraw : (fun z ↦ ((d.dual.conductor : ℕ) : ℂ) ^ (-z / 2) * d.dual.invGammaFactor z *
      d.dual.completed z) = conj ∘ raw ∘ conj := by
    funext z
    have hpow := (TauCeti.ofReal_cpow_conj (Nat.cast_nonneg (d.conductor : ℕ)) (-conj z / 2)).symm
    rw [Complex.ofReal_natCast, map_div₀, map_neg, Complex.conj_conj, map_ofNat] at hpow
    have hγ : d.dual.invGammaFactor z = conj (d.invGammaFactor (conj z)) := by
      simpa only [Complex.star_def] using AnalyticLFunctionData.invGammaFactor_dual d z
    simp only [Function.comp_apply, raw, AnalyticLFunctionData.dual_conductor, hγ,
      AnalyticLFunctionData.dual_completed_apply, map_mul, hpow]
  rw [lFunction_def, lFunction_def, hraw]
  exact toMeromorphicNFOn_univ_conj_conj raw s

section MeromorphicContinuation

variable {d : AnalyticLFunctionData}

private lemma meromorphic_raw_uncompleted (hM : d.HasMeromorphicContinuation) :
    Meromorphic (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
      d.completed s) :=
  fun s ↦ (((analyticAt_conductor_cpow_neg_div_two d s).mul
    (d.analyticAt_invGammaFactor s)).meromorphicAt).mul (hM.meromorphic s)

theorem HasMeromorphicContinuation.lFunction_eventuallyEq (hM : d.HasMeromorphicContinuation)
    (s : ℂ) :
    lFunction d =ᶠ[𝓝[≠] s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z := by
  rw [lFunction_def]
  exact (meromorphic_raw_uncompleted hM).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ s)

theorem HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0) :
    AnalyticAt ℂ (lFunction d) s := by
  have ha : AnalyticAt ℂ
      (fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z) s :=
    ((analyticAt_conductor_cpow_neg_div_two d s).mul (d.analyticAt_invGammaFactor s)).mul
      (hM.analyticAt s hs)
  have heq : lFunction d =ᶠ[𝓝 s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z :=
    ((meromorphicNFOn_lFunction d (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp (HasMeromorphicContinuation.lFunction_eventuallyEq hM s)
  exact ha.congr heq.symm

theorem HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0) :
    lFunction d s =
      ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s := by
  rw [lFunction_def]
  exact TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_raw_uncompleted hM)
    (((analyticAt_conductor_cpow_neg_div_two d s).mul (d.analyticAt_invGammaFactor s)).mul
      (hM.analyticAt s hs))

theorem HasMeromorphicContinuation.completed_eq_mul_lFunction
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) :
    d.completed s = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * lFunction d s := by
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hs]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (s / 2) * ((d.conductor : ℕ) : ℂ) ^ (-s / 2) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    ring_nf
    exact cpow_zero _
  have hγinv : d.gammaFactor s * d.invGammaFactor s = 1 := by
    rw [mul_comm]
    exact d.invGammaFactor_mul_gammaFactor hγ
  calc
    d.completed s = 1 * 1 * d.completed s := by ring
    _ = (((d.conductor : ℕ) : ℂ) ^ (s / 2) * ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) *
          (d.gammaFactor s * d.invGammaFactor s) * d.completed s := by rw [hpow, hγinv]
    _ = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s *
          (((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s) := by ring

theorem HasDirichletAgreement.lFunction_eq_LSeries (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : 1 < s.re) (hp : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) :
    lFunction d s = LSeries d.coeff s := by
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hp, hD.completed_eq s hs]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    ring_nf
    exact cpow_zero _
  have hγinv : d.invGammaFactor s * d.gammaFactor s = 1 := d.invGammaFactor_mul_gammaFactor hγ
  calc
    ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * LSeries d.coeff s) =
      (((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ (s / 2)) *
        (d.invGammaFactor s * d.gammaFactor s) * LSeries d.coeff s := by ring
    _ = LSeries d.coeff s := by rw [hpow, hγinv, one_mul, one_mul]

theorem HasDirichletAgreement.lFunction_eq_meromorphicContinuation
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hp : ∀ s : ℂ, 1 < s.re → d.polarOrder s = 0)
    (hγ : ∀ s : ℂ, 1 < s.re → d.gammaFactor s ≠ 0) :
    lFunction d = TauCeti.meromorphicContinuation 1 (LSeries d.coeff) :=
  (TauCeti.meromorphicContinuation_eq (meromorphicNFOn_lFunction d) fun s hs ↦
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hs (hp s hs) (hγ s hs)).symm

theorem HasMeromorphicContinuation.meromorphicOrderAt_lFunction
    (hM : d.HasMeromorphicContinuation) (s : ℂ) :
    meromorphicOrderAt (lFunction d) s =
      meromorphicOrderAt d.invGammaFactor s + meromorphicOrderAt d.completed s := by
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s :=
    analyticAt_conductor_cpow_neg_div_two d s
  have hc0 : meromorphicOrderAt (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s = 0 :=
    hc.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero)))
  rw [meromorphicOrderAt_congr (HasMeromorphicContinuation.lFunction_eventuallyEq hM s),
    fun_meromorphicOrderAt_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) *
      d.invGammaFactor z) (g := d.completed)
      ((hc.mul (d.analyticAt_invGammaFactor s)).meromorphicAt) (hM.meromorphic s),
    fun_meromorphicOrderAt_mul hc.meromorphicAt (d.analyticAt_invGammaFactor s).meromorphicAt,
    hc0, zero_add]

theorem HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s ≠ 0) :
    meromorphicOrderAt (lFunction d) s =
      (((analyticOrderNatAt d.invGammaFactor s : ℤ) - (d.polarOrder s : ℤ) : ℤ) : WithTop ℤ) := by
  have ha := d.analyticAt_invGammaFactor s
  have hne : analyticOrderAt d.invGammaFactor s ≠ ⊤ := by
    intro htop
    have hm := d.meromorphicOrderAt_invGammaFactor_eq_count s
    rw [ha.meromorphicOrderAt_eq, htop, ENat.map_top] at hm
    exact WithTop.top_ne_coe hm
  rw [HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM, hM.meromorphicOrderAt_eq s hs,
    ha.meromorphicOrderAt_eq, ← ENat.natCast_toNat_eq_self.mpr hne, ENat.map_natCast]
  rfl

theorem HasMeromorphicContinuation.analyticAt_lFunction_iff
    (hM : d.HasMeromorphicContinuation) (s : ℂ) :
    AnalyticAt ℂ (lFunction d) s ↔ d.polarOrder s ≤ analyticOrderNatAt d.invGammaFactor s := by
  by_cases hs : d.polarOrder s = 0
  · simp [hs, HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hs]
  · rw [← (meromorphicNFOn_lFunction d (Set.mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt,
      HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero hM hs]
    exact ⟨fun h ↦ by have : (0 : ℤ) ≤ _ := WithTop.coe_le_coe.mp h; omega,
      fun h ↦ WithTop.coe_le_coe.mpr (by omega)⟩

theorem HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hne : d.completed s ≠ 0) :
    analyticOrderAt (lFunction d) s = analyticOrderAt d.invGammaFactor s := by
  have haL := HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hs
  have hac := hM.analyticAt s hs
  have hord := HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM s
  rw [haL.meromorphicOrderAt_eq, (d.analyticAt_invGammaFactor s).meromorphicOrderAt_eq,
    hac.meromorphicOrderAt_eq, hac.analyticOrderAt_eq_zero.mpr hne] at hord
  simp only [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, add_zero] at hord
  exact ENat.map_natCast_injective hord

theorem HasMeromorphicContinuation.lFunction_eq_zero_iff_of_completed_ne_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hne : d.completed s ≠ 0) :
    lFunction d s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
        (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hs, mul_eq_zero,
    or_iff_left hne, mul_eq_zero,
    or_iff_right (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))),
    d.invGammaFactor_eq_zero_iff_exists]

theorem HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub
    (hF : d.HasFunctionalEquation) (hM : d.HasMeromorphicContinuation) {s : ℂ}
    (hs : d.polarOrder s = 0) (hγ : d.dual.gammaFactor (1 - s) ≠ 0) :
    lFunction d s =
      d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) := by
  have hs' : d.polarOrder (1 - conj s) = 0 := by rw [hF.polarOrder_one_sub_conj, hs]
  have hdual_pole : d.dual.polarOrder (1 - s) = 0 := by
    rw [AnalyticLFunctionData.dual_polarOrder_apply, map_sub, map_one]
    exact hs'
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hs,
    hF.completed_eq s hs hs',
    HasMeromorphicContinuation.completed_eq_mul_lFunction hM.dual hdual_pole hγ,
    AnalyticLFunctionData.dual_conductor]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) =
      ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    congr 1
    ring
  calc
    ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
        (d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) * d.dual.gammaFactor (1 - s) *
          lFunction d.dual (1 - s))) =
      d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ (-s / 2) *
        ((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2)) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) := by ring
    _ = d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
          d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) := by rw [hpow]

end MeromorphicContinuation

end PaperLib.LSeries


end

-- PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
section


open Complex ComplexConjugate Filter Metric Set Topology
open scoped BigOperators Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he

private lemma log_norm_add_three_ge_one (z : ℂ) : (1 : ℝ) ≤ Real.log (‖z‖ + 3) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith [norm_nonneg z]))

private lemma log_abs_add_three_ge_one (t : ℝ) : (1 : ℝ) ≤ Real.log (|t| + 3) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

private lemma log_two_pi_le_three : Real.log (2 * Real.pi) ≤ 3 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith
  rw [← Real.log_exp 3]
  exact Real.log_le_log (by positivity) (by linarith [Real.pi_lt_four])

private lemma abs_re_log_le_of_quarter_le_norm {z : ℂ} (hz : (1 / 4 : ℝ) ≤ ‖z‖) :
    |Real.log ‖z‖| ≤ 3 * Real.log (‖z‖ + 3) := by
  have h1 : (1 : ℝ) ≤ Real.log (‖z‖ + 3) := log_norm_add_three_ge_one z
  have hpos : (0 : ℝ) < ‖z‖ := by linarith
  rw [abs_le]
  constructor
  · have h4 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) hz
    have hlog4 : Real.log 4 ≤ 2 * Real.log 3 := by
      calc Real.log 4 ≤ Real.log ((3 : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 3 := by rw [Real.log_pow]; norm_num
    rw [one_div, Real.log_inv] at h4
    have h3 : Real.log 3 ≤ Real.log (‖z‖ + 3) :=
      Real.log_le_log (by norm_num) (by linarith [norm_nonneg z])
    linarith
  · have hup : Real.log ‖z‖ ≤ Real.log (‖z‖ + 3) := Real.log_le_log hpos (by linarith)
    linarith

private lemma norm_digamma_le_of_quarter_le_re {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 26 * Real.log (‖z‖ + 3) := by
  have hz_norm : (1 / 4 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hz_pos : 0 < ‖z‖ := by linarith
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsect
  have h5 : (1 + 4 : ℝ) / ‖z‖ ≤ 20 := by rw [div_le_iff₀ hz_pos]; linarith
  have hlog : ‖Complex.log z‖ ≤ 3 * Real.log (‖z‖ + 3) + Real.pi / 2 := by
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re, Complex.log_im] at htri
    have harg' : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
    linarith [abs_re_log_le_of_quarter_le_norm hz_norm]
  have hdig : ‖Complex.digamma z‖ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (Complex.digamma z - Complex.log z) (Complex.log z)
  have h1 : (1 : ℝ) ≤ Real.log (‖z‖ + 3) := log_norm_add_three_ge_one z
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  linarith

theorem norm_logDeriv_Gamma_le_of_quarter_le_re :
    ∃ C > (0 : ℝ), ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖deriv Complex.Gamma z / Complex.Gamma z‖ ≤ C * Real.log (‖z‖ + 3) := by
  refine ⟨26, by norm_num, fun z hz ↦ ?_⟩
  have hld : deriv Complex.Gamma z / Complex.Gamma z = Complex.digamma z := by
    rw [Complex.digamma_def, logDeriv_apply]
  rw [hld]
  exact norm_digamma_le_of_quarter_le_re hz

theorem norm_logDeriv_Gamma_le :
    ∃ C > (0 : ℝ), ∀ z : ℂ, 1 / 2 ≤ z.re →
      ‖deriv Complex.Gamma z / Complex.Gamma z‖ ≤ C * Real.log (‖z‖ + 3) := by
  obtain ⟨C, hC, hbound⟩ := norm_logDeriv_Gamma_le_of_quarter_le_re
  exact ⟨C, hC, fun z hz ↦ hbound z (by linarith)⟩

theorem gammaFactor_ne_zero_of_re_pos {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    {s : ℂ} (hs : 0 < s.re) : d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · have hre := congrArg Complex.re hn
    rcases hR μ hμ with rfl | rfl <;>
      · simp only [add_re, zero_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re,
          natCast_im, mul_zero, sub_zero] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hre := congrArg Complex.re hn
    rw [hC ν hν] at hre
    simp only [add_re, zero_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem gammaFactor_ne_zero_of_neg_half_le_re {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) : d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · rcases hR μ hμ with rfl | rfl
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp only [add_zero, Nat.cast_zero, mul_zero, neg_zero] at hn
        exact hs0 hn
      · have hre := congrArg Complex.re hn
        simp only [add_zero, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
          mul_zero, sub_zero] at hre
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        linarith
    · have hre := congrArg Complex.re hn
      simp only [add_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
        mul_zero, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [hC ν hν] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [add_zero, Nat.cast_zero, neg_zero] at hn
      exact hs0 hn
    · have hre := congrArg Complex.re hn
      simp only [add_zero, neg_re, natCast_re] at hre
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith

theorem analyticOrderNatAt_invGammaFactor_zero_le_degree (d : AnalyticLFunctionData) :
    analyticOrderNatAt d.invGammaFactor 0 ≤ d.degree := by
  classical
  have hc := d.analyticOrderAt_invGammaFactor_eq_count 0
  rw [analyticOrderNatAt, hc, ENat.toNat_natCast, d.degree_def]
  have h1 := Multiset.countP_le_card
    (p := fun μ : ℂ ↦ ∃ n : ℕ, (0 : ℂ) + μ = -(2 * (n : ℂ))) (s := d.gammaR)
  have h2 := Multiset.countP_le_card
    (p := fun ν : ℂ ↦ ∃ n : ℕ, (0 : ℂ) + ν = -(n : ℂ)) (s := d.gammaC)
  omega

private lemma differentiableAt_fun_multisetProd {α : Type*} (m : Multiset α) (f : α → ℂ → ℂ)
    (s : ℂ) (hdiff : ∀ a ∈ m, DifferentiableAt ℂ (f a) s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (m.map fun a ↦ f a z).prod) s := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiableAt_const]
  | cons a m ih =>
    have hstep : (fun z : ℂ ↦ ((a ::ₘ m).map fun b ↦ f b z).prod) =
        fun z ↦ f a z * (m.map fun b ↦ f b z).prod := funext fun z ↦ by simp
    rw [hstep]
    exact (hdiff a (Multiset.mem_cons_self a m)).mul
      (ih fun b hb ↦ hdiff b (Multiset.mem_cons_of_mem hb))

private lemma logDeriv_fun_multisetProd {α : Type*} (m : Multiset α) (f : α → ℂ → ℂ) (s : ℂ)
    (hne : ∀ a ∈ m, f a s ≠ 0) (hdiff : ∀ a ∈ m, DifferentiableAt ℂ (f a) s) :
    logDeriv (fun z : ℂ ↦ (m.map fun a ↦ f a z).prod) s =
      (m.map fun a ↦ logDeriv (f a) s).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have hmul : (fun z : ℂ ↦ ((a ::ₘ m).map fun b ↦ f b z).prod) =
        fun z : ℂ ↦ f a z * (m.map fun b ↦ f b z).prod := funext fun z ↦ by simp
    have hm_ne : (m.map fun b ↦ f b s).prod ≠ 0 := by
      intro h0
      obtain ⟨b, hb, hbf⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact hne b (Multiset.mem_cons_of_mem hb) hbf
    have hm_diff := differentiableAt_fun_multisetProd m f s
      fun b hb ↦ hdiff b (Multiset.mem_cons_of_mem hb)
    rw [hmul, logDeriv_mul s (hne a (Multiset.mem_cons_self a m)) hm_ne
      (hdiff a (Multiset.mem_cons_self a m)) hm_diff,
      ih (fun b hb ↦ hne b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hdiff b (Multiset.mem_cons_of_mem hb)),
      Multiset.map_cons, Multiset.sum_cons]

theorem logDeriv_gammaFactor_eq_sum {d : AnalyticLFunctionData} {s : ℂ}
    (hs : d.gammaFactor s ≠ 0) :
    logDeriv d.gammaFactor s =
      (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum +
        (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum := by
  have hR_ne : ∀ μ ∈ d.gammaR, Complex.Gammaℝ (s + μ) ≠ 0 := by
    intro μ hμ h0
    have hmem : (0 : ℂ) ∈ d.gammaR.map fun μ' ↦ Complex.Gammaℝ (s + μ') :=
      h0 ▸ Multiset.mem_map_of_mem (fun μ' ↦ Complex.Gammaℝ (s + μ')) hμ
    exact hs (by rw [d.gammaFactor_def, Multiset.prod_eq_zero hmem, zero_mul])
  have hC_ne : ∀ ν ∈ d.gammaC, Complex.Gammaℂ (s + ν) ≠ 0 := by
    intro ν hν h0
    have hmem : (0 : ℂ) ∈ d.gammaC.map fun ν' ↦ Complex.Gammaℂ (s + ν') :=
      h0 ▸ Multiset.mem_map_of_mem (fun ν' ↦ Complex.Gammaℂ (s + ν')) hν
    exact hs (by rw [d.gammaFactor_def, Multiset.prod_eq_zero hmem, mul_zero])
  have hR_prod_ne : (d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod ≠ 0 := by
    rw [d.gammaFactor_def] at hs; exact left_ne_zero_of_mul hs
  have hC_prod_ne : (d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν)).prod ≠ 0 := by
    rw [d.gammaFactor_def] at hs; exact right_ne_zero_of_mul hs
  have hR_diff_at (μ : ℂ) (hμ : μ ∈ d.gammaR) : DifferentiableAt ℂ Complex.Gammaℝ (s + μ) := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt (s + μ)).inv (inv_ne_zero (hR_ne μ hμ))
    rw [show (fun z ↦ (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ from
      funext fun z ↦ inv_inv _] at h
    exact h.differentiableAt
  have hC_diff_at (ν : ℂ) (hν : ν ∈ d.gammaC) : DifferentiableAt ℂ Complex.Gammaℂ (s + ν) := by
    have h := (Complex.differentiable_Gammaℂ_inv.analyticAt (s + ν)).inv (inv_ne_zero (hC_ne ν hν))
    rw [show (fun z ↦ (Complex.Gammaℂ z)⁻¹)⁻¹ = Complex.Gammaℂ from
      funext fun z ↦ inv_inv _] at h
    exact h.differentiableAt
  have hR_diff : ∀ μ ∈ d.gammaR, DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (z + μ)) s :=
    fun μ hμ ↦ (hR_diff_at μ hμ).comp s (differentiableAt_id.add_const μ)
  have hC_diff : ∀ ν ∈ d.gammaC, DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℂ (z + ν)) s :=
    fun ν hν ↦ (hC_diff_at ν hν).comp s (differentiableAt_id.add_const ν)
  have hR_prod_diff :=
    differentiableAt_fun_multisetProd d.gammaR (fun μ z ↦ Complex.Gammaℝ (z + μ)) s hR_diff
  have hC_prod_diff :=
    differentiableAt_fun_multisetProd d.gammaC (fun ν z ↦ Complex.Gammaℂ (z + ν)) s hC_diff
  have hgf : d.gammaFactor = fun z ↦
      (d.gammaR.map fun μ ↦ Complex.Gammaℝ (z + μ)).prod *
        (d.gammaC.map fun ν ↦ Complex.Gammaℂ (z + ν)).prod := funext d.gammaFactor_def
  rw [hgf, logDeriv_mul s hR_prod_ne hC_prod_ne hR_prod_diff hC_prod_diff,
    logDeriv_fun_multisetProd d.gammaR _ s hR_ne hR_diff,
    logDeriv_fun_multisetProd d.gammaC _ s hC_ne hC_diff]
  congr 1
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun μ hμ ↦ ?_)
    simpa using logDeriv_fun_comp (f := Complex.Gammaℝ) (g := fun z : ℂ ↦ z + μ)
      (hR_diff_at μ hμ) (differentiableAt_id.add_const μ)
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun ν hν ↦ ?_)
    simpa using logDeriv_fun_comp (f := Complex.Gammaℂ) (g := fun z : ℂ ↦ z + ν)
      (hC_diff_at ν hν) (differentiableAt_id.add_const ν)

private lemma norm_multiset_sum_le {m : Multiset ℂ} {B : ℝ}
    (hm : ∀ x ∈ m, ‖x‖ ≤ B) : ‖m.sum‖ ≤ (m.card : ℝ) * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ B + (s.card : ℝ) * B :=
          add_le_add (hm a (Multiset.mem_cons_self a s))
            (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
      _ = (s.card : ℝ) * B + B := add_comm _ _

private lemma norm_logDeriv_Gammaℝ_le_of_re {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 4) :
    ‖logDeriv Complex.Gammaℝ s‖ ≤ 60 * Real.log (|s.im| + 3) := by
  have hnonpole : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.logDeriv_Gammaℝ hnonpole]
  have hdig : ‖Complex.digamma (s / 2)‖ ≤ 26 * Real.log (‖s / 2‖ + 3) :=
    norm_digamma_le_of_quarter_le_re (by simp; linarith)
  have hnorm_half : ‖s / 2‖ + 3 ≤ 2 * (|s.im| + 3) := by
    have htri := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at htri
    rw [norm_div, Complex.norm_two]
    linarith [abs_nonneg s.im]
  have hlog_cmp : Real.log (‖s / 2‖ + 3) ≤ 2 * Real.log (|s.im| + 3) := by
    have hle := Real.log_le_log (by positivity) hnorm_half
    rw [Real.log_mul (by norm_num) (by positivity)] at hle
    have h2 : Real.log 2 ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    linarith
  have hlogpi : |Real.log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have hle : Real.log Real.pi ≤ Real.log (2 * Real.pi) :=
      Real.log_le_log Real.pi_pos (by linarith [Real.pi_pos])
    linarith [log_two_pi_le_three]
  have h1t : (1 : ℝ) ≤ Real.log (|s.im| + 3) := log_abs_add_three_ge_one s.im
  calc ‖Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖
      ≤ ‖Complex.digamma (s / 2) / 2‖ + ‖(Real.log Real.pi : ℂ) / 2‖ := norm_sub_le _ _
    _ = ‖Complex.digamma (s / 2)‖ / 2 + |Real.log Real.pi| / 2 := by
        rw [norm_div, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (26 * (2 * Real.log (|s.im| + 3))) / 2 + 3 / 2 := by linarith
    _ ≤ 60 * Real.log (|s.im| + 3) := by linarith

private lemma norm_logDeriv_Gammaℂ_le_of_re {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 4) :
    ‖logDeriv Complex.Gammaℂ s‖ ≤ 100 * Real.log (|s.im| + 3) := by
  have hnonpole : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.logDeriv_Gammaℂ hnonpole]
  have hdig : ‖Complex.digamma s‖ ≤ 26 * Real.log (‖s‖ + 3) :=
    norm_digamma_le_of_quarter_le_re (by linarith)
  have hnorm_s : ‖s‖ + 3 ≤ 3 * (|s.im| + 3) := by
    have htri := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at htri
    linarith [abs_nonneg s.im]
  have hlog_cmp : Real.log (‖s‖ + 3) ≤ 2 * Real.log (|s.im| + 3) := by
    have hle := Real.log_le_log (by positivity) hnorm_s
    rw [Real.log_mul (by norm_num) (by positivity)] at hle
    have h3 : Real.log 3 ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    linarith
  have hlog2pi : |Real.log (2 * Real.pi)| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    exact log_two_pi_le_three
  have h1t : (1 : ℝ) ≤ Real.log (|s.im| + 3) := log_abs_add_three_ge_one s.im
  calc ‖Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)‖
      ≤ ‖Complex.digamma s‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ := norm_sub_le _ _
    _ = ‖Complex.digamma s‖ + |Real.log (2 * Real.pi)| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 26 * (2 * Real.log (|s.im| + 3)) + 3 := by linarith
    _ ≤ 100 * Real.log (|s.im| + 3) := by linarith

private lemma norm_logDeriv_Gammaℝ_neg_half_add (t : ℝ) :
    ‖logDeriv Complex.Gammaℝ (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 70 * Real.log (|t| + 3) := by
  set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hnonpole : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [hs_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero] at hre
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at hre
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith
  have hnonpole2 : ∀ n : ℕ, s + 2 ≠ -(2 * (n : ℂ)) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [add_re, hs_re, re_ofNat, neg_re, mul_re, im_ofNat, natCast_re, natCast_im,
      mul_zero, sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhalf_nonpole : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm ↦
    hnonpole m (by linear_combination 2 * hm)
  have hrec := Complex.digamma_apply_add_one (s / 2) hhalf_nonpole
  have hadd : s / 2 + 1 = (s + 2) / 2 := by ring
  rw [hadd] at hrec
  have hrel : logDeriv Complex.Gammaℝ s = logDeriv Complex.Gammaℝ (s + 2) - s⁻¹ := by
    rw [Complex.logDeriv_Gammaℝ hnonpole, Complex.logDeriv_Gammaℝ hnonpole2, hrec, inv_div]
    ring
  have hs_inv : ‖s⁻¹‖ ≤ 2 := by
    have hge : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs_re] at this; norm_num at this; exact this
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hs2 := norm_logDeriv_Gammaℝ_le_of_re (s := s + 2)
    (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
  have hs2_im : (s + 2).im = t := by simp [hs_im]
  rw [hs2_im] at hs2
  have h1t : (1 : ℝ) ≤ Real.log (|t| + 3) := log_abs_add_three_ge_one t
  rw [hrel]
  calc ‖logDeriv Complex.Gammaℝ (s + 2) - s⁻¹‖
      ≤ ‖logDeriv Complex.Gammaℝ (s + 2)‖ + ‖s⁻¹‖ := norm_sub_le _ _
    _ ≤ 60 * Real.log (|t| + 3) + 2 := add_le_add hs2 hs_inv
    _ ≤ 70 * Real.log (|t| + 3) := by linarith

private lemma norm_logDeriv_Gammaℂ_neg_half_add (t : ℝ) :
    ‖logDeriv Complex.Gammaℂ (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 110 * Real.log (|t| + 3) := by
  set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hnonpole : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [hs_re, neg_re, natCast_re] at hre
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at hre
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith
  have hnonpole1 : ∀ n : ℕ, s + 1 ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [add_re, hs_re, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrec := Complex.digamma_apply_add_one s hnonpole
  have hrel : logDeriv Complex.Gammaℂ s = logDeriv Complex.Gammaℂ (s + 1) - s⁻¹ := by
    rw [Complex.logDeriv_Gammaℂ hnonpole, Complex.logDeriv_Gammaℂ hnonpole1, hrec]
    ring
  have hs_inv : ‖s⁻¹‖ ≤ 2 := by
    have hge : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs_re] at this; norm_num at this; exact this
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hs1 := norm_logDeriv_Gammaℂ_le_of_re (s := s + 1)
    (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
  have hs1_im : (s + 1).im = t := by simp [hs_im]
  rw [hs1_im] at hs1
  have h1t : (1 : ℝ) ≤ Real.log (|t| + 3) := log_abs_add_three_ge_one t
  rw [hrel]
  calc ‖logDeriv Complex.Gammaℂ (s + 1) - s⁻¹‖
      ≤ ‖logDeriv Complex.Gammaℂ (s + 1)‖ + ‖s⁻¹‖ := norm_sub_le _ _
    _ ≤ 100 * Real.log (|t| + 3) + 2 := add_le_add hs1 hs_inv
    _ ≤ 110 * Real.log (|t| + 3) := by linarith

theorem norm_logDeriv_gammaFactor_le :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData),
      (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) → (∀ ν ∈ d.gammaC, ν = 0) →
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
        ‖logDeriv d.gammaFactor s‖ ≤ C * (d.degree : ℝ) * Real.log (|s.im| + 3)) ∧
      (∀ t : ℝ,
        ‖logDeriv d.gammaFactor (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * (d.degree : ℝ) * Real.log (|t| + 3)) := by
  refine ⟨70, by norm_num, fun d hR hC ↦ ⟨fun s hlo hhi ↦ ?_, fun t ↦ ?_⟩⟩
  · have hne := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
    rw [logDeriv_gammaFactor_eq_sum hne]
    have hlog_nn : 0 ≤ Real.log (|s.im| + 3) := by linarith [log_abs_add_three_ge_one s.im]
    have hsumR : ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ ≤
        (d.gammaR.card : ℝ) * (60 * Real.log (|s.im| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ))
        (B := 60 * Real.log (|s.im| + 3)) fun x hx ↦ by
          obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
          rcases hR μ hμ with rfl | rfl
          · rw [add_zero]; exact norm_logDeriv_Gammaℝ_le_of_re hlo (by linarith)
          · have hb := norm_logDeriv_Gammaℝ_le_of_re (s := s + 1) (by simp; linarith)
              (by simp; linarith)
            simpa only [add_im, one_im, add_zero] using hb
      rwa [Multiset.card_map] at h
    have hsumC : ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ ≤
        (d.gammaC.card : ℝ) * (100 * Real.log (|s.im| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν))
        (B := 100 * Real.log (|s.im| + 3)) fun x hx ↦ by
          obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
          rw [hC ν hν, add_zero]
          exact norm_logDeriv_Gammaℂ_le_of_re hlo (by linarith)
      rwa [Multiset.card_map] at h
    have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
      rw [d.degree_def]; push_cast; ring
    have htri := norm_add_le (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum
      (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum
    rw [hdeg]
    nlinarith [Nat.cast_nonneg (α := ℝ) d.gammaR.card, Nat.cast_nonneg (α := ℝ) d.gammaC.card]
  · set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
    have hs_re : s.re = -1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs0 : s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; rw [hs_re, zero_re] at this; norm_num at this
    have hne := gammaFactor_ne_zero_of_neg_half_le_re hR hC (by linarith) hs0
    rw [logDeriv_gammaFactor_eq_sum hne]
    have hlog_nn : 0 ≤ Real.log (|t| + 3) := by linarith [log_abs_add_three_ge_one t]
    have hsumR : ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ ≤
        (d.gammaR.card : ℝ) * (70 * Real.log (|t| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ))
        (B := 70 * Real.log (|t| + 3)) fun x hx ↦ by
          obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
          rcases hR μ hμ with rfl | rfl
          · rw [add_zero]; exact norm_logDeriv_Gammaℝ_neg_half_add t
          · have hb := norm_logDeriv_Gammaℝ_le_of_re (s := s + 1)
              (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
            have him : (s + 1).im = t := by simp [hs_im]
            rw [him] at hb
            linarith
      rwa [Multiset.card_map] at h
    have hsumC : ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ ≤
        (d.gammaC.card : ℝ) * (110 * Real.log (|t| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν))
        (B := 110 * Real.log (|t| + 3)) fun x hx ↦ by
          obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
          rw [hC ν hν, add_zero]
          exact norm_logDeriv_Gammaℂ_neg_half_add t
      rwa [Multiset.card_map] at h
    have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
      rw [d.degree_def]; push_cast; ring
    have htri := norm_add_le (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum
      (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum
    rw [hdeg]
    nlinarith [Nat.cast_nonneg (α := ℝ) d.gammaR.card, Nat.cast_nonneg (α := ℝ) d.gammaC.card]

theorem logDeriv_entireCompletion_eq_add_logDeriv_lFunction {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hp : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) (hL : lFunction d s ≠ 0) :
    logDeriv d.entireCompletion s =
      (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)) +
        (Real.log (d.conductor : ℕ) : ℂ) / 2 +
        logDeriv d.gammaFactor s + logDeriv (lFunction d) s := by
  have hN0 : ((d.conductor : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.conductor.ne_zero
  have hpow_ne : ((d.conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  have hpoly_ne : d.polarPolynomial.eval s ≠ 0 := by
    rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) s :=
    (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN0)).comp s
      (differentiableAt_id.div_const 2)
  have hγ_diff : DifferentiableAt ℂ d.gammaFactor s :=
    (d.analyticAt_gammaFactor hγ).differentiableAt
  have hL_diff : DifferentiableAt ℂ (lFunction d) s :=
    (HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hp).differentiableAt
  have hpoly_diff : DifferentiableAt ℂ (fun z : ℂ ↦ d.polarPolynomial.eval z) s :=
    (AnalyticOnNhd.eval_polynomial d.polarPolynomial s trivial).differentiableAt
  have hev_p : ∀ᶠ z in 𝓝 s, d.polarOrder z = 0 := by
    have hfin : (d.polarOrder.support : Set ℂ).Finite := d.polarOrder.support.finite_toSet
    have hopen : IsOpen ((d.polarOrder.support : Set ℂ)ᶜ) := hfin.isClosed.isOpen_compl
    have hmem : s ∈ (d.polarOrder.support : Set ℂ)ᶜ := by simp [hp]
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simpa using hz
  have hev_γ : ∀ᶠ z in 𝓝 s, d.gammaFactor z ≠ 0 :=
    (d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ
  have hev : d.entireCompletion =ᶠ[𝓝 s] fun z ↦
      d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) *
        (d.gammaFactor z * lFunction d z)) := by
    filter_upwards [hev_p, hev_γ] with z hzp hzγ
    rw [hM.entireCompletion_eq hzp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
    ring
  have hld_eq : logDeriv d.entireCompletion s =
      logDeriv (fun z ↦ d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) *
        (d.gammaFactor z * lFunction d z))) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hld_pow : logDeriv (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) s =
      (Real.log (d.conductor : ℕ) : ℂ) / 2 := by
    rw [logDeriv_fun_comp (f := fun w : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ w) (g := fun z ↦ z / 2)
      (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN0))
      (differentiableAt_id.div_const 2), logDeriv_const_cpow hN0, deriv_div_const, deriv_id'',
      Complex.natCast_log]
    ring
  have hld_poly : logDeriv (fun z : ℂ ↦ d.polarPolynomial.eval z) s =
      ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p) := by
    have hpeq : (fun z : ℂ ↦ d.polarPolynomial.eval z) =
        fun z ↦ ∏ p ∈ d.polarOrder.support, (z - p) ^ d.polarOrder p :=
      funext d.polarPolynomial_eval
    rw [hpeq, logDeriv_prod (fun p hp' ↦ pow_ne_zero _ (sub_ne_zero.mpr fun hsp ↦ by
        subst hsp; exact Finsupp.mem_support_iff.mp hp' hp))
      (fun p _ ↦ (differentiableAt_id.sub_const p).pow _)]
    refine Finset.sum_congr rfl fun p hp' ↦ ?_
    have hlin_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z - p) s := differentiableAt_id.sub_const p
    have hpow := logDeriv_fun_pow (f := fun z : ℂ ↦ z - p) (x := s) (n := d.polarOrder p) hlin_diff
    have hlin : logDeriv (fun z : ℂ ↦ z - p) s = (s - p)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hpow, hlin, div_eq_mul_inv]
  have h1 := logDeriv_mul (f := fun z ↦ d.polarPolynomial.eval z)
    (g := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2) * (d.gammaFactor z * lFunction d z))
    s hpoly_ne (mul_ne_zero hpow_ne (mul_ne_zero hγ hL)) hpoly_diff
    (hpow_diff.mul (hγ_diff.mul hL_diff))
  have h2 := logDeriv_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2))
    (g := fun z ↦ d.gammaFactor z * lFunction d z)
    s hpow_ne (mul_ne_zero hγ hL) hpow_diff (hγ_diff.mul hL_diff)
  have h3 := logDeriv_mul (f := d.gammaFactor) (g := lFunction d) s hγ hL hγ_diff hL_diff
  rw [hld_eq, h1, h2, h3, hld_poly, hld_pow]
  ring

private lemma im_mul_arg_nonneg (z : ℂ) : 0 ≤ z.im * z.arg := by
  by_cases him : 0 ≤ z.im
  · exact mul_nonneg him (Complex.arg_nonneg_iff.mpr him)
  · push Not at him
    have harg : z.arg < 0 := by
      by_contra h
      push Not at h
      exact (not_le_of_gt him) (Complex.arg_nonneg_iff.mp h)
    exact mul_nonneg_of_nonpos_of_nonpos him.le harg.le

private lemma norm_Gamma_le_exp_mul_log {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  have hz_norm : (1 / 2 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hG0 : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg hz0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖z‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog_upper : Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 + 4 := by
    linarith [(abs_le.mp hst).2]
  have hterm1 : (z.re - 1 / 2) * Real.log ‖z‖ ≤ ‖z‖ * Real.log (2 + ‖z‖) := by
    have hre_le : z.re - 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
    by_cases h1 : 1 ≤ ‖z‖
    · calc (z.re - 1 / 2) * Real.log ‖z‖
          ≤ ‖z‖ * Real.log ‖z‖ := mul_le_mul_of_nonneg_right hre_le (Real.log_nonneg h1)
        _ ≤ ‖z‖ * Real.log (2 + ‖z‖) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (norm_nonneg z)
    · push Not at h1
      have hmul_nonpos : (z.re - 1 / 2) * Real.log ‖z‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) h1.le)
      have hmul_nonneg : 0 ≤ ‖z‖ * Real.log (2 + ‖z‖) :=
        mul_nonneg (norm_nonneg z) (Real.log_nonneg (by linarith [norm_nonneg z]))
      linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖z‖) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg z]))
  have hfinal : Real.log ‖Complex.Gamma z‖ ≤ 13 * (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
    have him := im_mul_arg_nonneg z
    have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 2 := by linarith [log_two_pi_le_three]
    have h2 : Real.log ‖Complex.Gamma z‖ ≤ ‖z‖ * Real.log (2 + ‖z‖) + 6 := by linarith
    have h6 : 6 ≤ 12 * Real.log (2 + ‖z‖) := by linarith
    have h6' : 12 * Real.log (2 + ‖z‖) ≤ 12 * (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
      have : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      nlinarith
    have hnz : ‖z‖ * Real.log (2 + ‖z‖) ≤ (1 + ‖z‖) * Real.log (2 + ‖z‖) := by nlinarith
    linarith
  rw [← Real.exp_log hG0]
  exact Real.exp_le_exp.mpr hfinal

private lemma norm_Gamma_le_pow_of_re_Icc {z : ℂ} (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 3) :
    ‖Complex.Gamma z‖ ≤ Real.exp 6 * (1 + ‖z‖) ^ 3 := by
  have hz_norm : (1 / 2 : ℝ) ≤ ‖z‖ := hlo.trans (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hG0 : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg hz0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖z‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog_upper : Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 + 4 := by
    linarith [(abs_le.mp hst).2]
  have hterm1 : (z.re - 1 / 2) * Real.log ‖z‖ ≤ 3 * Real.log (1 + ‖z‖) := by
    by_cases h1 : 1 ≤ ‖z‖
    · calc (z.re - 1 / 2) * Real.log ‖z‖
          ≤ 3 * Real.log ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg h1)
        _ ≤ 3 * Real.log (1 + ‖z‖) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
    · push Not at h1
      have hmul_nonpos : (z.re - 1 / 2) * Real.log ‖z‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) h1.le)
      have hmul_nonneg : 0 ≤ 3 * Real.log (1 + ‖z‖) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [norm_nonneg z]))
      linarith
  have him := im_mul_arg_nonneg z
  have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 2 := by linarith [log_two_pi_le_three]
  have hbound : Real.log ‖Complex.Gamma z‖ ≤ 6 + 3 * Real.log (1 + ‖z‖) := by linarith
  have hexp := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hG0, Real.exp_add, show 3 * Real.log (1 + ‖z‖) = Real.log ((1 + ‖z‖) ^ 3) by
    rw [Real.log_pow]; ring, Real.exp_log (by positivity)] at hexp
  exact hexp

private lemma norm_Gammaℝ_le_exp_mul_log {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.Gammaℝ z‖ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi : Real.pi ^ (-z / 2).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_exp_mul_log (z := z / 2) (by simp; linarith)
  have hhalf : ‖z / 2‖ ≤ ‖z‖ := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg z]
  have hlog_nn : 0 ≤ Real.log (2 + ‖z / 2‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (z / 2)])
  have hmono : 13 * (1 + ‖z / 2‖) * Real.log (2 + ‖z / 2‖) ≤
      13 * (1 + ‖z‖) * Real.log (2 + ‖z‖) :=
    mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith)) hlog_nn (by positivity)
  calc Real.pi ^ (-z / 2).re * ‖Complex.Gamma (z / 2)‖
      ≤ 1 * Real.exp (13 * (1 + ‖z / 2‖) * Real.log (2 + ‖z / 2‖)) :=
        mul_le_mul hpi hG (norm_nonneg _) zero_le_one
    _ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
        rw [one_mul]; exact Real.exp_le_exp.mpr hmono

private lemma norm_Gammaℂ_le_exp_mul_log {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.Gammaℂ z‖ ≤ 2 * Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two]
  have h2pi_eq : ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h2pi : (2 * Real.pi) ^ (-z).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_exp_mul_log (z := z) (by linarith)
  calc 2 * (2 * Real.pi) ^ (-z).re * ‖Complex.Gamma z‖
      ≤ 2 * 1 * Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by gcongr
    _ = 2 * Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by ring

private lemma norm_Gammaℝ_le_pow_of_re_Icc {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 6) :
    ‖Complex.Gammaℝ z‖ ≤ Real.exp 6 * (1 + ‖z‖) ^ 3 := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi : Real.pi ^ (-z / 2).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_pow_of_re_Icc (z := z / 2) (by simp; linarith) (by simp; linarith)
  have hhalf : ‖z / 2‖ ≤ ‖z‖ := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg z]
  calc Real.pi ^ (-z / 2).re * ‖Complex.Gamma (z / 2)‖
      ≤ 1 * (Real.exp 6 * (1 + ‖z / 2‖) ^ 3) := mul_le_mul hpi hG (norm_nonneg _) zero_le_one
    _ ≤ Real.exp 6 * (1 + ‖z‖) ^ 3 := by rw [one_mul]; gcongr

private lemma norm_Gammaℂ_le_pow_of_re_Icc {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 3) :
    ‖Complex.Gammaℂ z‖ ≤ 2 * Real.exp 6 * (1 + ‖z‖) ^ 3 := by
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two]
  have h2pi_eq : ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h2pi : (2 * Real.pi) ^ (-z).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_pow_of_re_Icc (z := z) (by linarith) hhi
  calc 2 * (2 * Real.pi) ^ (-z).re * ‖Complex.Gamma z‖
      ≤ 2 * 1 * (Real.exp 6 * (1 + ‖z‖) ^ 3) := by gcongr
    _ = 2 * Real.exp 6 * (1 + ‖z‖) ^ 3 := by ring

private lemma norm_multiset_prod_le {m : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ x ∈ m, ‖x‖ ≤ B) : ‖m.prod‖ ≤ B ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hm a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _) hB

private lemma norm_polarPolynomial_eval_le (d : AnalyticLFunctionData) :
    ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ s : ℂ, ‖d.polarPolynomial.eval s‖ ≤ C * (1 + ‖s‖) ^ k := by
  set D : ℝ := ∑ p ∈ d.polarOrder.support, (1 + ‖p‖)
  set k : ℕ := ∑ p ∈ d.polarOrder.support, d.polarOrder p
  refine ⟨max (1 + D) 1 ^ k, by positivity, k, fun s ↦ ?_⟩
  rw [d.polarPolynomial_eval, norm_prod]
  have hterm (p : ℂ) (hp : p ∈ d.polarOrder.support) :
      ‖(s - p) ^ d.polarOrder p‖ ≤ (max (1 + D) 1 * (1 + ‖s‖)) ^ d.polarOrder p := by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have hpD : 1 + ‖p‖ ≤ D :=
      Finset.single_le_sum (fun q _ ↦ add_nonneg zero_le_one (norm_nonneg q)) hp
    have hsp : ‖s - p‖ ≤ ‖s‖ + ‖p‖ := norm_sub_le s p
    have h1D : 1 + ‖p‖ ≤ max (1 + D) 1 := le_trans (by linarith) (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ max (1 + D) 1 := le_max_right _ _
    nlinarith [norm_nonneg s, norm_nonneg p]
  have hprod : ∏ p ∈ d.polarOrder.support, ‖(s - p) ^ d.polarOrder p‖ ≤
      ∏ p ∈ d.polarOrder.support, (max (1 + D) 1 * (1 + ‖s‖)) ^ d.polarOrder p := by
    gcongr with p hp
    exact hterm p hp
  calc ∏ p ∈ d.polarOrder.support, ‖(s - p) ^ d.polarOrder p‖
      ≤ ∏ p ∈ d.polarOrder.support, (max (1 + D) 1 * (1 + ‖s‖)) ^ d.polarOrder p := hprod
    _ = (max (1 + D) 1 * (1 + ‖s‖)) ^ k := by rw [Finset.prod_pow_eq_pow_sum]
    _ = max (1 + D) 1 ^ k * (1 + ‖s‖) ^ k := mul_pow _ _ _

private lemma norm_entireCompletion_le_exp_of_two_le_re {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hpole : ∀ s : ℂ, 2 ≤ s.re → d.polarOrder s = 0)
    (hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M) :
    ∃ A₁ > (0 : ℝ), ∀ s : ℂ, 2 ≤ s.re →
      ‖d.entireCompletion s‖ ≤ Real.exp (A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨M₀, hM₀⟩ := hL_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Cp, hCp, kp, hpoly⟩ := norm_polarPolynomial_eval_le d
  have hN1 : (1 : ℝ) ≤ (d.conductor : ℕ) := Nat.one_le_cast.mpr d.conductor.pos
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := by linarith
  have hlogN_nn : 0 ≤ Real.log (d.conductor : ℕ) := Real.log_nonneg hN1
  set B₀ : ℝ := max (Real.log Cp) 0 + max (Real.log M) 0 + (kp : ℝ) +
    Real.log (d.conductor : ℕ) + (d.gammaC.card : ℝ) * Real.log 2 +
    52 * ((d.gammaR.card : ℝ) + (d.gammaC.card : ℝ)) + 1
  refine ⟨4 * B₀, by positivity, fun s hs ↦ ?_⟩
  have hps := hpole s hs
  rw [hM.entireCompletion_eq hps, hD.completed_eq s (by linarith), norm_mul, norm_mul, norm_mul,
    ← mul_assoc, ← mul_assoc]
  have hL : ‖LSeries d.coeff s‖ ≤ M := (hM₀ s hs).trans (le_max_left _ _)
  have hpowN : ‖((d.conductor : ℕ) : ℂ) ^ (s / 2)‖ ≤
      Real.exp (Real.log (d.conductor : ℕ) * ‖s‖) := by
    rw [show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Real.rpow_def_of_pos hNpos]
    refine Real.exp_le_exp.mpr ?_
    have hsre : (s / 2).re ≤ ‖s‖ := by simp; linarith [Complex.re_le_norm s]
    exact mul_le_mul_of_nonneg_left hsre hlogN_nn
  have hγR : ‖(d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod‖ ≤
      Real.exp ((d.gammaR.card : ℝ) * (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) := by
    have hfac : ∀ x ∈ d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ),
        ‖x‖ ≤ Real.exp (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
      have hre : 1 ≤ (s + μ).re := by rcases hR μ hμ with rfl | rfl <;> simp <;> linarith
      have hnorm : ‖s + μ‖ ≤ ‖s‖ + 1 := by
        rcases hR μ hμ with rfl | rfl
        · simp
        · exact (norm_add_le s 1).trans (by simp)
      have h1 : 1 + ‖s + μ‖ ≤ 2 * (1 + ‖s‖) := by linarith [norm_nonneg s]
      have h2 : Real.log (2 + ‖s + μ‖) ≤ 2 * Real.log (2 + ‖s‖) := by
        have hle : 2 + ‖s + μ‖ ≤ 2 * (2 + ‖s‖) := by linarith [norm_nonneg s]
        have hlg := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (by positivity)] at hlg
        have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
          Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
        linarith
      refine (norm_Gammaℝ_le_exp_mul_log hre).trans (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ Real.log (2 + ‖s + μ‖) :=
        Real.log_nonneg (by linarith [norm_nonneg (s + μ)])
      calc 13 * (1 + ‖s + μ‖) * Real.log (2 + ‖s + μ‖)
          ≤ 13 * (2 * (1 + ‖s‖)) * (2 * Real.log (2 + ‖s‖)) :=
            mul_le_mul (by linarith) h2 hnn (by positivity)
        _ = 52 * (1 + ‖s‖) * Real.log (2 + ‖s‖) := by ring
    have hp := norm_multiset_prod_le (Real.exp_nonneg _) hfac
    rw [Multiset.card_map, ← Real.exp_nat_mul] at hp
    exact hp
  have hγC : ‖(d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν)).prod‖ ≤
      Real.exp ((d.gammaC.card : ℝ) * (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) := by
    have hfac : ∀ x ∈ d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν),
        ‖x‖ ≤ Real.exp (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
      intro x hx
      obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
      rw [hC ν hν, add_zero, Real.exp_add, Real.exp_log (by norm_num)]
      exact norm_Gammaℂ_le_exp_mul_log (by linarith)
    have hp := norm_multiset_prod_le (Real.exp_nonneg _) hfac
    rw [Multiset.card_map, ← Real.exp_nat_mul] at hp
    exact hp
  have hγ_norm : ‖d.gammaFactor s‖ ≤
      Real.exp (((d.gammaR.card : ℝ) * (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) +
        ((d.gammaC.card : ℝ) * (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖)))) := by
    rw [d.gammaFactor_def, norm_mul, Real.exp_add]
    exact mul_le_mul hγR hγC (norm_nonneg _) (Real.exp_nonneg _)
  have hpoly_exp : ‖d.polarPolynomial.eval s‖ ≤
      Real.exp (Real.log Cp + (kp : ℝ) * Real.log (2 + ‖s‖)) := by
    calc ‖d.polarPolynomial.eval s‖ ≤ Cp * (1 + ‖s‖) ^ kp := hpoly s
      _ ≤ Cp * (2 + ‖s‖) ^ kp := by gcongr; linarith
      _ = Real.exp (Real.log Cp + (kp : ℝ) * Real.log (2 + ‖s‖)) := by
          rw [Real.exp_add, Real.exp_log hCp, ← Real.log_pow, Real.exp_log (by positivity)]
  have hM_exp : M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
  have hprod_le : ‖d.polarPolynomial.eval s‖ * ‖((d.conductor : ℕ) : ℂ) ^ (s / 2)‖ *
      ‖d.gammaFactor s‖ * ‖LSeries d.coeff s‖ ≤
      Real.exp ((Real.log Cp + (kp : ℝ) * Real.log (2 + ‖s‖)) +
        Real.log (d.conductor : ℕ) * ‖s‖ +
        ((d.gammaR.card : ℝ) * (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖)) +
          (d.gammaC.card : ℝ) * (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) +
        Real.log M) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, ← hM_exp]
    exact mul_le_mul (mul_le_mul (mul_le_mul hpoly_exp hpowN (norm_nonneg _) (Real.exp_nonneg _))
      hγ_norm (norm_nonneg _) (by positivity)) hL (norm_nonneg _) (by positivity)
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖s‖) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg s]))
  have h1ns : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU : (1 / 2 : ℝ) ≤ U := by dsimp only [U]; nlinarith
  have hU1 : Real.log (2 + ‖s‖) ≤ U := by dsimp only [U]; nlinarith
  have hU2 : ‖s‖ ≤ 2 * U := by dsimp only [U]; nlinarith [norm_nonneg s]
  have hCp_le : Real.log Cp ≤ max (Real.log Cp) 0 := le_max_left _ _
  have hM_le : Real.log M ≤ max (Real.log M) 0 := le_max_left _ _
  have hC1 : Real.log Cp + Real.log M + (d.gammaC.card : ℝ) * Real.log 2 ≤
      2 * (max (Real.log Cp) 0 + max (Real.log M) 0 + (d.gammaC.card : ℝ) * Real.log 2) * U := by
    have hnn : 0 ≤ max (Real.log Cp) 0 + max (Real.log M) 0 +
        (d.gammaC.card : ℝ) * Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    nlinarith
  have hC2 : (kp : ℝ) * Real.log (2 + ‖s‖) ≤ (kp : ℝ) * U :=
    mul_le_mul_of_nonneg_left hU1 (Nat.cast_nonneg _)
  have hC3 : Real.log (d.conductor : ℕ) * ‖s‖ ≤ 2 * Real.log (d.conductor : ℕ) * U := by nlinarith
  have hC4 : (d.gammaR.card : ℝ) * (52 * U) + (d.gammaC.card : ℝ) * (13 * U) ≤
      52 * ((d.gammaR.card : ℝ) + (d.gammaC.card : ℝ)) * U := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d.gammaC.card]
  have hB₀_nn : 0 ≤ max (Real.log Cp) 0 + max (Real.log M) 0 + (kp : ℝ) +
      Real.log (d.conductor : ℕ) + (d.gammaC.card : ℝ) * Real.log 2 +
      52 * ((d.gammaR.card : ℝ) + (d.gammaC.card : ℝ)) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  have hrhs : 4 * B₀ * (1 + ‖s‖) * Real.log (2 + ‖s‖) = 4 * B₀ * U := by dsimp only [U]; ring
  rw [hrhs]
  dsimp only [B₀]
  nlinarith

private lemma norm_entireCompletion_le_pow_of_strip {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hFE : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder)
    (hpole : ∀ s : ℂ, 2 ≤ s.re → d.polarOrder s = 0)
    (hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M) :
    ∃ C₃ > (0 : ℝ), ∃ Kpow : ℕ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖d.entireCompletion s‖ ≤ C₃ * (5 + ‖s‖) ^ Kpow := by
  obtain ⟨M₀, hM₀⟩ := hL_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Cp, hCp, kp, hpoly⟩ := norm_polarPolynomial_eval_le d
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
  set Kpow : ℕ := kp + 3 * (d.gammaR.card + d.gammaC.card)
  have hedge2 : ∃ C₂ > (0 : ℝ), ∀ w : ℂ, w.re = 2 →
      ‖d.entireCompletion w‖ ≤ C₂ * (1 + ‖w‖) ^ Kpow := by
    set Cγ : ℝ := (Real.exp 6 * 2 ^ 3) ^ d.gammaR.card * (2 * Real.exp 6) ^ d.gammaC.card
    refine ⟨Cp * (d.conductor : ℕ) * Cγ * M, by positivity, fun w hw ↦ ?_⟩
    have hps := hpole w (by linarith)
    rw [hM.entireCompletion_eq hps, hD.completed_eq w (by linarith), norm_mul, norm_mul, norm_mul,
      ← mul_assoc, ← mul_assoc]
    have hpowN : ‖((d.conductor : ℕ) : ℂ) ^ (w / 2)‖ = (d.conductor : ℕ) := by
      rw [show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      simp [hw]
    have hγR : ‖(d.gammaR.map fun μ ↦ Complex.Gammaℝ (w + μ)).prod‖ ≤
        (Real.exp 6 * 2 ^ 3) ^ d.gammaR.card * (1 + ‖w‖) ^ (3 * d.gammaR.card) := by
      have hfac : ∀ x ∈ d.gammaR.map fun μ ↦ Complex.Gammaℝ (w + μ),
          ‖x‖ ≤ Real.exp 6 * 2 ^ 3 * (1 + ‖w‖) ^ 3 := by
        intro x hx
        obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
        have hre1 : 1 ≤ (w + μ).re := by rcases hR μ hμ with rfl | rfl <;> simp [hw]
        have hre6 : (w + μ).re ≤ 6 := by rcases hR μ hμ with rfl | rfl <;> simp [hw] <;> norm_num
        have hnorm : 1 + ‖w + μ‖ ≤ 2 * (1 + ‖w‖) := by
          rcases hR μ hμ with rfl | rfl
          · simp; linarith [norm_nonneg w]
          · have := norm_add_le w 1; simp only [norm_one] at this; linarith [norm_nonneg w]
        calc ‖Complex.Gammaℝ (w + μ)‖ ≤ Real.exp 6 * (1 + ‖w + μ‖) ^ 3 :=
              norm_Gammaℝ_le_pow_of_re_Icc hre1 hre6
          _ ≤ Real.exp 6 * (2 * (1 + ‖w‖)) ^ 3 := by gcongr
          _ = Real.exp 6 * 2 ^ 3 * (1 + ‖w‖) ^ 3 := by ring
      have hp := norm_multiset_prod_le (by positivity) hfac
      rw [Multiset.card_map, mul_pow, ← pow_mul] at hp
      exact hp
    have hγC : ‖(d.gammaC.map fun ν ↦ Complex.Gammaℂ (w + ν)).prod‖ ≤
        (2 * Real.exp 6) ^ d.gammaC.card * (1 + ‖w‖) ^ (3 * d.gammaC.card) := by
      have hfac : ∀ x ∈ d.gammaC.map fun ν ↦ Complex.Gammaℂ (w + ν),
          ‖x‖ ≤ 2 * Real.exp 6 * (1 + ‖w‖) ^ 3 := by
        intro x hx
        obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
        rw [hC ν hν, add_zero]
        exact norm_Gammaℂ_le_pow_of_re_Icc (by linarith) (by linarith)
      have hp := norm_multiset_prod_le (by positivity) hfac
      rw [Multiset.card_map, mul_pow, ← pow_mul] at hp
      exact hp
    have hγ_le : ‖d.gammaFactor w‖ ≤ Cγ * (1 + ‖w‖) ^ (3 * (d.gammaR.card + d.gammaC.card)) := by
      rw [d.gammaFactor_def, norm_mul]
      calc ‖(d.gammaR.map fun μ ↦ Complex.Gammaℝ (w + μ)).prod‖ *
            ‖(d.gammaC.map fun ν ↦ Complex.Gammaℂ (w + ν)).prod‖
          ≤ ((Real.exp 6 * 2 ^ 3) ^ d.gammaR.card * (1 + ‖w‖) ^ (3 * d.gammaR.card)) *
              ((2 * Real.exp 6) ^ d.gammaC.card * (1 + ‖w‖) ^ (3 * d.gammaC.card)) :=
            mul_le_mul hγR hγC (norm_nonneg _) (by positivity)
        _ = Cγ * (1 + ‖w‖) ^ (3 * (d.gammaR.card + d.gammaC.card)) := by
            dsimp only [Cγ]; rw [mul_add, pow_add]; ring
    have hL : ‖LSeries d.coeff w‖ ≤ M := (hM₀ w (by linarith)).trans (le_max_left _ _)
    calc ‖d.polarPolynomial.eval w‖ * ‖((d.conductor : ℕ) : ℂ) ^ (w / 2)‖ *
          ‖d.gammaFactor w‖ * ‖LSeries d.coeff w‖
        ≤ (Cp * (1 + ‖w‖) ^ kp) * (d.conductor : ℕ) *
            (Cγ * (1 + ‖w‖) ^ (3 * (d.gammaR.card + d.gammaC.card))) * M := by
          rw [hpowN]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hpoly w) (Nat.cast_nonneg _))
            hγ_le (norm_nonneg _) (by positivity)) hL (norm_nonneg _) (by positivity)
      _ = Cp * (d.conductor : ℕ) * Cγ * M * (1 + ‖w‖) ^ Kpow := by
          dsimp only [Kpow]; rw [pow_add]; ring
  obtain ⟨C₂, hC₂, hline2⟩ := hedge2
  have hsym_norm (s : ℂ) : ‖d.entireCompletion (1 - conj s)‖ = ‖d.entireCompletion s‖ := by
    rw [entireCompletion_one_sub_conj hM hFE s, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, hFE.norm_rootNumber, one_mul, Complex.norm_conj]
  let g : ℂ → ℂ := fun z ↦ d.entireCompletion z / (z + 5) ^ Kpow
  have hadd5_ge (z : ℂ) (hz : -1 ≤ z.re) : (4 : ℝ) ≤ ‖z + 5‖ := by
    have hre : (4 : ℝ) ≤ (z + 5).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hadd5_ne (z : ℂ) (hz : -1 ≤ z.re) : z + 5 ≠ 0 :=
    norm_pos_iff.mp (by linarith [hadd5_ge z hz])
  have h1w_le (w : ℂ) (hw : -1 ≤ w.re) : 1 + ‖w‖ ≤ 3 * ‖w + 5‖ := by
    have hge := hadd5_ge w hw
    have htri : ‖w‖ ≤ ‖w + 5‖ + 5 := by
      simpa [add_sub_cancel_right] using norm_sub_le (w + 5) (5 : ℂ)
    linarith
  have hhd : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-1) 2) := by
    have hdiff : DifferentiableOn ℂ g (Complex.re ⁻¹' Icc (-1) 2) := fun z hz ↦
      ((hM.differentiable_entireCompletion z).div
        ((differentiableAt_id.add_const 5).pow Kpow)
        (pow_ne_zero Kpow (hadd5_ne z hz.1))).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Ioo (-1 : ℝ) 2) ⊆ Complex.re ⁻¹' Icc (-1) 2 :=
      (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
        (preimage_mono Ioo_subset_Icc_self)
    exact ⟨hdiff.mono (preimage_mono Ioo_subset_Icc_self), hdiff.continuousOn.mono hcl⟩
  obtain ⟨A₀, hA₀⟩ := TauCeti.isFiniteOrder_def.mp hFO
  have hgrowth : ∃ A B : ℝ, g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1) 2)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨A₀ + 1, 1, ?_⟩
    have hbig : d.entireCompletion =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1) 2)]
        (fun w ↦ Real.exp (1 * ‖w‖ ^ (A₀ + 1))) := by
      simpa only [one_mul] using (hA₀.isBigO (by linarith : A₀ < A₀ + 1)).mono inf_le_left
    refine Asymptotics.IsBigO.trans ?_ hbig
    refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall fun w hw ↦ ?_
    have hge1 : (1 : ℝ) ≤ ‖(w + 5) ^ Kpow‖ := by
      rw [norm_pow]; exact one_le_pow₀ (by linarith [hadd5_ge w hw.1.le])
    rw [one_mul]
    change ‖d.entireCompletion w / (w + 5) ^ Kpow‖ ≤ ‖d.entireCompletion w‖
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hge1
  set Bedge : ℝ := C₂ * 6 ^ Kpow
  have hline_neg1 : ∀ w : ℂ, w.re = -1 → ‖g w‖ ≤ Bedge := by
    intro w hw
    have h1w_re : (1 - conj w).re = 2 := by simp [hw]; norm_num
    have hnorm_ref : 1 + ‖1 - conj w‖ ≤ 2 * (1 + ‖w‖) := by
      have htri : ‖1 - conj w‖ ≤ 1 + ‖w‖ := by
        simpa [Complex.norm_conj] using norm_sub_le (1 : ℂ) (conj w)
      linarith [norm_nonneg w]
    have hgw : ‖d.entireCompletion w‖ ≤ C₂ * (2 * (1 + ‖w‖)) ^ Kpow := by
      rw [← hsym_norm w]
      exact (hline2 (1 - conj w) h1w_re).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnorm_ref Kpow) hC₂.le)
    change ‖d.entireCompletion w / (w + 5) ^ Kpow‖ ≤ Bedge
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hadd5_ge w (by linarith)]) Kpow)]
    calc ‖d.entireCompletion w‖ ≤ C₂ * (2 * (1 + ‖w‖)) ^ Kpow := hgw
      _ ≤ C₂ * (2 * (3 * ‖w + 5‖)) ^ Kpow := by gcongr; exact h1w_le w (by linarith)
      _ = Bedge * ‖w + 5‖ ^ Kpow := by
          dsimp only [Bedge]; rw [show 2 * (3 * ‖w + 5‖) = 6 * ‖w + 5‖ by ring, mul_pow]; ring
  have hline_pos2 : ∀ w : ℂ, w.re = 2 → ‖g w‖ ≤ Bedge := by
    intro w hw
    change ‖d.entireCompletion w / (w + 5) ^ Kpow‖ ≤ Bedge
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hadd5_ge w (by linarith)]) Kpow)]
    calc ‖d.entireCompletion w‖ ≤ C₂ * (1 + ‖w‖) ^ Kpow := hline2 w hw
      _ ≤ C₂ * (6 * ‖w + 5‖) ^ Kpow := by
          gcongr; linarith [h1w_le w (by linarith), hadd5_ge w (by linarith)]
      _ = Bedge * ‖w + 5‖ ^ Kpow := by dsimp only [Bedge]; rw [mul_pow]; ring
  refine ⟨Bedge, by positivity, Kpow, fun s hlo hhi ↦ ?_⟩
  have hgb := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
    (by norm_num : (-1 : ℝ) < 2) hhd hgrowth hline_neg1 hline_pos2 ⟨hlo, hhi⟩
  have hpos : 0 < ‖(s + 5) ^ Kpow‖ := by
    rw [norm_pow]; exact pow_pos (by linarith [hadd5_ge s hlo]) Kpow
  change ‖d.entireCompletion s / (s + 5) ^ Kpow‖ ≤ Bedge at hgb
  rw [norm_div, div_le_iff₀ hpos] at hgb
  calc ‖d.entireCompletion s‖ ≤ Bedge * ‖(s + 5) ^ Kpow‖ := hgb
    _ = Bedge * ‖s + 5‖ ^ Kpow := by rw [norm_pow]
    _ ≤ Bedge * (5 + ‖s‖) ^ Kpow := by
        gcongr
        simpa [add_comm] using norm_add_le s (5 : ℂ)

theorem orderLE_entireCompletion_one {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hFE : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder)
    (hpole : ∀ s : ℂ, 2 ≤ s.re → d.polarOrder s = 0)
    (hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M) :
    TauCeti.OrderLE d.entireCompletion 1 := by
  obtain ⟨A₁, hA₁, hright⟩ :=
    norm_entireCompletion_le_exp_of_two_le_re hR hC hD hM hpole hL_bdd
  obtain ⟨C₃, hC₃, Kpow, hmid⟩ :=
    norm_entireCompletion_le_pow_of_strip hR hC hD hM hFE hFO hpole hL_bdd
  have hsym_norm (s : ℂ) : ‖d.entireCompletion (1 - conj s)‖ = ‖d.entireCompletion s‖ := by
    rw [entireCompletion_one_sub_conj hM hFE s, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, hFE.norm_rootNumber, one_mul, Complex.norm_conj]
  set A_all : ℝ := 4 * A₁ + 2 * max (Real.log C₃) 0 + 3 * (Kpow : ℝ) + 1
  refine TauCeti.orderLE_one_of_norm_le_exp_mul_log (C := A_all) fun s ↦ ?_
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖s‖) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg s]))
  have h1ns : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU_ge : (1 / 2 : ℝ) ≤ U := by dsimp only [U]; nlinarith
  have hU_nn : 0 ≤ U := by linarith
  have hrhs_eq : A_all * (1 + ‖s‖) * Real.log (2 + ‖s‖) = A_all * U := by dsimp only [U]; ring
  rw [hrhs_eq]
  by_cases h2 : 2 ≤ s.re
  · refine (hright s h2).trans (Real.exp_le_exp.mpr ?_)
    have hA_le : A₁ ≤ A_all := by
      dsimp only [A_all]; linarith [le_max_right (Real.log C₃) 0, Nat.cast_nonneg (α := ℝ) Kpow]
    have : A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖) = A₁ * U := by dsimp only [U]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hA_le hU_nn
  · by_cases hm1 : s.re ≤ -1
    · have h1s : 2 ≤ (1 - conj s).re := by simp; linarith
      rw [← hsym_norm s]
      refine (hright (1 - conj s) h1s).trans (Real.exp_le_exp.mpr ?_)
      have hnorm : ‖1 - conj s‖ ≤ 1 + ‖s‖ := by
        simpa [Complex.norm_conj] using norm_sub_le (1 : ℂ) (conj s)
      have h1 : 1 + ‖1 - conj s‖ ≤ 2 * (1 + ‖s‖) := by linarith [norm_nonneg s]
      have hlg : Real.log (2 + ‖1 - conj s‖) ≤ 2 * Real.log (2 + ‖s‖) := by
        have hle : 2 + ‖1 - conj s‖ ≤ 2 * (2 + ‖s‖) := by linarith [norm_nonneg s]
        have h := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
          Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
        linarith
      have hnn1 : 0 ≤ Real.log (2 + ‖1 - conj s‖) :=
        Real.log_nonneg (by linarith [norm_nonneg (1 - conj s)])
      have h4A : 4 * A₁ ≤ A_all := by
        dsimp only [A_all]; linarith [le_max_right (Real.log C₃) 0, Nat.cast_nonneg (α := ℝ) Kpow]
      calc A₁ * (1 + ‖1 - conj s‖) * Real.log (2 + ‖1 - conj s‖)
          ≤ A₁ * (2 * (1 + ‖s‖)) * (2 * Real.log (2 + ‖s‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hA₁.le) hlg hnn1 (by positivity)
        _ = 4 * A₁ * U := by dsimp only [U]; ring
        _ ≤ A_all * U := mul_le_mul_of_nonneg_right h4A hU_nn
    · push Not at h2 hm1
      refine (hmid s hm1.le h2.le).trans ?_
      have h5 : 5 + ‖s‖ ≤ 3 * (2 + ‖s‖) := by linarith [norm_nonneg s]
      have hlog5 : Real.log (5 + ‖s‖) ≤ 3 * Real.log (2 + ‖s‖) := by
        have h := Real.log_le_log (by positivity) h5
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        have h3 : Real.log 3 ≤ 2 * Real.log (2 + ‖s‖) := by
          have h34 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by norm_num) (by norm_num)
          rw [Real.log_pow] at h34
          have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
            Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
          norm_num at h34
          linarith
        linarith
      have hexp_mid : C₃ * (5 + ‖s‖) ^ Kpow =
          Real.exp (Real.log C₃ + (Kpow : ℝ) * Real.log (5 + ‖s‖)) := by
        rw [Real.exp_add, Real.exp_log hC₃, ← Real.log_pow, Real.exp_log (by positivity)]
      rw [hexp_mid]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le_U : Real.log (2 + ‖s‖) ≤ U := by dsimp only [U]; nlinarith
      have hK_le : (Kpow : ℝ) * Real.log (5 + ‖s‖) ≤ 3 * (Kpow : ℝ) * U := by
        calc (Kpow : ℝ) * Real.log (5 + ‖s‖)
            ≤ (Kpow : ℝ) * (3 * Real.log (2 + ‖s‖)) :=
              mul_le_mul_of_nonneg_left hlog5 (Nat.cast_nonneg _)
          _ = 3 * (Kpow : ℝ) * Real.log (2 + ‖s‖) := by ring
          _ ≤ 3 * (Kpow : ℝ) * U := mul_le_mul_of_nonneg_left hlog_le_U (by positivity)
      have hC_le : Real.log C₃ ≤ 2 * max (Real.log C₃) 0 * U := by
        have hnn : 0 ≤ max (Real.log C₃) 0 := le_max_right _ _
        have hle1 : Real.log C₃ ≤ max (Real.log C₃) 0 := le_max_left _ _
        have hle2 : max (Real.log C₃) 0 ≤ 2 * max (Real.log C₃) 0 * U := by nlinarith
        linarith
      dsimp only [A_all]
      nlinarith

end TauCeti.LFunctions
end

-- Mathproof.Manin72Full.Kai.ZeroFreeLandau
section
open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

def ShiftBound (d : AnalyticLFunctionData) (H : ℝ) : Prop :=
  (∀ μ ∈ d.gammaR, 0 ≤ μ.re ∧ ‖μ‖ ≤ H) ∧ (∀ ν ∈ d.gammaC, 0 ≤ ν.re ∧ ‖ν‖ ≤ H)

structure StandardL (d : AnalyticLFunctionData) : Prop where
  dir : d.HasDirichletAgreement
  mero : d.HasMeromorphicContinuation
  fe : d.HasFunctionalEquation
  order : TauCeti.OrderLE d.entireCompletion 1
  ne_zero : ∀ z : ℂ, 1 ≤ z.re → d.entireCompletion z ≠ 0
  pole_re : ∀ p : ℂ, d.polarOrder p ≠ 0 → p.re ≤ 1

noncomputable abbrev zmult (d : AnalyticLFunctionData) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt d.entireCompletion ρ

namespace StandardL

variable {d : AnalyticLFunctionData}

theorem re_mem_Ioo (hd : StandardL d) {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) :
    ρ.re ∈ Set.Ioo 0 1 :=
  AnalyticLFunctionData.HasFunctionalEquation.re_mem_Ioo_of_entireCompletion_eq_zero
    hd.mero hd.fe hd.ne_zero hρ

theorem entireCompletion_zero_ne (hd : StandardL d) : d.entireCompletion 0 ≠ 0 :=
  AnalyticLFunctionData.HasFunctionalEquation.entireCompletion_ne_zero_of_re_nonpos
    hd.mero hd.fe hd.ne_zero (by simp)

theorem strip (hd : StandardL d) (ρ : ℂ) (hρ : d.entireCompletion ρ = 0) :
    0 ≤ ρ.re ∧ ρ.re ≤ 1 :=
  ⟨(hd.re_mem_Ioo hρ).1.le, (hd.re_mem_Ioo hρ).2.le⟩

theorem zmult_eq_zero (hd : StandardL d) {ρ : ℂ} (h : d.entireCompletion ρ ≠ 0) :
    zmult d ρ = 0 := by
  rw [zmult, analyticOrderNatAt,
    (hd.mero.analyticAt_entireCompletion ρ).analyticOrderAt_eq_zero.mpr h]
  simp

theorem one_le_zmult (hd : StandardL d) {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) :
    1 ≤ zmult d ρ := by
  have h0 := hd.entireCompletion_zero_ne
  have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hd.mero.differentiable_entireCompletion.analyticAt z)
      isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 0))
  have hne0 : analyticOrderAt d.entireCompletion ρ ≠ 0 := by
    rw [Ne, (hd.mero.differentiable_entireCompletion.analyticAt ρ).analyticOrderAt_eq_zero]
    exact not_not.mpr hρ
  cases ho : analyticOrderAt d.entireCompletion ρ with
  | top => exact absurd ho hE_ntop
  | coe n =>
    simp only [zmult, analyticOrderNatAt, ho, ENat.toNat_natCast]
    exact Nat.pos_of_ne_zero fun h ↦ hne0 (by simp [ho, h])

end StandardL

theorem gammaFactor_ne_zero_of_shiftBound {d : AnalyticLFunctionData} {H : ℝ}
    (hH : ShiftBound d H) {s : ℂ} (hs : 0 < s.re) : d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · have hre := congrArg Complex.re hn
    simp only [add_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero] at hre
    linarith [(hH.1 μ hμ).1, Nat.cast_nonneg (α := ℝ) n]
  · have hre := congrArg Complex.re hn
    simp only [add_re, neg_re, natCast_re] at hre
    linarith [(hH.2 ν hν).1, Nat.cast_nonneg (α := ℝ) n]

lemma one_le_log_five_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (x + 5) := by
  have h5 : Real.exp 1 ≤ 5 := by
    have := Real.exp_one_lt_d9; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

lemma log_pi_le_two : Real.log Real.pi ≤ 2 := by
  rw [Real.log_le_iff_le_exp Real.pi_pos]
  have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have h2 : (1 : ℝ) + 2 + 2 ^ 2 / 2 ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
    linarith
  linarith [Real.pi_lt_four]

lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 : (7 : ℝ) ≤ Real.exp 2 := by rw [he]; nlinarith
  have : 2 * Real.pi ≤ 2 * 3.15 := by linarith [Real.pi_lt_d2]
  linarith

lemma norm_sum_map_le {α : Type*} (m : Multiset α) (f : α → ℂ) (B : ℝ)
    (h : ∀ a ∈ m, ‖f a‖ ≤ B) : ‖(m.map f).sum‖ ≤ (m.card : ℝ) * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    calc ‖f a + (m.map f).sum‖ ≤ ‖f a‖ + ‖(m.map f).sum‖ := norm_add_le _ _
      _ ≤ B + (m.card : ℝ) * B := add_le_add h1 h2
      _ = ((m.card + 1 : ℕ) : ℝ) * B := by push_cast; ring

theorem norm_logDeriv_gammaFactor_le_shift :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), ShiftBound d H → 0 ≤ H →
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
        ‖logDeriv d.gammaFactor s‖ ≤ C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) := by
  obtain ⟨C₀, hC₀, hdig⟩ := norm_logDeriv_Gamma_le_of_quarter_le_re
  refine ⟨C₀ + 2, by linarith, fun d H hH hH0 s hlo hhi ↦ ?_⟩
  set Lg : ℝ := Real.log (|s.im| + H + 5) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_five_add (by positivity)
  have hs_norm : ‖s‖ ≤ 2 + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at this
    linarith
  have hlog_mono : ∀ w : ℂ, ‖w‖ ≤ ‖s‖ + H → Real.log (‖w‖ + 3) ≤ Lg := fun w hw ↦
    Real.log_le_log (by positivity) (by linarith)
  have hne := gammaFactor_ne_zero_of_shiftBound hH (s := s) (by linarith)
  rw [logDeriv_gammaFactor_eq_sum hne]
  have hR : ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ ≤
      (d.gammaR.card : ℝ) * ((C₀ + 2) * Lg) := by
    refine norm_sum_map_le _ _ _ fun μ hμ ↦ ?_
    obtain ⟨hμre, hμn⟩ := hH.1 μ hμ
    have hz : 0 < (s + μ).re := by simp; linarith
    have hnp : ∀ n : ℕ, s + μ ≠ -(2 * (n : ℂ)) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.logDeriv_Gammaℝ hnp]
    have hq : 1 / 4 ≤ ((s + μ) / 2).re := by simp; linarith
    have hd := hdig ((s + μ) / 2) hq
    have hdg : Complex.digamma ((s + μ) / 2) =
        deriv Complex.Gamma ((s + μ) / 2) / Complex.Gamma ((s + μ) / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hnorm : ‖(s + μ) / 2‖ ≤ ‖s‖ + H := by
      rw [norm_div, Complex.norm_two]
      have := norm_add_le s μ
      linarith [norm_nonneg (s + μ)]
    have hlg := hlog_mono _ hnorm
    have hpi : |Real.log Real.pi| ≤ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      exact log_pi_le_two
    calc ‖Complex.digamma ((s + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖
        ≤ ‖Complex.digamma ((s + μ) / 2) / 2‖ + ‖(Real.log Real.pi : ℂ) / 2‖ := norm_sub_le _ _
      _ = ‖Complex.digamma ((s + μ) / 2)‖ / 2 + |Real.log Real.pi| / 2 := by
          rw [norm_div, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C₀ * Lg / 2 + 2 / 2 := by
          rw [hdg]
          gcongr
          exact hd.trans (mul_le_mul_of_nonneg_left hlg hC₀.le)
      _ ≤ (C₀ + 2) * Lg := by nlinarith
  have hC : ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ ≤
      (d.gammaC.card : ℝ) * (2 * ((C₀ + 2) * Lg)) := by
    refine norm_sum_map_le _ _ _ fun ν hν ↦ ?_
    obtain ⟨hνre, hνn⟩ := hH.2 ν hν
    have hnp : ∀ n : ℕ, s + ν ≠ -(n : ℂ) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [add_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.logDeriv_Gammaℂ hnp]
    have hq : 1 / 4 ≤ (s + ν).re := by simp; linarith
    have hd := hdig (s + ν) hq
    have hdg : Complex.digamma (s + ν) = deriv Complex.Gamma (s + ν) / Complex.Gamma (s + ν) := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hnorm : ‖s + ν‖ ≤ ‖s‖ + H := by
      have := norm_add_le s ν
      linarith
    have hlg := hlog_mono _ hnorm
    have hpi : |Real.log (2 * Real.pi)| ≤ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      exact log_two_pi_le_two
    calc ‖Complex.digamma (s + ν) - (Real.log (2 * Real.pi) : ℂ)‖
        ≤ ‖Complex.digamma (s + ν)‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.digamma (s + ν)‖ + |Real.log (2 * Real.pi)| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C₀ * Lg + 2 := by
          rw [hdg]
          gcongr
          exact hd.trans (mul_le_mul_of_nonneg_left hlg hC₀.le)
      _ ≤ 2 * ((C₀ + 2) * Lg) := by nlinarith
  have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
    rw [d.degree_def]; push_cast; ring
  calc _ ≤ ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ +
        ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ := norm_add_le _ _
    _ ≤ (d.gammaR.card : ℝ) * ((C₀ + 2) * Lg) + (d.gammaC.card : ℝ) * (2 * ((C₀ + 2) * Lg)) :=
        add_le_add hR hC
    _ = (C₀ + 2) * (d.degree : ℝ) * Lg := by rw [hdeg]; ring

theorem logDeriv_lFunction_eq_LSeries {d : AnalyticLFunctionData} {H : ℝ} (hd : StandardL d)
    (hH : ShiftBound d H) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (lFunction d) s = logDeriv (LSeries d.coeff) s := by
  have hev : lFunction d =ᶠ[𝓝 s] LSeries d.coeff := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    have hz' : 1 < z.re := hz
    have hp : d.polarOrder z = 0 := by
      by_contra hne
      have := hd.pole_re z hne
      linarith
    exact HasDirichletAgreement.lFunction_eq_LSeries hd.dir hd.mero hz' hp
      (gammaFactor_ne_zero_of_shiftBound hH (by linarith))
  exact (logDeriv_congr_nhds hev).eq_of_nhds

theorem zmult_mul_re_inv_nonneg {d : AnalyticLFunctionData} (hd : StandardL d) {s : ℂ}
    (hs : 1 < s.re) (ρ : ℂ) : 0 ≤ (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
  by_cases hρ : d.entireCompletion ρ = 0
  · refine mul_nonneg (Nat.cast_nonneg _) ?_
    have hle := (hd.strip ρ hρ).2
    rw [Complex.inv_re]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  · rw [hd.zmult_eq_zero hρ]; simp

theorem neg_re_logDeriv_LSeries_le :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ F : Finset ℂ,
        -(logDeriv (LSeries d.coeff) s).re ≤
          Real.log ((d.conductor : ℕ) : ℝ) / 2 +
            C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) +
            (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) -
            ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
  obtain ⟨C, hC, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨C, hC, fun d H hd hH hH0 s hs1 hs2 F ↦ ?_⟩
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_shiftBound hH (by linarith)
  have hp : d.polarOrder s = 0 := by
    by_contra hne
    have := hd.pole_re s hne
    linarith
  have hΛ : d.entireCompletion s ≠ 0 := hd.ne_zero s hs1.le
  have hL : lFunction d s ≠ 0 := by
    intro h0
    apply hΛ
    rw [hd.mero.entireCompletion_eq hp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hd.mero hp hγ, h0]
    ring
  have hdec := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hd.mero hp hγ hL
  rw [logDeriv_lFunction_eq_LSeries hd hH hs1] at hdec
  obtain ⟨hsum, hhad⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne (hd.strip) hΛ
  have hpart : ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re ≤
      ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re :=
    hsum.sum_le_tsum F fun ρ _ ↦ zmult_mul_re_inv_nonneg hd hs1 ρ
  have hre_dec : (logDeriv d.entireCompletion s).re =
      (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) +
        Real.log ((d.conductor : ℕ) : ℝ) / 2 + (logDeriv d.gammaFactor s).re +
        (logDeriv (LSeries d.coeff) s).re := by
    rw [hdec]
    have hsumre : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)).re =
        ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have hlogre : ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2).re =
        Real.log ((d.conductor : ℕ) : ℝ) / 2 := by
      first
        | rw [Complex.div_ofNat_re, Complex.ofReal_re]
        | simp
    simp only [add_re]
    rw [hsumre, hlogre]
  have hγre : (logDeriv d.gammaFactor s).re ≤ C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) :=
    (Complex.re_le_norm _).trans (hγb d H hH hH0 s (by linarith) hs2)
  have hld : (logDeriv d.entireCompletion s).re =
      ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
    rw [logDeriv_apply]; exact hhad
  linarith

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.ZeroFree
section
open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

def PolesInZeroOne (d : AnalyticLFunctionData) : Prop :=
  (∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1) ∧ d.polarOrder 0 ≤ 1 ∧ d.polarOrder 1 ≤ 1

def Pos341 (d₀ d₁ d₂ : AnalyticLFunctionData) : Prop :=
  ∀ σ : ℝ, 1 < σ → ∀ t : ℝ,
    3 * (logDeriv (LSeries d₀.coeff) σ).re +
      4 * (logDeriv (LSeries d₁.coeff) (σ + t * I)).re +
      (logDeriv (LSeries d₂.coeff) (σ + 2 * t * I)).re ≤ 0

def Pos11 (d₀ d₁ : AnalyticLFunctionData) : Prop :=
  ∀ σ : ℝ, 1 < σ →
    (logDeriv (LSeries d₀.coeff) σ).re + (logDeriv (LSeries d₁.coeff) σ).re ≤ 0

noncomputable def logAnCond (d₀ d₁ d₂ : AnalyticLFunctionData) (H t : ℝ) : ℝ :=
  Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
    Real.log ((d₂.conductor : ℕ) : ℝ) +
    ((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * Real.log (2 * |t| + H + 5)

def LandauBound (C : ℝ) : Prop :=
  ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ F : Finset ℂ,
      -(logDeriv (LSeries d.coeff) s).re ≤
        Real.log ((d.conductor : ℕ) : ℝ) / 2 +
          C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) +
          (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) -
          ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re

theorem exists_landauBound : ∃ C > (0 : ℝ), LandauBound C :=
  neg_re_logDeriv_LSeries_le

theorem re_inv_nonneg {w : ℂ} (h : 0 ≤ w.re) : 0 ≤ (w⁻¹).re := by
  rw [Complex.inv_re]; exact div_nonneg h (Complex.normSq_nonneg _)

theorem re_inv_le_one {w : ℂ} (h : 1 ≤ w.re) : (w⁻¹).re ≤ 1 := by
  rw [Complex.inv_re]
  have hpos : 0 < Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg w.im]
  rw [div_le_one hpos, Complex.normSq_apply]
  nlinarith [mul_self_nonneg w.im]

theorem re_inv_le_of_im {w : ℂ} (h : 0 ≤ w.re) (him : w.im ≠ 0) :
    (w⁻¹).re ≤ w.re / w.im ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_apply]
  have h2 : 0 < w.im ^ 2 := by positivity
  apply div_le_div_of_nonneg_left h h2
  nlinarith [mul_self_nonneg w.re]

theorem re_inv_ofReal (x : ℝ) : (((x : ℂ))⁻¹).re = x⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

theorem re_inv_ofReal_sub (σ : ℝ) (ρ : ℂ) :
    (((σ : ℂ) - ρ)⁻¹).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [sq]

theorem poleSum_le {d : AnalyticLFunctionData} (hP : PolesInZeroOne d) {s : ℂ} (hs : 1 < s.re) :
    ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re ≤
      (s⁻¹).re + ((s - 1)⁻¹).re := by
  classical
  have hsub : d.polarOrder.support ⊆ {0, 1} := fun p hp ↦ by
    rcases hP.1 p (Finsupp.mem_support_iff.mp hp) with h | h <;> simp [h]
  rw [Finset.sum_subset hsub (fun p _ hp ↦ by
    simp only [Finsupp.mem_support_iff, not_not] at hp
    rw [hp]; simp)]
  rw [Finset.sum_pair zero_ne_one, sub_zero]
  have h0 : 0 ≤ (s⁻¹).re := re_inv_nonneg (by linarith)
  have h1 : 0 ≤ ((s - 1)⁻¹).re := re_inv_nonneg (by simp; linarith)
  have hm0 : (d.polarOrder 0 : ℝ) ≤ 1 := by exact_mod_cast hP.2.1
  have hm1 : (d.polarOrder 1 : ℝ) ≤ 1 := by exact_mod_cast hP.2.2
  have hn0 := Nat.cast_nonneg (α := ℝ) (d.polarOrder 0)
  have hn1 := Nat.cast_nonneg (α := ℝ) (d.polarOrder 1)
  nlinarith

theorem poleSum_eq_zero {d : AnalyticLFunctionData} (hP : d.polarOrder = 0) (s : ℂ) :
    ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re = 0 := by
  rw [hP]; simp

theorem polesInZeroOne_of_eq_zero {d : AnalyticLFunctionData} (hP : d.polarOrder = 0) :
    PolesInZeroOne d := by
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩ <;> simp_all

theorem landau_mono {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C) {d : AnalyticLFunctionData}
    {H : ℝ} (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H) {s : ℂ} (hs1 : 1 < s.re)
    (hs2 : s.re ≤ 2) {T : ℝ} (hT : |s.im| ≤ T) (F : Finset ℂ) :
    -(logDeriv (LSeries d.coeff) s).re ≤
      Real.log ((d.conductor : ℕ) : ℝ) / 2 + C * (d.degree : ℝ) * Real.log (T + H + 5) +
        (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) -
        ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have h := hLan d H hd hH hH0 s hs1 hs2 F
  have hlog : Real.log (|s.im| + H + 5) ≤ Real.log (T + H + 5) :=
    Real.log_le_log (by positivity) (by linarith)
  have hCd : 0 ≤ C * (d.degree : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left hlog hCd
  linarith

theorem log_conductor_nonneg (d : AnalyticLFunctionData) :
    0 ≤ Real.log ((d.conductor : ℕ) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast d.conductor.pos)

theorem one_le_log_add_five {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (x + 5) := by
  have h5 : Real.exp 1 ≤ 5 := by
    have := Real.exp_one_lt_d9; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem one_le_logAnCond {d₀ d₁ d₂ : AnalyticLFunctionData} (hd₀ : StandardL d₀) {H : ℝ}
    (hH0 : 0 ≤ H) (t : ℝ) : 1 ≤ logAnCond d₀ d₁ d₂ H t := by
  have hl := one_le_log_add_five (x := 2 * |t| + H) (by positivity)
  have hdeg : (1 : ℝ) ≤ d₀.degree := by exact_mod_cast hd₀.dir.degree_pos
  have h0 := log_conductor_nonneg d₀
  have h1 := log_conductor_nonneg d₁
  have h2 := log_conductor_nonneg d₂
  have hg1 := Nat.cast_nonneg (α := ℝ) d₁.degree
  have hg2 := Nat.cast_nonneg (α := ℝ) d₂.degree
  unfold logAnCond
  have : Real.log (2 * |t| + H + 5) ≤
      ((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * Real.log (2 * |t| + H + 5) := by
    nlinarith
  linarith

theorem core341 {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C)
    {d₀ d₁ d₂ : AnalyticLFunctionData} {H : ℝ} (hH0 : 0 ≤ H)
    (hd₀ : StandardL d₀) (hd₁ : StandardL d₁) (hd₂ : StandardL d₂)
    (hH₀ : ShiftBound d₀ H) (hH₁ : ShiftBound d₁ H) (hH₂ : ShiftBound d₂ H)
    (hP₀ : PolesInZeroOne d₀) (hP₁ : d₁.polarOrder = 0) (h341 : Pos341 d₀ d₁ d₂)
    {ρ : ℂ} (hρ : d₁.entireCompletion ρ = 0)
    (hpole₂ : ∑ p ∈ d₂.polarOrder.support, (d₂.polarOrder p : ℝ) *
        (((((1 + 1 / (50 * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H ρ.im)) : ℝ) : ℂ) +
          2 * (ρ.im : ℂ) * I) - p)⁻¹).re ≤
        1 + 25 / 8 * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H ρ.im)) :
    1 / (200 * (6 + 4 * C)) / logAnCond d₀ d₁ d₂ H ρ.im ≤ 1 - ρ.re := by
  set L := logAnCond d₀ d₁ d₂ H ρ.im with hLdef
  set E := 4 + (2 + 4 * C) * L with hEdef
  set η : ℝ := 1 / (50 * E) with hηdef
  set σ : ℝ := 1 + η with hσdef
  have hL1 : 1 ≤ L := one_le_logAnCond hd₀ hH0 _
  have hE4 : 4 ≤ E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hEK : E ≤ (6 + 4 * C) * L := by nlinarith
  have hηpos : 0 < η := by positivity
  have hηinv : η⁻¹ = 50 * E := by rw [hηdef, one_div, inv_inv]
  have hη_le : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; linarith
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hβ := hd₁.re_mem_Ioo hρ
  by_contra hcon
  push_neg at hcon
  have hKpos : 0 < 6 + 4 * C := by linarith

  have hδ : (1 - ρ.re) * E < 1 / 200 := by
    have h1 : (1 - ρ.re) * L < 1 / (200 * (6 + 4 * C)) := by
      rwa [lt_div_iff₀ (by linarith)] at hcon
    have h2 : (1 - ρ.re) * E ≤ (1 - ρ.re) * ((6 + 4 * C) * L) :=
      mul_le_mul_of_nonneg_left hEK (by linarith [hβ.2])
    have h3 : (1 - ρ.re) * ((6 + 4 * C) * L) < 1 / 200 := by
      have : (1 - ρ.re) * ((6 + 4 * C) * L) = (6 + 4 * C) * ((1 - ρ.re) * L) := by ring
      rw [this]
      calc (6 + 4 * C) * ((1 - ρ.re) * L) < (6 + 4 * C) * (1 / (200 * (6 + 4 * C))) :=
            mul_lt_mul_of_pos_left h1 hKpos
        _ = 1 / 200 := by field_simp
    linarith
  set x : ℝ := σ - ρ.re with hxdef
  have hxpos : 0 < x := by rw [hxdef]; linarith [hβ.2]
  have hxE : x * E < 1 / 40 := by
    have : x * E = η * E + (1 - ρ.re) * E := by rw [hxdef, hσdef]; ring
    have hηE : η * E = 1 / 50 := by rw [hηdef]; field_simp
    linarith
  have hxinv : 40 * E < x⁻¹ := by
    rw [← one_div, lt_div_iff₀ hxpos]; linarith

  set lam := Real.log (2 * |ρ.im| + H + 5) with hlam
  have hlam0 : 0 ≤ lam := le_trans zero_le_one (one_le_log_add_five (by positivity))
  have hl0 := log_conductor_nonneg d₀
  have hl1 := log_conductor_nonneg d₁
  have hl2 := log_conductor_nonneg d₂
  have hg0 := Nat.cast_nonneg (α := ℝ) d₀.degree
  have hg1 := Nat.cast_nonneg (α := ℝ) d₁.degree
  have hg2 := Nat.cast_nonneg (α := ℝ) d₂.degree

  have hA0 := landau_mono hC hLan hd₀ hH₀ hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |ρ.im|) (by simp) ∅
  have hA1 := landau_mono hC hLan hd₁ hH₁ hH0 (s := (σ : ℂ) + (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp; linarith [abs_nonneg ρ.im]) {ρ}
  have hA2 := landau_mono hC hLan hd₂ hH₂ hH0 (s := (σ : ℂ) + 2 * (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp [abs_mul]) ∅
  simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hA0 hA1 hA2
  rw [poleSum_eq_zero hP₁] at hA1

  have hP0 := poleSum_le hP₀ (s := (σ : ℂ)) (by simpa using hσ1)
  have hσinv : (((σ : ℂ))⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
  have hσ1inv : (((σ : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have : (σ : ℂ) - 1 = ((η : ℝ) : ℂ) := by rw [hσdef]; push_cast; ring
    rw [this, re_inv_ofReal]

  have hsρ : (σ : ℂ) + (ρ.im : ℂ) * I - ρ = ((x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hxdef]
  rw [hsρ, re_inv_ofReal] at hA1
  have hm : (1 : ℝ) ≤ (zmult d₁ ρ : ℝ) := by exact_mod_cast hd₁.one_le_zmult hρ
  have hmx : x⁻¹ ≤ (zmult d₁ ρ : ℝ) * x⁻¹ := by
    have : 0 ≤ x⁻¹ := (inv_pos.mpr hxpos).le
    nlinarith

  have hpole₂' := hpole₂

  have hpos := h341 σ hσ1 ρ.im

  have hEexp : E = 4 + 2 * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) + 4 * (C * (d₀.degree : ℝ) * lam +
      C * (d₁.degree : ℝ) * lam + C * (d₂.degree : ℝ) * lam) +
      (4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam)) := by
    rw [hEdef, hLdef, logAnCond]; ring
  have hextra : 0 ≤ 4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) +
      Real.log ((d₁.conductor : ℕ) : ℝ) + Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam) := by positivity
  have ht0 : 0 ≤ C * (d₀.degree : ℝ) * lam := by positivity
  have ht1 : 0 ≤ C * (d₁.degree : ℝ) * lam := by positivity
  have ht2 : 0 ≤ C * (d₂.degree : ℝ) * lam := by positivity
  have hσsimp : ((1 + 1 / (50 * E) : ℝ) : ℂ) = (σ : ℂ) := by rw [hσdef, hηdef]
  rw [hσsimp] at hpole₂'
  linarith

theorem re_inv_box {E x g : ℝ} (hE : 0 < E) (hx1 : 1 / 20 ≤ x * E) (hx2 : x * E ≤ 11 / 200)
    (hg : |g| * E < 1 / 25) : 43 / 4 * E ≤ x / (x ^ 2 + g ^ 2) := by
  have hxpos : 0 < x := by
    by_contra h; push_neg at h; nlinarith
  have hden : 0 < x ^ 2 + g ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hu : (x * E) ^ 2 ≤ 11 / 200 * (x * E) := by nlinarith
  have hw : (g * E) ^ 2 ≤ 1 / 625 := by
    have : (g * E) ^ 2 = (|g| * E) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [this]
    have h0 : 0 ≤ |g| * E := by positivity
    nlinarith
  have key : 43 / 4 * ((x * E) ^ 2 + (g * E) ^ 2) ≤ x * E := by nlinarith
  have : E * (43 / 4 * E * (x ^ 2 + g ^ 2)) ≤ E * x := by
    have h1 : E * (43 / 4 * E * (x ^ 2 + g ^ 2)) = 43 / 4 * ((x * E) ^ 2 + (g * E) ^ 2) := by ring
    rw [h1]; linarith
  exact le_of_mul_le_mul_left this hE

theorem pair_core {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C)
    {d₀ d₁ d₂ : AnalyticLFunctionData} {H : ℝ} (hH0 : 0 ≤ H)
    (hd₀ : StandardL d₀) (hd₁ : StandardL d₁)
    (hH₀ : ShiftBound d₀ H) (hH₁ : ShiftBound d₁ H)
    (hP₀ : PolesInZeroOne d₀) (hP₁ : d₁.polarOrder = 0) (h11 : Pos11 d₀ d₁) (T : ℝ)
    (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, d₁.entireCompletion ρ = 0 ∧
      (1 - ρ.re) * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H T) < 1 / 200 ∧
      |ρ.im| * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H T) < 1 / 25)
    (hm : 2 ≤ ∑ ρ ∈ F, zmult d₁ ρ) : False := by
  set L := logAnCond d₀ d₁ d₂ H T with hLdef
  set E := 4 + (2 + 4 * C) * L with hEdef
  set η : ℝ := 1 / (20 * E) with hηdef
  set σ : ℝ := 1 + η with hσdef
  have hL1 : 1 ≤ L := one_le_logAnCond hd₀ hH0 _
  have hE4 : 4 ≤ E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hηpos : 0 < η := by positivity
  have hηinv : η⁻¹ = 20 * E := by rw [hηdef, one_div, inv_inv]
  have hη_le : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; linarith
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hA0 := landau_mono hC hLan hd₀ hH₀ hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |T|) (by simp) ∅
  have hA1 := landau_mono hC hLan hd₁ hH₁ hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |T|) (by simp) F
  simp only [Finset.sum_empty, sub_zero] at hA0
  rw [poleSum_eq_zero hP₁] at hA1
  have hP0 := poleSum_le hP₀ (s := (σ : ℂ)) (by simpa using hσ1)
  have hσinv : (((σ : ℂ))⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
  have hσ1inv : (((σ : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have : (σ : ℂ) - 1 = ((η : ℝ) : ℂ) := by rw [hσdef]; push_cast; ring
    rw [this, re_inv_ofReal]
  have hpos := h11 σ hσ1

  have hterm : ∀ ρ ∈ F, (zmult d₁ ρ : ℝ) * (43 / 4 * E) ≤
      (zmult d₁ ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re := by
    intro ρ hρF
    obtain ⟨hz, hb, hg⟩ := hF ρ hρF
    have hβ := hd₁.re_mem_Ioo hz
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [re_inv_ofReal_sub]
    apply re_inv_box hEpos
    · have : (σ - ρ.re) * E = η * E + (1 - ρ.re) * E := by rw [hσdef]; ring
      have hηE : η * E = 1 / 20 := by rw [hηdef]; field_simp
      have : 0 ≤ (1 - ρ.re) * E := mul_nonneg (by linarith [hβ.2]) hEpos.le
      linarith
    · have : (σ - ρ.re) * E = η * E + (1 - ρ.re) * E := by rw [hσdef]; ring
      have hηE : η * E = 1 / 20 := by rw [hηdef]; field_simp
      linarith
    · exact hg
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hm' : (2 : ℝ) ≤ ∑ ρ ∈ F, (zmult d₁ ρ : ℝ) := by exact_mod_cast hm
  set lam := Real.log (2 * |T| + H + 5) with hlam
  have hlam0 : 0 ≤ lam := le_trans zero_le_one (one_le_log_add_five (by positivity))
  have hl0 := log_conductor_nonneg d₀
  have hl1 := log_conductor_nonneg d₁
  have hl2 := log_conductor_nonneg d₂
  have hg0 := Nat.cast_nonneg (α := ℝ) d₀.degree
  have hg1 := Nat.cast_nonneg (α := ℝ) d₁.degree
  have hg2 := Nat.cast_nonneg (α := ℝ) d₂.degree
  have hEexp : E = 4 + 2 * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) + 4 * (C * (d₀.degree : ℝ) * lam +
      C * (d₁.degree : ℝ) * lam + C * (d₂.degree : ℝ) * lam) +
      (4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam)) := by
    rw [hEdef, hLdef, logAnCond]; ring
  have hextra : 0 ≤ 4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) +
      Real.log ((d₁.conductor : ℕ) : ℝ) + Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam) := by positivity
  have ht0 : 0 ≤ C * (d₀.degree : ℝ) * lam := by positivity
  have ht1 : 0 ≤ C * (d₁.degree : ℝ) * lam := by positivity
  have ht2 : 0 ≤ C * (d₂.degree : ℝ) * lam := by positivity
  have hbig : 2 * (43 / 4 * E) ≤ (∑ ρ ∈ F, (zmult d₁ ρ : ℝ)) * (43 / 4 * E) :=
    mul_le_mul_of_nonneg_right hm' (by positivity)
  have hσim : |((σ : ℂ)).im| = 0 := by simp
  linarith

theorem zeroFree_complex :
    ∃ c > (0 : ℝ), ∀ (d₀ d₁ d₂ : AnalyticLFunctionData) (H : ℝ), 0 ≤ H →
      StandardL d₀ → StandardL d₁ → StandardL d₂ →
      ShiftBound d₀ H → ShiftBound d₁ H → ShiftBound d₂ H →
      PolesInZeroOne d₀ → d₁.polarOrder = 0 → d₂.polarOrder = 0 → Pos341 d₀ d₁ d₂ →
      ∀ ρ : ℂ, d₁.entireCompletion ρ = 0 →
        c / logAnCond d₀ d₁ d₂ H ρ.im ≤ 1 - ρ.re := by
  obtain ⟨C, hC, hLan⟩ := exists_landauBound
  refine ⟨1 / (200 * (6 + 4 * C)), by positivity, ?_⟩
  intro d₀ d₁ d₂ H hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ hP₂ h341 ρ hρ
  refine core341 hC.le hLan hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ h341 hρ ?_
  rw [poleSum_eq_zero hP₂]
  have hL1 : 1 ≤ logAnCond d₀ d₁ d₂ H ρ.im := one_le_logAnCond hd₀ hH0 _
  nlinarith

theorem zeroFree_real :
    ∃ c > (0 : ℝ), ∀ (d₀ d₁ d₂ : AnalyticLFunctionData) (H : ℝ), 0 ≤ H →
      StandardL d₀ → StandardL d₁ → StandardL d₂ →
      ShiftBound d₀ H → ShiftBound d₁ H → ShiftBound d₂ H →
      PolesInZeroOne d₀ → d₁.polarOrder = 0 → PolesInZeroOne d₂ →
      Pos341 d₀ d₁ d₂ → Pos11 d₀ d₁ → d₁.dual = d₁ →
      (∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → ρ.im ≠ 0 →
        c / logAnCond d₀ d₁ d₂ H ρ.im ≤ 1 - ρ.re) ∧
      (∀ ρ ρ' : ℂ, d₁.entireCompletion ρ = 0 → d₁.entireCompletion ρ' = 0 →
        ρ.im = 0 → ρ'.im = 0 →
        1 - ρ.re < c / logAnCond d₀ d₁ d₂ H 0 → 1 - ρ'.re < c / logAnCond d₀ d₁ d₂ H 0 →
        ρ = ρ' ∧ zmult d₁ ρ = 1) := by
  obtain ⟨C, hC, hLan⟩ := exists_landauBound
  refine ⟨1 / (200 * (6 + 4 * C)), by positivity, ?_⟩
  intro d₀ d₁ d₂ H hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ hP₂ h341 h11 hdual
  have hKpos : 0 < 6 + 4 * C := by linarith

  have hbox : ∀ (t : ℝ) (ρ : ℂ), d₁.entireCompletion ρ = 0 →
      1 - ρ.re < 1 / (200 * (6 + 4 * C)) / logAnCond d₀ d₁ d₂ H t →
      (1 - ρ.re) * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H t) < 1 / 200 := by
    intro t ρ hρ hcon
    have hL1 : 1 ≤ logAnCond d₀ d₁ d₂ H t := one_le_logAnCond hd₀ hH0 _
    have hβ := hd₁.re_mem_Ioo hρ
    have hEK : 4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H t ≤
        (6 + 4 * C) * logAnCond d₀ d₁ d₂ H t := by nlinarith
    have h1 : (1 - ρ.re) * logAnCond d₀ d₁ d₂ H t < 1 / (200 * (6 + 4 * C)) := by
      rwa [lt_div_iff₀ (by linarith)] at hcon
    have h2 := mul_le_mul_of_nonneg_left hEK (by linarith [hβ.2] : (0 : ℝ) ≤ 1 - ρ.re)
    have h3 : (1 - ρ.re) * ((6 + 4 * C) * logAnCond d₀ d₁ d₂ H t) < 1 / 200 := by
      have : (1 - ρ.re) * ((6 + 4 * C) * logAnCond d₀ d₁ d₂ H t) =
          (6 + 4 * C) * ((1 - ρ.re) * logAnCond d₀ d₁ d₂ H t) := by ring
      rw [this]
      calc (6 + 4 * C) * ((1 - ρ.re) * logAnCond d₀ d₁ d₂ H t)
          < (6 + 4 * C) * (1 / (200 * (6 + 4 * C))) := mul_lt_mul_of_pos_left h1 hKpos
        _ = 1 / 200 := by field_simp
    linarith
  have hconj : ∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → d₁.entireCompletion (conj ρ) = 0 := by
    intro ρ hρ
    have h := hd₁.mero.dual_entireCompletion (conj ρ)
    rw [hdual, Complex.conj_conj, hρ, map_zero] at h
    exact h
  refine ⟨fun ρ hρ hγ ↦ ?_, fun ρ ρ' hρ hρ' hγ hγ' hb hb' ↦ ?_⟩
  · set L := logAnCond d₀ d₁ d₂ H ρ.im with hLdef
    set E := 4 + (2 + 4 * C) * L with hEdef
    have hL1 : 1 ≤ L := one_le_logAnCond hd₀ hH0 _
    have hEpos : 0 < E := by nlinarith
    by_cases hbig : 1 / 25 ≤ |ρ.im| * E
    ·
      refine core341 hC.le hLan hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ h341 hρ ?_
      set η : ℝ := 1 / (50 * E) with hηdef
      have hηpos : 0 < η := by positivity
      have hs : 1 < ((((1 + η : ℝ) : ℂ) + 2 * (ρ.im : ℂ) * I)).re := by simp; linarith
      refine (poleSum_le hP₂ hs).trans ?_
      have h0 : (((((1 + η : ℝ) : ℂ) + 2 * (ρ.im : ℂ) * I))⁻¹).re ≤ 1 :=
        re_inv_le_one (by simp; linarith)
      have hw : (((1 + η : ℝ) : ℂ) + 2 * (ρ.im : ℂ) * I) - 1 =
          ((η : ℂ) + 2 * (ρ.im : ℂ) * I) := by push_cast; ring
      have hwre : ((η : ℂ) + 2 * (ρ.im : ℂ) * I).re = η := by simp
      have hwim : ((η : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
      have h1 := re_inv_le_of_im (w := (η : ℂ) + 2 * (ρ.im : ℂ) * I) (by rw [hwre]; exact hηpos.le)
        (by rw [hwim]; exact mul_ne_zero two_ne_zero hγ)
      rw [hwre, hwim] at h1
      rw [hw]

      have hγE : (1 / 25) ^ 2 ≤ (|ρ.im| * E) ^ 2 := by
        have : (0 : ℝ) ≤ 1 / 25 := by norm_num
        exact pow_le_pow_left₀ this hbig 2
      have hsq : (2 * ρ.im) ^ 2 = 4 * |ρ.im| ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      have hγpos : 0 < |ρ.im| := abs_pos.mpr hγ
      have h2 : η / (2 * ρ.im) ^ 2 ≤ 25 / 8 * E := by
        rw [hsq, div_le_iff₀ (by positivity), hηdef]
        rw [div_le_iff₀ (by positivity)]
        have : (|ρ.im| * E) ^ 2 = |ρ.im| ^ 2 * E ^ 2 := by ring
        nlinarith
      have hηeq : (1 + η : ℝ) = 1 + 1 / (50 * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H ρ.im)) := by
        rw [hηdef, hEdef, hLdef]
      linarith
    ·
      push_neg at hbig
      by_contra hcon
      push_neg at hcon
      have hb := hbox ρ.im ρ hρ hcon
      have hne : conj ρ ≠ ρ := by
        intro h
        apply hγ
        have := congrArg Complex.im h
        simp at this
        linarith
      classical
      refine pair_core hC.le hLan hH0 hd₀ hd₁ hH₀ hH₁ hP₀ hP₁ h11 (d₂ := d₂) ρ.im {conj ρ, ρ} ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · refine ⟨hconj ρ hρ, ?_, ?_⟩
          · simpa using hb
          · simpa using hbig
        · rw [Finset.mem_singleton.mp hz]
          exact ⟨hρ, hb, hbig⟩
      · rw [Finset.sum_pair hne]
        have := hd₁.one_le_zmult hρ
        have := hd₁.one_le_zmult (hconj ρ hρ)
        omega
  ·
    have hE := hbox 0 ρ hρ hb
    have hE' := hbox 0 ρ' hρ' hb'
    have hgE : |ρ.im| * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H 0) < 1 / 25 := by
      rw [hγ]; simp
    have hgE' : |ρ'.im| * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H 0) < 1 / 25 := by
      rw [hγ']; simp
    classical
    have hm1 := hd₁.one_le_zmult hρ
    by_cases hne : ρ = ρ'
    · refine ⟨hne, ?_⟩
      by_contra h1
      refine pair_core hC.le hLan hH0 hd₀ hd₁ hH₀ hH₁ hP₀ hP₁ h11 (d₂ := d₂) 0 {ρ} ?_ ?_
      · intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact ⟨hρ, hE, hgE⟩
      · rw [Finset.sum_singleton]; omega
    · exfalso
      refine pair_core hC.le hLan hH0 hd₀ hd₁ hH₀ hH₁ hP₀ hP₁ h11 (d₂ := d₂) 0 {ρ, ρ'} ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hρ, hE, hgE⟩
        · rw [Finset.mem_singleton.mp hz]
          exact ⟨hρ', hE', hgE'⟩
      · rw [Finset.sum_pair hne]
        have := hd₁.one_le_zmult hρ'
        omega

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.GrossenPNTBase
section
open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

noncomputable def ppN (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℕ :=
  Ideal.absNorm pe.1.asIdeal ^ (pe.2 + 1)

noncomputable def ppC (w : MultiplicativeIdealWeight K)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) * w pe.1.asIdeal ^ (pe.2 + 1)

theorem ppN_two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

theorem ppN_pos (pe : HeightOneSpectrum (𝓞 K) × ℕ) : 0 < ppN pe :=
  pow_pos (lt_of_lt_of_le (by norm_num) (ppN_two_le_absNorm pe.1)) _

theorem absNorm_le_ppN (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    Ideal.absNorm pe.1.asIdeal ≤ ppN pe := by
  unfold ppN
  exact Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem two_pow_le_ppN (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    2 ^ (pe.2 + 1) ≤ ppN pe := by
  unfold ppN
  exact Nat.pow_le_pow_left (ppN_two_le_absNorm pe.1) _

theorem finite_ppN_le (N : ℕ) :
    {pe : HeightOneSpectrum (𝓞 K) × ℕ | ppN pe ≤ N}.Finite := by
  have hS : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le (R := 𝓞 K) N
  have hinj : Function.Injective
      (fun pe : HeightOneSpectrum (𝓞 K) × ℕ => (pe.1.asIdeal, pe.2)) := by
    intro pe pe' h
    have h1 : pe.1.asIdeal = pe'.1.asIdeal := (Prod.mk.inj h).1
    have h2 : pe.2 = pe'.2 := (Prod.mk.inj h).2
    exact Prod.ext (HeightOneSpectrum.ext h1) h2
  refine ((hS.prod (Set.finite_Iio N)).preimage (hinj.injOn)).subset ?_
  intro pe hpe
  have hpe' : ppN pe ≤ N := hpe
  refine Set.mem_preimage.mpr (Set.mem_prod.mpr ⟨?_, ?_⟩)
  · exact (absNorm_le_ppN pe).trans hpe'
  · have h1 := two_pow_le_ppN pe
    have h2 : pe.2 + 1 < 2 ^ (pe.2 + 1) := Nat.lt_two_pow_self
    show pe.2 < N
    omega

noncomputable def ppS (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K) × ℕ) :=
  (finite_ppN_le (K := K) N).toFinset

theorem mem_ppS {N : ℕ} {pe : HeightOneSpectrum (𝓞 K) × ℕ} :
    pe ∈ ppS K N ↔ ppN pe ≤ N := by
  unfold ppS
  rw [Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem ppS_mono {M N : ℕ} (h : M ≤ N) : ppS K M ⊆ ppS K N :=
  fun _ hpe => mem_ppS.mpr ((mem_ppS.mp hpe).trans h)

theorem ppS_zero : ppS K 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun pe hpe => ?_
  have := mem_ppS.mp hpe
  have := ppN_pos pe
  omega

noncomputable def ppSum (w : MultiplicativeIdealWeight K) (N : ℕ) : ℂ :=
  ∑ pe ∈ ppS K N, ppC w pe

theorem ppSum_zero (w : MultiplicativeIdealWeight K) : ppSum w 0 = 0 := by
  unfold ppSum
  rw [ppS_zero, Finset.sum_empty]

theorem norm_ppC_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppC w.1 pe‖ ≤ Real.log (ppN pe) := by
  unfold ppC
  have hl : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) := Real.log_natCast_nonneg _
  rw [norm_mul, norm_pow, ← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hl]
  have h1 : ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (w.norm_le_one _)
  have h2 : Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ Real.log (ppN pe) :=
    Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by norm_num) (ppN_two_le_absNorm pe.1))
      (by exact_mod_cast absNorm_le_ppN pe)
  calc Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1)
      ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hl
    _ ≤ Real.log (ppN pe) := by rw [mul_one]; exact h2

theorem sum_ppS_succ (c : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ pe ∈ ppS K (N + 1), c pe * f (ppN pe) =
      (∑ pe ∈ ppS K N, c pe * f (ppN pe)) +
        f (N + 1) * ((∑ pe ∈ ppS K (N + 1), c pe) - ∑ pe ∈ ppS K N, c pe) := by
  classical
  have hsub : ppS K N ⊆ ppS K (N + 1) := ppS_mono (Nat.le_succ N)
  have h1 := Finset.sum_sdiff (f := fun pe => c pe * f (ppN pe)) hsub
  have h2 := Finset.sum_sdiff (f := c) hsub
  have h3 : ∑ pe ∈ ppS K (N + 1) \ ppS K N, c pe * f (ppN pe) =
      f (N + 1) * ∑ pe ∈ ppS K (N + 1) \ ppS K N, c pe := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pe hpe => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hpe
    have ha' := mem_ppS.mp ha
    have hb' : ¬ ppN pe ≤ N := fun h => hb (mem_ppS.mpr h)
    have he : ppN pe = N + 1 := by omega
    rw [he, mul_comm]
  rw [← h1, ← h2, h3]
  ring

theorem sum_ppS_mul_eq_abel (c : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ pe ∈ ppS K N, c pe * f (ppN pe) =
      f N * (∑ pe ∈ ppS K N, c pe) -
        ∑ j ∈ Finset.range N, (f (j + 1) - f j) * ∑ pe ∈ ppS K j, c pe := by
  induction N with
  | zero => simp [ppS_zero]
  | succ N ih =>
    rw [sum_ppS_succ, ih, Finset.sum_range_succ]
    ring

theorem sum_Icc_eq_abel (f : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j =
      f N * (N : ℂ) - ∑ j ∈ Finset.range N, (f (j + 1) - f j) * (j : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]
    push_cast
    ring

structure CardFor (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData) (H D : ℝ) (q : ℕ) :
    Prop where
  coeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction
  std : StandardL d
  shift : ShiftBound d H
  deg : (d.degree : ℝ) ≤ D
  cond : ((d.conductor : ℕ) : ℝ) ≤ D * (q : ℝ) ^ D

structure ZetaCard (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData) (D : ℝ) : Prop where
  one : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1
  coeff : d₀.coeff = normCoeff K w₀.1.toIdealArithmeticFunction
  std : StandardL d₀
  shift : ShiftBound d₀ D
  poles : PolesInZeroOne d₀

def GenericPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D A B : ℝ), 1 ≤ D → 0 < A → 0 < B →
    ∀ (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D →
      ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
        ∀ S : ℝ, 0 ≤ S → S ≤ Real.log x ^ B →
          ∀ (w₁ w₂ : UnitaryIdealWeight K) (d₁ d₂ : AnalyticLFunctionData),
            (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 →
              w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) →
            CardFor w₁ d₁ (D * (S + 1)) D q → CardFor w₂ d₂ (D * (S + 1)) D q →
            d₁.polarOrder = 0 → d₂.polarOrder = 0 →
              ‖ppSum w₁.1 ⌊x⌋₊‖ ≤ C * x * Real.log x ^ (-A)

def RealPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D A B : ℝ), 1 ≤ D → 0 < A → 0 < B →
    ∀ (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D →
      ∀ sg : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < sg ε) →
        ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
          ∀ (w₁ : UnitaryIdealWeight K) (d₁ : AnalyticLFunctionData),
            (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 → w₁.1 P.asIdeal ^ 2 = 1) →
            CardFor w₁ d₁ D D q → d₁.polarOrder = 0 → d₁.dual = d₁ →
            (∀ ε : ℝ, 0 < ε → ∀ β : ℝ, d₁.entireCompletion (β : ℂ) = 0 →
              β ≤ 1 - sg ε * (q : ℝ) ^ (-ε)) →
              ‖ppSum w₁.1 ⌊x⌋₊‖ ≤ C * x * Real.log x ^ (-A)

def TrivialPsi : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : UnitaryIdealWeight K) (N : ℕ), ‖ppSum w.1 N‖ ≤ C * N * (1 + Real.log N)

def WeightPNT : Prop := GenericPNT ∧ RealPNT ∧ TrivialPsi

def DedekindPsi : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w₀ : UnitaryIdealWeight K),
    (∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1) → ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ C * x * Real.log x ^ (-A)

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.GrossenPNTNum
section
namespace ManinKP.Kai

theorem exists_log_le_sqrt (a b : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → a + b * Real.log L ≤ Real.sqrt L / 2 := by
  set T : ℝ := 2 * |a| + 8 * |b| + 1 with hT
  have hT1 : 1 ≤ T := by
    have := abs_nonneg a; have := abs_nonneg b; linarith
  refine ⟨T ^ 4, one_le_pow₀ hT1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (one_le_pow₀ hT1).trans hL
  have hL0 : 0 < L := by linarith
  set u : ℝ := L ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hu4 : u ^ 4 = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have huT : T ≤ u := by
    by_contra h
    push Not at h
    have h4 : u ^ 4 < T ^ 4 := pow_lt_pow_left₀ h hu0 (by norm_num)
    linarith
  have hsq : Real.sqrt L = u * u := by
    rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_add hL0]
    norm_num
  have hlog : Real.log L ≤ 4 * u := by
    have h := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have h' : L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * u := by rw [hu]; ring
    linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hb : b * Real.log L ≤ |b| * (4 * u) :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) hlog0).trans
      (mul_le_mul_of_nonneg_left hlog (abs_nonneg b))
  have ha : a ≤ |a| := le_abs_self a
  have hu1 : 1 ≤ u := hT1.trans huT
  have h1 : T * u ≤ u * u := mul_le_mul_of_nonneg_right huT hu0
  have h2 : 2 * |a| ≤ 2 * |a| * u := by
    have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ 2 * |a|)
    linarith
  rw [hsq]
  have h3 : T * u = 2 * |a| * u + 8 * |b| * u + u := by rw [hT]; ring
  nlinarith

theorem exists_exp_sqrt_le (κ m A : ℝ) (hκ : 0 < κ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (Real.sqrt L / 2 + m) * L * Real.exp (-κ * Real.sqrt L) ≤ L ^ (-A) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * A + 3) κ hκ).comp
    Real.tendsto_sqrt_atTop
  have hm : (0 : ℝ) < 1 / (1 + |m|) := by positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hm))
  refine ⟨max a 1, le_max_right _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hP := ha L ((le_max_left _ _).trans hL)
  simp only [Function.comp_apply] at hP
  set y : ℝ := Real.sqrt L with hy
  have hy1 : 1 ≤ y := by
    rw [hy]; exact Real.one_le_sqrt.mpr hL1
  have hpow : y ^ (2 * A + 3) = L ^ A * (L * y) := by
    rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le,
      show (1 / 2 : ℝ) * (2 * A + 3) = A + (1 + 1 / 2) by ring,
      Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  rw [hpow] at hP
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hE : 0 < Real.exp (-κ * y) := Real.exp_pos _
  rw [Real.rpow_neg hL0.le, ← one_div, le_div_iff₀ hLA]
  have hP' : L ^ A * (L * y) * Real.exp (-κ * y) * (1 + |m|) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hP
  have h1 : y / 2 + m ≤ (1 + |m|) * y := by
    have := le_abs_self m
    have := abs_nonneg m
    nlinarith
  have h2 : 0 ≤ L * Real.exp (-κ * y) * L ^ A := by positivity
  calc (y / 2 + m) * L * Real.exp (-κ * y) * L ^ A
      = (y / 2 + m) * (L * Real.exp (-κ * y) * L ^ A) := by ring
    _ ≤ (1 + |m|) * y * (L * Real.exp (-κ * y) * L ^ A) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = L ^ A * (L * y) * Real.exp (-κ * y) * (1 + |m|) := by ring
    _ ≤ 1 := hP'.le

end ManinKP.Kai
end


-- Mathproof.Manin72Full.Kai.ExplicitFormulaKernel
section
open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real

namespace ManinKP.Kai

structure SmoothWeight (w : ℝ → ℂ) (b B : ℝ) : Prop where
  cont : Continuous w
  supp : ∀ y : ℝ, y ∉ Set.Icc (1 / 2) b → w y = 0
  decay : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖mellin w s‖ ≤ B / (1 + |s.im|) ^ 4

theorem cpow_eq_exp {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp ((Real.log y : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]

theorem one_add_sq_le_pow_four (t : ℝ) : 1 + t ^ 2 ≤ (1 + |t|) ^ 4 := by
  have ha := abs_nonneg t
  have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [h2]
  nlinarith [pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4]

theorem sq_mul_one_add_sq_le_pow_four (t : ℝ) :
    (1 + |t|) ^ 2 * (1 + t ^ 2) ≤ (1 + |t|) ^ 4 := by
  have ha := abs_nonneg t
  have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [h2]
  nlinarith [pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4]

theorem div_pow_four_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    B / (1 + |t|) ^ 4 ≤ B * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hB (by positivity) (one_add_sq_le_pow_four t)

theorem sq_mul_div_pow_four_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    (1 + |t|) ^ 2 * (B / (1 + |t|) ^ 4) ≤ B * (1 + t ^ 2)⁻¹ := by
  have ha := abs_nonneg t
  have h1 : (0 : ℝ) < (1 + |t|) ^ 4 := by positivity
  have h2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ h1 h2]
  have := sq_mul_one_add_sq_le_pow_four t
  nlinarith [mul_le_mul_of_nonneg_left this hB]

theorem integrable_of_le_inv_one_add_sq {f : ℝ → ℂ} (hf : Continuous f) {A : ℝ}
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) : Integrable f :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul A) hf.aestronglyMeasurable
    (Eventually.of_forall h)

theorem norm_integral_le_of_le_inv_one_add_sq {f : ℝ → ℂ} {A : ℝ}
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) : ‖∫ t : ℝ, f t‖ ≤ A * π := by
  have := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul A)
    (Eventually.of_forall h)
  rwa [integral_const_mul, integral_univ_inv_one_add_sq] at this

theorem continuous_vline (σ : ℂ) : Continuous fun t : ℝ ↦ σ + (t : ℂ) * I := by
  fun_prop

theorem inv_lt_half {x : ℝ} (hx : 2 < x) : x⁻¹ < 1 / 2 := by
  rw [inv_lt_comm₀ (by linarith) (by norm_num)]
  norm_num
  exact hx

theorem inv_cpow_neg {x : ℝ} (hx0 : 0 < x) (z : ℂ) : ((x⁻¹ : ℝ) : ℂ) ^ (-z) = (x : ℂ) ^ z := by
  rw [cpow_eq_exp (inv_pos.mpr hx0), cpow_eq_exp hx0, Real.log_inv, Complex.ofReal_neg]
  congr 1
  ring

theorem norm_cpow_two_line {x : ℝ} (hx0 : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ ((2 : ℂ) + t * I)‖ = x ^ (2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp

namespace SmoothWeight

variable {w : ℝ → ℂ} {b B : ℝ}

theorem B_nonneg (hw : SmoothWeight w b B) : 0 ≤ B := by
  have h := hw.decay 0 (by simp) (by simp)
  simp only [zero_im, abs_zero, add_zero, one_pow, div_one] at h
  exact (norm_nonneg _).trans h

theorem mellinConvergent (hw : SmoothWeight w b B) (s : ℂ) : MellinConvergent w s := by
  have hsupp : Function.support (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • w t) ⊆ Icc (1 / 2) b := by
    intro t ht
    by_contra hmem
    exact ht (by show (t : ℂ) ^ (s - 1) • w t = 0; rw [hw.supp t hmem, smul_zero])
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • w t) (Icc (1 / 2) b) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Icc (1 / 2) b) := fun t ht ↦ by
      have ht0 : t ≠ 0 := (lt_of_lt_of_le (by norm_num) ht.1).ne'
      exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0)).continuousWithinAt
    exact h1.smul hw.cont.continuousOn
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • w t) (Icc (1 / 2) b) :=
    hcont.integrableOn_compact isCompact_Icc
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp hint).integrableOn

theorem differentiable_mellin (hw : SmoothWeight w b B) : Differentiable ℂ (mellin w) := by
  intro s
  have htop : w =O[atTop] (fun t : ℝ ↦ t ^ (-(s.re + 1))) := by
    have h0 : w =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
      filter_upwards [eventually_gt_atTop b] with t ht
      exact hw.supp t (fun h ↦ absurd h.2 (not_le.mpr ht))
    exact h0.trans_isBigO (isBigO_zero _ _)
  have hbot : w =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(s.re - 1))) := by
    have h0 : w =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℂ) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 2 := eventually_lt_nhds (by norm_num)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      exact hw.supp t (fun h ↦ absurd h.1 (not_le.mpr ht))
    exact h0.trans_isBigO (isBigO_zero _ _)
  exact mellin_differentiableAt_of_isBigO_rpow (hw.cont.locallyIntegrable.locallyIntegrableOn _)
    htop (by linarith) hbot (by linarith)

theorem continuous_mellin_vline (hw : SmoothWeight w b B) (σ : ℂ) :
    Continuous fun t : ℝ ↦ mellin w (σ + t * I) :=
  hw.differentiable_mellin.continuous.comp (continuous_vline σ)

theorem norm_mellin_le (hw : SmoothWeight w b B) {s : ℂ} (h0 : 0 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖mellin w s‖ ≤ B * (1 + s.im ^ 2)⁻¹ :=
  (hw.decay s h0 h2).trans (div_pow_four_le hw.B_nonneg _)

theorem norm_mellin_line_le (hw : SmoothWeight w b B) (t : ℝ) :
    ‖mellin w (2 + t * I)‖ ≤ B * (1 + t ^ 2)⁻¹ := by
  have h := hw.norm_mellin_le (s := 2 + t * I) (by simp) (by simp)
  simpa using h

theorem integrable_vertical (hw : SmoothWeight w b B) :
    Integrable (fun t : ℝ ↦ mellin w (2 + t * I)) :=
  integrable_of_le_inv_one_add_sq (hw.continuous_mellin_vline 2) hw.norm_mellin_line_le

theorem inversion (hw : SmoothWeight w b B) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I) = 2 * π * w y := by
  have hvi : Complex.VerticalIntegrable (mellin w) 2 := by
    unfold Complex.VerticalIntegrable
    simpa using hw.integrable_vertical
  have h := mellinInv_mellin_eq 2 w hy (hw.mellinConvergent _) hvi hw.cont.continuousAt
  simp only [mellinInv, Complex.ofReal_ofNat, smul_eq_mul, Complex.real_smul] at h
  generalize (∫ t : ℝ, (y : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I)) = J at h ⊢
  rw [← h]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem continuous_kernel (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) :
    Continuous fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) := by
  have h1 : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) :=
    (continuous_vline 2).const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
  exact h1.mul (hw.continuous_mellin_vline 2)

theorem norm_kernel_le (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)‖ ≤ x ^ (2 : ℝ) * (B / (1 + |t|) ^ 4) := by
  rw [norm_mul, norm_cpow_two_line hx0]
  have h := hw.decay (2 + t * I) (by simp) (by simp)
  have him : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [him] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem norm_kernel_le' (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)‖ ≤ x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹ := by
  refine (hw.norm_kernel_le hx0 t).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (div_pow_four_le hw.B_nonneg t) (by positivity)

theorem integrable_kernel (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) :
    Integrable fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) :=
  integrable_of_le_inv_one_add_sq (hw.continuous_kernel hx0) (hw.norm_kernel_le' hx0)

theorem integral_kernel_eq_zero (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) :
    ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) = 0 := by
  have hx0 : 0 < x := by linarith
  have h := hw.inversion (inv_pos.mpr hx0)
  rw [hw.supp _ (fun h ↦ absurd h.1 (not_le.mpr (inv_lt_half hx))), mul_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  show (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) =
    ((x⁻¹ : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I)
  rw [inv_cpow_neg hx0]

theorem integrable_kernel_inv (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) {z : ℂ}
    (hz : z.re < 2) :
    Integrable fun t : ℝ ↦
      (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹ := by
  have hne : ∀ t : ℝ, (2 : ℂ) + t * I - z ≠ 0 := fun t h ↦ by
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hc : Continuous fun t : ℝ ↦ ((2 : ℂ) + t * I - z)⁻¹ :=
    ((continuous_vline 2).sub continuous_const).inv₀ hne
  refine integrable_of_le_inv_one_add_sq ((hw.continuous_kernel hx0).mul hc)
    (A := x ^ (2 : ℝ) * B * (2 - z.re)⁻¹) fun t ↦ ?_
  rw [norm_mul, norm_inv]
  have h1 := hw.norm_kernel_le' hx0 t
  have h2 : 2 - z.re ≤ ‖(2 : ℂ) + t * I - z‖ := by
    have h' := Complex.re_le_norm ((2 : ℂ) + t * I - z)
    have e : ((2 : ℂ) + t * I - z).re = 2 - z.re := by simp
    rwa [e] at h'
  have h3 : ‖(2 : ℂ) + t * I - z‖⁻¹ ≤ (2 - z.re)⁻¹ := inv_anti₀ (by linarith) h2
  calc ‖(x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)‖ * ‖(2 : ℂ) + t * I - z‖⁻¹
      ≤ (x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹) * (2 - z.re)⁻¹ :=
        mul_le_mul h1 h3 (by positivity) ((norm_nonneg _).trans h1)
    _ = x ^ (2 : ℝ) * B * (2 - z.re)⁻¹ * (1 + t ^ 2)⁻¹ := by ring

theorem inv_sub_eq_integral {s z : ℂ} (h : z.re < s.re) :
    (s - z)⁻¹ = ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - s - 1)) := by
  have hcongr : ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - s - 1)) =
      ∫ v : ℝ in Ioi 1, (v : ℂ) ^ (z - s - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦
      (cpow_eq_exp (lt_trans one_pos hv) _).symm
  have ha : (z - s - 1).re < -1 := by simp; linarith
  rw [hcongr, integral_Ioi_cpow_of_lt ha one_pos, Complex.ofReal_one, Complex.one_cpow]
  have e : z - s - 1 + 1 = -(s - z) := by ring
  rw [e, neg_div_neg_eq, one_div]

theorem kernel_identity (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) {z : ℂ} (hz : z.re < 2) :
    ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹ =
      2 * π * ((x : ℂ) ^ z * mellin w z) := by
  have hx0 : 0 < x := by linarith
  set ℓ : ℂ := (Real.log x : ℂ) with hℓ

  set f : ℝ → ℝ → ℂ := fun t v ↦
    Complex.exp (ℓ * (2 + t * I)) * mellin w (2 + t * I) *
      Complex.exp ((Real.log v : ℂ) * (z - (2 + t * I) - 1)) with hf

  have hstep1 : ∀ t : ℝ,
      (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹ =
        ∫ v : ℝ in Ioi 1, f t v := by
    intro t
    rw [inv_sub_eq_integral (s := 2 + t * I) (z := z) (by simpa using hz), cpow_eq_exp hx0,
      ← integral_const_mul]

  have hWm : Measurable fun p : ℝ × ℝ ↦ mellin w (2 + (p.1 : ℂ) * I) :=
    (hw.continuous_mellin_vline 2).measurable.comp measurable_fst
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ Complex.exp (ℓ * (2 + (p.1 : ℂ) * I)) := by fun_prop
    have h3 : Measurable fun p : ℝ × ℝ ↦
        Complex.exp ((Real.log p.2 : ℂ) * (z - (2 + (p.1 : ℂ) * I) - 1)) := by fun_prop
    exact (h1.mul hWm).mul h3
  have hmeas : (volume : Measure ℝ).prod (volume.restrict (Ioi (1 : ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi (1 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (Function.uncurry f)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    have hg1 : Integrable (fun t : ℝ ↦ x ^ (2 : ℝ) * (B * (1 + t ^ 2)⁻¹)) :=
      (integrable_inv_one_add_sq.const_mul B).const_mul _
    have hg2 : Integrable (fun v : ℝ ↦ v ^ (z.re - 3)) (volume.restrict (Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine Integrable.mono' (hg1.mul_prod hg2) hfm.aestronglyMeasurable ?_
    rw [hmeas, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hv : 0 < p.2 := lt_trans one_pos hp.2
    simp only [Function.uncurry, hf, norm_mul, Complex.norm_exp]
    have e1 : (ℓ * (2 + (p.1 : ℂ) * I)).re = Real.log x * 2 := by simp [hℓ]
    have e3 : ((Real.log p.2 : ℂ) * (z - (2 + (p.1 : ℂ) * I) - 1)).re =
        Real.log p.2 * (z.re - 3) := by
      have e : (z - (2 + (p.1 : ℂ) * I) - 1).re = z.re - 3 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re]
        ring
      rw [Complex.re_ofReal_mul, e]
    rw [e1, e3]
    have h1 : Real.exp (Real.log x * 2) = x ^ (2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]
    have h3 : Real.exp (Real.log p.2 * (z.re - 3)) = p.2 ^ (z.re - 3) := by
      rw [Real.rpow_def_of_pos hv]
    rw [h1, h3]
    have hW := hw.norm_mellin_line_le p.1
    have hx2 : (0 : ℝ) ≤ x ^ (2 : ℝ) := by positivity
    have hv3 : (0 : ℝ) ≤ p.2 ^ (z.re - 3) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hx2) hv3

  have hstep3 : ∀ v : ℝ, v ∈ Ioi (1 : ℝ) →
      ∫ t : ℝ, f t v =
        Complex.exp ((Real.log v : ℂ) * (z - 1)) * (2 * π * w (x⁻¹ * v)) := by
    intro v hv
    have hv0 : 0 < v := lt_trans one_pos hv
    have hy : 0 < x⁻¹ * v := by positivity
    rw [← hw.inversion hy, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hf]
    rw [cpow_eq_exp hy, Real.log_mul (inv_ne_zero hx0.ne') hv0.ne', Real.log_inv,
      Complex.ofReal_add, Complex.ofReal_neg, ← hℓ]
    have e : Complex.exp (ℓ * (2 + (t : ℂ) * I)) *
        Complex.exp ((Real.log v : ℂ) * (z - (2 + (t : ℂ) * I) - 1)) =
        Complex.exp ((Real.log v : ℂ) * (z - 1)) *
          Complex.exp ((-ℓ + (Real.log v : ℂ)) * -(2 + (t : ℂ) * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [mul_right_comm, e]
    ring

  have hstep4 : ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - 1)) *
      (2 * π * w (x⁻¹ * v)) = 2 * π * ((x : ℂ) ^ z * mellin w z) := by
    have hmel := mellin_comp_mul_left w z (inv_pos.mpr hx0)
    have hxz : ((x⁻¹ : ℝ) : ℂ) ^ (-z) = (x : ℂ) ^ z := by
      rw [cpow_eq_exp (inv_pos.mpr hx0), cpow_eq_exp hx0, Real.log_inv, Complex.ofReal_neg]
      congr 1
      ring
    rw [hxz, smul_eq_mul] at hmel
    rw [← hmel]
    unfold mellin
    have hsub : ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (z - 1) • w (x⁻¹ * v) =
        ∫ v : ℝ in Ioi 1, (v : ℂ) ^ (z - 1) • w (x⁻¹ * v) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi zero_le_one) fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := not_lt.mp hv.2
      have hlt : x⁻¹ * v < 1 / 2 := by
        have hxi : x⁻¹ < 1 / 2 := inv_lt_half hx
        have hxi0 : 0 < x⁻¹ := inv_pos.mpr hx0
        nlinarith
      rw [hw.supp _ (fun h ↦ absurd h.1 (not_le.mpr hlt)), smul_zero]
    rw [hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := lt_trans one_pos hv
    simp only [smul_eq_mul]
    rw [cpow_eq_exp hv0]
    ring

  calc ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹
      = ∫ t : ℝ, ∫ v : ℝ in Ioi 1, f t v := integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ v : ℝ in Ioi 1, ∫ t : ℝ, f t v := integral_integral_swap hint
    _ = ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - 1)) * (2 * π * w (x⁻¹ * v)) :=
        setIntegral_congr_fun measurableSet_Ioi hstep3
    _ = 2 * π * ((x : ℂ) ^ z * mellin w z) := hstep4

end SmoothWeight

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.ExplicitFormulaShift
section
open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace ManinKP.Kai

theorem integral_vline_eq_of_bound {f : ℂ → ℂ} {a b A : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ A * (1 + s.im ^ 2)⁻¹) :
    ∫ t : ℝ, f ((a : ℂ) + t * I) = ∫ t : ℝ, f ((b : ℂ) + t * I) := by
  have hmem : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ,
      ((σ : ℂ) + t * I) ∈ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := fun σ h1 h2 t ↦ by
    simp [h1, h2]
  have hcont : ∀ σ : ℝ, a ≤ σ → σ ≤ b → Continuous fun t : ℝ ↦ f ((σ : ℂ) + t * I) :=
    fun σ h1 h2 ↦ hf.continuousOn.comp_continuous (continuous_vline σ) (hmem σ h1 h2)
  have hbdl : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ,
      ‖f ((σ : ℂ) + t * I)‖ ≤ A * (1 + t ^ 2)⁻¹ := fun σ h1 h2 t ↦ by
    have h := hbd ((σ : ℂ) + t * I) (by simp [h1]) (by simp [h2])
    simpa using h
  have hia := integrable_of_le_inv_one_add_sq (hcont a le_rfl hab) (hbdl a le_rfl hab)
  have hib := integrable_of_le_inv_one_add_sq (hcont b hab le_rfl) (hbdl b hab le_rfl)

  have hkey : ∀ T : ℝ, 0 ≤ T →
      ‖(∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) - ∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)‖ ≤
        2 * (b - a) * A * (1 + T ^ 2)⁻¹ := by
    intro T hT
    have hrect : (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) -
        I • (∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) = 0 :=
      integral_boundary_rect_eq_zero_of_differentiableOn f (⟨a, -T⟩ : ℂ) ⟨b, T⟩
        (hf.mono fun s hs ↦ by
          rw [Complex.mem_reProdIm] at hs
          have h1 : s.re ∈ Icc a b := by simpa [uIcc_of_le hab] using hs.1
          exact ⟨h1.1, h1.2⟩)
    have hh : ∀ τ : ℝ, τ ^ 2 = T ^ 2 →
        ‖∫ x : ℝ in a..b, f ((x : ℂ) + (τ : ℂ) * I)‖ ≤ A * (1 + T ^ 2)⁻¹ * |b - a| := by
      intro τ hτ
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hab] at hx
      have h := hbdl x hx.1.le hx.2 τ
      rwa [hτ] at h
    have h1 := hh (-T) (by ring)
    have h2 := hh T rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1 h2
    generalize (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) = Hm at hrect h1
    generalize (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * I)) = Hp at hrect h2
    generalize (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) = Vb at hrect ⊢
    generalize (∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) = Va at hrect ⊢
    simp only [smul_eq_mul] at hrect
    have hD : Vb - Va = I * (Hm - Hp) := by
      linear_combination (-I) * hrect + (Vb - Va) * Complex.I_mul_I
    rw [hD, norm_mul, Complex.norm_I, one_mul]
    have e : 2 * (b - a) * A * (1 + T ^ 2)⁻¹ =
        A * (1 + T ^ 2)⁻¹ * (b - a) + A * (1 + T ^ 2)⁻¹ * (b - a) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hlim : Tendsto (fun T : ℝ ↦ (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) atTop
      (𝓝 ((∫ t : ℝ, f ((b : ℂ) + t * I)) - ∫ t : ℝ, f ((a : ℂ) + t * I))) :=
    (intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id)
  have hzero : Tendsto (fun T : ℝ ↦ (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ 2 * (b - a) * A * (1 + T ^ 2)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with T hT using hkey T hT
    · have h0 : Tendsto (fun T : ℝ ↦ (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa using h0.const_mul (2 * (b - a) * A)
  have h := tendsto_nhds_unique hlim hzero
  exact (sub_eq_zero.mp h).symm

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.ExplicitFormula
section
section

open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

noncomputable def polarPart (d : AnalyticLFunctionData) (s : ℂ) : ℂ :=
  ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)

noncomputable def polarDeg (d : AnalyticLFunctionData) : ℝ :=
  ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ)

theorem norm_polarPart_le {d : AnalyticLFunctionData} (hd : StandardL d) {s : ℂ}
    (hs : 2 ≤ s.re) : ‖polarPart d s‖ ≤ polarDeg d := by
  unfold polarPart polarDeg
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hpre := hd.pole_re p (Finsupp.mem_support_iff.mp hp)
  have hre : 1 ≤ (s - p).re := by simp; linarith
  have hn : 1 ≤ ‖s - p‖ := le_trans hre (Complex.re_le_norm _)
  rw [norm_div, Complex.norm_natCast]
  have := Nat.cast_nonneg (α := ℝ) (d.polarOrder p)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem polarDeg_nonneg (d : AnalyticLFunctionData) : 0 ≤ polarDeg d :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem re_polarPart (d : AnalyticLFunctionData) (s : ℂ) :
    (polarPart d s).re = ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re := by
  unfold polarPart
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

theorem logDeriv_entire_decomp {d : AnalyticLFunctionData} {H : ℝ} (hd : StandardL d)
    (hH : ShiftBound d H) {s : ℂ} (hs : 0 < s.re) (hp : d.polarOrder s = 0)
    (hΛ : d.entireCompletion s ≠ 0) :
    logDeriv d.entireCompletion s =
      polarPart d s + (Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2 + logDeriv d.gammaFactor s +
        logDeriv (lFunction d) s := by
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_shiftBound hH hs
  have hL : lFunction d s ≠ 0 := by
    intro h0
    apply hΛ
    rw [hd.mero.entireCompletion_eq hp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hd.mero hp hγ, h0]
    ring
  exact logDeriv_entireCompletion_eq_add_logDeriv_lFunction hd.mero hp hγ hL

theorem norm_inv_le_three_re {w : ℂ} (hre1 : 1 ≤ w.re) (hn : Complex.normSq w ≤ 9) :
    ‖w⁻¹‖ ≤ 3 * (w⁻¹).re := by
  have hpos : 0 < Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg w.im]
  have hnorm : ‖w‖ ^ 2 = Complex.normSq w := Complex.sq_norm w
  have hw0 : 0 < ‖w‖ := by
    rcases (norm_nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h] at hnorm; simp at hnorm; linarith
  have hw3 : ‖w‖ ≤ 3 := by nlinarith
  rw [norm_inv, Complex.inv_re, ← hnorm]
  rw [inv_le_iff_one_le_mul₀ hw0]
  have hr : 3 * (w.re / ‖w‖ ^ 2) * ‖w‖ = 3 * w.re * ‖w‖ / ‖w‖ ^ 2 := by ring
  rw [hr, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hw3 hw0.le, mul_le_mul_of_nonneg_right hre1 hw0.le]

theorem norm_inv_sub_inv_le {s s₂ ρ : ℂ} (hsre : 1 / 2 ≤ s.re) (hsre2 : s.re ≤ 2)
    (hs₂ : s₂ = 2 + (s.im : ℂ) * I) (hβl : 0 ≤ ρ.re) (hβ : ρ.re ≤ 1)
    (hγ : 1 < |ρ.im - s.im|) :
    ‖(s - ρ)⁻¹ - (s₂ - ρ)⁻¹‖ ≤ 4 * ((s₂ - ρ)⁻¹).re := by
  set u := s - ρ with hu
  set w := s₂ - ρ with hw
  have hwre : w.re = 2 - ρ.re := by simp [hw, hs₂]
  have hwim : w.im = s.im - ρ.im := by simp [hw, hs₂]
  have huim : u.im = s.im - ρ.im := by simp [hu]
  have hg2 : 1 < (s.im - ρ.im) ^ 2 := by
    have : |s.im - ρ.im| = |ρ.im - s.im| := abs_sub_comm _ _
    have h1 : 1 < |s.im - ρ.im| := this ▸ hγ
    have := sq_abs (s.im - ρ.im)
    nlinarith [abs_nonneg (s.im - ρ.im)]

  have hnu2 : (s.im - ρ.im) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, huim]; nlinarith [mul_self_nonneg u.re]
  have hnw2 : ‖w‖ ^ 2 = (2 - ρ.re) ^ 2 + (s.im - ρ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim]; ring
  have hβ0 : 1 ≤ 2 - ρ.re := by linarith
  have hu0 : 0 < ‖u‖ := by
    have : 0 < ‖u‖ ^ 2 := by linarith
    by_contra hle; push Not at hle
    have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg u)
    rw [h0] at this; norm_num at this
  have hw0 : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by rw [hnw2]; positivity
    by_contra hle; push Not at hle
    have h0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
    rw [h0] at this; norm_num at this
  have hune : u ≠ 0 := norm_pos_iff.mp hu0
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0

  have hdiff : u⁻¹ - w⁻¹ = (w - u) / (u * w) := by field_simp
  have hwu : w - u = ((2 - s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hw, hu, hs₂]
  rw [hdiff, hwu, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

  have hrew : (w⁻¹).re = (2 - ρ.re) / ‖w‖ ^ 2 := by
    rw [Complex.inv_re, hwre, Complex.sq_norm]
  rw [hrew]

  have h5 : ‖w‖ ^ 2 ≤ 5 * ‖u‖ ^ 2 := by
    rw [hnw2]
    have : (2 - ρ.re) ^ 2 ≤ 4 := by nlinarith
    nlinarith

  have hkey : (2 - s.re) / (‖u‖ * ‖w‖) ≤ 4 / ‖w‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]

    have hσ : 2 - s.re ≤ 3 / 2 := by linarith
    have h0 : 0 ≤ 2 - s.re := by linarith
    have h1 : (2 - s.re) * ‖w‖ ≤ 4 * ‖u‖ := by
      have hsq : ((2 - s.re) * ‖w‖) ^ 2 ≤ (4 * ‖u‖) ^ 2 := by
        have h94 : (2 - s.re) ^ 2 ≤ 9 / 4 := by nlinarith
        rw [mul_pow, mul_pow]
        calc (2 - s.re) ^ 2 * ‖w‖ ^ 2 ≤ 9 / 4 * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h94 (sq_nonneg _)
          _ ≤ 9 / 4 * (5 * ‖u‖ ^ 2) := by gcongr
          _ ≤ 4 ^ 2 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    nlinarith [norm_nonneg w]
  have hfin : 4 / ‖w‖ ^ 2 ≤ 4 * ((2 - ρ.re) / ‖w‖ ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith
  linarith

end ManinKP.Kai

end

section

open Complex MeasureTheory Set Filter Topology
open TauCeti.LFunctions PaperLib.LSeries
open scoped Real

namespace ManinKP.Kai

noncomputable def lcond (d : AnalyticLFunctionData) (H M : ℝ) : ℝ :=
  Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (H + 5) + polarDeg d + M

noncomputable def poleTerm (d : AnalyticLFunctionData) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * (x : ℂ) ^ p * mellin w p

theorem lcond_nonneg (d : AnalyticLFunctionData) {H M : ℝ} (hH0 : 0 ≤ H) (hM : 0 ≤ M) :
    0 ≤ lcond d H M := by
  have h1 := log_conductor_nonneg d
  have h2 := polarDeg_nonneg d
  have h3 : 0 ≤ (d.degree : ℝ) * Real.log (H + 5) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := one_le_log_add_five hH0; linarith)
  unfold lcond
  linarith

theorem vline_re (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp

theorem vline_im (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp

theorem two_line_re (t : ℝ) : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp

theorem two_line_im (t : ℝ) : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp

theorem differentiableAt_logDeriv {f : ℂ → ℂ} {s : ℂ} (hA : AnalyticAt ℂ f s) (hne : f s ≠ 0) :
    DifferentiableAt ℂ (logDeriv f) s := by
  show DifferentiableAt ℂ (fun z ↦ deriv f z / f z) s
  exact hA.deriv.differentiableAt.div hA.differentiableAt hne

theorem log_shift_le {H : ℝ} (hH0 : 0 ≤ H) (t : ℝ) :
    Real.log (|t| + H + 5) ≤ Real.log (H + 5) * (1 + |t|) := by
  have ha := abs_nonneg t
  have h5 : 1 ≤ Real.log (H + 5) := one_le_log_add_five hH0
  have hpos : (0 : ℝ) < |t| + H + 5 := by linarith
  have hpos1 : (0 : ℝ) < H + 5 := by linarith
  have hpos2 : (0 : ℝ) < 1 + |t| := by linarith
  have h1 : |t| + H + 5 ≤ (H + 5) * (1 + |t|) := by nlinarith
  have h2 : Real.log (|t| + H + 5) ≤ Real.log ((H + 5) * (1 + |t|)) := Real.log_le_log hpos h1
  rw [Real.log_mul hpos1.ne' hpos2.ne'] at h2
  have h3 : Real.log (1 + |t|) ≤ |t| := by
    have := Real.log_le_sub_one_of_pos hpos2
    linarith
  have h4 : |t| ≤ Real.log (H + 5) * |t| := by nlinarith
  linarith

theorem one_add_mul_div_pow_four_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    (1 + |t|) * (B / (1 + |t|) ^ 4) ≤ B * (1 + t ^ 2)⁻¹ := by
  have ha := abs_nonneg t
  have h1 : (1 + |t|) ≤ (1 + |t|) ^ 2 := by nlinarith
  have h2 : 0 ≤ B / (1 + |t|) ^ 4 := by positivity
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (sq_mul_div_pow_four_le hB t)

theorem norm_inv_sub_inv_le_sq {ρ : ℂ} (hβ : ρ.re ≤ 1) (t : ℝ) :
    ‖((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹‖ ≤ (1 + |t|) ^ 2 * ((2 - ρ)⁻¹).re := by
  have ha := abs_nonneg t
  have hv : (2 : ℂ) + t * I - ρ = (2 - ρ) + t * I := by ring
  rw [hv]
  generalize hu : (2 : ℂ) - ρ = u
  have hure : 1 ≤ u.re := by
    rw [← hu]
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith
  have hvre : 1 ≤ (u + (t : ℂ) * I).re := by
    have e : (u + (t : ℂ) * I).re = u.re := by simp
    rw [e]; exact hure
  have hun : 1 ≤ ‖u‖ := hure.trans (Complex.re_le_norm u)
  have hvn : 1 ≤ ‖u + (t : ℂ) * I‖ := hvre.trans (Complex.re_le_norm _)
  have hp : 0 < ‖u‖ := by linarith
  have hq : 0 < ‖u + (t : ℂ) * I‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hp
  have hv0 : u + (t : ℂ) * I ≠ 0 := norm_pos_iff.mp hq
  have hnt : ‖(t : ℂ) * I‖ = |t| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hsub : u - (u + (t : ℂ) * I) = -((t : ℂ) * I) := by ring
  have hnorm : ‖(u + (t : ℂ) * I)⁻¹ - u⁻¹‖ = |t| / (‖u + (t : ℂ) * I‖ * ‖u‖) := by
    rw [inv_sub_inv hv0 hu0, hsub, norm_div, norm_neg, hnt, norm_mul]
  have hre : 1 / ‖u‖ ^ 2 ≤ (u⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right hure (by positivity)
  have htri : ‖u‖ ≤ ‖u + (t : ℂ) * I‖ + |t| := by
    have h := norm_sub_le (u + (t : ℂ) * I) ((t : ℂ) * I)
    have e : u + (t : ℂ) * I - (t : ℂ) * I = u := by ring
    rw [e, hnt] at h
    exact h
  rw [hnorm]
  generalize ‖u + (t : ℂ) * I‖ = q at hvn hq htri ⊢
  generalize ‖u‖ = p at hun hp htri hre ⊢
  have key : |t| * p ≤ (1 + |t|) ^ 2 * q := by
    have h1 : |t| * p ≤ |t| * (q + |t|) := mul_le_mul_of_nonneg_left htri ha
    have h2 : 0 ≤ |t| * |t| * (q - 1) := mul_nonneg (mul_nonneg ha ha) (by linarith)
    have h3 : 0 ≤ |t| * q := mul_nonneg ha hq.le
    nlinarith
  have hfin : |t| / (q * p) ≤ (1 + |t|) ^ 2 * (1 / p ^ 2) := by
    rw [div_le_iff₀ (mul_pos hq hp)]
    have e : (1 + |t|) ^ 2 * (1 / p ^ 2) * (q * p) = (1 + |t|) ^ 2 * q / p := by
      rw [eq_div_iff hp.ne', pow_two p, one_div, mul_inv]
      have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
      calc (1 + |t|) ^ 2 * (p⁻¹ * p⁻¹) * (q * p) * p
          = (1 + |t|) ^ 2 * q * (p⁻¹ * p) * (p⁻¹ * p) := by ring
        _ = (1 + |t|) ^ 2 * q := by rw [hpp, mul_one, mul_one]
    rw [e, le_div_iff₀ hp]
    exact key
  exact hfin.trans (mul_le_mul_of_nonneg_left hre (by positivity))

theorem inv_one_add_sq_le_four_re {ρ : ℂ} (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) :
    1 / (1 + |ρ.im|) ^ 2 ≤ 4 * ((2 - ρ)⁻¹).re := by
  have ha := abs_nonneg ρ.im
  have hre : ((2 : ℂ) - ρ).re = 2 - ρ.re := by simp
  have him : ((2 : ℂ) - ρ).im = -ρ.im := by simp
  rw [Complex.inv_re, Complex.normSq_apply, hre, him]
  have hden : 0 < (2 - ρ.re) * (2 - ρ.re) + -ρ.im * -ρ.im := by nlinarith
  have hq : (0 : ℝ) < (1 + |ρ.im|) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hq hden]
  nlinarith [sq_abs ρ.im, sq_nonneg |ρ.im|, mul_nonneg (show 0 ≤ 1 - ρ.re by linarith)
    (sq_nonneg (1 + |ρ.im|)), mul_nonneg h0 (show 0 ≤ 4 - ρ.re by linarith)]

theorem gamma_term_bound :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), ShiftBound d H → 0 ≤ H →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B → ∀ x : ℝ, 1 ≤ x →
        (Continuous fun t : ℝ ↦ logDeriv d.gammaFactor (2 + t * I)) ∧
        (∀ t : ℝ, ‖logDeriv d.gammaFactor (2 + t * I)‖ ≤
          C * (d.degree : ℝ) * Real.log (H + 5) * (1 + |t|)) ∧
        ‖∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) *
            ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))‖ ≤
          C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x * π := by
  obtain ⟨C₀, hC₀, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨C₀, hC₀, fun d H hH hH0 w b B hw x hx1 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hB := hw.B_nonneg
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  set c : ℝ := C₀ * (d.degree : ℝ) * Real.log (H + 5) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hC₀.le hdeg) hL0
  have hdiffγ : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (logDeriv d.gammaFactor) s := fun s hs ↦
    differentiableAt_logDeriv (d.analyticAt_gammaFactor (gammaFactor_ne_zero_of_shiftBound hH hs))
      (gammaFactor_ne_zero_of_shiftBound hH hs)
  have hγ1 : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv d.gammaFactor s‖ ≤ c * (1 + |s.im|) := by
    intro s h1 h2
    refine (hγb d H hH hH0 s h1 h2).trans ?_
    rw [hc, mul_assoc (C₀ * (d.degree : ℝ))]
    exact mul_le_mul_of_nonneg_left (log_shift_le hH0 s.im) (mul_nonneg hC₀.le hdeg)
  set f : ℂ → ℂ := fun s ↦ logDeriv d.gammaFactor s * ((x : ℂ) ^ s * mellin w s) with hf
  have hfb : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ c * B * x ^ s.re * (1 + s.im ^ 2)⁻¹ := by
    intro s h1 h2
    have hnorm : ‖f s‖ = ‖logDeriv d.gammaFactor s‖ * (x ^ s.re * ‖mellin w s‖) := by
      simp only [hf, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    rw [hnorm]
    have hW := hw.decay s (by linarith) h2
    have hG := hγ1 s h1 h2
    have hxr : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
    have hK := one_add_mul_div_pow_four_le hB s.im
    have ha := abs_nonneg s.im
    calc ‖logDeriv d.gammaFactor s‖ * (x ^ s.re * ‖mellin w s‖)
        ≤ (c * (1 + |s.im|)) * (x ^ s.re * (B / (1 + |s.im|) ^ 4)) :=
          mul_le_mul hG (mul_le_mul_of_nonneg_left hW hxr)
            (mul_nonneg hxr (norm_nonneg _)) (mul_nonneg hc0 (by linarith))
      _ = c * x ^ s.re * ((1 + |s.im|) * (B / (1 + |s.im|) ^ 4)) := by ring
      _ ≤ c * x ^ s.re * (B * (1 + s.im ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hc0 hxr)
      _ = c * B * x ^ s.re * (1 + s.im ^ 2)⁻¹ := by ring
  have hfd : DifferentiableOn ℂ f {s : ℂ | (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ (2 : ℝ)} := fun s hs ↦
    ((hdiffγ s (by linarith [hs.1])).mul
      ((differentiableAt_id.const_cpow (Or.inl hxne)).mul
        (hw.differentiable_mellin s))).differentiableWithinAt
  have hshift := integral_vline_eq_of_bound (f := f) (a := 1 / 2) (b := 2)
    (A := c * B * x ^ (2 : ℝ)) (by norm_num) hfd
    (fun s h1 h2 ↦ (hfb s h1 h2).trans (by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 h2
      have hinv : 0 ≤ (1 + s.im ^ 2)⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (mul_nonneg hc0 hB)) hinv))
  have e2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [e2] at hshift
  refine ⟨?_, ?_, ?_⟩
  · have hco : ContinuousOn (logDeriv d.gammaFactor) {s : ℂ | 0 < s.re} := fun s hs ↦
      (hdiffγ s hs).continuousAt.continuousWithinAt
    exact hco.comp_continuous (continuous_vline 2) fun t ↦ by
      show 0 < ((2 : ℂ) + (t : ℂ) * I).re
      rw [two_line_re]; norm_num
  · intro t
    have h := hγ1 (2 + t * I) (by rw [two_line_re]; norm_num) (by rw [two_line_re])
    rwa [two_line_im] at h
  · have hgoal : ∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) *
        ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
        ∫ t : ℝ, f (((1 / 2 : ℝ) : ℂ) + t * I) := hshift.symm
    rw [hgoal]
    have hbd : ∀ t : ℝ, ‖f (((1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ (c * B * Real.sqrt x) * (1 + t ^ 2)⁻¹ := by
      intro t
      have h := hfb (((1 / 2 : ℝ) : ℂ) + t * I) (by rw [vline_re]) (by rw [vline_re]; norm_num)
      rw [vline_re, vline_im, ← Real.sqrt_eq_rpow] at h
      exact h
    exact norm_integral_le_of_le_inv_one_add_sq hbd

theorem dirichlet_side {lam : ℕ → ℂ} (hsum : LSeriesSummable lam 2) {w : ℝ → ℂ} {b B : ℝ}
    (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) :
    Integrable (fun t : ℝ ↦ LSeries lam (2 + t * I) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) ∧
    ∫ t : ℝ, LSeries lam (2 + t * I) * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
      2 * π * ∑' n : ℕ, lam n * w (n / x) := by
  set K : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) with hK
  have hKc : Continuous K := hw.continuous_kernel hx0
  have hKb : ∀ t, ‖K t‖ ≤ x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹ := hw.norm_kernel_le' hx0
  have hsn : Summable fun n ↦ ‖LSeries.term lam 2 n‖ := Summable.norm hsum
  have hnorm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term lam (2 + t * I) n‖ = ‖LSeries.term lam 2 n‖ := by
    intro n t
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, two_line_re]
    simp
  have htc : ∀ n : ℕ, Continuous fun t : ℝ ↦ LSeries.term lam (2 + t * I) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (fun t : ℝ ↦ LSeries.term lam (2 + t * I) 0) = fun _ ↦ 0 := by
        funext t; simp
      rw [h0]; exact continuous_const
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have h1 : (fun t : ℝ ↦ LSeries.term lam (2 + t * I) n) =
          fun t : ℝ ↦ lam n * (n : ℂ) ^ (-((2 : ℂ) + t * I)) := by
        funext t
        rw [LSeries.term_def, if_neg hn, Complex.cpow_neg, div_eq_mul_inv]
      rw [h1]
      exact continuous_const.mul ((continuous_vline 2).neg.const_cpow (Or.inl hn'))
  have hLc : Continuous fun t : ℝ ↦ LSeries lam (2 + t * I) :=
    continuous_tsum htc hsn fun n t ↦ (hnorm n t).le
  have hLb : ∀ t : ℝ, ‖LSeries lam (2 + t * I)‖ ≤ ∑' n, ‖LSeries.term lam 2 n‖ := by
    intro t
    have h : Summable fun n ↦ ‖LSeries.term lam (2 + t * I) n‖ := by
      simp only [hnorm]; exact hsn
    refine (norm_tsum_le_tsum_norm h).trans (le_of_eq ?_)
    simp only [hnorm]
  refine ⟨integrable_of_le_inv_one_add_sq (hLc.mul hKc)
    (A := (∑' n, ‖LSeries.term lam 2 n‖) * (x ^ (2 : ℝ) * B)) fun t ↦ ?_, ?_⟩
  · show ‖LSeries lam (2 + t * I) * K t‖ ≤ _
    rw [norm_mul]
    calc ‖LSeries lam (2 + t * I)‖ * ‖K t‖
        ≤ (∑' n, ‖LSeries.term lam 2 n‖) * (x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹) :=
          mul_le_mul (hLb t) (hKb t) (norm_nonneg _) (tsum_nonneg fun n ↦ norm_nonneg _)
      _ = (∑' n, ‖LSeries.term lam 2 n‖) * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by ring
  set F : ℕ → ℝ → ℂ := fun n t ↦ LSeries.term lam (2 + t * I) n * K t with hF
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    integrable_of_le_inv_one_add_sq ((htc n).mul hKc)
      (A := ‖LSeries.term lam 2 n‖ * (x ^ (2 : ℝ) * B)) fun t ↦ by
      show ‖LSeries.term lam (2 + t * I) n * K t‖ ≤ _
      rw [norm_mul, hnorm]
      calc ‖LSeries.term lam 2 n‖ * ‖K t‖
          ≤ ‖LSeries.term lam 2 n‖ * (x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (hKb t) (norm_nonneg _)
        _ = ‖LSeries.term lam 2 n‖ * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by ring
  have hFsum : Summable fun n ↦ ∫ t, ‖F n t‖ := by
    have h : (fun n ↦ ∫ t, ‖F n t‖) = fun n ↦ ‖LSeries.term lam 2 n‖ * ∫ t, ‖K t‖ := by
      funext n
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      show ‖LSeries.term lam (2 + t * I) n * K t‖ = _
      rw [norm_mul, hnorm]
    rw [h]
    exact hsn.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFi hFsum
  have hR : ∀ t : ℝ, LSeries lam (2 + t * I) * K t = ∑' n, F n t := fun t ↦ by
    show (∑' n, LSeries.term lam (2 + t * I) n) * K t = ∑' n, LSeries.term lam (2 + t * I) n * K t
    rw [tsum_mul_right]
  have hw0 : w 0 = 0 := hw.supp 0 fun h ↦ by have := h.1; norm_num at this
  have hL : ∀ n : ℕ, ∫ t, F n t = 2 * π * (lam n * w (n / x)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : F 0 = fun _ ↦ 0 := by
        funext t
        show LSeries.term lam (2 + t * I) 0 * K t = 0
        simp
      rw [h0]
      simp [hw0]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hy : 0 < (n : ℝ) / x := div_pos hn0 hx0
      have h1 : ∫ t, F n t = lam n *
          ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        show LSeries.term lam (2 + t * I) n *
            ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
          lam n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I))
        rw [LSeries.term_def, if_neg hn, ← Complex.ofReal_natCast n, cpow_eq_exp hn0,
          cpow_eq_exp hx0, cpow_eq_exp hy, Real.log_div hn0.ne' hx0.ne', Complex.ofReal_sub]
        have e : Complex.exp (((Real.log (n : ℝ) : ℂ) - (Real.log x : ℂ)) *
            -((2 : ℂ) + t * I)) =
            Complex.exp ((Real.log x : ℂ) * ((2 : ℂ) + t * I)) /
              Complex.exp ((Real.log (n : ℝ) : ℂ) * ((2 : ℂ) + t * I)) := by
          rw [← Complex.exp_sub]
          congr 1
          ring
        rw [e]
        ring
      rw [h1, hw.inversion hy]
      ring
  calc ∫ t : ℝ, LSeries lam (2 + t * I) * K t
      = ∫ t : ℝ, ∑' n, F n t := integral_congr_ae (Eventually.of_forall hR)
    _ = ∑' n, ∫ t, F n t := hswap.symm
    _ = ∑' n : ℕ, 2 * π * (lam n * w (n / x)) := tsum_congr hL
    _ = 2 * π * ∑' n : ℕ, lam n * w (n / x) := tsum_mul_left

theorem neg_logDeriv_decomp {d : AnalyticLFunctionData} {H : ℝ} (hd : StandardL d)
    (hH : ShiftBound d H) (t : ℝ) :
    Summable (fun ρ : ℂ ↦ (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) ∧
    -logDeriv (LSeries d.coeff) (2 + t * I) =
      polarPart d (2 + t * I) +
        ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2 - logDeriv d.entireCompletion 2) +
        logDeriv d.gammaFactor (2 + t * I) -
        ∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) := by
  have hsre := two_line_re t
  generalize (2 : ℂ) + (t : ℂ) * I = s at hsre ⊢
  have hp : d.polarOrder s = 0 := by
    by_contra hne
    have := hd.pole_re s hne
    linarith
  have hΛ : d.entireCompletion s ≠ 0 := hd.ne_zero s (by rw [hsre]; norm_num)
  have hΛ2 : d.entireCompletion 2 ≠ 0 := hd.ne_zero 2 (by norm_num)
  have hdec := logDeriv_entire_decomp hd hH (by rw [hsre]; norm_num) hp hΛ
  rw [logDeriv_lFunction_eq_LSeries hd hH (by rw [hsre]; norm_num)] at hdec
  have hEne : d.entireCompletion ≠ 0 := fun h ↦ hΛ (by simp [h])
  obtain ⟨hgsum, hgeq⟩ := logDeriv_sub_logDeriv_hadamard_orderOne
    hd.mero.differentiable_entireCompletion hEne hd.order hΛ hΛ2
  rw [← logDeriv_apply, ← logDeriv_apply] at hgeq
  refine ⟨hgsum, ?_⟩
  have hgeq' : logDeriv d.entireCompletion s - logDeriv d.entireCompletion 2 =
      ∑' ρ : ℂ, (zmult d ρ : ℂ) * ((s - ρ)⁻¹ - (2 - ρ)⁻¹) := hgeq
  rw [← hgeq']
  linear_combination hdec

theorem zero_term_integral {w : ℝ → ℂ} {b B : ℝ} (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x)
    {ρ : ℂ} (hρ : ρ.re < 2) (m : ℂ) :
    Integrable (fun t : ℝ ↦ m * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) ∧
    ∫ t : ℝ, m * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
      2 * π * (m * (x : ℂ) ^ ρ * mellin w ρ) := by
  have hx0 : 0 < x := by linarith
  have h1 := (hw.integrable_kernel_inv hx0 hρ).const_mul m
  have h2 := (hw.integrable_kernel hx0).const_mul (m * (2 - ρ)⁻¹)
  have hfun : (fun t : ℝ ↦ m * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) =
      fun t : ℝ ↦ m * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) *
        ((2 : ℂ) + t * I - ρ)⁻¹) -
        m * (2 - ρ)⁻¹ * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) := by
    funext t; ring
  rw [hfun]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, hw.kernel_identity hx hρ,
    hw.integral_kernel_eq_zero hx]
  ring

theorem pole_side {d : AnalyticLFunctionData} (hd : StandardL d) {w : ℝ → ℂ} {b B : ℝ}
    (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) :
    Integrable (fun t : ℝ ↦ polarPart d (2 + t * I) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) ∧
    ∫ t : ℝ, polarPart d (2 + t * I) * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
      2 * π * poleTerm d w x := by
  have hx0 : 0 < x := by linarith
  have hz : ∀ p ∈ d.polarOrder.support, p.re < 2 := fun p hp ↦ by
    have := hd.pole_re p (Finsupp.mem_support_iff.mp hp)
    linarith
  have hfun : (fun t : ℝ ↦ polarPart d (2 + t * I) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) =
      fun t : ℝ ↦ ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) *
        ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - p)⁻¹) := by
    funext t
    unfold polarPart
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hint : ∀ p ∈ d.polarOrder.support, Integrable fun t : ℝ ↦ (d.polarOrder p : ℂ) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - p)⁻¹) :=
    fun p hp ↦ (hw.integrable_kernel_inv hx0 (hz p hp)).const_mul _
  rw [hfun]
  refine ⟨MeasureTheory.integrable_finsetSum _ hint, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hint]
  unfold poleTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_const_mul, hw.kernel_identity hx (hz p hp)]
  ring

theorem zero_side {d : AnalyticLFunctionData} (hd : StandardL d) {w : ℝ → ℂ} {b B : ℝ}
    (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) :
    HasSum (fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ))
      (∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) *
        ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) := by
  have hx0 : 0 < x := by linarith
  have hB := hw.B_nonneg
  have hx2 : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx0.le _
  set K : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) with hK
  set Z : Set ℂ := {ρ : ℂ | d.entireCompletion ρ = 0} with hZdef
  set r : ℂ → ℝ := fun ρ ↦ (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re with hr
  have hΛ2 : d.entireCompletion 2 ≠ 0 := hd.ne_zero 2 (by norm_num)
  obtain ⟨hrsum0, -⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne hd.strip hΛ2
  have hrsum : Summable r := hrsum0
  have hre0 : ∀ ρ : Z, 0 < ((2 - (ρ : ℂ))⁻¹).re := fun ρ ↦ by
    have hβ := hd.re_mem_Ioo ρ.2
    have h := inv_one_add_sq_le_four_re hβ.1.le hβ.2.le
    have hpos : (0 : ℝ) < 1 / (1 + |(ρ : ℂ).im|) ^ 2 := by positivity
    linarith
  have hZsub : Z ⊆ Function.support r := by
    intro ρ hρ
    have hm : (1 : ℝ) ≤ (zmult d ρ : ℝ) := by exact_mod_cast hd.one_le_zmult hρ
    have h := hre0 ⟨ρ, hρ⟩
    have hpos : 0 < r ρ := mul_pos (by linarith) h
    exact hpos.ne'
  haveI : Countable Z := (hrsum.countable_support.mono hZsub).to_subtype
  have hzm : ∀ ρ : ℂ, ρ ∉ Z → (zmult d ρ : ℂ) = 0 := fun ρ hρ ↦ by
    rw [hd.zmult_eq_zero hρ]; simp
  set g : ℂ → ℝ → ℂ := fun ρ t ↦
    (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) * K t with hg
  have hzt : ∀ ρ : Z, Integrable (g ρ) ∧
      ∫ t, g ρ t = 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ (ρ : ℂ) * mellin w ρ) := fun ρ ↦
    zero_term_integral hw hx (by have := (hd.re_mem_Ioo ρ.2).2; linarith) _
  have hbd : ∀ (ρ : Z) (t : ℝ), ‖g ρ t‖ ≤ r ρ * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by
    intro ρ t
    have hβ := hd.re_mem_Ioo ρ.2
    have hnorm : ‖g ρ t‖ = (zmult d ρ : ℝ) *
        ‖((2 : ℂ) + t * I - (ρ : ℂ))⁻¹ - (2 - (ρ : ℂ))⁻¹‖ * ‖K t‖ := by
      simp only [hg, norm_mul, Complex.norm_natCast]
    rw [hnorm]
    have h1 := norm_inv_sub_inv_le_sq hβ.2.le t
    have h2 := hw.norm_kernel_le hx0 t
    have h3 := sq_mul_div_pow_four_le hB t
    have hm0 : (0 : ℝ) ≤ (zmult d ρ : ℝ) := Nat.cast_nonneg _
    have hre := (hre0 ρ).le
    calc (zmult d ρ : ℝ) * ‖((2 : ℂ) + t * I - (ρ : ℂ))⁻¹ - (2 - (ρ : ℂ))⁻¹‖ * ‖K t‖
        ≤ (zmult d ρ : ℝ) * ((1 + |t|) ^ 2 * ((2 - (ρ : ℂ))⁻¹).re) *
            (x ^ (2 : ℝ) * (B / (1 + |t|) ^ 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hm0) h2 (norm_nonneg _)
            (mul_nonneg hm0 (mul_nonneg (sq_nonneg _) hre))
      _ = (zmult d ρ : ℝ) * ((2 - (ρ : ℂ))⁻¹).re * x ^ (2 : ℝ) *
            ((1 + |t|) ^ 2 * (B / (1 + |t|) ^ 4)) := by ring
      _ ≤ (zmult d ρ : ℝ) * ((2 - (ρ : ℂ))⁻¹).re * x ^ (2 : ℝ) * (B * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hm0 hre) hx2)
      _ = r ρ * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by simp only [hr]; ring
  have hint : ∀ ρ : Z, Integrable (g ρ) := fun ρ ↦ (hzt ρ).1
  have hsumZ : Summable fun ρ : Z ↦ ∫ t, ‖g ρ t‖ := by
    refine Summable.of_nonneg_of_le (fun ρ ↦ integral_nonneg fun t ↦ norm_nonneg _) (fun ρ ↦ ?_)
      ((hrsum.comp_injective
        (Subtype.coe_injective : Function.Injective ((↑) : Z → ℂ))).mul_right
          (x ^ (2 : ℝ) * B * π))
    have h := integral_mono (hint ρ).norm
      (integrable_inv_one_add_sq.const_mul (r ρ * (x ^ (2 : ℝ) * B))) (fun t ↦ hbd ρ t)
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at h
    refine h.trans (le_of_eq ?_)
    show r (ρ : ℂ) * (x ^ (2 : ℝ) * B) * π = r (ρ : ℂ) * (x ^ (2 : ℝ) * B * π)
    ring
  have hmain := hasSum_integral_of_summable_integral_norm
    (F := fun (ρ : Z) (t : ℝ) ↦ g ρ t) hint hsumZ
  have hval : ((fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)) ∘
      ((↑) : Z → ℂ)) = fun ρ : Z ↦ ∫ t, g ρ t := funext fun ρ ↦ ((hzt ρ).2).symm
  have hint_eq : ∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) *
      (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t = ∫ t : ℝ, ∑' ρ : Z, g ρ t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    show (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t =
      ∑' ρ : Z, g ρ t
    rw [← tsum_mul_right]
    exact (tsum_subtype_eq_of_support_subset (f := fun ρ : ℂ ↦ g ρ t) (s := Z) (fun ρ hρ ↦ by
      by_contra hZ'
      refine hρ ?_
      show (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) * K t = 0
      rw [hzm ρ hZ']; ring)).symm
  have hmain' : HasSum ((fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)) ∘
      ((↑) : Z → ℂ)) (∫ t : ℝ, ∑' ρ : Z, g ρ t) := by
    rw [hval]
    exact hmain
  rw [hint_eq]
  exact (hasSum_subtype_iff_of_support_subset
    (f := fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)) (s := Z)
    (fun ρ hρ ↦ by
      by_contra hZ'
      refine hρ ?_
      show 2 * (π : ℂ) * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ) = 0
      rw [hzm ρ hZ']; ring)).mp hmain'

theorem explicit_formula_exact :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ∀ lam : ℕ → ℂ, LSeriesSummable lam 2 →
      (∀ t : ℝ, LSeries lam (2 + t * I) = -logDeriv (LSeries d.coeff) (2 + t * I)) →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B → ∀ x : ℝ, 2 < x →
      ∃ R : ℂ, ‖R‖ ≤ C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x ∧
        HasSum (fun ρ : ℂ ↦ (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)
          (poleTerm d w x + R - ∑' n : ℕ, lam n * w (n / x)) := by
  obtain ⟨C, hC, hG⟩ := gamma_term_bound
  refine ⟨C, hC, fun d H hd hH hH0 lam hsum hlam w b B hw x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hB := hw.B_nonneg
  have hx2 : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  obtain ⟨hGc, hGb, hGint⟩ := hG d H hH hH0 w b B hw x (by linarith)
  generalize hSdef : (∑' n : ℕ, lam n * w (n / x)) = S
  generalize hc₀def :
    (Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2 - logDeriv d.entireCompletion 2 = c₀
  set K : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) with hK
  have hPi : Integrable fun t : ℝ ↦ polarPart d (2 + t * I) * K t := (pole_side hd hw hx).1
  have hPv : ∫ t : ℝ, polarPart d (2 + t * I) * K t = 2 * π * poleTerm d w x :=
    (pole_side hd hw hx).2
  have hLi : Integrable fun t : ℝ ↦ LSeries lam (2 + t * I) * K t :=
    (dirichlet_side hsum hw hx0).1
  have hLv : ∫ t : ℝ, LSeries lam (2 + t * I) * K t = 2 * π * S := by
    rw [← hSdef]; exact (dirichlet_side hsum hw hx0).2
  have hZ : HasSum (fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ))
      (∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t) :=
    zero_side hd hw hx
  have hKc : Continuous K := hw.continuous_kernel hx0
  have hKi : Integrable K := hw.integrable_kernel hx0
  have hK0 : ∫ t : ℝ, K t = 0 := hw.integral_kernel_eq_zero hx
  have hdec0 : ∀ t : ℝ, -logDeriv (LSeries d.coeff) (2 + t * I) =
      polarPart d (2 + t * I) + c₀ + logDeriv d.gammaFactor (2 + t * I) -
        ∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) := fun t ↦ by
    rw [← hc₀def]; exact (neg_logDeriv_decomp hd hH t).2
  generalize hR'def : (∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) * K t) = R'
  have hGint' : ‖R'‖ ≤ C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x * π := by
    rw [← hR'def]; exact hGint

  have hGi : Integrable fun t : ℝ ↦ logDeriv d.gammaFactor (2 + t * I) * K t := by
    refine integrable_of_le_inv_one_add_sq (hGc.mul hKc)
      (A := C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) * B) fun t ↦ ?_
    rw [norm_mul]
    have h1 := hGb t
    have h2 := hw.norm_kernel_le hx0 t
    have h3 := one_add_mul_div_pow_four_le hB t
    have ha := abs_nonneg t
    have hc : 0 ≤ C * (d.degree : ℝ) * Real.log (H + 5) :=
      mul_nonneg (mul_nonneg hC.le hdeg) hL0
    calc ‖logDeriv d.gammaFactor (2 + t * I)‖ * ‖K t‖
        ≤ (C * (d.degree : ℝ) * Real.log (H + 5) * (1 + |t|)) *
            (x ^ (2 : ℝ) * (B / (1 + |t|) ^ 4)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hc (by linarith))
      _ = C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) *
            ((1 + |t|) * (B / (1 + |t|) ^ 4)) := by ring
      _ ≤ C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) * (B * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hx2)
      _ = C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹ := by ring

  have hdecomp : ∀ t : ℝ,
      (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t =
        polarPart d (2 + t * I) * K t + c₀ * K t + logDeriv d.gammaFactor (2 + t * I) * K t -
          LSeries lam (2 + t * I) * K t := by
    intro t
    have h := hdec0 t
    rw [hlam t]
    linear_combination (K t) * h
  have h123 : Integrable fun t : ℝ ↦ polarPart d (2 + t * I) * K t + c₀ * K t +
      logDeriv d.gammaFactor (2 + t * I) * K t := (hPi.add (hKi.const_mul c₀)).add hGi
  have hZint : ∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) *
      (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t =
      2 * π * poleTerm d w x + R' - 2 * π * S := by
    have e1 : ∫ t : ℝ, (polarPart d (2 + t * I) * K t + c₀ * K t +
        logDeriv d.gammaFactor (2 + t * I) * K t) - LSeries lam (2 + t * I) * K t =
        (∫ t : ℝ, polarPart d (2 + t * I) * K t + c₀ * K t +
          logDeriv d.gammaFactor (2 + t * I) * K t) -
        ∫ t : ℝ, LSeries lam (2 + t * I) * K t := integral_sub h123 hLi
    have e2 : ∫ t : ℝ, (polarPart d (2 + t * I) * K t + c₀ * K t) +
        logDeriv d.gammaFactor (2 + t * I) * K t =
        (∫ t : ℝ, polarPart d (2 + t * I) * K t + c₀ * K t) +
        ∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) * K t :=
      integral_add (hPi.add (hKi.const_mul c₀)) hGi
    have e3 : ∫ t : ℝ, polarPart d (2 + t * I) * K t + c₀ * K t =
        (∫ t : ℝ, polarPart d (2 + t * I) * K t) + ∫ t : ℝ, c₀ * K t :=
      integral_add hPi (hKi.const_mul c₀)
    have e4 : ∫ t : ℝ, c₀ * K t = 0 := by rw [integral_const_mul, hK0, mul_zero]
    rw [integral_congr_ae (Eventually.of_forall hdecomp), e1, e2, e3, e4, hPv, hLv, hR'def]
    ring

  have h2pi : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hnorm2pi : ‖(2 * (π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    have e : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpos : (0 : ℝ) < 2 * π := by have := Real.pi_pos; linarith
    rw [e, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨(2 * (π : ℂ))⁻¹ * R', ?_, ?_⟩
  · rw [norm_mul, hnorm2pi]
    have hA : 0 ≤ C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hdeg) hL0) hB) (Real.sqrt_nonneg x)
    have hpi := Real.pi_pos
    generalize C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x = A at hGint' hA ⊢
    have hinv : (0 : ℝ) ≤ (2 * π)⁻¹ := inv_nonneg.mpr (by linarith)
    have e5 : (2 * π)⁻¹ * (A * π) = A / 2 := by
      rw [mul_inv, mul_assoc, mul_comm A π, ← mul_assoc π⁻¹, inv_mul_cancel₀ hpi.ne', one_mul]
      ring
    calc (2 * π)⁻¹ * ‖R'‖ ≤ (2 * π)⁻¹ * (A * π) := mul_le_mul_of_nonneg_left hGint' hinv
      _ = A / 2 := e5
      _ ≤ A := by linarith
  · have hHS0 : HasSum (fun ρ : ℂ ↦ (2 * (π : ℂ))⁻¹ *
          (2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)))
        ((2 * (π : ℂ))⁻¹ * ∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) *
          (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t) := hZ.mul_left _
    have hfun : (fun ρ : ℂ ↦ (2 * (π : ℂ))⁻¹ *
        (2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ))) =
        fun ρ : ℂ ↦ (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ :=
      funext fun ρ ↦ by rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
    have e : (2 * (π : ℂ))⁻¹ * (2 * π * poleTerm d w x + R' - 2 * π * S) =
        poleTerm d w x + (2 * (π : ℂ))⁻¹ * R' - S := by
      rw [mul_sub, mul_add, inv_mul_cancel_left₀ h2pi, inv_mul_cancel_left₀ h2pi]
    rw [hfun, hZint, e] at hHS0
    exact hHS0

theorem tsum_re_inv_two_le :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H M : ℝ), StandardL d → ShiftBound d H →
      0 ≤ H → ‖logDeriv (LSeries d.coeff) 2‖ ≤ M →
      Summable (fun ρ : ℂ ↦ (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re) ∧
        ∑' ρ : ℂ, (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re ≤ C * lcond d H M := by
  obtain ⟨C₀, hC₀, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨C₀ + 1, by linarith, fun d H M hd hH hH0 hM ↦ ?_⟩
  have h2re : ((2 : ℂ)).re = 2 := by norm_num
  have hp₂ : d.polarOrder 2 = 0 := by
    by_contra hne
    have := hd.pole_re 2 hne
    rw [h2re] at this
    linarith
  have hΛ₂ : d.entireCompletion 2 ≠ 0 := hd.ne_zero 2 (by norm_num)
  have hdec := logDeriv_entire_decomp hd hH (by norm_num) hp₂ hΛ₂
  rw [logDeriv_lFunction_eq_LSeries hd hH (by norm_num)] at hdec
  obtain ⟨hrsum, hreq⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne hd.strip hΛ₂
  rw [← logDeriv_apply] at hreq
  refine ⟨hrsum, ?_⟩
  have hreq' : (logDeriv d.entireCompletion 2).re =
      ∑' ρ : ℂ, (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re := hreq
  rw [← hreq', hdec]
  have hγ := hγb d H hH hH0 2 (by norm_num) (by norm_num)
  have him : ((2 : ℂ)).im = 0 := by norm_num
  rw [him, abs_zero, zero_add] at hγ
  have hP := norm_polarPart_le hd (s := 2) (by norm_num)
  have h1 : (polarPart d 2).re ≤ polarDeg d := (Complex.re_le_norm _).trans hP
  have h2 : ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2).re =
      Real.log ((d.conductor : ℕ) : ℝ) / 2 := by
    first
      | rw [Complex.div_ofNat_re, Complex.ofReal_re]
      | simp
  have h3 : (logDeriv d.gammaFactor 2).re ≤ C₀ * (d.degree : ℝ) * Real.log (H + 5) :=
    (Complex.re_le_norm _).trans hγ
  have h4 : (logDeriv (LSeries d.coeff) 2).re ≤ M := (Complex.re_le_norm _).trans hM
  have hlogN := log_conductor_nonneg d
  have hP0 := polarDeg_nonneg d
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  simp only [Complex.add_re]
  rw [h2]
  unfold lcond
  nlinarith [mul_nonneg hC₀.le hlogN, mul_nonneg hC₀.le hP0, mul_nonneg hC₀.le hM0,
    mul_nonneg hdeg hL0]

theorem explicit_formula_error :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H M : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ‖logDeriv (LSeries d.coeff) 2‖ ≤ M →
      ∀ lam : ℕ → ℂ, LSeriesSummable lam 2 →
      (∀ t : ℝ, LSeries lam (2 + t * I) = -logDeriv (LSeries d.coeff) (2 + t * I)) →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B → ∀ x : ℝ, 2 < x →
      ∀ (E : Finset ℂ) (T η : ℝ), 0 ≤ T → 0 ≤ η → η ≤ 1 / 2 →
      (∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E → |ρ.im| ≤ T → η ≤ 1 - ρ.re) →
        ‖(∑' n : ℕ, lam n * w (n / x)) - poleTerm d w x +
            ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ‖ ≤
          C * B * lcond d H M * x * (x ^ (-η) + 1 / (1 + T)) := by
  obtain ⟨C₁, hC₁, hE⟩ := explicit_formula_exact
  obtain ⟨C₂, hC₂, hT⟩ := tsum_re_inv_two_le
  refine ⟨C₁ + 4 * C₂, by positivity, ?_⟩
  intro d H M hd hH hH0 hM lam hsum hlam w b B hw x hx E T η hT0 hη0 hη1 hzf
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hB := hw.B_nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hlc := lcond_nonneg d hH0 hM0
  obtain ⟨R, hR, hHS⟩ := hE d H hd hH hH0 lam hsum hlam w b B hw x hx
  obtain ⟨hrsum, hrle⟩ := hT d H M hd hH hH0 hM
  set a : ℂ → ℂ := fun ρ ↦ (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ with ha
  set S : ℂ := ∑' n : ℕ, lam n * w (n / x) with hS
  set r : ℂ → ℝ := fun ρ ↦ (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re with hr
  set δ : ℝ := x ^ (-η) + 1 / (1 + T) with hδ
  have hxη0 : 0 ≤ x ^ (-η) := Real.rpow_nonneg hx0.le _
  have hT1 : 0 ≤ 1 / (1 + T) := by positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hBxδ : 0 ≤ B * x * δ := mul_nonneg (mul_nonneg hB hx0.le) hδ0

  have hfin : HasSum (fun ρ ↦ if ρ ∈ E then a ρ else 0) (∑ ρ ∈ E, a ρ) := by
    have h : HasSum (fun ρ ↦ if ρ ∈ E then a ρ else 0) (∑ ρ ∈ E, if ρ ∈ E then a ρ else 0) :=
      hasSum_sum_of_ne_finset_zero (fun ρ hρ ↦ by simp [hρ])
    convert h using 1
    exact Finset.sum_congr rfl fun ρ hρ ↦ by simp [hρ]
  have hrest : HasSum (fun ρ ↦ if ρ ∈ E then 0 else a ρ)
      (poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ) := by
    have h := hHS.sub hfin
    convert h using 1 <;> try rfl
    funext ρ
    by_cases hρ : ρ ∈ E <;> simp [hρ]

  have hterm : ∀ ρ : ℂ, ‖(if ρ ∈ E then 0 else a ρ)‖ ≤ 4 * (B * x * δ) * r ρ := by
    intro ρ
    have hr0 : 0 ≤ r ρ := zmult_mul_re_inv_nonneg hd (s := 2) (by norm_num) ρ
    have hrhs : 0 ≤ 4 * (B * x * δ) * r ρ := mul_nonneg (mul_nonneg (by norm_num) hBxδ) hr0
    by_cases hρE : ρ ∈ E
    · simp only [hρE, if_true, norm_zero]; exact hrhs
    simp only [hρE, if_false]
    by_cases hz : d.entireCompletion ρ = 0
    swap
    · have h0 : a ρ = 0 := by
        simp only [ha]
        rw [hd.zmult_eq_zero hz]
        simp
      rw [h0, norm_zero]; exact hrhs
    have hβ := hd.re_mem_Ioo hz
    have hna : ‖a ρ‖ = (zmult d ρ : ℝ) * x ^ ρ.re * ‖mellin w ρ‖ := by
      simp only [ha, norm_mul, Complex.norm_natCast]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    rw [hna]
    have hW := hw.decay ρ hβ.1.le (by linarith [hβ.2])
    have hm0 : (0 : ℝ) ≤ (zmult d ρ : ℝ) := Nat.cast_nonneg _
    have hq1 : 1 ≤ 1 + |ρ.im| := by have := abs_nonneg ρ.im; linarith
    have hq0 : 0 < 1 + |ρ.im| := by linarith
    have hxβ0 : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx0.le _

    have hclaim : x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2) ≤ x * δ := by
      have hinv1 : 1 / (1 + |ρ.im|) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ hq1
      have hinv0 : 0 ≤ 1 / (1 + |ρ.im|) ^ 2 := by positivity
      by_cases hγ : |ρ.im| ≤ T
      · have hη' := hzf ρ hz hρE hγ
        have h1 : x ^ ρ.re ≤ x ^ (1 + -η) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        rw [Real.rpow_add hx0, Real.rpow_one] at h1
        have h2 : x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2) ≤ x * x ^ (-η) * 1 :=
          mul_le_mul h1 hinv1 hinv0 (mul_nonneg hx0.le hxη0)
        have h3 : x * x ^ (-η) * 1 ≤ x * δ := by
          rw [mul_one, hδ]
          exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
        exact h2.trans h3
      · push_neg at hγ
        have h1 : x ^ ρ.re ≤ x := by
          have h := Real.rpow_le_rpow_of_exponent_le hx1 hβ.2.le
          rwa [Real.rpow_one] at h
        have h2 : 1 / (1 + |ρ.im|) ^ 2 ≤ 1 / (1 + T) := by
          apply one_div_le_one_div_of_le (by linarith)
          nlinarith
        have h3 : x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2) ≤ x * (1 / (1 + T)) :=
          mul_le_mul h1 h2 hinv0 hx0.le
        have h4 : x * (1 / (1 + T)) ≤ x * δ := by
          rw [hδ]
          exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
        exact h3.trans h4
    have hfour := inv_one_add_sq_le_four_re hβ.1.le hβ.2.le
    have hinv0 : 0 ≤ 1 / (1 + |ρ.im|) ^ 2 := by positivity
    have hsplit : B / (1 + |ρ.im|) ^ 4 = B * (1 / (1 + |ρ.im|) ^ 2) * (1 / (1 + |ρ.im|) ^ 2) := by
      rw [div_eq_mul_inv, one_div, mul_assoc, ← mul_inv, ← pow_add]
    calc (zmult d ρ : ℝ) * x ^ ρ.re * ‖mellin w ρ‖
        ≤ (zmult d ρ : ℝ) * x ^ ρ.re * (B / (1 + |ρ.im|) ^ 4) :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hm0 hxβ0)
      _ = ((zmult d ρ : ℝ) * (1 / (1 + |ρ.im|) ^ 2)) * B *
            (x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2)) := by rw [hsplit]; ring
      _ ≤ ((zmult d ρ : ℝ) * (1 / (1 + |ρ.im|) ^ 2)) * B * (x * δ) :=
          mul_le_mul_of_nonneg_left hclaim (mul_nonneg (mul_nonneg hm0 hinv0) hB)
      _ ≤ ((zmult d ρ : ℝ) * (4 * ((2 - ρ)⁻¹).re)) * B * (x * δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfour hm0) hB) (mul_nonneg hx0.le hδ0)
      _ = 4 * (B * x * δ) * r ρ := by simp only [hr]; ring
  have hsum4 : HasSum (fun ρ ↦ 4 * (B * x * δ) * r ρ) (4 * (B * x * δ) * ∑' ρ, r ρ) :=
    hrsum.hasSum.mul_left _
  have hbound := tsum_of_norm_bounded hsum4 hterm
  rw [hrest.tsum_eq] at hbound

  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  have hdl : (d.degree : ℝ) * Real.log (H + 5) ≤ lcond d H M := by
    have h1 := log_conductor_nonneg d
    have h2 := polarDeg_nonneg d
    unfold lcond
    linarith
  have hsqrt : Real.sqrt x ≤ x * δ := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 + -η) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
    refine h1.trans ?_
    rw [hδ]
    exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hRb : ‖R‖ ≤ C₁ * B * lcond d H M * (x * δ) := by
    calc ‖R‖ ≤ C₁ * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x := hR
      _ = C₁ * B * ((d.degree : ℝ) * Real.log (H + 5)) * Real.sqrt x := by ring
      _ ≤ C₁ * B * lcond d H M * (x * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdl (mul_nonneg hC₁.le hB)) hsqrt
            (Real.sqrt_nonneg x) (mul_nonneg (mul_nonneg hC₁.le hB) hlc)
  have e : S - poleTerm d w x + ∑ ρ ∈ E, a ρ =
      R - (poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ) := by ring
  rw [e]
  calc ‖R - (poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ)‖
      ≤ ‖R‖ + ‖poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ‖ := norm_sub_le _ _
    _ ≤ C₁ * B * lcond d H M * (x * δ) + 4 * (B * x * δ) * (C₂ * lcond d H M) :=
        add_le_add hRb (hbound.trans (mul_le_mul_of_nonneg_left hrle
          (mul_nonneg (by norm_num) hBxδ)))
    _ = (C₁ + 4 * C₂) * B * lcond d H M * x * δ := by ring

theorem explicit_formula_sqrtLog :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H M : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ‖logDeriv (LSeries d.coeff) 2‖ ≤ M →
      ∀ lam : ℕ → ℂ, LSeriesSummable lam 2 →
      (∀ t : ℝ, LSeries lam (2 + t * I) = -logDeriv (LSeries d.coeff) (2 + t * I)) →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B →
      ∀ (E : Finset ℂ) (c₀ Q D : ℝ), 0 < c₀ → 0 ≤ Q → 0 < D →
      (∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
        c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re) →
      ∀ x : ℝ, 3 ≤ x → Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) →
        ‖(∑' n : ℕ, lam n * w (n / x)) - poleTerm d w x +
            ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ‖ ≤
          C * B * lcond d H M * x *
            Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D))) * Real.sqrt (Real.log x)) := by
  obtain ⟨C, hC, hE⟩ := explicit_formula_error
  refine ⟨2 * C, by positivity, ?_⟩
  intro d H M hd hH hH0 hM lam hsum hlam w b B hw E c₀ Q D hc₀ hQ hD hzf x hx hcond
  have hx0 : 0 < x := by linarith
  have hB := hw.B_nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hlc := lcond_nonneg d hH0 hM0
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) h3
  have hu2 : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hlogx
  generalize Real.sqrt (Real.log x) = u at hu2 hu1 hcond ⊢
  have hu0 : 0 < u := by linarith
  have hD1 : 0 < 1 + 2 * D := by linarith
  have hc₁a : min (1 / 2) (c₀ / (1 + 2 * D)) ≤ 1 / 2 := min_le_left _ _
  have hc₁b : min (1 / 2) (c₀ / (1 + 2 * D)) ≤ c₀ / (1 + 2 * D) := min_le_right _ _
  have hc₁0 : 0 < min (1 / 2) (c₀ / (1 + 2 * D)) := lt_min (by norm_num) (div_pos hc₀ hD1)
  generalize min (1 / 2) (c₀ / (1 + 2 * D)) = c₁ at hc₁a hc₁b hc₁0 ⊢
  have hT1 : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
  have hη0 : 0 ≤ min (1 / 2) (c₀ / ((1 + 2 * D) * u)) :=
    le_min (by norm_num) (div_pos hc₀ (mul_pos hD1 hu0)).le
  have hη1 : min (1 / 2) (c₀ / ((1 + 2 * D) * u)) ≤ 1 / 2 := min_le_left _ _
  have hL5 : 1 ≤ Real.log (H + 5) := one_le_log_add_five hH0
  have hzf' : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E → |ρ.im| ≤ Real.exp u →
      min (1 / 2) (c₀ / ((1 + 2 * D) * u)) ≤ 1 - ρ.re := by
    intro ρ hz hρE hγ
    refine le_trans ?_ (hzf ρ hz hρE)
    have ha := abs_nonneg ρ.im
    have hpos : (0 : ℝ) < 2 * |ρ.im| + H + 5 := by linarith
    have h6 : 1 ≤ Real.log (2 * |ρ.im| + H + 5) :=
      one_le_log_add_five (x := 2 * |ρ.im| + H) (by linarith)
    have hΔ0 : 0 < Q + D * Real.log (2 * |ρ.im| + H + 5) := by
      have h := mul_le_mul_of_nonneg_left h6 hD.le
      linarith
    have hΔ : Q + D * Real.log (2 * |ρ.im| + H + 5) ≤ (1 + 2 * D) * u := by
      have h1 : 2 * |ρ.im| + H + 5 ≤ 2 * Real.exp u * (H + 5) := by
        nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hT1)]
      have h2 : Real.log (2 * |ρ.im| + H + 5) ≤ Real.log (2 * Real.exp u * (H + 5)) :=
        Real.log_le_log hpos h1
      have hexp : (0 : ℝ) < Real.exp u := Real.exp_pos u
      have h3 : Real.log (2 * Real.exp u * (H + 5)) = Real.log 2 + u + Real.log (H + 5) := by
        have hH5 : H + 5 ≠ 0 := ne_of_gt (by linarith)
        have h2e : 2 * Real.exp u ≠ 0 := ne_of_gt (by linarith)
        rw [Real.log_mul h2e hH5, Real.log_mul (by norm_num) hexp.ne', Real.log_exp]
      have h4 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h5 : D * Real.log (2 * |ρ.im| + H + 5) ≤ D * (Real.log 2 + u + Real.log (H + 5)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) hD.le
      have h7 : D * Real.log 2 ≤ D * u := mul_le_mul_of_nonneg_left (h4.trans hu1) hD.le
      linarith
    calc min (1 / 2) (c₀ / ((1 + 2 * D) * u)) ≤ c₀ / ((1 + 2 * D) * u) := min_le_right _ _
      _ ≤ c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) :=
          div_le_div_of_nonneg_left hc₀.le hΔ0 hΔ
  have hmain := hE d H M hd hH hH0 hM lam hsum hlam w b B hw x (by linarith) E (Real.exp u)
    (min (1 / 2) (c₀ / ((1 + 2 * D) * u))) (by linarith) hη0 hη1 hzf'
  refine hmain.trans ?_
  have hxη : x ^ (-(min (1 / 2) (c₀ / ((1 + 2 * D) * u)))) ≤ Real.exp (-c₁ * u) := by
    rw [Real.rpow_def_of_pos hx0, ← hu2]
    apply Real.exp_le_exp.mpr
    have key : c₁ * u ≤ min (1 / 2) (c₀ / ((1 + 2 * D) * u)) * u ^ 2 := by
      rcases min_choice (1 / 2) (c₀ / ((1 + 2 * D) * u)) with h | h
      · rw [h]
        have h1 : c₁ * u ≤ 1 / 2 * u := mul_le_mul_of_nonneg_right hc₁a hu0.le
        have h2 : u * 1 ≤ u * u := mul_le_mul_of_nonneg_left hu1 hu0.le
        nlinarith
      · rw [h]
        have e : c₀ / ((1 + 2 * D) * u) * u ^ 2 = c₀ / (1 + 2 * D) * u := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
            div_eq_div_iff (mul_ne_zero hD1.ne' hu0.ne') hD1.ne']
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hc₁b hu0.le
    linarith
  have hTb : 1 / (1 + Real.exp u) ≤ Real.exp (-c₁ * u) := by
    have h1 : 1 / (1 + Real.exp u) ≤ 1 / Real.exp u :=
      one_div_le_one_div_of_le (Real.exp_pos u) (by linarith)
    have h2 : 1 / Real.exp u = Real.exp (-u) := by rw [Real.exp_neg, one_div]
    have h3 : Real.exp (-u) ≤ Real.exp (-c₁ * u) := by
      apply Real.exp_le_exp.mpr
      have : c₁ * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
      linarith
    linarith
  have hpre : 0 ≤ C * B * lcond d H M * x :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hB) hlc) hx0.le
  calc C * B * lcond d H M * x *
        (x ^ (-(min (1 / 2) (c₀ / ((1 + 2 * D) * u)))) + 1 / (1 + Real.exp u))
      ≤ C * B * lcond d H M * x * (Real.exp (-c₁ * u) + Real.exp (-c₁ * u)) :=
        mul_le_mul_of_nonneg_left (add_le_add hxη hTb) hpre
    _ = 2 * C * B * lcond d H M * x * Real.exp (-c₁ * u) := by ring

end ManinKP.Kai

end
end

-- Mathproof.Manin72Full.Kai.ZeroFreePos
section
open Complex
open TauCeti TauCeti.LFunctions
open IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

section Pos

variable {K : Type*} [Field K] [NumberField K]

noncomputable def ppTerm (w : MultiplicativeIdealWeight K) (s : ℂ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)
    * (w pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1))

theorem summable_ppTerm (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    Summable (ppTerm w.1 s) := by
  have h1 : 1 < ((((1 + (1 + s.re) / 2) / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w h1
  have hlt : ((((1 + (1 + s.re) / 2) / 2 : ℝ)) : ℂ).re < ((((1 + s.re) / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re, Complex.ofReal_re]; linarith
  have hmaj := w.1.summable_log_absNorm_mul_norm_prime_pow hlt hsum
  refine hmaj.of_norm_bounded fun pe => ?_
  exact w.1.norm_log_mul_prime_pow_le pe.1 pe.2 (by linarith)

theorem logDeriv_normCoeff_eq_tsum (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s
      = ∑' pe, ppTerm w.1 s pe := by
  have h1 : 1 < ((((1 + s.re) / 2 : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w h1
  have hab : idealAbscissaOfAbsConv K w.1.toIdealArithmeticFunction < (s.re : EReal) := by
    refine (idealAbscissaOfAbsConv_le K hsum).trans_lt ?_
    rw [Complex.ofReal_re]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact w.1.logDeriv_LSeries_eq_tsum_prime_pow hab

theorem re_three_four_one_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (3 + 4 * z + z ^ 2).re := by
  have hn : z.re * z.re + z.im * z.im ≤ 1 := by
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    exact h2
  have he : (3 + 4 * z + z ^ 2).re = 3 + 4 * z.re + (z.re * z.re - z.im * z.im) := by
    simp [pow_two, Complex.mul_re]
  rw [he]
  nlinarith [sq_nonneg (1 + z.re)]

theorem re_one_add_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (1 + z).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem re_combo341_nonneg {n : ℕ} (hn : 0 < n) (σ t : ℝ) {b c : ℂ} (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hbc : b ≠ 0 → c = b ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (3 * (1 / (n : ℂ) ^ (σ : ℂ)) ^ k + 4 * (b / (n : ℂ) ^ ((σ : ℂ) + t * I)) ^ k
        + (c / (n : ℂ) ^ ((σ : ℂ) + 2 * t * I)) ^ k).re := by
  have hp : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hRpos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
  have hR : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hR0 : (n : ℂ) ^ (σ : ℂ) ≠ 0 := by rw [hR]; exact_mod_cast hRpos.ne'
  have hu : ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]; simp
  have hu0 : (n : ℂ) ^ ((t : ℂ) * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have h1 : (n : ℂ) ^ ((σ : ℂ) + t * I) = (n : ℂ) ^ (σ : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) := by
    rw [Complex.cpow_add _ _ hp]
  have h2 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I)
      = (n : ℂ) ^ (σ : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) * (n : ℂ) ^ ((t : ℂ) * I) := by
    rw [show (σ : ℂ) + 2 * t * I = (σ : ℂ) + t * I + t * I by ring, Complex.cpow_add _ _ hp, h1]
  rw [h1, h2]
  generalize (n : ℂ) ^ ((t : ℂ) * I) = u at hu hu0 ⊢
  have hRi : ((n : ℂ) ^ (σ : ℂ))⁻¹ ^ k = ((((n : ℝ) ^ σ)⁻¹ ^ k : ℝ) : ℂ) := by
    rw [hR, ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  generalize hRg : (n : ℂ) ^ (σ : ℂ) = R at hRi hR0 ⊢
  have e1 : b / (R * u) = R⁻¹ * (b / u) := by
    rw [mul_comm R u, ← div_div, div_eq_inv_mul (b / u) R]
  have e2 : c / (R * u * u) = R⁻¹ * (c / (u * u)) := by
    rw [mul_assoc, mul_comm R (u * u), ← div_div, div_eq_inv_mul (c / (u * u)) R]
  have key : 3 * (1 / R) ^ k + 4 * (b / (R * u)) ^ k + (c / (R * u * u)) ^ k
      = ((((n : ℝ) ^ σ)⁻¹ ^ k : ℝ) : ℂ) * (3 + 4 * (b / u) ^ k + (c / (u * u)) ^ k) := by
    rw [e1, e2, one_div, mul_pow, mul_pow, hRi]
    ring
  rw [key, Complex.re_ofReal_mul]
  refine mul_nonneg (by positivity) ?_
  by_cases hb0 : b = 0
  · have z0 : (b / u) ^ k = 0 := by rw [hb0, zero_div, zero_pow (by omega)]
    have hn2 : ‖(c / (u * u)) ^ k‖ ≤ 1 := by
      rw [norm_pow, norm_div, norm_mul, hu, mul_one, div_one]
      exact pow_le_one₀ (norm_nonneg _) hc
    have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn2)).1
    rw [z0, Complex.add_re, Complex.add_re, mul_zero, Complex.zero_re]
    norm_num
    linarith
  · have hz : (c / (u * u)) ^ k = ((b / u) ^ k) ^ 2 := by
      rw [hbc hb0, show b ^ 2 / (u * u) = (b / u) ^ 2 by ring, ← pow_mul, ← pow_mul,
        mul_comm 2 k]
    have hzn : ‖(b / u) ^ k‖ ≤ 1 := by
      rw [norm_pow, norm_div, hu, div_one]
      exact pow_le_one₀ (norm_nonneg _) hb
    rw [hz]
    exact re_three_four_one_nonneg hzn

theorem log_absNorm_eq (P : HeightOneSpectrum (𝓞 K)) :
    Complex.log (Ideal.absNorm P.asIdeal : ℂ) = ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem log_absNorm_nonneg (P : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).le)

theorem absNorm_pos_zf (P : HeightOneSpectrum (𝓞 K)) : 0 < Ideal.absNorm P.asIdeal := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm P
  omega

theorem re_ppTerm341_nonpos (w₀ w₁ w₂ : UnitaryIdealWeight K)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1)
    (h₂ : ∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 →
      w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) (σ t : ℝ) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    3 * (ppTerm w₀.1 σ pe).re + 4 * (ppTerm w₁.1 ((σ : ℂ) + t * I) pe).re
      + (ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) pe).re ≤ 0 := by
  obtain ⟨P, e⟩ := pe
  have hW := re_combo341_nonneg (absNorm_pos_zf P) σ t (w₁.norm_le_one P.asIdeal)
    (w₂.norm_le_one P.asIdeal) (h₂ P) (k := e + 1) (by omega)
  have hsplit : 3 * ppTerm w₀.1 σ (P, e) + 4 * ppTerm w₁.1 ((σ : ℂ) + t * I) (P, e)
      + ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) (P, e)
      = -(((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ)
        * (3 * (1 / (Ideal.absNorm P.asIdeal : ℂ) ^ (σ : ℂ)) ^ (e + 1)
          + 4 * (w₁.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + t * I)) ^ (e + 1)
          + (w₂.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + 2 * t * I)) ^ (e + 1)))
      := by
    simp only [ppTerm, h₀ P, log_absNorm_eq P]
    ring
  have hre : 3 * (ppTerm w₀.1 σ (P, e)).re + 4 * (ppTerm w₁.1 ((σ : ℂ) + t * I) (P, e)).re
      + (ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) (P, e)).re
      = (3 * ppTerm w₀.1 σ (P, e) + 4 * ppTerm w₁.1 ((σ : ℂ) + t * I) (P, e)
      + ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) (P, e)).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hre, hsplit, Complex.neg_re, Complex.re_ofReal_mul]
  exact neg_nonpos.mpr (mul_nonneg (log_absNorm_nonneg P) hW)

theorem re_ppTerm11_nonpos (w₀ w₁ : UnitaryIdealWeight K)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1) (σ : ℝ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    (ppTerm w₀.1 σ pe).re + (ppTerm w₁.1 σ pe).re ≤ 0 := by
  obtain ⟨P, e⟩ := pe
  have hn := absNorm_pos_zf P
  have hRpos : 0 < ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ σ :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
  have hR : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (σ : ℂ)
      = ((((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hz : ‖w₁.1 P.asIdeal ^ (e + 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (w₁.norm_le_one P.asIdeal)
  have hW := re_one_add_nonneg hz
  have hsplit : ppTerm w₀.1 σ (P, e) + ppTerm w₁.1 σ (P, e)
      = -((((Real.log (Ideal.absNorm P.asIdeal) * ((((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ σ)⁻¹
          ^ (e + 1))) : ℝ) : ℂ) * (1 + w₁.1 P.asIdeal ^ (e + 1))) := by
    simp only [ppTerm, h₀ P, log_absNorm_eq P, hR]
    push_cast
    ring
  rw [← Complex.add_re, hsplit, Complex.neg_re, Complex.re_ofReal_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (log_absNorm_nonneg P) (by positivity)) hW)

theorem pos341_of_weights {d₀ d₁ d₂ : AnalyticLFunctionData} (w₀ w₁ w₂ : UnitaryIdealWeight K)
    (hd₀ : d₀.coeff = normCoeff K w₀.1.toIdealArithmeticFunction)
    (hd₁ : d₁.coeff = normCoeff K w₁.1.toIdealArithmeticFunction)
    (hd₂ : d₂.coeff = normCoeff K w₂.1.toIdealArithmeticFunction)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1)
    (h₂ : ∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 →
      w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) :
    Pos341 d₀ d₁ d₂ := by
  intro σ hσ t
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  rw [hd₀, hd₁, hd₂, logDeriv_normCoeff_eq_tsum w₀ hs0, logDeriv_normCoeff_eq_tsum w₁ hs1,
    logDeriv_normCoeff_eq_tsum w₂ hs2, Complex.re_tsum (summable_ppTerm w₀ hs0),
    Complex.re_tsum (summable_ppTerm w₁ hs1), Complex.re_tsum (summable_ppTerm w₂ hs2)]
  have S0 := (Complex.hasSum_re (summable_ppTerm w₀ hs0).hasSum).summable
  have S1 := (Complex.hasSum_re (summable_ppTerm w₁ hs1).hasSum).summable
  have S2 := (Complex.hasSum_re (summable_ppTerm w₂ hs2).hasSum).summable
  rw [← tsum_mul_left, ← tsum_mul_left, ← (S0.mul_left 3).tsum_add (S1.mul_left 4),
    ← ((S0.mul_left 3).add (S1.mul_left 4)).tsum_add S2]
  exact tsum_nonpos fun pe => re_ppTerm341_nonpos w₀ w₁ w₂ h₀ h₂ σ t pe

theorem pos11_of_weights {d₀ d₁ : AnalyticLFunctionData} (w₀ w₁ : UnitaryIdealWeight K)
    (hd₀ : d₀.coeff = normCoeff K w₀.1.toIdealArithmeticFunction)
    (hd₁ : d₁.coeff = normCoeff K w₁.1.toIdealArithmeticFunction)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1) :
    Pos11 d₀ d₁ := by
  intro σ hσ
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  rw [hd₀, hd₁, logDeriv_normCoeff_eq_tsum w₀ hs0, logDeriv_normCoeff_eq_tsum w₁ hs0,
    Complex.re_tsum (summable_ppTerm w₀ hs0), Complex.re_tsum (summable_ppTerm w₁ hs0)]
  have S0 := (Complex.hasSum_re (summable_ppTerm w₀ hs0).hasSum).summable
  have S1 := (Complex.hasSum_re (summable_ppTerm w₁ hs0).hasSum).summable
  rw [← S0.tsum_add S1]
  exact tsum_nonpos fun pe => re_ppTerm11_nonpos w₀ w₁ h₀ σ pe

theorem one_apply_prime (P : HeightOneSpectrum (𝓞 K)) :
    (1 : UnitaryIdealWeight K).1 P.asIdeal = 1 := by
  rw [UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply]
  simp [P.ne_bot]

end Pos

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.ExplicitFormulaInstLam
section
open Complex
open TauCeti TauCeti.LFunctions
open IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

section Lam

variable {K : Type*} [Field K] [NumberField K]

noncomputable def ppNorm (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℕ :=
  Ideal.absNorm pe.1.asIdeal ^ (pe.2 + 1)

noncomputable def ppCoeff (w : MultiplicativeIdealWeight K)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) * w pe.1.asIdeal ^ (pe.2 + 1)

noncomputable def lamOf (w : MultiplicativeIdealWeight K) (n : ℕ) : ℂ :=
  ∑' pe : (ppNorm (K := K) ⁻¹' {n}), ppCoeff w pe.1

theorem ppNorm_pos (pe : HeightOneSpectrum (𝓞 K) × ℕ) : 0 < ppNorm pe :=
  pow_pos (absNorm_pos_zf pe.1) _

theorem natCast_pow_cpow (N k : ℕ) (s : ℂ) : (((N ^ k : ℕ) : ℂ)) ^ s = ((N : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem ppTerm_eq (w : MultiplicativeIdealWeight K) (s : ℂ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ppTerm w s pe = -(ppCoeff w pe / ((ppNorm pe : ℕ) : ℂ) ^ s) := by
  unfold ppTerm ppCoeff ppNorm
  rw [natCast_pow_cpow, div_pow, mul_div_assoc]

theorem term_lamOf (w : MultiplicativeIdealWeight K) (s : ℂ) (n : ℕ) :
    LSeries.term (lamOf w) s n = ∑' pe : (ppNorm (K := K) ⁻¹' {n}), -ppTerm w s pe.1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [LSeries.term_zero]
    haveI : IsEmpty (ppNorm (K := K) ⁻¹' {0}) :=
      ⟨fun pe ↦ (ppNorm_pos pe.1).ne' pe.2⟩
    rw [tsum_empty]
  · rw [LSeries.term_of_ne_zero hn.ne', lamOf, ← tsum_div_const]
    refine tsum_congr fun pe ↦ ?_
    have h : ppNorm pe.1 = n := pe.2
    rw [ppTerm_eq, neg_neg, h]

theorem hasSum_term_lamOf (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (lamOf w.1) s)
      (-logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s) := by
  have h0 : HasSum (fun pe ↦ -ppTerm w.1 s pe) (-∑' pe, ppTerm w.1 s pe) :=
    (summable_ppTerm w hs).hasSum.neg
  have h1 := h0.tsum_fiberwise (ppNorm (K := K))
  rw [logDeriv_normCoeff_eq_tsum w hs]
  convert h1 using 1 <;> try rfl
  funext n
  exact term_lamOf w.1 s n

theorem lseriesSummable_lamOf (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (lamOf w.1) s :=
  (hasSum_term_lamOf w hs).summable

theorem LSeries_lamOf (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    LSeries (lamOf w.1) s = -logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s :=
  (hasSum_term_lamOf w hs).tsum_eq

theorem LSeries_lamOf_two_line (w : UnitaryIdealWeight K) (t : ℝ) :
    LSeries (lamOf w.1) (2 + t * I) =
      -logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) (2 + t * I) :=
  LSeries_lamOf w (by simp)

theorem lseriesSummable_lamOf_two (w : UnitaryIdealWeight K) :
    LSeriesSummable (lamOf w.1) 2 :=
  lseriesSummable_lamOf w (by norm_num)

noncomputable def hlG (m : ℕ) : ℝ := Real.log m / (m : ℝ) ^ (2 : ℝ)

noncomputable def hlConst : ℝ := 4 / 3 * ∑' m : ℕ, hlG m

theorem hlG_nonneg (m : ℕ) : 0 ≤ hlG m :=
  div_nonneg (Real.log_natCast_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)

theorem summable_hlG : Summable hlG := by
  have hs : Summable fun m : ℕ ↦ 2 * (m : ℝ) ^ (-(3 / 2) : ℝ) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le hlG_nonneg (fun m ↦ ?_) hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hlG, Nat.cast_zero, Real.log_zero, zero_div]
    positivity
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hl := Real.log_le_rpow_div hm'.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hp : 0 < (m : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hm' _
    unfold hlG
    rw [div_le_iff₀ hp]
    have e : (m : ℝ) ^ (-(3 / 2) : ℝ) * (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm']; norm_num
    calc Real.log m ≤ (m : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
      _ = 2 * (m : ℝ) ^ (-(3 / 2) : ℝ) * (m : ℝ) ^ (2 : ℝ) := by rw [mul_assoc, e]; ring

theorem hlConst_nonneg : 0 ≤ hlConst :=
  mul_nonneg (by norm_num) (tsum_nonneg hlG_nonneg)

theorem exp_half_le_two : Real.exp (2 : ℝ)⁻¹ ≤ 2 := by
  refine (Real.le_log_iff_exp_le two_pos).1 ?_
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

theorem rationalPrimeBelow_le_absNorm (P : HeightOneSpectrum (𝓞 K)) :
    rationalPrimeBelow P ≤ Ideal.absNorm P.asIdeal := by
  have h := absNorm_eq_rationalPrimeBelow_pow P
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [h] at h1 ⊢
  exact Nat.le_self_pow (fun h0 ↦ by rw [h0, pow_zero] at h1; exact lt_irrefl _ h1) _

theorem hl_aux (N p k : ℕ) (hp2 : 2 ≤ p) (hpN : p ≤ N) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Real.log N * ‖z / (N : ℂ) ^ (2 : ℂ)‖ ^ (k + 1) ≤ hlG p * (1 / 4 : ℝ) ^ k := by
  have hN0 : 0 < N := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hNR : (p : ℝ) ≤ N := by exact_mod_cast hpN
  have hN2 : (2 : ℝ) ≤ N := hpR.trans hNR
  have hnorm : ‖((N : ℂ)) ^ (2 : ℂ)‖ = (N : ℝ) ^ (2 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hN0]; simp
  have hNpow : 0 < (N : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hr0 : 0 ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := (inv_pos.2 hNpow).le
  have hr4 : ((N : ℝ) ^ (2 : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h4
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hzr : ‖z / (N : ℂ) ^ (2 : ℂ)‖ ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := by
    rw [norm_div, hnorm, div_eq_mul_inv]
    exact mul_le_of_le_one_left hr0 hz
  have hanti : Real.log N * ((N : ℝ) ^ (2 : ℝ))⁻¹ ≤ hlG p := by
    have h := Real.log_div_self_rpow_antitoneOn (a := 2) two_pos
      (show (p : ℝ) ∈ Set.Ici (Real.exp (2 : ℝ)⁻¹) from exp_half_le_two.trans hpR)
      (show (N : ℝ) ∈ Set.Ici (Real.exp (2 : ℝ)⁻¹) from exp_half_le_two.trans hN2) hNR
    rw [← div_eq_mul_inv]; exact h
  calc Real.log N * ‖z / (N : ℂ) ^ (2 : ℂ)‖ ^ (k + 1)
      ≤ Real.log N * (((N : ℝ) ^ (2 : ℝ))⁻¹) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzr _) hlog0
    _ = (Real.log N * ((N : ℝ) ^ (2 : ℝ))⁻¹) * (((N : ℝ) ^ (2 : ℝ))⁻¹) ^ k := by ring
    _ ≤ hlG p * (1 / 4 : ℝ) ^ k :=
        mul_le_mul hanti (pow_le_pow_left₀ hr0 hr4 _) (pow_nonneg hr0 _) (hlG_nonneg p)

theorem norm_ppTerm_two_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppTerm w.1 2 pe‖ ≤ hlG (rationalPrimeBelow pe.1) * (1 / 4 : ℝ) ^ pe.2 := by
  have hterm : ‖ppTerm w.1 2 pe‖ = Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) *
      ‖w.1 pe.1.asIdeal / ((Ideal.absNorm pe.1.asIdeal : ℕ) : ℂ) ^ (2 : ℂ)‖ ^ (pe.2 + 1) := by
    unfold ppTerm
    rw [norm_neg, norm_mul, norm_pow, log_absNorm_eq, Complex.norm_real,
      Real.norm_of_nonneg (log_absNorm_nonneg pe.1)]
  rw [hterm]
  exact hl_aux _ _ _ (prime_rationalPrimeBelow pe.1).two_le (rationalPrimeBelow_le_absNorm pe.1) _
    (w.norm_le_one _)

theorem norm_logDeriv_normCoeff_two_le (w : UnitaryIdealWeight K) :
    ‖logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) 2‖ ≤
      (Module.finrank ℚ K : ℝ) * hlConst := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  rw [logDeriv_normCoeff_eq_tsum w h2]
  have hsn := (summable_ppTerm w h2).norm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  have hS0 : 0 ≤ ∑' m, hlG m := tsum_nonneg hlG_nonneg
  refine Real.tsum_le_of_sum_le (fun pe ↦ norm_nonneg _) fun u ↦ ?_
  classical
  have hsub : u ⊆ (u.image Prod.fst) ×ˢ (u.image Prod.snd) := fun pe hpe ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hpe, Finset.mem_image_of_mem _ hpe⟩
  have hgeo : ∑ k ∈ u.image Prod.snd, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    have h := sum_le_hasSum (u.image Prod.snd) (fun k _ ↦ by positivity)
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    have e : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rw [e] at h
    exact h
  have hF := sum_comp_rationalPrimeBelow_le_finrank_mul_tsum hlG_nonneg summable_hlG
    (u.image Prod.fst)
  calc ∑ pe ∈ u, ‖ppTerm w.1 2 pe‖
      ≤ ∑ pe ∈ u, hlG (rationalPrimeBelow pe.1) * (1 / 4 : ℝ) ^ pe.2 :=
        Finset.sum_le_sum fun pe _ ↦ norm_ppTerm_two_le w pe
    _ ≤ ∑ pe ∈ (u.image Prod.fst) ×ˢ (u.image Prod.snd),
          hlG (rationalPrimeBelow pe.1) * (1 / 4 : ℝ) ^ pe.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun pe _ _ ↦
          mul_nonneg (hlG_nonneg _) (by positivity)
    _ = (∑ P ∈ u.image Prod.fst, hlG (rationalPrimeBelow P)) *
          ∑ k ∈ u.image Prod.snd, (1 / 4 : ℝ) ^ k := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ ((Module.finrank ℚ K : ℝ) * ∑' m, hlG m) * (4 / 3) :=
        mul_le_mul hF hgeo (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (mul_nonneg (Nat.cast_nonneg _) hS0)
    _ = (Module.finrank ℚ K : ℝ) * hlConst := by unfold hlConst; ring

end Lam

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.ExplicitFormulaInstWeight
section
open Complex MeasureTheory Set Filter Topology

namespace ManinKP.Kai

theorem mellin_eq_intervalIntegral {f : ℝ → ℂ} {a b a' b' : ℝ} (ha' : 0 < a') (haa : a' < a)
    (hbb : b ≤ b') (hab' : a' ≤ b') (hz : ∀ y, y ∉ Icc a b → f y = 0) (s : ℂ) :
    mellin f s = ∫ y in a'..b', (y : ℂ) ^ (s - 1) * f y := by
  unfold mellin
  rw [intervalIntegral.integral_of_le hab']
  simp only [smul_eq_mul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y hy ↦ lt_trans ha' hy.1) fun y hy ↦ ?_
  have hn : y ∉ Icc a b := fun h ↦ hy.2 ⟨lt_of_lt_of_le haa h.1, h.2.trans hbb⟩
  rw [hz y hn, mul_zero]

theorem ibp_cpow {f f' : ℝ → ℂ} {a' b' : ℝ} (ha' : 0 < a') (hab' : a' ≤ b')
    (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') (hfa : f a' = 0) (hfb : f b' = 0)
    {r : ℂ} (hr : r ≠ -1) :
    ∫ y in a'..b', (y : ℂ) ^ r * f y = -(r + 1)⁻¹ * ∫ y in a'..b', (y : ℂ) ^ (r + 1) * f' y := by
  have hpos : ∀ y ∈ uIcc a' b', 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hab'] at hy; exact lt_of_lt_of_le ha' hy.1
  have hv : ∀ y ∈ uIcc a' b',
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (r + 1) / (r + 1)) ((y : ℂ) ^ r) y :=
    fun y hy ↦ hasDerivAt_ofReal_cpow_const' (hpos y hy).ne' hr
  have hcont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ r) (uIcc a' b') := fun y hy ↦
    (Complex.continuousAt_ofReal_cpow_const y r (Or.inr (hpos y hy).ne')).continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hd y) hv
    (hc.intervalIntegrable _ _) hcont.intervalIntegrable
  beta_reduce at h
  rw [hfa, hfb, zero_mul, zero_mul, sub_zero, zero_sub] at h
  have e1 : ∫ y in a'..b', (y : ℂ) ^ r * f y = ∫ y in a'..b', f y * (y : ℂ) ^ r :=
    intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have e2 : ∫ y in a'..b', f' y * ((y : ℂ) ^ (r + 1) / (r + 1)) =
      (r + 1)⁻¹ * ∫ y in a'..b', (y : ℂ) ^ (r + 1) * f' y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by beta_reduce; ring
  rw [e1, h, e2, neg_mul]

theorem ibp_cpow' {f f' : ℝ → ℂ} {a' b' : ℝ} (ha' : 0 < a') (hab' : a' ≤ b')
    (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') (hfa : f a' = 0) (hfb : f b' = 0)
    {q : ℂ} (hq : q ≠ 0) :
    ∫ y in a'..b', (y : ℂ) ^ (q - 1) * f y = -q⁻¹ * ∫ y in a'..b', (y : ℂ) ^ q * f' y := by
  have h := ibp_cpow ha' hab' hd hc hfa hfb (r := q - 1)
    (fun h ↦ hq (by linear_combination h))
  rwa [sub_add_cancel] at h

theorem rpow_le_four_mul {y b' e : ℝ} (hy : 1 / 4 < y) (hyb : y ≤ b') (hb' : 1 ≤ b')
    (he1 : -1 ≤ e) (he2 : e ≤ 1) : y ^ e ≤ 4 * b' := by
  have hy0 : 0 < y := by linarith
  rcases le_total 1 y with h | h
  · calc y ^ e ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h he2
      _ = y := Real.rpow_one y
      _ ≤ 4 * b' := by linarith
  · have h4 : y⁻¹ ≤ 4 := by
      refine inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 4) ?_
      have e4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
      rw [e4]; exact hy.le
    calc y ^ e ≤ y ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy0 h he1
      _ = y⁻¹ := Real.rpow_neg_one y
      _ ≤ 4 := h4
      _ ≤ 4 * b' := by linarith

theorem rpow_le_pow_five {y b' e : ℝ} (hy : 0 < y) (hyb : y ≤ b') (hb' : 1 ≤ b')
    (he0 : 0 ≤ e) (he5 : e ≤ 5) : y ^ e ≤ b' ^ 5 := by
  calc y ^ e ≤ b' ^ e := Real.rpow_le_rpow hy.le hyb he0
    _ ≤ b' ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb' he5
    _ = b' ^ 5 := by rw [← Real.rpow_natCast]; norm_num

theorem smoothWeight_of_derivs {f0 f1 f2 f3 f4 : ℝ → ℂ} {b A0 A4 : ℝ} (hb : 1 / 2 ≤ b)
    (h01 : ∀ y, HasDerivAt f0 (f1 y) y) (h12 : ∀ y, HasDerivAt f1 (f2 y) y)
    (h23 : ∀ y, HasDerivAt f2 (f3 y) y) (h34 : ∀ y, HasDerivAt f3 (f4 y) y)
    (hc4 : Continuous f4)
    (hz0 : ∀ y, y ∉ Icc (1 / 2) b → f0 y = 0) (hz1 : ∀ y, y ∉ Icc (1 / 2) b → f1 y = 0)
    (hz2 : ∀ y, y ∉ Icc (1 / 2) b → f2 y = 0) (hz3 : ∀ y, y ∉ Icc (1 / 2) b → f3 y = 0)
    (hA0 : ∀ y, ‖f0 y‖ ≤ A0) (hA4 : ∀ y, ‖f4 y‖ ≤ A4) :
    SmoothWeight f0 b (64 * (b + 1) ^ 2 * A0 + 16 * (b + 1) ^ 6 * A4) := by
  refine ⟨continuous_iff_continuousAt.2 fun y ↦ (h01 y).continuousAt, hz0, fun s hs0 hs2 ↦ ?_⟩
  have hb0 : 0 ≤ b := by linarith
  have hb1 : (1 : ℝ) ≤ b + 1 := by linarith
  have hA0n : 0 ≤ A0 := (norm_nonneg _).trans (hA0 0)
  have hA4n : 0 ≤ A4 := (norm_nonneg _).trans (hA4 0)
  have hout1 : (1 / 4 : ℝ) ∉ Icc (1 / 2) b := fun h ↦ by
    have h1 := h.1
    norm_num at h1
  have hout2 : b + 1 ∉ Icc (1 / 2) b := fun h ↦ by
    have h2 := h.2
    linarith
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hab' : (1 / 4 : ℝ) ≤ b + 1 := by linarith
  have hm : mellin f0 s = ∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s - 1) * f0 y :=
    mellin_eq_intervalIntegral hq (by norm_num) (by linarith) hab' hz0 s
  have hlen : |b + 1 - 1 / 4| ≤ b + 1 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hT0 : 0 ≤ |s.im| := abs_nonneg _
  have hpos : 0 < (1 + |s.im|) ^ 4 := by positivity
  have hX4 : 0 ≤ 16 * (b + 1) ^ 6 * A4 := by positivity
  have hX0 : 0 ≤ 64 * (b + 1) ^ 2 * A0 := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt |s.im| 1 with hT | hT
  · have hI : ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s - 1) * f0 y‖ ≤
        (4 * (b + 1) * A0) * |b + 1 - 1 / 4| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hab'] at hy
      have hy0 : 0 < y := lt_trans hq hy.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have he : (s - 1).re = s.re - 1 := by simp
      rw [he]
      exact mul_le_mul (rpow_le_four_mul hy.1 hy.2 hb1 (by linarith) (by linarith)) (hA0 y)
        (norm_nonneg _) (by linarith)
    have h16 : (1 + |s.im|) ^ 4 ≤ 16 := by
      calc (1 + |s.im|) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 := by norm_num
    have hX : ‖mellin f0 s‖ ≤ 4 * (b + 1) ^ 2 * A0 := by
      rw [hm]
      calc ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s - 1) * f0 y‖
          ≤ (4 * (b + 1) * A0) * |b + 1 - 1 / 4| := hI
        _ ≤ (4 * (b + 1) * A0) * (b + 1) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 4 * (b + 1) ^ 2 * A0 := by ring
    calc ‖mellin f0 s‖ * (1 + |s.im|) ^ 4 ≤ (4 * (b + 1) ^ 2 * A0) * 16 :=
          mul_le_mul hX h16 hpos.le (by positivity)
      _ ≤ 64 * (b + 1) ^ 2 * A0 + 16 * (b + 1) ^ 6 * A4 := by linarith
  · have hTpos : 0 < |s.im| := by linarith
    have him0 : s.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hTpos; exact lt_irrefl _ hTpos
    have hne : s ≠ 0 := fun h0 ↦ him0 (by rw [h0, Complex.zero_im])
    have hne1 : ∀ z : ℂ, z.im = s.im → z ≠ -1 := fun z hz h0 ↦
      him0 (by rw [← hz, h0]; simp)
    have i1 : (s + 1).im = s.im := by simp
    have i2 : (s + 1 + 1).im = s.im := by simp
    have i3 : (s + 1 + 1 + 1).im = s.im := by simp
    have c1 : Continuous f1 := continuous_iff_continuousAt.2 fun y ↦ (h12 y).continuousAt
    have c2 : Continuous f2 := continuous_iff_continuousAt.2 fun y ↦ (h23 y).continuousAt
    have c3 : Continuous f3 := continuous_iff_continuousAt.2 fun y ↦ (h34 y).continuousAt
    have e0 := ibp_cpow' hq hab' h01 c1 (hz0 _ hout1) (hz0 _ hout2) hne
    have e1 := ibp_cpow hq hab' h12 c2 (hz1 _ hout1) (hz1 _ hout2) (hne1 s rfl)
    have e2 := ibp_cpow hq hab' h23 c3 (hz2 _ hout1) (hz2 _ hout2) (hne1 (s + 1) i1)
    have e3 := ibp_cpow hq hab' h34 hc4 (hz3 _ hout1) (hz3 _ hout2) (hne1 (s + 1 + 1) i2)
    rw [e1, e2, e3] at e0
    have hI4 : ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s + 1 + 1 + 1) * f4 y‖ ≤
        (b + 1) ^ 6 * A4 := by
      have h : ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s + 1 + 1 + 1) * f4 y‖ ≤
          ((b + 1) ^ 5 * A4) * |b + 1 - 1 / 4| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [uIoc_of_le hab'] at hy
        have hy0 : 0 < y := lt_trans hq hy.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have he : (s + 1 + 1 + 1).re = s.re + 1 + 1 + 1 := by simp
        rw [he]
        exact mul_le_mul (rpow_le_pow_five hy0 hy.2 hb1 (by linarith) (by linarith)) (hA4 y)
          (norm_nonneg _) (by positivity)
      calc ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s + 1 + 1 + 1) * f4 y‖
          ≤ ((b + 1) ^ 5 * A4) * |b + 1 - 1 / 4| := h
        _ ≤ ((b + 1) ^ 5 * A4) * (b + 1) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (b + 1) ^ 6 * A4 := by ring
    have hk : ∀ z : ℂ, z.im = s.im → ‖z‖⁻¹ ≤ |s.im|⁻¹ := fun z hz ↦
      inv_anti₀ hTpos (hz ▸ Complex.abs_im_le_norm z)
    have hTi : 0 ≤ |s.im|⁻¹ := (inv_pos.2 hTpos).le
    have step : ∀ (z : ℂ) (u v : ℝ), z.im = s.im → 0 ≤ u → u ≤ v →
        ‖z‖⁻¹ * u ≤ |s.im|⁻¹ * v := fun z u v hz hu huv ↦ mul_le_mul (hk z hz) huv hu hTi
    have hX : ‖mellin f0 s‖ ≤
        |s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * ((b + 1) ^ 6 * A4)))) := by
      rw [hm, e0]
      simp only [norm_mul, norm_neg, norm_inv]
      exact step s _ _ rfl (by positivity) (step (s + 1) _ _ i1 (by positivity)
        (step (s + 1 + 1) _ _ i2 (by positivity) (step (s + 1 + 1 + 1) _ _ i3 (norm_nonneg _) hI4)))
    have h2T : (1 + |s.im|) ^ 4 ≤ (2 * |s.im|) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hT1 : |s.im|⁻¹ * |s.im| = 1 := inv_mul_cancel₀ hTpos.ne'
    have hR : 0 ≤ |s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * ((b + 1) ^ 6 * A4)))) := by
      positivity
    calc ‖mellin f0 s‖ * (1 + |s.im|) ^ 4
        ≤ (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * ((b + 1) ^ 6 * A4))))) *
            (2 * |s.im|) ^ 4 := mul_le_mul hX h2T hpos.le hR
      _ = 16 * ((b + 1) ^ 6 * A4) * (|s.im|⁻¹ * |s.im|) ^ 4 := by ring
      _ = 16 * (b + 1) ^ 6 * A4 := by rw [hT1]; ring
      _ ≤ 64 * (b + 1) ^ 2 * A0 + 16 * (b + 1) ^ 6 * A4 := by linarith

theorem st_hasDerivAt (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i Real.smoothTransition)
      (iteratedDeriv (i + 1) Real.smoothTransition x) x := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hd := h.differentiable_iteratedDeriv i (by exact_mod_cast ENat.coe_lt_top i)
  rw [iteratedDeriv_succ]
  exact (hd x).hasDerivAt

theorem st_iter_of_neg (i : ℕ) {x : ℝ} (hx : x < 0) :
    iteratedDeriv i Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.iteratedDeriv_eq i, iteratedDeriv_const]
  split_ifs <;> rfl

theorem st_iter_of_one_lt (i : ℕ) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv i Real.smoothTransition x = if i = 0 then 1 else 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.iteratedDeriv_eq i, iteratedDeriv_const]

theorem st_iter_bound (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv i Real.smoothTransition x| ≤ C := by
  have hc : Continuous (iteratedDeriv i Real.smoothTransition) :=
    continuous_iff_continuousAt.2 fun x ↦ (st_hasDerivAt i x).continuousAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [st_iter_of_neg i hx, abs_zero]; exact le_max_of_le_right zero_le_one
    · rw [st_iter_of_one_lt i hx]
      split_ifs
      · rw [abs_one]; exact le_max_right _ _
      · rw [abs_zero]; exact le_max_of_le_right zero_le_one

noncomputable def winD (i : ℕ) (a b δ : ℝ) (y : ℝ) : ℝ :=
  (δ⁻¹) ^ i * (iteratedDeriv i Real.smoothTransition ((y - a) / δ)
    - iteratedDeriv i Real.smoothTransition ((y - b) / δ + 1))

noncomputable def window (a b δ : ℝ) (y : ℝ) : ℂ := ((winD 0 a b δ y : ℝ) : ℂ)

theorem winD_zero (a b δ y : ℝ) :
    winD 0 a b δ y =
      Real.smoothTransition ((y - a) / δ) - Real.smoothTransition ((y - b) / δ + 1) := by
  unfold winD
  rw [pow_zero, one_mul, iteratedDeriv_zero]

theorem scaled_hasDerivAt (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (c a b δ y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (g ((y - a) / δ) - g ((y - b) / δ + 1)))
      (c * δ⁻¹ * (g' ((y - a) / δ) - g' ((y - b) / δ + 1))) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - a) / δ) (1 / δ) y :=
    ((hasDerivAt_id' y).sub_const a).div_const δ
  have h2 : HasDerivAt (fun y : ℝ ↦ (y - b) / δ + 1) (1 / δ) y :=
    (((hasDerivAt_id' y).sub_const b).div_const δ).add_const 1
  have g1 : HasDerivAt (fun y : ℝ ↦ g ((y - a) / δ)) (g' ((y - a) / δ) * (1 / δ)) y :=
    HasDerivAt.comp y (hg ((y - a) / δ)) h1
  have g2 : HasDerivAt (fun y : ℝ ↦ g ((y - b) / δ + 1)) (g' ((y - b) / δ + 1) * (1 / δ)) y :=
    HasDerivAt.comp y (hg ((y - b) / δ + 1)) h2
  exact ((g1.sub g2).const_mul c).congr_deriv (by ring)

theorem winD_hasDerivAt (i : ℕ) (a b δ y : ℝ) :
    HasDerivAt (winD i a b δ) (winD (i + 1) a b δ y) y := by
  have h := scaled_hasDerivAt (iteratedDeriv i Real.smoothTransition)
    (iteratedDeriv (i + 1) Real.smoothTransition) (st_hasDerivAt i) ((δ⁻¹) ^ i) a b δ y
  rw [← pow_succ] at h
  have hf : winD i a b δ = fun y : ℝ ↦ (δ⁻¹) ^ i *
      (iteratedDeriv i Real.smoothTransition ((y - a) / δ)
        - iteratedDeriv i Real.smoothTransition ((y - b) / δ + 1)) := by
    funext y; unfold winD; rfl
  have hv : winD (i + 1) a b δ y = (δ⁻¹) ^ (i + 1) *
      (iteratedDeriv (i + 1) Real.smoothTransition ((y - a) / δ)
        - iteratedDeriv (i + 1) Real.smoothTransition ((y - b) / δ + 1)) := by
    unfold winD; rfl
  rw [hf, hv]
  exact h

theorem winD_eq_zero (i : ℕ) {a b δ y : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b)
    (hy : y < a ∨ b < y) : winD i a b δ y = 0 := by
  unfold winD
  rcases hy with hy | hy
  · have h1 : (y - a) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
    have h2 : (y - b) / δ + 1 < 0 := by
      have : (y - b) / δ < -1 := by rw [div_lt_iff₀ hδ]; linarith
      linarith
    rw [st_iter_of_neg i h1, st_iter_of_neg i h2, sub_zero, mul_zero]
  · have h1 : 1 < (y - a) / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h2 : 1 < (y - b) / δ + 1 := by
      have : 0 < (y - b) / δ := div_pos (by linarith) hδ
      linarith
    rw [st_iter_of_one_lt i h1, st_iter_of_one_lt i h2, sub_self, mul_zero]

theorem winD_zero_eq_one {a b δ y : ℝ} (hδ : 0 < δ) (hy1 : a + δ ≤ y) (hy2 : y ≤ b - δ) :
    winD 0 a b δ y = 1 := by
  have h1 : 1 ≤ (y - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : (y - b) / δ + 1 ≤ 0 := by
    have : (y - b) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  rw [winD_zero, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos h2, sub_zero]

theorem winD_zero_mem {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (y : ℝ) :
    0 ≤ winD 0 a b δ y ∧ winD 0 a b δ y ≤ 1 := by
  rw [winD_zero]
  have n1 := Real.smoothTransition.nonneg ((y - a) / δ)
  have n2 := Real.smoothTransition.nonneg ((y - b) / δ + 1)
  have l1 := Real.smoothTransition.le_one ((y - a) / δ)
  have l2 := Real.smoothTransition.le_one ((y - b) / δ + 1)
  refine ⟨?_, by linarith⟩
  by_cases h : y ≤ b - δ
  · have h2 : (y - b) / δ + 1 ≤ 0 := by
      have : (y - b) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2, sub_zero]
    exact n1
  · have h1 : 1 ≤ (y - a) / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [Real.smoothTransition.one_of_one_le h1]
    linarith

theorem window_apply (a b δ y : ℝ) : window a b δ y = ((winD 0 a b δ y : ℝ) : ℂ) := rfl

theorem smoothWeight_window :
    ∃ C : ℝ, 0 < C ∧ ∀ a b δ : ℝ, 1 / 2 ≤ a → 0 < δ → a + 2 * δ ≤ b →
      SmoothWeight (window a b δ) b (64 * (b + 1) ^ 2 + C * (b + 1) ^ 6 * (δ⁻¹) ^ 4) := by
  obtain ⟨C4, hC40, hC4⟩ := st_iter_bound 4
  refine ⟨32 * C4 + 1, by positivity, fun a b δ ha hδ hab ↦ ?_⟩
  have hb : 1 / 2 ≤ b := by linarith
  have hz : ∀ i y, y ∉ Icc (1 / 2) b → ((winD i a b δ y : ℝ) : ℂ) = 0 := fun i y hy ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rw [winD_eq_zero i hδ hab (hy.imp (fun h ↦ by linarith) id), Complex.ofReal_zero]
  have hd : ∀ i y, HasDerivAt (fun y ↦ ((winD i a b δ y : ℝ) : ℂ))
      ((winD (i + 1) a b δ y : ℝ) : ℂ) y :=
    fun i y ↦ (winD_hasDerivAt i a b δ y).ofReal_comp
  have hc4 : Continuous fun y ↦ ((winD 4 a b δ y : ℝ) : ℂ) :=
    continuous_iff_continuousAt.2 fun y ↦ (hd 4 y).continuousAt
  have hA0 : ∀ y, ‖((winD 0 a b δ y : ℝ) : ℂ)‖ ≤ 1 := fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨h0, h1⟩ := winD_zero_mem hδ hab y
    exact ⟨by linarith, h1⟩
  have hA4 : ∀ y, ‖((winD 4 a b δ y : ℝ) : ℂ)‖ ≤ (δ⁻¹) ^ 4 * (2 * C4) := fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold winD
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (δ⁻¹) ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 := abs_le.1 (hC4 ((y - a) / δ))
    have e2 := abs_le.1 (hC4 ((y - b) / δ + 1))
    exact abs_le.2 ⟨by linarith [e1.1, e1.2, e2.1, e2.2], by linarith [e1.1, e1.2, e2.1, e2.2]⟩
  have h := smoothWeight_of_derivs hb (hd 0) (hd 1) (hd 2) (hd 3) hc4 (hz 0) (hz 1) (hz 2)
    (hz 3) hA0 hA4
  refine ⟨h.cont, h.supp, fun s hs0 hs2 ↦ (h.decay s hs0 hs2).trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hp : 0 ≤ (b + 1) ^ 6 * (δ⁻¹) ^ 4 := by positivity
  linarith

end ManinKP.Kai
end

-- Mathproof.Manin72Full.Kai.ExplicitFormulaInstSharp
section
section

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

noncomputable def efConst : ℝ := Classical.choose explicit_formula_sqrtLog

theorem efConst_pos : 0 < efConst := (Classical.choose_spec explicit_formula_sqrtLog).1

variable {K : Type*} [Field K] [NumberField K]

theorem explicit_formula_sqrtLog_weight (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    {wt : ℝ → ℂ} {b B : ℝ} (hw : SmoothWeight wt b B)
    (E : Finset ℂ) {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑' n : ℕ, lamOf w.1 n * wt (n / x)) - poleTerm d wt x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin wt ρ‖ ≤
      efConst * B * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D))) * Real.sqrt (Real.log x)) := by
  have hM : ‖logDeriv (LSeries d.coeff) 2‖ ≤ (Module.finrank ℚ K : ℝ) * hlConst := by
    rw [hcoeff]; exact norm_logDeriv_normCoeff_two_le w
  have hlam : ∀ t : ℝ, LSeries (lamOf w.1) (2 + t * I) =
      -logDeriv (LSeries d.coeff) (2 + t * I) := fun t ↦ by
    rw [hcoeff]; exact LSeries_lamOf_two_line w t
  exact (Classical.choose_spec explicit_formula_sqrtLog).2 d H _ hd hH hH0 hM (lamOf w.1)
    (lseriesSummable_lamOf_two w) hlam wt b B hw E c₀ Q D hc₀ hQ hD hzf x hx hcond

end ManinKP.Kai

end

section

open Complex MeasureTheory Set Filter Topology
open TauCeti.LFunctions

namespace ManinKP.Kai

theorem mellin_eq_intervalIntegral_Ioc {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hz : ∀ y, y ∉ Ioc a b → f y = 0) (s : ℂ) :
    mellin f s = ∫ y in a..b, (y : ℂ) ^ (s - 1) * f y := by
  unfold mellin
  rw [intervalIntegral.integral_of_le hab]
  simp only [smul_eq_mul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y hy ↦ lt_trans ha hy.1) fun y hy ↦ ?_
  rw [hz y hy.2, mul_zero]

theorem winD_zero_eq_zero_of_le {a b δ y : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (hy : y ≤ a) :
    winD 0 a b δ y = 0 := by
  have h1 : (y - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : (y - b) / δ + 1 ≤ 0 := by
    have : (y - b) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  rw [winD_zero, Real.smoothTransition.zero_of_nonpos h1,
    Real.smoothTransition.zero_of_nonpos h2, sub_zero]

theorem window_eq_zero {a b δ y : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (hy : y ∉ Ioc a b) :
    window a b δ y = 0 := by
  rw [window_apply]
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with hy | hy
  · rw [winD_zero_eq_zero_of_le hδ hab hy, Complex.ofReal_zero]
  · rw [winD_eq_zero 0 hδ hab (Or.inr hy), Complex.ofReal_zero]

theorem continuous_window (a b δ : ℝ) : Continuous (window a b δ) :=
  continuous_iff_continuousAt.2 fun y ↦
    ((winD_hasDerivAt 0 a b δ y).ofReal_comp).continuousAt

theorem norm_window_sub_one_le {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (y : ℝ) :
    ‖window a b δ y - 1‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := winD_zero_mem hδ hab y
  rw [window_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem norm_window_le_one {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (y : ℝ) :
    ‖window a b δ y‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := winD_zero_mem hδ hab y
  rw [window_apply, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1⟩

theorem edge_integral_bound {F : ℝ → ℂ} {a b δ c : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b)
    (hFc : ContinuousOn F (Icc a b)) (hmid : ∀ y ∈ Icc (a + δ) (b - δ), F y = 0)
    (hb : ∀ y ∈ Icc a b, ‖F y‖ ≤ c) : ‖∫ y in a..b, F y‖ ≤ 2 * c * δ := by
  have hI : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable F volume u v :=
    fun u v hu huv hv ↦ (hFc.mono (by
      rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  have h1 := hI a (a + δ) le_rfl (by linarith) (by linarith)
  have h2 := hI (a + δ) (b - δ) (by linarith) (by linarith) (by linarith)
  have h3 := hI (b - δ) b (by linarith) (by linarith) le_rfl
  have h12 := hI a (b - δ) le_rfl (by linarith) (by linarith)
  have split : ∫ y in a..b, F y =
      (∫ y in a..(a + δ), F y) + (∫ y in (a + δ)..(b - δ), F y) + ∫ y in (b - δ)..b, F y := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals h12 h3]
  have hm : EqOn F (fun _ ↦ (0 : ℂ)) (uIcc (a + δ) (b - δ)) := fun y hy ↦ by
    rw [uIcc_of_le (by linarith)] at hy
    exact hmid y hy
  have mid : ∫ y in (a + δ)..(b - δ), F y = 0 := by
    rw [intervalIntegral.integral_congr hm, intervalIntegral.integral_zero]
  have e1 : ‖∫ y in a..(a + δ), F y‖ ≤ c * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ) (C := c)
      (f := F) (fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        exact hb y ⟨hy.1.le, by linarith [hy.2]⟩)
    rwa [add_sub_cancel_left, abs_of_pos hδ] at h
  have e3 : ‖∫ y in (b - δ)..b, F y‖ ≤ c * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b - δ) (b := b) (C := c)
      (f := F) (fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        exact hb y ⟨by linarith [hy.1], hy.2⟩)
    rwa [sub_sub_cancel, abs_of_pos hδ] at h
  rw [split, mid, add_zero]
  calc ‖(∫ y in a..(a + δ), F y) + ∫ y in (b - δ)..b, F y‖
      ≤ ‖∫ y in a..(a + δ), F y‖ + ‖∫ y in (b - δ)..b, F y‖ := norm_add_le _ _
    _ ≤ c * δ + c * δ := add_le_add e1 e3
    _ = 2 * c * δ := by ring

theorem norm_mellin_window_sub_le_aux {a b δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hab : a + 2 * δ ≤ b) (p : ℂ) (hc : ∀ y ∈ Icc a b, ‖(y : ℂ) ^ (p - 1)‖ ≤ c) :
    ‖mellin (window a b δ) p - ∫ y in a..b, (y : ℂ) ^ (p - 1)‖ ≤ 2 * c * δ := by
  have hab' : a ≤ b := by linarith
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a ⟨le_rfl, hab'⟩)
  rw [mellin_eq_intervalIntegral_Ioc ha hab' (fun y hy ↦ window_eq_zero hδ hab hy)]
  have hcp : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (p - 1)) (Icc a b) := fun y hy ↦
    (Complex.continuousAt_ofReal_cpow_const y _
      (Or.inr (lt_of_lt_of_le ha hy.1).ne')).continuousWithinAt
  have hcw := continuous_window a b δ
  have hcpu : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (p - 1)) (uIcc a b) := by
    rw [uIcc_of_le hab']; exact hcp
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (p - 1) * window a b δ y) volume a b :=
    (hcpu.mul hcw.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (p - 1)) volume a b :=
    hcpu.intervalIntegrable
  have e : (∫ y in a..b, (y : ℂ) ^ (p - 1) * window a b δ y) - ∫ y in a..b, (y : ℂ) ^ (p - 1) =
      ∫ y in a..b, (y : ℂ) ^ (p - 1) * (window a b δ y - 1) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun y _ ↦ by beta_reduce; ring
  rw [e]
  refine edge_integral_bound hδ hab (hcp.mul (hcw.continuousOn.sub continuousOn_const))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [window_apply, winD_zero_eq_one hδ hy.1 hy.2, Complex.ofReal_one, sub_self, mul_zero]
  · rw [norm_mul]
    calc ‖(y : ℂ) ^ (p - 1)‖ * ‖window a b δ y - 1‖ ≤ c * 1 :=
          mul_le_mul (hc y hy) (norm_window_sub_one_le hδ hab y) (norm_nonneg _) hc0
      _ = c := mul_one c

theorem norm_cpow_sub_one_le_two {y : ℝ} {p : ℂ} (hy : 1 / 2 ≤ y) (hp0 : 0 ≤ p.re)
    (hp1 : p.re ≤ 1) : ‖(y : ℂ) ^ (p - 1)‖ ≤ 2 := by
  have hy0 : 0 < y := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  have he : (p - 1).re = p.re - 1 := by simp
  rw [he]
  rcases le_total 1 y with h | h
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (by norm_num)
  · have h2 : y⁻¹ ≤ 2 := by
      refine inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2) ?_
      have e2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [e2]; exact hy
    calc y ^ (p.re - 1) ≤ y ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hy0 h (by linarith)
      _ = y⁻¹ := Real.rpow_neg_one y
      _ ≤ 2 := h2

theorem norm_mellin_window_sub_le {a b δ : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ)
    (hab : a + 2 * δ ≤ b) {p : ℂ} (hp0 : 0 ≤ p.re) (hp1 : p.re ≤ 1) :
    ‖mellin (window a b δ) p - ∫ y in a..b, (y : ℂ) ^ (p - 1)‖ ≤ 4 * δ := by
  have h := norm_mellin_window_sub_le_aux (c := 2) (by linarith : 0 < a) hδ hab p
    (fun y hy ↦ norm_cpow_sub_one_le_two (ha.trans hy.1) hp0 hp1)
  linarith

theorem norm_mellin_window_one_sub_le {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hab : a + 2 * δ ≤ b) :
    ‖mellin (window a b δ) 1 - ((b - a : ℝ) : ℂ)‖ ≤ 2 * δ := by
  have h := norm_mellin_window_sub_le_aux (c := 1) ha hδ hab 1
    (fun y _ ↦ by rw [sub_self, Complex.cpow_zero, norm_one])
  have e : ∫ y in a..b, (y : ℂ) ^ ((1 : ℂ) - 1) = ((b - a : ℝ) : ℂ) := by
    simp only [sub_self, Complex.cpow_zero]
    rw [intervalIntegral.integral_const]
    simp
  rw [e] at h
  linarith

theorem integral_cpow_sub_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {p : ℂ} (hp : p ≠ 0) :
    ∫ y in a..b, (y : ℂ) ^ (p - 1) = ((b : ℂ) ^ p - (a : ℂ) ^ p) / p := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; exact fun h ↦ absurd h.1 (not_le.2 ha)
  have h := integral_cpow (a := a) (b := b) (r := p - 1)
    (Or.inr ⟨fun h ↦ hp (by linear_combination h), h0⟩)
  rwa [sub_add_cancel] at h

theorem poleTerm_eq_of_pole_one {d : AnalyticLFunctionData}
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1) (w : ℝ → ℂ) (x : ℝ) :
    poleTerm d w x = (d.polarOrder 1 : ℂ) * x * mellin w 1 := by
  unfold poleTerm
  rw [Finset.sum_eq_single (1 : ℂ)
    (fun p hp hne ↦ absurd (hpole p (Finsupp.mem_support_iff.1 hp)) hne)
    (fun h1 ↦ by
      have h0 : d.polarOrder 1 = 0 := by simpa using h1
      rw [h0]; simp)]
  rw [Complex.cpow_one]

theorem poleTerm_eq_of_pole_zero_one {d : AnalyticLFunctionData}
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1) (w : ℝ → ℂ) (x : ℝ) :
    poleTerm d w x =
      (d.polarOrder 1 : ℂ) * x * mellin w 1 + (d.polarOrder 0 : ℂ) * mellin w 0 := by
  classical
  unfold poleTerm
  have hsub : d.polarOrder.support ⊆ {0, 1} := fun p hp ↦ by
    rcases hpole p (Finsupp.mem_support_iff.mp hp) with h | h <;> simp [h]
  rw [Finset.sum_subset hsub (fun p _ hp ↦ by
    simp only [Finsupp.mem_support_iff, not_not] at hp
    rw [hp]; simp)]
  rw [Finset.sum_pair zero_ne_one, Complex.cpow_zero, Complex.cpow_one]
  ring

theorem norm_mellin_window_zero_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖mellin (window (1 / 2) 1 δ) 0‖ ≤ 2 := by
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have h1 := norm_mellin_window_sub_le (a := 1 / 2) (b := 1) le_rfl hδ hab (p := 0)
    (by simp) (by simp)
  have h2 : ‖∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ ≤ 2 * |(1 : ℝ) - 1 / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hy
      exact norm_cpow_sub_one_le_two hy.1.le (by simp) (by simp)
  have h3 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  rw [h3] at h2
  calc ‖mellin (window (1 / 2) 1 δ) 0‖
      = ‖(mellin (window (1 / 2) 1 δ) 0 - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)) +
          ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ := by rw [sub_add_cancel]
    _ ≤ ‖mellin (window (1 / 2) 1 δ) 0 - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ +
          ‖∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ 4 * δ + 1 := add_le_add h1 (by linarith)
    _ ≤ 2 := by linarith

theorem polarOrder_le_polarDeg (d : AnalyticLFunctionData) (p : ℂ) :
    (d.polarOrder p : ℝ) ≤ polarDeg d := by
  by_cases hp : p ∈ d.polarOrder.support
  · unfold polarDeg
    exact Finset.single_le_sum (f := fun q ↦ (d.polarOrder q : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hp
  · have h0 : d.polarOrder p = 0 := by simpa using hp
    rw [h0, Nat.cast_zero]
    exact polarDeg_nonneg d

end ManinKP.Kai

end

section

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

theorem ppCoeff_norm_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppCoeff w.1 pe‖ ≤ Real.log (ppNorm pe) := by
  unfold ppCoeff
  rw [norm_mul, norm_pow, log_absNorm_eq, Complex.norm_real,
    Real.norm_of_nonneg (log_absNorm_nonneg pe.1)]
  have h1 : ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (w.norm_le_one _)
  have hN : (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ (ppNorm pe : ℝ) := by
    unfold ppNorm
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero _) _
  calc Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1)
      ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 (log_absNorm_nonneg pe.1)
    _ = Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) := mul_one _
    _ ≤ Real.log (ppNorm pe) :=
        Real.log_le_log (by exact_mod_cast absNorm_pos_zf pe.1) hN

theorem rationalPrimeBelow_eq_minFac (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    rationalPrimeBelow pe.1 = (ppNorm pe).minFac := by
  have hp := prime_rationalPrimeBelow pe.1
  have h := absNorm_eq_rationalPrimeBelow_pow pe.1
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm pe.1
  have hf : ∀ f : ℕ, Ideal.absNorm pe.1.asIdeal = rationalPrimeBelow pe.1 ^ f → f ≠ 0 :=
    fun f hf h0 ↦ by
      rw [hf, h0, pow_zero] at h1; exact lt_irrefl _ h1
  unfold ppNorm
  rw [h, ← pow_mul, Nat.pow_minFac (Nat.mul_ne_zero (hf _ h) (Nat.succ_ne_zero _)),
    hp.minFac_eq]

theorem norm_lamOf_le (w : UnitaryIdealWeight K) (n : ℕ) :
    ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  unfold lamOf
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hfin : ∀ u : Finset (ppNorm (K := K) ⁻¹' {n}),
      ∑ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
    intro u
    have hterm : ∀ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ Real.log n := fun pe _ ↦ by
      have h := ppCoeff_norm_le w pe.1
      have e : ppNorm pe.1 = n := pe.2
      rwa [e] at h
    have hcard : u.card ≤ Module.finrank ℚ K := by
      have hinj : Function.Injective
          (fun pe : (ppNorm (K := K) ⁻¹' {n}) ↦ pe.1.1) := by
        intro pe pe' h
        have e : ppNorm pe.1 = n := pe.2
        have e' : ppNorm pe'.1 = n := pe'.2
        have h' : pe.1.1 = pe'.1.1 := h
        have hk : pe.1.2 = pe'.1.2 := by
          have h2 := NumberField.HeightOneSpectrum.one_lt_absNorm pe.1.1
          have h3 : ppNorm pe.1 = ppNorm pe'.1 := e.trans e'.symm
          unfold ppNorm at h3
          rw [← h'] at h3
          exact Nat.succ_injective (Nat.pow_right_injective h2 h3)
        exact Subtype.ext (Prod.ext h' hk)
      have hF : (u.image fun pe ↦ pe.1.1).filter
          (fun 𝔮 ↦ rationalPrimeBelow 𝔮 = n.minFac) = u.image fun pe ↦ pe.1.1 := by
        refine Finset.filter_true_of_mem fun 𝔮 h𝔮 ↦ ?_
        obtain ⟨pe, _, rfl⟩ := Finset.mem_image.1 h𝔮
        have e : ppNorm pe.1 = n := pe.2
        exact (rationalPrimeBelow_eq_minFac pe.1).trans (congrArg Nat.minFac e)
      have h := card_filter_rationalPrimeBelow_le_finrank (u.image fun pe ↦ pe.1.1) n.minFac
      rwa [hF, Finset.card_image_of_injective _ hinj] at h
    calc ∑ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ ∑ pe ∈ u, Real.log n := Finset.sum_le_sum hterm
      _ = (u.card : ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hln
  have hs : Summable fun pe : (ppNorm (K := K) ⁻¹' {n}) ↦ ‖ppCoeff w.1 pe.1‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hfin)

theorem norm_smooth_sub_block_le (w : UnitaryIdealWeight K) {x δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖(∑' n : ℕ, lamOf w.1 n * window (1 / 2) 1 δ (n / x)) -
        ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) := by
  classical
  have hx0 : 0 < x := by linarith
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have hδx0 : 0 ≤ δ * x := by positivity
  have hδx : δ * x ≤ x / 4 := by nlinarith
  have hmemI : ∀ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, x / 2 < n ∧ (n : ℝ) ≤ x ∧ 0 < n := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    exact ⟨Nat.lt_of_floor_lt hn.1, (Nat.le_floor_iff hx0.le).1 hn.2, by omega⟩
  have hout : ∀ n ∉ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      lamOf w.1 n * window (1 / 2) 1 δ (n / x) = 0 := fun n hn ↦ by
    have h0 : window (1 / 2) 1 δ (n / x) = 0 := by
      refine window_eq_zero hδ hab fun hmem ↦ hn ?_
      rw [Finset.mem_Ioc]
      have h1 : x / 2 < n := by
        have h := hmem.1
        rw [lt_div_iff₀ hx0] at h
        linarith
      have h2 : (n : ℝ) ≤ x := by
        have h := hmem.2
        rwa [div_le_one hx0] at h
      exact ⟨(Nat.floor_lt (by positivity)).2 h1, Nat.le_floor h2⟩
    rw [h0, mul_zero]
  rw [tsum_eq_sum hout, ← Finset.sum_sub_distrib]
  have hc0 : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx)
  have hpt : ∀ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      ‖lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n‖ ≤
        if n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊
          then (Module.finrank ℚ K : ℝ) * Real.log x else 0 := fun n hn ↦ by
    obtain ⟨h1, h2, h3⟩ := hmemI n hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast h3
    have hlam : ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log x :=
      (norm_lamOf_le w n).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log hn1 h2) (Nat.cast_nonneg _))
    have e : lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n =
        lamOf w.1 n * (window (1 / 2) 1 δ (n / x) - 1) := by ring
    rw [e, norm_mul]
    split_ifs with hB
    · calc ‖lamOf w.1 n‖ * ‖window (1 / 2) 1 δ (n / x) - 1‖
          ≤ ((Module.finrank ℚ K : ℝ) * Real.log x) * 1 :=
            mul_le_mul hlam (norm_window_sub_one_le hδ hab _) (norm_nonneg _) hc0
        _ = (Module.finrank ℚ K : ℝ) * Real.log x := mul_one _
    · rw [Finset.mem_union, not_or] at hB
      have g1 : x / 2 + δ * x < n := by
        by_contra hcon
        exact hB.1 (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hn).1, Nat.le_floor (not_lt.1 hcon)⟩)
      have g2 : (n : ℝ) ≤ x - δ * x := by
        by_contra hcon
        refine hB.2 (Finset.mem_Ioc.2 ⟨?_, (Finset.mem_Ioc.1 hn).2⟩)
        exact (Nat.floor_lt (by linarith)).2 (not_le.1 hcon)
      have hone : window (1 / 2) 1 δ (n / x) = 1 := by
        rw [window_apply, winD_zero_eq_one hδ (by rw [le_div_iff₀ hx0]; linarith)
          (by rw [div_le_iff₀ hx0]; linarith), Complex.ofReal_one]
      rw [hone, sub_self, norm_zero, mul_zero]
  have hB1 : ((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card : ℝ) ≤ δ * x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have h1 := Nat.floor_le (show 0 ≤ x / 2 + δ * x by positivity)
    have h2 := Nat.lt_floor_add_one (x / 2)
    linarith
  have hB2 : ((Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card : ℝ) ≤ δ * x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have h1 := Nat.floor_le hx0.le
    have h2 := Nat.lt_floor_add_one (x - δ * x)
    linarith
  have hcard : (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
      (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) ≤
      2 * δ * x + 2 := by
    have h1 : ((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card ≤
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card + (Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
    have h2 : (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) ≤
        ((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card : ℝ) +
          ((Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card : ℝ) := by exact_mod_cast h1
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ‖lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (if n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊
            then (Module.finrank ℚ K : ℝ) * Real.log x else 0) := Finset.sum_le_sum hpt
    _ = ∑ n ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
          (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊),
          (Module.finrank ℚ K : ℝ) * Real.log x := Finset.sum_ite_mem _ _ _
    _ = (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
          (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) *
          ((Module.finrank ℚ K : ℝ) * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * δ * x + 2) * ((Module.finrank ℚ K : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_right hcard hc0
    _ = (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) := by ring

noncomputable def winConst : ℝ := Classical.choose smoothWeight_window

theorem winConst_pos : 0 < winConst := (Classical.choose_spec smoothWeight_window).1

theorem smoothWeight_window' {a b δ : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) :
    SmoothWeight (window a b δ) b (64 * (b + 1) ^ 2 + winConst * (b + 1) ^ 6 * (δ⁻¹) ^ 4) :=
  (Classical.choose_spec smoothWeight_window).2 a b δ ha hδ hab

noncomputable def excCount (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ)

theorem excCount_nonneg (d : AnalyticLFunctionData) (E : Finset ℂ) : 0 ≤ excCount d E :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

noncomputable def blockConst : ℝ := efConst * (256 + 16384 * winConst) + 3

theorem blockConst_pos : 0 < blockConst := by
  have h1 := efConst_pos
  have h2 := winConst_pos
  unfold blockConst
  positivity

theorem lamOf_block_sqrtLog01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith

  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hκ, ← ht]
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (by norm_num) (div_pos hc₀ (by linarith))
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hx0).2 h3
  have ht1 : 1 ≤ t := by
    rw [ht]
    have h := Real.sqrt_le_sqrt hlogx
    rwa [Real.sqrt_one] at h
  have hL : t ^ 2 = Real.log x := by rw [ht]; exact Real.sq_sqrt (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-(κ / 5) * t) := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 < η := by rw [hη]; exact Real.exp_pos _
  have hη1 : η ≤ 1 := by
    rw [hη]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have hη5 : Real.exp (-κ * t) = η ^ 5 := by
    rw [hη, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hxη : 1 ≤ x * η := by
    have h1 : κ / 5 * t ≤ t := by nlinarith
    have h2 : t ≤ t ^ 2 := by nlinarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log x + -(κ / 5) * t) := Real.exp_le_exp.2 (by linarith)
      _ = x * η := by rw [Real.exp_add, Real.exp_log hx0, hη]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = η / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδdef]; linarith
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have hW := smoothWeight_window' (a := 1 / 2) (b := 1) (δ := δ) le_rfl hδ hab

  have hA1 := norm_smooth_sub_block_le w (x := x) (δ := δ) hx1 hδ hδ4
  have hR := explicit_formula_sqrtLog_weight w d hcoeff hd hH hH0 hW E hc₀ hQ hD hzf hx hcond
  rw [← hκ, ← ht, poleTerm_eq_of_pole_zero_one hpole, hη5] at hR
  have hM1 := norm_mellin_window_one_sub_le (a := 1 / 2) (b := 1) (δ := δ) (by norm_num) hδ hab
  have hc1 : (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [hc1] at hM1

  have hBη : (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5 ≤
      (256 + 16384 * winConst) * η := by
    have hinv : δ⁻¹ = 4 * η⁻¹ := by rw [hδdef, inv_div, div_eq_mul_inv]
    have h1 : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
    have h5 : η ^ 5 ≤ η := by
      calc η ^ 5 = η * η ^ 4 := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη0.le hη1) hη0.le
        _ = η := mul_one η
    have hw := winConst_pos
    calc (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5
        = 256 * η ^ 5 + 16384 * winConst * (η⁻¹ * η) ^ 4 * η := by rw [hinv]; ring
      _ = 256 * η ^ 5 + 16384 * winConst * η := by rw [h1]; ring
      _ ≤ 256 * η + 16384 * winConst * η := by linarith
      _ = (256 + 16384 * winConst) * η := by ring

  have hρ0 : ∀ ρ ∈ E, ρ ≠ 0 := fun ρ hρ h0 ↦ by
    have h := (hE ρ hρ).1
    rw [h0, Complex.zero_re] at h
    exact lt_irrefl _ h
  have hxI : ∀ ρ ∈ E, (x : ℂ) ^ ρ * (∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) =
      ((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ := fun ρ hρ ↦ by
    rw [integral_cpow_sub_one (by norm_num) (by norm_num) (hρ0 ρ hρ)]
    have e2 : x / 2 = x * (1 / 2) := by ring
    have h2 : ((x / 2 : ℝ) : ℂ) ^ ρ = (x : ℂ) ^ ρ * (((1 / 2 : ℝ)) : ℂ) ^ ρ := by
      rw [e2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx0.le (by norm_num)]
    rw [h2, Complex.ofReal_one, Complex.one_cpow]
    ring
  have hxρ : ∀ ρ ∈ E, ‖(x : ℂ) ^ ρ‖ ≤ x := fun ρ hρ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (hE ρ hρ).2
      _ = x := Real.rpow_one x
  have hA3 : ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
      (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1))‖ ≤
      excCount d E * (x * (4 * δ)) := by
    unfold excCount
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hxρ ρ hρ)
        (norm_mellin_window_sub_le le_rfl hδ hab (hE ρ hρ).1.le (hE ρ hρ).2)
        (norm_nonneg _) hx0.le) (Nat.cast_nonneg _)
  have hsum : (∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin (window (1 / 2) 1 δ) ρ) -
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
        (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [← hxI ρ hρ]
    ring

  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑' n : ℕ, lamOf w.1 n * window (1 / 2) 1 δ (n / x) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n := ⟨_, rfl⟩
  obtain ⟨M1, hMdef⟩ : ∃ M1 : ℂ, M1 = mellin (window (1 / 2) 1 δ) 1 := ⟨_, rfl⟩
  obtain ⟨SM, hSM⟩ : ∃ SM : ℂ, SM =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin (window (1 / 2) 1 δ) ρ := ⟨_, rfl⟩
  obtain ⟨A3, hA3def⟩ : ∃ A3 : ℂ, A3 = ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
      (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) := ⟨_, rfl⟩
  obtain ⟨SI, hSI⟩ : ∃ SI : ℂ, SI =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ) := ⟨_, rfl⟩
  rw [← hS, ← hT] at hA1
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℂ, M0 = mellin (window (1 / 2) 1 δ) 0 := ⟨_, rfl⟩
  have hM0 : ‖M0‖ ≤ 2 := by rw [hM0def]; exact norm_mellin_window_zero_le hδ hδ4
  rw [← hS, ← hMdef, ← hSM, ← hM0def] at hR
  rw [← hMdef] at hM1
  rw [← hA3def] at hA3
  rw [← hSM, ← hA3def, ← hSI] at hsum
  rw [← hT, ← hSI]
  have key : T - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) + SI =
      -(S - T) + (S - ((d.polarOrder 1 : ℂ) * x * M1 + (d.polarOrder 0 : ℂ) * M0) + SM) +
        (d.polarOrder 1 : ℂ) * x * (M1 - 1 / 2) - A3 + (d.polarOrder 0 : ℂ) * M0 := by
    linear_combination (-1 : ℂ) * hsum
  have hA0 : ‖(d.polarOrder 0 : ℂ) * M0‖ ≤ (d.polarOrder 0 : ℝ) * 2 := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hM0 (Nat.cast_nonneg _)
  have hA2 : ‖(d.polarOrder 1 : ℂ) * x * (M1 - 1 / 2)‖ ≤ (d.polarOrder 1 : ℝ) * x * (2 * δ) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact mul_le_mul_of_nonneg_left hM1 (mul_nonneg (Nat.cast_nonneg _) hx0.le)
  have hnorm : ‖T - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) + SI‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) +
        efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 +
        (d.polarOrder 1 : ℝ) * x * (2 * δ) + excCount d E * (x * (4 * δ)) +
        (d.polarOrder 0 : ℝ) * 2 := by
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ hR)) hA2)) hA3)) hA0)
    rw [norm_neg]; exact hA1
  refine hnorm.trans ?_

  have hef := efConst_pos
  have hwc := winConst_pos
  have hlc : 0 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) :=
    lcond_nonneg d hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
  have hexc := excCount_nonneg d E
  have hdeg : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ (d.polarOrder 1 : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log x := by linarith
  have hU : 0 ≤ x * Real.log x * η := by positivity
  have hU1 : x * η ≤ x * Real.log x * η := by
    have : x * η * 1 ≤ x * η * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx (by positivity)
    linarith
  have t1 : (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) ≤
      3 * (Module.finrank ℚ K : ℝ) * (x * Real.log x * η) := by
    have h2 : 2 * δ * x + 2 ≤ 3 * (x * η) := by rw [hδdef]; linarith
    calc (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2)
        ≤ (Module.finrank ℚ K : ℝ) * Real.log x * (3 * (x * η)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hdeg hL0)
      _ = 3 * (Module.finrank ℚ K : ℝ) * (x * Real.log x * η) := by ring
  have t2 : efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 ≤
      efConst * (256 + 16384 * winConst) * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) *
        (x * Real.log x * η) := by
    have hk : 0 ≤ efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x := by positivity
    have hk2 : 0 ≤ efConst * (256 + 16384 * winConst) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) := by positivity
    calc efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5
        = (efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x) *
            ((64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5) := by
          ring
      _ ≤ (efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x) *
            ((256 + 16384 * winConst) * η) := mul_le_mul_of_nonneg_left hBη hk
      _ = efConst * (256 + 16384 * winConst) *
            lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * η) := by ring
      _ ≤ efConst * (256 + 16384 * winConst) *
            lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) :=
          mul_le_mul_of_nonneg_left hU1 hk2
  have t3 : (d.polarOrder 1 : ℝ) * x * (2 * δ) ≤ 3 * (d.polarOrder 1 : ℝ) * (x * Real.log x * η) := by
    have h2 : x * (2 * δ) ≤ 3 * (x * Real.log x * η) := by
      rw [hδdef]
      have : 0 ≤ x * η := by positivity
      linarith
    calc (d.polarOrder 1 : ℝ) * x * (2 * δ) = (d.polarOrder 1 : ℝ) * (x * (2 * δ)) := by ring
      _ ≤ (d.polarOrder 1 : ℝ) * (3 * (x * Real.log x * η)) := mul_le_mul_of_nonneg_left h2 ho
      _ = 3 * (d.polarOrder 1 : ℝ) * (x * Real.log x * η) := by ring
  have t4 : excCount d E * (x * (4 * δ)) ≤ 3 * excCount d E * (x * Real.log x * η) := by
    have h2 : x * (4 * δ) ≤ 3 * (x * Real.log x * η) := by
      rw [hδdef]
      have : 0 ≤ x * η := by positivity
      linarith
    calc excCount d E * (x * (4 * δ)) ≤ excCount d E * (3 * (x * Real.log x * η)) :=
          mul_le_mul_of_nonneg_left h2 hexc
      _ = 3 * excCount d E * (x * Real.log x * η) := by ring
  have hp0 : (d.polarOrder 0 : ℝ) ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) := by
    have h1 := polarOrder_le_polarDeg d 0
    have h2 := log_conductor_nonneg d
    have h3 : 0 ≤ (d.degree : ℝ) * Real.log (H + 5) :=
      mul_nonneg (Nat.cast_nonneg _) (by have := one_le_log_add_five hH0; linarith)
    have h4 : 0 ≤ (Module.finrank ℚ K : ℝ) * hlConst :=
      mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg
    unfold lcond
    linarith
  have hone : 1 ≤ x * Real.log x * η := hxη.trans hU1
  have t5 : (d.polarOrder 0 : ℝ) * 2 ≤
      2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) := by
    calc (d.polarOrder 0 : ℝ) * 2 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * 2 :=
          mul_le_mul_of_nonneg_right hp0 (by norm_num)
      _ = 2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * 1 := by ring
      _ ≤ 2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) :=
          mul_le_mul_of_nonneg_left hone (by linarith)
  have hcoef : (efConst * (256 + 16384 * winConst) + 2) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
        3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) := by
    unfold blockConst
    have h1 : 0 ≤ efConst * (256 + 16384 * winConst) *
        ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) := by positivity
    have e : (efConst * (256 + 16384 * winConst) + 3) *
        (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) =
        ((efConst * (256 + 16384 * winConst) + 2) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
          3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E) +
        (efConst * (256 + 16384 * winConst) *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) +
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst)) := by ring
    rw [e]
    linarith only [h1, hlc]
  calc (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) +
        efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 +
        (d.polarOrder 1 : ℝ) * x * (2 * δ) + excCount d E * (x * (4 * δ)) +
        (d.polarOrder 0 : ℝ) * 2
      ≤ ((efConst * (256 + 16384 * winConst) + 2) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
          3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E) * (x * Real.log x * η) := by linarith
    _ ≤ (blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
          (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E)) *
          (x * Real.log x * η) := mul_le_mul_of_nonneg_right hcoef hU
    _ = blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
          (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x * η := by
        ring

theorem lamOf_block_sqrtLog (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log x)) :=
  lamOf_block_sqrtLog01 w d hcoeff hd hH hH0 (fun p hp ↦ Or.inr (hpole p hp)) E hE hc₀ hQ hD hzf
    hx hcond

end ManinKP.Kai

end

section

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

noncomputable def psiLam (w : MultiplicativeIdealWeight K) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, lamOf w n

noncomputable def mainP (d : AnalyticLFunctionData) (E : Finset ℂ) (u : ℝ) : ℂ :=
  (d.polarOrder 1 : ℂ) * u - ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)

noncomputable def excInv (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ) * ‖ρ‖⁻¹

noncomputable def excW (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ) * (1 + ‖ρ‖⁻¹)

theorem excW_eq (d : AnalyticLFunctionData) (E : Finset ℂ) :
    excW d E = excCount d E + excInv d E := by
  unfold excW excCount excInv
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

theorem excInv_nonneg (d : AnalyticLFunctionData) (E : Finset ℂ) : 0 ≤ excInv d E :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (norm_nonneg _))

theorem telescope_norm (g : ℕ → ℂ) (e : ℕ → ℝ) (J : ℕ)
    (h : ∀ j < J, ‖g j - g (j + 1)‖ ≤ e j) :
    ‖g 0 - g J‖ ≤ ∑ j ∈ Finset.range J, e j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have h2 := h J (Nat.lt_succ_self J)
    calc ‖g 0 - g (J + 1)‖ = ‖(g 0 - g J) + (g J - g (J + 1))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖g 0 - g J‖ + ‖g J - g (J + 1)‖ := norm_add_le _ _
      _ ≤ ∑ j ∈ Finset.range J, e j + e J := add_le_add h1 h2

theorem exists_dyadic {y : ℝ} (hy : 1 ≤ y) :
    ∃ J : ℕ, (2 : ℝ) ^ J ≤ y ∧ y < (2 : ℝ) ^ (J + 1) := by
  have hf : ⌊y⌋₊ ≠ 0 := (Nat.floor_pos.2 hy).ne'
  refine ⟨Nat.log 2 ⌊y⌋₊, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 hf
    have h' : ((2 ^ Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    have h2 := Nat.floor_le (by linarith : 0 ≤ y)
    push_cast at h'
    linarith
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y⌋₊
    have h' : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    have h2 := Nat.lt_floor_add_one y
    push_cast at h'
    linarith

theorem norm_psiLam_le (w : UnitaryIdealWeight K) {u : ℝ} (hu : 1 ≤ u) :
    ‖psiLam w.1 u‖ ≤ (Module.finrank ℚ K : ℝ) * u * Real.log u := by
  unfold psiLam
  have hu0 : 0 ≤ u := by linarith
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊u⌋₊,
      ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log u := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    have h2 : (n : ℝ) ≤ u := (Nat.le_floor_iff hu0).1 hn.2
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn.1
    exact (norm_lamOf_le w n).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn1 h2) (Nat.cast_nonneg _))
  calc ‖∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, lamOf w.1 n‖
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, ‖lamOf w.1 n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, (Module.finrank ℚ K : ℝ) * Real.log u :=
        Finset.sum_le_sum hpt
    _ = (⌊u⌋₊ : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log u) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    _ ≤ u * ((Module.finrank ℚ K : ℝ) * Real.log u) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hu0)
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hu))
    _ = (Module.finrank ℚ K : ℝ) * u * Real.log u := by ring

theorem norm_mainP_le (d : AnalyticLFunctionData) (E : Finset ℂ)
    (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1) {u : ℝ} (hu : 1 ≤ u) :
    ‖mainP d E u‖ ≤ u * ((d.polarOrder 1 : ℝ) + excInv d E) := by
  have hu0 : 0 < u := by linarith
  unfold mainP
  have h1 : ‖(d.polarOrder 1 : ℂ) * (u : ℂ)‖ = (d.polarOrder 1 : ℝ) * u := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have h2 : ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤ u * excInv d E := by
    unfold excInv
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
      div_eq_mul_inv]
    have h3 : u ^ ρ.re ≤ u :=
      (Real.rpow_le_rpow_of_exponent_le hu (hE ρ hρ).2).trans_eq (Real.rpow_one u)
    calc (zmult d ρ : ℝ) * (u ^ ρ.re * ‖ρ‖⁻¹) ≤ (zmult d ρ : ℝ) * (u * ‖ρ‖⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (norm_nonneg _))) (Nat.cast_nonneg _)
      _ = u * ((zmult d ρ : ℝ) * ‖ρ‖⁻¹) := by ring
  calc ‖(d.polarOrder 1 : ℂ) * (u : ℂ) - ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖
      ≤ ‖(d.polarOrder 1 : ℂ) * (u : ℂ)‖ + ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ :=
        norm_sub_le _ _
    _ ≤ (d.polarOrder 1 : ℝ) * u + u * excInv d E := by rw [h1]; linarith
    _ = u * ((d.polarOrder 1 : ℝ) + excInv d E) := by ring

theorem block_step01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {u : ℝ} (hu : 3 ≤ u) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log u)) :
    ‖(psiLam w.1 u - mainP d E u) - (psiLam w.1 (u / 2) - mainP d E (u / 2))‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * u * Real.log u *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log u)) := by
  have h := lamOf_block_sqrtLog01 w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hu hcond
  have hT : ∑ n ∈ Finset.Ioc ⌊u / 2⌋₊ ⌊u⌋₊, lamOf w.1 n =
      psiLam w.1 u - psiLam w.1 (u / 2) := by
    unfold psiLam
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
      (Nat.floor_mono (by linarith : u / 2 ≤ u))]
    ring
  have e3 : ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u : ℂ) ^ ρ - ((u / 2 : ℝ) : ℂ) ^ ρ) / ρ) =
      (∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) -
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u / 2 : ℝ) : ℂ) ^ ρ / ρ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hc : (u : ℂ) / 2 = ((u / 2 : ℝ) : ℂ) := by push_cast; ring
  have e : (psiLam w.1 u - mainP d E u) - (psiLam w.1 (u / 2) - mainP d E (u / 2)) =
      (∑ n ∈ Finset.Ioc ⌊u / 2⌋₊ ⌊u⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((u : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u : ℂ) ^ ρ - ((u / 2 : ℝ) : ℂ) ^ ρ) / ρ) := by
    rw [hT, e3, hc]
    unfold mainP
    have hc2 : ((u / 2 : ℝ) : ℂ) = (u : ℂ) - ((u / 2 : ℝ) : ℂ) := by push_cast; ring
    linear_combination (d.polarOrder 1 : ℂ) * hc2
  rw [e]
  exact h

noncomputable def sharpConst : ℝ := 2 * blockConst + 2

theorem sharpConst_pos : 0 < sharpConst := by
  have := blockConst_pos
  unfold sharpConst
  linarith

theorem lamOf_sharp_sqrtLog01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excW d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hκ, ← ht]
  rw [← ht] at hcond
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (by norm_num) (div_pos hc₀ (by linarith))
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hx0).2 h3
  have ht1 : 1 ≤ t := by
    rw [ht]
    have h := Real.sqrt_le_sqrt hlogx
    rwa [Real.sqrt_one] at h
  have hL : t ^ 2 = Real.log x := by rw [ht]; exact Real.sq_sqrt (by linarith)
  have hκt : κ * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right hκ2 (by linarith)
  have htt : t ≤ t ^ 2 := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.exp (-(κ / 10) * t) := ⟨_, rfl⟩
  rw [← hθ]
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.exp_pos _

  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt x := ⟨_, rfl⟩
  have hyy : y * y = x := by rw [hy]; exact Real.mul_self_sqrt hx0.le
  have hy3 : 3 ≤ y := by
    rw [hy]
    have h := Real.sqrt_le_sqrt (show (3 : ℝ) ^ 2 ≤ x by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hy0 : 0 < y := by linarith
  have hlogy : Real.log y = Real.log x / 2 := by rw [hy]; exact Real.log_sqrt hx0.le
  have hyθ : y ≤ x * θ := by
    have h1 : 1 ≤ θ * y := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(κ / 10) * t + Real.log y) :=
            Real.exp_le_exp.2 (by rw [hlogy, ← hL]; linarith)
        _ = θ * y := by rw [Real.exp_add, Real.exp_log hy0, hθ]
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * (θ * y) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = x * θ := by rw [← hyy]; ring
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic (by linarith : (1 : ℝ) ≤ y)
  have hxj : ∀ j ≤ J, y ≤ x / 2 ^ j ∧ x / 2 ^ j ≤ x := fun j hj ↦ by
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    constructor
    · rw [le_div_iff₀ hp]
      calc y * 2 ^ j ≤ y * y := mul_le_mul_of_nonneg_left (h2.trans hJ1) hy0.le
        _ = x := hyy
    · exact div_le_self hx0.le h1

  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt = lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
      (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E := ⟨_, rfl⟩
  have hlc : 0 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) :=
    lcond_nonneg d hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
  have hexc := excCount_nonneg d E
  have hinv := excInv_nonneg d E
  have hdeg : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ (d.polarOrder 1 : ℝ) := Nat.cast_nonneg _
  have hWt0 : (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) ≤ Wt := by rw [hWt]; linarith
  have hWtn : 0 ≤ Wt := by linarith
  have hbc := blockConst_pos
  have hL0 : 0 ≤ Real.log x := by linarith

  have hstep : ∀ j < J,
      ‖(psiLam w.1 (x / 2 ^ j) - mainP d E (x / 2 ^ j)) -
          (psiLam w.1 (x / 2 ^ (j + 1)) - mainP d E (x / 2 ^ (j + 1)))‖ ≤
        blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := hxj j hj.le
    have hu3 : 3 ≤ x / 2 ^ j := hy3.trans h1
    have hu0 : 0 < x / 2 ^ j := by linarith
    have hlog1 : Real.log x / 2 ≤ Real.log (x / 2 ^ j) := by
      rw [← hlogy]; exact Real.log_le_log hy0 h1
    have hlog2 : Real.log (x / 2 ^ j) ≤ Real.log x := Real.log_le_log hu0 h2
    have hsq : t / 2 ≤ Real.sqrt (Real.log (x / 2 ^ j)) := by
      have e4 : (t / 2) ^ 2 = Real.log x / 4 := by rw [← hL]; ring
      have h := Real.sqrt_le_sqrt (show (t / 2) ^ 2 ≤ Real.log (x / 2 ^ j) by linarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    have hb := block_step01 w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hu3 (hcond.trans hsq)
    rw [← hκ, ← hWt] at hb
    have e2 : x / 2 ^ j / 2 = x / 2 ^ (j + 1) := by rw [pow_succ, div_div]
    rw [e2] at hb
    refine hb.trans ?_
    have hexp : Real.exp (-(κ / 5) * Real.sqrt (Real.log (x / 2 ^ j))) ≤ θ := by
      rw [hθ]
      have h5 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ κ / 5)
      exact Real.exp_le_exp.2 (by linarith)
    have eu : x / 2 ^ j = x * (1 / 2) ^ j := by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [eu] at hlog2 hexp hu0 ⊢
    have hk : 0 ≤ blockConst * Wt * (x * (1 / 2) ^ j) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog2 hk) hexp (Real.exp_pos _).le
      (mul_nonneg hk hL0)
  have htel := telescope_norm (fun j ↦ psiLam w.1 (x / 2 ^ j) - mainP d E (x / 2 ^ j))
    (fun j ↦ blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ) J hstep
  beta_reduce at htel
  have hgeo : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 :=
    sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_geometric_two
  have hsumE : ∑ j ∈ Finset.range J, blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ ≤
      2 * blockConst * Wt * x * Real.log x * θ := by
    have e : ∀ j : ℕ, blockConst * Wt * (x * (1 / 2 : ℝ) ^ j) * Real.log x * θ =
        (blockConst * Wt * x * Real.log x * θ) * (1 / 2 : ℝ) ^ j := fun j ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ e j, ← Finset.mul_sum]
    calc (blockConst * Wt * x * Real.log x * θ) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j
        ≤ (blockConst * Wt * x * Real.log x * θ) * 2 :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 2 * blockConst * Wt * x * Real.log x * θ := by ring

  obtain ⟨hJa, hJb⟩ := hxj J le_rfl
  have hxJ2 : x / 2 ^ J ≤ 2 * y := by
    rw [div_le_iff₀ (by positivity)]
    have h : y * y ≤ y * (2 ^ J * 2) :=
      mul_le_mul_of_nonneg_left (by rw [← pow_succ]; exact hJ2.le) hy0.le
    rw [← hyy]; linarith
  have hu1 : 1 ≤ x / 2 ^ J := by linarith
  have hψ := norm_psiLam_le w hu1
  have hP := norm_mainP_le d E hE hu1
  have hlogJ : Real.log (x / 2 ^ J) ≤ Real.log x := Real.log_le_log (by linarith) hJb
  have htail : ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖ ≤
      2 * (x * θ) * Real.log x *
        ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by
    have hA : (Module.finrank ℚ K : ℝ) * (x / 2 ^ J) * Real.log (x / 2 ^ J) ≤
        (x / 2 ^ J) * Real.log x * (Module.finrank ℚ K : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlogJ
        (mul_nonneg hdeg (by linarith : (0 : ℝ) ≤ x / 2 ^ J))
      linarith
    have hB : (x / 2 ^ J) * ((d.polarOrder 1 : ℝ) + excInv d E) ≤
        (x / 2 ^ J) * Real.log x * ((d.polarOrder 1 : ℝ) + excInv d E) := by
      have h0 : 0 ≤ (x / 2 ^ J) * ((d.polarOrder 1 : ℝ) + excInv d E) :=
        mul_nonneg (by linarith) (by linarith)
      have h := mul_le_mul_of_nonneg_left hlogx h0
      linarith
    have hC : (x / 2 ^ J) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) ≤
        2 * (x * θ) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by
      have h0 : 0 ≤ Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) :=
        mul_nonneg hL0 (by linarith)
      have h1 : x / 2 ^ J ≤ 2 * (x * θ) := by linarith
      have h := mul_le_mul_of_nonneg_right h1 h0
      linarith
    calc ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖
        ≤ ‖psiLam w.1 (x / 2 ^ J)‖ + ‖mainP d E (x / 2 ^ J)‖ := norm_sub_le _ _
      _ ≤ 2 * (x * θ) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by linarith

  have hg0 : psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [pow_zero, div_one]
    unfold psiLam mainP
    have hI : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext n; rw [Finset.mem_Icc, Finset.mem_Ioc]; exact Iff.rfl
    rw [hI]
    ring
  rw [← hg0]
  have hWeq : lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
      (d.polarOrder 1 : ℝ) + excW d E = Wt + excInv d E := by
    rw [excW_eq, hWt]; ring
  rw [hWeq]
  have hX : 0 ≤ x * Real.log x * θ := by positivity
  have h1 : 0 ≤ blockConst * excInv d E * (x * Real.log x * θ) := by positivity
  have h2 : ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ)) * (x * Real.log x * θ) ≤
      Wt * (x * Real.log x * θ) := mul_le_mul_of_nonneg_right hWt0 hX
  calc ‖psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)‖
      = ‖((psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)) -
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))) +
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))‖ := by rw [sub_add_cancel]
    _ ≤ ‖(psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)) -
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))‖ +
          ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖ := norm_add_le _ _
    _ ≤ 2 * blockConst * Wt * x * Real.log x * θ +
          2 * (x * θ) * Real.log x *
            ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) :=
        add_le_add (htel.trans hsumE) htail
    _ ≤ sharpConst * (Wt + excInv d E) * x * Real.log x * θ := by
        unfold sharpConst
        nlinarith

theorem lamOf_sharp_sqrtLog (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excW d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) :=
  lamOf_sharp_sqrtLog01 w d hcoeff hd hH hH0 (fun p hp ↦ Or.inr (hpole p hp)) E hE hc₀ hQ hD hzf
    hx hcond

end ManinKP.Kai

end
end

-- Mathproof.Manin72Full.Kai.GrossenPNTZeta
section
section

open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

theorem ppSum_eq_sum_lamOf (w : MultiplicativeIdealWeight K) (N : ℕ) :
    ppSum w N = ∑ n ∈ Finset.Icc 1 N, lamOf w n := by
  have h1 : ∀ n ∈ Finset.Icc 1 N, lamOf w n =
      ∑ pe ∈ ppS K N, (ppNorm (K := K) ⁻¹' {n}).indicator (ppCoeff w) pe := by
    intro n hn
    unfold lamOf
    rw [tsum_subtype (ppNorm (K := K) ⁻¹' {n}) (ppCoeff w)]
    refine tsum_eq_sum fun pe hpe => ?_
    refine Set.indicator_of_notMem (fun h => hpe ?_) _
    have h' : ppNorm pe = n := h
    exact mem_ppS.mpr (h'.le.trans (Finset.mem_Icc.mp hn).2)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold ppSum
  refine Finset.sum_congr rfl fun pe hpe => ?_
  rw [Finset.sum_eq_single (ppNorm pe)]
  · rw [Set.indicator_of_mem (show pe ∈ ppNorm (K := K) ⁻¹' {ppNorm pe} from rfl)]
    rfl
  · intro n _ hne
    rw [Set.indicator_of_notMem (show pe ∉ ppNorm (K := K) ⁻¹' {n} from fun h => hne (show ppNorm pe = n from h).symm)]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨ppNorm_pos pe, mem_ppS.mp hpe⟩) h

theorem trivialPsi : TrivialPsi := by
  intro K _ _
  refine ⟨(Module.finrank ℚ K : ℝ), Nat.cast_nonneg _, fun w N => ?_⟩
  rw [ppSum_eq_sum_lamOf]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ n ∈ Finset.Icc 1 N,
      ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * (1 + Real.log N) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    refine (norm_lamOf_le w n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  apply le_of_eq
  ring

theorem shiftBound_mono {d : AnalyticLFunctionData} {H H' : ℝ} (h : ShiftBound d H)
    (hH : H ≤ H') : ShiftBound d H' :=
  ⟨fun μ hμ => ⟨(h.1 μ hμ).1, (h.1 μ hμ).2.trans hH⟩,
    fun ν hν => ⟨(h.2 ν hν).1, (h.2 ν hν).2.trans hH⟩⟩

theorem ppSum_sharp (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hp : d.polarOrder = 0) (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    (hEW : excW d E ≤ 3)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hNQ : Real.log ((d.conductor : ℕ) : ℝ) ≤ Q) (hdD : (d.degree : ℝ) ≤ D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖ppSum w.1 ⌊x⌋₊ + ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (Real.sqrt (Real.log x) / 2 +
          ((Module.finrank ℚ K : ℝ) * hlConst + (Module.finrank ℚ K : ℝ) + 3)) * x *
          Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) := by
  have hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1 :=
    fun p h => absurd (by rw [hp]; rfl) h
  have h := lamOf_sharp_sqrtLog w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hx hcond
  have h1 : d.polarOrder 1 = 0 := by rw [hp]; rfl
  rw [← ppSum_eq_sum_lamOf, h1] at h
  simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at h
  refine h.trans ?_
  have hpd : polarDeg d = 0 := by
    unfold polarDeg
    rw [hp]
    simp
  have hl5 : 0 ≤ Real.log (H + 5) := by
    have := one_le_log_add_five hH0
    linarith
  have hdl : (d.degree : ℝ) * Real.log (H + 5) ≤ D * Real.log (H + 5) :=
    mul_le_mul_of_nonneg_right hdD hl5
  have hW : lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
      excW d E ≤ Real.sqrt (Real.log x) / 2 +
        ((Module.finrank ℚ K : ℝ) * hlConst + (Module.finrank ℚ K : ℝ) + 3) := by
    unfold lcond
    rw [hpd]
    linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hW sharpConst_pos.le) hx0) hl0) (Real.exp_pos _).le

theorem CardFor.log_cond_le {w : UnitaryIdealWeight K} {d : AnalyticLFunctionData} {H D : ℝ}
    {q : ℕ} (hc : CardFor w d H D q) (hD : 1 ≤ D) (hq : 1 ≤ q) {L B : ℝ} (hL : 1 ≤ L)
    (hB : 0 < B) (hqL : (q : ℝ) ≤ L ^ B) :
    Real.log ((d.conductor : ℕ) : ℝ) ≤ Real.log D + D * B * Real.log L := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL0 : (0 : ℝ) < L := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hN : (0 : ℝ) < ((d.conductor : ℕ) : ℝ) := by exact_mod_cast d.conductor.pos
  have h1 : Real.log ((d.conductor : ℕ) : ℝ) ≤ Real.log (D * (q : ℝ) ^ D) :=
    Real.log_le_log hN hc.cond
  rw [Real.log_mul hD0.ne' (Real.rpow_pos_of_pos hq0 D).ne', Real.log_rpow hq0] at h1
  have h2 : Real.log (q : ℝ) ≤ B * Real.log L := by
    rw [← Real.log_rpow hL0]
    exact Real.log_le_log hq0 hqL
  have h3 : D * Real.log (q : ℝ) ≤ D * (B * Real.log L) :=
    mul_le_mul_of_nonneg_left h2 hD0.le
  linarith

theorem le_log_of_exp_le {M x : ℝ} (hx : 0 < x) (h : Real.exp M ≤ x) : M ≤ Real.log x :=
  (Real.le_log_iff_exp_le hx).mpr h

theorem genericPNT : GenericPNT := by
  intro K _ _ D A B hD hA hB w₀ d₀ hZ
  obtain ⟨c, hc, hzfc⟩ := zeroFree_complex
  have hD0 : (0 : ℝ) < D := by linarith
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hn
  set Q₀ : ℝ := Real.log ((d₀.conductor : ℕ) : ℝ) with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := log_conductor_nonneg d₀
  set Dbig : ℝ := (d₀.degree : ℝ) + 2 * D with hDbig
  have hDbig0 : 0 < Dbig := by
    have : (0 : ℝ) ≤ (d₀.degree : ℝ) := Nat.cast_nonneg _
    linarith
  set κ : ℝ := min (1 / 2) (c / (1 + 2 * Dbig)) / 10 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]
    have : 0 < c / (1 + 2 * Dbig) := div_pos hc (by linarith)
    have : 0 < min (1 / 2 : ℝ) (c / (1 + 2 * Dbig)) := lt_min (by norm_num) this
    linarith
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_log_le_sqrt
    (Q₀ + 2 * Real.log D + Dbig * Real.log (2 * D + 5)) (2 * D * B + Dbig * B)
  obtain ⟨L₂, hL₂1, hL₂⟩ := exists_exp_sqrt_le κ (n * hlConst + n + 3) A hκ0
  refine ⟨sharpConst, max (Real.exp (max L₁ L₂)) 9, ?_⟩
  intro x hx q hq hqL S hS0 hSL w₁ w₂ d₁ d₂ hsq c1 c2 hp1 hp2
  have hx9 : 9 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hLmax : max L₁ L₂ ≤ L := le_log_of_exp_le hx0 ((le_max_left _ _).trans hx)
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hLmax
  have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans hLmax
  have hL1 : 1 ≤ L := hL₁1.trans hLL₁
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set H : ℝ := D * (S + 1) with hH
  have hHD : D ≤ H := by rw [hH]; nlinarith
  have hH0 : 0 ≤ H := by linarith
  have h341 : Pos341 d₀ d₁ d₂ :=
    pos341_of_weights w₀ w₁ w₂ hZ.coeff c1.coeff c2.coeff hZ.one hsq
  have hN1 := c1.log_cond_le hD hq hL1 hB hqL
  have hN2 := c2.log_cond_le hD hq hL1 hB hqL
  set Qbig : ℝ := Q₀ + 2 * (Real.log D + D * B * Real.log L) with hQbig
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hDBL : 0 ≤ D * B * Real.log L := by positivity
  have hQbig0 : 0 ≤ Qbig := by rw [hQbig]; linarith
  have hbig : ∀ t : ℝ, logAnCond d₀ d₁ d₂ H t ≤
      Qbig + Dbig * Real.log (2 * |t| + H + 5) := by
    intro t
    have hl5 : 0 ≤ Real.log (2 * |t| + H + 5) := by
      have := one_le_log_add_five (x := 2 * |t| + H) (by positivity)
      linarith
    have hdeg : (d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ) ≤ Dbig := by
      have := c1.deg; have := c2.deg
      rw [hDbig]; linarith
    have := mul_le_mul_of_nonneg_right hdeg hl5
    unfold logAnCond
    rw [hQbig]
    linarith
  have hzf : ∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → ρ ∉ (∅ : Finset ℂ) →
      c / (Qbig + Dbig * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re := by
    intro ρ hρ _
    have h1 := hzfc d₀ d₁ d₂ H hH0 hZ.std c1.std c2.std (shiftBound_mono hZ.shift hHD)
      c1.shift c2.shift hZ.poles hp1 hp2 h341 ρ hρ
    have hpos : 0 < logAnCond d₀ d₁ d₂ H ρ.im :=
      lt_of_lt_of_le one_pos (one_le_logAnCond hZ.std hH0 _)
    exact (div_le_div_of_nonneg_left hc.le hpos (hbig ρ.im)).trans h1
  have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hH5 : Real.log (H + 5) ≤ Real.log (2 * D + 5) + B * Real.log L := by
    rw [← Real.log_rpow hL0, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by linarith) ?_
    rw [hH]
    nlinarith
  have hcond : Qbig + Dbig * Real.log (H + 5) ≤ Real.sqrt L / 2 := by
    refine le_trans ?_ (hL₁ L hLL₁)
    have := mul_le_mul_of_nonneg_left hH5 hDbig0.le
    rw [hQbig]
    nlinarith
  have hQN : Real.log ((d₁.conductor : ℕ) : ℝ) ≤ Qbig := by rw [hQbig]; linarith
  have hdD : (d₁.degree : ℝ) ≤ Dbig := by
    have := c1.deg
    have : (0 : ℝ) ≤ (d₀.degree : ℝ) := Nat.cast_nonneg _
    rw [hDbig]; linarith
  have hmain := ppSum_sharp w₁ d₁ c1.coeff c1.std c1.shift hH0 hp1 ∅ (by simp)
    (by simp [excW]) hc hQbig0 hDbig0 hQN hdD hzf hx9 hcond
  rw [Finset.sum_empty, add_zero] at hmain
  refine hmain.trans ?_
  have hN2' := hL₂ L hLL₂
  calc sharpConst * (Real.sqrt L / 2 + (n * hlConst + n + 3)) * x * L *
        Real.exp (-κ * Real.sqrt L)
      = sharpConst * x * ((Real.sqrt L / 2 + (n * hlConst + n + 3)) * L *
          Real.exp (-κ * Real.sqrt L)) := by ring
    _ ≤ sharpConst * x * L ^ (-A) :=
        mul_le_mul_of_nonneg_left hN2' (mul_nonneg sharpConst_pos.le hx0.le)

set_option maxHeartbeats 1600000 in
theorem realPNT : RealPNT := by
  intro K _ _ D A B hD hA hB w₀ d₀ hZ sg hsg
  obtain ⟨c, hc, hzr⟩ := zeroFree_real
  have hD0 : (0 : ℝ) < D := by linarith
  set c' : ℝ := min c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'2 : c' ≤ 1 / 2 := min_le_right _ _
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hn
  set Q₀ : ℝ := Real.log ((d₀.conductor : ℕ) : ℝ) with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := log_conductor_nonneg d₀
  set Dbig : ℝ := 2 * (d₀.degree : ℝ) + D with hDbig
  have hdeg0 : (0 : ℝ) ≤ (d₀.degree : ℝ) := Nat.cast_nonneg _
  have hDbig0 : 0 < Dbig := by linarith
  set κ : ℝ := min (1 / 2) (c' / (1 + 2 * Dbig)) / 10 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]
    have : 0 < c' / (1 + 2 * Dbig) := div_pos hc'0 (by linarith)
    have : 0 < min (1 / 2 : ℝ) (c' / (1 + 2 * Dbig)) := lt_min (by norm_num) this
    linarith
  set ε : ℝ := 1 / (2 * B) with hε
  have hε0 : 0 < ε := by positivity
  set s : ℝ := sg ε with hs
  have hs0 : 0 < s := hsg ε hε0
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_log_le_sqrt
    (2 * Q₀ + Real.log D + Dbig * Real.log (D + 5)) (D * B)
  obtain ⟨L₂, hL₂1, hL₂⟩ := exists_exp_sqrt_le κ (n * hlConst + n + 3) A hκ0
  obtain ⟨L₃, hL₃1, hL₃⟩ := exists_exp_sqrt_le s 2 A hs0
  refine ⟨sharpConst + 1, max (Real.exp (max L₁ (max L₂ L₃))) 9, ?_⟩
  intro x hx q hq hqL w₁ d₁ hreal c1 hp1 hdual hsieg
  have hx9 : 9 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hLmax : max L₁ (max L₂ L₃) ≤ L := le_log_of_exp_le hx0 ((le_max_left _ _).trans hx)
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hLmax
  have hLL₂ : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLmax
  have hLL₃ : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLmax
  have hL1 : 1 ≤ L := hL₁1.trans hLL₁
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h341 : Pos341 d₀ d₁ d₀ :=
    pos341_of_weights w₀ w₁ w₀ hZ.coeff c1.coeff hZ.coeff hZ.one
      (fun P hP => (hZ.one P).trans (hreal P hP).symm)
  have h11 : Pos11 d₀ d₁ := pos11_of_weights w₀ w₁ hZ.coeff c1.coeff hZ.one
  obtain ⟨Znr, Zr⟩ := hzr d₀ d₁ d₀ D hD0.le hZ.std c1.std hZ.std hZ.shift c1.shift hZ.shift
    hZ.poles hp1 hZ.poles h341 h11 hdual
  have hN1 := c1.log_cond_le hD hq hL1 hB hqL
  set Qbig : ℝ := 2 * Q₀ + (Real.log D + D * B * Real.log L) with hQbig
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hDBL : 0 ≤ D * B * Real.log L := by positivity
  have hQbig0 : 0 ≤ Qbig := by rw [hQbig]; linarith
  have hbig : ∀ t : ℝ, logAnCond d₀ d₁ d₀ D t ≤
      Qbig + Dbig * Real.log (2 * |t| + D + 5) := by
    intro t
    have hl5 : 0 ≤ Real.log (2 * |t| + D + 5) := by
      have := one_le_log_add_five (x := 2 * |t| + D) (by positivity)
      linarith
    have hdeg : (d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₀.degree : ℝ) ≤ Dbig := by
      have := c1.deg
      rw [hDbig]; linarith
    have := mul_le_mul_of_nonneg_right hdeg hl5
    unfold logAnCond
    rw [hQbig]
    linarith
  have hposL : ∀ t : ℝ, 0 < logAnCond d₀ d₁ d₀ D t :=
    fun t => lt_of_lt_of_le one_pos (one_le_logAnCond hZ.std hD0.le t)
  set Lc : ℝ := logAnCond d₀ d₁ d₀ D 0 with hLc
  have hLc1 : 1 ≤ Lc := one_le_logAnCond hZ.std hD0.le 0
  have hLc0 : 0 < Lc := by linarith
  have hc'big : ∀ t : ℝ, c' / (Qbig + Dbig * Real.log (2 * |t| + D + 5)) ≤
      c' / logAnCond d₀ d₁ d₀ D t :=
    fun t => div_le_div_of_nonneg_left hc'0.le (hposL t) (hbig t)
  have hc'cL : ∀ t : ℝ, c' / logAnCond d₀ d₁ d₀ D t ≤ c / logAnCond d₀ d₁ d₀ D t :=
    fun t => div_le_div_of_nonneg_right hc'c (hposL t).le
  set r : ℝ := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL0
  have hrr : r * r = L := Real.mul_self_sqrt hL0.le
  have key : ∃ E : Finset ℂ, (∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1) ∧ excW d₁ E ≤ 3 ∧
      (∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → ρ ∉ E →
        c' / (Qbig + Dbig * Real.log (2 * |ρ.im| + D + 5)) ≤ 1 - ρ.re) ∧
      ‖∑ ρ ∈ E, (zmult d₁ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤ 2 * x * Real.exp (-s * r) := by
    by_cases hex : ∃ ρ : ℂ, d₁.entireCompletion ρ = 0 ∧ ρ.im = 0 ∧ 1 - ρ.re < c' / Lc
    · obtain ⟨ρ₀, hz, him, hlt⟩ := hex
      have hltc : 1 - ρ₀.re < c / logAnCond d₀ d₁ d₀ D 0 := lt_of_lt_of_le hlt (hc'cL 0)
      have hre1 : ρ₀.re < 1 := by
        by_contra h
        exact c1.std.ne_zero ρ₀ (not_lt.mp h) hz
      have hre2 : 1 / 2 < ρ₀.re := by
        have : c' / Lc ≤ c' := div_le_self hc'0.le hLc1
        linarith
      have hzm : zmult d₁ ρ₀ = 1 := (Zr ρ₀ ρ₀ hz hz him him hltc hltc).2
      have hβ : ρ₀ = ((ρ₀.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      have hnorm : 1 / 2 ≤ ‖ρ₀‖ :=
        hre2.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ρ₀))
      have hinv : ‖ρ₀‖⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hnorm
        norm_num at this
        exact this
      refine ⟨{ρ₀}, ?_, ?_, ?_, ?_⟩
      · intro ρ hρ
        rw [Finset.mem_singleton] at hρ
        rw [hρ]
        exact ⟨by linarith, hre1.le⟩
      · unfold excW
        rw [Finset.sum_singleton, hzm, Nat.cast_one, one_mul]
        linarith
      · intro ρ hρ hρE
        by_cases him' : ρ.im = 0
        · by_contra hn
          push Not at hn
          have h1 : 1 - ρ.re < c' / logAnCond d₀ d₁ d₀ D ρ.im := lt_of_lt_of_le hn (hc'big _)
          rw [him'] at h1
          have h2 : 1 - ρ.re < c / logAnCond d₀ d₁ d₀ D 0 := lt_of_lt_of_le h1 (hc'cL 0)
          exact hρE (Finset.mem_singleton.mpr (Zr ρ ρ₀ hρ hz him' him h2 hltc).1)
        · exact ((hc'big _).trans (hc'cL _)).trans (Znr ρ hρ him')
      · rw [Finset.sum_singleton, hzm, Nat.cast_one, one_mul, norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0, div_eq_mul_inv]
        have hsb := hsieg ε hε0 ρ₀.re (by rw [← hβ]; exact hz)
        have hqε : r⁻¹ ≤ (q : ℝ) ^ (-ε) := by
          have h1 : (L ^ B) ^ (-ε) ≤ (q : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos hq0 hqL (by linarith)
          have h2 : (L ^ B) ^ (-ε) = r⁻¹ := by
            rw [← Real.rpow_mul hL0.le, hr, Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
            congr 1
            rw [hε]
            field_simp
          rwa [h2] at h1
        have hβle : ρ₀.re ≤ 1 - s * r⁻¹ := by
          have := mul_le_mul_of_nonneg_left hqε hs0.le
          linarith
        have hLβ : L * ρ₀.re ≤ L - s * r := by
          have h1 := mul_le_mul_of_nonneg_left hβle hL0.le
          have h2 : L * (1 - s * r⁻¹) = L - s * r := by
            rw [← hrr]
            field_simp
          linarith
        have hxβ : x ^ ρ₀.re ≤ x * Real.exp (-s * r) := by
          rw [Real.rpow_def_of_pos hx0, ← hL]
          have h1 : Real.exp (L * ρ₀.re) ≤ Real.exp (L - s * r) := Real.exp_le_exp.mpr hLβ
          have h2 : Real.exp (L - s * r) = x * Real.exp (-s * r) := by
            rw [sub_eq_add_neg, Real.exp_add, hL, Real.exp_log hx0, neg_mul]
          rwa [h2] at h1
        have hxβ0 : 0 ≤ x ^ ρ₀.re := Real.rpow_nonneg hx0.le _
        calc x ^ ρ₀.re * ‖ρ₀‖⁻¹ ≤ x ^ ρ₀.re * 2 := mul_le_mul_of_nonneg_left hinv hxβ0
          _ ≤ x * Real.exp (-s * r) * 2 := mul_le_mul_of_nonneg_right hxβ (by norm_num)
          _ = 2 * x * Real.exp (-s * r) := by ring
    · push Not at hex
      refine ⟨∅, by simp, by simp [excW], ?_, ?_⟩
      · intro ρ hρ _
        by_cases him' : ρ.im = 0
        · have h1 := hex ρ hρ him'
          have h2 := hc'big ρ.im
          rw [him'] at h2
          rw [him']
          exact h2.trans h1
        · exact ((hc'big _).trans (hc'cL _)).trans (Znr ρ hρ him')
      · rw [Finset.sum_empty, norm_zero]
        positivity
  obtain ⟨E, hE, hEW, hzf, hEsum⟩ := key
  have hD5 : Real.log (D + 5) = Real.log (D + 5) := rfl
  have hcond : Qbig + Dbig * Real.log (D + 5) ≤ Real.sqrt L / 2 := by
    refine le_trans ?_ (hL₁ L hLL₁)
    rw [hQbig]
    nlinarith
  have hQN : Real.log ((d₁.conductor : ℕ) : ℝ) ≤ Qbig := by rw [hQbig]; linarith
  have hdD : (d₁.degree : ℝ) ≤ Dbig := by
    have := c1.deg
    rw [hDbig]; linarith
  have hmain := ppSum_sharp w₁ d₁ c1.coeff c1.std c1.shift hD0.le hp1 E hE hEW hc'0 hQbig0
    hDbig0 hQN hdD hzf hx9 hcond
  have htri := norm_le_add_norm_add (ppSum w₁.1 ⌊x⌋₊)
    (∑ ρ ∈ E, (zmult d₁ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
  have hN2' := hL₂ L hLL₂
  have hN3' := hL₃ L hLL₃
  have hr0' : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hexp3 : 2 * Real.exp (-s * r) ≤ L ^ (-A) := by
    refine le_trans ?_ hN3'
    have hE0 : 0 < Real.exp (-s * Real.sqrt L) := Real.exp_pos _
    have h2 : (2 : ℝ) ≤ (Real.sqrt L / 2 + 2) * L := by
      have h21 : (2 : ℝ) ≤ Real.sqrt L / 2 + 2 := by linarith only [hr0']
      calc (2 : ℝ) = 2 * 1 := by norm_num
        _ ≤ (Real.sqrt L / 2 + 2) * L := mul_le_mul h21 hL1 (by norm_num) (by linarith only [hr0'])
    rw [hr]
    exact mul_le_mul_of_nonneg_right h2 hE0.le
  have hA1 : sharpConst * (Real.sqrt L / 2 + (n * hlConst + n + 3)) * x * L *
        Real.exp (-κ * Real.sqrt L) ≤ sharpConst * x * L ^ (-A) := by
    calc sharpConst * (Real.sqrt L / 2 + (n * hlConst + n + 3)) * x * L *
          Real.exp (-κ * Real.sqrt L)
        = sharpConst * x * ((Real.sqrt L / 2 + (n * hlConst + n + 3)) * L *
            Real.exp (-κ * Real.sqrt L)) := by ring
      _ ≤ sharpConst * x * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hN2' (mul_nonneg sharpConst_pos.le hx0.le)
  have hA2 : 2 * x * Real.exp (-s * r) ≤ x * L ^ (-A) := by
    have := mul_le_mul_of_nonneg_left hexp3 hx0.le
    linarith
  calc ‖ppSum w₁.1 ⌊x⌋₊‖ ≤ _ := htri
    _ ≤ sharpConst * x * L ^ (-A) + x * L ^ (-A) := add_le_add (hmain.trans hA1) (hEsum.trans hA2)
    _ = (sharpConst + 1) * x * L ^ (-A) := by ring

theorem weightPNT : WeightPNT := ⟨genericPNT, realPNT, trivialPsi⟩

end ManinKP.Kai

end

section

open Complex Filter Topology
open TauCeti TauCeti.LFunctions IsDedekindDomain PaperLib.LSeries
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type} [Field K] [NumberField K]

theorem re_inv_le_two {w : ℂ} (h0 : 0 ≤ w.re) (h2 : w.re ≤ 2) (him : 1 ≤ |w.im|) :
    (w⁻¹).re ≤ 2 := by
  have hne : w.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him
    linarith
  have h1 : (1 : ℝ) ≤ w.im ^ 2 := by
    rw [← sq_abs]
    nlinarith
  exact (re_inv_le_of_im h0 hne).trans ((div_le_self h0 h1).trans h2)

theorem zeroFree_zeta_high {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C)
    {d : AnalyticLFunctionData} {H : ℝ} (hH0 : 0 ≤ H) (hd : StandardL d) (hH : ShiftBound d H)
    (hP : PolesInZeroOne d) (h341 : Pos341 d d d) {ρ : ℂ} (hρ : d.entireCompletion ρ = 0)
    (hγ : 1 ≤ |ρ.im|) :
    1 / (14 * (27 + 8 * C) * Real.log ((d.conductor : ℕ) : ℝ) +
        14 * (27 + 8 * C) * (d.degree : ℝ) * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re := by
  obtain ⟨lN, hlN⟩ : ∃ lN : ℝ, lN = Real.log ((d.conductor : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (d.degree : ℝ) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log (2 * |ρ.im| + H + 5) := ⟨_, rfl⟩
  rw [← hlN, ← hn, ← hlam]
  have hlN0 : 0 ≤ lN := by
    rw [hlN]
    exact log_conductor_nonneg d
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast hd.dir.degree_pos
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    exact one_le_log_add_five (by have := abs_nonneg ρ.im; linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (27 + 8 * C) * (lN + n * lam) := ⟨_, rfl⟩
  have hnl : 1 ≤ n * lam := by nlinarith
  have hCn : 0 ≤ C * n * lam := mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  have hClN : 0 ≤ C * lN := mul_nonneg hC hlN0
  have hEexp : E = 27 * lN + 27 * (n * lam) + 8 * (C * n * lam) + 8 * (C * lN) := by
    rw [hE]
    ring
  have hE27 : 27 ≤ E := by linarith
  have hEpos : 0 < E := by linarith
  have hden : 14 * (27 + 8 * C) * lN + 14 * (27 + 8 * C) * n * lam = 14 * E := by
    rw [hE]
    ring
  rw [hden]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * E) := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hη]
    positivity
  have hηinv : η⁻¹ = 2 * E := by rw [hη, one_div, inv_inv]
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 + η := ⟨_, rfl⟩
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hβ := hd.re_mem_Ioo hρ
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = σ - ρ.re := ⟨_, rfl⟩
  have hxpos : 0 < x := by
    rw [hx]
    linarith [hβ.2]
  have hxE : x * (7 * E) < 4 := by
    have h1 : (1 - ρ.re) * (14 * E) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hcon
    have h2 : η * (2 * E) = 1 := by
      rw [hη]
      field_simp
    have h3 : x = η + (1 - ρ.re) := by
      rw [hx, hσ]
      ring
    rw [h3]
    linarith
  have hxinv : 7 * E / 4 < x⁻¹ := by
    rw [← one_div, lt_div_iff₀ hxpos]
    linarith

  have hA0 := landau_mono hC hLan hd hH hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |ρ.im|) (by simp) ∅
  have hA1 := landau_mono hC hLan hd hH hH0 (s := (σ : ℂ) + (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp; linarith [abs_nonneg ρ.im]) {ρ}
  have hA2 := landau_mono hC hLan hd hH hH0 (s := (σ : ℂ) + 2 * (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp [abs_mul]) ∅
  simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hA0 hA1 hA2
  rw [← hlN, ← hn, ← hlam] at hA0 hA1 hA2

  have hP0 := poleSum_le hP (s := (σ : ℂ)) (by simpa using hσ1)
  have hσinv : (((σ : ℂ))⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
  have hσ1inv : (((σ : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have h : (σ : ℂ) - 1 = ((η : ℝ) : ℂ) := by
      rw [hσ]
      push_cast
      ring
    rw [h, re_inv_ofReal]

  have hP1 := poleSum_le hP (s := (σ : ℂ) + (ρ.im : ℂ) * I) (by simpa using hσ1)
  have r1 : ((σ : ℂ) + (ρ.im : ℂ) * I).re = σ := by simp
  have i1 : ((σ : ℂ) + (ρ.im : ℂ) * I).im = ρ.im := by simp
  have r1' : ((σ : ℂ) + (ρ.im : ℂ) * I - 1).re = σ - 1 := by simp
  have i1' : ((σ : ℂ) + (ρ.im : ℂ) * I - 1).im = ρ.im := by simp
  have b1 := re_inv_le_two (w := (σ : ℂ) + (ρ.im : ℂ) * I) (by rw [r1]; linarith)
    (by rw [r1]; linarith) (by rw [i1]; exact hγ)
  have b1' := re_inv_le_two (w := (σ : ℂ) + (ρ.im : ℂ) * I - 1) (by rw [r1']; linarith)
    (by rw [r1']; linarith) (by rw [i1']; exact hγ)

  have hP2 := poleSum_le hP (s := (σ : ℂ) + 2 * (ρ.im : ℂ) * I) (by simpa using hσ1)
  have r2 : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I).re = σ := by simp
  have i2 : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
  have r2' : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I - 1).re = σ - 1 := by simp
  have i2' : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I - 1).im = 2 * ρ.im := by simp
  have hγ2 : 1 ≤ |2 * ρ.im| := by
    rw [abs_mul, abs_two]
    linarith
  have b2 := re_inv_le_two (w := (σ : ℂ) + 2 * (ρ.im : ℂ) * I) (by rw [r2]; linarith)
    (by rw [r2]; linarith) (by rw [i2]; exact hγ2)
  have b2' := re_inv_le_two (w := (σ : ℂ) + 2 * (ρ.im : ℂ) * I - 1) (by rw [r2']; linarith)
    (by rw [r2']; linarith) (by rw [i2']; exact hγ2)

  have hsρ : (σ : ℂ) + (ρ.im : ℂ) * I - ρ = ((x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hx]
  rw [hsρ, re_inv_ofReal] at hA1
  have hm : (1 : ℝ) ≤ (zmult d ρ : ℝ) := by exact_mod_cast hd.one_le_zmult hρ
  have hmx : x⁻¹ ≤ (zmult d ρ : ℝ) * x⁻¹ := by
    have h : 0 ≤ x⁻¹ := (inv_pos.mpr hxpos).le
    nlinarith
  have hpos := h341 σ hσ1 ρ.im
  linarith

theorem exists_low_gap {d : AnalyticLFunctionData} (hd : StandardL d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℂ, d.entireCompletion ρ = 0 → |ρ.im| ≤ 1 → δ ≤ 1 - ρ.re := by
  have hcont : Continuous d.entireCompletion :=
    hd.mero.differentiable_entireCompletion.continuous
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ,
      S = {ρ : ℂ | d.entireCompletion ρ = 0} ∩ {ρ : ℂ | |ρ.im| ≤ 1} := ⟨_, rfl⟩
  have hmem : ∀ ρ : ℂ, ρ ∈ S ↔ d.entireCompletion ρ = 0 ∧ |ρ.im| ≤ 1 := fun ρ ↦ by
    rw [hS]
    exact Iff.rfl
  have hcl : IsClosed S := by
    rw [hS]
    exact (isClosed_eq hcont continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun ρ hρ ↦ ?_
    rw [mem_closedBall_zero_iff]
    obtain ⟨hz, him⟩ := (hmem ρ).mp hρ
    have h1 := hd.re_mem_Ioo hz
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr ⟨by linarith [h1.1], h1.2.le⟩) him
      _ = 2 := by norm_num
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  rcases S.eq_empty_or_nonempty with hem | hne
  · refine ⟨1, one_pos, fun ρ hρ him ↦ ?_⟩
    have h : ρ ∈ S := (hmem ρ).mpr ⟨hρ, him⟩
    rw [hem] at h
    exact absurd h (Set.notMem_empty ρ)
  · obtain ⟨ρ₀, hρ₀, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
    have h0 := hd.re_mem_Ioo ((hmem ρ₀).mp hρ₀).1
    refine ⟨1 - ρ₀.re, by linarith [h0.2], fun ρ hρ him ↦ ?_⟩
    have h : ρ.re ≤ ρ₀.re := isMaxOn_iff.mp hmax ρ ((hmem ρ).mpr ⟨hρ, him⟩)
    linarith

theorem dedekindPsi_of_zetaCard {w₀ : UnitaryIdealWeight K} {d₀ : AnalyticLFunctionData} {D : ℝ}
    (hZ : ZetaCard w₀ d₀ D) (hord : d₀.polarOrder 1 = 1) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ C * x * Real.log x ^ (-A) := by
  obtain ⟨CL, hCL, hLan⟩ := exists_landauBound
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = max D 0 := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hHdef]
    exact le_max_right _ _
  have hH : ShiftBound d₀ H :=
    shiftBound_mono hZ.shift (by rw [hHdef]; exact le_max_left _ _)
  have h341 : Pos341 d₀ d₀ d₀ := pos341_of_weights w₀ w₀ w₀ hZ.coeff hZ.coeff hZ.coeff hZ.one
    (fun P _ ↦ by rw [hZ.one P]; norm_num)

  obtain ⟨δ, hδ, hlow⟩ := exists_low_gap hZ.std
  obtain ⟨Qz, hQz⟩ : ∃ Qz : ℝ,
      Qz = 14 * (27 + 8 * CL) * Real.log ((d₀.conductor : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ Dz : ℝ, Dz = 14 * (27 + 8 * CL) * (d₀.degree : ℝ) := ⟨_, rfl⟩
  have hdeg : (1 : ℝ) ≤ (d₀.degree : ℝ) := by exact_mod_cast hZ.std.dir.degree_pos
  have hQz0 : 0 ≤ Qz := by
    rw [hQz]
    exact mul_nonneg (by linarith) (log_conductor_nonneg d₀)
  have hDz1 : 1 ≤ Dz := by
    rw [hDz]
    nlinarith [mul_nonneg hCL.le (show (0 : ℝ) ≤ (d₀.degree : ℝ) by linarith)]
  have hDz0 : 0 < Dz := by linarith
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = min 1 δ := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀def]
    exact lt_min one_pos hδ
  have hzf : ∀ ρ : ℂ, d₀.entireCompletion ρ = 0 → ρ ∉ (∅ : Finset ℂ) →
      c₀ / (Qz + Dz * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re := by
    intro ρ hρ _
    have hl1 : 1 ≤ Real.log (2 * |ρ.im| + H + 5) :=
      one_le_log_add_five (by have := abs_nonneg ρ.im; linarith)
    have hden : 1 ≤ Qz + Dz * Real.log (2 * |ρ.im| + H + 5) := by
      have h : 1 * 1 ≤ Dz * Real.log (2 * |ρ.im| + H + 5) :=
        mul_le_mul hDz1 hl1 zero_le_one hDz0.le
      linarith
    by_cases hγ : 1 ≤ |ρ.im|
    · have h1 := zeroFree_zeta_high hCL.le hLan hH0 hZ.std hH hZ.poles h341 hρ hγ
      rw [← hQz, ← hDz] at h1
      refine (div_le_div_of_nonneg_right ?_ (by linarith)).trans h1
      rw [hc₀def]
      exact min_le_left _ _
    · have h1 := hlow ρ hρ (not_le.mp hγ).le
      calc c₀ / (Qz + Dz * Real.log (2 * |ρ.im| + H + 5)) ≤ c₀ := div_le_self hc₀.le hden
        _ ≤ δ := by rw [hc₀def]; exact min_le_right _ _
        _ ≤ 1 - ρ.re := h1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * Dz)) / 10 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    have h1 : 0 < c₀ / (1 + 2 * Dz) := div_pos hc₀ (by linarith)
    have h2 : 0 < min (1 / 2 : ℝ) (c₀ / (1 + 2 * Dz)) := lt_min (by norm_num) h1
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = lcond d₀ H ((Module.finrank ℚ K : ℝ) * hlConst) +
      (Module.finrank ℚ K : ℝ) + (d₀.polarOrder 1 : ℝ) + excW d₀ ∅ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    have h1 : 0 ≤ lcond d₀ H ((Module.finrank ℚ K : ℝ) * hlConst) :=
      lcond_nonneg d₀ hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
    have h2 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (d₀.polarOrder 1 : ℝ) := Nat.cast_nonneg _
    have h4 : excW d₀ ∅ = 0 := by simp [excW]
    rw [hW, h4]
    linarith
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_log_le_sqrt (Qz + Dz * Real.log (H + 5)) 0
  obtain ⟨L₂, hL₂1, hL₂⟩ := exists_exp_sqrt_le κ 1 A hκ0
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = max (Real.exp (max L₁ L₂)) 9 := ⟨_, rfl⟩
  have hX₀9 : 9 ≤ X₀ := by
    rw [hX₀]
    exact le_max_right _ _
  obtain ⟨Ct, hCt0, hCt⟩ := trivialPsi K
  have hlogX₀ : 0 < Real.log X₀ := Real.log_pos (by linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Ct * X₀ * (1 + Real.log X₀) + X₀ := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    have h := mul_nonneg (mul_nonneg hCt0 (by linarith : (0 : ℝ) ≤ X₀))
      (by linarith : (0 : ℝ) ≤ 1 + Real.log X₀)
    linarith
  refine ⟨max (sharpConst * W) (T * Real.log X₀ ^ A), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxL : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hx0.le (Real.rpow_nonneg hlogx.le _)
  rcases le_or_gt X₀ x with hbig | hsmall
  ·
    have hx9 : 9 ≤ x := hX₀9.trans hbig
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
    have hLmax : max L₁ L₂ ≤ L := by
      rw [hL]
      exact le_log_of_exp_le hx0 (((le_max_left _ _).trans_eq hX₀.symm).trans hbig)
    have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hLmax
    have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans hLmax
    have hcond : Qz + Dz * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2 := by
      have h := hL₁ L hLL₁
      rw [zero_mul, add_zero, hL] at h
      exact h
    have h := lamOf_sharp_sqrtLog01 w₀ d₀ hZ.coeff hZ.std hH hH0 hZ.poles.1 ∅ (by simp) hc₀
      hQz0 hDz0 hzf hx9 hcond
    rw [← ppSum_eq_sum_lamOf, Finset.sum_empty, add_zero, ← hW, ← hκ, ← hL, hord, Nat.cast_one,
      one_mul] at h
    have hE2 := hL₂ L hLL₂
    have hL1 : 1 ≤ L := hL₁1.trans hLL₁
    have hexp0 : 0 ≤ L * Real.exp (-κ * Real.sqrt L) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hsq : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    have hLE : L * Real.exp (-κ * Real.sqrt L) ≤ L ^ (-A) := by
      refine le_trans ?_ hE2
      have e : (Real.sqrt L / 2 + 1) * L * Real.exp (-κ * Real.sqrt L) =
          L * Real.exp (-κ * Real.sqrt L) +
            Real.sqrt L / 2 * (L * Real.exp (-κ * Real.sqrt L)) := by ring
      rw [e]
      have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt L / 2) hexp0
      linarith
    have hsc := sharpConst_pos
    calc ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖
        ≤ sharpConst * W * x * L * Real.exp (-κ * Real.sqrt L) := h
      _ = sharpConst * W * x * (L * Real.exp (-κ * Real.sqrt L)) := by ring
      _ ≤ sharpConst * W * x * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hLE (mul_nonneg (mul_nonneg hsc.le hW0) hx0.le)
      _ = sharpConst * W * (x * L ^ (-A)) := by ring
      _ ≤ max (sharpConst * W) (T * Real.log X₀ ^ A) * (x * L ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by rw [hL]; exact hxL)
      _ = max (sharpConst * W) (T * Real.log X₀ ^ A) * x * Real.log x ^ (-A) := by
          rw [hL]
          ring
  ·
    have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hN0 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have hlogN : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log X₀ :=
      Real.log_le_log hN0 (hNx.trans hsmall.le)
    have hlogN0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_natCast_nonneg _
    have h1 := hCt w₀ ⌊x⌋₊
    have h2 : Ct * (⌊x⌋₊ : ℝ) * (1 + Real.log (⌊x⌋₊ : ℝ)) ≤ Ct * X₀ * (1 + Real.log X₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hNx.trans hsmall.le) hCt0) (by linarith)
        (by linarith) (mul_nonneg hCt0 (by linarith))
    have h3 : ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ T := by
      calc ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ ‖ppSum w₀.1 ⌊x⌋₊‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
        _ ≤ Ct * X₀ * (1 + Real.log X₀) + X₀ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
            linarith
        _ = T := hT.symm
    have hlogle : Real.log x ≤ Real.log X₀ := Real.log_le_log hx0 hsmall.le
    have hpow : Real.log X₀ ^ (-A) ≤ Real.log x ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hlogx hlogle (by linarith)
    have hone : Real.log X₀ ^ A * Real.log X₀ ^ (-A) = 1 := by
      rw [← Real.rpow_add hlogX₀, add_neg_cancel, Real.rpow_zero]
    have hXA : 0 ≤ Real.log X₀ ^ A := Real.rpow_nonneg hlogX₀.le _
    calc ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ T := h3
      _ = T * Real.log X₀ ^ A * (1 * Real.log X₀ ^ (-A)) := by
          rw [one_mul, mul_assoc, hone, mul_one]
      _ ≤ T * Real.log X₀ ^ A * (x * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hpow (Real.rpow_nonneg hlogX₀.le _) hx0.le)
            (mul_nonneg hT0 hXA)
      _ ≤ max (sharpConst * W) (T * Real.log X₀ ^ A) * (x * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hxL
      _ = max (sharpConst * W) (T * Real.log X₀ ^ A) * x * Real.log x ^ (-A) := by ring

end ManinKP.Kai
end


namespace ManinKP.Kai
open TauCeti.LFunctions ComplexConjugate
open scoped Polynomial
noncomputable section

def zPol : ℂ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem zPol_zero : zPol 0 = 1 := by simp [zPol]
theorem zPol_one : zPol 1 = 1 := by simp [zPol]

lemma zPol_ne (s : ℂ) : zPol s ≠ 0 ↔ s = 0 ∨ s = 1 := by
  by_cases h : s = 0
  · simp [h,zPol_zero]
  by_cases h' : s = 1
  · simp [h',zPol_one]
  simp [zPol,Finsupp.single_apply,h,h',Ne.symm h,Ne.symm h']

lemma zPol_eval (d : AnalyticLFunctionData) (h : d.polarOrder = zPol) (s : ℂ) :
    d.polarPolynomial.eval s = s * (s - 1) := by
  have h' : d.polarOrder.support = {0,1} := by
    ext x
    rw [h,Finsupp.mem_support_iff,zPol_ne,Finset.mem_insert,Finset.mem_singleton]
  rw [d.polarPolynomial_eval,h',Finset.prod_insert (by simp),Finset.prod_singleton,h,
      zPol_zero,zPol_one,sub_zero,pow_one,pow_one]

lemma zPol_symm (s : ℂ) : zPol (1 - conj s) = zPol s := by
  by_cases h : s = 0
  · simp [h,zPol_one,zPol_zero]
  by_cases k : s = 1
  · simp [k,zPol_zero,zPol_one]
  have hn : ¬ (s = 0 ∨ s = 1) := not_or.mpr ⟨h,k⟩
  have hm : ¬ (1 - conj s = 0 ∨ 1 - conj s = 1) := by
    rintro (e|e)
    · apply k
      simpa using (congrArg (starRingEnd ℂ) (sub_eq_zero.mp e).symm)
    · apply h
      simpa using (congrArg (starRingEnd ℂ) (sub_eq_self.mp e))
  exact (not_ne_iff.mp (mt (zPol_ne _).mp hm)).trans (not_ne_iff.mp (mt (zPol_ne _).mp hn)).symm

theorem reconstruct (d : AnalyticLFunctionData) (l : ℂ → ℂ) (hl : Differentiable ℂ l)
    (he : d.completed = fun s => l s / d.polarPolynomial.eval s)
    (hn : ∀ s, d.polarOrder s ≠ 0 → l s ≠ 0) :
    d.HasMeromorphicContinuation ∧ l = d.entireCompletion := by
  have ha (s : ℂ) : AnalyticAt ℂ l s := hl.analyticAt s
  have hb (s : ℂ) : AnalyticAt ℂ (fun t => d.polarPolynomial.eval t) s :=
    AnalyticOnNhd.eval_polynomial d.polarPolynomial s trivial
  have hc (s : ℂ) (hs : d.polarOrder s = 0) : d.polarPolynomial.eval s ≠ 0 :=
    mt (d.polarPolynomial_eval_eq_zero_iff s).mp (not_ne_iff.mpr hs)
  have hm : d.HasMeromorphicContinuation := by
    refine ⟨?_,?_,?_⟩
    · rw [he]
      exact fun s => (ha s).meromorphicAt.div (hb s).meromorphicAt
    · intro s hs
      rw [he,← Pi.div_def,meromorphicOrderAt_div (ha s).meromorphicAt (hb s).meromorphicAt,
        (ha s).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn s hs),
        d.meromorphicOrderAt_polarPolynomial]
      simp
    · intro s hs
      rw [he]
      exact (ha s).div (hb s) (hc s hs)
  refine ⟨hm, hm.entireCompletion_unique hl.continuous (fun s hs => ?_)⟩
  rw [he]
  exact (mul_div_cancel₀ _ (hc s hs)).symm

theorem reconstruct_zeta (d : AnalyticLFunctionData) (l : ℂ → ℂ)
    (hd : d.polarOrder = zPol) (hl : Differentiable ℂ l)
    (he : d.completed = fun s => l s / (s*(s-1)))
    (hn : ∀ s : ℂ, 1 ≤ s.re → l s ≠ 0)
    (hz : ‖d.rootNumber‖ = 1) (hf : ∀ s : ℂ, l s = d.rootNumber * conj (l (1 - conj s))) :
    d.HasMeromorphicContinuation ∧ l = d.entireCompletion ∧ d.HasFunctionalEquation := by
  have hn0 : l 0 ≠ 0 := by
    rw [hf 0,map_zero,sub_zero]
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
      ((map_ne_zero _).mpr (hn 1 (by simp)))
  have hp (s : ℂ) (hs : d.polarOrder s ≠ 0) : l s ≠ 0 := by
    rw [hd,zPol_ne] at hs
    rcases hs with rfl|rfl
    · exact hn0
    · exact hn 1 (by simp)
  have e : d.completed = fun s => l s / d.polarPolynomial.eval s := by
    funext s
    rw [he]
    simp only [zPol_eval d hd]
  obtain ⟨hm,hc⟩ := reconstruct d l hl e hp
  refine ⟨hm,hc,hz,fun s => hd ▸ zPol_symm s,?_⟩
  intro s _ _
  change d.completed s = d.rootNumber * conj (d.completed (conj (1-s)))
  rw [he]
  simp only [map_sub,map_one,Complex.conj_conj,map_div₀,map_mul]
  rw [hf s,← mul_div_assoc]
  congr 1
  ring
end
end ManinKP.Kai

noncomputable section
namespace ManinKP.Kai
open NumberField NumberField.InfinitePlace IsDedekindDomain TauCeti
open scoped NumberField
structure InfType (K : Type*) [Field K] [NumberField K] where
  k : InfinitePlace K → ℤ
  t : InfinitePlace K → ℝ

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def InfType.eval (T : InfType K) (x : K) : ℂ :=
  ∏ w : InfinitePlace K, (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
    Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))

noncomputable def InfType.size (T : InfType K) : ℝ := ∑ w : InfinitePlace K, (|(T.k w : ℝ)| + |T.t w|)

def InfType.IsNormType (T : InfType K) (t : ℝ) : Prop :=
  ∀ w : InfinitePlace K, T.t w = t * (mult w : ℝ) ∧ (w.IsReal → Even (T.k w)) ∧
    (w.IsComplex → T.k w = 0)
noncomputable def idealsUpTo (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (R := 𝓞 K) ⌊X⌋₊).toFinset
noncomputable def vonMangoldtK (c : Ideal (𝓞 K)) : ℝ :=
  open Classical in
  if h : ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ c = p ^ m then
    Real.log (Ideal.absNorm h.choose) else 0
lemma isMaximal_of_prime {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) : p.IsMaximal :=
  hp.isMaximal hp0

lemma vonMangoldtK_primePow {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) : vonMangoldtK (p ^ j) = Real.log (Ideal.absNorm p) := by
  have h : ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ p ^ j = q ^ m :=
    ⟨p, hp, hp0, j, hj, rfl⟩
  unfold vonMangoldtK
  rw [dif_pos h]
  obtain ⟨hq, hq0, m, hm, hpq⟩ := h.choose_spec
  have hle : p ≤ h.choose := by
    haveI := hq
    apply Ideal.IsPrime.le_of_pow_le (n := j)
    exact hpq.le.trans (Ideal.pow_le_self (by omega))
  exact congrArg (fun q : Ideal (𝓞 K) => Real.log (Ideal.absNorm q : ℝ)) ((isMaximal_of_prime hp hp0).eq_of_le hq.ne_top hle).symm

lemma vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) :
    ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ d = q ^ m := by
  unfold vonMangoldtK at h
  by_contra hc; rw [dif_neg hc] at h; exact h rfl

structure Modulus (K : Type*) [Field K] [NumberField K] where
  finitePart : Ideal (𝓞 K)
  ne : finitePart ≠ 0

def qMod (K : Type*) [Field K] [NumberField K] (q : ℕ) [NeZero q] : Modulus K :=
  ⟨Ideal.span {(q:𝓞 K)}, by
    rw [Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot,Nat.cast_eq_zero]
    exact NeZero.ne _⟩
variable {𝔪 : Modulus K} {T : InfType K}

def Modulus.support (m : Modulus K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors m.ne).toFinset
theorem Modulus.mem_support_iff (m : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ m.support ↔ v.asIdeal ∣ m.finitePart := Set.Finite.mem_toFinset _
def integralIdealsPrimeTo (m : Modulus K) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ I ⊔ m.finitePart = ⊤}

lemma good_of_notin (v : HeightOneSpectrum (𝓞 K)) (h : v ∉ 𝔪.support) :
    v.asIdeal ∈ integralIdealsPrimeTo 𝔪 := by
  refine ⟨v.ne_bot,?_⟩
  by_contra hn
  apply h
  rw [Modulus.mem_support_iff,Ideal.dvd_iff_le]
  exact le_sup_right.trans ((v.isPrime.isMaximal v.ne_bot).eq_of_le hn le_sup_left).symm.le

open Classical in
structure GrossenChar (m : Modulus K) (_T : InfType K) where
  hom : Ideal (𝓞 K) →* ℂ
  norm : ∀ J, ‖hom J‖ = if J ∈ integralIdealsPrimeTo m then 1 else 0
namespace GrossenChar
variable (ψ : GrossenChar 𝔪 T)
def val := ⇑ψ.hom
theorem val_one : ψ.val 1 = 1 := map_one ψ.hom
theorem val_mul {I J} : ψ.val (I * J) = ψ.val I * ψ.val J := map_mul ψ.hom I J
theorem val_of_not_mem {I} (h : I ∉ integralIdealsPrimeTo 𝔪) : ψ.val I = 0 :=
  norm_eq_zero.mp ((ψ.norm I).trans (if_neg h))
def weight : MultiplicativeIdealWeight K where
  toMonoidWithZeroHom := { ψ.hom with map_zero' := ψ.val_of_not_mem fun h => h.1 rfl }
  finite_setOf_apply_eq_zero := by
    refine 𝔪.support.finite_toSet.subset ?_
    intro P hP
    by_contra hn
    have hp : ψ.hom P.asIdeal = 0 := hP
    have h := (ψ.norm _).trans (if_pos (good_of_notin P hn))
    simp [hp] at h
theorem weight_apply (J) : ψ.weight J = ψ.val J := rfl
end GrossenChar
theorem HeckeBridge.mem_idealsUpTo {X : ℝ} {J : Ideal (𝓞 K)} :
    J ∈ idealsUpTo K X ↔ Ideal.absNorm J ≤ ⌊X⌋₊ := by
  simp [idealsUpTo]

theorem two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

theorem card_support_qMod (q : ℕ) [NeZero q] :
    2 ^ (qMod K q).support.card ≤ q ^ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (qMod K q).support
  have hdvd : ∏ v ∈ S, v.asIdeal ∣ Ideal.span {((q : ℕ) : 𝓞 K)} := by
    have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) (S : Set _) :=
      fun v _ w _ h => HeightOneSpectrum.ext h
    rw [← Finset.prod_image (f := fun I : Ideal (𝓞 K) => I) hinj]
    refine Finset.prod_primes_dvd _ (fun I hI => ?_) (fun I hI => ?_)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hI
      exact v.prime
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hI
      exact (Modulus.mem_support_iff _ v).mp hv
  have h1 : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ q ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast (S := 𝓞 K)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have h2 : 2 ^ S.card ≤ Ideal.absNorm (∏ v ∈ S, v.asIdeal) := by
    rw [map_prod]
    exact Finset.pow_card_le_prod S _ 2 fun v _ => two_le_absNorm v
  exact h2.trans (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _) h1)

noncomputable def grossenSum (ψ : GrossenChar 𝔪 T) (X : ℝ) : ℂ :=
  ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * ψ.val J

open Classical in

noncomputable def grossenMain (ψ : GrossenChar 𝔪 T) (X : ℝ) : ℂ :=
  if h : ∃ t : ℝ, T.IsNormType t ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
      ψ.val J = ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) then
    (X : ℂ) ^ (1 + (h.choose : ℂ) * Complex.I) / (1 + (h.choose : ℂ) * Complex.I)
  else 0

end ManinKP.Kai
end

section
namespace ManinKP.Kai
open NumberField TauCeti TauCeti.LFunctions ComplexConjugate IsDedekindDomain
open Ideal Finset Real Asymptotics Bornology
open Complex renaming Gammaℝ → Γ, Gammaℂ → Δ
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
def Record (K : Type*) [Field K] [NumberField K] (D : ℝ) (c : ℝ → ℝ) :
    (Ideal (𝓞 K) →*₀ ℂ) → ℝ → ℕ → Prop → Prop :=
 let J:=Ideal (𝓞 K);let U:=InfinitePlace K;let P:=HeightOneSpectrum (𝓞 K);let W:=J →*₀ ℂ;
 fun (w:W)(H:ℝ)(q:ℕ)(b:Prop)=>
  {p:P|w p.asIdeal=0}.Finite∧(∀ p:P,w p.asIdeal≠0→‖w p.asIdeal‖=1)∧
  ∃(n:ℕ+)(g h:Multiset ℂ)(z:ℂ)(l:ℂ→ℂ),
  let a(i:ℕ):ℂ:=∑ᶠ J∈{J:(Ideal (𝓞 K))⁰|absNorm J.val=i},w J.val;
  let r:=g.card+2*h.card;
  a 1=1∧0<r∧(q=0∨(r:ℝ)≤D∧((n:ℕ):ℝ)≤D*(q:ℝ)^D)∧
  (∀ x∈g+h,0≤x.re∧‖x‖≤H)∧‖z‖=1∧Differentiable ℂ l∧
  (∀ s:ℂ,1<s.re→ l s=(if q=0 then s*(s-1) else 1)*((n:ℕ):ℂ)^(s/2)*(g.map fun x=>Γ (s+x)).prod*
  (h.map fun x=>Δ (s+x)).prod*LSeries a s)∧
  (∀ s:ℂ,l s=z*conj (l (1-conj s)))∧(∀ s:ℂ,1≤ s.re→ l s≠0)∧
  (∀ A:ℝ,1<A→ l =O[cobounded ℂ] fun s=>Real.exp (‖s‖^A))∧
  (b→ g.map conj =g∧h.map conj =h∧conj z=z∧(∀ s:ℂ,conj (l (conj s))=l s)∧
  (∀ i,conj (a i)=a i)∧∀ e:ℝ,0<e→∀ x:ℝ,l x=0→ x≤1-c e*(q:ℝ)^(-e))

lemma shift_multiset (g h : Multiset ℂ) (B : ℝ)
    (hs : ∀ x ∈ g+h, 0 ≤ x.re ∧ ‖x‖ ≤ B) :
    (∀ x ∈ g, 0 ≤ x.re ∧ ‖x‖ ≤ B) ∧ (∀ x ∈ h, 0 ≤ x.re ∧ ‖x‖ ≤ B) :=
  ⟨fun x h => hs x (Multiset.mem_add.mpr (Or.inl h)),
   fun x h => hs x (Multiset.mem_add.mpr (Or.inr h))⟩

variable {D H : ℝ} {c : ℝ → ℝ} {b : Prop} {q : ℕ}
set_option maxHeartbeats 2000000 in
theorem zeta_of_record (w : Ideal (𝓞 K) →*₀ ℂ)
    (hr : Record K D c w D 0 False) (ho : ∀ p : HeightOneSpectrum (𝓞 K), w p.asIdeal = 1) :
    ∃ (u : UnitaryIdealWeight K) (d : AnalyticLFunctionData), ZetaCard u d D ∧ d.polarOrder 1 = 1 := by
  obtain ⟨hfin,hw,n,g,h,z,l,ha,hg,_,hs,hz,hl,he,hf,hn,hO,_⟩ := hr
  let u : UnitaryIdealWeight K := ⟨⟨w,hfin⟩,hw⟩
  let d : AnalyticLFunctionData := ⟨normCoeff K u.1.toIdealArithmeticFunction,n,g,h,z,
    fun s => l s / (s*(s-1)),zPol⟩
  obtain ⟨hm,hc,hFE⟩ := reconstruct_zeta d l rfl hl rfl hn hz hf
  have hd : d.HasDirichletAgreement := by
    refine ⟨ha,hg,?_⟩
    intro s hs
    have hs0 : s ≠ 0 := fun e => (by simp [e] at hs; linarith)
    have hs1 : s-1 ≠ 0 := sub_ne_zero.mpr (fun e => (by simp [e] at hs))
    change l s / (s*(s-1)) = _
    rw [div_eq_iff (mul_ne_zero hs0 hs1),he s hs,if_pos rfl]
    change _ = ((n:ℕ):ℂ)^(s/2)*((g.map fun x=>Γ (s+x)).prod*
      (h.map fun x=>Δ (s+x)).prod)*LSeries d.coeff s*(s*(s-1))
    rw [mul_comm _ (s*(s-1))]
    simp only [mul_assoc] <;> rfl
  refine ⟨u,d,⟨ho,rfl,⟨hd,hm,hFE,hc ▸ hO,?_,?_⟩,shift_multiset _ _ _ hs,?_,?_,?_⟩,zPol_one⟩
  · rwa [← hc]
  · intro p hp
    rcases (zPol_ne p).mp hp with rfl|rfl <;> simp
  · exact fun p => (zPol_ne p).mp
  · exact zPol_zero.le
  · exact zPol_one.le

set_option maxHeartbeats 2200000 in
theorem nonpolar_of_record (w : Ideal (𝓞 K) →*₀ ℂ) [NeZero q]
    (hr : Record K D c w H q b) :
    ∃ (u : UnitaryIdealWeight K) (d : AnalyticLFunctionData),
      (∀ J, u.1 J = w J) ∧ CardFor u d H D q ∧ d.polarOrder = 0 ∧
      (b → d.dual = d ∧ ∀ e : ℝ, 0 < e → ∀ x : ℝ, d.entireCompletion x = 0 →
        x ≤ 1 - c e * (q:ℝ)^(-e)) := by
  obtain ⟨hfin,hw,n,g,h,z,l,ha,hg,hdc,hs,hz,hl,he,hf,hn,hO,hb⟩ := hr
  obtain ⟨hd,hc⟩ := hdc.resolve_left (NeZero.ne q)
  let u : UnitaryIdealWeight K := ⟨⟨w,hfin⟩,hw⟩
  let d : AnalyticLFunctionData :=
    ⟨normCoeff K u.1.toIdealArithmeticFunction,n,g,h,z,l,0⟩
  have hp (s : ℂ) : d.polarPolynomial.eval s = 1 := by simp [d.polarPolynomial_eval,d]
  have e : d.completed = fun s => l s / d.polarPolynomial.eval s := by
    funext s; rw [hp,div_one]
  obtain ⟨hm,hL⟩ := reconstruct d l hl e (by simp [d])
  have hdir : d.HasDirichletAgreement := by
    refine ⟨ha,hg,?_⟩
    intro s h
    change l s = _
    rw [he s h,if_neg (NeZero.ne q),one_mul,mul_assoc _ (Multiset.prod _) (Multiset.prod _)]
    rfl
  have hfe : d.HasFunctionalEquation := by
    refine ⟨hz,fun _ => rfl,?_⟩
    intro s _ _
    change l s = z * conj (l (conj (1-s)))
    rw [map_sub,map_one]
    exact hf s
  refine ⟨u,d,fun _ => rfl,⟨rfl,⟨hdir,hm,hfe,hL ▸ hO,?_,by simp [d]⟩,
    shift_multiset _ _ _ hs,hd,hc⟩,rfl,?_⟩
  · rwa [← hL]
  intro hbb
  obtain ⟨heg,heh,hez,hel,hea,hsg⟩ := hb hbb
  have ha' : (fun n => conj (d.coeff n)) = d.coeff := funext hea
  have hl' : (conj ∘ l ∘ conj) = l := funext hel
  constructor
  · unfold AnalyticLFunctionData.dual
    rw [ha']
    simp only [d,heg,heh,hez,hl',Finsupp.mapDomain_zero]
  · rwa [← hL]
end ManinKP.Kai
end
section
open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

noncomputable def twF (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ ((t : ℂ) * Complex.I)

theorem norm_twF (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖twF t n‖ = 1 := by
  unfold twF
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem twF_one (t : ℝ) : twF t 1 = 1 := by
  unfold twF
  simp

noncomputable def twG (t : ℝ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ ((t : ℂ) * Complex.I + 1) / ((t : ℂ) * Complex.I + 1)

theorem twG_ne (t : ℝ) : (t : ℂ) * Complex.I ≠ -1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem hasDerivAt_twG (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (twG t) ((y : ℂ) ^ ((t : ℂ) * Complex.I)) y :=
  hasDerivAt_ofReal_cpow_const' hy.ne' (twG_ne t)

theorem norm_ofReal_cpow_mul_I (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem norm_ofReal_cpow_sub_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(b : ℂ) ^ ((t : ℂ) * Complex.I) - (a : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
      |t| * (b - a) / a := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hr : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hd : ∀ y ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ ((t : ℂ) * Complex.I))
      ((t : ℂ) * Complex.I * (y : ℂ) ^ ((t : ℂ) * Complex.I - 1)) (Set.Icc a b) y :=
    fun y hy => (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le ha hy.1))
      hr).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc a b,
      ‖(t : ℂ) * Complex.I * (y : ℂ) ^ ((t : ℂ) * Complex.I - 1)‖ ≤ |t| / a := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hre : ((t : ℂ) * Complex.I - 1).re = -1 := by simp
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, Real.norm_eq_abs, hre, Real.rpow_neg_one,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hy.1) (abs_nonneg t)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  calc _ ≤ |t| / a * (b - a) := h
    _ = |t| * (b - a) / a := by ring

theorem norm_twG_sub_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖twG t b - twG t a‖ ≤ b - a := by
  have hd : ∀ y ∈ Set.Icc a b, HasDerivWithinAt (twG t)
      ((y : ℂ) ^ ((t : ℂ) * Complex.I)) (Set.Icc a b) y :=
    fun y hy => (hasDerivAt_twG t (lt_of_lt_of_le ha hy.1)).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc a b, ‖(y : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 :=
    fun y hy => (norm_ofReal_cpow_mul_I t (lt_of_lt_of_le ha hy.1)).le
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab), one_mul] at h

theorem norm_twG_step_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖twG t b - twG t a - (b : ℂ) ^ ((t : ℂ) * Complex.I) * ((b : ℂ) - (a : ℂ))‖ ≤
      |t| * (b - a) / a * (b - a) := by
  set c : ℂ := (b : ℂ) ^ ((t : ℂ) * Complex.I) with hc
  have hd : ∀ y ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => twG t y - c * (y : ℂ))
      ((y : ℂ) ^ ((t : ℂ) * Complex.I) - c) (Set.Icc a b) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    exact ((hasDerivAt_twG t (lt_of_lt_of_le ha hy.1)).sub h1).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc a b,
      ‖(y : ℂ) ^ ((t : ℂ) * Complex.I) - c‖ ≤ |t| * (b - a) / a := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    rw [norm_sub_rev]
    refine (norm_ofReal_cpow_sub_le t hy0 hy.2).trans ?_
    have h1 : |t| * (b - y) ≤ |t| * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.1]) (abs_nonneg t)
    have h2 : 0 ≤ |t| * (b - a) := mul_nonneg (abs_nonneg t) (by linarith)
    calc |t| * (b - y) / y ≤ |t| * (b - a) / y := div_le_div_of_nonneg_right h1 hy0.le
      _ ≤ |t| * (b - a) / a := div_le_div_of_nonneg_left h2 ha hy.1
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  have he : twG t b - c * (b : ℂ) - (twG t a - c * (a : ℂ)) =
      twG t b - twG t a - c * ((b : ℂ) - (a : ℂ)) := by ring
  rwa [he] at h

theorem inv_succ_le_sqrt_diff (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := Real.sqrt ((n : ℝ) + 1) with ha
  set b : ℝ := Real.sqrt n with hb
  have ha2 : a * a = (n : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
  have hb2 : b * b = n := Real.mul_self_sqrt hn
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha1 : 1 ≤ a := by
    rw [ha]; exact Real.one_le_sqrt.mpr (by linarith)
  rw [div_le_iff₀ (by linarith), ← ha2]
  have h1 : (a - b) * (a + b) = 1 := by nlinarith
  have h2 : 0 ≤ (a - b) * (2 * (a * a) - (a + b)) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

theorem norm_sum_twF_sub_twG_le (t : ℝ) (N : ℕ) :
    ‖(∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t ((N + 1 : ℕ) : ℝ)‖ ≤
      2 + |t| * (2 * Real.sqrt N) := by
  induction N with
  | zero =>
    have h1 : ‖twG t ((0 + 1 : ℕ) : ℝ)‖ ≤ 1 := by
      unfold twG
      have hden : 1 ≤ ‖(t : ℂ) * Complex.I + 1‖ := by
        have := Complex.abs_re_le_norm ((t : ℂ) * Complex.I + 1)
        simpa using this
      simp only [zero_add, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, norm_div, norm_one]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 : ∑ j ∈ Finset.Icc 1 (0 + 1), twF t j = 1 := by
      simp [twF_one]
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    linarith
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (N + 1))]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (N + 1)
    have hstep := norm_twG_step_le t hpos hle
    have hdiff : ((N + 1 + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    have hdiffC : (((N + 1 + 1 : ℕ) : ℝ) : ℂ) - (((N + 1 : ℕ) : ℝ) : ℂ) = 1 := by
      push_cast; ring
    rw [hdiff, hdiffC, mul_one, mul_one, mul_one, Complex.ofReal_natCast] at hstep
    have hf : ((N + 1 + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = twF t (N + 1 + 1) := rfl
    rw [hf] at hstep
    have hs := inv_succ_le_sqrt_diff N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hbound : |t| / ((N + 1 : ℕ) : ℝ) ≤
        |t| * (2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N)) := by
      rw [hcast, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)
    have he : (∑ j ∈ Finset.Icc 1 (N + 1), twF t j) + twF t (N + 1 + 1) -
          twG t ((N + 1 + 1 : ℕ) : ℝ) =
        ((∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t ((N + 1 : ℕ) : ℝ)) -
          (twG t ((N + 1 + 1 : ℕ) : ℝ) - twG t ((N + 1 : ℕ) : ℝ) - twF t (N + 1 + 1)) := by
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have hc2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := hcast
    rw [hcast] at ih hstep hbound ⊢
    linarith [ih, hstep, hbound]

theorem norm_sum_twF_sub_le (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X‖ ≤ 3 + 2 * |t| * Real.sqrt X := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌊X⌋₊ = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr hX).ne'
  have hX0 : 0 ≤ X := by linarith
  have hfl : ((N + 1 : ℕ) : ℝ) ≤ X := hN ▸ Nat.floor_le hX0
  have hlt : X < ((N + 1 : ℕ) : ℝ) + 1 := hN ▸ Nat.lt_floor_add_one X
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h1 := norm_sum_twF_sub_twG_le t N
  have h2 := norm_twG_sub_le t hpos hfl
  have hsq : Real.sqrt N ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt (by push_cast at hfl; linarith)
  have h3 : |t| * (2 * Real.sqrt N) ≤ |t| * (2 * Real.sqrt X) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  rw [hN]
  have he : (∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t X =
      ((∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t ((N + 1 : ℕ) : ℝ)) -
        (twG t X - twG t ((N + 1 : ℕ) : ℝ)) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith

section Abel

variable {K : Type*} [Field K] [NumberField K]

theorem norm_twisted_sub_le (c : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (m : ℂ) (t : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (Rb : ℕ → ℝ)
    (hR : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖(∑ pe ∈ ppS K j, c pe) - m * (j : ℂ)‖ ≤ Rb j) :
    ‖(∑ pe ∈ ppS K N, c pe * twF t (ppN pe)) - m * ∑ j ∈ Finset.Icc 1 N, twF t j‖ ≤
      Rb N + ∑ j ∈ Finset.range N, if j = 0 then 0 else |t| / (j : ℝ) * Rb j := by
  rw [sum_ppS_mul_eq_abel, sum_Icc_eq_abel]
  have e : (∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * ∑ pe ∈ ppS K j, c pe) -
      m * ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * (j : ℂ) =
      ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) *
        ((∑ pe ∈ ppS K j, c pe) - m * (j : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : twF t N * (∑ pe ∈ ppS K N, c pe) -
        (∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * ∑ pe ∈ ppS K j, c pe) -
        m * (twF t N * (N : ℂ) -
          ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * (j : ℂ)) =
      twF t N * ((∑ pe ∈ ppS K N, c pe) - m * (N : ℂ)) -
        ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) *
          ((∑ pe ∈ ppS K j, c pe) - m * (j : ℂ)) := by
    rw [← e]; ring
  rw [e2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_twF t hN, one_mul]
    exact hR N hN le_rfl
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjN : j < N := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0
      simp [ppS_zero]
    · simp only [hj0, ↓reduceIte]
      rw [norm_mul]
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hd := norm_ofReal_cpow_sub_le t hjpos (show (j : ℝ) ≤ (j : ℝ) + 1 by linarith)
      have hd' : ‖twF t (j + 1) - twF t j‖ ≤ |t| / (j : ℝ) := by
        unfold twF
        have h1 : (((j : ℝ) + 1 : ℝ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h1, Complex.ofReal_natCast] at hd
        refine hd.trans (le_of_eq ?_)
        ring
      exact mul_le_mul hd' (hR j hj1 hjN.le) (norm_nonneg _)
        (div_nonneg (abs_nonneg t) hjpos.le)

end Abel

end ManinKP.Kai
end

section
open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

theorem exists_rpow_le_exp_half (k : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → L ^ k ≤ Real.exp (L / 2) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (1 / 2) (by norm_num)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨max a 1, le_max_right _ _, fun L hL => ?_⟩
  have h := ha L ((le_max_left _ _).trans hL)
  have he : Real.exp (-(1 / 2) * L) = (Real.exp (L / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [he, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h
  exact h.le

theorem sqrt_eq_exp_half {X : ℝ} (hX : 0 < X) :
    Real.sqrt X = Real.exp (Real.log X / 2) := by
  have h : X = Real.exp (Real.log X / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hX]
  conv_lhs => rw [h]
  exact Real.sqrt_sq (Real.exp_pos _).le

variable {K : Type*} [Field K] [NumberField K]

theorem twist_abel (w : UnitaryIdealWeight K) (m : ℂ) (t : ℝ) {X : ℝ} (hX : 4 ≤ X)
    {Ct C₁ δ : ℝ} (hCt : 0 ≤ Ct) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ)
    (htriv : ∀ j : ℕ, 1 ≤ j →
      ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ Ct * (j : ℝ) * (1 + Real.log (j : ℝ)))
    (hgood : ∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
      ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ C₁ * (j : ℝ) * δ) :
    ‖(∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) -
        m * ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j‖ ≤
      C₁ * X * δ + ((Real.sqrt X + 1) * (|t| * Ct * (1 + Real.log X)) +
        X * (|t| * C₁ * δ)) := by
  have hX0 : 0 ≤ X := by linarith
  set N : ℕ := ⌊X⌋₊ with hN
  set R : ℝ := Real.sqrt X with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg X
  have hRR : R * R = X := Real.mul_self_sqrt hX0
  have hR2 : 2 ≤ R := by
    by_contra h
    push Not at h
    nlinarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hXN : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hRN : R ≤ (N : ℝ) := by nlinarith
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set Rb : ℕ → ℝ := fun j =>
    if R ≤ (j : ℝ) then C₁ * (j : ℝ) * δ else Ct * (j : ℝ) * (1 + Real.log (j : ℝ)) with hRb
  have hRbnd : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ‖(∑ pe ∈ ppS K j, ppC w.1 pe) - m * (j : ℂ)‖ ≤ Rb j := by
    intro j hj1 hjN
    show ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ Rb j
    by_cases h : R ≤ (j : ℝ)
    · simp only [hRb, h, ↓reduceIte]
      exact hgood j h hjN
    · simp only [hRb, h, ↓reduceIte]
      exact htriv j hj1
  have hA := norm_twisted_sub_le (ppC w.1) m t hN1 Rb hRbnd
  refine hA.trans (add_le_add ?_ ?_)
  · simp only [hRb, hRN, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNX hC₁) hδ
  · set M : ℕ := ⌈R⌉₊ with hM
    have hMN : M ≤ N := Nat.ceil_le.mpr hRN
    rw [← Finset.sum_range_add_sum_Ico _ hMN]
    refine add_le_add ?_ ?_
    · have hterm : ∀ j ∈ Finset.range M,
          (if j = 0 then 0 else |t| / (j : ℝ) * Rb j) ≤ |t| * Ct * (1 + Real.log X) := by
        intro j hj
        have hjR : (j : ℝ) < R := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte]
          positivity
        · simp only [hj0, ↓reduceIte]
          have hjpos : (0 : ℝ) < (j : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hj0
          have hnot : ¬ R ≤ (j : ℝ) := not_le.mpr hjR
          simp only [hRb, hnot, ↓reduceIte]
          have hlog : Real.log (j : ℝ) ≤ Real.log X :=
            Real.log_le_log hjpos (by linarith)
          have he : |t| / (j : ℝ) * (Ct * (j : ℝ) * (1 + Real.log (j : ℝ))) =
              |t| * Ct * (1 + Real.log (j : ℝ)) := by
            field_simp
          rw [he]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht0 hCt)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hR0).le
        (mul_nonneg (mul_nonneg ht0 hCt) (by linarith))
    · have hterm : ∀ j ∈ Finset.Ico M N,
          (if j = 0 then 0 else |t| / (j : ℝ) * Rb j) ≤ |t| * C₁ * δ := by
        intro j hj
        have hMj : M ≤ j := (Finset.mem_Ico.mp hj).1
        have hRj : R ≤ (j : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hMj)
        have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
        have hj0 : j ≠ 0 := by
          rintro rfl
          simp at hjpos
        simp only [hj0, ↓reduceIte, hRb, hRj]
        apply le_of_eq
        field_simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hc : ((N - M : ℕ) : ℝ) ≤ X :=
        (Nat.cast_le.mpr (Nat.sub_le N M)).trans hNX
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg ht0 hC₁) hδ)

theorem twist_pnt (A B Ct C₁ : ℝ) (hA : 0 < A) (hB : 0 < B) (hCt : 0 ≤ Ct) (hC₁ : 0 ≤ C₁) :
    ∃ C X₁ : ℝ, 0 ≤ C ∧ 4 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (w : UnitaryIdealWeight K) (m : ℂ) (t : ℝ),
      |t| ≤ Real.log X ^ B → ‖m‖ ≤ 1 →
      (∀ j : ℕ, 1 ≤ j →
        ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ Ct * (j : ℝ) * (1 + Real.log (j : ℝ))) →
      (∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
        ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ C₁ * (j : ℝ) * (Real.log X / 2) ^ (-(A + B))) →
      ‖(∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) - m * twG t X‖ ≤
        C * X * Real.log X ^ (-A) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_rpow_le_exp_half (A + B + 1)
  have h2pos : (0 : ℝ) < 2 ^ (-(A + B)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(4 * Ct + 5) + 2 * C₁ / 2 ^ (-(A + B)), max (Real.exp L₀) 4, by positivity,
    le_max_right _ _, ?_⟩
  intro X hX w m t ht hm htriv hgood
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  have hLL₀ : L₀ ≤ L := (Real.le_log_iff_exp_le hX0).mpr ((le_max_left _ _).trans hX)
  have hL1 : 1 ≤ L := hL₀1.trans hLL₀
  have hL0 : 0 < L := by linarith
  set R : ℝ := Real.sqrt X with hRdef
  have hRe : R = Real.exp (L / 2) := sqrt_eq_exp_half hX0
  have hRR : R * R = X := Real.mul_self_sqrt hX0.le
  have hR0 : 0 ≤ R := Real.sqrt_nonneg X
  have hR1 : 1 ≤ R := by
    by_contra h
    push Not at h
    nlinarith
  have hk : L ^ (A + B + 1) ≤ R := hRe ▸ hL₀ L hLL₀
  set P : ℝ := L ^ B with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hLA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  have ht0 : 0 ≤ |t| := abs_nonneg t
  set δ : ℝ := (L / 2) ^ (-(A + B)) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by linarith) _

  have hPδ : P * δ = L ^ (-A) / 2 ^ (-(A + B)) := by
    rw [hδ, Real.div_rpow hL0.le (by norm_num), hP, ← mul_div_assoc, ← Real.rpow_add hL0]
    congr 2
    ring

  have hPLR : P * L * R ≤ X * L ^ (-A) := by
    have h1 : P * L = L ^ (B + 1) := by rw [hP, Real.rpow_add_one hL0.ne']
    have h2 : L ^ (B + 1) = L ^ (A + B + 1) * L ^ (-A) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    rw [h1, h2]
    calc L ^ (A + B + 1) * L ^ (-A) * R ≤ R * L ^ (-A) * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hLA.le) hR0
      _ = X * L ^ (-A) := by rw [← hRR]; ring
  have hPLR0 : 0 ≤ P * L * R := by positivity
  have h1 := twist_abel w m t hX4 hCt hC₁ hδ0 htriv hgood
  have h2 := norm_sum_twF_sub_le t (show 1 ≤ X by linarith)
  have hsplit : (∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) - m * twG t X =
      ((∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) -
          m * ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) +
        m * ((∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X) := by ring
  have h3 : ‖m * ((∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X)‖ ≤
      3 + 2 * |t| * R := by
    rw [norm_mul]
    calc ‖m‖ * ‖(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X‖
        ≤ 1 * ‖(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X‖ :=
          mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ ≤ 3 + 2 * |t| * R := by rw [one_mul]; exact h2
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)

  have ha : C₁ * X * δ + X * (|t| * C₁ * δ) ≤
      2 * C₁ / 2 ^ (-(A + B)) * X * L ^ (-A) := by
    have hδP : δ ≤ P * δ := le_mul_of_one_le_left hδ0 hP1
    have htδ : |t| * δ ≤ P * δ := mul_le_mul_of_nonneg_right ht hδ0
    have hCX : 0 ≤ C₁ * X := mul_nonneg hC₁ hX0.le
    calc C₁ * X * δ + X * (|t| * C₁ * δ) = C₁ * X * (δ + |t| * δ) := by ring
      _ ≤ C₁ * X * (P * δ + P * δ) := mul_le_mul_of_nonneg_left (add_le_add hδP htδ) hCX
      _ = 2 * C₁ / 2 ^ (-(A + B)) * X * L ^ (-A) := by rw [hPδ]; ring

  have hb : (R + 1) * (|t| * Ct * (1 + L)) + (3 + 2 * |t| * R) ≤
      (4 * Ct + 5) * (X * L ^ (-A)) := by
    have e1 : (R + 1) * (|t| * Ct * (1 + L)) ≤ 4 * Ct * (P * L * R) := by
      have hR2 : R + 1 ≤ 2 * R := by linarith
      have hL2 : 1 + L ≤ 2 * L := by linarith
      have hx : |t| * Ct * (1 + L) ≤ P * Ct * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht hCt) hL2 (by linarith)
          (mul_nonneg (by linarith) hCt)
      calc (R + 1) * (|t| * Ct * (1 + L)) ≤ (2 * R) * (P * Ct * (2 * L)) :=
            mul_le_mul hR2 hx (mul_nonneg (mul_nonneg ht0 hCt) (by linarith)) (by linarith)
        _ = 4 * Ct * (P * L * R) := by ring
    have hPL1 : 1 ≤ P * L := one_le_mul_of_one_le_of_one_le hP1 hL1
    have e2 : (1 : ℝ) ≤ P * L * R := one_le_mul_of_one_le_of_one_le hPL1 hR1
    have e3 : |t| * R ≤ P * L * R := by
      have h31 : |t| * R ≤ P * R := mul_le_mul_of_nonneg_right ht hR0
      have h32 : P * R ≤ P * L * R := by
        have : P * 1 ≤ P * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this hR0
      exact h31.trans h32
    have e4 : (4 * Ct + 5) * (P * L * R) ≤ (4 * Ct + 5) * (X * L ^ (-A)) :=
      mul_le_mul_of_nonneg_left hPLR (by linarith)
    linarith
  have hfin : C₁ * X * δ + ((R + 1) * (|t| * Ct * (1 + L)) + X * (|t| * C₁ * δ)) +
      (3 + 2 * |t| * R) ≤ ((4 * Ct + 5) + 2 * C₁ / 2 ^ (-(A + B))) * X * L ^ (-A) := by
    have : ((4 * Ct + 5) + 2 * C₁ / 2 ^ (-(A + B))) * X * L ^ (-A) =
        (4 * Ct + 5) * (X * L ^ (-A)) + 2 * C₁ / 2 ^ (-(A + B)) * X * L ^ (-A) := by ring
    rw [this]
    linarith
  exact hfin

end ManinKP.Kai
end
section
open Complex
open TauCeti TauCeti.LFunctions NumberField IsDedekindDomain

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

def AgreeTw {𝔪 : Modulus K} {T : InfType K} (ψ : GrossenChar 𝔪 T) (w : UnitaryIdealWeight K)
    (t : ℝ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∈ integralIdealsPrimeTo 𝔪 →
    ψ.val v.asIdeal =
      w.1 v.asIdeal * ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

def IsPrincipalTw {𝔪 : Modulus K} {T : InfType K} (ψ : GrossenChar 𝔪 T) : Prop :=
  ∃ t : ℝ, T.IsNormType t ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
    ψ.val J = ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

def GenericAlt (D : ℝ) {q : ℕ} [NeZero q] {T : InfType K} (ψ : GrossenChar (qMod K q) T) : Prop :=
  ¬ IsPrincipalTw ψ ∧
  ∃ (w₁ w₂ : UnitaryIdealWeight K) (d₁ d₂ : AnalyticLFunctionData),
    AgreeTw ψ w₁ 0 ∧
    (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 → w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) ∧
    CardFor w₁ d₁ (D * (T.size + 1)) D q ∧ CardFor w₂ d₂ (D * (T.size + 1)) D q ∧
    d₁.polarOrder = 0 ∧ d₂.polarOrder = 0

def RealAlt (D : ℝ) (sg : ℝ → ℝ) {q : ℕ} [NeZero q] {T : InfType K}
    (ψ : GrossenChar (qMod K q) T) : Prop :=
  ¬ IsPrincipalTw ψ ∧
  ∃ (t : ℝ) (w₁ : UnitaryIdealWeight K) (d₁ : AnalyticLFunctionData),
    |t| ≤ T.size ∧ AgreeTw ψ w₁ t ∧
    (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 → w₁.1 P.asIdeal ^ 2 = 1) ∧
    CardFor w₁ d₁ D D q ∧ d₁.polarOrder = 0 ∧ d₁.dual = d₁ ∧
    ∀ ε : ℝ, 0 < ε → ∀ β : ℝ, d₁.entireCompletion (β : ℂ) = 0 →
      β ≤ 1 - sg ε * (q : ℝ) ^ (-ε)

section Grossen

variable {𝔪 : Modulus K} {T : InfType K}

theorem GrossenChar.val_pow (ψ : GrossenChar 𝔪 T) (I : Ideal (𝓞 K)) (k : ℕ) :
    ψ.val (I ^ k) = ψ.val I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ψ.val_one
  | succ k ih => rw [pow_succ, pow_succ, ψ.val_mul, ih]

theorem ppC_grossen (ψ : GrossenChar 𝔪 T) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ppC ψ.weight pe =
      (vonMangoldtK (pe.1.asIdeal ^ (pe.2 + 1)) : ℂ) * ψ.val (pe.1.asIdeal ^ (pe.2 + 1)) := by
  unfold ppC
  rw [vonMangoldtK_primePow pe.1.isPrime pe.1.ne_bot (Nat.le_add_left 1 pe.2),
    GrossenChar.val_pow, GrossenChar.weight_apply, Complex.natCast_log]

theorem ppN_eq_absNorm (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ppN pe = Ideal.absNorm (pe.1.asIdeal ^ (pe.2 + 1)) := by
  unfold ppN
  rw [map_pow]

theorem primePow_injective : Function.Injective
    (fun pe : HeightOneSpectrum (𝓞 K) × ℕ => pe.1.asIdeal ^ (pe.2 + 1)) := by
  intro pe pe' h
  have h' : pe.1.asIdeal ^ (pe.2 + 1) = pe'.1.asIdeal ^ (pe'.2 + 1) := h
  have hle : pe.1.asIdeal ≤ pe'.1.asIdeal := by
    have := pe'.1.isPrime
    apply Ideal.IsPrime.le_of_pow_le (n := pe.2 + 1)
    exact h'.le.trans (Ideal.pow_le_self (Nat.succ_ne_zero _))
  have he : pe.1.asIdeal = pe'.1.asIdeal :=
    (isMaximal_of_prime pe.1.isPrime pe.1.ne_bot).eq_of_le pe'.1.isPrime.ne_top hle
  have hv : pe.1 = pe'.1 := HeightOneSpectrum.ext he
  have hn : ppN pe = ppN pe' := by
    rw [ppN_eq_absNorm, ppN_eq_absNorm, h']
  unfold ppN at hn
  rw [← hv] at hn
  have hk : pe.2 + 1 = pe'.2 + 1 :=
    Nat.pow_right_injective (ppN_two_le_absNorm pe.1) hn
  exact Prod.ext hv (Nat.succ_injective hk)

theorem grossenSum_eq_ppSum (ψ : GrossenChar 𝔪 T) (X : ℝ) :
    grossenSum ψ X = ppSum ψ.weight ⌊X⌋₊ := by
  classical
  unfold grossenSum ppSum
  rw [Finset.sum_congr rfl fun pe _ => ppC_grossen ψ pe,
    ← Finset.sum_image (f := fun J : Ideal (𝓞 K) => (vonMangoldtK J : ℂ) * ψ.val J)
      (g := fun pe : HeightOneSpectrum (𝓞 K) × ℕ => pe.1.asIdeal ^ (pe.2 + 1))
      (fun a _ b _ h => primePow_injective h)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro J hJ
    obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp hJ
    rw [HeckeBridge.mem_idealsUpTo, ← ppN_eq_absNorm]
    exact mem_ppS.mp hpe
  · intro J hJ hJn
    by_contra hne
    have hv : vonMangoldtK J ≠ 0 := by
      intro h0
      apply hne
      rw [h0, Complex.ofReal_zero, zero_mul]
    obtain ⟨p, hp, hp0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hv
    apply hJn
    refine Finset.mem_image.mpr ⟨(⟨p, hp, hp0⟩, m - 1), ?_, ?_⟩
    · rw [mem_ppS, ppN_eq_absNorm]
      show Ideal.absNorm (p ^ (m - 1 + 1)) ≤ ⌊X⌋₊
      rw [Nat.sub_add_cancel hm]
      exact HeckeBridge.mem_idealsUpTo.mp hJ
    · show p ^ (m - 1 + 1) = p ^ m
      rw [Nat.sub_add_cancel hm]

theorem natCast_pow_cpow' (N k : ℕ) (s : ℂ) :
    (((N ^ k : ℕ) : ℂ)) ^ s = ((N : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem norm_grossenSum_sub_twisted_le (ψ : GrossenChar 𝔪 T) (w : UnitaryIdealWeight K) (t : ℝ)
    (h : AgreeTw ψ w t) (X : ℝ) :
    ‖grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)‖ ≤
      (𝔪.support.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) * Real.log (⌊X⌋₊ : ℝ) := by
  classical
  set N := ⌊X⌋₊ with hN
  rw [grossenSum_eq_ppSum]
  unfold ppSum
  rw [← Finset.sum_sub_distrib]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  set Bd : Finset (HeightOneSpectrum (𝓞 K) × ℕ) :=
    𝔪.support ×ˢ Finset.range (⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1) with hBd
  have hterm : ∀ pe ∈ ppS K N,
      ‖ppC ψ.weight pe - ppC w.1 pe * twF t (ppN pe)‖ ≤
        if pe ∈ Bd then Real.log (N : ℝ) else 0 := by
    intro pe hpe
    have hpN : ppN pe ≤ N := mem_ppS.mp hpe
    by_cases hmem : pe.1.asIdeal ∈ integralIdealsPrimeTo 𝔪
    · have he : ppC ψ.weight pe = ppC w.1 pe * twF t (ppN pe) := by
        unfold ppC twF ppN
        rw [natCast_pow_cpow', GrossenChar.weight_apply, h pe.1 hmem, mul_pow,
          Complex.ofReal_natCast]
        ring
      rw [he, sub_self, norm_zero]
      split_ifs
      · exact hlogN
      · exact le_rfl
    · have hsupp : pe.1 ∈ 𝔪.support := by
        by_contra hn
        exact hmem (good_of_notin pe.1 hn)
      have hk : pe.2 < ⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1 := by
        have h1 : ((2 : ℝ)) ^ (pe.2 + 1) ≤ (N : ℝ) := by
          exact_mod_cast (two_pow_le_ppN pe).trans hpN
        have h2 : ((pe.2 + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) h1
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h3 : ((pe.2 + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hl2]; exact h2
        have h4 : pe.2 + 1 ≤ ⌊Real.log (N : ℝ) / Real.log 2⌋₊ := Nat.le_floor h3
        omega
      have hB' : pe ∈ Bd := by
        rw [hBd]
        exact Finset.mem_product.mpr ⟨hsupp, Finset.mem_range.mpr hk⟩
      simp only [hB', ↓reduceIte]
      have h0 : ppC ψ.weight pe = 0 := by
        unfold ppC
        rw [GrossenChar.weight_apply, ψ.val_of_not_mem hmem, zero_pow (Nat.succ_ne_zero _),
          mul_zero]
      rw [h0, zero_sub, norm_neg, norm_mul, norm_twF t (ppN_pos pe), mul_one]
      refine (norm_ppC_le w pe).trans ?_
      exact Real.log_le_log (by exact_mod_cast ppN_pos pe) (by exact_mod_cast hpN)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter]
  have hc : ((ppS K N).filter (· ∈ Bd)).card ≤ Bd.card :=
    Finset.card_le_card fun pe hpe => (Finset.mem_filter.mp hpe).2
  rw [Finset.sum_const, nsmul_eq_mul]
  have hBc : (Bd.card : ℝ) ≤
      (𝔪.support.card : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
    rw [hBd, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hf : ((⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogN hl2.le)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  calc (((ppS K N).filter (· ∈ Bd)).card : ℝ) * Real.log (N : ℝ)
      ≤ (Bd.card : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlogN
    _ ≤ _ := mul_le_mul_of_nonneg_right hBc hlogN

end Grossen

theorem bad_le (q : ℕ) [NeZero q] {X B : ℝ} (hX : 1 ≤ X) (hL1 : 1 ≤ Real.log X) (hB : 0 < B)
    (hqL : (q : ℝ) ≤ Real.log X ^ B) :
    ((qMod K q).support.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) *
        Real.log (⌊X⌋₊ : ℝ) ≤
      6 * (Module.finrank ℤ (𝓞 K) : ℝ) * B * Real.log X ^ 3 := by
  set L : ℝ := Real.log X with hL
  set n : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) with hn
  set c : ℝ := ((qMod K q).support.card : ℝ) with hc
  have hL0 : 0 < L := by linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hcard : c * Real.log 2 ≤ n * Real.log q := by
    have h1 : ((2 : ℝ)) ^ (qMod K q).support.card ≤ (q : ℝ) ^ Module.finrank ℤ (𝓞 K) := by
      exact_mod_cast card_support_qMod (K := K) q
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_pow] at h2
  have hlogq : Real.log q ≤ B * L := by
    have h1 : Real.log q ≤ Real.log (L ^ B) := Real.log_le_log hq0 hqL
    rw [Real.log_rpow hL0] at h1
    have h2 : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hL0
      linarith
    have := mul_le_mul_of_nonneg_left h2 hB.le
    linarith
  have hc2 : c ≤ 2 * n * B * L := by
    have h1 : c * (1 / 2) ≤ c * Real.log 2 := mul_le_mul_of_nonneg_left hl2 hc0
    have h2 : n * Real.log q ≤ n * (B * L) := mul_le_mul_of_nonneg_left hlogq hn0
    linarith
  have hN1 : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hlN0 : 0 ≤ Real.log (⌊X⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hlN : Real.log (⌊X⌋₊ : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  have hdiv : Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1 ≤ 3 * L := by
    have h1 : Real.log (⌊X⌋₊ : ℝ) / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdiv0 : 0 ≤ Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1 := by
    have : 0 ≤ Real.log (⌊X⌋₊ : ℝ) / Real.log 2 := div_nonneg hlN0 (by linarith)
    linarith
  have h2nBL : 0 ≤ 2 * n * B * L := by positivity
  calc c * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) * Real.log (⌊X⌋₊ : ℝ)
      ≤ (2 * n * B * L) * (3 * L) * L :=
        mul_le_mul (mul_le_mul hc2 hdiv hdiv0 h2nBL) hlN hlN0 (by positivity)
    _ = 6 * n * B * L ^ 3 := by ring

open Classical in
set_option maxHeartbeats 4200000 in
theorem estimate_of_cards (hW : WeightPNT) (hZ : ∀ (K : Type) [Field K] [NumberField K]
    (u : UnitaryIdealWeight K) (d : AnalyticLFunctionData) (D : ℝ), ZetaCard u d D → d.polarOrder 1 = 1 →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        ‖ppSum u.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ C * x * Real.log x ^ (-A)) :
    OMA.R_mo_292130_R1.H2 := by
  classical
  intro K _ _ D sg hD hsg
  dsimp only
  rintro ⟨w,hz,ho⟩ A B hA hB
  obtain ⟨w₀,d₀,hZc,hpole⟩ := zeta_of_record (D:=D) (c:=sg) w hz ho
  obtain ⟨hG,hR,hT⟩ := hW
  obtain ⟨Ct, hCt0, hCt⟩ := hT K
  obtain ⟨CG, XG, hGen⟩ := hG K D A B hD hA hB w₀ d₀ hZc
  obtain ⟨CR, XR, hReal⟩ :=
    hR K D (A + B) (B + 1) hD (by linarith) (by linarith) w₀ d₀ hZc sg hsg
  obtain ⟨CD, hDed⟩ := hZ K w₀ d₀ D hZc hpole (A + B) (by linarith)
  obtain ⟨C₂, X₂, hC₂0, hX₂4, htw₂⟩ :=
    twist_pnt (K := K) A B Ct (max CR 0) hA hB hCt0 (le_max_right _ _)
  obtain ⟨C₃, X₃, hC₃0, hX₃4, htw₃⟩ :=
    twist_pnt (K := K) A B (Ct + 1) (max CD 0) hA hB (by linarith) (le_max_right _ _)
  obtain ⟨L₅, hL₅1, hL₅⟩ := exists_rpow_le_exp_half (A + (3 : ℕ))
  set n : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨6 * n * B + (max CG 0 + C₂ + C₃),
    max (max XG (max X₂ X₃))
      (max (Real.exp L₅) (max ((max XR 1) ^ 2) (Real.exp (2 * 2 ^ B)))), ?_⟩
  intro X hX q _ hqL k t0

  intro hTL f

  intro hf _

  intro hal
  let T : InfType K := ⟨k,t0⟩
  let ψ : GrossenChar (qMod K q) T := ⟨f,by
    intro J
    rw [hf]
    congr 1
    all_goals first | rfl | exact Subsingleton.elim _ _⟩
  change T.size ≤ Real.log X ^ B at hTL
  change ‖grossenSum ψ X - grossenMain ψ X‖ ≤ _
  have hXa := (le_max_left _ _).trans hX
  have hXb := (le_max_right _ _).trans hX
  have hXG : XG ≤ X := (le_max_left _ _).trans hXa
  have hX₂ : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXa
  have hX₃ : X₃ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXa
  have hX5 : Real.exp L₅ ≤ X := (le_max_left _ _).trans hXb
  have hXc := (le_max_right _ _).trans hXb
  have hXR2 : (max XR 1) ^ 2 ≤ X := (le_max_left _ _).trans hXc
  have hXe : Real.exp (2 * 2 ^ B) ≤ X := (le_max_right _ _).trans hXc
  have hX4 : 4 ≤ X := hX₂4.trans hX₂
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  have hLL₅ : L₅ ≤ L := (Real.le_log_iff_exp_le hX0).mpr hX5
  have hL1 : 1 ≤ L := hL₅1.trans hLL₅
  have hL0 : 0 < L := by linarith
  have hLB : 2 * 2 ^ B ≤ L := (Real.le_log_iff_exp_le hX0).mpr hXe
  have h2B : (0 : ℝ) < 2 ^ B := Real.rpow_pos_of_pos (by norm_num) B
  set R : ℝ := Real.sqrt X with hRdef
  have hRe : R = Real.exp (L / 2) := sqrt_eq_exp_half hX0
  have hRR : R * R = X := Real.mul_self_sqrt hX0.le
  have hR0 : 0 ≤ R := Real.sqrt_nonneg X
  have hR2 : 2 ≤ R := by
    by_contra h
    push Not at h
    nlinarith
  have hRX : R ≤ X := by nlinarith
  have hRM : max XR 1 ≤ R := by
    have hM1 : (1 : ℝ) ≤ max XR 1 := le_max_right _ _
    by_contra h
    push Not at h
    nlinarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hS0 : 0 ≤ T.size := by
    unfold InfType.size
    exact Finset.sum_nonneg fun w _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hLA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  set Y : ℝ := X * L ^ (-A) with hY
  have hY0 : 0 ≤ Y := mul_nonneg hX0.le hLA.le
  have hL3 : L ^ 3 ≤ Y := by
    have h1 : L ^ (A + (3 : ℕ)) ≤ R := hRe ▸ hL₅ L hLL₅
    rw [Real.rpow_add_natCast hL0.ne'] at h1
    have h2 : L ^ 3 = L ^ A * L ^ 3 * L ^ (-A) := by
      rw [Real.rpow_neg hL0.le]
      field_simp
    rw [h2, hY]
    exact mul_le_mul_of_nonneg_right (h1.trans hRX) hLA.le
  have hRHS : (6 * n * B + (max CG 0 + C₂ + C₃)) * X * L ^ (-A) =
      6 * n * B * Y + max CG 0 * Y + C₂ * Y + C₃ * Y := by rw [hY]; ring
  have hC₂Y : 0 ≤ C₂ * Y := mul_nonneg hC₂0 hY0
  have hC₃Y : 0 ≤ C₃ * Y := mul_nonneg hC₃0 hY0
  have hCGY : 0 ≤ max CG 0 * Y := mul_nonneg (le_max_right _ _) hY0
  have hbad : ∀ (w : UnitaryIdealWeight K) (t : ℝ), AgreeTw ψ w t →
      ‖grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)‖ ≤ 6 * n * B * Y := by
    intro w t hag
    refine ((norm_grossenSum_sub_twisted_le ψ w t hag X).trans
      (bad_le q (by linarith) hL1 hB hqL)).trans ?_
    exact mul_le_mul_of_nonneg_left hL3 (by positivity)

  have hjf : ∀ j : ℕ, R ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
      L / 2 ≤ Real.log (j : ℝ) ∧ (2 : ℝ) ≤ (j : ℝ) := by
    intro j hRj _
    refine ⟨?_, hR2.trans hRj⟩
    have h1 : Real.log R = L / 2 := Real.log_sqrt hX0.le
    rw [← h1]
    exact Real.log_le_log (by linarith) hRj
  have hcases : GenericAlt D ψ ∨ RealAlt D sg ψ ∨ IsPrincipalTw ψ := by
    by_cases hp : IsPrincipalTw ψ
    · exact Or.inr (Or.inr hp)
    rcases hal hp with ⟨w,v,hew,rw1,rv1,hsq⟩|⟨w,t,ht,hew,rw1,hsq⟩
    · obtain ⟨u,d,hu,cu,pu,_⟩ := nonpolar_of_record (D:=D) (c:=sg)
        (H:=D*(T.size+1)) (q:=q) (b:=False) w rw1
      obtain ⟨u',d',hu',cu',pu',_⟩ := nonpolar_of_record (D:=D) (c:=sg)
        (H:=D*(T.size+1)) (q:=q) (b:=False) v rv1
      refine Or.inl ⟨hp,u,u',d,d',?_,?_,cu,cu',pu,pu'⟩
      · intro p h
        rw [hu]
        exact hew p h
      intro p
      rw [hu,hu']
      exact hsq p
    · obtain ⟨u,d,hu,cu,pu,hr⟩ := nonpolar_of_record (D:=D) (c:=sg)
        (H:=D) (q:=q) (b:=True) w rw1
      refine Or.inr (Or.inl ⟨hp,t,u,d,ht,?_,?_,cu,pu,hr trivial⟩)
      · intro p h
        rw [hu]
        exact hew p h
      intro p
      rw [hu]
      exact hsq p
  rcases hcases with hgen | hreal | hprin
  ·
    obtain ⟨hnp, w₁, w₂, d₁, d₂, hag, hsq, c1, c2, hp1, hp2⟩ := hgen
    have hmain : grossenMain ψ X = 0 := by
      unfold grossenMain
      split_ifs with h
      · exact absurd h hnp
      · rfl
    have h1 := hGen X hXG q hq1 hqL T.size hS0 hTL w₁ w₂ d₁ d₂ hsq c1 c2 hp1 hp2
    have h2 := hbad w₁ 0 hag
    have e : ∑ pe ∈ ppS K ⌊X⌋₊, ppC w₁.1 pe * twF 0 (ppN pe) = ppSum w₁.1 ⌊X⌋₊ := by
      unfold ppSum
      refine Finset.sum_congr rfl fun pe _ => ?_
      have : twF 0 (ppN pe) = 1 := by simp [twF]
      rw [this, mul_one]
    rw [e] at h2
    rw [hmain, sub_zero, hRHS]
    have h3 := norm_add_le (grossenSum ψ X - ppSum w₁.1 ⌊X⌋₊) (ppSum w₁.1 ⌊X⌋₊)
    rw [sub_add_cancel] at h3
    have h4 : CG * X * L ^ (-A) ≤ max CG 0 * Y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
    linarith
  ·
    obtain ⟨hnp, t, w₁, d₁, ht, hag, hreal', c1, hp1, hdual, hsieg⟩ := hreal
    have hmain : grossenMain ψ X = 0 := by
      unfold grossenMain
      split_ifs with h
      · exact absurd h hnp
      · rfl
    have htriv : ∀ j : ℕ, 1 ≤ j →
        ‖ppSum w₁.1 j - 0 * (j : ℂ)‖ ≤ Ct * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
      intro j _
      rw [zero_mul, sub_zero]
      exact hCt w₁ j
    have hgood : ∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
        ‖ppSum w₁.1 j - 0 * (j : ℂ)‖ ≤
          max CR 0 * (j : ℝ) * (Real.log X / 2) ^ (-(A + B)) := by
      intro j hRj hjN
      rw [zero_mul, sub_zero]
      obtain ⟨hl1, hj2⟩ := hjf j hRj hjN
      have hXRj : XR ≤ (j : ℝ) := (le_max_left XR 1).trans (hRM.trans hRj)
      have hlj0 : 0 < Real.log (j : ℝ) := by linarith
      have h2Blj : (2 : ℝ) ^ B ≤ Real.log (j : ℝ) := by linarith
      have hqj : (q : ℝ) ≤ Real.log (j : ℝ) ^ (B + 1) := by
        calc (q : ℝ) ≤ L ^ B := hqL
          _ ≤ (2 * Real.log (j : ℝ)) ^ B := Real.rpow_le_rpow hL0.le (by linarith) hB.le
          _ = 2 ^ B * Real.log (j : ℝ) ^ B := Real.mul_rpow (by norm_num) hlj0.le
          _ ≤ Real.log (j : ℝ) * Real.log (j : ℝ) ^ B :=
              mul_le_mul_of_nonneg_right h2Blj (Real.rpow_nonneg hlj0.le _)
          _ = Real.log (j : ℝ) ^ (B + 1) := by rw [Real.rpow_add_one hlj0.ne']; ring
      have h := hReal (j : ℝ) hXRj q hq1 hqj w₁ d₁ hreal' c1 hp1 hdual hsieg
      rw [Nat.floor_natCast] at h
      refine h.trans ?_
      have hδj : Real.log (j : ℝ) ^ (-(A + B)) ≤ (L / 2) ^ (-(A + B)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hl1 (by linarith)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      calc CR * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B))
          ≤ max CR 0 * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0)
              (Real.rpow_nonneg hlj0.le _)
        _ ≤ max CR 0 * (j : ℝ) * (L / 2) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_left hδj (mul_nonneg (le_max_right _ _) hj0)
    have h1 := htw₂ X hX₂ w₁ 0 t (ht.trans hTL) (by simp) htriv hgood
    rw [zero_mul, sub_zero] at h1
    have h2 := hbad w₁ t hag
    rw [hmain, sub_zero, hRHS]
    have h3 := norm_add_le
      (grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w₁.1 pe * twF t (ppN pe))
      (∑ pe ∈ ppS K ⌊X⌋₊, ppC w₁.1 pe * twF t (ppN pe))
    rw [sub_add_cancel] at h3
    have h4 : C₂ * X * L ^ (-A) = C₂ * Y := by rw [hY]; ring
    linarith
  ·
    have hmain : grossenMain ψ X = twG hprin.choose X := by
      unfold grossenMain twG
      split_ifs with h
      · show (X : ℂ) ^ (1 + ((Exists.choose h : ℝ) : ℂ) * Complex.I) /
            (1 + ((Exists.choose h : ℝ) : ℂ) * Complex.I) =
          (X : ℂ) ^ (((Exists.choose h : ℝ) : ℂ) * Complex.I + 1) /
            (((Exists.choose h : ℝ) : ℂ) * Complex.I + 1)
        rw [add_comm]
      · exact absurd hprin h
    obtain ⟨hTt, hval⟩ := hprin.choose_spec
    set t : ℝ := hprin.choose with htdef
    have hag : AgreeTw ψ w₀ t := fun v hv => by rw [hval _ hv, hZc.one v, one_mul]
    have ht : |t| ≤ T.size := by
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have h1 : |T.t w| ≤ T.size := by
        unfold InfType.size
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          (Finset.single_le_sum (f := fun w => |(T.k w : ℝ)| + |T.t w|)
            (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ w))
      have hm : (1 : ℝ) ≤ (w.mult : ℝ) := InfinitePlace.one_le_mult
      have h2 : |t| ≤ |T.t w| := by
        rw [(hTt w).1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (w.mult : ℝ))]
        exact le_mul_of_one_le_right (abs_nonneg t) hm
      exact h2.trans h1
    have htriv : ∀ j : ℕ, 1 ≤ j →
        ‖ppSum w₀.1 j - 1 * (j : ℂ)‖ ≤ (Ct + 1) * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
      intro j hj1
      have h1 := hCt w₀ j
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hlog : 0 ≤ Real.log (j : ℝ) := Real.log_natCast_nonneg j
      have h2 : (j : ℝ) ≤ (j : ℝ) * (1 + Real.log (j : ℝ)) :=
        le_mul_of_one_le_right hj0 (by linarith)
      have h3 : ‖(1 : ℂ) * (j : ℂ)‖ = (j : ℝ) := by simp
      have h4 := norm_sub_le (ppSum w₀.1 j) (1 * (j : ℂ))
      have h5 : (Ct + 1) * (j : ℝ) * (1 + Real.log (j : ℝ)) =
          Ct * (j : ℝ) * (1 + Real.log (j : ℝ)) + (j : ℝ) * (1 + Real.log (j : ℝ)) := by ring
      linarith
    have hgood : ∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
        ‖ppSum w₀.1 j - 1 * (j : ℂ)‖ ≤
          max CD 0 * (j : ℝ) * (Real.log X / 2) ^ (-(A + B)) := by
      intro j hRj hjN
      obtain ⟨hl1, hj2⟩ := hjf j hRj hjN
      have hlj0 : 0 < Real.log (j : ℝ) := by linarith
      have h := hDed (j : ℝ) hj2
      rw [Nat.floor_natCast, Complex.ofReal_natCast] at h
      rw [one_mul]
      refine h.trans ?_
      have hδj : Real.log (j : ℝ) ^ (-(A + B)) ≤ (L / 2) ^ (-(A + B)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hl1 (by linarith)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      calc CD * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B))
          ≤ max CD 0 * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0)
              (Real.rpow_nonneg hlj0.le _)
        _ ≤ max CD 0 * (j : ℝ) * (L / 2) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_left hδj (mul_nonneg (le_max_right _ _) hj0)
    have h1 := htw₃ X hX₃ w₀ 1 t (ht.trans hTL) (by simp) htriv hgood
    rw [one_mul] at h1
    have h2 := hbad w₀ t hag
    rw [hmain, hRHS]
    have h3 := norm_add_le
      (grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w₀.1 pe * twF t (ppN pe))
      ((∑ pe ∈ ppS K ⌊X⌋₊, ppC w₀.1 pe * twF t (ppN pe)) - twG t X)
    rw [sub_add_sub_cancel] at h3
    have h4 : C₃ * X * L ^ (-A) = C₃ * Y := by rw [hY]; ring
    linarith

end ManinKP.Kai
end

open ManinKP.Kai in
theorem OMA.solution : OMA.R_mo_292130_R1.H2 :=
  estimate_of_cards weightPNT (fun _ _ _ _ _ _ => dedekindPsi_of_zetaCard)


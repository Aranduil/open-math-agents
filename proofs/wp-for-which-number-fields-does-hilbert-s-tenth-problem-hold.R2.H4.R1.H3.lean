import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1
import Mathlib
/-
本文件改编自 dgaz52/manin72 的 Mathproof，按 Apache License 2.0 发布。
原始源码见 https://github.com/dgaz52/manin72 。已调整依赖、定理接口和 Lean 版本。
-/
open scoped NumberField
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
theorem IsPrimeTo.not_dvd (h : IsPrimeTo I S) {𝔭 : HeightOneSpectrum R} (h𝔭 : 𝔭 ∈ S) :
    ¬ 𝔭.asIdeal ∣ I := h.2 𝔭 h𝔭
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
theorem IsPrimeTo.mono (hST : S ⊆ T) (h : IsPrimeTo I T) : IsPrimeTo I S :=
  ⟨h.1, fun _𝔭 h𝔭 ↦ h.not_dvd (hST h𝔭)⟩
theorem IsPrimeTo.ne_bot (h : IsPrimeTo I S) : I ≠ ⊥ := h.1
theorem IsPrimeTo.pow (h : IsPrimeTo I S) (n : ℕ) : IsPrimeTo (I ^ n) S := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact isPrimeTo_mul_iff.mpr ⟨ih, h⟩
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

-- TauCeti.RingTheory.DedekindDomain.PrimesAbove
section
section
namespace IsDedekindDomain
variable (R : Type*) [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
namespace HeightOneSpectrum
section IsDomain
variable [IsDomain R] [IsDomain B] [Algebra.IsIntegral R B]
instance liesOver_under (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (under R w).asIdeal :=
  ⟨under_asIdeal R w⟩
variable {R B} in
theorem under_eq_iff_liesOver {v : HeightOneSpectrum R} {w : HeightOneSpectrum B} :
    under R w = v ↔ w.asIdeal.LiesOver v.asIdeal := by
  rw [HeightOneSpectrum.ext_iff, under_asIdeal, Ideal.liesOver_iff, eq_comm]
section UnderTower
variable {A C : Type*} [CommRing A] [CommRing C] [IsDomain C]
  [Algebra A R] [Algebra R C] [Algebra A C] [IsScalarTower A R C]
  [Algebra.IsIntegral R C]
end UnderTower
end IsDomain
section
variable {R B}
variable (B) [FaithfulSMul R B]
end
end HeightOneSpectrum
variable [IsDomain R] [IsDedekindDomain B] [Algebra.IsIntegral R B]
end IsDedekindDomain
end
end

-- TauCeti.NumberTheory.RamificationInertia.Tower
section
open Ideal Module
namespace TauCeti.RamificationInertia
section Bounds
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S]
theorem ncard_primesOver_le_finrank (p : Ideal R) :
    (p.primesOver S).ncard ≤ finrank R S := by
  by_cases hp : p.IsPrime
  swap
  · have : p.primesOver S = ∅ := Set.eq_empty_of_forall_notMem fun P hP ↦
      hp (hP.2.over.symm ▸ hP.1.under R)
    simp [this]
  have : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones,
    ← Ideal.sum_ramification_inertia_eq_finrank p S]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have : q.1.IsPrime := q.2.1
  exact Nat.succ_le_of_lt (Nat.mul_pos (q.1.ramificationIdx_pos R) (q.1.inertiaDeg_pos R))
end Bounds
section Tower
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [Module.Finite R S] [Module.Flat S T]
end Tower
section Descent
variable {A R S : Type*} [CommRing A] [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDomain S]
  [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S] [Algebra.IsIntegral R S]
  [Module.IsTorsionFree R S] [Algebra.EssFiniteType A R] [Algebra.EssFiniteType A S]
end Descent
end TauCeti.RamificationInertia
end

-- TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
section
namespace NumberField.RingOfIntegers
variable {K L M : Type*} [Field K] [Field L] [Field M]
end NumberField.RingOfIntegers
namespace Ideal
open NumberField
variable {K L M : Type*} [Field K] [Field L] [Field M]
@[simp]
theorem comap_mapRingEquiv_eq_bot_iff (I : Ideal (𝓞 L)) (e : K ≃+* L) :
    Ideal.comap (RingOfIntegers.mapRingEquiv e) I = ⊥ ↔ I = ⊥ := by
  rw [← Ideal.map_symm]
  exact Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv e).symm.injective
end Ideal
end

-- TauCeti.RingTheory.Ideal.Norm.AbsNorm
section
namespace Ideal
variable {R R' : Type*} [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R'] [Module.Free ℤ R] [Module.Free ℤ R']
@[simp]
theorem absNorm_comap_of_ringEquiv (e : R ≃+* R') (I : Ideal R') :
    absNorm (Ideal.comap e I) = absNorm I := by
  rw [absNorm_apply, absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ e (Ideal.map_comap_eq_self_of_equiv e I).symm)
@[simp]
theorem absNorm_map_of_ringEquiv (e : R ≃+* R') (I : Ideal R) :
    absNorm (I.map e) = absNorm I := by
  rw [← Ideal.comap_symm]
  exact absNorm_comap_of_ringEquiv e.symm I
end Ideal
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
namespace Int
end Int
section AbsNormCongruence
variable {S : Type*} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]
end AbsNormCongruence
end

-- TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
section
open scoped NumberField
namespace TauCeti
end TauCeti
namespace Ideal
section Ring
variable {S : Type*} [Ring S] [Algebra (𝓞 ℚ) S]
end Ring
section CommRing
variable {S : Type*} [CommRing S] [Algebra (𝓞 ℚ) S]
end CommRing
end Ideal
namespace Rat.HeightOneSpectrum
open IsDedekindDomain
end Rat.HeightOneSpectrum
namespace Rat.RingOfIntegers
@[simp]
theorem ideal_span_absNorm_eq_self (J : Ideal (𝓞 ℚ)) :
    Ideal.span {(Ideal.absNorm J : 𝓞 ℚ)} = J := by
  have h := Int.ideal_span_absNorm_eq_self (J.map Rat.ringOfIntegersEquiv)
  rw [Ideal.absNorm_map_of_ringEquiv] at h
  have h' := congrArg (Ideal.comap Rat.ringOfIntegersEquiv) h
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective] at h'
end Rat.RingOfIntegers
namespace Rat.HeightOneSpectrum
open IsDedekindDomain
end Rat.HeightOneSpectrum
namespace TauCeti
end TauCeti
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
namespace Ideal
open Module MulAction
open scoped Pointwise
variable {K : Type*} [Field K] [NumberField K]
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
def higherDegreePrimes (K : Type*) [Field K] :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | 1 < Ideal.inertiaDeg 𝔭.asIdeal ℤ}
omit [NumberField K] in
@[simp]
theorem mem_higherDegreePrimes {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ higherDegreePrimes K ↔ 1 < Ideal.inertiaDeg 𝔭.asIdeal ℤ :=
  Iff.rfl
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
theorem rationalPrimeBelow_pow_le_absNorm {𝔭 : HeightOneSpectrum (𝓞 K)} {n : ℕ}
    (hn : n ≤ Ideal.inertiaDeg 𝔭.asIdeal ℤ) : rationalPrimeBelow 𝔭 ^ n ≤ Ideal.absNorm 𝔭.asIdeal :=

  absNorm_eq_rationalPrimeBelow_pow 𝔭 ▸
    Nat.pow_le_pow_right (prime_rationalPrimeBelow 𝔭).one_lt.le hn
theorem mem_higherDegreePrimes_of_one_lt_inertiaDeg {E : Type*} [Field E] [Algebra K E]
    {𝔓 : HeightOneSpectrum (𝓞 E)} (h : 1 < 𝔓.asIdeal.inertiaDeg (𝓞 K)) :
    𝔓 ∈ higherDegreePrimes E := by
  rw [mem_higherDegreePrimes, Ideal.inertiaDeg_tower (R := ℤ) (𝔓.asIdeal.under (𝓞 K)) 𝔓.asIdeal]
  have := Ideal.inertiaDeg_pos (𝔓.asIdeal.under (𝓞 K)) ℤ
  nlinarith
theorem _root_.IsDedekindDomain.HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one
    {E : Type*} [Field E] [NumberField E] [Algebra K E] {𝔓 : HeightOneSpectrum (𝓞 E)}
    (h : 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1) :
    Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm (𝔓.under (𝓞 K)).asIdeal := by
  rw [← Ideal.absNorm_pow_inertiaDeg (𝔓.under (𝓞 K)).asIdeal 𝔓.asIdeal, h, pow_one]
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
theorem _root_.IsDedekindDomain.HeightOneSpectrum.encard_setOf_under_eq_le_finrank
    {E : Type*} [Field E] [NumberField E] [Algebra K E]
    (p : HeightOneSpectrum (𝓞 K)) :
    {P : HeightOneSpectrum (𝓞 E) | P.under (𝓞 K) = p}.encard ≤ Module.finrank K E := by
  have hdiv : ∀ P : HeightOneSpectrum (𝓞 E),
      P.under (𝓞 K) = p ↔
        P.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 E)) p.asIdeal := fun P ↦ by
    rw [HeightOneSpectrum.under_eq_iff_liesOver, Ideal.liesOver_iff_dvd_map P.isPrime.ne_top]
  let e : {P : HeightOneSpectrum (𝓞 E) // P.under (𝓞 K) = p} ≃
      p.asIdeal.primesOver (𝓞 E) :=
    (Equiv.subtypeEquivRight hdiv).trans
      (HeightOneSpectrum.equivPrimesOver (𝓞 E) p.ne_bot)
  have hfin : (p.asIdeal.primesOver (𝓞 E)).Finite :=
    Algebra.QuasiFinite.finite_primesOver p.asIdeal
  calc
    {P : HeightOneSpectrum (𝓞 E) | P.under (𝓞 K) = p}.encard =
        (p.asIdeal.primesOver (𝓞 E)).encard := Set.encard_congr e
    _ = (p.asIdeal.primesOver (𝓞 E)).ncard := hfin.cast_ncard_eq.symm
    _ ≤ Module.finrank K E := by
      exact ENat.natCast_le_natCast.mpr <| by
        simpa only [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E] using
          TauCeti.RamificationInertia.ncard_primesOver_le_finrank (S := 𝓞 E) p.asIdeal
end TauCeti
end

-- TauCeti.Analysis.PSeries
section
namespace TauCeti
theorem tsum_nat_rpow_neg_le_two {t : ℝ} (ht : 2 ≤ t) : ∑' m : ℕ, (m : ℝ) ^ (-t) ≤ 2 := by
  have hsum : ∀ u : ℝ, 1 < u → Summable fun m : ℕ ↦ (m : ℝ) ^ (-u) := fun u hu ↦
    Real.summable_nat_rpow.mpr (by linarith)
  have hfun : (fun m : ℕ ↦ (m : ℝ) ^ (-(2 : ℝ))) = fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2 := by
    funext m
    rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_two, one_div]
  have hzeta : ∑' m : ℕ, (m : ℝ) ^ (-(2 : ℝ)) = Real.pi ^ 2 / 6 := by
    rw [hfun]
    exact hasSum_zeta_two.tsum_eq
  refine le_trans (Summable.tsum_le_tsum (fun m ↦ ?_) (hsum t (by linarith))
    (hsum 2 one_lt_two)) ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  · rw [hzeta]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
open Filter Topology
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Pow.Bounds
section
namespace Real
theorem rpow_neg_le_half {y s : ℝ} (hy : 2 ≤ y) (hs : 1 ≤ s) : y ^ (-s) ≤ 1 / 2 :=
  calc y ^ (-s) ≤ (2 : ℝ) ^ (-s) := rpow_le_rpow_of_nonpos two_pos hy (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 1 / 2 := by norm_num
end Real
namespace TauCeti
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
variable [NumberField K]
end Factorization
noncomputable def zeroExtend (f : IdealArithmeticFunction K) : Ideal (𝓞 K) → ℂ := fun I =>
  Function.extend Subtype.val f 0 I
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
  exact (Ideal.finite_setOfPred_absNorm_eq n).preimage Subtype.val_injective.injOn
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
@[simp]
theorem apply_bot (χ : MultiplicativeIdealWeight K) : χ ⊥ = 0 := map_zero χ
noncomputable instance : One (MultiplicativeIdealWeight K) where
  one :=
    { toMonoidWithZeroHom := 1
      finite_setOf_apply_eq_zero := by
        refine Set.finite_empty.subset fun 𝔭 h𝔭 ↦ ?_
        exact 𝔭.ne_bot (MonoidWithZeroHom.one_apply_eq_zero_iff.mp h𝔭) }
def badPrimes (χ : MultiplicativeIdealWeight K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | χ 𝔭.asIdeal = 0}
section Operations
variable {S : Set (HeightOneSpectrum (𝓞 K))}
@[simp]
theorem one_apply (I : Ideal (𝓞 K)) :
    (1 : MultiplicativeIdealWeight K) I = if I = ⊥ then 0 else 1 :=
  MonoidWithZeroHom.one_apply_def I
end Operations
def toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) : IdealArithmeticFunction K :=
  IdealArithmeticFunction.restrict χ
@[simp]
theorem toIdealArithmeticFunction_apply (χ : MultiplicativeIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ I :=
  IdealArithmeticFunction.restrict_apply _ I
theorem isMultiplicative_toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) :
    χ.toIdealArithmeticFunction.IsMultiplicative := by
  constructor <;> simp
  rw [← Ideal.one_eq_top, map_one]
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
noncomputable instance : One (UnitaryIdealWeight K) :=
  ⟨1, fun 𝔭 _ ↦ by simp [MultiplicativeIdealWeight.one_apply, 𝔭.ne_bot]⟩
end UnitaryIdealWeight
namespace UnitaryIdealWeight
@[simp]
theorem val_one : (1 : UnitaryIdealWeight K).1 = 1 := rfl
def toIdealArithmeticFunction (χ : UnitaryIdealWeight K) : IdealArithmeticFunction K :=
  χ.1.toIdealArithmeticFunction
@[simp]
theorem toIdealArithmeticFunction_apply (χ : UnitaryIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ.1 I :=
  MultiplicativeIdealWeight.toIdealArithmeticFunction_apply χ.1 I
theorem isMultiplicative_toIdealArithmeticFunction (χ : UnitaryIdealWeight K) :
    χ.toIdealArithmeticFunction.IsMultiplicative :=
  MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction χ.1
@[simp]
theorem toIdealArithmeticFunction_one :
    (1 : UnitaryIdealWeight K).toIdealArithmeticFunction = 1 := by
  rw [toIdealArithmeticFunction, val_one,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
end UnitaryIdealWeight
end TauCeti
end

-- TauCeti.Order.Northcott.Basic
section
namespace TauCeti
open Filter
open scoped Topology
variable {ι : Type*} (N : ι → ℕ) [Northcott N]
theorem finite_setOf_natCast_le (x : ℝ) : {i : ι | (N i : ℝ) ≤ x}.Finite :=
  (Northcott.finite_le (h := N) ⌊x⌋₊).subset fun _ hi ↦ Nat.le_floor hi
noncomputable def normLE (x : ℝ) : Finset ι :=
  (finite_setOf_natCast_le N x).toFinset
noncomputable def summatory {M : Type*} [AddCommMonoid M]
    (w : ι → M) (x : ℝ) : M :=
  ∑ i ∈ normLE N x, w i
theorem summatory_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℝ) : 0 ≤ summatory N w x :=
  Finset.sum_nonneg fun i _ ↦ hw i
theorem summatory_le_summatory {w₁ w₂ : ι → ℝ} (h : ∀ i, w₁ i ≤ w₂ i) (x : ℝ) :
    summatory N w₁ x ≤ summatory N w₂ x :=
  Finset.sum_le_sum fun i _ ↦ h i
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
section
namespace TauCeti
open Filter
open scoped nonZeroDivisors NumberField
open IsDedekindDomain
variable (K : Type*) [Field K] [NumberField K]
variable {K}
theorem one_le_absNorm_real_of_nonZeroDivisors (I : (Ideal (𝓞 K))⁰) :
    (1 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := by
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
theorem two_le_absNorm_asIdeal_real (v : HeightOneSpectrum (𝓞 K)) :
    (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
variable (K)
noncomputable abbrev primeSummatory {M : Type*} [AddCommMonoid M]
    (w : HeightOneSpectrum (𝓞 K) → M) (x : ℝ) : M :=
  summatory (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) w x
variable {K}
namespace MultiplicativeIdealWeight
variable (χ : MultiplicativeIdealWeight K)
end MultiplicativeIdealWeight
variable (K)
noncomputable def primeCount (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℝ :=
  primeSummatory K (S.indicator 1) x
variable {K}
variable {S T : Set (HeightOneSpectrum (𝓞 K))} {x : ℝ}
theorem primeCount_nonneg (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : 0 ≤ primeCount K S x :=
  summatory_nonneg _ (fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v) x
theorem primeCount_mono_set (hST : S ⊆ T) (x : ℝ) : primeCount K S x ≤ primeCount K T x :=
  summatory_le_summatory _
    (fun v ↦ Set.indicator_le_indicator_of_subset hST (fun _ ↦ zero_le_one) v) x
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
section
namespace TauCeti
open scoped nonZeroDivisors NumberField
variable (K : Type*) [Field K] [NumberField K]
noncomputable def dedekindZetaCoeff (n : ℕ) : ℕ :=
  Nat.card {I : _root_.Ideal (𝓞 K) // _root_.Ideal.absNorm I = n}
theorem dedekindZeta_eq_LSeries_dedekindZetaCoeff (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (fun n ↦ (dedekindZetaCoeff K n : ℂ)) s := by
  simp [NumberField.dedekindZeta, dedekindZetaCoeff]
private def normFiberSubtypeEquiv {n : ℕ} (hn : n ≠ 0) :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = n} where
  toFun I := ⟨I.1, I.2⟩
  invFun I :=
    ⟨⟨I.1, by
      rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
      exact fun hzero ↦ hn (I.2.symm.trans hzero)⟩, I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem card_normFiber_eq_dedekindZetaCoeff {n : ℕ} (hn : n ≠ 0) :
    (normFiber K n).card = dedekindZetaCoeff K n := by
  rw [← Nat.card_eq_finsetCard, dedekindZetaCoeff]
  exact Nat.card_congr <|
    (Equiv.subtypeEquivRight fun I ↦ mem_normFiber (K := K)).trans
      (normFiberSubtypeEquiv K hn)
@[simp]
theorem normCoeff_one_apply (n : ℕ) :
    normCoeff K (1 : IdealArithmeticFunction K) n =
      if n = 0 then 0 else dedekindZetaCoeff K n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, normCoeff_eq_sum_normFiber]
    simp [card_normFiber_eq_dedekindZetaCoeff K hn]
theorem dedekindZeta_eq_LSeries_normCoeff_one (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (normCoeff K (1 : IdealArithmeticFunction K)) s := by
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  apply LSeries_congr
  intro n hn
  rw [normCoeff_one_apply, if_neg hn]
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
  (Ideal.finite_setOfPred_absNorm_le₀ ⌊x⌋₊).subset fun _ hI ↦ Nat.le_floor hI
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
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
section
namespace TauCeti
open scoped nonZeroDivisors NumberField
namespace IdealArithmeticFunction
variable {K : Type*} [Field K] [NumberField K]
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
variable {K : Type*} [Field K] [NumberField K]
theorem absNorm_primeIdealPow (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    Ideal.absNorm (primeIdealPow P e : Ideal (𝓞 K)) = Ideal.absNorm P.asIdeal ^ e := by
  rw [coe_primeIdealPow, map_pow]
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti
namespace IdealArithmeticFunction
variable {K : Type*} [Field K] [NumberField K]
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
noncomputable def localArithmeticFactor [IsDedekindDomain (𝓞 K)] (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  ArithmeticFunction.ofPowerSeries (Ideal.absNorm P.asIdeal) (localPowerSeries f P)
theorem localArithmeticFactor_def [IsDedekindDomain (𝓞 K)] (f : IdealArithmeticFunction K)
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
theorem supportedPart_one (f : IdealArithmeticFunction K) (S : Set (HeightOneSpectrum (𝓞 K))) :
    supportedPart f S 1 = f 1 :=
  supportedPart_apply_of_isPrimeTo_compl (by simp [Ideal.one_eq_top])
theorem IsMultiplicative.supportedPart (hf : f.IsMultiplicative)
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    (IdealArithmeticFunction.supportedPart f S).IsMultiplicative := by
  refine ⟨by rw [supportedPart_one, hf.map_one], fun {I J} hIJ ↦ ?_⟩
  by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) Sᶜ
  · by_cases hJ : Ideal.IsPrimeTo (J : Ideal (𝓞 K)) Sᶜ
    · rw [supportedPart_apply_of_isPrimeTo_compl (A := I * J)
        (by rw [Submonoid.coe_mul]; exact Ideal.isPrimeTo_mul_iff.mpr ⟨hI, hJ⟩),
        supportedPart_apply_of_isPrimeTo_compl hI, supportedPart_apply_of_isPrimeTo_compl hJ,
        hf.map_mul_of_isRelPrime hIJ]
    · rw [supportedPart_apply_of_not_isPrimeTo_compl (A := I * J)
        (by rw [Submonoid.coe_mul, Ideal.isPrimeTo_mul_iff]; tauto),
        supportedPart_apply_of_not_isPrimeTo_compl hJ, mul_zero]
  · rw [supportedPart_apply_of_not_isPrimeTo_compl (A := I * J)
      (by rw [Submonoid.coe_mul, Ideal.isPrimeTo_mul_iff]; tauto),
      supportedPart_apply_of_not_isPrimeTo_compl hI, zero_mul]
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
  coe D := D.toIdealArithmeticFunction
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
theorem sum_absNorm_rpow_higherDegreePrimes_le_finrank_mul_tsum {s : ℝ} (hs : 1 / 2 < s)
    {F : Finset (HeightOneSpectrum (𝓞 K))} (hF : ∀ 𝔭 ∈ F, 𝔭 ∈ higherDegreePrimes K) :
    ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
      Module.finrank ℚ K * ∑' m : ℕ, (m : ℝ) ^ (-(2 * s)) := by
  have hsummable : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(2 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)

  have hterm : ∀ 𝔭 ∈ F, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
      ((rationalPrimeBelow 𝔭 : ℝ)) ^ (-(2 * s)) := by
    intro 𝔭 h𝔭
    set a : ℝ := (rationalPrimeBelow 𝔭 : ℝ) with ha
    have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast (prime_rationalPrimeBelow 𝔭).one_lt.le
    have hle : a ^ (2 : ℕ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
      rw [ha]
      exact_mod_cast rationalPrimeBelow_pow_le_absNorm (mem_higherDegreePrimes.mp (hF 𝔭 h𝔭))
    have hpow : a ^ (-(2 * s)) = (a ^ (2 : ℕ)) ^ (-s) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [hpow]
    exact Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith) 2) hle (by linarith)
  exact (Finset.sum_le_sum hterm).trans (sum_comp_rationalPrimeBelow_le_finrank_mul_tsum
    (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) hsummable F)
theorem summable_absNorm_rpow_higherDegreePrimes {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun 𝔭 : higherDegreePrimes K ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) := by
  classical
  refine summable_of_sum_le (c := Module.finrank ℚ K * ∑' m : ℕ, (m : ℝ) ^ (-(2 * s)))
    (fun 𝔭 ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun u ↦ ?_
  have := sum_absNorm_rpow_higherDegreePrimes_le_finrank_mul_tsum (K := K) hs
    (F := u.image Subtype.val) (fun 𝔭 h𝔭 ↦ by
      obtain ⟨𝔮, -, rfl⟩ := Finset.mem_image.mp h𝔭
      exact 𝔮.2)
  rwa [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h] at this
theorem sum_absNorm_rpow_le_finrank_mul_tsum {s : ℝ} (hs : 1 < s)
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤ Module.finrank ℚ K * ∑' m : ℕ, (m : ℝ) ^ (-s) :=
  (Finset.sum_le_sum fun 𝔭 _ ↦ by
        have hpN : rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
          simpa using rationalPrimeBelow_pow_le_absNorm (𝔭.asIdeal.inertiaDeg_pos ℤ)
        exact Real.rpow_le_rpow_of_nonpos (mod_cast (prime_rationalPrimeBelow 𝔭).pos)
          (mod_cast hpN) (by linarith)).trans
    (sum_comp_rationalPrimeBelow_le_finrank_mul_tsum
      (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (Real.summable_nat_rpow.mpr (by linarith)) F)
theorem tsum_absNorm_rpow_le_finrank_mul_tsum {s : ℝ} (hs : 1 < s) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
      Module.finrank ℚ K * ∑' m : ℕ, (m : ℝ) ^ (-s) :=
  Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (sum_absNorm_rpow_le_finrank_mul_tsum hs)
theorem tsum_absNorm_rpow_neg_two_le :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(2 : ℝ)) ≤
      2 * Module.finrank ℚ K :=
  ((tsum_absNorm_rpow_le_finrank_mul_tsum one_lt_two).trans <| mul_le_mul_of_nonneg_left
    (tsum_nat_rpow_neg_le_two le_rfl) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors NumberField
variable {K : Type*} [Field K] [NumberField K]
namespace TauCeti
@[simp]
theorem summable_absNorm_rpow_ideal_iff {s : ℝ} :
    (Summable fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)) ↔ 1 < s := by

  have key : (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s))
      = fun I ↦ ‖idealTerm K (1 : IdealArithmeticFunction K) (s : ℂ) I‖ :=
    funext fun I ↦ by simp [Real.rpow_neg]
  rw [key, summable_norm_iff, summable_idealTerm_one_iff, Complex.ofReal_re]
theorem summable_absNorm_rpow_primes_of_one_lt {s : ℝ} (hs : 1 < s) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) := by

  have hinj : Function.Injective fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 K))⁰) :=
    Function.Injective.of_comp (f := Subtype.val) HeightOneSpectrum.asIdeal_injective
  exact ((summable_absNorm_rpow_ideal_iff.mpr hs).comp_injective hinj).congr fun _ ↦ rfl
theorem summable_absNorm_rpow_subtype_of_one_lt (S : Set (HeightOneSpectrum (𝓞 K))) {s : ℝ}
    (hs : 1 < s) : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) :=
  (summable_absNorm_rpow_primes_of_one_lt hs).subtype (· ∈ S)
end TauCeti
namespace NumberField.Set
open TauCeti
@[simp]
theorem primeIdealZetaSum_univ (s : ℝ) :
    (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s =
      ∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def,
    tsum_univ fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
theorem primeIdealZetaSum_mono_set {S T : Set (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T) {s : ℝ}
    (hT : Summable fun 𝔭 : T ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s := by
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]

  exact (hT.comp_injective (Set.inclusion_injective hST)).tsum_le_tsum_of_inj (Set.inclusion hST)
    (Set.inclusion_injective hST) (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hT
theorem primeIdealZetaSum_mono_set_of_one_lt {S T : Set (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T)
    {s : ℝ} (hs : 1 < s) : S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s :=
  primeIdealZetaSum_mono_set hST (summable_absNorm_rpow_subtype_of_one_lt T hs)
theorem primeIdealZetaSum_pos {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Nonempty) {s : ℝ}
    (h : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) :
    0 < S.primeIdealZetaSum s := by
  obtain ⟨𝔭, h𝔭⟩ := hS
  rw [primeIdealZetaSum_def]
  exact h.tsum_pos (fun _ ↦ by positivity) ⟨𝔭, h𝔭⟩
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨_, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩)) _)
theorem primeIdealZetaSum_univ_pos {s : ℝ}
    (h : Summable fun 𝔭 : (Set.univ : Set (HeightOneSpectrum (𝓞 K))) ↦
      (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) :
    0 < (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s := by
  obtain ⟨𝔭, -⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
    (RingOfIntegers.not_isField K) (⊥ : Ideal (𝓞 K))).1 bot_ne_top
  exact primeIdealZetaSum_pos ⟨𝔭, Set.mem_univ 𝔭⟩ h
theorem primeIdealZetaSum_univ_pos_of_one_lt {s : ℝ} (hs : 1 < s) :
    0 < (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s :=
  primeIdealZetaSum_univ_pos (summable_absNorm_rpow_subtype_of_one_lt Set.univ hs)
end NumberField.Set
end

-- TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
section
namespace Real
theorem neg_log_one_sub_sub_nonneg {x : ℝ} (hx1 : x < 1) :
    0 ≤ -log (1 - x) - x := by
  linarith [log_le_sub_one_of_pos (sub_pos.mpr hx1)]
theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, norm_of_nonneg hx0]
  have hz : ‖(x : ℂ)‖ < 1 := by rw [hnx]; exact hx1

  have hcast : Complex.log (1 - (x : ℂ))⁻¹ - (x : ℂ) = ((-log (1 - x) - x : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      ← Complex.ofReal_log (inv_pos.mpr hpos).le]
    push_cast [log_inv]
    ring
  calc
    -log (1 - x) - x ≤ |(-log (1 - x) - x)| := le_abs_self _
    _ = ‖Complex.log (1 - (x : ℂ))⁻¹ - (x : ℂ)‖ := by
      rw [hcast, Complex.norm_real, norm_eq_abs]
    _ ≤ ‖(x : ℂ)‖ ^ 2 * (1 - ‖(x : ℂ)‖)⁻¹ / 2 :=
      Complex.norm_log_one_sub_inv_sub_self_le hz
    _ = x ^ 2 / (2 * (1 - x)) := by rw [hnx]; field_simp
theorem neg_log_one_sub_rpow_sub_nonneg {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    0 ≤ -log (1 - y ^ (-s)) - y ^ (-s) :=
  neg_log_one_sub_sub_nonneg (rpow_lt_one_of_one_lt_of_neg hy (by linarith))
theorem neg_log_one_sub_rpow_sub_le_div {y s : ℝ} (hy : 2 ≤ y) (hs : 0 < s) :
    -log (1 - y ^ (-s)) - y ^ (-s) ≤
      y ^ (-(2 * s)) / (2 * (1 - (2 : ℝ) ^ (-s))) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hxle : y ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
    rpow_le_rpow_of_nonpos two_pos hy (by linarith)
  have h2lt : (2 : ℝ) ^ (-s) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc
    -log (1 - y ^ (-s)) - y ^ (-s) ≤
        (y ^ (-s)) ^ 2 / (2 * (1 - y ^ (-s))) :=
      neg_log_one_sub_sub_le (rpow_nonneg hy0.le _) (hxle.trans_lt h2lt)
    _ ≤ (y ^ (-s)) ^ 2 / (2 * (1 - (2 : ℝ) ^ (-s))) := by
      gcongr
    _ = y ^ (-(2 * s)) / (2 * (1 - (2 : ℝ) ^ (-s))) := by
      rw [pow_two, ← rpow_add hy0, ← two_mul, mul_neg]
theorem neg_log_one_sub_rpow_sub_le {y s : ℝ} (hy : 2 ≤ y) (hs : 1 ≤ s) :
    -log (1 - y ^ (-s)) - y ^ (-s) ≤ y ^ (-(2 : ℝ)) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hxhalf : y ^ (-s) ≤ 1 / 2 := rpow_neg_le_half hy hs
  calc
    -log (1 - y ^ (-s)) - y ^ (-s) ≤ (y ^ (-s)) ^ 2 / (2 * (1 - y ^ (-s))) :=
      neg_log_one_sub_sub_le (rpow_nonneg hy0.le _) (by linarith)
    _ ≤ (y ^ (-s)) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
    _ = y ^ (-(2 * s)) := by rw [pow_two, ← rpow_add hy0, ← two_mul, mul_neg]
    _ ≤ y ^ (-(2 : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
theorem neg_log_one_sub_le_add_two_mul_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith

  have h := log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [log_inv, inv_eq_one_div, div_sub_one h1.ne'] at h
  refine h.trans ?_
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 - 2 * x)]
end Real
namespace Complex
end Complex
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
section
open IsDedekindDomain NumberField
namespace IsDedekindDomain.HeightOneSpectrum
variable {K : Type*} [Field K] [NumberField K]
theorem absNorm_rpow_neg_le_half (P : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 1 ≤ s) :
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 :=
  Real.rpow_neg_le_half (TauCeti.two_le_absNorm_asIdeal_real P) hs
end IsDedekindDomain.HeightOneSpectrum
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]
theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) := by
  refine ((summable_absNorm_rpow_primes_of_one_lt hs).mul_left 2).of_nonneg_of_le
    (fun P ↦ (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (by
      have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      linarith [Real.log_le_sub_one_of_pos hpos])) (fun P ↦ ?_)

  have hx0 : 0 ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by positivity
  have hx := P.absNorm_rpow_neg_le_half hs.le
  nlinarith [Real.neg_log_one_sub_le_add_two_mul_sq hx]
theorem dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    dedekindZeta K s = (Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))) : ℂ) := by
  have hsum : Summable
      (idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction (s : ℂ)) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact summable_idealTerm_one_iff.mpr (by simpa using hs)
  rw [dedekindZeta_eq_LSeries_normCoeff_one,
    ← MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    ← MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries _ hsum, Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun P ↦ ?_
  have hpos : 0 ≤ 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    linarith [P.absNorm_rpow_neg_le_half hs.le]
  rw [Complex.ofReal_neg, Complex.ofReal_log hpos, MultiplicativeIdealWeight.one_apply,
    if_neg P.ne_bot]
  push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [Complex.cpow_neg, one_div]
theorem dedekindZeta_re_eq_exp {s : ℝ} (hs : 1 < s) :
    (dedekindZeta K s).re = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))) := by
  rw [dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub hs, Complex.ofReal_re]
theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re = ∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) := by
  rw [dedekindZeta_re_eq_exp hs, Real.log_exp]
theorem dedekindZeta_re_pos {s : ℝ} (hs : 1 < s) : 0 < (dedekindZeta K s).re := by
  rw [dedekindZeta_re_eq_exp hs]
  exact Real.exp_pos _
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.ZetaSumPartition
section
namespace NumberField.Set
open IsDedekindDomain (HeightOneSpectrum)
open scoped symmDiff
open NumberField
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
theorem primeIdealZetaSum_union_le (S T : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    (S ∪ T).primeIdealZetaSum s ≤ S.primeIdealZetaSum s + T.primeIdealZetaSum s := by
  set f := fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)
  have hf : ∀ (A : Set (HeightOneSpectrum (𝓞 K))) 𝔭, 0 ≤ A.indicator f 𝔭 :=
    fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def, tsum_subtype (S ∪ T) f,
    tsum_subtype S f, tsum_subtype T f]
  by_cases h : Summable ((S ∪ T).indicator f)
  · have hS := h.of_nonneg_of_le (hf S)
      (Set.indicator_le_indicator_of_subset Set.subset_union_left fun _ ↦ by positivity)
    have hT := h.of_nonneg_of_le (hf T)
      (Set.indicator_le_indicator_of_subset Set.subset_union_right fun _ ↦ by positivity)
    rw [← hS.tsum_add hT]

    refine h.tsum_le_tsum (fun 𝔭 ↦ ?_) (hS.add hT)
    rw [← Set.indicator_union_add_inter_apply f S T 𝔭]
    exact le_add_of_nonneg_right (hf _ 𝔭)
  · rw [tsum_eq_zero_of_not_summable h]
    exact add_nonneg (tsum_nonneg (hf S)) (tsum_nonneg (hf T))
theorem primeIdealZetaSum_le_add_symmDiff {S T : Set (HeightOneSpectrum (𝓞 K))} {s : ℝ}
    (hT : Summable fun 𝔭 : T ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s + (S ∆ T).primeIdealZetaSum s := by
  by_cases hS : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)
  ·
    have hST : Summable fun 𝔭 : ↥(S ∪ T) ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) := by
      have hdiff : Summable fun 𝔭 : ↥(T \ S) ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) := by
        simpa only [Function.comp_def, Set.coe_inclusion] using
          hT.comp_injective (Set.inclusion_injective Set.sdiff_subset)
      have := hS.hasSum.add_disjoint (f := fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) Set.disjoint_sdiff_right hdiff.hasSum
      rw [Set.union_sdiff_self] at this
      exact this.summable
    calc S.primeIdealZetaSum s ≤ (S ∪ T).primeIdealZetaSum s :=
          primeIdealZetaSum_mono_set Set.subset_union_left hST
      _ = (T ∪ S ∆ T).primeIdealZetaSum s :=
          congrArg (primeIdealZetaSum · s) (show S ∪ T = T ∪ S ∆ T by ext; simp [Set.symmDiff_def]; tauto)
      _ ≤ _ := primeIdealZetaSum_union_le T (S ∆ T) s
  · rw [primeIdealZetaSum_def S, tsum_eq_zero_of_not_summable hS]
    exact add_nonneg (primeIdealZetaSum_nonneg T s) (primeIdealZetaSum_nonneg _ s)
end NumberField.Set
end

-- TauCeti.NumberTheory.NumberField.DirichletDensityBounds
section
open Filter IsDedekindDomain NumberField
open scoped Topology
namespace NumberField.Set
variable {K : Type*} [Field K] [NumberField K]
theorem hasDirichletDensity_iff {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    S.HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s /
        NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s)
        (𝓝[>] 1) (𝓝 δ) :=
  Iff.rfl
def IsLowerDirichletDensityBound
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
    δ - ε < S.primeIdealZetaSum s /
      NumberField.Set.primeIdealZetaSum
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s
def IsUpperDirichletDensityBound
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
    S.primeIdealZetaSum s /
      NumberField.Set.primeIdealZetaSum
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s < δ + ε
theorem isLowerDirichletDensityBound_iff
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    IsLowerDirichletDensityBound S δ ↔
      ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
        δ - ε < S.primeIdealZetaSum s /
          NumberField.Set.primeIdealZetaSum
            (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s :=
  Iff.rfl
theorem isUpperDirichletDensityBound_iff
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    IsUpperDirichletDensityBound S δ ↔
      ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
        S.primeIdealZetaSum s /
          NumberField.Set.primeIdealZetaSum
            (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s < δ + ε :=
  Iff.rfl
theorem HasDirichletDensity.isLowerDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : S.HasDirichletDensity δ) :
    IsLowerDirichletDensityBound S δ := fun _ hε ↦
  (tendsto_order.1 (hasDirichletDensity_iff.1 h)).1 _ (sub_lt_self δ hε)
theorem HasDirichletDensity.isUpperDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : S.HasDirichletDensity δ) :
    IsUpperDirichletDensityBound S δ := fun _ hε ↦
  (tendsto_order.1 (hasDirichletDensity_iff.1 h)).2 _ (lt_add_of_pos_right δ hε)
theorem hasDirichletDensity_of_upperBound_of_lowerBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hupper : IsUpperDirichletDensityBound S δ)
    (hlower : IsLowerDirichletDensityBound S δ) :
    S.HasDirichletDensity δ :=
  hasDirichletDensity_iff.2 <| tendsto_order.2
    ⟨fun a ha ↦ (hlower _ (sub_pos.2 ha)).mono fun _ hs ↦ by linarith,
      fun b hb ↦ (hupper _ (sub_pos.2 hb)).mono fun _ hs ↦ by linarith⟩
end NumberField.Set
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
section
namespace NumberField.Set
open Filter IsDedekindDomain NumberField TauCeti
open scoped NumberField Topology
variable {K : Type*} [Field K] [NumberField K]
variable {S T U : Set (HeightOneSpectrum (𝓞 K))} {δ ε : ℝ}
@[simp]
theorem hasDirichletDensity_univ :
    HasDirichletDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) 1 := by
  refine hasDirichletDensity_iff.2 <| tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact (div_self (primeIdealZetaSum_univ_pos_of_one_lt hs).ne').symm
theorem IsLowerDirichletDensityBound.mono_set (hST : S ⊆ T)
    (hS : IsLowerDirichletDensityBound S δ) : IsLowerDirichletDensityBound T δ := by
  refine isLowerDirichletDensityBound_iff.2 fun η hη ↦ ?_
  filter_upwards [isLowerDirichletDensityBound_iff.1 hS η hη,
    self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  exact hs.trans_le <| div_le_div_of_nonneg_right (primeIdealZetaSum_mono_set_of_one_lt hST hs1)
    (primeIdealZetaSum_nonneg _ s)
theorem IsUpperDirichletDensityBound.mono_set (hST : S ⊆ T)
    (hT : IsUpperDirichletDensityBound T δ) : IsUpperDirichletDensityBound S δ := by
  refine isUpperDirichletDensityBound_iff.2 fun η hη ↦ ?_
  filter_upwards [isUpperDirichletDensityBound_iff.1 hT η hη,
    self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  exact (div_le_div_of_nonneg_right (primeIdealZetaSum_mono_set_of_one_lt hST hs1)
    (primeIdealZetaSum_nonneg _ s)).trans_lt hs
theorem hasDirichletDensity_of_subset_of_subset (hST : S ⊆ T) (hTU : T ⊆ U)
    (hS : HasDirichletDensity S δ) (hU : HasDirichletDensity U δ) :
    HasDirichletDensity T δ :=
  hasDirichletDensity_of_upperBound_of_lowerBound
    (hU.isUpperDirichletDensityBound.mono_set hTU)
    (hS.isLowerDirichletDensityBound.mono_set hST)
end NumberField.Set
end

-- TauCeti.Topology.Algebra.Order.Field
section
namespace TauCeti
open Filter Topology
theorem tendsto_div_nhds_one_of_le_add_const_of_sub_const_le {𝕜 α : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    {l : Filter α} {g f : α → 𝕜}
    (hg : Tendsto g l atTop) (h_le : ∃ C : 𝕜, ∀ᶠ s in l, f s ≤ g s + C)
    (h_lower : ∃ C : 𝕜, ∀ᶠ s in l, g s - C ≤ f s) : Tendsto (fun s ↦ f s / g s) l (𝓝 1) := by
  obtain ⟨C₁, hle⟩ := h_le
  obtain ⟨C₂, hlower⟩ := h_lower

  have h0 : Tendsto (fun s ↦ (f s - g s) / g s) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C₂) (B := C₁)
      (hlower.mono fun s h ↦ by linarith) (hle.mono fun s h ↦ by linarith) hg
  exact (add_zero (1 : 𝕜) ▸ h0.const_add 1).congr' <|
    (hg.eventually_gt_atTop 0).mono fun s h ↦ by grind
section InvPow
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] {a : 𝕜}
theorem tendsto_inv_pow_sub_nhdsGT {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x ↦ ((x - a) ^ k)⁻¹) (𝓝[>] a) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (Continuous.tendsto' (f := fun x : 𝕜 ↦ (x - a) ^ k) (by fun_prop) a 0
      (by simp [zero_pow hk])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.2 hx) k
end InvPow
end TauCeti
end

-- TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
section
namespace Real
open Filter Topology
theorem tendsto_log_one_div_sub_atTop (a : ℝ) :
    Tendsto (fun s : ℝ ↦ log (1 / (s - a))) (𝓝[>] a) atTop := by
  simpa only [one_div, pow_one, Function.comp_def] using
    tendsto_log_atTop.comp (TauCeti.tendsto_inv_pow_sub_nhdsGT (a := a) one_ne_zero)
end Real
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
section
open Filter IsDedekindDomain NumberField
open scoped NumberField Topology
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]
theorem summable_neg_log_one_sub_sub_absNorm_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) := by
  have hs0 : 0 < s := by linarith
  have hs2 : 1 < 2 * s := by linarith
  have hsum := (summable_absNorm_rpow_primes_of_one_lt (K := K) hs2).mul_left
    ((2 * (1 - (2 : ℝ) ^ (-s)))⁻¹)
  refine hsum.of_nonneg_of_le
    (fun 𝔭 ↦ Real.neg_log_one_sub_rpow_sub_nonneg
      (one_lt_two.trans_le (two_le_absNorm_asIdeal_real 𝔭)) hs0) ?_
  intro 𝔭
  simpa only [div_eq_mul_inv, mul_comm] using
    Real.neg_log_one_sub_rpow_sub_le_div (two_le_absNorm_asIdeal_real 𝔭) hs0
theorem tsum_neg_log_one_sub_sub_absNorm_rpow_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
  exact tsum_nonneg fun 𝔭 ↦ Real.neg_log_one_sub_rpow_sub_nonneg
      (one_lt_two.trans_le (two_le_absNorm_asIdeal_real 𝔭)) hs
theorem tsum_neg_log_one_sub_sub_absNorm_rpow_le {s : ℝ} (hs : 1 ≤ s) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ≤ 2 * Module.finrank ℚ K :=
  ((summable_neg_log_one_sub_sub_absNorm_rpow (K := K)
      ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hs)).tsum_le_tsum
    (fun 𝔭 ↦ Real.neg_log_one_sub_rpow_sub_le (two_le_absNorm_asIdeal_real 𝔭) hs)
    (summable_absNorm_rpow_primes_of_one_lt one_lt_two)).trans tsum_absNorm_rpow_neg_two_le
theorem abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le {s : ℝ} (hs : 1 < s) :
    |(∑' 𝔭 : HeightOneSpectrum (𝓞 K), -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))) -
      NumberField.Set.primeIdealZetaSum
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s| ≤ 2 * Module.finrank ℚ K := by
  have hsumP := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) hs
  have hsumL : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
    simpa using (TauCeti.summable_neg_log_one_sub_sub_absNorm_rpow (K := K)
      ((by norm_num : (1 / 2 : ℝ) < 1).trans hs)).add hsumP

  rw [NumberField.Set.primeIdealZetaSum_def, tsum_univ fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s), ← hsumL.tsum_sub hsumP,
    abs_of_nonneg (TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_nonneg (by linarith))]
  exact TauCeti.tsum_neg_log_one_sub_sub_absNorm_rpow_le hs.le
end TauCeti
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
section
open Filter Asymptotics IsDedekindDomain NumberField
open scoped Topology
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]
theorem primeIdealZetaSum_univ_le_log_dedekindZeta_re {s : ℝ} (hs : 1 < s) :
    (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤
      Real.log (dedekindZeta K s).re := by
  rw [log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs, Set.primeIdealZetaSum_univ]
  exact (summable_absNorm_rpow_primes_of_one_lt hs).tsum_le_tsum
    (fun P ↦ by
      have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      linarith [Real.log_le_sub_one_of_pos hpos])
    (summable_neg_log_one_sub_absNorm_rpow hs)
theorem log_dedekindZeta_re_le_primeIdealZetaSum_univ_add {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re ≤
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s +
        2 * Module.finrank ℚ K := by
  rw [log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs]
  have h := (abs_le.mp
    (abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le (K := K) hs)).2
  linarith
theorem tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one :
    Tendsto (fun s : ℝ ↦ Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) := by
  have hre : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine (Complex.ofReal_re (dedekindZeta_residue K) ▸ h).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
  refine (hre.log (dedekindZeta_residue_ne_zero K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  rw [Real.log_mul hs'.ne' (dedekindZeta_re_pos hs).ne', one_div, Real.log_inv]
  ring
private theorem exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      |(Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  refine ⟨|Real.log (dedekindZeta_residue K)| + 1 +
    2 * Module.finrank ℚ K, ?_⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))| ≤
        |Real.log (dedekindZeta_residue K)| + 1 := by
    refine (tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one (K := K)).abs.eventually
      (ge_mem_nhds ?_)
    linarith
  filter_upwards [hnear, self_mem_nhdsWithin] with s hnear hs
  have h1 := primeIdealZetaSum_univ_le_log_dedekindZeta_re (K := K) hs
  have h2 := log_dedekindZeta_re_le_primeIdealZetaSum_univ_add (K := K) hs
  have h3 : (0 : ℝ) ≤ 2 * Module.finrank ℚ K := by positivity
  rw [abs_le] at hnear ⊢
  constructor <;> linarith [hnear.1, hnear.2]
theorem tendsto_primeIdealZetaSum_univ_atTop :
    Tendsto (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)
      (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  refine tendsto_atTop_mono' _ (hC.mono fun s hs ↦ ?_)
    (tendsto_atTop_add_const_right _ (-C) (Real.tendsto_log_one_div_sub_atTop 1))
  linarith [(abs_le.mp hs).1]
theorem tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one :
    Tendsto (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s /
      Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  exact tendsto_div_nhds_one_of_le_add_const_of_sub_const_le
    (Real.tendsto_log_one_div_sub_atTop 1)
    ⟨C, hC.mono fun s hs ↦ by linarith [(abs_le.mp hs).2]⟩
    ⟨C, hC.mono fun s hs ↦ by linarith [(abs_le.mp hs).1]⟩
end TauCeti
namespace NumberField.Set
open TauCeti
variable {K : Type*} [Field K] [NumberField K]
theorem hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    S.HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 δ) := by
  have hratio := tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one (K := K)
  have hP : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      0 < (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s :=
    tendsto_primeIdealZetaSum_univ_atTop.eventually_gt_atTop 0
  have hL : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (s - 1)) :=
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0
  rw [HasDirichletDensity]
  constructor
  · intro h
    refine (mul_one δ ▸ h.mul hratio).congr' ?_
    filter_upwards [hP] with s hs
    rw [div_mul_div_cancel₀ hs.ne']
  · intro h
    refine (div_one δ ▸ h.div hratio one_ne_zero).congr' ?_
    filter_upwards [hL] with s hs
    rw [Pi.div_apply, div_div_div_cancel_right₀ hs.ne']
end NumberField.Set
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
section
namespace NumberField.Set
open Filter IsDedekindDomain NumberField TauCeti
open scoped NumberField symmDiff Topology
variable {K : Type*} [Field K] [NumberField K]
variable {S T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
theorem hasDirichletDensity_zero_of_eventually_le {C : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), S.primeIdealZetaSum s ≤ C) : S.HasDirichletDensity 0 := by
  have hP := tendsto_primeIdealZetaSum_univ_atTop (K := K)
  refine hasDirichletDensity_iff.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := C)).div_atTop hP) ?_ ?_
  · filter_upwards with s
    exact div_nonneg (S.primeIdealZetaSum_nonneg s) (Set.univ.primeIdealZetaSum_nonneg s)
  · filter_upwards [h, hP.eventually_gt_atTop 0] with s hs hpos
    exact div_le_div_of_nonneg_right hs hpos.le
theorem hasDirichletDensity_zero_of_summable
    (h : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)) :
    S.HasDirichletDensity 0 := by
  refine hasDirichletDensity_zero_of_eventually_le (C := S.primeIdealZetaSum 1) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hle : ∀ 𝔭 : S, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) ≤
      (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) := fun 𝔭 ↦
    Real.rpow_le_rpow_of_exponent_le (one_le_absNorm_real_of_nonZeroDivisors
      ⟨𝔭.1.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.1.ne_bot⟩) (by linarith)
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  exact (h.of_nonneg_of_le (fun _ ↦ by positivity) hle).tsum_le_tsum hle h
theorem hasDirichletDensity_of_finite (hS : S.Finite) : S.HasDirichletDensity 0 := by
  refine hasDirichletDensity_zero_of_eventually_le (C := S.ncard) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact primeIdealZetaSum_le_card_of_finite hS (by linarith)
theorem HasDirichletDensity.zero_of_subset (hT : T.HasDirichletDensity 0) (hST : S ⊆ T) :
    S.HasDirichletDensity 0 :=
  hasDirichletDensity_of_subset_of_subset (Set.empty_subset S) hST hasDirichletDensity_empty hT
theorem HasDirichletDensity.of_symmDiff (hT : T.HasDirichletDensity δ)
    (h : (S ∆ T).HasDirichletDensity 0) : S.HasDirichletDensity δ := by
  have hT' := hasDirichletDensity_iff.1 hT
  have h' := hasDirichletDensity_iff.1 h
  have hlo : Tendsto (fun s ↦ (T.primeIdealZetaSum s - (S ∆ T).primeIdealZetaSum s) /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ) := by
    simpa only [sub_div, sub_zero] using hT'.sub h'
  have hhi : Tendsto (fun s ↦ (T.primeIdealZetaSum s + (S ∆ T).primeIdealZetaSum s) /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ) := by
    simpa only [add_div, add_zero] using hT'.add h'
  refine hasDirichletDensity_iff.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)

    have := primeIdealZetaSum_le_add_symmDiff (S := T) (T := S)
      (summable_absNorm_rpow_subtype_of_one_lt S hs)
    rw [symmDiff_comm] at this
    exact div_le_div_of_nonneg_right (by linarith) (Set.univ.primeIdealZetaSum_nonneg s)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact div_le_div_of_nonneg_right (primeIdealZetaSum_le_add_symmDiff
      (summable_absNorm_rpow_subtype_of_one_lt T hs)) (Set.univ.primeIdealZetaSum_nonneg s)
theorem hasDirichletDensity_iff_of_symmDiff (h : (S ∆ T).HasDirichletDensity 0) :
    S.HasDirichletDensity δ ↔ T.HasDirichletDensity δ :=
  ⟨fun hS ↦ hS.of_symmDiff (symmDiff_comm S T ▸ h), fun hT ↦ hT.of_symmDiff h⟩
end NumberField.Set
open IsDedekindDomain NumberField NumberField.Set
namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]
theorem hasDirichletDensity_higherDegreePrimes : (higherDegreePrimes K).HasDirichletDensity 0 :=
  hasDirichletDensity_zero_of_summable (summable_absNorm_rpow_higherDegreePrimes (by norm_num))
end TauCeti
end

-- TauCeti.Data.Set.Restrict
section
namespace Set
variable {α β : Type*} (t : Set β) {f : α → β}
variable (f) in
theorem natCard_fiber_sdiff_preimage {T : Set α} {Z : Set β} {y : β} (hy : y ∉ Z) :
    Nat.card {x // f x = y ∧ x ∈ T \ f ⁻¹' Z} = Nat.card {x // f x = y ∧ x ∈ T} :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun x ↦ by grind
end Set
end

-- TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
section
open Filter IsDedekindDomain NumberField
open scoped symmDiff Topology
namespace NumberField.Set
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  {T : Set (HeightOneSpectrum (𝓞 E))} {S : Set (HeightOneSpectrum (𝓞 K))}
  {π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K)} {c : ℕ}
theorem primeIdealZetaSum_eq_mul_of_card_fiber (hmaps : Set.MapsTo π T S)
    (hnorm : ∀ 𝔓 ∈ T, Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm (π 𝔓).asIdeal)
    (hfiber : ∀ 𝔭 ∈ S, Nat.card {𝔓 // π 𝔓 = 𝔭 ∧ 𝔓 ∈ T} = c) (s : ℝ) :
    T.primeIdealZetaSum s = c * S.primeIdealZetaSum s := by
  classical
  let f : T → S := hmaps.restrict π T S
  let g : S → ℝ := fun 𝔭 ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)

  have hcard (𝔭 : S) : Nat.card {t : T // f t = 𝔭} = c := by
    rw [← hfiber 𝔭 𝔭.2]
    refine Nat.card_congr
      { toFun := fun t ↦
          ⟨t.1.1, (hmaps.val_restrict_apply t.1).symm.trans (congrArg Subtype.val t.2), t.1.2⟩
        invFun := fun 𝔓 ↦
          ⟨⟨𝔓.1, 𝔓.2.2⟩, Subtype.ext ((hmaps.val_restrict_apply _).trans 𝔓.2.1)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

  have hfin (𝔭 : S) : Finite {t : T // f t = 𝔭} := by
    refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
      (R := 𝓞 E) (Ideal.absNorm 𝔭.1.asIdeal)).to_subtype.of_injective
      (fun t ↦ ⟨t.1.1, ?_⟩) fun t t' h ↦ ?_
    · rw [Set.mem_ofPred_eq, hnorm t.1.1 t.1.2]
      exact (congrArg (fun q : S ↦ Ideal.absNorm q.1.asIdeal) t.2).le
    · simpa only [Subtype.mk.injEq, Subtype.ext_iff] using h
  have hinner (𝔭 : S) : ∑' _ : {t : T // f t = 𝔭}, g 𝔭 = c * g 𝔭 := by
    have := Fintype.ofFinite {t : T // f t = 𝔭}
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hcard,
      nsmul_eq_mul]

  have hT : T.primeIdealZetaSum s = ∑' x : Σ 𝔭 : S, {t : T // f t = 𝔭}, g x.1 := by
    rw [primeIdealZetaSum_def, ← (Equiv.sigmaFiberEquiv f).tsum_eq]
    refine tsum_congr fun ⟨𝔭, t, ht⟩ ↦ ?_
    subst ht
    simp only [Equiv.sigmaFiberEquiv_apply, hnorm t.1 t.2, g, f, hmaps.val_restrict_apply]

  rw [hT, primeIdealZetaSum_def]
  rcases eq_or_ne c 0 with rfl | _
  ·
    have : IsEmpty (Σ 𝔭 : S, {t : T // f t = 𝔭}) :=
      ⟨fun ⟨𝔭, t⟩ ↦ by
        have := hfin 𝔭
        have := Nonempty.intro t
        exact (Nat.card_pos (α := {t : T // f t = 𝔭})).ne' (hcard 𝔭)⟩
    rw [tsum_empty, Nat.cast_zero, zero_mul]
  by_cases hsum : Summable fun x : Σ 𝔭 : S, {t : T // f t = 𝔭} ↦ g x.1
  · rw [hsum.tsum_sigma, tsum_congr hinner, tsum_mul_left]
  ·
    have hg : ¬Summable g := fun hg ↦ hsum <|
      (summable_sigma_of_nonneg fun _ ↦ by positivity).mpr
        ⟨fun _ ↦ .of_finite, by simpa only [hinner] using hg.mul_left (c : ℝ)⟩
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hg, mul_zero]
theorem hasDirichletDensity_iff_of_card_fiber (hmaps : Set.MapsTo π T S)
    (hnorm : ∀ 𝔓 ∈ T, Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm (π 𝔓).asIdeal) (hc : c ≠ 0)
    (hfiber : ∀ 𝔭 ∈ S, Nat.card {𝔓 // π 𝔓 = 𝔭 ∧ 𝔓 ∈ T} = c) {δ : ℝ} :
    T.HasDirichletDensity δ ↔ S.HasDirichletDensity (δ / c) := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc

  simp_rw [hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one,
    primeIdealZetaSum_eq_mul_of_card_fiber hmaps hnorm hfiber, mul_div_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [div_eq_inv_mul, hc'] using h.const_mul (c : ℝ)⁻¹
  · simpa [mul_div_cancel₀ δ hc'] using h.const_mul (c : ℝ)
theorem primeIdealZetaSum_le_mul_of_encard_fiber_le (hmaps : Set.MapsTo π T S)
    (hnorm : ∀ 𝔓 ∈ T, Ideal.absNorm (π 𝔓).asIdeal ≤ Ideal.absNorm 𝔓.asIdeal) {m : ℕ}
    (hfiber : ∀ 𝔭 ∈ S, (T ∩ π ⁻¹' {𝔭}).encard ≤ m) {s : ℝ} (hs : 0 ≤ s)
    (hS : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) :
    T.primeIdealZetaSum s ≤ m * S.primeIdealZetaSum s := by
  classical
  let f : T → S := hmaps.restrict π T S
  let g : S → ℝ := fun 𝔭 ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)

  have hcard (F : Finset T) (𝔭 : S) : (F.filter (f · = 𝔭)).card ≤ m := by
    have hsub : (((F.filter (f · = 𝔭)).map (Function.Embedding.subtype _) : Finset _) :
        Set (HeightOneSpectrum (𝓞 E))) ⊆ T ∩ π ⁻¹' {𝔭.1} := by
      simp only [Finset.coe_map, Function.Embedding.subtype_apply, Set.image_subset_iff]
      rintro 𝔓 h𝔓
      rw [Finset.mem_coe, Finset.mem_filter] at h𝔓
      exact ⟨𝔓.2, by simp [← h𝔓.2, f]⟩
    have := (Set.encard_le_encard hsub).trans (hfiber 𝔭 𝔭.2)
    rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, Nat.cast_le] at this
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
  calc ∑ 𝔓 ∈ F, (Ideal.absNorm 𝔓.1.asIdeal : ℝ) ^ (-s)
      ≤ ∑ 𝔓 ∈ F, g (f 𝔓) := Finset.sum_le_sum fun 𝔓 _ ↦ by
        have hpos : (0 : ℝ) < Ideal.absNorm (π 𝔓.1).asIdeal :=
          zero_lt_one.trans_le (TauCeti.one_le_absNorm_real_of_nonZeroDivisors
            ⟨_, mem_nonZeroDivisors_of_ne_zero (π 𝔓.1).ne_bot⟩)
        exact Real.rpow_le_rpow_of_nonpos hpos (by exact_mod_cast hnorm 𝔓.1 𝔓.2)
          (neg_nonpos.mpr hs)
    _ = ∑ 𝔭 ∈ F.image f, (F.filter (f · = 𝔭)).card * g 𝔭 := by
        simp only [Finset.sum_comp, nsmul_eq_mul]
    _ ≤ ∑ 𝔭 ∈ F.image f, m * g 𝔭 :=
        Finset.sum_le_sum fun 𝔭 _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard F 𝔭) (by positivity)
    _ ≤ m * ∑' 𝔭, g 𝔭 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ fun _ _ ↦ by positivity)
          (by positivity)
theorem HasDirichletDensity.zero_of_encard_fiber_le (hS : S.HasDirichletDensity 0)
    (hmaps : Set.MapsTo π T S)
    (hnorm : ∀ 𝔓 ∈ T, Ideal.absNorm (π 𝔓).asIdeal ≤ Ideal.absNorm 𝔓.asIdeal) {m : ℕ}
    (hfiber : ∀ 𝔭 ∈ S, (T ∩ π ⁻¹' {𝔭}).encard ≤ m) : T.HasDirichletDensity 0 := by

  rw [hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one] at hS ⊢
  have hL : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (s - 1)) :=
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mul_zero (m : ℝ) ▸ hS.const_mul (m : ℝ)) ?_ ?_
  · filter_upwards [hL] with s hs
    exact div_nonneg (T.primeIdealZetaSum_nonneg s) hs.le
  · filter_upwards [hL, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (primeIdealZetaSum_le_mul_of_encard_fiber_le hmaps hnorm
      hfiber (by linarith) (TauCeti.summable_absNorm_rpow_subtype_of_one_lt S hs1)) hs.le
theorem hasDirichletDensity_iff_of_card_fiber_of_negligible {Z : Set (HeightOneSpectrum (𝓞 K))}
    (hZ : Z.HasDirichletDensity 0) (hmaps : Set.MapsTo π (T \ π ⁻¹' Z) (S \ Z))
    (hnorm : ∀ 𝔓 ∈ T \ π ⁻¹' Z, Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm (π 𝔓).asIdeal)
    (hnorm_le : ∀ 𝔓 ∈ T ∩ π ⁻¹' Z, Ideal.absNorm (π 𝔓).asIdeal ≤ Ideal.absNorm 𝔓.asIdeal)
    (hc : c ≠ 0)
    (hfiber : ∀ 𝔭 ∈ S \ Z, Nat.card {𝔓 // π 𝔓 = 𝔭 ∧ 𝔓 ∈ T} = c) {m : ℕ}
    (hbound : ∀ 𝔭 ∈ Z, (T ∩ π ⁻¹' {𝔭}).encard ≤ m) {δ : ℝ} :
    T.HasDirichletDensity δ ↔ S.HasDirichletDensity (δ / c) := by

  have hcore := hasDirichletDensity_iff_of_card_fiber hmaps hnorm hc
    (fun 𝔭 h𝔭 ↦ (Set.natCard_fiber_sdiff_preimage π h𝔭.2).trans (hfiber 𝔭 h𝔭)) (δ := δ)

  have hTZ : (T \ π ⁻¹' Z) ∆ T = T ∩ π ⁻¹' Z := by
    ext 𝔓
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  have hT : ((T \ π ⁻¹' Z) ∆ T).HasDirichletDensity 0 := by
    rw [hTZ]
    refine hZ.zero_of_encard_fiber_le (m := m) (fun _ h𝔓 ↦ h𝔓.2) hnorm_le fun 𝔭 h𝔭 ↦ ?_
    exact (Set.encard_le_encard (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans
      (hbound 𝔭 h𝔭)
  have hS : ((S \ Z) ∆ S).HasDirichletDensity 0 :=
    hZ.zero_of_subset fun 𝔭 h𝔭 ↦ by
      simp only [Set.mem_symmDiff, Set.mem_sdiff] at h𝔭
      tauto
  rw [← hasDirichletDensity_iff_of_symmDiff hT, hcore, hasDirichletDensity_iff_of_symmDiff hS]
private theorem symmDiff_setOf_inertiaDeg_eq_one_subset [Algebra K E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    {𝔓 | 𝔓 ∈ T ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1} ∆ T ⊆ TauCeti.higherDegreePrimes E := by
  intro 𝔓 h𝔓
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq] at h𝔓
  have hpos := Ideal.inertiaDeg_pos 𝔓.asIdeal (𝓞 K)
  have hne : 𝔓.asIdeal.inertiaDeg (𝓞 K) ≠ 1 := by tauto
  exact TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := K) (by omega)
theorem hasDirichletDensity_contraction [Algebra K E] {Z : Set (HeightOneSpectrum (𝓞 K))}
    (hZ : Z.HasDirichletDensity 0)
    (hmaps : ∀ 𝔓 ∈ T, 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 → 𝔓.under (𝓞 K) ∉ Z →
      𝔓.under (𝓞 K) ∈ S) (hc : c ≠ 0)
    (hfiber : ∀ 𝔭 ∈ S \ Z, Nat.card {𝔓 // 𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓 ∈ T ∧
      𝔓.asIdeal.inertiaDeg (𝓞 K) = 1} = c) {δ : ℝ} :
    T.HasDirichletDensity δ ↔ S.HasDirichletDensity (δ / c) := by
  rw [← hasDirichletDensity_iff_of_symmDiff
    (TauCeti.hasDirichletDensity_higherDegreePrimes.zero_of_subset
      (symmDiff_setOf_inertiaDeg_eq_one_subset (K := K) T))]
  exact hasDirichletDensity_iff_of_card_fiber_of_negligible
    (T := {𝔓 | 𝔓 ∈ T ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1}) hZ
    (fun 𝔓 h𝔓 ↦ ⟨hmaps 𝔓 h𝔓.1.1 h𝔓.1.2 h𝔓.2, h𝔓.2⟩)
    (fun 𝔓 h𝔓 ↦ HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one h𝔓.1.2)
    (fun 𝔓 h𝔓 ↦ (HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one h𝔓.1.2).ge)
    hc hfiber (m := Module.finrank K E) fun 𝔭 _ ↦
      (Set.encard_le_encard Set.inter_subset_right).trans
        (𝔭.encard_setOf_under_eq_le_finrank (E := E))
end NumberField.Set
end


section
namespace ManinKP.ZywinaSelmer
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
def IsLocSq (p : HeightOneSpectrum (𝓞 K)) (x : K) : Prop :=
  IsSquare (algebraMap K (p.adicCompletion K) x)

def MultiquadraticFrobenius : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (u : Fin m → K) (ε : Fin m → ZMod 2),
    (∀ i, u i ≠ 0) →
    (∀ s : Finset (Fin m), IsSquare (∏ i ∈ s, u i) → ∑ i ∈ s, ε i = 0) →
    ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ p : HeightOneSpectrum (𝓞 K), p ∉ T ∧ ∀ i, (IsLocSq p (u i) ↔ ε i = 0)

end ManinKP.ZywinaSelmer
end

-- TauHilbertLocal
section
namespace ManinKP.TauHilbert

open Filter Topology

section Newton

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

noncomputable def newtonSqrt (t : L) : ℕ → L
  | 0 => 1
  | n + 1 => (newtonSqrt t n + t / newtonSqrt t n) / 2

lemma newtonSqrt_invariant (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    (n : ℕ) : Valued.v (newtonSqrt t n) = 1 ∧
      Valued.v (newtonSqrt t n ^ 2 - t) ≤ Valued.v (t - 1) ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [newtonSqrt], ?_⟩
    simp only [newtonSqrt, one_pow, zero_add, pow_one]
    rw [← Valuation.map_neg, neg_sub]
  | succ n ih =>
    obtain ⟨hy, he⟩ := ih
    set y := newtonSqrt t n with hy_def
    have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    have h20 : (2 : L) ≠ 0 := by intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have hc1 : Valued.v (t - 1) ^ (n + 1) ≤ Valued.v (t - 1) := by
      calc Valued.v (t - 1) ^ (n + 1) ≤ Valued.v (t - 1) ^ 1 :=
            pow_le_pow_right_of_le_one' ht.le (by omega)
        _ = _ := pow_one _
    have hes : Valued.v (y ^ 2 - t) < 1 := lt_of_le_of_lt (he.trans hc1) ht
    have hstep : newtonSqrt t (n + 1) - y = -(y ^ 2 - t) / (2 * y) := by
      simp only [newtonSqrt, ← hy_def]; field_simp; ring
    have hstepv : Valued.v (newtonSqrt t (n + 1) - y) = Valued.v (y ^ 2 - t) := by
      rw [hstep, map_div₀, Valuation.map_neg, map_mul, h2, hy, mul_one, div_one]
    refine ⟨?_, ?_⟩
    · have : newtonSqrt t (n + 1) = y + (newtonSqrt t (n + 1) - y) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left, hy]
      rw [hstepv, hy]; exact hes
    · have hid : newtonSqrt t (n + 1) ^ 2 - t = (y ^ 2 - t) ^ 2 / (2 * y) ^ 2 := by
        simp only [newtonSqrt, ← hy_def]; field_simp; ring
      rw [hid, map_div₀, map_pow, map_pow, map_mul, h2, hy, one_mul, one_pow, div_one,
        pow_succ _ (n + 1), sq]
      exact mul_le_mul' he (he.trans hc1)

lemma newtonSqrt_step (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) (n : ℕ) :
    Valued.v (newtonSqrt t (n + 1) - newtonSqrt t n) ≤ Valued.v (t - 1) ^ (n + 1) := by
  obtain ⟨hy, he⟩ := newtonSqrt_invariant h2 ht n
  have hy0 : newtonSqrt t n ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have h20 : (2 : L) ≠ 0 := by intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
  have hstep : newtonSqrt t (n + 1) - newtonSqrt t n =
      -(newtonSqrt t n ^ 2 - t) / (2 * newtonSqrt t n) := by
    simp only [newtonSqrt]; field_simp; ring
  rw [hstep, map_div₀, Valuation.map_neg, map_mul, h2, hy, mul_one, div_one]
  exact he

lemma newtonSqrt_telescope (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    (N k : ℕ) : Valued.v (newtonSqrt t (N + k) - newtonSqrt t N) ≤ Valued.v (t - 1) ^ (N + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : Valued.v (t - 1) ^ (N + k + 1) ≤ Valued.v (t - 1) ^ (N + 1) :=
      pow_le_pow_right_of_le_one' ht.le (by omega)
    have : newtonSqrt t (N + (k + 1)) - newtonSqrt t N =
        (newtonSqrt t (N + k + 1) - newtonSqrt t (N + k)) +
          (newtonSqrt t (N + k) - newtonSqrt t N) := by
      rw [← add_assoc]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((newtonSqrt_step h2 ht (N + k)).trans hmono) ih)

lemma newtonSqrt_close (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    Valued.v (newtonSqrt t n - newtonSqrt t m) ≤ Valued.v (t - 1) ^ (N + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : newtonSqrt t (N + b) - newtonSqrt t (N + a) =
      (newtonSqrt t (N + b) - newtonSqrt t N) - (newtonSqrt t (N + a) - newtonSqrt t N) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (newtonSqrt_telescope h2 ht N b) (newtonSqrt_telescope h2 ht N a))

lemma restrict_lt_of_le {a b : L} (hab : Valued.v a ≤ Valued.v b)
    {γ : hv.v.ValueGroup₀ˣ} (hb : hv.v.restrict b < γ.1) :
    hv.v.restrict a < γ.1 := by
  exact lt_of_le_of_lt (hv.v.restrict_le_iff.mpr hab) hb

variable [MulArchimedean Γ₀]

lemma eventually_pow_small {c : L} (hc : Valued.v c < 1)
    (γ : hv.v.ValueGroup₀ˣ) :
    ∀ᶠ n : ℕ in atTop, hv.v.restrict (c ^ n) < γ.1 :=
  (Valued.tendsto_zero_pow_of_v_lt_one hc).eventually
    ((Valued.hasBasis_nhds_zero L Γ₀).mem_of_mem (i := γ) trivial)

lemma newtonSqrt_cauchy (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) :
    CauchySeq (newtonSqrt t) := by
  rw [(Valued.hasBasis_uniformity L Γ₀).cauchySeq_iff]
  intro γ _
  obtain ⟨N, hN⟩ := (eventually_pow_small ht γ).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn => ?_⟩
  refine restrict_lt_of_le ?_ (hN (N + 1) (by omega))
  rw [map_pow]
  exact newtonSqrt_close h2 ht hm hn

lemma newtonSqrt_sq_tendsto (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) :
    Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n => newtonSqrt t n ^ 2 - t) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero L Γ₀).tendsto_right_iff]
    intro γ _
    filter_upwards [eventually_pow_small ht γ] with n hn
    refine restrict_lt_of_le ?_ hn
    refine (newtonSqrt_invariant h2 ht n).2.trans ?_
    rw [map_pow]
    exact pow_le_pow_right_of_le_one' ht.le (Nat.le_succ n)
  simpa using h0.add_const t

theorem isSquare_of_val_sub_one_lt [CompleteSpace L] [T2Space L] (h2 : Valued.v (2 : L) = 1)
    {t : L} (ht : Valued.v (t - 1) < 1) : IsSquare t := by
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (newtonSqrt_cauchy h2 ht)
  have h1 : Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 (s ^ 2)) := hs.pow 2
  have := tendsto_nhds_unique h1 (newtonSqrt_sq_tendsto h2 ht)
  exact ⟨s, by rw [← this, sq]⟩

end Newton

section NumberField

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma adicCompletion_val_two (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Valued.v (2 : v.adicCompletion K) = 1 := by
  have h : Valued.v (2 : v.adicCompletion K) = v.valuation K (algebraMap (𝓞 K) K 2) := by
    rw [← map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 2]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K 2)
  rw [h,HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv2

theorem adicCompletion_isSquare_of_val_sub_one_lt (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (t : v.adicCompletion K) (ht : Valued.v (t - 1) < 1) : IsSquare t :=
  isSquare_of_val_sub_one_lt (adicCompletion_val_two v hv2) ht

end NumberField

end ManinKP.TauHilbert

end

-- QuadSplit
section
open IsDedekindDomain NumberField

namespace ManinKP.QuadSplit

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem isSquare_of_inertiaDeg_eq_one (α : 𝓞 F) (d : 𝓞 K)
    (hα : α * α = algebraMap (𝓞 K) (𝓞 F) d) (P : HeightOneSpectrum (𝓞 F))
    (hf : P.asIdeal.inertiaDeg (𝓞 K) = 1) :
    IsSquare (Ideal.Quotient.mk (P.asIdeal.under (𝓞 K)) d) := by
  set p := P.asIdeal.under (𝓞 K) with hp
  haveI : p.IsMaximal := (P.under (𝓞 K)).isMaximal
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  haveI : P.asIdeal.LiesOver p := ⟨rfl⟩
  haveI : Finite (𝓞 F ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  haveI : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient (P.under (𝓞 K)).ne_bot
  have hcard := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 F) p P.asIdeal
  rw [hf, pow_one] at hcard
  let φ := algebraMap (𝓞 K ⧸ p) (𝓞 F ⧸ P.asIdeal)
  have hinj : Function.Injective φ := Ideal.algebraMap_quotient_injective
  have hsurj : Function.Surjective φ := by
    refine (hinj.bijective_of_nat_card_le ?_).2
    rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply]
    exact hcard.ge
  obtain ⟨b, hb⟩ := hsurj (Ideal.Quotient.mk P.asIdeal α)
  refine ⟨b, hinj ?_⟩
  rw [map_mul, hb, ← map_mul, hα]
  rfl

end ManinKP.QuadSplit

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ManinKP.QuadSplit

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

instance smulCommClassOK : SMulCommClass (F ≃ₐ[K] F) (𝓞 K) (𝓞 F) where
  smul_comm g r x := by
    ext
    simp only [Algebra.smul_def, map_mul, algebraMap.smul', smul_mul',
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, IsScalarTower.algebraMap_apply (𝓞 K) K F,
      smul_algebraMap]

theorem smul_algebraMap_OK (τ : F ≃ₐ[K] F) (b : 𝓞 K) :
    τ • algebraMap (𝓞 K) (𝓞 F) b = algebraMap (𝓞 K) (𝓞 F) b := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

theorem smul_ne_self (α : 𝓞 F) (d : 𝓞 K) (hα : α * α = algebraMap (𝓞 K) (𝓞 F) d)
    (τ : F ≃ₐ[K] F) (hτ : τ • α = -α) (p : Ideal (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ p) (hd : d ∉ p)
    (hsq : IsSquare (Ideal.Quotient.mk p d)) (P : Ideal (𝓞 F)) [P.IsPrime]
    (hP : P.under (𝓞 K) = p) : τ • P ≠ P := by
  intro hfix
  obtain ⟨c, hc⟩ := hsq
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hdb : d - b * b ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, map_mul, sub_self]
  have hmem : ∀ x : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) x ∈ P ↔ x ∈ p := by
    intro x; rw [← hP]; rfl
  set B := algebraMap (𝓞 K) (𝓞 F) b
  have hprod : (α - B) * (α + B) ∈ P := by
    have : (α - B) * (α + B) = algebraMap (𝓞 K) (𝓞 F) (d - b * b) := by
      rw [map_sub, map_mul, ← hα]; ring
    rw [this, hmem]; exact hdb
  have hτB : τ • B = B := smul_algebraMap_OK τ b
  have hτP : ∀ x ∈ P, τ • x ∈ P := fun x hx => hfix ▸ Ideal.smul_mem_pointwise_smul τ x P hx
  have h2b : 2 * b ∈ p := by
    rw [← hmem]
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hprod with h | h
    · have h' := hτP _ h
      rw [smul_sub, hτ, hτB] at h'
      have := P.neg_mem (P.add_mem h h')
      convert this using 1
      rw [map_mul, map_ofNat]; ring
    · have h' := hτP _ h
      rw [smul_add, hτ, hτB] at h'
      have := P.add_mem h h'
      convert this using 1
      rw [map_mul, map_ofNat]; ring
  haveI : p.IsPrime := hP ▸ Ideal.IsPrime.under (𝓞 K) P
  rcases Ideal.IsPrime.mem_or_mem this h2b with h | h
  · exact h2 h
  · apply hd
    have := p.add_mem hdb (p.mul_mem_left b h)
    simpa using this

def underEquivPrimesOver (p : HeightOneSpectrum (𝓞 K)) :
    {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} ≃ p.asIdeal.primesOver (𝓞 F) where
  toFun P := ⟨P.1.asIdeal, P.1.isPrime, ⟨by have h := congrArg HeightOneSpectrum.asIdeal P.2; exact h.symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, fun h => p.ne_bot (by
      have := Q.2.2.over; rw [this, h]; exact Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective _ _))⟩, by
      ext1; exact Q.2.2.over.symm⟩
  left_inv P := rfl
  right_inv Q := rfl

theorem fiber_card (α : 𝓞 F) (d : 𝓞 K) (hα : α * α = algebraMap (𝓞 K) (𝓞 F) d)
    (τ : F ≃ₐ[K] F) (hτ : τ • α = -α) [IsGalois K F] (hdeg : Module.finrank K F = 2)
    (p : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ p.asIdeal) (hd : d ∉ p.asIdeal)
    (hsq : IsSquare (Ideal.Quotient.mk p.asIdeal d)) :
    (∀ P : HeightOneSpectrum (𝓞 F), P.under (𝓞 K) = p → P.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      Nat.card {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} = 2 := by
  have hG : Nat.card (F ≃ₐ[K] F) = 2 := (IsGalois.card_aut_eq_finrank K F).trans hdeg
  have key := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F)
    (F ≃ₐ[K] F)
  rw [hG] at key
  obtain ⟨⟨Q, hQ⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) p.asIdeal
  haveI : Q.IsPrime := hQ.1
  haveI : Q.LiesOver p.asIdeal := hQ.2
  have hQu : Q.under (𝓞 K) = p.asIdeal := hQ.2.over.symm
  have hne := smul_ne_self α d hα τ hτ p.asIdeal h2 hd hsq Q hQu
  have hτQ : τ • Q ∈ p.asIdeal.primesOver (𝓞 F) :=
    ⟨Ideal.IsPrime.smul τ, ⟨by rw [Ideal.under_smul, hQu]⟩⟩
  have hfin := IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 F)
  have hge : 2 ≤ (p.asIdeal.primesOver (𝓞 F)).ncard := by
    rw [← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (by
      intro x hx; rcases hx with rfl | rfl
      · exact hτQ
      · exact hQ) hfin
  have hef : p.asIdeal.ramificationIdxIn (𝓞 F) * p.asIdeal.inertiaDegIn (𝓞 F) = 1 := by
    rcases Nat.lt_or_ge (p.asIdeal.ramificationIdxIn (𝓞 F) * p.asIdeal.inertiaDegIn (𝓞 F)) 2
      with h | h
    · interval_cases h' : p.asIdeal.ramificationIdxIn (𝓞 F) * p.asIdeal.inertiaDegIn (𝓞 F)
      · simp [h'] at key
      · rfl
    · nlinarith
  have hcard : (p.asIdeal.primesOver (𝓞 F)).ncard = 2 := by rw [hef, mul_one] at key; exact key
  refine ⟨fun P hP => ?_, ?_⟩
  · haveI : P.asIdeal.LiesOver p.asIdeal := ⟨by rw [← hP]; rfl⟩
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal P.asIdeal (F ≃ₐ[K] F)]
    exact Nat.eq_one_of_mul_eq_one_left hef
  · rw [Nat.card_congr (underEquivPrimesOver p), Nat.card_coe_set_eq, hcard]

end ManinKP.QuadSplit

open IsDedekindDomain NumberField Polynomial

namespace ManinKP.QuadSplit

variable {K : Type} [Field K] [NumberField K]

theorem exists_quadratic (d : 𝓞 K) (hns : ¬ IsSquare (algebraMap (𝓞 K) K d)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F)
      (α : 𝓞 F) (τ : F ≃ₐ[K] F), Module.finrank K F = 2 ∧
        α * α = algebraMap (𝓞 K) (𝓞 F) d ∧ τ • α = -α := by
  set D : K := algebraMap (𝓞 K) K d with hD
  have hD0 : D ≠ 0 := fun h => hns ⟨0, by rw [h, mul_zero]⟩
  set g : K[X] := X ^ 2 - C D with hg
  have hmon : g.Monic := monic_X_pow_sub_C D two_ne_zero
  have hirr : Irreducible g := X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (fun b hb => hns ⟨b, by rw [← hb]; ring⟩)
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  let F := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis' hmon
  haveI : Module.Finite K F := pb.finite
  haveI : NumberField F := NumberField.of_module_finite K F
  have hdeg : Module.finrank K F = 2 := by
    rw [pb.finrank]
    show g.natDegree = 2
    exact natDegree_X_pow_sub_C (R := K)
  set r : F := AdjoinRoot.root g with hr
  have hr2 : r * r = algebraMap K F D := by
    have h := AdjoinRoot.eval₂_root g
    rw [hg, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    rw [← pow_two]; exact h
  have hrint : IsIntegral ℤ r := by
    refine IsIntegral.of_pow two_pos ?_
    rw [pow_two, hr2]
    exact d.2.map (IsScalarTower.toAlgHom ℤ K F)
  let α : 𝓞 F := ⟨r, hrint⟩
  have hα : α * α = algebraMap (𝓞 K) (𝓞 F) d := by
    ext1
    change r * r = algebraMap (𝓞 K) F d
    rw [hr2, hD, ← IsScalarTower.algebraMap_apply]
  have hroot : aeval (-r) (X ^ 2 - C D : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, neg_sq, pow_two, hr2, sub_self]
  let σ : F →ₐ[K] F := AdjoinRoot.liftAlgHom g (Algebra.ofId K F) (-r) (by
    rw [← hroot, aeval_def]; rfl)
  have hσr : σ r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσσ : σ.comp σ = AlgHom.id K F := by
    apply AdjoinRoot.algHom_ext
    show σ (σ (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [← hr, hσr, map_neg, hσr, neg_neg]
  let τ : F ≃ₐ[K] F := AlgEquiv.ofAlgHom σ σ hσσ hσσ
  have hτr : τ r = -r := hσr
  have hr0 : r ≠ 0 := by
    intro h; apply hD0
    have := hr2; rw [h, zero_mul] at this
    exact (FaithfulSMul.algebraMap_injective K F) (by rw [← this, map_zero])
  have hτ1 : τ ≠ 1 := by
    intro h
    have : τ r = r := by rw [h]; rfl
    rw [hτr] at this
    exact hr0 (by linear_combination -this / 2)
  haveI : IsGalois K F := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [hdeg]
    apply le_antisymm
    · rw [← hdeg, Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
    · exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨τ, 1, hτ1⟩⟩)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, α, τ, hdeg, hα, ?_⟩
  ext1
  change τ r = -r
  exact hτr

end ManinKP.QuadSplit

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.QuadSplit

variable {K : Type*} [Field K] [NumberField K]

theorem adic_val_coe (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (p.adicCompletion K) x) = p.valuation K x :=
  valuedAdicCompletion_eq_valuation' p x

theorem adic_val_int (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K x)) = p.intValuation x := by
  rw [adic_val_coe, valuation_of_algebraMap]

theorem adic_val_int_lt_one_iff (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K x)) < 1 ↔ x ∈ p.asIdeal := by
  rw [adic_val_int, intValuation_lt_one_iff_mem]

theorem adic_val_int_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K x)) = 1 ↔ x ∉ p.asIdeal := by
  rw [adic_val_int, intValuation_eq_one_iff]

theorem isLocSq_iff_residue (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    (d : 𝓞 K) (hd : d ∉ p.asIdeal) :
    ZywinaSelmer.IsLocSq p (algebraMap (𝓞 K) K d) ↔ IsSquare (Ideal.Quotient.mk p.asIdeal d) := by
  set ι : 𝓞 K → p.adicCompletion K := fun x => algebraMap K _ (algebraMap (𝓞 K) K x) with hι
  have hι_ring : ∀ x y, ι (x - y * y) = ι x - ι y * ι y := by
    intro x y; simp [hι, map_sub, map_mul]
  have hdv : Valued.v (ι d) = 1 := (adic_val_int_eq_one_iff p d).2 hd
  constructor
  · rintro ⟨s, hs⟩
    have hs1 : Valued.v s = 1 := by
      have h := congrArg Valued.v hs
      rw [map_mul] at h
      change Valued.v (ι d) = _ at h
      rw [hdv] at h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : Valued.v s * Valued.v s < 1 := by
          calc Valued.v s * Valued.v s ≤ Valued.v s * 1 :=
                mul_le_mul' le_rfl (le_of_lt hlt)
            _ < 1 := by rw [mul_one]; exact hlt
        rw [← h] at this; exact lt_irrefl _ this
      · have : 1 < Valued.v s * Valued.v s := by
          calc (1 : _) < Valued.v s := hgt
            _ = Valued.v s * 1 := (mul_one _).symm
            _ ≤ Valued.v s * Valued.v s := mul_le_mul' le_rfl (le_of_lt hgt)
        rw [← h] at this; exact lt_irrefl _ this

    have hnhds : {x : p.adicCompletion K | Valued.v (x - s) < 1} ∈ nhds s :=
      Valued.mem_nhds.2 ⟨1, fun x hx => by simpa using hx⟩
    obtain ⟨_, hy, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.1
      (HeightOneSpectrum.denseRange_algebraMap K p s) _ hnhds
    have hy' : Valued.v (algebraMap K (p.adicCompletion K) y - s) < 1 := hy
    have hyv : p.valuation K y ≤ 1 := by
      rw [← adic_val_coe]
      have : algebraMap K (p.adicCompletion K) y = (algebraMap K _ y - s) + s := by ring
      rw [this]
      exact (Valued.v.map_add _ _).trans (max_le hy'.le hs1.le)
    obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer p hyv 1
    have ha' : Valued.v (ι a - algebraMap K (p.adicCompletion K) y) < 1 := by
      rw [hι, ← map_sub, adic_val_coe]; exact_mod_cast ha
    have hsa : Valued.v (ι a - s) < 1 := by
      have : ι a - s = (ι a - algebraMap K _ y) + (algebraMap K _ y - s) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha' hy')
    have hsum : Valued.v (ι a + s) ≤ 1 := by
      have : ι a + s = (ι a - s) + s + s := by ring
      rw [this]
      exact (Valued.v.map_add _ _).trans (max_le ((Valued.v.map_add _ _).trans
        (max_le hsa.le hs1.le)) hs1.le)
    have hkey : Valued.v (ι (d - a * a)) < 1 := by
      rw [hι_ring]
      have : ι d - ι a * ι a = -((ι a - s) * (ι a + s)) := by
        change algebraMap K _ (algebraMap (𝓞 K) K d) - _ = _
        rw [hs]; ring
      rw [this, Valuation.map_neg, map_mul]
      calc Valued.v (ι a - s) * Valued.v (ι a + s) ≤ Valued.v (ι a - s) * 1 :=
            mul_le_mul' le_rfl hsum
        _ < 1 := by rw [mul_one]; exact hsa
    have hmem := (adic_val_int_lt_one_iff p _).1 hkey
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq]; exact hmem
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hdb : d - b * b ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq, map_mul]; exact hc
    have hb : b ∉ p.asIdeal := by
      intro hb; apply hd
      have := p.asIdeal.add_mem hdb (p.asIdeal.mul_mem_left b hb)
      simpa using this
    have hbv : Valued.v (ι b) = 1 := (adic_val_int_eq_one_iff p b).2 hb
    have hb0 : ι b ≠ 0 := by intro h; rw [h, map_zero] at hbv; exact zero_ne_one hbv
    have ht : Valued.v (ι d * (ι b * ι b)⁻¹ - 1) < 1 := by
      have : ι d * (ι b * ι b)⁻¹ - 1 = ι (d - b * b) * (ι b * ι b)⁻¹ := by
        rw [hι_ring]; field_simp
      rw [this, map_mul, map_inv₀, map_mul, hbv, mul_one, inv_one, mul_one]
      exact (adic_val_int_lt_one_iff p _).2 hdb
    obtain ⟨r, hr⟩ := TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2 _ ht
    refine ⟨r * ι b, ?_⟩
    change ι d = _
    have : ι d = (ι d * (ι b * ι b)⁻¹) * (ι b * ι b) := by field_simp
    rw [this, hr]; ring

end ManinKP.QuadSplit

open IsDedekindDomain NumberField Filter Topology

namespace ManinKP.MultiquadDensity

variable {K : Type*} [Field K] [NumberField K]

theorem primeIdealZetaSum_eq_tsum_indicator (A : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    A.primeIdealZetaSum s = ∑' p : HeightOneSpectrum (𝓞 K),
      A.indicator (fun _ => (1 : ℝ)) p * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  rw [NumberField.Set.primeIdealZetaSum_def, tsum_subtype A (fun p => (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))]
  congr 1; ext p
  by_cases hp : p ∈ A <;> simp [hp]

theorem hasDirichletDensity_of_indicator_eq {ι : Type*} (t : Finset ι)
    (hsum : ∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))
    (A : ι → Set (HeightOneSpectrum (𝓞 K))) (δ c : ι → ℝ)
    (hA : ∀ j ∈ t, (A j).HasDirichletDensity (δ j)) (G : Set (HeightOneSpectrum (𝓞 K)))
    (hid : ∀ p, G.indicator (fun _ => (1 : ℝ)) p =
      ∑ j ∈ t, c j * (A j).indicator (fun _ => (1 : ℝ)) p) :
    G.HasDirichletDensity (∑ j ∈ t, c j * δ j) := by
  unfold NumberField.Set.HasDirichletDensity
  have hlin : ∀ s : ℝ, 1 < s → G.primeIdealZetaSum s =
      ∑ j ∈ t, c j * (A j).primeIdealZetaSum s := by
    intro s hs
    have hw := hsum s hs
    have hsA : ∀ j, Summable fun p : HeightOneSpectrum (𝓞 K) =>
        c j * ((A j).indicator (fun _ => (1 : ℝ)) p * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s)) := by
      intro j
      refine Summable.mul_left _ (hw.of_nonneg_of_le (fun p => ?_) (fun p => ?_))
      · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p) (by positivity)
      · by_cases hp : p ∈ A j <;> simp [hp]; positivity
    rw [primeIdealZetaSum_eq_tsum_indicator]
    simp_rw [primeIdealZetaSum_eq_tsum_indicator, hid, Finset.sum_mul, mul_assoc]
    rw [Summable.tsum_finsetSum (fun j _ => hsA j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left]
  have hT : Tendsto (fun s : ℝ => ∑ j ∈ t, c j * ((A j).primeIdealZetaSum s /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)) (𝓝[>] 1)
      (𝓝 (∑ j ∈ t, c j * δ j)) :=
    tendsto_finsetSum _ fun j hj => (hA j hj).const_mul (c j)
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hlin s hs, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

noncomputable def sqSign (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in if IsSquare (Ideal.Quotient.mk p.asIdeal x) then 1 else -1

theorem sqSign_prod (p : HeightOneSpectrum (𝓞 K)) {ι : Type*} (s : Finset ι) (d : ι → 𝓞 K)
    (hd : ∀ i ∈ s, d i ∉ p.asIdeal) :
    sqSign p (∏ i ∈ s, d i) = ∏ i ∈ s, sqSign p (d i) := by
  classical
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  haveI : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI : Fintype (𝓞 K ⧸ p.asIdeal) := Fintype.ofFinite _
  have key : ∀ x : 𝓞 K, x ∉ p.asIdeal →
      sqSign p x = ((quadraticChar (𝓞 K ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal x) : ℤ) : ℝ) := by
    intro x hx
    have h0 : Ideal.Quotient.mk p.asIdeal x ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    unfold sqSign
    rw [quadraticChar_apply, quadraticCharFun]
    simp only [h0, if_false]
    split_ifs <;> simp
  have hprod : (∏ i ∈ s, d i) ∉ p.asIdeal := by
    intro h
    obtain ⟨i, hi, hmem⟩ := (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).1 h
    exact hd i hi hmem
  rw [key _ hprod, map_prod, map_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun i hi => (key _ (hd i hi)).symm

noncomputable def zsign (e : ZMod 2) : ℝ := (-1) ^ e.val

theorem zsign_add (a b : ZMod 2) : zsign (a + b) = zsign a * zsign b := by
  unfold zsign
  rw [ZMod.val_add, ← pow_add, neg_one_pow_eq_pow_mod_two (n := a.val + b.val)]

theorem zsign_eq_one_iff (e : ZMod 2) : zsign e = 1 ↔ e = 0 := by
  unfold zsign
  rw [← ZMod.val_eq_zero]
  have h := ZMod.val_lt e
  interval_cases h' : e.val <;> norm_num

theorem zsign_eq_neg_one_iff (e : ZMod 2) : zsign e = -1 ↔ e ≠ 0 := by
  unfold zsign
  rw [Ne, ← ZMod.val_eq_zero]
  have h := ZMod.val_lt e
  interval_cases h' : e.val <;> norm_num

theorem zsign_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε : ι → ZMod 2) :
    ∏ i ∈ s, zsign (ε i) = zsign (∑ i ∈ s, ε i) := by
  induction s using Finset.induction_on with
  | empty => simp [zsign]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zsign_add]

theorem one_add_prod {m : ℕ} (σ χ : Fin m → ℝ) :
    ∏ i, (1 + σ i * χ i) = ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∏ i ∈ s, (σ i * χ i) := by
  simp_rw [add_comm (1 : ℝ)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_const_one, mul_one]

theorem hasDirichletDensity_of_subset_finite_diff
    (hsum : ∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))
    (hfin0 : ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0)
    {A B : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (hA : A.HasDirichletDensity δ)
    (hBA : B ⊆ A) (hfin : (A \ B).Finite) : B.HasDirichletDensity δ := by
  have h := hasDirichletDensity_of_indicator_eq (Finset.univ : Finset Bool) hsum
    (fun j => if j then A else A \ B) (fun j => if j then δ else 0)
    (fun j => if j then 1 else -1)
    (by intro j _; cases j
        · simpa using hfin0 _ hfin
        · simpa using hA) B
    (by
      intro p
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
      by_cases hpB : p ∈ B
      · have hpA : p ∈ A := hBA hpB
        simp [hpB, hpA]
      · by_cases hpA : p ∈ A
        · simp [hpB, hpA]
        · simp [hpB, hpA])
  simpa using h

theorem isSquare_of_isSquare_algebraMap (x : 𝓞 K) (h : IsSquare (algebraMap (𝓞 K) K x)) :
    IsSquare x := by
  obtain ⟨y, hy⟩ := h
  have hint : IsIntegral ℤ y := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [pow_two, ← hy]
    exact RingOfIntegers.isIntegral_coe x
  refine ⟨⟨y, hint⟩, ?_⟩
  exact RingOfIntegers.ext hy

theorem finite_primes_mem (x : 𝓞 K) (hx : x ≠ 0) :
    {p : HeightOneSpectrum (𝓞 K) | x ∈ p.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {x}) ?_).subset ?_
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · intro p hp
    exact Ideal.dvd_span_singleton.2 hp

theorem sign_eq_iff (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a = b ↔ (a = 1 ↔ b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem prod_one_add_eq {m : ℕ} (σ χ : Fin m → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hχ : ∀ i, χ i = 1 ∨ χ i = -1) :
    ∏ i, (1 + σ i * χ i) = if ∀ i, σ i = χ i then (2 : ℝ) ^ m else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    intro i _
    rw [h i]
    rcases hχ i with hc | hc <;> rw [hc] <;> norm_num
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have key : σ i * χ i = -1 := by
      rcases hσ i with hs | hs <;> rcases hχ i with hc | hc <;> simp_all
    rw [key]; norm_num

theorem zsign_cases (e : ZMod 2) : zsign e = 1 ∨ zsign e = -1 := by
  unfold zsign
  rcases neg_one_pow_eq_or ℝ e.val with h | h <;> simp [h]

theorem sqSign_cases (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    sqSign p x = 1 ∨ sqSign p x = -1 := by
  unfold sqSign; split_ifs <;> simp

theorem sqSign_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    sqSign p x = 1 ↔ IsSquare (Ideal.Quotient.mk p.asIdeal x) := by
  unfold sqSign; split_ifs with h <;> simp [h]; norm_num

theorem infinite_residue_pattern
    (hsum : ∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))
    (huniv : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).HasDirichletDensity 1)
    (hfin0 : ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0)
    (hhalf : ∀ x : 𝓞 K, x ≠ 0 → ¬ IsSquare (algebraMap (𝓞 K) K x) →
      {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
        IsSquare (Ideal.Quotient.mk p.asIdeal x)}.HasDirichletDensity (1 / 2))
    (m : ℕ) (d : Fin m → 𝓞 K) (hd : ∀ i, d i ≠ 0) (ε : Fin m → ZMod 2)
    (hcons : ∀ s : Finset (Fin m), IsSquare (algebraMap (𝓞 K) K (∏ i ∈ s, d i)) →
      ∑ i ∈ s, ε i = 0) :
    {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ (∀ i, d i ∉ p.asIdeal) ∧
      ∀ i, (IsSquare (Ideal.Quotient.mk p.asIdeal (d i)) ↔ ε i = 0)}.Infinite := by
  classical
  set good : Set (HeightOneSpectrum (𝓞 K)) :=
    {p | (2 : 𝓞 K) ∉ p.asIdeal ∧ ∀ i, d i ∉ p.asIdeal} with hgood
  set G : Set (HeightOneSpectrum (𝓞 K)) := {p | (2 : 𝓞 K) ∉ p.asIdeal ∧
      (∀ i, d i ∉ p.asIdeal) ∧ ∀ i, (IsSquare (Ideal.Quotient.mk p.asIdeal (d i)) ↔ ε i = 0)}
    with hG
  let D : Finset (Fin m) → 𝓞 K := fun s => ∏ i ∈ s, d i
  have hD0 : ∀ s, D s ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have h2 : (2 : 𝓞 K) ≠ 0 := two_ne_zero

  have hbad : (Set.univ \ good).Finite := by
    refine (finite_primes_mem (2 * ∏ i, d i) (mul_ne_zero h2 (hD0 Finset.univ))).subset ?_
    intro p hp
    simp only [Set.mem_diff, Set.mem_univ, true_and, hgood, Set.mem_setOf_eq, not_and_or,
      not_forall, not_not] at hp
    simp only [Set.mem_setOf_eq]
    rcases hp with hp | ⟨i, hi⟩
    · exact Ideal.mul_mem_right _ _ hp
    · refine Ideal.mul_mem_left _ _ ?_
      exact (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).2 ⟨i, Finset.mem_univ _, hi⟩
  have hgood1 : good.HasDirichletDensity 1 :=
    hasDirichletDensity_of_subset_finite_diff hsum hfin0 huniv (Set.subset_univ _) hbad
  have hDgood : ∀ s, ∀ p ∈ good, D s ∉ p.asIdeal := by
    intro s p hp hmem
    obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).1 hmem
    exact hp.2 i hi
  let sq : Finset (Fin m) → Prop := fun s => IsSquare (algebraMap (𝓞 K) K (D s))
  let E : Finset (Fin m) → Set (HeightOneSpectrum (𝓞 K)) :=
    fun s => {p | p ∈ good ∧ IsSquare (Ideal.Quotient.mk p.asIdeal (D s))}
  let δ : Finset (Fin m) → ℝ := fun s => if sq s then 1 else 1 / 2
  have hE : ∀ s, (E s).HasDirichletDensity (δ s) := by
    intro s
    by_cases hs : sq s
    · have hEq : E s = good := by
        ext p
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        obtain ⟨y, hy⟩ := isSquare_of_isSquare_algebraMap (D s) hs
        exact ⟨Ideal.Quotient.mk p.asIdeal y, by rw [hy, map_mul]⟩
      simp only [δ, hs, if_true]
      rw [hEq]; exact hgood1
    · simp only [δ, hs, if_false]
      refine hasDirichletDensity_of_subset_finite_diff hsum hfin0 (hhalf (D s) (hD0 s) hs) ?_
        (hbad.subset ?_)
      · intro p hp
        exact ⟨hp.1.1, hDgood s p hp.1, hp.2⟩
      · intro p hp
        refine ⟨Set.mem_univ _, fun hpg => hp.2 ⟨hpg, hp.1.2.2⟩⟩
  let c : Finset (Fin m) → ℝ := fun s => zsign (∑ i ∈ s, ε i)
  let k : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hk : k * (2 : ℝ) ^ m = 1 := inv_mul_cancel₀ (by positivity)

  have hmain : ∀ p, (2 : ℝ) ^ m * G.indicator (fun _ => (1 : ℝ)) p =
      ∑ s, 2 * c s * (E s).indicator (fun _ => (1 : ℝ)) p -
        (∑ s, c s) * good.indicator (fun _ => (1 : ℝ)) p := by
    intro p
    by_cases hp : p ∈ good
    · have hEs : ∀ s, (E s).indicator (fun _ => (1 : ℝ)) p = (sqSign p (D s) + 1) / 2 := by
        intro s
        by_cases hsq : IsSquare (Ideal.Quotient.mk p.asIdeal (D s))
        · have : p ∈ E s := ⟨hp, hsq⟩
          rw [Set.indicator_of_mem this, (sqSign_eq_one_iff p _).2 hsq]; norm_num
        · have : p ∉ E s := fun h => hsq h.2
          rw [Set.indicator_of_notMem this]
          rcases sqSign_cases p (D s) with h | h
          · exact absurd ((sqSign_eq_one_iff p _).1 h) hsq
          · rw [h]; norm_num
      have hrhs : ∑ s, 2 * c s * (E s).indicator (fun _ => (1 : ℝ)) p -
          (∑ s, c s) * good.indicator (fun _ => (1 : ℝ)) p =
          ∏ i, (1 + zsign (ε i) * sqSign p (d i)) := by
        rw [Set.indicator_of_mem hp, one_add_prod, Finset.powerset_univ, mul_one,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hEs s, Finset.prod_mul_distrib, zsign_sum,
          ← sqSign_prod p s d (fun i _ => hp.2 i)]
        ring
      rw [hrhs, prod_one_add_eq _ _ (fun i => zsign_cases _) (fun i => sqSign_cases p _)]
      have hiff : (∀ i, zsign (ε i) = sqSign p (d i)) ↔ p ∈ G := by
        constructor
        · intro h
          refine ⟨hp.1, hp.2, fun i => ?_⟩
          rw [← sqSign_eq_one_iff, ← zsign_eq_one_iff]
          exact ((sign_eq_iff _ _ (zsign_cases _) (sqSign_cases p _)).1 (h i)).symm
        · intro h i
          refine (sign_eq_iff _ _ (zsign_cases _) (sqSign_cases p _)).2 ?_
          rw [sqSign_eq_one_iff, zsign_eq_one_iff]
          exact (h.2.2 i).symm
      by_cases hpG : p ∈ G
      · rw [if_pos (hiff.2 hpG), Set.indicator_of_mem hpG, mul_one]
      · rw [if_neg (fun h => hpG (hiff.1 h)), Set.indicator_of_notMem hpG, mul_zero]
    · have hpG : p ∉ G := fun h => hp ⟨h.1, h.2.1⟩
      have hpE : ∀ s, p ∉ E s := fun s h => hp h.1
      rw [Set.indicator_of_notMem hpG, Set.indicator_of_notMem hp]
      simp [Set.indicator_of_notMem (hpE _)]

  let A : Option (Finset (Fin m)) → Set (HeightOneSpectrum (𝓞 K)) :=
    fun j => j.elim good E
  let δ' : Option (Finset (Fin m)) → ℝ := fun j => j.elim 1 δ
  let c' : Option (Finset (Fin m)) → ℝ := fun j => j.elim (-∑ s, k * c s) (fun s => k * (2 * c s))
  have hGd := hasDirichletDensity_of_indicator_eq (Finset.univ) hsum A δ' c'
    (by intro j _; cases j
        · exact hgood1
        · exact hE _) G
    (by
      intro p
      rw [Fintype.sum_option]
      have hkC : ∑ s, k * c s = k * ∑ s, c s := by rw [Finset.mul_sum]
      have hkS : ∑ s, c' (some s) * (A (some s)).indicator (fun _ => (1 : ℝ)) p =
          k * ∑ s, 2 * c s * (E s).indicator (fun _ => (1 : ℝ)) p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [c', A, Option.elim]
        ring
      rw [hkS]
      simp only [c', A, Option.elim]
      linear_combination k * hmain p - G.indicator (fun _ => (1 : ℝ)) p * hk +
        good.indicator (fun _ => (1 : ℝ)) p * hkC)

  have hval : ∑ j, c' j * δ' j = k * ∑ s, (if sq s then (1 : ℝ) else 0) := by
    rw [Fintype.sum_option, Finset.mul_sum]
    simp only [c', δ', Option.elim, mul_one]
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : sq s
    · have hc : c s = 1 := (zsign_eq_one_iff _).2 (hcons s hs)
      simp only [δ, hs, if_true, hc]; ring
    · simp only [δ, hs, if_false]; ring
  have hpos : 0 < ∑ j, c' j * δ' j := by
    rw [hval]
    refine mul_pos (by positivity) ?_
    have h0 : sq ∅ := by simp [sq, D]
    calc (0 : ℝ) < (if sq ∅ then 1 else 0) := by simp [h0]
      _ ≤ ∑ s, (if sq s then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun s => if sq s then (1 : ℝ) else 0)
          (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
  intro hfin
  have h1 := hGd.dirichletDensity_eq
  have h2 := (hfin0 G hfin).dirichletDensity_eq
  rw [h1] at h2
  exact hpos.ne' h2

end ManinKP.MultiquadDensity

namespace ManinKP.MultiquadDensity

def DensityInputs (K : Type*) [Field K] [NumberField K] : Prop :=
  (∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s)) ∧
  (Set.univ : Set (HeightOneSpectrum (𝓞 K))).HasDirichletDensity 1 ∧
  (∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0) ∧
  (∀ x : 𝓞 K, x ≠ 0 → ¬ IsSquare (algebraMap (𝓞 K) K x) →
      {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
        IsSquare (Ideal.Quotient.mk p.asIdeal x)}.HasDirichletDensity (1 / 2))

theorem isSquare_mul_sq_iff {L : Type*} [Field L] (a c : L) (hc : c ≠ 0) :
    IsSquare (a * c ^ 2) ↔ IsSquare a := by
  constructor
  · intro h
    have : a = a * c ^ 2 * (c⁻¹ * c⁻¹) := by field_simp
    rw [this]
    exact h.mul ⟨c⁻¹, rfl⟩
  · intro h
    exact h.mul ⟨c, sq c⟩

theorem multiquadraticFrobenius_of_densityInputs
    (H : ∀ (K : Type) [Field K] [NumberField K], DensityInputs K) :
    ZywinaSelmer.MultiquadraticFrobenius := by
  intro K _ _ m u ε hu hcons T
  obtain ⟨hsum, huniv, hfin0, hhalf⟩ := H K
  have hdiv : ∀ i, ∃ ab : 𝓞 K × 𝓞 K, ab.2 ≠ 0 ∧
      u i = algebraMap (𝓞 K) K ab.1 / algebraMap (𝓞 K) K ab.2 := by
    intro i
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u i)
    exact ⟨(a, b), nonZeroDivisors.ne_zero hb, h.symm⟩
  choose ab hb0 hab using hdiv
  set d : Fin m → 𝓞 K := fun i => (ab i).1 * (ab i).2 with hd_def
  have hbK : ∀ i, algebraMap (𝓞 K) K (ab i).2 ≠ 0 := fun i => by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]; exact hb0 i

  have hud : ∀ i, u i = algebraMap (𝓞 K) K (d i) * ((algebraMap (𝓞 K) K (ab i).2)⁻¹) ^ 2 := by
    intro i
    rw [hab i, hd_def]
    simp only [map_mul]
    field_simp
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i h
    apply hu i
    rw [hud i, h, map_zero, zero_mul]
  have hcons' : ∀ s : Finset (Fin m), IsSquare (algebraMap (𝓞 K) K (∏ i ∈ s, d i)) →
      ∑ i ∈ s, ε i = 0 := by
    intro s hs
    apply hcons s
    have hprod : ∏ i ∈ s, u i = algebraMap (𝓞 K) K (∏ i ∈ s, d i) *
        (∏ i ∈ s, (algebraMap (𝓞 K) K (ab i).2)⁻¹) ^ 2 := by
      rw [map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hud i
    rw [hprod, isSquare_mul_sq_iff _ _ (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hbK i))]
    exact hs
  have hinf := infinite_residue_pattern hsum huniv hfin0 hhalf m d hd0 ε hcons'
  obtain ⟨p, hpG, hpT⟩ := (hinf.diff T.finite_toSet).nonempty
  refine ⟨p, hpT, fun i => ?_⟩
  have hloc : ZywinaSelmer.IsLocSq p (u i) ↔ ZywinaSelmer.IsLocSq p (algebraMap (𝓞 K) K (d i)) := by
    unfold ZywinaSelmer.IsLocSq
    rw [hud i, map_mul, map_pow, isSquare_mul_sq_iff]
    rw [Ne, map_eq_zero_iff _ (algebraMap K (p.adicCompletion K)).injective]
    exact inv_ne_zero (hbK i)
  rw [hloc, ManinKP.QuadSplit.isLocSq_iff_residue p hpG.1 (d i) (hpG.2.1 i)]
  exact hpG.2.2 i

end ManinKP.MultiquadDensity

namespace ManinKP.QuadSplit

open ManinKP.MultiquadDensity

def ContractionStmt (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (T : Set (HeightOneSpectrum (𝓞 F)))
    (S Z : Set (HeightOneSpectrum (𝓞 K))) (c : ℕ), Z.HasDirichletDensity 0 →
    (∀ 𝔓 ∈ T, 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 → 𝔓.under (𝓞 K) ∉ Z → 𝔓.under (𝓞 K) ∈ S) →
    c ≠ 0 →
    (∀ 𝔭 ∈ S \ Z, Nat.card {𝔓 // 𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓 ∈ T ∧
      𝔓.asIdeal.inertiaDeg (𝓞 K) = 1} = c) →
    ∀ δ : ℝ, T.HasDirichletDensity δ ↔ S.HasDirichletDensity (δ / c)

theorem hasDirichletDensity_residue_square {K : Type} [Field K] [NumberField K]
    (hcontr : ContractionStmt K)
    (hunivF : ∀ (F : Type) [Field F] [NumberField F],
      (Set.univ : Set (HeightOneSpectrum (𝓞 F))).HasDirichletDensity 1)
    (hfin0 : ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0)
    (x : 𝓞 K) (hx0 : x ≠ 0) (hns : ¬ IsSquare (algebraMap (𝓞 K) K x)) :
    {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
      IsSquare (Ideal.Quotient.mk p.asIdeal x)}.HasDirichletDensity (1 / 2) := by
  obtain ⟨F, _, _, _, _, α, τ, hdeg, hα, hτ⟩ := exists_quadratic x hns
  set Z : Set (HeightOneSpectrum (𝓞 K)) := {p | (2 : 𝓞 K) ∈ p.asIdeal ∨ x ∈ p.asIdeal} with hZ
  have hZfin : Z.Finite := by
    refine (finite_primes_mem (2 * x) (mul_ne_zero two_ne_zero hx0)).subset ?_
    intro p hp
    rcases hp with hp | hp
    · exact Ideal.mul_mem_right _ _ hp
    · exact Ideal.mul_mem_left _ _ hp
  have h := hcontr F Set.univ
    {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
      IsSquare (Ideal.Quotient.mk p.asIdeal x)} Z 2 (hfin0 Z hZfin)
    (by
      intro 𝔓 _ hf hnZ
      simp only [hZ, Set.mem_setOf_eq, not_or] at hnZ
      exact ⟨hnZ.1, hnZ.2, isSquare_of_inertiaDeg_eq_one α x hα 𝔓 hf⟩)
    two_ne_zero
    (by
      intro 𝔭 h𝔭
      obtain ⟨⟨h2, hx, hsq⟩, _⟩ := h𝔭
      obtain ⟨hall, hcard⟩ := fiber_card α x hα τ hτ hdeg 𝔭 h2 hx hsq
      rw [← hcard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P =>
        ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _, hall P h⟩⟩))
    1
  have h' := h.1 (hunivF F)
  norm_num at h'
  simpa using h'

end ManinKP.QuadSplit

end

section
open IsDedekindDomain NumberField
namespace ManinKP
theorem contractionStmt_proved (K : Type) [Field K] [NumberField K] :
    QuadSplit.ContractionStmt K := by
  intro F _ _ _ T S Z c hZ hmaps hc hfiber δ
  exact NumberField.Set.hasDirichletDensity_contraction hZ hmaps hc hfiber

theorem densityInputs_proved (K : Type) [Field K] [NumberField K] :
    MultiquadDensity.DensityInputs K :=
  ⟨fun _ hs => TauCeti.summable_absNorm_rpow_primes_of_one_lt hs,
   NumberField.Set.hasDirichletDensity_univ,
   fun _ hS => NumberField.Set.hasDirichletDensity_of_finite hS,
   fun x hx hns => QuadSplit.hasDirichletDensity_residue_square (contractionStmt_proved K)
     (fun _ _ _ => NumberField.Set.hasDirichletDensity_univ)
     (fun _ hS => NumberField.Set.hasDirichletDensity_of_finite hS) x hx hns⟩

theorem multiquadraticFrobenius_proved : ZywinaSelmer.MultiquadraticFrobenius :=
  MultiquadDensity.multiquadraticFrobenius_of_densityInputs densityInputs_proved

end ManinKP
end

theorem OMA.solution : OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1.H3 := ManinKP.multiquadraticFrobenius_proved

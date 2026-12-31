import OMAReductions.R_arxiv_2609_16392_R1
import Mathlib

/-!
# Standalone Proof of `OMA.R_arxiv_2609_16392_R1.H1` (Schinzel's Theorem)

Self-contained, Chebotarev-free, class-field-theory-free proof of Schinzel's theorem
for two-term exponential congruences over rings of S-integers of number fields.
-/

namespace SchinzelH1

open OMA.S_arxiv_2609_16392 IsDedekindDomain Polynomial
open scoped NumberField BigOperators Topology nonZeroDivisors

lemma span_le_of_mem {R : Type*} [CommSemiring R] {I : Ideal R} {x : R} (hx : x ∈ I) :
    Ideal.span {x} ≤ I :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)

lemma ideal_eq_of_associated {R : Type*} [CommSemiring R] {I J : Ideal R} (h : Associated I J) :
    I = J := by
  obtain ⟨u, rfl⟩ := h
  rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top]

lemma asIdeal_irreducible {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Irreducible v.asIdeal :=
  (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible

lemma normalizedFactors_finset_prod {α ι : Type*} [CommMonoidWithZero α] [Nontrivial α]
    [NormalizedGCDMonoid α] [UniqueFactorizationMonoid α]
    (s : Finset ι) (f : ι → α) (hf : ∀ i ∈ s, f i ≠ 0) :
    UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, UniqueFactorizationMonoid.normalizedFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      UniqueFactorizationMonoid.normalizedFactors_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma mem_algebra_adjoin_singleton_of_integral {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {α : Ω} (hα : IsIntegral F α) (y : IntermediateField.adjoin F ({α} : Set Ω)) :
    y ∈ Algebra.adjoin F ({(⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩ :
      IntermediateField.adjoin F ({α} : Set Ω))} : Set (IntermediateField.adjoin F ({α} : Set Ω))) := by
  let E := IntermediateField.adjoin F ({α} : Set Ω)
  let αE : E := ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
  have hsub : E.toSubalgebra = Algebra.adjoin F ({α} : Set Ω) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact hα.isAlgebraic)
  have hyE : (y : Ω) ∈ Algebra.adjoin F ({α} : Set Ω) := hsub ▸ y.2
  have hmap : Algebra.adjoin F ({α} : Set Ω) = (Algebra.adjoin F ({αE} : Set E)).map E.val := by
    rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
  rw [hmap] at hyE
  obtain ⟨z, hz, hzy⟩ := hyE
  have : z = y := Subtype.ext hzy
  rwa [← this]

lemma field_orderOf_pow {K : Type*} [Field K] {x : K} (n : ℕ) (hn : n ≠ 0) :
    orderOf (x ^ n) = orderOf x / Nat.gcd (orderOf x) n :=
  orderOf_pow' x hn

/-! ## Section 1: Divisibility functionals on `ℤ^N` and S-unit homomorphism -/

section Section1

/-- If `a ≠ 0` and `b` is not an integer multiple of `a` in `Fin N → ℤ`, then some prime `ℓ`,
linear functional `φ : (Fin N → ℤ) →+ ℤ`, and `k : ℕ` satisfy `ℓ^(k+1) ∣ φ a` and `ℓ^(k+1) ∤ φ b`. -/
lemma exists_functional_not_dvd {N : ℕ} (a b : Fin N → ℤ) (ha : a ≠ 0)
    (hndvd : ∀ m : ℤ, b ≠ m • a) :
    ∃ (ℓ : ℕ), ℓ.Prime ∧ ∃ (φ : (Fin N → ℤ) →+ ℤ) (k : ℕ),
      ((ℓ : ℤ) ^ (k + 1) ∣ φ a) ∧ ¬ ((ℓ : ℤ) ^ (k + 1) ∣ φ b) := by
  classical
  by_cases hdet : ∃ i j : Fin N, a i * b j ≠ a j * b i
  · obtain ⟨i, j, hij⟩ := hdet
    let φ : (Fin N → ℤ) →+ ℤ :=
      { toFun := fun x => a i * x j - a j * x i
        map_zero' := by simp
        map_add' := fun x y => by simp; ring }
    have hφa : φ a = 0 := by simp [φ, mul_comm]
    have hφb : φ b ≠ 0 := sub_ne_zero.mpr hij
    refine ⟨2, Nat.prime_two, φ, (φ b).natAbs, ?_, ?_⟩
    · rw [hφa]; exact dvd_zero _
    · intro hd
      have hd_nat : (2 : ℕ) ^ ((φ b).natAbs + 1) ∣ (φ b).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hd
        simpa [Int.natAbs_pow] using this
      have hpos : 0 < (φ b).natAbs := Int.natAbs_pos.mpr hφb
      have hle : (2 : ℕ) ^ ((φ b).natAbs + 1) ≤ (φ b).natAbs := Nat.le_of_dvd hpos hd_nat
      have hlt : (φ b).natAbs < (2 : ℕ) ^ ((φ b).natAbs + 1) :=
        lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
      omega
  · push Not at hdet
    have hex : ∃ i : Fin N, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    obtain ⟨i, hai⟩ := hex
    have hnd : ¬ (a i ∣ b i) := by
      intro ⟨m, hm⟩
      apply hndvd m
      ext j
      have hj := hdet i j
      rw [hm] at hj
      have : a i * b j = a i * (m * a j) := by linarith
      have hbj := mul_left_cancel₀ hai this
      simpa [Pi.smul_apply, smul_eq_mul] using hbj
    have hbi : b i ≠ 0 := by
      intro h0
      exact hnd (h0 ▸ dvd_zero _)
    have hnd_nat : ¬ ((a i).natAbs ∣ (b i).natAbs) := by
      intro hd
      exact hnd (Int.natAbs_dvd_natAbs.mp hd)
    have ha_pos : (a i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hai
    have hb_pos : (b i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbi
    rw [← Nat.factorization_le_iff_dvd ha_pos hb_pos] at hnd_nat
    have hexp : ∃ ℓ : ℕ, (b i).natAbs.factorization ℓ < (a i).natAbs.factorization ℓ := by
      by_contra h
      push Not at h
      exact hnd_nat fun ℓ => h ℓ
    obtain ⟨ℓ, hlt⟩ := hexp
    have hℓ : ℓ.Prime := by
      have hne : (a i).natAbs.factorization ℓ ≠ 0 := by omega
      exact Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
    let φ : (Fin N → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin N => ℤ) i
    refine ⟨ℓ, hℓ, φ, (b i).natAbs.factorization ℓ, ?_, ?_⟩
    · have hd1 : ℓ ^ ((b i).natAbs.factorization ℓ + 1) ∣ (a i).natAbs :=
        (hℓ.pow_dvd_iff_le_factorization ha_pos).mpr hlt
      exact Int.natAbs_dvd_natAbs.mp (by simpa [φ, Int.natAbs_pow] using hd1)
    · intro hd
      have hd1 : ℓ ^ ((b i).natAbs.factorization ℓ + 1) ∣ (b i).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hd
        simpa [φ, Int.natAbs_pow] using this
      have hle := (hℓ.pow_dvd_iff_le_factorization hb_pos).mp hd1
      omega

/-- Extract the integer exponent from the `ℤᵐ⁰`-valued valuation of a unit of `K`. -/
noncomputable def valInt {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : ℤ :=
  Multiplicative.toAdd (WithZero.unzero (by
    have hx : (x : K) ≠ 0 := x.ne_zero
    exact (Valuation.ne_zero_iff (v.valuation K)).mpr hx))

lemma valInt_mul {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    valInt v (x * y) = valInt v x + valInt v y := by
  unfold valInt
  rw [← toAdd_mul]
  congr 1
  apply WithZero.coe_injective
  rw [WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero, WithZero.coe_unzero,
    Units.val_mul, map_mul]

lemma valInt_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : valInt v 1 = 0 := by
  unfold valInt
  have h : WithZero.unzero (by
      have hx : ((1 : Kˣ) : K) ≠ 0 := (1 : Kˣ).ne_zero
      exact (Valuation.ne_zero_iff (v.valuation K)).mpr hx) = (1 : Multiplicative ℤ) := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, WithZero.coe_one, Units.val_one, map_one]
  rw [h, toAdd_one]

lemma valInt_zpow {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    valInt v (x ^ n) = n * valInt v x := by
  let f : Kˣ →* Multiplicative ℤ :=
    { toFun := fun u => Multiplicative.ofAdd (valInt v u)
      map_one' := by simp [valInt_one]
      map_mul' := fun a b => by simp [valInt_mul, ofAdd_add] }
  have h := congrArg Multiplicative.toAdd (map_zpow f x n)
  simpa [f, zsmul_eq_mul] using h

lemma valInt_eq_zero_iff {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    valInt v x = 0 ↔ v.valuation K (x : K) = 1 := by
  unfold valInt
  have hne : v.valuation K (x : K) ≠ 0 := (Valuation.ne_zero_iff (v.valuation K)).mpr x.ne_zero
  constructor
  · intro h
    have h1 : WithZero.unzero hne = (1 : Multiplicative ℤ) :=
      Multiplicative.toAdd.injective (by simpa using h)
    have h2 := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h1
    simpa [WithZero.coe_unzero] using h2
  · intro h
    have h1 : WithZero.unzero hne = (1 : Multiplicative ℤ) := by
      apply WithZero.coe_injective
      simpa [WithZero.coe_unzero] using h
    rw [h1, toAdd_one]

/-- The subgroup of `S`-units of `Kˣ` for a finite set `S` of finite places. -/
def SUnitsSubgroup {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup Kˣ where
  carrier := {x : Kˣ | ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → v.valuation K (x : K) = 1}
  mul_mem' := fun ha hb v hv => by rw [Units.val_mul, map_mul, ha v hv, hb v hv, one_mul]
  one_mem' := fun v _ => by rw [Units.val_one, map_one]
  inv_mem' := fun {x} ha v hv => by
    have h1 : v.valuation K ((x⁻¹ : Kˣ) : K) * v.valuation K (x : K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [ha v hv, mul_one] at h1
    exact h1

/-- If `Ideal.span {π} = v.asIdeal ^ h`, compute `valInt w π` for all `w`. -/
lemma valInt_of_span_eq_pow {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h : ℕ) (π : 𝓞 K) (hπ0 : π ≠ 0)
    (hspan : Ideal.span {π} = v.asIdeal ^ h) :
    let uπ : Kˣ := Units.mk0 (algebraMap (𝓞 K) K π)
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hπ0)
    (valInt v uπ = -(h : ℤ)) ∧ (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → valInt w uπ = 0) := by
  intro uπ
  constructor
  · have hv : v.valuation K (uπ : K) = WithZero.exp (-(h : ℤ)) := by
      change v.valuation K (algebraMap (𝓞 K) K π) = _
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hπ0]
      congr 1
      have hmult : multiplicity v.asIdeal (Ideal.span {π}) = h := by
        have hspan_ne : Ideal.span {π} ≠ 0 := by
          rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hπ0
        rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
          (asIdeal_irreducible v) hspan_ne, hspan]
        simp [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible v)]
      simpa [neg_inj, Nat.cast_inj] using hmult
    unfold valInt
    have h1 : WithZero.unzero (by
        have hx : (uπ : K) ≠ 0 := uπ.ne_zero
        exact (Valuation.ne_zero_iff (v.valuation K)).mpr hx) = Multiplicative.ofAdd (-(h : ℤ)) := by
      apply WithZero.coe_injective
      rw [WithZero.coe_unzero, hv]
      rfl
    rw [h1, toAdd_ofAdd]
  · intro w hw
    rw [valInt_eq_zero_iff]
    change w.valuation K (algebraMap (𝓞 K) K π) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have hle : Ideal.span {π} ≤ w.asIdeal := span_le_of_mem hmem
    rw [hspan] at hle
    have hvle : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le hle
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hvle).symm)

/-- Existence of a homomorphism from `SUnitsSubgroup S` into `Fin N → ℤ` whose kernel is
precisely the roots of unity. -/
theorem exists_sUnitHom (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (N : ℕ) (Ψ : SUnitsSubgroup S → (Fin N → ℤ)),
      (∀ x y, Ψ (x * y) = Ψ x + Ψ y) ∧
      (∀ x (m : ℤ), Ψ (x ^ m) = m • Ψ x) ∧
      (∀ x, Ψ x = 0 ↔ ∃ n : ℕ, 0 < n ∧ ((x : Kˣ) : K) ^ n = 1) := by
  classical
  let h : ℕ := NumberField.classNumber K
  have hh_pos : 0 < h := NumberField.classNumber_pos K
  have hprin : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ π : 𝓞 K, π ≠ 0 ∧ Ideal.span {π} = v.asIdeal ^ h := by
    intro v
    let I0 : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
    have hpow1 : ClassGroup.mk0 (I0 ^ h) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one (x := ClassGroup.mk0 I0)
    have hpr : Submodule.IsPrincipal ((I0 ^ h : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) :=
      (ClassGroup.mk0_eq_one_iff (I0 ^ h).2).mp hpow1
    obtain ⟨π, hπ⟩ := hpr
    have hπeq : Ideal.span {π} = v.asIdeal ^ h := by
      simpa [I0] using hπ.symm
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero] at hπeq
      exact pow_ne_zero h v.ne_bot hπeq.symm
    exact ⟨π, hπ0, hπeq⟩
  choose π hπ0 hπspan using hprin
  let uπ : HeightOneSpectrum (𝓞 K) → Kˣ := fun v =>
    Units.mk0 (algebraMap (𝓞 K) K (π v))
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (hπ0 v))
  have huπ_val : ∀ v : HeightOneSpectrum (𝓞 K),
      valInt v (uπ v) = -(h : ℤ) ∧ ∀ w, w ≠ v → valInt w (uπ v) = 0 :=
    fun v => valInt_of_span_eq_pow v h (π v) (hπ0 v) (hπspan v)
  let uK : SUnitsSubgroup S →* Kˣ :=
    { toFun := fun x => (x : Kˣ) ^ h * ∏ v ∈ S, (uπ v) ^ (valInt v x)
      map_one' := by simp [valInt_one]
      map_mul' := fun x y => by
        simp only [Subgroup.coe_mul, mul_pow, valInt_mul, zpow_add, Finset.prod_mul_distrib]
        rw [mul_mul_mul_comm] }
  have huK_val : ∀ (x : SUnitsSubgroup S) (w : HeightOneSpectrum (𝓞 K)),
      w.valuation K (uK x : K) = 1 := by
    intro x w
    rw [← valInt_eq_zero_iff]
    have hprod : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        valInt w (∏ v ∈ T, (uπ v) ^ (valInt v x)) =
        ∑ v ∈ T, valInt v x * valInt w (uπ v) := fun T => by
      induction T using Finset.induction_on with
      | empty => simp [valInt_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, valInt_mul, valInt_zpow, ih]
    change valInt w ((x : Kˣ) ^ h * ∏ v ∈ S, (uπ v) ^ (valInt v x)) = 0
    rw [valInt_mul, show (x : Kˣ) ^ h = (x : Kˣ) ^ (h : ℤ) from (zpow_natCast _ _).symm,
      valInt_zpow, hprod S]
    by_cases hw : w ∈ S
    · rw [Finset.sum_eq_single w]
      · rw [(huπ_val w).1]; ring
      · intro v _ hvw; rw [(huπ_val v).2 w hvw.symm, mul_zero]
      · intro h'; exact absurd hw h'
    · have hwx : valInt w x = 0 := (valInt_eq_zero_iff w x).mpr (x.2 w hw)
      rw [hwx, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun v hv => by
        have hvw : w ≠ v := fun heq => hw (heq ▸ hv)
        rw [(huπ_val v).2 w hvw, mul_zero]
  have huO_exists : ∀ x : SUnitsSubgroup S,
      ∃ u : (𝓞 K)ˣ, algebraMap (𝓞 K) K (u : 𝓞 K) = (uK x : K) := by
    intro x
    have hle1 : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (uK x : K) ≤ 1 :=
      fun w => (huK_val x w).le
    have hle2 : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((uK x)⁻¹ : Kˣ) ≤ 1 := by
      intro w
      have : w.valuation K (((uK x)⁻¹ : Kˣ) : K) * w.valuation K (uK x : K) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [huK_val x w, mul_one] at this
      exact this.le
    obtain ⟨a, ha⟩ := RingHom.mem_range.mp (HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hle1)
    obtain ⟨b, hb⟩ := RingHom.mem_range.mp (HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hle2)
    have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K (by
      rw [map_mul, map_one, ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  choose uO huO using huO_exists
  have huO_mul : ∀ x y, uO (x * y) = uO x * uO y := fun x y => by
    apply Units.ext
    apply IsFractionRing.injective (𝓞 K) K
    rw [Units.val_mul, map_mul, huO, huO, huO, map_mul, Units.val_mul]
  let uOHom : SUnitsSubgroup S →* (𝓞 K)ˣ :=
    { toFun := uO
      map_one' := Units.ext <| IsFractionRing.injective (𝓞 K) K (by rw [huO, map_one]; rfl)
      map_mul' := huO_mul }
  let r := NumberField.Units.rank K
  let eFin : Fin r ⊕ S ≃ Fin (r + S.card) :=
    (Equiv.sumCongr (Equiv.refl (Fin r)) (Fintype.equivFinOfCardEq (Fintype.card_coe S))).trans
      finSumFinEquiv
  have hdir : ∀ u : (𝓞 K)ˣ, ∃ ζe : NumberField.Units.torsion K × (Fin r → ℤ),
      u = ζe.1 * ∏ i, (NumberField.Units.fundSystem K i) ^ (ζe.2 i) :=
    fun u => (NumberField.Units.exist_unique_eq_mul_prod K u).exists
  choose unitPair hunitPair using hdir
  let unitExp : (𝓞 K)ˣ → (Fin r → ℤ) := fun u => (unitPair u).2
  have hunitExp_mul : ∀ u v : (𝓞 K)ˣ, unitExp (u * v) = unitExp u + unitExp v := by
    intro u v
    have h1 : u * v = ((unitPair u).1 * (unitPair v).1 : NumberField.Units.torsion K) *
        ∏ i, (NumberField.Units.fundSystem K i) ^ ((unitExp u + unitExp v) i) := by
      have hu := hunitPair u
      have hv := hunitPair v
      conv_lhs => rw [hu, hv]
      simp only [Subgroup.coe_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, unitExp]
      rw [mul_mul_mul_comm]
    have huniq := (NumberField.Units.exist_unique_eq_mul_prod K (u * v)).unique
      (y₂ := ((unitPair u).1 * (unitPair v).1, unitExp u + unitExp v))
      (hunitPair (u * v)) h1
    exact congrArg Prod.snd huniq
  have hunitExp_one : unitExp 1 = 0 := by
    have h1 : (1 : (𝓞 K)ˣ) = (1 : NumberField.Units.torsion K) *
        ∏ i, (NumberField.Units.fundSystem K i) ^ ((0 : Fin r → ℤ) i) := by simp
    have huniq := (NumberField.Units.exist_unique_eq_mul_prod K 1).unique (y₂ := (1, 0)) (hunitPair 1) h1
    exact congrArg Prod.snd huniq
  let Ψ0 : SUnitsSubgroup S → (Fin r ⊕ S → ℤ) := fun x s =>
    match s with
    | Sum.inl i => unitExp (uOHom x) i
    | Sum.inr v => valInt v.1 x
  let Ψ : SUnitsSubgroup S → (Fin (r + S.card) → ℤ) := fun x k => Ψ0 x (eFin.symm k)
  have hΨ_mul : ∀ x y, Ψ (x * y) = Ψ x + Ψ y := by
    intro x y
    ext k
    simp only [Ψ, Pi.add_apply]
    cases eFin.symm k with
    | inl i =>
      simp only [Ψ0, map_mul, hunitExp_mul, Pi.add_apply]
    | inr v =>
      simp only [Ψ0, Subgroup.coe_mul, valInt_mul]
  have hΨ_zpow : ∀ x (m : ℤ), Ψ (x ^ m) = m • Ψ x := by
    let f : SUnitsSubgroup S →* Multiplicative (Fin (r + S.card) → ℤ) :=
      { toFun := fun x => Multiplicative.ofAdd (Ψ x)
        map_one' := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, toAdd_one]
          ext k
          simp only [Ψ, Pi.zero_apply]
          cases eFin.symm k with
          | inl i => simp [Ψ0, hunitExp_one]
          | inr v => simp [Ψ0, valInt_one]
        map_mul' := fun x y => by simp [hΨ_mul, ofAdd_add] }
    intro x m
    have := congrArg Multiplicative.toAdd (map_zpow f x m)
    simpa [f] using this
  refine ⟨r + S.card, Ψ, hΨ_mul, hΨ_zpow, fun x => ⟨?_, ?_⟩⟩
  · intro h0
    have h0' : ∀ s, Ψ0 x s = 0 := fun s => by
      have := congrFun h0 (eFin s)
      simpa [Ψ] using this
    have hv0 : ∀ v ∈ S, valInt v x = 0 := fun v hv => h0' (Sum.inr ⟨v, hv⟩)
    have hprod1 : (∏ v ∈ S, (uπ v) ^ (valInt v x)) = 1 :=
      Finset.prod_eq_one fun v hv => by rw [hv0 v hv, zpow_zero]
    have huKx : uK x = (x : Kˣ) ^ h := by
      change (x : Kˣ) ^ h * ∏ v ∈ S, (uπ v) ^ (valInt v x) = (x : Kˣ) ^ h
      rw [hprod1, mul_one]
    have hexp0 : unitExp (uOHom x) = 0 := funext fun i => h0' (Sum.inl i)
    have htors : uOHom x ∈ NumberField.Units.torsion K := by
      have hu := hunitPair (uOHom x)
      have hpr1 : (∏ i, (NumberField.Units.fundSystem K i) ^ ((unitPair (uOHom x)).2 i)) = 1 :=
        Finset.prod_eq_one fun i _ => by
          change (NumberField.Units.fundSystem K i) ^ (unitExp (uOHom x) i) = 1
          rw [hexp0, Pi.zero_apply, zpow_zero]
      rw [hpr1, mul_one] at hu
      rw [hu]
      exact (unitPair (uOHom x)).1.2
    have hfin : IsOfFinOrder (uOHom x) := htors
    obtain ⟨m, hm_pos, hm1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine ⟨h * m, Nat.mul_pos hh_pos hm_pos, ?_⟩
    rw [pow_mul]
    have hxh : ((x : Kˣ) : K) ^ h = algebraMap (𝓞 K) K ((uOHom x : (𝓞 K)ˣ) : 𝓞 K) := by
      change ((x : Kˣ) : K) ^ h = algebraMap (𝓞 K) K ((uO x : (𝓞 K)ˣ) : 𝓞 K)
      rw [huO x, huKx, Units.val_pow_eq_pow_val]
    rw [hxh, ← map_pow, ← Units.val_pow_eq_pow_val, hm1, Units.val_one, map_one]
  · rintro ⟨n, hn_pos, hn1⟩
    have hxpow : x ^ (n : ℤ) = 1 := by
      apply Subtype.ext
      apply Units.ext
      rw [Subgroup.coe_zpow, zpow_natCast, Units.val_pow_eq_pow_val, hn1]
      rfl
    have h1 : (n : ℤ) • Ψ x = 0 := by
      rw [← hΨ_zpow, hxpow]
      have := hΨ_zpow 1 0
      simpa using this
    ext k
    have hk := congrFun h1 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_left (Int.natCast_ne_zero.mpr hn_pos.ne')

end Section1

/-! ## Section 2: Cyclic Kummer Lemma and Cyclotomic Galois Descent -/

section Section2

/-- In the algebraic closure of a characteristic-zero field, primitive `q`-th roots of unity exist
for every `q > 0`. -/
lemma exists_isPrimitiveRoot_algClosure (K : Type*) [Field K] [CharZero K]
    {q : ℕ} (hq : 0 < q) :
    ∃ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ q := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have hsep : (X ^ q - 1 : (AlgebraicClosure K)[X]).Separable :=
    Polynomial.separable_X_pow_sub_C _ (by exact_mod_cast hq.ne') one_ne_zero
  have hsplit : (X ^ q - 1 : (AlgebraicClosure K)[X]).Splits := IsAlgClosed.splits _
  have hnd : (X ^ q - 1 : (AlgebraicClosure K)[X]).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hdeg : (X ^ q - 1 : (AlgebraicClosure K)[X]).natDegree = q :=
    Polynomial.natDegree_X_pow_sub_C
  have hrc : (X ^ q - 1 : (AlgebraicClosure K)[X]).roots.card = q := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]
  have hnth : (Polynomial.nthRoots q (1 : AlgebraicClosure K)).card = q := by
    simpa [Polynomial.nthRoots] using hrc
  have hnd_nth : (Polynomial.nthRoots q (1 : AlgebraicClosure K)).Nodup := by
    simpa [Polynomial.nthRoots] using hnd
  have hcard : Nat.card (rootsOfUnity q (AlgebraicClosure K)) = q := by
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots (k := q) (R := AlgebraicClosure K))]
    have heq : {x // x ∈ Polynomial.nthRoots q (1 : AlgebraicClosure K)} ≃
        (Polynomial.nthRoots q (1 : AlgebraicClosure K)).toFinset :=
      Equiv.subtypeEquivRight fun x => (Multiset.mem_toFinset).symm
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup hnd_nth, hnth]
  exact (card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot (R := AlgebraicClosure K)).mp hcard

/-- If `F` contains a primitive `q`-th root of unity and `α_r^q = α ∈ Fˣ`, then
`E = F(α_r)` is finite Galois over `F` and `σ ↦ σ(α_r)/α_r` embeds `Gal(E/F)` into `μ_q(F)`. -/
lemma kummer_galois_cyclic {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    {q : ℕ} (hq : 0 < q) {ζ : F} (hζ : IsPrimitiveRoot ζ q)
    {α : F} (hα : α ≠ 0) {α_r : Ω} (hα_r : α_r ^ q = algebraMap F Ω α) :
    let E : IntermediateField F Ω := IntermediateField.adjoin F {α_r}
    FiniteDimensional F E ∧ IsGalois F E ∧
      ∃ σ₀ : E ≃ₐ[F] E, ∀ σ : E ≃ₐ[F] E, ∃ k : ℕ, σ = σ₀ ^ k := by
  intro E
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have hint : IsIntegral F α_r := by
    refine ⟨X ^ q - C α, Polynomial.monic_X_pow_sub_C α hq.ne', ?_⟩
    simp [hα_r]
  have hfd : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact hint
  have hαr_mem : α_r ∈ E := IntermediateField.subset_adjoin F {α_r} (Set.mem_singleton α_r)
  let αE : E := ⟨α_r, hαr_mem⟩
  have hαE_pow : αE ^ q = algebraMap F E α := by
    apply Subtype.ext
    simpa [αE] using hα_r
  have hαE_ne : αE ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne'] at hαE_pow
    exact hα ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hαE_pow.symm)
  have hsplit_E : IsSplittingField F E (X ^ q - C α) := by
    constructor
    · rw [Polynomial.splits_iff_card_roots]
      have hsub : (Finset.univ.image (fun j : Fin q => algebraMap F E (ζ ^ (j : ℕ)) * αE)).val ⊆
          (Polynomial.map (algebraMap F E) (X ^ q - C α)).roots := by
        intro r hr
        rw [Finset.mem_val, Finset.mem_image] at hr
        obtain ⟨j, _, rfl⟩ := hr
        rw [Polynomial.mem_roots (Polynomial.Monic.ne_zero (by
          simpa using (Polynomial.monic_X_pow_sub_C α hq.ne').map (algebraMap F E)))]
        simp [Polynomial.IsRoot, mul_pow, ← map_pow, hαE_pow, pow_right_comm, hζ.pow_eq_one]
      have hinj : Function.Injective (fun j : Fin q => algebraMap F E (ζ ^ (j : ℕ)) * αE) := by
        intro i j hij
        have h1 := mul_right_cancel₀ hαE_ne hij
        have h2 := (algebraMap F E).injective h1
        exact Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr j.2) h2)
      have hcard_le : q ≤ (Polynomial.map (algebraMap F E) (X ^ q - C α)).roots.card := by
        calc q = (Finset.univ : Finset (Fin q)).card := (Fintype.card_fin q).symm
          _ = (Finset.univ.image (fun j : Fin q => algebraMap F E (ζ ^ (j : ℕ)) * αE)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Polynomial.map (algebraMap F E) (X ^ q - C α)).roots.card :=
              Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      have hle_deg : (Polynomial.map (algebraMap F E) (X ^ q - C α)).roots.card ≤
          (Polynomial.map (algebraMap F E) (X ^ q - C α)).natDegree :=
        Polynomial.card_roots' _
      have hdeg : (Polynomial.map (algebraMap F E) (X ^ q - C α)).natDegree = q := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective,
          Polynomial.natDegree_X_pow_sub_C]
      omega
    · rw [eq_top_iff]
      intro x _
      have hroot_mem : αE ∈ (X ^ q - C α : F[X]).rootSet E := by
        rw [Polynomial.mem_rootSet]
        refine ⟨(Polynomial.monic_X_pow_sub_C α hq.ne').ne_zero, ?_⟩
        simp [hαE_pow]
      have hsub : Algebra.adjoin F ({αE} : Set E) ≤
          Algebra.adjoin F ((X ^ q - C α : F[X]).rootSet E) := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact Algebra.subset_adjoin hroot_mem
      exact hsub (mem_algebra_adjoin_singleton_of_integral hint x)
  have hgal : IsGalois F E := IsGalois.of_separable_splitting_field (p := X ^ q - C α)
    (Polynomial.separable_X_pow_sub_C _ (by exact_mod_cast hq.ne') hα)
  have hkum : ∀ σ : E ≃ₐ[F] E, ∃ u : rootsOfUnity q F, algebraMap F E ((u : Fˣ) : F) = σ αE / αE := by
    intro σ
    have hpow : (σ αE / αE) ^ q = 1 := by
      rw [div_pow, ← map_pow, hαE_pow, σ.commutes, div_self (by
        exact (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hα)]
    have hζE : IsPrimitiveRoot (algebraMap F E ζ) q :=
      hζ.map_of_injective (algebraMap F E).injective
    obtain ⟨j, -, hj⟩ := hζE.eq_pow_of_pow_eq_one hpow
    have hzu : IsUnit (ζ ^ j) := (hζ.isUnit hq.ne').pow j
    let u : rootsOfUnity q F := ⟨hzu.unit, by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp [pow_right_comm, hζ.pow_eq_one]⟩
    refine ⟨u, ?_⟩
    simpa [u, map_pow] using hj
  choose χ hχ using hkum
  let χHom : (E ≃ₐ[F] E) →* rootsOfUnity q F :=
    { toFun := χ
      map_one' := by
        apply Subtype.ext; apply Units.ext
        apply (algebraMap F E).injective
        rw [hχ 1, AlgEquiv.one_apply, div_self hαE_ne, Subgroup.coe_one, Units.val_one, map_one]
      map_mul' := fun σ τ => by
        apply Subtype.ext; apply Units.ext
        apply (algebraMap F E).injective
        rw [Subgroup.coe_mul, Units.val_mul, map_mul, hχ (σ * τ), hχ σ, hχ τ]
        have hτ : τ αE = algebraMap F E ((χ τ : Fˣ) : F) * αE := by
          rw [hχ τ, div_mul_cancel₀ _ hαE_ne]
        calc (σ * τ) αE / αE = σ (τ αE) / αE := rfl
          _ = σ (algebraMap F E ((χ τ : Fˣ) : F) * αE) / αE := by rw [hτ]
          _ = (algebraMap F E ((χ τ : Fˣ) : F) * σ αE) / αE := by rw [map_mul, σ.commutes]
          _ = (σ αE / αE) * algebraMap F E ((χ τ : Fˣ) : F) := by ring
          _ = (σ αE / αE) * (τ αE / αE) := by rw [hχ τ] }
  have hχ_inj : Function.Injective χHom := by
    intro σ τ hst
    have hαeq : σ αE = τ αE := by
      have h1 : σ αE / αE = τ αE / αE := by
        rw [← hχ σ, ← hχ τ]; exact congrArg (fun u : rootsOfUnity q F => algebraMap F E ((u : Fˣ) : F)) hst
      exact div_left_inj' hαE_ne |>.mp h1
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext
    intro y
    have hy : y ∈ Algebra.adjoin F ({αE} : Set E) := mem_algebra_adjoin_singleton_of_integral hint y
    refine Algebra.adjoin_induction (p := fun z _ => σ z = τ z) ?_ ?_ ?_ ?_ hy
    · intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hαeq
    · intro c; rw [σ.commutes, τ.commutes]
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  have hcyc_roots : IsCyclic (rootsOfUnity q F) := inferInstance
  have hcyc_range : IsCyclic χHom.range := inferInstance
  have hcyc_gal : IsCyclic (E ≃ₐ[F] E) :=
    let e := MulEquiv.ofBijective χHom.rangeRestrict ⟨fun a b h => hχ_inj (congrArg Subtype.val h),
      χHom.rangeRestrict_surjective⟩
    isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨σ₀, hσ₀⟩ := hcyc_gal
  refine ⟨hfd, hgal, σ₀, fun σ => ?_⟩
  obtain ⟨z, hz⟩ := hσ₀ σ
  have hord : 0 < orderOf σ₀ := orderOf_pos σ₀
  let k : ℕ := (z % (orderOf σ₀ : ℤ)).toNat
  refine ⟨k, ?_⟩
  rw [← hz]
  have hmod : σ₀ ^ z = σ₀ ^ (k : ℤ) := by
    rw [show (k : ℤ) = z % (orderOf σ₀ : ℤ) from Int.toNat_of_nonneg
      (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord.ne'))]
    rw [zpow_eq_zpow_iff_modEq, orderOf_eq_orderOf_iff.mpr (fun _ => Iff.rfl)]
    exact (Int.mod_modEq z (orderOf σ₀)).symm
  simpa using hmod

/-- Cyclic Kummer power lemma: if `ζ_q ∈ F`, `α_r^q = α ∈ Fˣ`, and `γ ∈ F(α_r)` satisfies
`γ^q = β ∈ Fˣ`, then `β = α^m * δ^q` for some `m : ℕ` and `δ ∈ F`. -/
lemma kummer_cyclic_power {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    {q : ℕ} (hq : 0 < q) {ζ : F} (hζ : IsPrimitiveRoot ζ q)
    {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0)
    {α_r γ : Ω} (hα_r : α_r ^ q = algebraMap F Ω α) (hγ_pow : γ ^ q = algebraMap F Ω β)
    (hγ_mem : γ ∈ IntermediateField.adjoin F ({α_r} : Set Ω)) :
    ∃ (m : ℕ) (δ : F), β = α ^ m * δ ^ q := by
  have : NeZero q := ⟨hq.ne'⟩
  let E : IntermediateField F Ω := IntermediateField.adjoin F {α_r}
  obtain ⟨hfd, hgal, σ₀, hσ₀⟩ := kummer_galois_cyclic hq hζ hα hα_r
  have := hfd
  have := hgal
  let αE : E := ⟨α_r, IntermediateField.subset_adjoin F {α_r} (Set.mem_singleton α_r)⟩
  let γE : E := ⟨γ, hγ_mem⟩
  have hαE_pow : αE ^ q = algebraMap F E α := Subtype.ext (by simpa [αE] using hα_r)
  have hγE_pow : γE ^ q = algebraMap F E β := Subtype.ext (by simpa [γE] using hγ_pow)
  have hαE_ne : αE ≠ 0 := fun h0 => by
    rw [h0, zero_pow hq.ne'] at hαE_pow
    exact hα ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hαE_pow.symm)
  have hγE_ne : γE ≠ 0 := fun h0 => by
    rw [h0, zero_pow hq.ne'] at hγE_pow
    exact hβ ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hγE_pow.symm)
  let η : E := σ₀ αE / αE
  let ξ : E := σ₀ γE / γE
  have hη_pow : η ^ q = 1 := by
    rw [div_pow, ← map_pow, hαE_pow, σ₀.commutes,
      div_self ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hα)]
  have hξ_pow : ξ ^ q = 1 := by
    rw [div_pow, ← map_pow, hγE_pow, σ₀.commutes,
      div_self ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hβ)]
  have hη_in_F : ∃ η₀ : F, algebraMap F E η₀ = η := by
    have hζE := hζ.map_of_injective (algebraMap F E).injective
    obtain ⟨j, -, hj⟩ := hζE.eq_pow_of_pow_eq_one hη_pow
    exact ⟨ζ ^ j, by simpa [map_pow] using hj⟩
  have hξ_in_F : ∃ ξ₀ : F, algebraMap F E ξ₀ = ξ := by
    have hζE := hζ.map_of_injective (algebraMap F E).injective
    obtain ⟨j, -, hj⟩ := hζE.eq_pow_of_pow_eq_one hξ_pow
    exact ⟨ζ ^ j, by simpa [map_pow] using hj⟩
  obtain ⟨η₀, hη₀⟩ := hη_in_F
  obtain ⟨ξ₀, hξ₀⟩ := hξ_in_F
  have hη_ord : orderOf η = orderOf σ₀ := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hpow_σ : ∀ n : ℕ, (σ₀ ^ n) αE = η ^ n * αE := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, ← hη₀, map_pow, σ₀.commutes, hη₀]
          have h1 : σ₀ αE = η * αE := (div_mul_cancel₀ _ hαE_ne).symm
          rw [h1, pow_succ']; ring
      have h1 := hpow_σ (orderOf σ₀)
      rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at h1
      exact mul_right_cancel₀ hαE_ne (h1.symm.trans (one_mul αE).symm)
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hpow_σ : ∀ n : ℕ, (σ₀ ^ n) αE = η ^ n * αE := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, ← hη₀, map_pow, σ₀.commutes, hη₀]
          have h1 : σ₀ αE = η * αE := (div_mul_cancel₀ _ hαE_ne).symm
          rw [h1, pow_succ']; ring
      have hfix : (σ₀ ^ orderOf η) αE = αE := by
        rw [hpow_σ, pow_orderOf_eq_one, one_mul]
      apply AlgEquiv.coe_toAlgHom_injective
      apply AlgHom.ext
      intro y
      have hint : IsIntegral F α_r := ⟨X ^ q - C α, Polynomial.monic_X_pow_sub_C α hq.ne', by simp [hα_r]⟩
      have hy : y ∈ Algebra.adjoin F ({αE} : Set E) := mem_algebra_adjoin_singleton_of_integral hint y
      refine Algebra.adjoin_induction (p := fun z _ => (σ₀ ^ orderOf η) z = z) ?_ ?_ ?_ ?_ hy
      · intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hfix
      · intro c; exact (σ₀ ^ orderOf η).commutes c
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]
  have hξ_ord_dvd : orderOf ξ ∣ orderOf σ₀ := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hpow_σ : ∀ n : ℕ, (σ₀ ^ n) γE = ξ ^ n * γE := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, ← hξ₀, map_pow, σ₀.commutes, hξ₀]
        have h1 : σ₀ γE = ξ * γE := (div_mul_cancel₀ _ hγE_ne).symm
        rw [h1, pow_succ']; ring
    have h1 := hpow_σ (orderOf σ₀)
    rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at h1
    exact mul_right_cancel₀ hγE_ne (h1.symm.trans (one_mul γE).symm)
  have hη_prim : IsPrimitiveRoot η (orderOf σ₀) := by
    rw [← hη_ord]
    exact IsPrimitiveRoot.orderOf η
  have hξ_pow_ord : ξ ^ (orderOf σ₀) = 1 := orderOf_dvd_iff_pow_eq_one.mp hξ_ord_dvd
  have : NeZero (orderOf σ₀) := ⟨(orderOf_pos σ₀).ne'⟩
  obtain ⟨m, -, hm⟩ := hη_prim.eq_pow_of_pow_eq_one hξ_pow_ord
  let δE : E := γE / (αE ^ m)
  have hδE_fix : ∀ σ : E ≃ₐ[F] E, σ δE = δE := by
    have hfix0 : σ₀ δE = δE := by
      have hσα : σ₀ αE = η * αE := (div_mul_cancel₀ _ hαE_ne).symm
      have hσγ : σ₀ γE = ξ * γE := (div_mul_cancel₀ _ hγE_ne).symm
      show σ₀ (γE / αE ^ m) = γE / αE ^ m
      rw [map_div₀, map_pow, hσγ, hσα, mul_pow, ← hm]
      have hη_ne : η ≠ 0 := fun h0 => by
        rw [h0, zero_pow hq.ne'] at hη_pow; exact zero_ne_one hη_pow
      field_simp [pow_ne_zero m hη_ne, pow_ne_zero m hαE_ne]
    intro σ
    obtain ⟨k, rfl⟩ := hσ₀ σ
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix0]
  have hδ_bot : δE ∈ (⊥ : IntermediateField F E) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F E)]
    intro ⟨σ, _⟩
    exact hδE_fix σ
  obtain ⟨δ, hδ⟩ := IntermediateField.mem_bot.mp hδ_bot
  refine ⟨m, δ, ?_⟩
  apply (algebraMap F E).injective
  rw [map_mul, map_pow, map_pow, hδ, ← hαE_pow, ← hγE_pow]
  show γE ^ q = (αE ^ q) ^ m * (γE / αE ^ m) ^ q
  rw [div_pow, ← pow_mul, mul_comm q m, pow_mul, mul_div_cancel₀ _ (pow_ne_zero q (pow_ne_zero m hαE_ne))]

/-- Cyclotomic Galois descent: for any number field `K`, prime `ℓ`, `M_ℓ = (1 + ℓ)^(D!) - 1 > 0`,
and `1 ≤ e`, `j ≤ e`, if `x ∈ Kˣ` becomes an `ℓ^j`-th power in `K(ζ_{ℓ^e})`, then
`x ^ M_ℓ` is ALREADY an `ℓ^j`-th power in `K`. -/
lemma cyclotomic_descent (K : Type) [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {e j : ℕ} (_ : 1 ≤ e) (hje : j ≤ e)
    {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ (ℓ ^ e))
    {x : K} (hx : x ≠ 0)
    (hpow : ∃ δ ∈ IntermediateField.adjoin K ({ζ} : Set (AlgebraicClosure K)),
      δ ^ (ℓ ^ j) = algebraMap K (AlgebraicClosure K) x) :
    ∃ y : K, y ^ (ℓ ^ j) = x ^ ((1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1) := by
  classical
  let q := ℓ ^ e
  have hq_pos : 0 < q := pow_pos hℓ.pos e
  have : NeZero q := ⟨hq_pos.ne'⟩
  let L : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {ζ}
  have hint_ζ : IsIntegral K ζ := ⟨X ^ q - 1, Polynomial.monic_X_pow_sub_C _ hq_pos.ne', by
    simp [q, hζ.pow_eq_one]⟩
  have hfd_KL : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hint_ζ
  have hnf_L : NumberField L := NumberField.of_module_finite K L
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin K {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL q := by
    have hinj : Function.Injective (L.val : L →+* AlgebraicClosure K) := Subtype.val_injective
    exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ
  have hgal_KL : IsGalois K L := by
    have hsplit : IsSplittingField K L (X ^ q - 1) := by
      constructor
      · rw [Polynomial.splits_iff_card_roots]
        have hsub : (Finset.univ.image (fun i : Fin q => ζL ^ (i : ℕ))).val ⊆
            (Polynomial.map (algebraMap K L) (X ^ q - 1)).roots := by
          intro r hr
          rw [Finset.mem_val, Finset.mem_image] at hr
          obtain ⟨i, _, rfl⟩ := hr
          rw [Polynomial.mem_roots (Polynomial.Monic.ne_zero (by
            simpa using (Polynomial.monic_X_pow_sub_C (1 : K) hq_pos.ne').map (algebraMap K L)))]
          simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, pow_right_comm _ _ q, hζL.pow_eq_one, one_pow, sub_self]
        have hinj : Function.Injective (fun i : Fin q => ζL ^ (i : ℕ)) :=
          fun a b hab => Fin.ext (hζL.injOn_pow (Finset.mem_range.mpr a.2) (Finset.mem_range.mpr b.2) hab)
        have hle1 : q ≤ (Polynomial.map (algebraMap K L) (X ^ q - 1)).roots.card := by
          calc q = (Finset.univ : Finset (Fin q)).card := (Fintype.card_fin q).symm
            _ = (Finset.univ.image (fun i : Fin q => ζL ^ (i : ℕ))).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ _ := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
        have hle2 : (Polynomial.map (algebraMap K L) (X ^ q - 1)).roots.card ≤
            (Polynomial.map (algebraMap K L) (X ^ q - 1)).natDegree := Polynomial.card_roots' _
        have hdeg : (Polynomial.map (algebraMap K L) (X ^ q - 1)).natDegree = q := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective,
            show (X ^ q - 1 : K[X]) = X ^ q - C 1 by simp,
            Polynomial.natDegree_X_pow_sub_C]
        omega
      · rw [eq_top_iff]
        intro z _
        have hz : z ∈ Algebra.adjoin K ({ζL} : Set L) :=
          mem_algebra_adjoin_singleton_of_integral hint_ζ z
        refine (Algebra.adjoin_le_iff.mpr ?_) hz
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        exact Algebra.subset_adjoin (by
          rw [Polynomial.mem_rootSet]
          refine ⟨(Polynomial.monic_X_pow_sub_C (1 : K) hq_pos.ne').ne_zero, ?_⟩
          simp [hζL.pow_eq_one])
    exact IsGalois.of_separable_splitting_field (p := X ^ q - 1)
      (Polynomial.separable_X_pow_sub_C _ (by exact_mod_cast hq_pos.ne') one_ne_zero)
  have := hgal_KL
  -- Embed Gal(L/K) into (ZMod q)ˣ via hζL.autToPow K
  let autMap : (L ≃ₐ[K] L) →* (ZMod q)ˣ := hζL.autToPow K
  have haut_inj : Function.Injective autMap := by
    intro σ τ hst
    have hζeq : σ ζL = τ ζL := by
      rw [← hζL.autToPow_spec K σ, ← hζL.autToPow_spec K τ, hst]
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext
    intro z
    have hz : z ∈ Algebra.adjoin K ({ζL} : Set L) := mem_algebra_adjoin_singleton_of_integral hint_ζ z
    refine Algebra.adjoin_induction (p := fun w _ => σ w = τ w) ?_ ?_ ?_ ?_ hz
    · intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hζeq
    · intro c; rw [σ.commutes, τ.commutes]
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  -- Index of autMap.range in (ZMod q)ˣ is ≤ D = finrank ℚ K
  let D := Module.finrank ℚ K
  let Qζ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζL}
  have hQζ_deg : Module.finrank ℚ Qζ = Nat.totient q := by
    have hirr : Irreducible (Polynomial.cyclotomic q ℚ) := Polynomial.cyclotomic.irreducible_rat hq_pos
    have hmin : minpoly ℚ ζL = Polynomial.cyclotomic q ℚ :=
      (hζL.minpoly_eq_cyclotomic_of_irreducible hirr).symm
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ ζL), hmin,
      Polynomial.natDegree_cyclotomic]
  have hL_deg : Module.finrank ℚ L = D * Module.finrank K L :=
    (Module.finrank_mul_finrank ℚ K L).symm
  have hQζ_dvd : Nat.totient q ∣ D * Module.finrank K L := by
    rw [← hQζ_deg, ← hL_deg]
    exact ⟨Module.finrank Qζ L, (Module.finrank_mul_finrank ℚ Qζ L).symm⟩
  have hcard_gal : Nat.card (L ≃ₐ[K] L) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hcard_range : Nat.card autMap.range = Module.finrank K L := by
    rw [← hcard_gal]
    exact (Nat.card_congr (Equiv.ofBijective autMap.rangeRestrict
      ⟨fun a b h => haut_inj (congrArg Subtype.val h), autMap.rangeRestrict_surjective⟩)).symm
  have hcard_zmod : Nat.card (ZMod q)ˣ = Nat.totient q := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hind_mul : autMap.range.index * Module.finrank K L = Nat.totient q := by
    rw [← hcard_range, ← hcard_zmod]
    exact Subgroup.index_mul_card autMap.range
  have hind_le : autMap.range.index ≤ D := by
    obtain ⟨c, hc⟩ := hQζ_dvd
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    have h1 : autMap.range.index * Module.finrank K L ≤ D * Module.finrank K L := by
      rw [hind_mul]
      have hpos_c : 0 < Module.finrank Qζ L := Module.finrank_pos
      have htot_le : Nat.totient q ≤ D * Module.finrank K L := by
        rw [← hQζ_deg, ← hL_deg]
        calc Module.finrank ℚ Qζ = Module.finrank ℚ Qζ * 1 := (mul_one _).symm
          _ ≤ Module.finrank ℚ Qζ * Module.finrank Qζ L := Nat.mul_le_mul_left _ hpos_c
          _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ Qζ L
      exact htot_le
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hind_dvd : autMap.range.index ∣ D.factorial :=
    Nat.dvd_factorial (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hind_le
  -- Construct u = (1 + ℓ) ∈ (ZMod q)ˣ, then u^(D!) ∈ autMap.range
  have hcop : Nat.Coprime (1 + ℓ) q := by
    refine Nat.Coprime.pow_right e ?_
    have : Nat.Coprime (1 + ℓ) ℓ := by simp
    exact this
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime (1 + ℓ) hcop
  have hu_mem : u ^ D.factorial ∈ autMap.range := by
    obtain ⟨t, ht⟩ := hind_dvd
    rw [ht, pow_mul]
    have hq_one : (QuotientGroup.mk (s := autMap.range) u) ^ autMap.range.index = 1 := by
      have : Finite ((ZMod q)ˣ ⧸ autMap.range) := inferInstance
      have hcard_q : Nat.card ((ZMod q)ˣ ⧸ autMap.range) = autMap.range.index := rfl
      rw [← hcard_q, ← Fintype.card_eq_nat_card]
      exact pow_card_eq_one
    have hu_ind : u ^ autMap.range.index ∈ autMap.range := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact hq_one
    exact Subgroup.pow_mem autMap.range hu_ind t
  obtain ⟨τ, hτ⟩ := hu_mem
  let M : ℕ := (1 + ℓ) ^ D.factorial - 1
  have hM_add : 1 + M = (1 + ℓ) ^ D.factorial := by
    have h1 : 1 ≤ (1 + ℓ) ^ D.factorial := Nat.one_le_pow _ _ (by omega)
    omega
  have hτ_ζ : τ ζL = ζL ^ (1 + M) := by
    have hspec := (hζL.autToPow_spec K τ).symm
    rw [show hζL.autToPow K τ = u ^ D.factorial from hτ] at hspec
    rw [hspec]
    have hval : ((u ^ D.factorial : (ZMod q)ˣ) : ZMod q) = ((1 + M : ℕ) : ZMod q) := by
      rw [Units.val_pow_eq_pow_val, hM_add]
      simp [u, ZMod.coe_unitOfCoprime, Nat.cast_pow]
    rw [hval]
    have hmod : (1 + M) % q = (((1 + M : ℕ) : ZMod q).val) := (ZMod.val_natCast (n := q) (1 + M)).symm
    rw [← hmod]
    have hdiv := Nat.div_add_mod (1 + M) q
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hζL.pow_eq_one, one_pow, one_mul]
  have hτ_root : ∀ η : L, η ^ (ℓ ^ j) = 1 → τ η = η ^ (1 + M) := by
    intro η hη
    have hηq : η ^ q = 1 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hje
      show η ^ (ℓ ^ e) = 1
      rw [hr, pow_add, pow_mul, hη, one_pow]
    obtain ⟨c, -, hc⟩ := hζL.eq_pow_of_pow_eq_one hηq
    rw [← hc, map_pow, hτ_ζ, ← pow_mul, mul_comm, pow_mul]
  -- 6-line abelian Galois descent!
  obtain ⟨δ, hδ_mem, hδ_pow⟩ := hpow
  let δL : L := ⟨δ, hδ_mem⟩
  have hδL_pow : δL ^ (ℓ ^ j) = algebraMap K L x := Subtype.ext (by simpa [δL] using hδ_pow)
  have hδL_ne : δL ≠ 0 := fun h0 => by
    rw [h0, zero_pow (pow_ne_zero j hℓ.ne_zero)] at hδL_pow
    exact hx ((map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).mp hδL_pow.symm)
  let ξ : (L ≃ₐ[K] L) → L := fun σ => σ δL / δL
  have hξ_pow : ∀ σ, (ξ σ) ^ (ℓ ^ j) = 1 := fun σ => by
    rw [div_pow, ← map_pow, hδL_pow, σ.commutes,
      div_self ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hx)]
  have hξ_ne : ∀ σ, ξ σ ≠ 0 := fun σ h0 => by
    have := hξ_pow σ
    rw [h0, zero_pow (pow_ne_zero j hℓ.ne_zero)] at this
    exact zero_ne_one this
  have hσδ : ∀ σ, σ δL = ξ σ * δL := fun σ => (div_mul_cancel₀ _ hδL_ne).symm
  have hcomm : ∀ σ : L ≃ₐ[K] L, σ (τ δL) = τ (σ δL) := fun σ => by
    have hst : σ * τ = τ * σ := haut_inj (by rw [map_mul, map_mul, mul_comm])
    exact congrArg (fun f : L ≃ₐ[K] L => f δL) hst
  have hσ_ξτ : ∀ σ : L ≃ₐ[K] L, σ (ξ τ) = (ξ σ) ^ M * ξ τ := by
    intro σ
    have h1 := hcomm σ
    rw [hσδ τ, map_mul, hσδ σ, map_mul, hτ_root (ξ σ) (hξ_pow σ), hσδ τ] at h1
    have h2 : σ (ξ τ) * (ξ σ * δL) = ((ξ σ) ^ M * ξ τ) * (ξ σ * δL) := by
      calc σ (ξ τ) * (ξ σ * δL) = (ξ σ) ^ (1 + M) * (ξ τ * δL) := h1
        _ = ((ξ σ) ^ M * ξ τ) * (ξ σ * δL) := by rw [pow_add, pow_one]; ring
    exact mul_right_cancel₀ (mul_ne_zero (hξ_ne σ) hδL_ne) h2
  let δ' : L := δL ^ M * (ξ τ)⁻¹
  have hδ'_fix : ∀ σ : L ≃ₐ[K] L, σ δ' = δ' := fun σ => by
    show σ (δL ^ M * (ξ τ)⁻¹) = δL ^ M * (ξ τ)⁻¹
    rw [map_mul, map_pow, map_inv₀, hσδ σ, mul_pow, hσ_ξτ σ, mul_inv]
    field_simp [pow_ne_zero M (hξ_ne σ), hξ_ne τ]
  have hδ'_bot : δ' ∈ (⊥ : IntermediateField K L) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)]
    intro ⟨σ, _⟩
    exact hδ'_fix σ
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hδ'_bot
  refine ⟨y, ?_⟩
  apply (algebraMap K L).injective
  rw [map_pow, hy, map_pow]
  show (δL ^ M * (ξ τ)⁻¹) ^ (ℓ ^ j) = (algebraMap K L x) ^ M
  rw [mul_pow, inv_pow, hξ_pow τ, inv_one, mul_one, ← pow_mul, mul_comm M, pow_mul, hδL_pow]

/-- Clean version of the Kummer power-increase step over `F` containing `ζ_{ℓ^k}`:
if `α ∈ Fˣ`, `α_k^{ℓ^k} = α`, `ζ_next^ℓ = ζ_k`, `ζ_next ∈ F(α_k) \ F`, and `α = u^{ℓ^s}`
with `u ∈ F` and `s < k`, then `α` becomes an `ℓ^{s+1}`-th power in `F(ζ_next)`. -/
lemma kummer_zeta_step {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    {ℓ k s : ℕ} (hℓ : ℓ.Prime) (_ : 1 ≤ k) (hsk : s < k)
    {ζ_k : F} (hζk : IsPrimitiveRoot ζ_k (ℓ ^ k))
    {ζ_next : Ω} (hζnext_pow : ζ_next ^ ℓ = algebraMap F Ω ζ_k)
    (hζnext_not : ζ_next ∉ (⊥ : IntermediateField F Ω))
    {α : F} (hα : α ≠ 0) {α_k : Ω} (hαk : α_k ^ (ℓ ^ k) = algebraMap F Ω α)
    (hζnext_in : ζ_next ∈ IntermediateField.adjoin F ({α_k} : Set Ω))
    (hs : ∃ u : F, u ^ (ℓ ^ s) = α) :
    ∃ w ∈ IntermediateField.adjoin F ({ζ_next} : Set Ω),
      w ^ (ℓ ^ (s + 1)) = algebraMap F Ω α := by
  classical
  -- Find maximum t ≤ k such that ∃ u : F, u ^ (ℓ ^ t) = α
  let P : ℕ → Prop := fun t => t ≤ k ∧ ∃ u : F, u ^ (ℓ ^ t) = α
  have hP_nonempty : (Finset.filter P (Finset.range (k + 1))).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsk.le, hs⟩⟩
  let t : ℕ := (Finset.filter P (Finset.range (k + 1))).max' hP_nonempty
  have ht_mem : P t := (Finset.mem_filter.mp (Finset.max'_mem _ hP_nonempty)).2
  have hst : s ≤ t := Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsk.le, hs⟩)
  by_cases hst_lt : s < t
  · obtain ⟨u, hu⟩ := ht_mem.2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ t by omega)
    refine ⟨algebraMap F Ω (u ^ (ℓ ^ d)), IntermediateField.algebraMap_mem _ _, ?_⟩
    rw [← map_pow, ← pow_mul, ← pow_add, add_comm d, ← hd, hu]
  · have hts : t = s := by omega
    -- Now t = s < k, so α is NOT an ℓ^{t+1}-th power in F!
    have hnot_next : ∀ u : F, u ^ (ℓ ^ (t + 1)) ≠ α := by
      intro u hu
      have hle : t + 1 ≤ t := Finset.le_max' _ (t + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, u, hu⟩)
      omega
    obtain ⟨u, hu⟩ := ht_mem.2
    have hu_ne : u ≠ 0 := fun h0 => by
      rw [h0, zero_pow (pow_ne_zero t hℓ.ne_zero)] at hu; exact hα hu.symm
    -- Work in E = F(α_k) with Galois generator σ₀
    have hqk_pos : 0 < ℓ ^ k := pow_pos hℓ.pos k
    obtain ⟨hfd, hgal, σ₀, hσ₀⟩ := kummer_galois_cyclic hqk_pos hζk hα hαk
    have := hfd
    have := hgal
    let E : IntermediateField F Ω := IntermediateField.adjoin F {α_k}
    let αE : E := ⟨α_k, IntermediateField.subset_adjoin F {α_k} (Set.mem_singleton α_k)⟩
    let γE : E := ⟨ζ_next, hζnext_in⟩
    have hαE_pow : αE ^ (ℓ ^ k) = algebraMap F E α := Subtype.ext (by simpa [αE] using hαk)
    have hγE_pow : γE ^ ℓ = algebraMap F E ζ_k := Subtype.ext (by simpa [γE] using hζnext_pow)
    have hαE_ne : αE ≠ 0 := fun h0 => by
      rw [h0, zero_pow hqk_pos.ne'] at hαE_pow
      exact hα ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hαE_pow.symm)
    have hγE_ne : γE ≠ 0 := fun h0 => by
      rw [h0, zero_pow hℓ.ne_zero] at hγE_pow
      have hζ0 := (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hγE_pow.symm
      exact hζk.ne_zero hqk_pos.ne' hζ0
    let η : E := σ₀ αE / αE
    let ξ : E := σ₀ γE / γE
    have hη_pow : η ^ (ℓ ^ k) = 1 := by
      rw [div_pow, ← map_pow, hαE_pow, σ₀.commutes,
        div_self ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hα)]
    have hξ_pow : ξ ^ ℓ = 1 := by
      rw [div_pow, ← map_pow, hγE_pow, σ₀.commutes,
        div_self ((map_ne_zero_iff _ (algebraMap F E).injective).mpr (hζk.ne_zero hqk_pos.ne'))]
    have hξ_ne1 : ξ ≠ 1 := by
      intro h1
      have hfix0 : σ₀ γE = γE := by
        have := (div_mul_cancel₀ (σ₀ γE) hγE_ne).symm
        rwa [show σ₀ γE / γE = ξ from rfl, h1, one_mul] at this
      have hfix : ∀ σ : E ≃ₐ[F] E, σ γE = γE := fun σ => by
        obtain ⟨n, rfl⟩ := hσ₀ σ
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix0]
      have hbot : γE ∈ (⊥ : IntermediateField F E) := by
        rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F E)]
        intro ⟨σ, _⟩; exact hfix σ
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
      apply hζnext_not
      rw [IntermediateField.mem_bot]
      exact ⟨c, congrArg Subtype.val hc⟩
    -- orderOf η divides ℓ^k, so orderOf η = ℓ^r with 1 ≤ r ≤ k
    have hη_ord_dvd : orderOf η ∣ ℓ ^ k := orderOf_dvd_iff_pow_eq_one.mpr hη_pow
    obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hη_ord_dvd
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      rw [hr0', pow_zero] at hr_eq
      have hη1 : η = 1 := orderOf_eq_one_iff.mp hr_eq
      have hfixα : σ₀ αE = αE := by
        have := (div_mul_cancel₀ (σ₀ αE) hαE_ne).symm
        rwa [show σ₀ αE / αE = η from rfl, hη1, one_mul] at this
      have hσ0_one : σ₀ = 1 := by
        apply AlgEquiv.coe_toAlgHom_injective; apply AlgHom.ext; intro y
        have hint : IsIntegral F α_k := ⟨X ^ (ℓ ^ k) - C α, Polynomial.monic_X_pow_sub_C α hqk_pos.ne', by simp [hαk]⟩
        have hy : y ∈ Algebra.adjoin F ({αE} : Set E) := mem_algebra_adjoin_singleton_of_integral hint y
        refine Algebra.adjoin_induction (p := fun z _ => σ₀ z = z) ?_ ?_ ?_ ?_ hy
        · intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hfixα
        · intro c; exact σ₀.commutes c
        · intro a b _ _ ha hb; rw [map_add, ha, hb]
        · intro a b _ _ ha hb; rw [map_mul, ha, hb]
      apply hξ_ne1
      change σ₀ γE / γE = 1
      rw [hσ0_one, AlgEquiv.one_apply, div_self hγE_ne]
    -- Show αE ^ (ℓ^r) ∈ F, so k - r ≤ t, hence r ≥ k - t ≥ 1; actually we get u' ∈ F with u'^{ℓ^{k-r}} = α
    have hαEr_fix : ∀ σ : E ≃ₐ[F] E, σ (αE ^ (ℓ ^ r)) = αE ^ (ℓ ^ r) := by
      have hfix0 : σ₀ (αE ^ (ℓ ^ r)) = αE ^ (ℓ ^ r) := by
        rw [map_pow]
        have h1 : σ₀ αE = η * αE := (div_mul_cancel₀ _ hαE_ne).symm
        rw [h1, mul_pow, ← hr_eq, pow_orderOf_eq_one, one_mul]
      intro σ
      obtain ⟨n, rfl⟩ := hσ₀ σ
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix0]
    have hαEr_bot : αE ^ (ℓ ^ r) ∈ (⊥ : IntermediateField F E) := by
      rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F E)]
      intro ⟨σ, _⟩; exact hαEr_fix σ
    obtain ⟨β_r, hβ_r⟩ := IntermediateField.mem_bot.mp hαEr_bot
    have hβr_pow : β_r ^ (ℓ ^ (k - r)) = α := by
      apply (algebraMap F E).injective
      rw [map_pow, hβ_r, ← pow_mul, ← pow_add, Nat.add_sub_of_le hr_le, hαE_pow]
    have hkr_le_t : k - r ≤ t := Finset.le_max' _ (k - r)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, β_r, hβr_pow⟩)
    -- Meanwhile η^{ℓ^{r-1}} has exact order ℓ, so ξ = (η^{ℓ^{r-1}})^c for some 1 ≤ c < ℓ
    have hη_prim_ℓ : IsPrimitiveRoot (η ^ (ℓ ^ (r - 1))) ℓ := by
      have hη_ne : η ≠ 0 := fun h0 => by
        rw [h0, zero_pow hqk_pos.ne'] at hη_pow; exact zero_ne_one hη_pow
      have hord : orderOf (η ^ (ℓ ^ (r - 1))) = ℓ := by
        rw [field_orderOf_pow _ (pow_ne_zero _ hℓ.ne_zero), hr_eq]
        have h1 : ℓ ^ r = ℓ ^ (r - 1) * ℓ := by
          rw [← pow_succ, Nat.sub_add_cancel hr_pos]
        rw [h1, Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hℓ.pos _)]
      have hp := IsPrimitiveRoot.orderOf (η ^ (ℓ ^ (r - 1)))
      rwa [hord] at hp
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨c, hc_lt, hc_eq⟩ := hη_prim_ℓ.eq_pow_of_pow_eq_one hξ_pow
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc0' : c = 0 := by omega
      rw [hc0', pow_zero] at hc_eq
      exact hξ_ne1 hc_eq.symm
    -- Set δE := γE / (αE ^ (c * ℓ^(r-1))); it is fixed by σ₀, hence in F!
    let m : ℕ := c * ℓ ^ (r - 1)
    let δE : E := γE / αE ^ m
    have hδE_fix : ∀ σ : E ≃ₐ[F] E, σ δE = δE := by
      have hfix0 : σ₀ δE = δE := by
        have hσα : σ₀ αE = η * αE := (div_mul_cancel₀ _ hαE_ne).symm
        have hσγ : σ₀ γE = ξ * γE := (div_mul_cancel₀ _ hγE_ne).symm
        show σ₀ (γE / αE ^ m) = γE / αE ^ m
        rw [map_div₀, map_pow, hσγ, hσα, mul_pow]
        have hηm : η ^ m = ξ := by
          show η ^ (c * ℓ ^ (r - 1)) = ξ
          rw [mul_comm, pow_mul, hc_eq]
        rw [hηm]
        have hξ_ne : ξ ≠ 0 := fun h0 => by
          rw [h0, zero_pow hℓ.ne_zero] at hξ_pow; exact zero_ne_one hξ_pow
        field_simp [hξ_ne, pow_ne_zero m hαE_ne]
      intro σ
      obtain ⟨n, rfl⟩ := hσ₀ σ
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix0]
    have hδE_bot : δE ∈ (⊥ : IntermediateField F E) := by
      rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F E)]
      intro ⟨σ, _⟩; exact hδE_fix σ
    obtain ⟨δ, hδ⟩ := IntermediateField.mem_bot.mp hδE_bot
    -- Raise γE = δ * αE^m to the ℓ-th power: ζ_k = δ^ℓ * β_r^c in F!
    have hrel : ζ_k = δ ^ ℓ * β_r ^ c := by
      apply (algebraMap F E).injective
      rw [map_mul, map_pow, map_pow, hδ, hβ_r, ← hγE_pow]
      show γE ^ ℓ = (γE / αE ^ m) ^ ℓ * (αE ^ (ℓ ^ r)) ^ c
      have hmℓ : m * ℓ = ℓ ^ r * c := by
        show c * ℓ ^ (r - 1) * ℓ = ℓ ^ r * c
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr_pos, mul_comm]
      rw [div_pow, ← pow_mul, ← pow_mul, hmℓ, div_mul_cancel₀ _ (pow_ne_zero _ hαE_ne)]
    -- Since 0 < c < ℓ and ℓ is prime, gcd(c, ℓ) = 1, so ∃ a b : ℤ, a * c + b * ℓ = 1
    have hcop : Nat.Coprime c ℓ := ((hℓ.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hc_pos hc_lt)).symm
    have hβr_ne : β_r ≠ 0 := fun h0 => by
      rw [h0, zero_pow (pow_ne_zero _ hℓ.ne_zero)] at hβr_pow; exact hα hβr_pow.symm
    have hδ_ne : δ ≠ 0 := fun h0 => by
      rw [h0, zero_pow hℓ.ne_zero, zero_mul] at hrel
      exact hζk.ne_zero hqk_pos.ne' hrel
    -- In F(ζ_next), ζ_k = ζ_next^ℓ, so β_r^c = (ζ_next / δ)^ℓ, hence β_r is an ℓ-th power in F(ζ_next)!
    let F1 : IntermediateField F Ω := IntermediateField.adjoin F {ζ_next}
    have hζn_mem : ζ_next ∈ F1 := IntermediateField.subset_adjoin F {ζ_next} (Set.mem_singleton ζ_next)
    let w0 : Ω := (ζ_next / algebraMap F Ω δ) ^ (Nat.gcdA c ℓ) * (algebraMap F Ω β_r) ^ (Nat.gcdB c ℓ)
    have hw0_mem : w0 ∈ F1 := by
      refine F1.mul_mem (zpow_mem (F1.div_mem hζn_mem (F1.algebraMap_mem δ)) _)
        (zpow_mem (F1.algebraMap_mem β_r) _)
    have hw0_pow : w0 ^ ℓ = algebraMap F Ω β_r := by
      have hbez : (c : ℤ) * Nat.gcdA c ℓ + (ℓ : ℤ) * Nat.gcdB c ℓ = 1 := by
        have := Nat.gcd_eq_gcd_ab c ℓ
        rw [hcop.gcd_eq_one] at this
        simpa [Nat.cast_one] using this.symm
      have hβc : (algebraMap F Ω β_r) ^ c = (ζ_next / algebraMap F Ω δ) ^ ℓ := by
        have h1 := congrArg (algebraMap F Ω) hrel
        rw [map_mul, map_pow, map_pow, ← hζnext_pow] at h1
        rw [div_pow, h1, mul_div_cancel_left₀ _ (pow_ne_zero ℓ
          ((map_ne_zero_iff (algebraMap F Ω) (algebraMap F Ω).injective).mpr hδ_ne))]
      have hne1 : algebraMap F Ω β_r ≠ 0 :=
        (map_ne_zero_iff (algebraMap F Ω) (algebraMap F Ω).injective).mpr hβr_ne
      calc w0 ^ ℓ
          = ((ζ_next / algebraMap F Ω δ) ^ (Nat.gcdA c ℓ)) ^ (ℓ : ℤ) *
              ((algebraMap F Ω β_r) ^ (Nat.gcdB c ℓ)) ^ (ℓ : ℤ) := by
              rw [mul_pow, ← zpow_natCast, ← zpow_natCast]
        _ = ((ζ_next / algebraMap F Ω δ) ^ (ℓ : ℤ)) ^ (Nat.gcdA c ℓ) *
              (algebraMap F Ω β_r) ^ ((ℓ : ℤ) * Nat.gcdB c ℓ) := by
              congr 1
              · rw [← zpow_mul, mul_comm (Nat.gcdA c ℓ), zpow_mul]
              · rw [← zpow_mul, mul_comm (Nat.gcdB c ℓ)]
        _ = ((algebraMap F Ω β_r) ^ (c : ℤ)) ^ (Nat.gcdA c ℓ) *
              (algebraMap F Ω β_r) ^ ((ℓ : ℤ) * Nat.gcdB c ℓ) := by
              rw [zpow_natCast, zpow_natCast, ← hβc]
        _ = (algebraMap F Ω β_r) ^ ((c : ℤ) * Nat.gcdA c ℓ + (ℓ : ℤ) * Nat.gcdB c ℓ) := by
              rw [← zpow_mul, ← zpow_add₀ hne1]
        _ = algebraMap F Ω β_r := by rw [hbez, zpow_one]
    -- Wait: what if k - r < t? We want w ^ (ℓ ^ (s + 1)) = α!
    -- Wait: check if k - r could be < t!
    -- Since α = u ^ (ℓ^t) with u ∈ F, (αE ^ (ℓ^(k - t)))^(ℓ^t) = α = u^(ℓ^t),
    -- so αE ^ (ℓ^(k - t)) = ζ' * u ∈ F, hence σ₀ fixes αE ^ (ℓ^(k - t))!
    -- Therefore orderOf η = ℓ^r divides ℓ^(k - t), so r ≤ k - t, i.e. t ≤ k - r!!
    have ht_le_kr : t ≤ k - r := by
      have hpow_u : (αE ^ (ℓ ^ (k - t))) ^ (ℓ ^ t) = (algebraMap F E u) ^ (ℓ ^ t) := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel ht_mem.1, hαE_pow, ← map_pow, hu]
      have hdiv_pow : (αE ^ (ℓ ^ (k - t)) / algebraMap F E u) ^ (ℓ ^ t) = 1 := by
        rw [div_pow, hpow_u, div_self (pow_ne_zero _
          ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hu_ne))]
      have hdiv_q : (αE ^ (ℓ ^ (k - t)) / algebraMap F E u) ^ (ℓ ^ k) = 1 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht_mem.1
        have h1 : ℓ ^ k = ℓ ^ t * ℓ ^ d := by rw [hd, pow_add]
        rw [h1, pow_mul, hdiv_pow, one_pow]
      have hζE := hζk.map_of_injective (algebraMap F E).injective
      obtain ⟨j, -, hj⟩ := hζE.eq_pow_of_pow_eq_one hdiv_q
      have hαkt_in_F : σ₀ (αE ^ (ℓ ^ (k - t))) = αE ^ (ℓ ^ (k - t)) := by
        have heq : αE ^ (ℓ ^ (k - t)) = algebraMap F E (ζ_k ^ j * u) := by
          rw [map_mul, map_pow, hj, div_mul_cancel₀ _
            ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hu_ne)]
        rw [heq, σ₀.commutes]
      have hηkt : η ^ (ℓ ^ (k - t)) = 1 := by
        rw [map_pow] at hαkt_in_F
        have h1 : σ₀ αE = η * αE := (div_mul_cancel₀ _ hαE_ne).symm
        rw [h1, mul_pow] at hαkt_in_F
        exact mul_right_cancel₀ (pow_ne_zero _ hαE_ne) (hαkt_in_F.trans (one_mul _).symm)
      have hdvd : ℓ ^ r ∣ ℓ ^ (k - t) := by
        rw [← hr_eq]
        exact orderOf_dvd_iff_pow_eq_one.mpr hηkt
      have hr_le_kt : r ≤ k - t := (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).mp hdvd
      omega
    have hkr_eq_s : k - r = s := by omega
    refine ⟨w0, hw0_mem, ?_⟩
    rw [pow_succ', pow_mul, hw0_pow, ← map_pow, ← hkr_eq_s, hβr_pow]

/-- Coherent towers of `ℓ^k`-th roots of unity and `ℓ^k`-th roots of `α` inside `AlgebraicClosure K`,
and proof that `ζ_{ℓ^{k+1}} ∉ K(ζ_{ℓ^k}, α^{1/ℓ^k})` for some `k ≥ 1` whenever `α` is not a root of unity. -/
lemma finrank_le_of_adjoin_pow {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    [FiniteDimensional E₁ E₂] {θ : E₂} {b : E₁} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hpow : θ ^ ℓ = algebraMap E₁ E₂ b) (hgen : IntermediateField.adjoin E₁ ({θ} : Set E₂) = ⊤) :
    Module.finrank E₁ E₂ ≤ ℓ := by
  have h1 := IntermediateField.adjoin.finrank (IsIntegral.of_finite E₁ θ)
  rw [hgen, IntermediateField.finrank_top'] at h1
  rw [h1]
  have hdvd : minpoly E₁ θ ∣ X ^ ℓ - C b := by
    refine minpoly.dvd E₁ θ ?_
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hpow
  calc (minpoly E₁ θ).natDegree ≤ (X ^ ℓ - C b).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd (Polynomial.monic_X_pow_sub_C b hℓ.ne').ne_zero
    _ = ℓ := Polynomial.natDegree_X_pow_sub_C

lemma finrank_eq_one_of_surj {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (hsurj : Function.Surjective (algebraMap E₁ E₂)) :
    Module.finrank E₁ E₂ = 1 := by
  have htop : Submodule.span E₁ ({(1 : E₂)} : Set E₂) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨c, rfl⟩ := hsurj y
    rw [show algebraMap E₁ E₂ c = c • (1 : E₂) by simp [Algebra.smul_def]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have h1 := finrank_span_singleton (K := E₁) (one_ne_zero : (1 : E₂) ≠ 0)
  rw [htop, finrank_top] at h1
  exact h1

lemma exists_zeta_notMem_kummer (K : Type) [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (α : Kˣ)
    (hnot_root : ∀ n : ℕ, 0 < n → ((α : K) ^ n) ≠ 1) :
    ∃ (k : ℕ), 1 ≤ k ∧ ∃ (ζ_k ζ_k1 α_k : AlgebraicClosure K),
      IsPrimitiveRoot ζ_k (ℓ ^ k) ∧
      ζ_k1 ^ ℓ = ζ_k ∧
      α_k ^ (ℓ ^ k) = algebraMap K (AlgebraicClosure K) (α : K) ∧
      ζ_k1 ∉ IntermediateField.adjoin K ({ζ_k, α_k} : Set (AlgebraicClosure K)) := by
  classical
  let Ω := AlgebraicClosure K
  -- Build coherent tower z : ℕ → Ω with IsPrimitiveRoot (z (k+1)) (ℓ^(k+1)) and (z (k+2))^ℓ = z (k+1)
  obtain ⟨z1, hz1⟩ := exists_isPrimitiveRoot_algClosure K hℓ.pos
  let nextRoot : Ω → Ω := fun w => Classical.choose (IsAlgClosed.exists_pow_nat_eq w hℓ.pos)
  have hnextRoot : ∀ w : Ω, (nextRoot w) ^ ℓ = w :=
    fun w => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq w hℓ.pos)
  let z : ℕ → Ω := fun k => match k with
    | 0 => 1
    | n + 1 => nextRoot^[n] z1
  have hz_step : ∀ k : ℕ, 1 ≤ k → (z (k + 1)) ^ ℓ = z k := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [z, add_comm 1 n, Function.iterate_succ_apply']
    exact hnextRoot _
  have hz_prim : ∀ k : ℕ, 1 ≤ k → IsPrimitiveRoot (z k) (ℓ ^ k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simpa [z] using hz1
      · have hn1 : 1 ≤ n := by omega
        have hih := ih hn1
        have hstep := hz_step n hn1
        have hord_zn : orderOf (z n) = ℓ ^ n := hih.eq_orderOf.symm
        have hpow_zn : (z (n + 1)) ^ ℓ = z n := hstep
        have hfin : IsOfFinOrder (z (n + 1)) := by
          rw [isOfFinOrder_iff_pow_eq_one]
          refine ⟨ℓ ^ (n + 1), pow_pos hℓ.pos _, ?_⟩
          rw [pow_succ', pow_mul, hpow_zn, hih.pow_eq_one]
        have hord_eq : orderOf (z (n + 1)) = ℓ ^ (n + 1) := by
          have h1 : orderOf (z n) = orderOf (z (n + 1)) / Nat.gcd (orderOf (z (n + 1))) ℓ := by
            rw [← hpow_zn, field_orderOf_pow ℓ hℓ.ne_zero]
          rw [hord_zn] at h1
          have hg_dvd : Nat.gcd (orderOf (z (n + 1))) ℓ ∣ ℓ := Nat.gcd_dvd_right _ _
          have hmul : orderOf (z (n + 1)) = ℓ ^ n * Nat.gcd (orderOf (z (n + 1))) ℓ := by
            have := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf (z (n + 1))) ℓ)
            rw [← h1] at this
            exact this.symm
          have hℓ_dvd_ord : ℓ ∣ orderOf (z (n + 1)) := by
            rw [hmul]
            exact dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) _
          have hg_eq : Nat.gcd (orderOf (z (n + 1))) ℓ = ℓ :=
            Nat.gcd_eq_right hℓ_dvd_ord
          rw [hmul, hg_eq, ← pow_succ]
        rw [← hord_eq]
        exact IsPrimitiveRoot.orderOf _
  -- Build coherent tower a : ℕ → Ω with (a k)^(ℓ^k) = α
  let a : ℕ → Ω := fun k => nextRoot^[k] (algebraMap K Ω (α : K))
  have ha_pow : ∀ k : ℕ, (a k) ^ (ℓ ^ k) = algebraMap K Ω (α : K) := by
    intro k
    induction k with
    | zero => simp [a]
    | succ n ih =>
      rw [pow_succ', pow_mul]
      simpa [a, Function.iterate_succ_apply', hnextRoot] using ih
  -- Proof by contradiction
  by_contra hcontra
  push Not at hcontra
  have hall : ∀ k : ℕ, 1 ≤ k → z (k + 1) ∈ IntermediateField.adjoin K ({z k, a k} : Set Ω) :=
    fun k hk => by
      have := hcontra k hk (z k) (z (k + 1)) (a k) (hz_prim k hk) (hz_step k hk) (ha_pow k)
      exact this
  let F : ℕ → IntermediateField K Ω := fun m => IntermediateField.adjoin K {z m}
  have hF_mono : ∀ m : ℕ, 1 ≤ m → F m ≤ F (m + 1) := fun m hm => by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, ← hz_step m hm]
    exact pow_mem (IntermediateField.subset_adjoin K {z (m + 1)} (Set.mem_singleton _)) ℓ
  -- Count steps where F (m+1) ≠ F m (equivalently z (m+1) ∉ F m)
  let stepCnt : ℕ → ℕ := fun m => ((Finset.Ico 1 m).filter (fun j => z (j + 1) ∉ F j)).card
  -- Show by induction on m ≥ 1 that ∃ w ∈ F m, w ^ (ℓ ^ (stepCnt m)) = α
  have hpower : ∀ m : ℕ, 1 ≤ m → ∃ w ∈ F m, w ^ (ℓ ^ stepCnt m) = algebraMap K Ω (α : K) := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn
        have hsc : stepCnt 1 = 0 := by simp [stepCnt]
        exact ⟨algebraMap K Ω (α : K), (F 1).algebraMap_mem _, by simp [hsc]⟩
      · have hn1 : 1 ≤ n := by omega
        obtain ⟨w, hw_mem, hw_pow⟩ := ih hn1
        have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hn_not : n ∉ Finset.Ico 1 n := by simp
        by_cases hzn : z (n + 1) ∈ F n
        · have hsc : stepCnt (n + 1) = stepCnt n := by
            simp only [stepCnt, hIco, Finset.filter_insert, if_neg (not_not.mpr hzn)]
          rw [hsc]
          exact ⟨w, hF_mono n hn1 hw_mem, hw_pow⟩
        · have hsc : stepCnt (n + 1) = stepCnt n + 1 := by
            simp only [stepCnt, hIco, Finset.filter_insert, if_pos hzn,
              Finset.card_insert_of_notMem (fun h => hn_not (Finset.mem_filter.mp h).1)]
          rw [hsc]
          have hsc_lt : stepCnt n < n := by
            calc stepCnt n ≤ (Finset.Ico 1 n).card := Finset.card_filter_le _ _
              _ = n - 1 := Nat.card_Ico 1 n
              _ < n := by omega
          -- Apply kummer_zeta_step over F n!
          let Fn := F n
          have : CharZero Fn := charZero_of_injective_algebraMap (algebraMap K Fn).injective
          let ζn : Fn := ⟨z n, IntermediateField.subset_adjoin K {z n} (Set.mem_singleton _)⟩
          have hζn : IsPrimitiveRoot ζn (ℓ ^ n) :=
            (IsPrimitiveRoot.map_iff_of_injective (f := (F n).val.toRingHom) Subtype.val_injective).mp (hz_prim n hn1)
          have hαFn : (algebraMap K Fn (α : K)) ≠ 0 :=
            (map_ne_zero_iff (algebraMap K Fn) (algebraMap K Fn).injective).mpr α.ne_zero
          have hzn_not_bot : z (n + 1) ∉ (⊥ : IntermediateField Fn Ω) := by
            intro hmem
            obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
            exact hzn (hc ▸ c.2)
          have hzn_in_adjoin : z (n + 1) ∈ IntermediateField.adjoin Fn ({a n} : Set Ω) := by
            have h1 := hall n hn1
            have hsub : IntermediateField.adjoin K ({z n, a n} : Set Ω) ≤
                (IntermediateField.adjoin Fn ({a n} : Set Ω)).restrictScalars K := by
              rw [IntermediateField.adjoin_le_iff]
              intro x hx
              rcases hx with rfl | rfl
              · exact (IntermediateField.adjoin Fn ({a n} : Set Ω)).algebraMap_mem ζn
              · exact IntermediateField.subset_adjoin Fn {a n} (Set.mem_singleton _)
            exact hsub h1
          have hw_in_Fn : ∃ u : Fn, u ^ (ℓ ^ stepCnt n) = algebraMap K Fn (α : K) :=
            ⟨⟨w, hw_mem⟩, Subtype.ext hw_pow⟩
          obtain ⟨w', hw'_mem, hw'_pow⟩ := kummer_zeta_step (F := Fn) (Ω := Ω)
            hℓ hn1 hsc_lt hζn (hz_step n hn1) hzn_not_bot hαFn (ha_pow n) hzn_in_adjoin hw_in_Fn
          have hzn1_int_Fn : IsIntegral Fn (z (n + 1)) :=
            ⟨X ^ ℓ - C ζn, Polynomial.monic_X_pow_sub_C ζn hℓ.ne_zero, by
              change Polynomial.aeval (z (n + 1)) (X ^ ℓ - C ζn) = 0
              rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
              exact sub_eq_zero.mpr (hz_step n hn1)⟩
          have hw'_alg : w' ∈ Algebra.adjoin Fn ({z (n + 1)} : Set Ω) := by
            have hsub := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
              (F := Fn) (E := Ω) (S := {z (n + 1)}) fun x hx => by
                rw [Set.mem_singleton_iff.mp hx]; exact hzn1_int_Fn.isAlgebraic
            exact hsub ▸ hw'_mem
          have hw'_in_F1 : w' ∈ F (n + 1) := by
            refine Algebra.adjoin_induction (p := fun t _ => t ∈ F (n + 1)) ?_ ?_ ?_ ?_ hw'_alg
            · intro t ht; rw [Set.mem_singleton_iff.mp ht]
              exact IntermediateField.subset_adjoin K {z (n + 1)} (Set.mem_singleton _)
            · intro c; exact hF_mono n hn1 c.2
            · intro a b _ _ ha hb; exact (F (n + 1)).add_mem ha hb
            · intro a b _ _ ha hb; exact (F (n + 1)).mul_mem ha hb
          exact ⟨w', hw'_in_F1, hw'_pow⟩
  -- Show stepCnt m → ∞ cleanly via degree tower bound
  have hdeg_step : ∀ n : ℕ, 1 ≤ n →
      Module.finrank ℚ (F (n + 1)) ≤
        Module.finrank ℚ (F n) * (if z (n + 1) ∈ F n then 1 else ℓ) := by
    intro n hn1
    have hfd_n : FiniteDimensional K (F n) := IntermediateField.finiteDimensional_adjoin fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨X ^ (ℓ ^ n) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero),
        by simp [(hz_prim n hn1).pow_eq_one]⟩
    have hfd_n1 : FiniteDimensional K (F (n + 1)) := IntermediateField.finiteDimensional_adjoin fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨X ^ (ℓ ^ (n + 1)) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero),
        by simp [(hz_prim (n + 1) (by omega)).pow_eq_one]⟩
    have : NumberField (F n) := NumberField.of_module_finite K (F n)
    have : NumberField (F (n + 1)) := NumberField.of_module_finite K (F (n + 1))
    let : Algebra (F n) (F (n + 1)) := (IntermediateField.inclusion (hF_mono n hn1)).toRingHom.toAlgebra
    have : IsScalarTower ℚ (F n) (F (n + 1)) :=
      ⟨fun q x y => Subtype.ext (by
        change (q • (x : Ω)) * (y : Ω) = q • ((x : Ω) * (y : Ω))
        rw [smul_mul_assoc])⟩
    have : Module.Free (F n) (F (n + 1)) := Module.Free.of_divisionRing (F n) (F (n + 1))
    rw [← Module.finrank_mul_finrank ℚ (F n) (F (n + 1))]
    refine Nat.mul_le_mul_left _ ?_
    split_ifs with hzn
    · have heq : F (n + 1) = F n := le_antisymm
        (IntermediateField.adjoin_le_iff.mpr fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hzn)
        (hF_mono n hn1)
      exact (finrank_eq_one_of_surj (E₁ := F n) (E₂ := F (n + 1))
        fun y => ⟨⟨y.1, heq ▸ y.2⟩, rfl⟩).le
    · let ζn1 : F (n + 1) := ⟨z (n + 1), IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
      let ζnF : F n := ⟨z n, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
      have htop : IntermediateField.adjoin (F n) ({ζn1} : Set (F (n + 1))) = ⊤ := by
        rw [eq_top_iff]; intro y _
        have hsub_n1 : (F (n + 1)).toSubalgebra = Algebra.adjoin K ({z (n + 1)} : Set Ω) :=
          IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => by
            rw [Set.mem_singleton_iff.mp hx]
            exact IsIntegral.isAlgebraic ⟨X ^ (ℓ ^ (n + 1)) - 1,
              Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero),
              by simp [(hz_prim (n + 1) (by omega)).pow_eq_one]⟩
        have hy : (y : Ω) ∈ Algebra.adjoin K ({z (n + 1)} : Set Ω) := hsub_n1 ▸ y.2
        have hle : Algebra.adjoin K ({z (n + 1)} : Set Ω) ≤
            ((IntermediateField.adjoin (F n) ({ζn1} : Set (F (n + 1)))).toSubalgebra.restrictScalars K).map
              (F (n + 1)).val := by
          rw [Algebra.adjoin_le_iff]; intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          exact ⟨ζn1, IntermediateField.subset_adjoin (F n) {ζn1} (Set.mem_singleton _), rfl⟩
        obtain ⟨w, hw, hwy⟩ := hle hy
        have : w = y := Subtype.ext hwy
        exact this ▸ hw
      have hpow_n1 : ζn1 ^ ℓ = algebraMap (F n) (F (n + 1)) ζnF :=
        Subtype.ext (by change z (n + 1) ^ ℓ = z n; exact hz_step n hn1)
      exact finrank_le_of_adjoin_pow (E₁ := F n) (E₂ := F (n + 1)) hℓ.pos hpow_n1 htop
  have hstep_unbounded : ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ B ≤ stepCnt m := by
    intro B
    have hdeg_le : ∀ m : ℕ, 1 ≤ m →
        Module.finrank ℚ (F m) ≤ Module.finrank ℚ (F 1) * ℓ ^ (stepCnt m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
        by_cases hn : n = 0
        · subst hn; simp [stepCnt]
        · have hn1 : 1 ≤ n := by omega
          have hih := ih hn1
          have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hn_not : n ∉ Finset.Ico 1 n := by simp
          have hs := hdeg_step n hn1
          by_cases hzn : z (n + 1) ∈ F n
          · have hsc : stepCnt (n + 1) = stepCnt n := by
              simp only [stepCnt, hIco, Finset.filter_insert, if_neg (not_not.mpr hzn)]
            rw [if_pos hzn, mul_one] at hs
            rw [hsc]; exact hs.trans hih
          · have hsc : stepCnt (n + 1) = stepCnt n + 1 := by
              simp only [stepCnt, hIco, Finset.filter_insert, if_pos hzn,
                Finset.card_insert_of_notMem (fun h => hn_not (Finset.mem_filter.mp h).1)]
            rw [if_neg hzn] at hs
            rw [hsc, pow_succ, ← mul_assoc]
            exact hs.trans (Nat.mul_le_mul_right ℓ hih)
    -- Lower bound: Module.finrank ℚ (F m) ≥ φ(ℓ^m) = ℓ^(m-1) * (ℓ - 1) ≥ ℓ^(m-1)
    let C1 := Module.finrank ℚ (F 1)
    let m := B + C1 + 2
    refine ⟨m, by omega, ?_⟩
    have hm1 : 1 ≤ m := by omega
    have : FiniteDimensional K (F m) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨X ^ (ℓ ^ m) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero),
          by simp [(hz_prim m hm1).pow_eq_one]⟩
    have : NumberField (F m) := NumberField.of_module_finite K (F m)
    let ζm : F m := ⟨z m, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
    have hζm : IsPrimitiveRoot ζm (ℓ ^ m) :=
      (IsPrimitiveRoot.map_iff_of_injective (f := (F m).val.toRingHom) Subtype.val_injective).mp (hz_prim m hm1)
    let Qm : IntermediateField ℚ (F m) := IntermediateField.adjoin ℚ {ζm}
    have hQm_deg : Module.finrank ℚ Qm = Nat.totient (ℓ ^ m) := by
      have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.ne_zero⟩
      have hirr := Polynomial.cyclotomic.irreducible_rat (pow_pos hℓ.pos m)
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ ζm),
        ← hζm.minpoly_eq_cyclotomic_of_irreducible hirr, Polynomial.natDegree_cyclotomic]
    have htot_ge : ℓ ^ (m - 1) ≤ Module.finrank ℚ (F m) := by
      have h1 : Nat.totient (ℓ ^ m) = ℓ ^ (m - 1) * (ℓ - 1) := Nat.totient_prime_pow hℓ hm1
      have h2 : ℓ ^ (m - 1) ≤ Nat.totient (ℓ ^ m) := by
        rw [h1]
        exact Nat.le_mul_of_pos_right _ (by have := hℓ.two_le; omega)
      have h3 : Module.finrank ℚ Qm ≤ Module.finrank ℚ (F m) := by
        rw [← Module.finrank_mul_finrank ℚ Qm (F m)]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      omega
    have h4 := le_trans htot_ge (hdeg_le m hm1)
    have hC1_le : C1 ≤ ℓ ^ (C1 + 1) := by
      have h2 : 2 ≤ ℓ := hℓ.two_le
      exact le_of_lt (calc C1 < 2 ^ C1 := Nat.lt_two_pow_self
        _ ≤ ℓ ^ C1 := Nat.pow_le_pow_left h2 C1
        _ ≤ ℓ ^ (C1 + 1) := Nat.pow_le_pow_right hℓ.pos (Nat.le_succ _))
    have h5 : ℓ ^ (B + C1 + 1) ≤ ℓ ^ (C1 + 1 + stepCnt m) := by
      calc ℓ ^ (B + C1 + 1) = ℓ ^ (m - 1) := rfl
        _ ≤ C1 * ℓ ^ stepCnt m := h4
        _ ≤ ℓ ^ (C1 + 1) * ℓ ^ stepCnt m := Nat.mul_le_mul_right _ hC1_le
        _ = ℓ ^ (C1 + 1 + stepCnt m) := (pow_add _ _ _).symm
    have h6 := (Nat.pow_le_pow_iff_right hℓ.one_lt).mp h5
    omega
  -- Now apply S-unit homomorphism + cyclotomic_descent to get a contradiction!
  -- Choose S = finite set of places where α has valuation ≠ 1
  have hS_fin : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (α : K) ≠ 1}.Finite := by
    obtain ⟨a0, b0, hb0, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (α : K)
    have ha0 : a0 ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_div] at hab; exact α.ne_zero hab.symm
    have hsub : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (α : K) ≠ 1} ⊆
        {v | v.asIdeal ∣ Ideal.span {a0}} ∪ {v | v.asIdeal ∣ Ideal.span {(b0 : 𝓞 K)}} := by
      intro v hv
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hva : v.valuation K (algebraMap (𝓞 K) K a0) = 1 :=
        le_antisymm (v.valuation_le_one a0) (not_lt.mp fun h => hnot.1 ((v.valuation_lt_one_iff_dvd a0).mp h))
      have hvb : v.valuation K (algebraMap (𝓞 K) K b0) = 1 :=
        le_antisymm (v.valuation_le_one b0) (not_lt.mp fun h => hnot.2 ((v.valuation_lt_one_iff_dvd b0).mp h))
      apply hv
      rw [← hab, map_div₀, hva, hvb, div_one]
    refine (Ideal.finite_factors (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp ha0)
      |>.union (Ideal.finite_factors (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact nonZeroDivisors.ne_zero hb0))).subset hsub
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hS_fin.toFinset
  have hα_S : α ∈ SUnitsSubgroup S := fun v hv => by
    by_contra hne
    exact hv (hS_fin.mem_toFinset.mpr hne)
  obtain ⟨N, Ψ, _, hΨ_zpow, hΨ_ker⟩ := exists_sUnitHom K S
  let αS : SUnitsSubgroup S := ⟨α, hα_S⟩
  have hΨα_ne : Ψ αS ≠ 0 := fun h0 => by
    obtain ⟨n, hn, h1⟩ := (hΨ_ker αS).mp h0
    exact hnot_root n hn h1
  have hex_i : ∃ i : Fin N, Ψ αS i ≠ 0 := by
    by_contra h; push Not at h; exact hΨα_ne (funext h)
  obtain ⟨i, hi⟩ := hex_i
  let M : ℕ := (1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1
  have hM_pos : 0 < M := by
    have h2 : 2 ≤ ℓ := hℓ.two_le
    have hf : 1 ≤ (Module.finrank ℚ K).factorial := Nat.factorial_pos _
    have hpow : 3 ≤ (1 + ℓ) ^ (Module.finrank ℚ K).factorial :=
      le_trans (by rw [pow_one]; omega : 3 ≤ (1 + ℓ) ^ 1) (Nat.pow_le_pow_right (by omega) hf)
    omega
  let B : ℕ := (M * (Ψ αS i).natAbs) + 1
  obtain ⟨m, hm1, hBm⟩ := hstep_unbounded B
  obtain ⟨w, hw_mem, hw_pow⟩ := hpower m hm1
  have hsc_le_m : stepCnt m ≤ m := by
    calc stepCnt m ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
      _ = m - 1 := Nat.card_Ico 1 m
      _ ≤ m := Nat.sub_le _ _
  obtain ⟨y, hy⟩ := cyclotomic_descent K hℓ hm1 hsc_le_m (hz_prim m hm1) α.ne_zero ⟨w, hw_mem, hw_pow⟩
  have hy_ne : y ≠ 0 := fun h0 => by
    rw [h0, zero_pow (pow_ne_zero _ hℓ.ne_zero)] at hy
    exact pow_ne_zero M α.ne_zero hy.symm
  let yu : Kˣ := Units.mk0 y hy_ne
  have hy_S : yu ∈ SUnitsSubgroup S := by
    intro v hv
    have hpow_v : (v.valuation K (yu : K)) ^ (ℓ ^ stepCnt m) = 1 := by
      rw [← map_pow]
      show v.valuation K (y ^ (ℓ ^ stepCnt m)) = 1
      rw [hy, map_pow, hα_S v hv, one_pow]
    have hne0 : v.valuation K (yu : K) ≠ 0 := (Valuation.ne_zero_iff (v.valuation K)).mpr hy_ne
    have hlt_or : v.valuation K (yu : K) < 1 ∨ v.valuation K (yu : K) = 1 ∨ 1 < v.valuation K (yu : K) :=
      lt_trichotomy _ _
    rcases hlt_or with hlt | heq | hgt
    · have : (v.valuation K (yu : K)) ^ (ℓ ^ stepCnt m) < 1 :=
        pow_lt_one₀ zero_le hlt (pow_ne_zero _ hℓ.ne_zero)
      rw [hpow_v] at this; exact absurd this (lt_irrefl _)
    · exact heq
    · have : 1 < (v.valuation K (yu : K)) ^ (ℓ ^ stepCnt m) :=
        one_lt_pow₀ hgt (pow_ne_zero _ hℓ.ne_zero)
      rw [hpow_v] at this; exact absurd this (lt_irrefl _)
  let yS : SUnitsSubgroup S := ⟨yu, hy_S⟩
  have heq_S : yS ^ ((ℓ ^ stepCnt m : ℕ) : ℤ) = αS ^ (M : ℤ) := by
    apply Subtype.ext; apply Units.ext
    change y ^ (ℓ ^ stepCnt m) = (α : K) ^ M
    exact hy
  have hΨ_eq := congrFun (congrArg Ψ heq_S) i
  rw [hΨ_zpow, hΨ_zpow] at hΨ_eq
  simp only [Pi.smul_apply, zsmul_eq_mul] at hΨ_eq
  have hdvd_nat : ℓ ^ stepCnt m ∣ M * (Ψ αS i).natAbs := by
    have h1 := congrArg Int.natAbs hΨ_eq
    simp only [Int.natAbs_mul] at h1
    exact ⟨(Ψ yS i).natAbs, h1.symm⟩
  have hpos_rhs : 0 < M * (Ψ αS i).natAbs := Nat.mul_pos hM_pos (Int.natAbs_pos.mpr hi)
  have hle : ℓ ^ stepCnt m ≤ M * (Ψ αS i).natAbs := Nat.le_of_dvd hpos_rhs hdvd_nat
  have hlt : M * (Ψ αS i).natAbs < ℓ ^ stepCnt m := by
    calc M * (Ψ αS i).natAbs < B := by omega
      _ ≤ stepCnt m := hBm
      _ < 2 ^ stepCnt m := Nat.lt_two_pow_self
      _ ≤ ℓ ^ stepCnt m := Nat.pow_le_pow_left hℓ.two_le _
  omega

end Section2

/-! ## Section 3: Elementary Bauer's Theorem via `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` -/

section Section3

/-- Elementary logarithm bounds on `[0, 1/2]` without derivatives. -/
lemma log_inv_one_sub_bounds {x : ℝ} (_ : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ≤ Real.log (1 - x)⁻¹ ∧ Real.log (1 - x)⁻¹ ≤ x + 2 * x ^ 2 := by
  have h1x_pos : 0 < 1 - x := by linarith
  constructor
  · have h1 : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x); linarith
    have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos x) h1x_pos, ← Real.exp_neg]
      exact h1
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log (1 - x)⁻¹ := Real.log_le_log (Real.exp_pos x) h2
  · have h1 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1x_pos]
      have : (1 - x) * (1 + x + 2 * x ^ 2) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      nlinarith
    have h2 : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
      have := Real.add_one_le_exp (x + 2 * x ^ 2); linarith
    calc Real.log (1 - x)⁻¹ ≤ Real.log (Real.exp (x + 2 * x ^ 2)) :=
          Real.log_le_log (inv_pos.mpr h1x_pos) (h1.trans h2)
      _ = x + 2 * x ^ 2 := Real.log_exp _

/-- Elementary telescoping bound `∑_{n=2}^M 1/n^2 ≤ 1`. -/
lemma sum_inv_sq_Icc_le_one (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 2
    · have hsub : Finset.Icc 2 (m + 1) ⊆ {2} := by
        intro x hx; simp only [Finset.mem_Icc, Finset.mem_singleton] at hx ⊢; omega
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hm0 : m = 0 := by omega
        subst hm0; simp
    · have h2m : 2 ≤ m := by omega
      -- Stronger induction: ∑_{n=2}^M 1/n^2 ≤ 1 - 1/M for M ≥ 1
      suffices h : ∀ k : ℕ, 1 ≤ k → ∑ n ∈ Finset.Icc 2 k, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (k : ℝ) by
        have := h (m + 1) (by omega)
        have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        linarith [div_pos one_pos hpos]
      intro k hk
      induction k with
      | zero => omega
      | succ r ihr =>
        by_cases hr : r = 0
        · subst hr; simp
        · have hr1 : 1 ≤ r := by omega
          have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            have hr_pos : (0 : ℝ) < r := by positivity
            have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
            rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hr1_pos)
              (mul_pos hr_pos hr1_pos)]
            push_cast
            nlinarith
          linarith [ihr hr1]

/-- Finite set of nonzero ideals of `𝓞 F` of norm at most `M`. -/
noncomputable def idealsLe (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    Finset (Ideal (𝓞 F)) :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) M).toFinset).filter (fun I => I ≠ ⊥)

/-- Finite set of height-one primes of `𝓞 F` of norm at most `M`. -/
lemma finite_primesLe (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ M}.Finite :=
  Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
    ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) M).subset (fun I hI => by
      obtain ⟨v, hv, rfl⟩ := hI; exact hv))
    (fun _ _ _ _ h => HeightOneSpectrum.ext h)

noncomputable def primesLe (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (finite_primesLe F M).toFinset

lemma mem_primesLe {F : Type*} [Field F] [NumberField F] {M : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primesLe F M ↔ Ideal.absNorm v.asIdeal ≤ M :=
  (finite_primesLe F M).mem_toFinset

lemma mem_idealsLe {F : Type*} [Field F] [NumberField F] {M : ℕ} {I : Ideal (𝓞 F)} :
    I ∈ idealsLe F M ↔ I ≠ ⊥ ∧ Ideal.absNorm I ≤ M := by
  simp [idealsLe, and_comm]

/-- At most `[F : ℚ]` height-one primes of `𝓞 F` contain a given rational prime `p`. -/
lemma card_primes_over_natPrime_le (F : Type*) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, ((p : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    T.card ≤ Module.finrank ℤ (𝓞 F) := by
  classical
  have hprod_dvd : (∏ v ∈ T, v.asIdeal) ∣ Ideal.span {((p : ℕ) : 𝓞 F)} := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      rw [Finset.prod_insert hv]
      have hvdvd : v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 F)} :=
        Ideal.dvd_iff_le.mpr (span_le_of_mem (hT v (Finset.mem_insert_self v s)))
      have hsdvd : (∏ w ∈ s, w.asIdeal) ∣ Ideal.span {((p : ℕ) : 𝓞 F)} :=
        ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
      have hcop : IsCoprime v.asIdeal (∏ w ∈ s, w.asIdeal) := by
        refine IsCoprime.prod_right fun w hw => ?_
        have hne : v.asIdeal ≠ w.asIdeal := fun h => hv (HeightOneSpectrum.ext h ▸ hw)
        exact Ideal.isCoprime_iff_sup_eq.mpr (v.isMaximal.coprime_of_ne w.isMaximal hne)
      exact hcop.mul_dvd hvdvd hsdvd
  have hnorm_dvd : Ideal.absNorm (∏ v ∈ T, v.asIdeal) ∣ Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 F)}) :=
    map_dvd Ideal.absNorm hprod_dvd
  rw [map_prod, Ideal.absNorm_span_natCast] at hnorm_dvd
  have hp_pow_dvd : p ^ T.card ∣ ∏ v ∈ T, Ideal.absNorm v.asIdeal := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun v hv => by
      have h1 : Ideal.span {((p : ℕ) : 𝓞 F)} ≤ v.asIdeal :=
        span_le_of_mem (hT v hv)
      have h2 := Ideal.absNorm_dvd_absNorm_of_le h1
      rw [Ideal.absNorm_span_natCast] at h2
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp h2
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero] at hk
        exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hk)
      rw [hk]
      exact dvd_pow_self p hk_pos.ne'
  have hle := dvd_trans hp_pow_dvd hnorm_dvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hle

/-- Real-valued Dedekind zeta sum `(dedekindZeta F s).re` equals the real `tsum` over `n ≥ 1`. -/
lemma dedekindZeta_summable_real (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) (s : ℂ) := by
  let a : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ)
  have hlim : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k) / (n : ℝ)) Filter.atTop
      (𝓝 (NumberField.dedekindZeta_residue F)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, a, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k) / ((n : ℝ) ^ (1 : ℝ)))
        Filter.atTop (𝓝 (NumberField.dedekindZeta_residue F)) := by
      simpa using hlim
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow h1
  have := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (s : ℂ)) hO
    (fun _ => Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  simpa [a] using this

lemma dedekindZeta_re_eq_tsum (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    (NumberField.dedekindZeta F (s : ℂ)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s := by
  have hsum := dedekindZeta_summable_real F hs
  unfold NumberField.dedekindZeta LSeries
  rw [Complex.re_tsum hsum]
  congr 1; ext n
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]

lemma sum_idealsLe_eq_sum_Icc (F : Type*) [Field F] [NumberField F] (M : ℕ) (s : ℝ) :
    ∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 M, (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 M,
      ((idealsLe F M).filter (fun I => Ideal.absNorm I = n)).card =
        Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} := by
    intro n hn
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun I => ?_
    simp only [Finset.mem_filter, mem_idealsLe]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨fun hbot => hn0 (h ▸ hbot ▸ Ideal.absNorm_bot), h.le.trans hnM⟩, h⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := Ideal.absNorm) (t := Finset.Icc 1 M) (by
    intro I hI
    rw [mem_idealsLe] at hI
    rw [Finset.mem_Icc]
    have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI.1)
    exact ⟨hpos, hI.2⟩)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hcongr : ∑ I ∈ (idealsLe F M).filter (fun I => Ideal.absNorm I = n), (Ideal.absNorm I : ℝ) ^ (-s) =
      ∑ _I ∈ (idealsLe F M).filter (fun I => Ideal.absNorm I = n), (n : ℝ) ^ (-s) :=
    Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, h1 n hn, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- Sum of `N(I)^{-s}` over any finite set of nonzero ideals is `≤ (dedekindZeta F s).re`. -/
lemma sum_ideals_le_dedekindZeta (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s)
    (T : Finset (Ideal (𝓞 F))) (hT : ∀ I ∈ T, I ≠ ⊥) :
    ∑ I ∈ T, (Ideal.absNorm I : ℝ) ^ (-s) ≤ (NumberField.dedekindZeta F (s : ℂ)).re := by
  classical
  let M : ℕ := T.sup Ideal.absNorm
  have hsub : T ⊆ idealsLe F M := fun I hI =>
    mem_idealsLe.mpr ⟨hT I hI, Finset.le_sup (f := Ideal.absNorm) hI⟩
  have hle1 : ∑ I ∈ T, (Ideal.absNorm I : ℝ) ^ (-s) ≤ ∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [sum_idealsLe_eq_sum_Icc, dedekindZeta_re_eq_tsum F hs] at *
  have hsum_re : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s) := by
    have := Complex.reCLM.summable (dedekindZeta_summable_real F hs)
    refine this.congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
  calc ∑ I ∈ T, (Ideal.absNorm I : ℝ) ^ (-s)
      ≤ ∑ n ∈ Finset.Icc 1 M, (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s := hle1
    _ = ∑ n ∈ Finset.Icc 1 M, if n = 0 then (0 : ℝ) else
          (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s :=
        Finset.sum_congr rfl fun n hn => by
          have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
          simp [hn0]
    _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s :=
        hsum_re.sum_le_tsum (Finset.Icc 1 M) fun n _ => by
          split_ifs; · exact le_rfl
          · positivity

/-- Degree-1 prime sum up to `M`: `∑_{v ∈ primesLe F M, (absNorm v).Prime} (absNorm v)^(-s)`. -/
noncomputable def primeDeg1Sum (F : Type*) [Field F] [NumberField F] (M : ℕ) (s : ℝ) : ℝ :=
  ∑ v ∈ (primesLe F M).filter (fun v => (Ideal.absNorm v.asIdeal).Prime),
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)

/-- Unique factorization injectivity for products of powers of distinct height-one primes. -/
lemma prod_prime_pow_injective {F : Type*} [Field F] [NumberField F]
    (P : Finset (HeightOneSpectrum (𝓞 F))) {K : ℕ} :
    Function.Injective (fun e : P → Fin (K + 1) => ∏ v : P, v.1.asIdeal ^ (e v : ℕ)) := by
  intro e₁ e₂ h
  ext ⟨v, hv⟩
  have hcount : ∀ e : P → Fin (K + 1),
      (UniqueFactorizationMonoid.normalizedFactors (∏ w : P, w.1.asIdeal ^ (e w : ℕ))).count
        (normalize v.asIdeal) = (e ⟨v, hv⟩ : ℕ) := by
    intro e
    have hne : ∀ w : P, w.1.asIdeal ^ (e w : ℕ) ≠ 0 := fun w => pow_ne_zero _ w.1.ne_bot
    rw [normalizedFactors_finset_prod _ _ (fun w _ => hne w),
      Multiset.count_sum']
    rw [Finset.sum_eq_single ⟨v, hv⟩]
    · rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible v)]
      simp
    · intro w _ hwv
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible w.1)]
      simp only [Multiset.count_nsmul, Multiset.count_singleton]
      have hneq : v.asIdeal ≠ w.1.asIdeal := fun h => hwv (Subtype.ext (HeightOneSpectrum.ext h.symm))
      simp [hneq]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hc := congrArg (fun I => (UniqueFactorizationMonoid.normalizedFactors I).count (normalize v.asIdeal)) h
  rw [hcount e₁, hcount e₂] at hc
  exact hc

/-- Lower bound: for any `M` and `s > 1`, `primeDeg1Sum F M s ≤ log (dedekindZeta F s).re`. -/
lemma primeDeg1Sum_le_log_zeta (F : Type*) [Field F] [NumberField F] (M : ℕ) {s : ℝ} (hs : 1 < s) :
    primeDeg1Sum F M s ≤ Real.log (NumberField.dedekindZeta F (s : ℂ)).re := by
  classical
  let P := primesLe F M
  have hgeom : ∀ K : ℕ,
      ∏ v ∈ P, (∑ k ∈ Finset.range (K + 1), ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ k) ≤
        (NumberField.dedekindZeta F (s : ℂ)).re := by
    intro K
    let f : (P → Fin (K + 1)) → Ideal (𝓞 F) := fun e => ∏ v : P, v.1.asIdeal ^ (e v : ℕ)
    have hfinj : Function.Injective f := prod_prime_pow_injective P
    have hne : ∀ e, f e ≠ ⊥ := fun e => Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.1.ne_bot
    have hprod_eq : ∏ v ∈ P, (∑ k ∈ Finset.range (K + 1), ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ k) =
        ∑ e : P → Fin (K + 1), (Ideal.absNorm (f e) : ℝ) ^ (-s) := by
      rw [← Finset.prod_coe_sort P]
      have hsum_fin : ∀ v : P, ∑ k ∈ Finset.range (K + 1), ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ k =
          ∑ k : Fin (K + 1), ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (k : ℕ) :=
        fun _ => (Fin.sum_univ_eq_sum_range _ _).symm
      simp_rw [hsum_fin, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [f, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
      rw [← Real.finsetProd_rpow Finset.univ (fun v : P => ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (e v : ℕ)))
        (fun _ _ => by positivity)]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    rw [hprod_eq]
    have himg : ∑ e : P → Fin (K + 1), (Ideal.absNorm (f e) : ℝ) ^ (-s) =
        ∑ I ∈ Finset.univ.image f, (Ideal.absNorm I : ℝ) ^ (-s) :=
      (Finset.sum_image (f := fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))
        fun _ _ _ _ h => hfinj h).symm
    rw [himg]
    exact sum_ideals_le_dedekindZeta F hs _ fun I hI => by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hI; exact hne e
  -- Pass K → ∞ for each factor in the finite product P
  have hprod_le : ∏ v ∈ P, (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ ≤
      (NumberField.dedekindZeta F (s : ℂ)).re := by
    have htend : Filter.Tendsto (fun K : ℕ =>
        ∏ v ∈ P, (∑ k ∈ Finset.range (K + 1), ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ k))
        Filter.atTop (𝓝 (∏ v ∈ P, (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹)) := by
      refine tendsto_finsetProd P fun v _ => ?_
      have hnorm_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := by
        have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
        have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
        omega
      have hx_nonneg : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hx_lt1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) < 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
        right
        exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)) (by linarith)
      have hg := (hasSum_geometric_of_lt_one hx_nonneg hx_lt1).tendsto_sum_nat
      exact hg.comp (Filter.tendsto_add_atTop_nat 1)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hgeom)
  have hzeta_pos : 0 < (NumberField.dedekindZeta F (s : ℂ)).re := by
    have h1 : (1 : ℝ) ≤ (NumberField.dedekindZeta F (s : ℂ)).re := by
      have := sum_ideals_le_dedekindZeta F hs {⊤} (fun I hI => by
        rw [Finset.mem_singleton.mp hI]; exact top_ne_bot)
      simpa using this
    linarith
  have hprod_pos : 0 < ∏ v ∈ P, (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
    refine Finset.prod_pos fun v _ => inv_pos.mpr (sub_pos.mpr ?_)
    have hnorm_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := by
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
      have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
      omega
    rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)) (by linarith)
  have hlog : ∑ v ∈ P, Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ ≤
      Real.log (NumberField.dedekindZeta F (s : ℂ)).re := by
    rw [← Real.log_prod fun v _ => (inv_pos.mpr (sub_pos.mpr (by
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
      have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
      rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
      right
      exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)) (by linarith)))).ne']
    exact Real.log_le_log hprod_pos hprod_le
  calc primeDeg1Sum F M s
      ≤ ∑ v ∈ P, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ ∑ v ∈ P, Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hnorm_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := by
          have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
          have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
          omega
        have hx_le : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), one_div, inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _) two_pos]
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
            _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hnorm_ge2) (by linarith)
        exact (log_inv_one_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg _) _) hx_le).1
    _ ≤ Real.log (NumberField.dedekindZeta F (s : ℂ)).re := hlog

/-- Upper bound: for any `M ≥ 1` and `s > 1`,
`log (∑ I ∈ idealsLe F M, N(I)^{-s}) ≤ primeDeg1Sum F M s + 3 * finrank ℤ (𝓞 F)`. -/
lemma log_sum_idealsLe_le_primeDeg1Sum (F : Type*) [Field F] [NumberField F] (M : ℕ) (hM : 1 ≤ M)
    {s : ℝ} (hs : 1 < s) :
    Real.log (∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s)) ≤
      primeDeg1Sum F M s + 3 * (Module.finrank ℤ (𝓞 F) : ℝ) := by
  classical
  let P := primesLe F M
  -- Every ideal I ∈ idealsLe F M is a product of primes v ∈ P with exponents ≤ M
  let f : (P → Fin (M + 1)) → Ideal (𝓞 F) := fun e => ∏ v : P, v.1.asIdeal ^ (e v : ℕ)
  have hsub : idealsLe F M ⊆ Finset.univ.image f := by
    intro I hI
    rw [mem_idealsLe] at hI
    obtain ⟨hI0, hIM⟩ := hI
    rw [Finset.mem_image]
    let eVal : HeightOneSpectrum (𝓞 F) → ℕ := fun v =>
      (UniqueFactorizationMonoid.normalizedFactors I).count (normalize v.asIdeal)
    have he_lt : ∀ v : P, eVal v.1 < M + 1 := by
      intro v
      have hdvd : v.1.asIdeal ^ eVal v.1 ∣ I := by
        have hpow_le : UniqueFactorizationMonoid.normalizedFactors (v.1.asIdeal ^ eVal v.1) ≤
            UniqueFactorizationMonoid.normalizedFactors I := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible v.1),
            Multiset.le_iff_count]
          intro a
          by_cases ha : a = v.1.asIdeal
          · subst ha; simp [eVal]
          · simp [ha]
        exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ v.1.ne_bot) hI0).mpr hpow_le
      have hnorm : (Ideal.absNorm v.1.asIdeal) ^ eVal v.1 ≤ M := by
        rw [← map_pow]
        exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0))
          (map_dvd Ideal.absNorm hdvd)) hIM
      have hge2 : 2 ≤ Ideal.absNorm v.1.asIdeal := by
        have h0 : Ideal.absNorm v.1.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.1.ne_bot
        have h1 : Ideal.absNorm v.1.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.1.isPrime.ne_top
        omega
      have hlt : eVal v.1 < 2 ^ eVal v.1 := Nat.lt_two_pow_self
      have h2pow : 2 ^ eVal v.1 ≤ (Ideal.absNorm v.1.asIdeal) ^ eVal v.1 := Nat.pow_le_pow_left hge2 _
      omega
    refine ⟨fun v => ⟨eVal v.1, he_lt v⟩, Finset.mem_univ _, ?_⟩
    -- Prove f e = I by comparing normalizedFactors!
    have hf0 : f (fun v => ⟨eVal v.1, he_lt v⟩) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.1.ne_bot
    apply ideal_eq_of_associated
    have hfac_eq : UniqueFactorizationMonoid.normalizedFactors (f (fun v => ⟨eVal v.1, he_lt v⟩)) =
        UniqueFactorizationMonoid.normalizedFactors I := by
      ext q
      rw [normalizedFactors_finset_prod _ _ (fun v _ => pow_ne_zero _ v.1.ne_bot),
        Multiset.count_sum']
      by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors I
      · have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
        have hq_pr : q.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr)
        have hq_ne : q ≠ ⊥ := hq_irr.ne_zero
        let vq : HeightOneSpectrum (𝓞 F) := ⟨q, hq_pr, hq_ne⟩
        have hq_dvd : q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
        have hvq_mem : vq ∈ P := mem_primesLe.mpr (le_trans (Nat.le_of_dvd
          (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)) (map_dvd Ideal.absNorm hq_dvd)) hIM)
        have hq_norm : normalize q = q :=
          UniqueFactorizationMonoid.normalize_normalized_factor q hq
        rw [Finset.sum_eq_single ⟨vq, hvq_mem⟩]
        · rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible vq)]
          simp [eVal, vq]
        · intro w _ hwv
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible w.1)]
          simp only [Multiset.count_nsmul, Multiset.count_singleton]
          have hneq : q ≠ w.1.asIdeal := fun heq =>
            hwv (Subtype.ext (HeightOneSpectrum.ext heq.symm))
          simp [hneq]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [Multiset.count_eq_zero.mpr hq]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible (asIdeal_irreducible w.1)]
        simp only [Multiset.count_nsmul, Multiset.count_singleton]
        simp only [normalize_eq]
        split_ifs with heq
        · simp [eVal, normalize_eq, ← heq, Multiset.count_eq_zero.mpr hq]
        · simp
    have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hf0
    have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hI0
    rw [hfac_eq] at h1
    exact h1.symm.trans h2
  have hsum_le_prod : ∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s) ≤
      ∏ v ∈ P, (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
    calc ∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s)
        ≤ ∑ I ∈ Finset.univ.image f, (Ideal.absNorm I : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = ∑ e : P → Fin (M + 1), (Ideal.absNorm (f e) : ℝ) ^ (-s) :=
          Finset.sum_image (f := fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))
            fun _ _ _ _ h => prod_prime_pow_injective P h
      _ = ∏ v ∈ P, (∑ k ∈ Finset.range (M + 1), ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ k) := by
          rw [← Finset.prod_coe_sort P]
          have hsum_fin : ∀ v : P, ∑ k ∈ Finset.range (M + 1), ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ k =
              ∑ k : Fin (M + 1), ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (k : ℕ) :=
            fun _ => (Fin.sum_univ_eq_sum_range _ _).symm
          simp_rw [hsum_fin, Fintype.prod_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [f, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
          rw [← Real.finsetProd_rpow Finset.univ (fun v : P => ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (e v : ℕ)))
            (fun _ _ => by positivity)]
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
      _ ≤ ∏ v ∈ P, (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun v _ => ?_
          have hnorm_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := by
            have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
            have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
            omega
          have hx0 : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          have hx1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) < 1 := by
            rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
            right; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)) (by linarith)
          exact (hasSum_geometric_of_lt_one hx0 hx1).summable.sum_le_tsum (Finset.range (M + 1)) (fun _ _ => by positivity)
            |>.trans_eq (tsum_geometric_of_lt_one hx0 hx1)
  have hsum_pos : 0 < ∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s) := by
    have htop : (⊤ : Ideal (𝓞 F)) ∈ idealsLe F M := mem_idealsLe.mpr ⟨top_ne_bot, by simpa using hM⟩
    calc (0 : ℝ) < (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ^ (-s) := by simp
      _ ≤ ∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s) :=
          Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) htop
  -- Bound log of product by sum of (x + 2*x^2)
  have hlog_le : Real.log (∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s)) ≤
      ∑ v ∈ P, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s) + 2 * ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2) := by
    calc Real.log (∑ I ∈ idealsLe F M, (Ideal.absNorm I : ℝ) ^ (-s))
        ≤ Real.log (∏ v ∈ P, (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹) :=
          Real.log_le_log hsum_pos hsum_le_prod
      _ = ∑ v ∈ P, Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ :=
          Real.log_prod fun v _ => (inv_pos.mpr (sub_pos.mpr (by
            have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
            have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
            rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
            right; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)) (by linarith)))).ne'
      _ ≤ ∑ v ∈ P, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s) + 2 * ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hnorm_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := by
            have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
            have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
            omega
          have hx_le : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
            rw [Real.rpow_neg (Nat.cast_nonneg _), one_div, inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _) two_pos]
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
              _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hnorm_ge2) (by linarith)
          exact (log_inv_one_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg _) _) hx_le).2
  -- Extract underlying rational prime p_v for each v ∈ P
  have hex_p : ∀ v : HeightOneSpectrum (𝓞 F),
      ∃ p f : ℕ, 0 < f ∧ ((p : ℕ) : 𝓞 F) ∈ v.asIdeal ∧ p.Prime ∧ Ideal.absNorm v.asIdeal = p ^ f :=
    fun v => Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  choose pv fv hfv_pos hpv_mem hpv_prime hnorm_eq using hex_p
  -- Bound ∑ v ∈ P, (1 / (pv v)^2) ≤ finrank ℤ (𝓞 F)
  have hsum_inv_pv_sq : ∑ v ∈ P, (1 : ℝ) / (pv v : ℝ) ^ 2 ≤ (Module.finrank ℤ (𝓞 F) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pv) (t := Finset.Icc 2 M) (fun v hv => by
      rw [Finset.mem_Icc]
      have hle : pv v ≤ Ideal.absNorm v.asIdeal := by
        rw [hnorm_eq v]
        exact le_self_pow₀ (hpv_prime v).one_lt.le (hfv_pos v).ne'
      exact ⟨(hpv_prime v).two_le, hle.trans (mem_primesLe.mp hv)⟩)]
    calc ∑ p ∈ Finset.Icc 2 M, ∑ v ∈ P.filter (fun v => pv v = p), (1 : ℝ) / (pv v : ℝ) ^ 2
        ≤ ∑ p ∈ Finset.Icc 2 M, (Module.finrank ℤ (𝓞 F) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hfilt : (P.filter (fun v => pv v = p)).Nonempty
          · obtain ⟨v0, hv0⟩ := hfilt
            have hp : p.Prime := (Finset.mem_filter.mp hv0).2 ▸ hpv_prime v0
            have hcongr : ∑ v ∈ P.filter (fun v => pv v = p), (1 : ℝ) / (pv v : ℝ) ^ 2 =
                ((P.filter (fun v => pv v = p)).card : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast card_primes_over_natPrime_le F hp _ fun v hv => by
              have hvp := (Finset.mem_filter.mp hv).2
              rw [← hvp]; exact hpv_mem v
          · rw [Finset.not_nonempty_iff_eq_empty.mp hfilt, Finset.sum_empty]
            positivity
      _ = (Module.finrank ℤ (𝓞 F) : ℝ) * ∑ p ∈ Finset.Icc 2 M, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (Module.finrank ℤ (𝓞 F) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_one M) (Nat.cast_nonneg _)
      _ = (Module.finrank ℤ (𝓞 F) : ℝ) := mul_one _
  -- Split ∑ v ∈ P, N(v)^{-s} into degree 1 + higher degree (each ≤ 1/(pv v)^2), and bound x^2 ≤ 1/(pv v)^2
  have hdeg_gt1 : ∑ v ∈ P.filter (fun v => ¬ (Ideal.absNorm v.asIdeal).Prime),
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ (Module.finrank ℤ (𝓞 F) : ℝ) := by
    calc ∑ v ∈ P.filter (fun v => ¬ (Ideal.absNorm v.asIdeal).Prime), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
        ≤ ∑ v ∈ P.filter (fun v => ¬ (Ideal.absNorm v.asIdeal).Prime), (1 : ℝ) / (pv v : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hnotp := (Finset.mem_filter.mp hv).2
          have hf2 : 2 ≤ fv v := by
            by_contra hlt
            have hf1 : fv v = 1 := by have := hfv_pos v; omega
            apply hnotp
            rw [hnorm_eq v, hf1, pow_one]
            exact hpv_prime v
          have hp2 : (pv v) ^ 2 ≤ Ideal.absNorm v.asIdeal := by
            rw [hnorm_eq v]; exact Nat.pow_le_pow_right (hpv_prime v).pos hf2
          have hpos_v : 0 < Ideal.absNorm v.asIdeal := by
            rw [hnorm_eq v]; exact pow_pos (hpv_prime v).pos _
          rw [Real.rpow_neg (Nat.cast_nonneg _), one_div,
            inv_le_inv₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos_v) _)
            (sq_pos_of_pos (Nat.cast_pos.mpr (hpv_prime v).pos))]
          calc (pv v : ℝ) ^ 2 = ((pv v ^ 2 : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hp2
            _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by
                exact_mod_cast hpos_v) hs.le
      _ ≤ ∑ v ∈ P, (1 : ℝ) / (pv v : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (Module.finrank ℤ (𝓞 F) : ℝ) := hsum_inv_pv_sq
  have hsq : ∑ v ∈ P, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2 ≤ (Module.finrank ℤ (𝓞 F) : ℝ) := by
    calc ∑ v ∈ P, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2
        ≤ ∑ v ∈ P, (1 : ℝ) / (pv v : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hp_le : pv v ≤ Ideal.absNorm v.asIdeal := by
            rw [hnorm_eq v]; exact le_self_pow₀ (hpv_prime v).one_lt.le (hfv_pos v).ne'
          rw [Real.rpow_neg (Nat.cast_nonneg _), inv_pow, one_div,
            inv_le_inv₀ (sq_pos_of_pos (Real.rpow_pos_of_pos (by
              exact_mod_cast (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))) _))
            (sq_pos_of_pos (Nat.cast_pos.mpr (hpv_prime v).pos))]
          have h1 : (pv v : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s := by
            calc (pv v : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hp_le
              _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by
                  have hpos_v : 0 < Ideal.absNorm v.asIdeal := by
                    rw [hnorm_eq v]; exact pow_pos (hpv_prime v).pos _
                  exact_mod_cast hpos_v) hs.le
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ ≤ (Module.finrank ℤ (𝓞 F) : ℝ) := hsum_inv_pv_sq
  have hsplit := Finset.sum_filter_add_sum_filter_not P
    (fun v => (Ideal.absNorm v.asIdeal).Prime) (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlog_le
  unfold primeDeg1Sum
  linarith

/-- Elementary Bauer's Theorem: if `L₁ ⊆ L₂` has degree `d ≥ 2`, `B` is a finite bad set of
rational primes, and `Good v` implies `v` has `d` distinct degree-1 primes of `L₂` above it,
then there exists a degree-1 prime `v` of `L₁` outside `B` where `¬ Good v`. -/
theorem bauer_exists_non_split (L₁ L₂ : Type) [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    [Algebra L₁ L₂] (hd : 2 ≤ Module.finrank L₁ L₂) (B : Finset ℕ)
    (Good : HeightOneSpectrum (𝓞 L₁) → Prop)
    (hGood : ∀ v : HeightOneSpectrum (𝓞 L₁), (Ideal.absNorm v.asIdeal).Prime →
      Ideal.absNorm v.asIdeal ∉ B → Good v →
      ∃ W : Finset (HeightOneSpectrum (𝓞 L₂)),
        W.card = Module.finrank L₁ L₂ ∧
        ∀ w ∈ W, Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ∧
          w.asIdeal.comap (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)) = v.asIdeal) :
    ∃ v : HeightOneSpectrum (𝓞 L₁),
      (Ideal.absNorm v.asIdeal).Prime ∧ Ideal.absNorm v.asIdeal ∉ B ∧ ¬ Good v := by
  classical
  by_contra hcontra
  push Not at hcontra
  let d := Module.finrank L₁ L₂
  let D₁ := Module.finrank ℤ (𝓞 L₁)
  -- For every s > 1, prove d * (log Z_{L₁}(s) - 3*D₁ - D₁*B.card) ≤ log Z_{L₂}(s)
  have hineq : ∀ s : ℝ, 1 < s →
      (d : ℝ) * (Real.log (NumberField.dedekindZeta L₁ (s : ℂ)).re - 3 * (D₁ : ℝ) - (D₁ : ℝ) * (B.card : ℝ)) ≤
        Real.log (NumberField.dedekindZeta L₂ (s : ℂ)).re := by
    intro s hs
    -- First show for all M ≥ 1: d * (primeDeg1Sum L₁ M s - D₁ * B.card) ≤ log Z_{L₂}(s)
    have hM_bound : ∀ M : ℕ, 1 ≤ M →
        (d : ℝ) * (Real.log (∑ I ∈ idealsLe L₁ M, (Ideal.absNorm I : ℝ) ^ (-s)) - 3 * (D₁ : ℝ) - (D₁ : ℝ) * (B.card : ℝ)) ≤
          Real.log (NumberField.dedekindZeta L₂ (s : ℂ)).re := by
      intro M hM
      let P1 := (primesLe L₁ M).filter (fun v => (Ideal.absNorm v.asIdeal).Prime)
      let P1good := P1.filter (fun v => Ideal.absNorm v.asIdeal ∉ B)
      let P1bad := P1.filter (fun v => Ideal.absNorm v.asIdeal ∈ B)
      have hsplit : ∑ v ∈ P1good, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) +
          ∑ v ∈ P1bad, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) = primeDeg1Sum L₁ M s := by
        rw [add_comm]
        exact Finset.sum_filter_add_sum_filter_not P1 (fun v => Ideal.absNorm v.asIdeal ∈ B) _
      -- Bound bad sum by D₁ * B.card
      have hbad : ∑ v ∈ P1bad, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ (D₁ : ℝ) * (B.card : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := P1bad) (g := fun v => Ideal.absNorm v.asIdeal) (t := B)
          (f := fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) (fun v hv => (Finset.mem_filter.mp hv).2)]
        calc ∑ p ∈ B, ∑ v ∈ P1bad.filter (fun v => Ideal.absNorm v.asIdeal = p), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
            ≤ ∑ _p ∈ B, (D₁ : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              by_cases hne : (P1bad.filter (fun v => Ideal.absNorm v.asIdeal = p)).Nonempty
              · obtain ⟨v0, hv0⟩ := hne
                have hp : p.Prime := (Finset.mem_filter.mp hv0).2 ▸
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv0).1).1).2
                have hcard := card_primes_over_natPrime_le L₁ hp (P1bad.filter (fun v => Ideal.absNorm v.asIdeal = p))
                  (fun v hv => by
                    rw [← (Finset.mem_filter.mp hv).2]
                    exact Ideal.absNorm_mem v.asIdeal)
                calc ∑ v ∈ P1bad.filter (fun v => Ideal.absNorm v.asIdeal = p), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
                    ≤ ∑ _v ∈ P1bad.filter (fun v => Ideal.absNorm v.asIdeal = p), (1 : ℝ) := by
                      refine Finset.sum_le_sum fun v hv => ?_
                      rw [Real.rpow_neg (Nat.cast_nonneg _), inv_le_one_iff₀]
                      right
                      exact Real.one_le_rpow (by
                        have := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2
                        exact_mod_cast this.one_lt.le) (by linarith)
                  _ = ((P1bad.filter (fun v => Ideal.absNorm v.asIdeal = p)).card : ℝ) := by simp
                  _ ≤ (D₁ : ℝ) := by exact_mod_cast hcard
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
                exact Nat.cast_nonneg _
          _ = (B.card : ℝ) * (D₁ : ℝ) := by simp
          _ = (D₁ : ℝ) * (B.card : ℝ) := mul_comm _ _
      -- Map each v ∈ P1good to its d distinct lifts in (primesLe L₂ M).filter Prime
      have hchoose : ∀ v ∈ P1good, ∃ W : Finset (HeightOneSpectrum (𝓞 L₂)),
          W.card = d ∧ ∀ w ∈ W, Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ∧
            w.asIdeal.comap (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)) = v.asIdeal := by
        intro v hv
        have hv1 := Finset.mem_filter.mp hv
        have hv2 := Finset.mem_filter.mp hv1.1
        exact hGood v hv2.2 hv1.2 (hcontra v hv2.2 hv1.2)
      choose W hW using fun v : P1good => hchoose v.1 v.2
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset P1good) W := by
        intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw1 hw2
        have h1 := ((hW v₁).2 w hw1).2
        have h2 := ((hW v₂).2 w hw2).2
        exact hne (Subtype.ext (HeightOneSpectrum.ext (h1.symm.trans h2)))
      have hsub_L2 : (Finset.univ : Finset P1good).biUnion W ⊆
          (primesLe L₂ M).filter (fun w => (Ideal.absNorm w.asIdeal).Prime) := by
        intro w hw
        obtain ⟨v, _, hwv⟩ := Finset.mem_biUnion.mp hw
        have hnorm := ((hW v).2 w hwv).1
        have hvP1 := (Finset.mem_filter.mp v.2).1
        have hvM := mem_primesLe.mp (Finset.mem_filter.mp hvP1).1
        have hvPr := (Finset.mem_filter.mp hvP1).2
        exact Finset.mem_filter.mpr ⟨mem_primesLe.mpr (hnorm.symm ▸ hvM), hnorm.symm ▸ hvPr⟩
      have hd_good : (d : ℝ) * ∑ v ∈ P1good, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤
          primeDeg1Sum L₂ M s := by
        unfold primeDeg1Sum
        calc (d : ℝ) * ∑ v ∈ P1good, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
            = ∑ v : P1good, (d : ℝ) * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s) := by
              rw [Finset.mul_sum, ← Finset.sum_coe_sort P1good]
          _ = ∑ v : P1good, ∑ w ∈ W v, (Ideal.absNorm w.asIdeal : ℝ) ^ (-s) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_congr rfl fun w hw => by rw [((hW v).2 w hw).1],
                Finset.sum_const, nsmul_eq_mul, (hW v).1]
          _ = ∑ w ∈ (Finset.univ : Finset P1good).biUnion W, (Ideal.absNorm w.asIdeal : ℝ) ^ (-s) :=
              (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ w ∈ (primesLe L₂ M).filter (fun w => (Ideal.absNorm w.asIdeal).Prime),
                (Ideal.absNorm w.asIdeal : ℝ) ^ (-s) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_L2 fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hL1 := log_sum_idealsLe_le_primeDeg1Sum L₁ M hM hs
      have hL2 := primeDeg1Sum_le_log_zeta L₂ M hs
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hstep : Real.log (∑ I ∈ idealsLe L₁ M, (Ideal.absNorm I : ℝ) ^ (-s)) - 3 * (D₁ : ℝ) -
          (D₁ : ℝ) * (B.card : ℝ) ≤ ∑ v ∈ P1good, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
        linarith
      calc (d : ℝ) * (Real.log (∑ I ∈ idealsLe L₁ M, (Ideal.absNorm I : ℝ) ^ (-s)) - 3 * (D₁ : ℝ) -
              (D₁ : ℝ) * (B.card : ℝ))
          ≤ (d : ℝ) * ∑ v ∈ P1good, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_left hstep hd_nn
        _ ≤ primeDeg1Sum L₂ M s := hd_good
        _ ≤ Real.log (NumberField.dedekindZeta L₂ (s : ℂ)).re := hL2
    -- Pass M → ∞ using dedekindZeta_re_eq_tsum
    have hsum_re : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 L₁) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s) := by
      have := Complex.reCLM.summable (dedekindZeta_summable_real L₁ hs)
      refine this.congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
    have htend_sum : Filter.Tendsto (fun M : ℕ => ∑ I ∈ idealsLe L₁ M, (Ideal.absNorm I : ℝ) ^ (-s))
        Filter.atTop (𝓝 (NumberField.dedekindZeta L₁ (s : ℂ)).re) := by
      rw [dedekindZeta_re_eq_tsum L₁ hs]
      have h1 := hsum_re.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun M => ?_
      simp only [Function.comp_apply, sum_idealsLe_eq_sum_Icc]
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ M),
        Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      rw [show Finset.Ico 1 (M + 1) = Finset.Icc 1 M from rfl]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
      simp [hn0]
    have hzeta1_pos : 0 < (NumberField.dedekindZeta L₁ (s : ℂ)).re := by
      have h1 : (1 : ℝ) ≤ (NumberField.dedekindZeta L₁ (s : ℂ)).re := by
        simpa using sum_ideals_le_dedekindZeta L₁ hs {⊤} (fun I hI => by
          rw [Finset.mem_singleton.mp hI]; exact top_ne_bot)
      linarith
    have htend_lhs : Filter.Tendsto (fun M : ℕ => (d : ℝ) * (Real.log (∑ I ∈ idealsLe L₁ M,
        (Ideal.absNorm I : ℝ) ^ (-s)) - 3 * (D₁ : ℝ) - (D₁ : ℝ) * (B.card : ℝ)))
        Filter.atTop (𝓝 ((d : ℝ) * (Real.log (NumberField.dedekindZeta L₁ (s : ℂ)).re -
          3 * (D₁ : ℝ) - (D₁ : ℝ) * (B.card : ℝ)))) :=
      (((Real.continuousAt_log hzeta1_pos.ne').tendsto.comp htend_sum).sub tendsto_const_nhds
        |>.sub tendsto_const_nhds).const_mul (d : ℝ)
    exact le_of_tendsto htend_lhs (Filter.eventually_atTop.mpr ⟨1, hM_bound⟩)
  -- Contradiction as s → 1⁺ using tendsto_sub_one_mul_dedekindZeta_nhdsGT
  let r₁ := NumberField.dedekindZeta_residue L₁
  let r₂ := NumberField.dedekindZeta_residue L₂
  have hr₁ : 0 < r₁ := NumberField.dedekindZeta_residue_pos L₁
  have hr₂ : 0 < r₂ := NumberField.dedekindZeta_residue_pos L₂
  have ht1 : Filter.Tendsto (fun s : ℝ => (s - 1) * (NumberField.dedekindZeta L₁ (s : ℂ)).re)
      (𝓝[>] 1) (𝓝 r₁) := by
    have := (Complex.continuous_re.tendsto _).comp (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT L₁)
    refine this.congr fun s => ?_
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have ht2 : Filter.Tendsto (fun s : ℝ => (s - 1) * (NumberField.dedekindZeta L₂ (s : ℂ)).re)
      (𝓝[>] 1) (𝓝 r₂) := by
    have := (Complex.continuous_re.tendsto _).comp (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT L₂)
    refine this.congr fun s => ?_
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hev1 : ∀ᶠ s : ℝ in 𝓝[>] 1, r₁ / 2 < (s - 1) * (NumberField.dedekindZeta L₁ (s : ℂ)).re :=
    ht1.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ s : ℝ in 𝓝[>] 1, (s - 1) * (NumberField.dedekindZeta L₂ (s : ℂ)).re < 2 * r₂ :=
    ht2.eventually (Iio_mem_nhds (by linarith))
  let C : ℝ := Real.log (2 * r₂) - (d : ℝ) * (Real.log (r₁ / 2) - 3 * (D₁ : ℝ) - (D₁ : ℝ) * (B.card : ℝ))
  have hev3 : ∀ᶠ s : ℝ in 𝓝[>] 1, s - 1 < Real.exp (-(|C| + 1)) := by
    have hlim : Filter.Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun s : ℝ => s - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (continuous_id.tendsto 1).sub tendsto_const_nhds
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (Iio_mem_nhds (Real.exp_pos _))
  have hev := (hev1.and hev2).and (hev3.and self_mem_nhdsWithin)
  obtain ⟨s, ⟨h1, h2⟩, h3, hs1⟩ := hev.exists
  have hs_sub : 0 < s - 1 := sub_pos.mpr hs1
  have hZ1_pos : 0 < (NumberField.dedekindZeta L₁ (s : ℂ)).re := by nlinarith
  have hZ2_pos : 0 < (NumberField.dedekindZeta L₂ (s : ℂ)).re := by
    have := sum_ideals_le_dedekindZeta L₂ hs1 {⊤} (fun I hI => by
      rw [Finset.mem_singleton.mp hI]; exact top_ne_bot)
    simp only [Finset.sum_singleton, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow] at this
    linarith
  have hlog1 : Real.log (r₁ / 2) - Real.log (s - 1) ≤ Real.log (NumberField.dedekindZeta L₁ (s : ℂ)).re := by
    have := Real.log_le_log (by linarith) h1.le
    rw [Real.log_mul hs_sub.ne' hZ1_pos.ne'] at this
    linarith
  have hlog2 : Real.log (NumberField.dedekindZeta L₂ (s : ℂ)).re ≤ Real.log (2 * r₂) - Real.log (s - 1) := by
    have := Real.log_le_log (mul_pos hs_sub hZ2_pos) h2.le
    rw [Real.log_mul hs_sub.ne' hZ2_pos.ne'] at this
    linarith
  have hmain := hineq s hs1
  have hlog_s : Real.log (s - 1) < -(|C| + 1) := by
    rw [← Real.log_exp (-(|C| + 1))]
    exact Real.log_lt_log hs_sub h3
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcomb : -((d : ℝ) - 1) * Real.log (s - 1) ≤ C := by
    have hstep1 := mul_le_mul_of_nonneg_left (show Real.log (r₁ / 2) - Real.log (s - 1) - 3 * (D₁ : ℝ) -
      (D₁ : ℝ) * (B.card : ℝ) ≤ Real.log (NumberField.dedekindZeta L₁ (s : ℂ)).re - 3 * (D₁ : ℝ) -
      (D₁ : ℝ) * (B.card : ℝ) by linarith) (Nat.cast_nonneg d)
    have := hstep1.trans (hmain.trans hlog2)
    dsimp only [C]
    linarith
  have hneg : 0 < -Real.log (s - 1) := by linarith [abs_nonneg C]
  have hcontra2 : |C| + 1 < -((d : ℝ) - 1) * Real.log (s - 1) := by nlinarith
  have := le_abs_self C
  linarith

end Section3

/-! ## Section 4: Conductor-Free Splitting Homomorphism Lemma -/

section Section4

/-- Clear denominators in `L₂ = L₁(θ)`: there is a positive integer `C` such that every
`x ∈ 𝓞 L₂` satisfies `C * x ∈ (𝓞 L₁)[θ]`. -/
lemma exists_conductor_nat (L₁ L₂ : Type) [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    [Algebra L₁ L₂] (θ : 𝓞 L₂) (hgen : Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) = ⊤) :
    ∃ C : ℕ, 0 < C ∧ ∀ x : 𝓞 L₂, ∃ g : (𝓞 L₁)[X],
      Polynomial.aeval (R := 𝓞 L₁) (A := 𝓞 L₂)
        (let : Algebra (𝓞 L₁) (𝓞 L₂) := (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)).toAlgebra; θ)
        g = (C : 𝓞 L₂) * x := by
  classical
  let : Algebra (𝓞 L₁) (𝓞 L₂) := (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)).toAlgebra
  have hclear_L1 : ∀ c : L₁, ∃ (n : ℕ) (a : 𝓞 L₁), 0 < n ∧ (n : L₁) * c = (a : L₁) := by
    intro c
    obtain ⟨a0, b0, hb0, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 L₁) c
    have hb0_ne : (b0 : 𝓞 L₁) ≠ 0 := nonZeroDivisors.ne_zero hb0
    let n : ℕ := Ideal.absNorm (Ideal.span {(b0 : 𝓞 L₁)})
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (mt Ideal.span_singleton_eq_bot.mp hb0_ne))
    have hmem : ((n : ℕ) : 𝓞 L₁) ∈ Ideal.span {(b0 : 𝓞 L₁)} := Ideal.absNorm_mem _
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hmem
    refine ⟨n, a0 * t, hn_pos, ?_⟩
    have hbK : algebraMap (𝓞 L₁) L₁ b0 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L₁) L₁)).mpr hb0_ne
    have hnt : (n : L₁) = algebraMap (𝓞 L₁) L₁ b0 * algebraMap (𝓞 L₁) L₁ t := by
      have := congrArg (algebraMap (𝓞 L₁) L₁) ht
      simpa using this
    rw [← hab, hnt]
    change (algebraMap (𝓞 L₁) L₁ b0 * algebraMap (𝓞 L₁) L₁ t) *
        (algebraMap (𝓞 L₁) L₁ a0 / algebraMap (𝓞 L₁) L₁ b0) =
      algebraMap (𝓞 L₁) L₁ (a0 * t)
    rw [map_mul]
    field_simp [hbK]
  have hclear_poly : ∀ p : L₁[X], ∃ (n : ℕ) (g : (𝓞 L₁)[X]), 0 < n ∧
      g.map (algebraMap (𝓞 L₁) L₁) = C (n : L₁) * p := by
    intro p
    choose nc ac hnc hac using fun i : p.support => hclear_L1 (p.coeff i.1)
    let N : ℕ := ∏ i : p.support, nc i
    have hN_pos : 0 < N := Finset.prod_pos fun i _ => hnc i
    let g : (𝓞 L₁)[X] := ∑ i : p.support,
      C (((∏ j ∈ Finset.univ.erase i, nc j : ℕ) : 𝓞 L₁) * ac i) * X ^ i.1
    refine ⟨N, g, hN_pos, ?_⟩
    ext k
    simp only [g, Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hcoeff_sum : (∑ x : p.support,
        ((∏ j ∈ Finset.univ.erase x, nc j : ℕ) : 𝓞 L₁) * ac x * (X ^ (x : ℕ)).coeff k) =
        ∑ i : p.support, if k = i.1 then ((∏ j ∈ Finset.univ.erase i, nc j : ℕ) : 𝓞 L₁) * ac i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> simp
    rw [hcoeff_sum]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [↓reduceIte, map_mul, map_natCast]
        have hac' := hac ⟨k, hk⟩
        have hprod : (∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : p.support), nc j) * nc ⟨k, hk⟩ = N :=
          Finset.prod_erase_mul Finset.univ nc (Finset.mem_univ _)
        change ((∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : p.support), nc j : ℕ) : L₁) * (ac ⟨k, hk⟩ : L₁) =
          (N : L₁) * p.coeff k
        rw [← hac', ← mul_assoc, ← Nat.cast_mul, hprod]
      · intro i _ hik
        have : k ≠ i.1 := fun h => hik (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      have h0 : ∑ i : p.support, (if k = i.1 then ((∏ j ∈ Finset.univ.erase i, nc j : ℕ) : 𝓞 L₁) * ac i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg fun h : k = i.1 => hk (h ▸ i.2)
      rw [h0, map_zero]
  let b := Module.Free.chooseBasis ℤ (𝓞 L₂)
  have hb_poly : ∀ i, ∃ (n : ℕ) (g : (𝓞 L₁)[X]), 0 < n ∧
      Polynomial.aeval θ g = (n : 𝓞 L₂) * b i := by
    intro i
    have hmem : (b i : L₂) ∈ Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) := hgen.symm ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    obtain ⟨n, g, hn, hgp⟩ := hclear_poly p
    refine ⟨n, g, hn, ?_⟩
    apply IsFractionRing.injective (𝓞 L₂) L₂
    have hmap : ∀ f : (𝓞 L₁)[X], algebraMap (𝓞 L₂) L₂ (Polynomial.aeval θ f) =
        Polynomial.aeval (θ : L₂) (f.map (algebraMap (𝓞 L₁) L₁)) := fun f => by
      induction f using Polynomial.induction_on' with
      | add p q hp' hq' => simp only [map_add, Polynomial.map_add]; rw [hp', hq']
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow]
        rfl
    rw [hmap g, hgp, map_mul, Polynomial.aeval_C, map_mul, map_natCast]
    have hp' : Polynomial.aeval (θ : L₂) p = (b i : L₂) := hp
    rw [hp']
    rfl
  choose nb gb hnb hgb using hb_poly
  let Ctot : ℕ := ∏ i, nb i
  have hC_pos : 0 < Ctot := Finset.prod_pos fun i _ => hnb i
  refine ⟨Ctot, hC_pos, fun x => ?_⟩
  let g : (𝓞 L₁)[X] := ∑ i, C ((b.repr x i : ℤ) * (∏ j ∈ Finset.univ.erase i, nb j : ℕ) : 𝓞 L₁) * gb i
  refine ⟨g, ?_⟩
  have hsum : Polynomial.aeval θ g = ∑ i, (Ctot : 𝓞 L₂) * (b.repr x i • b i) := by
    simp only [g, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, hgb i, map_mul, map_intCast, map_natCast, zsmul_eq_mul]
    have hprod : (∏ j ∈ Finset.univ.erase i, nb j) * nb i = Ctot :=
      Finset.prod_erase_mul Finset.univ nb (Finset.mem_univ i)
    rw [mul_assoc, ← mul_assoc ((∏ j ∈ Finset.univ.erase i, nb j : ℕ) : 𝓞 L₂),
      ← Nat.cast_mul, hprod]
    ring
  rw [hsum, ← Finset.mul_sum, b.sum_repr x]

/-- Conductor-free splitting homomorphisms: if `b mod v` is a `q`-th power in `𝓞 L₁ ⧸ v`,
and `p = absNorm v` is prime and coprime to `C * q * absNorm (span {b})`, then there are
`d = finrank L₁ L₂` distinct degree-1 primes of `𝓞 L₂` above `v`. -/
lemma d_primes_of_isPow_mod (L₁ L₂ : Type) [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    [Algebra L₁ L₂] (θ : 𝓞 L₂) (hgen : Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) = ⊤)
    {q : ℕ} (hq : 0 < q) (b ζ : 𝓞 L₁) (_ : b ≠ 0) (hζ : IsPrimitiveRoot ζ q)
    (hθ_pow : θ ^ q = NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) b)
    {C₀ : ℕ} (_ : 0 < C₀)
    (hcond : ∀ x : 𝓞 L₂, ∃ g : (𝓞 L₁)[X],
      Polynomial.aeval (R := 𝓞 L₁) (A := 𝓞 L₂)
        (let : Algebra (𝓞 L₁) (𝓞 L₂) := (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)).toAlgebra; θ)
        g = (C₀ : 𝓞 L₂) * x)
    (v : HeightOneSpectrum (𝓞 L₁)) (hp : (Ideal.absNorm v.asIdeal).Prime)
    (hpC : ¬ Ideal.absNorm v.asIdeal ∣ C₀) (hpq : ¬ Ideal.absNorm v.asIdeal ∣ q)
    (hpb : ¬ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {b}))
    (hpow : ∃ r : 𝓞 L₁ ⧸ v.asIdeal, r ^ q = Ideal.Quotient.mk v.asIdeal b) :
    ∃ W : Finset (HeightOneSpectrum (𝓞 L₂)),
      W.card = Module.finrank L₁ L₂ ∧
      ∀ w ∈ W, Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ∧
        w.asIdeal.comap (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)) = v.asIdeal := by
  classical
  let : Algebra (𝓞 L₁) (𝓞 L₂) := (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂)).toAlgebra
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : NeZero q := ⟨hq.ne'⟩
  let k := 𝓞 L₁ ⧸ v.asIdeal
  let π : 𝓞 L₁ →+* k := Ideal.Quotient.mk v.asIdeal
  let p := Ideal.absNorm v.asIdeal
  -- Minimal polynomial P₀ of θ over 𝓞 L₁ using IsIntegrallyClosed API
  let : Algebra (𝓞 L₁) L₂ := ((algebraMap L₁ L₂).comp (algebraMap (𝓞 L₁) L₁)).toAlgebra
  have : IsScalarTower (𝓞 L₁) (𝓞 L₂) L₂ :=
    ⟨fun a b c => by
      simp only [Algebra.smul_def, map_mul, mul_assoc]
      rfl⟩
  have : IsScalarTower (𝓞 L₁) L₁ L₂ :=
    ⟨fun a b c => by
      simp only [Algebra.smul_def, map_mul, mul_assoc]
      rfl⟩
  have hint_θ : IsIntegral (𝓞 L₁) θ := by
    refine ⟨X ^ q - C b, Polynomial.monic_X_pow_sub_C b hq.ne', ?_⟩
    change Polynomial.aeval θ (X ^ q - C b) = 0
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hθ_pow
  let P₀ : (𝓞 L₁)[X] := minpoly (𝓞 L₁) θ
  have hP₀_monic : P₀.Monic := minpoly.monic hint_θ
  have hP₀_map : P₀.map (algebraMap (𝓞 L₁) L₁) = minpoly L₁ (θ : L₂) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions L₁ L₂ hint_θ).symm
  have hP₀_deg : P₀.natDegree = Module.finrank L₁ L₂ := by
    have h1 := IntermediateField.adjoin.finrank (IsIntegral.of_finite L₁ (θ : L₂))
    have htop : IntermediateField.adjoin L₁ ({(θ : L₂)} : Set L₂) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hx : x ∈ Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) := hgen.symm ▸ Algebra.mem_top
      have hsub : (IntermediateField.adjoin L₁ ({(θ : L₂)} : Set L₂)).toSubalgebra =
          Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) :=
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]; exact (IsIntegral.of_finite L₁ (θ : L₂)).isAlgebraic
      change x ∈ (IntermediateField.adjoin L₁ ({(θ : L₂)} : Set L₂)).toSubalgebra
      rw [hsub]; exact hx
    rw [htop, IntermediateField.finrank_top'] at h1
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 L₁) L₁),
      hP₀_map, ← h1]
  have hP₀_dvd_of_aeval : ∀ f : (𝓞 L₁)[X], Polynomial.aeval θ f = 0 → P₀ ∣ f :=
    fun f hf => minpoly.isIntegrallyClosed_dvd hint_θ hf
  have hP₀_dvd_Xq : P₀ ∣ X ^ q - C b :=
    hP₀_dvd_of_aeval (X ^ q - C b) (by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hθ_pow]; exact sub_self _)
  -- Check π C ≠ 0, π b ≠ 0, and π ζ is a primitive q-th root of unity in k
  have hπC : π (C₀ : 𝓞 L₁) ≠ 0 := by
    intro h0
    have hmem : (C₀ : 𝓞 L₁) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem hmem)
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact hpC (hp.dvd_of_dvd_pow hdvd)
  have hπb : π b ≠ 0 := by
    intro h0
    have hmem : b ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact hpb (Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem hmem))
  have hπζ : IsPrimitiveRoot (π ζ) q :=
    hζ.idealQuotient_mk hp.ne_one (hp.coprime_iff_not_dvd.mpr hpq)
  -- X^q - C (π b) splits into q distinct linear factors in k[X]
  obtain ⟨r, hr⟩ := hpow
  have hr_ne : r ≠ 0 := fun h0 => hπb (by rw [← hr, h0, zero_pow hq.ne'])
  let rootFn : Fin q → k := fun j => (π ζ) ^ (j : ℕ) * r
  have hroot_inj : Function.Injective rootFn := fun i j hij =>
    Fin.ext (hπζ.injOn_pow (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr j.2) (mul_right_cancel₀ hr_ne hij))
  have hXq_eq : (X ^ q - C (π b) : k[X]) = ∏ j : Fin q, (X - C (rootFn j)) := by
    have hprod_dvd : (∏ j : Fin q, (X - C (rootFn j))) ∣ (X ^ q - C (π b) : k[X]) := by
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) (fun j _ => ?_)
      · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr fun h => hij (hroot_inj h)))
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        rw [show rootFn j = (π ζ) ^ (j : ℕ) * r from rfl, mul_pow, pow_right_comm,
          hπζ.pow_eq_one, one_pow, one_mul, hr, sub_self]
    have hprod_monic : (∏ j : Fin q, (X - C (rootFn j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ j : Fin q, (X - C (rootFn j))).natDegree = q := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hprod_monic (Polynomial.monic_X_pow_sub_C (π b) hq.ne') hprod_dvd
      (by rw [Polynomial.natDegree_X_pow_sub_C, hprod_deg])
  -- Hence P₀.map π splits with d distinct roots!
  have hPπ_dvd : P₀.map π ∣ (X ^ q - C (π b) : k[X]) := by
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using
      Polynomial.map_dvd π hP₀_dvd_Xq
  have hPπ_monic : (P₀.map π).Monic := hP₀_monic.map π
  have hPπ_deg : (P₀.map π).natDegree = Module.finrank L₁ L₂ := by
    rw [hP₀_monic.natDegree_map π, hP₀_deg]
  have hXq_splits : (X ^ q - C (π b) : k[X]).Splits := by
    rw [hXq_eq]
    exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
  have hPπ_splits : (P₀.map π).Splits := hXq_splits.of_dvd (Polynomial.monic_X_pow_sub_C (π b) hq.ne').ne_zero hPπ_dvd
  have hXq_nd : (X ^ q - C (π b) : k[X]).roots.Nodup := by
    rw [hXq_eq, Polynomial.roots_prod _ _ (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero]
    have h1 : (Finset.univ.val.bind fun j : Fin q => (X - C (rootFn j)).roots) =
        Finset.univ.val.map rootFn := by
      simp [Polynomial.roots_X_sub_C]
    rw [h1]
    exact (Finset.nodup Finset.univ).map hroot_inj
  have hPπ_nd : (P₀.map π).roots.Nodup :=
    Multiset.nodup_of_le (Polynomial.roots.le_of_dvd (Polynomial.monic_X_pow_sub_C _ hq.ne').ne_zero hPπ_dvd) hXq_nd
  let Sroots : Finset k := (P₀.map π).roots.toFinset
  have hSroots_card : Sroots.card = Module.finrank L₁ L₂ := by
    rw [Multiset.toFinset_card_of_nodup hPπ_nd, ← Polynomial.Splits.natDegree_eq_card_roots hPπ_splits, hPπ_deg]
  -- Construct ring hom φ c : 𝓞 L₂ →+* k for each c ∈ Sroots
  choose gOf hgOf using hcond
  have hwell : ∀ c ∈ Sroots, ∀ (g₁ g₂ : (𝓞 L₁)[X]), Polynomial.aeval θ g₁ = Polynomial.aeval θ g₂ →
      Polynomial.eval c (g₁.map π) = Polynomial.eval c (g₂.map π) := by
    intro c hc g₁ g₂ hge
    have hdiff : Polynomial.aeval θ (g₁ - g₂) = 0 := by rw [map_sub, hge, sub_self]
    have hdvd := Polynomial.map_dvd π (hP₀_dvd_of_aeval (g₁ - g₂) hdiff)
    have hroot : Polynomial.eval c (P₀.map π) = 0 :=
      (Polynomial.mem_roots hPπ_monic.ne_zero).mp (Multiset.mem_toFinset.mp hc)
    obtain ⟨t, ht⟩ := hdvd
    have hev := congrArg (Polynomial.eval c) ht
    simp only [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.eval_mul, hroot, zero_mul] at hev
    exact sub_eq_zero.mp hev
  let φHom : (c : k) → c ∈ Sroots → (𝓞 L₂ →+* k) := fun c hc =>
    { toFun := fun x => (π (C₀ : 𝓞 L₁))⁻¹ * Polynomial.eval c ((gOf x).map π)
      map_one' := by
        have h1 : Polynomial.aeval θ (gOf 1) = Polynomial.aeval θ (C (C₀ : 𝓞 L₁)) := by
          rw [hgOf 1, mul_one, Polynomial.aeval_C, map_natCast]
        rw [hwell c hc _ _ h1, Polynomial.map_C, Polynomial.eval_C, inv_mul_cancel₀ hπC]
      map_zero' := by
        have h0 : Polynomial.aeval θ (gOf 0) = Polynomial.aeval θ (0 : (𝓞 L₁)[X]) := by
          rw [hgOf 0, mul_zero, map_zero]
        rw [hwell c hc _ _ h0, Polynomial.map_zero, Polynomial.eval_zero, mul_zero]
      map_add' := fun x y => by
        have ha : Polynomial.aeval θ (gOf (x + y)) = Polynomial.aeval θ (gOf x + gOf y) := by
          rw [map_add, hgOf, hgOf, hgOf, mul_add]
        rw [hwell c hc _ _ ha, Polynomial.map_add, Polynomial.eval_add, mul_add]
      map_mul' := fun x y => by
        have hm : Polynomial.aeval θ (C (C₀ : 𝓞 L₁) * gOf (x * y)) =
            Polynomial.aeval θ (gOf x * gOf y) := by
          rw [map_mul, map_mul, Polynomial.aeval_C, hgOf, hgOf, hgOf]
          have : algebraMap (𝓞 L₁) (𝓞 L₂) (C₀ : 𝓞 L₁) = (C₀ : 𝓞 L₂) := map_natCast _ C₀
          rw [this]; ring
        have he := hwell c hc _ _ hm
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at he
        calc (π (C₀ : 𝓞 L₁))⁻¹ * Polynomial.eval c ((gOf (x * y)).map π)
            = (π (C₀ : 𝓞 L₁))⁻¹ * ((π (C₀ : 𝓞 L₁))⁻¹ * (π (C₀ : 𝓞 L₁) * Polynomial.eval c ((gOf (x * y)).map π))) := by
              rw [← mul_assoc (π (C₀ : 𝓞 L₁))⁻¹ (π (C₀ : 𝓞 L₁)), inv_mul_cancel₀ hπC, one_mul]
          _ = (π (C₀ : 𝓞 L₁))⁻¹ * ((π (C₀ : 𝓞 L₁))⁻¹ * (Polynomial.eval c ((gOf x).map π) *
                Polynomial.eval c ((gOf y).map π))) := by rw [he]
          _ = ((π (C₀ : 𝓞 L₁))⁻¹ * Polynomial.eval c ((gOf x).map π)) *
                ((π (C₀ : 𝓞 L₁))⁻¹ * Polynomial.eval c ((gOf y).map π)) := by ring }
  have hφ_comp : ∀ (c : k) (hc : c ∈ Sroots) (a : 𝓞 L₁),
      φHom c hc (NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) a) = π a := by
    intro c hc a
    show (π (C₀ : 𝓞 L₁))⁻¹ * Polynomial.eval c ((gOf (algebraMap (𝓞 L₁) (𝓞 L₂) a)).map π) = π a
    have ha : Polynomial.aeval θ (gOf (algebraMap (𝓞 L₁) (𝓞 L₂) a)) =
        Polynomial.aeval θ (C ((C₀ : 𝓞 L₁) * a)) := by
      rw [hgOf, Polynomial.aeval_C, map_mul, map_natCast]
    rw [hwell c hc _ _ ha, Polynomial.map_C, Polynomial.eval_C, map_mul, ← mul_assoc,
      inv_mul_cancel₀ hπC, one_mul]
  have hφ_θ : ∀ (c : k) (hc : c ∈ Sroots), φHom c hc θ = c := by
    intro c hc
    show (π (C₀ : 𝓞 L₁))⁻¹ * Polynomial.eval c ((gOf θ).map π) = c
    have hθ : Polynomial.aeval θ (gOf θ) = Polynomial.aeval θ (C (C₀ : 𝓞 L₁) * X) := by
      rw [hgOf, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_natCast]
    rw [hwell c hc _ _ hθ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc,
      inv_mul_cancel₀ hπC, one_mul]
  have hφ_surj : ∀ (c : k) (hc : c ∈ Sroots), Function.Surjective (φHom c hc) := fun c hc y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) a, hφ_comp c hc a⟩
  let wOf : Sroots → HeightOneSpectrum (𝓞 L₂) := fun c =>
    ⟨RingHom.ker (φHom c.1 c.2), RingHom.ker_isPrime _, by
      intro hbot
      have hcard_eq : Nat.card (𝓞 L₂ ⧸ RingHom.ker (φHom c.1 c.2)) = p := by
        rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hφ_surj c.1 c.2)).toEquiv]
        exact rfl
      rw [hbot] at hcard_eq
      have h0 : Ideal.absNorm (⊥ : Ideal (𝓞 L₂)) = 0 := Ideal.absNorm_bot
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h0
      exact hp.ne_zero (hcard_eq.symm.trans h0)⟩
  have hw_inj : Function.Injective wOf := by
    intro c₁ c₂ heq
    have hker : RingHom.ker (φHom c₁.1 c₁.2) = RingHom.ker (φHom c₂.1 c₂.2) :=
      congrArg HeightOneSpectrum.asIdeal heq
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective c₁.1
    have hmem : θ - NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) a ∈
        RingHom.ker (φHom c₁.1 c₁.2) := by
      rw [RingHom.mem_ker, map_sub, hφ_θ c₁.1 c₁.2, hφ_comp c₁.1 c₁.2, ha, sub_self]
    rw [hker, RingHom.mem_ker, map_sub, hφ_θ c₂.1 c₂.2, hφ_comp c₂.1 c₂.2, ha, sub_eq_zero] at hmem
    exact Subtype.ext hmem.symm
  refine ⟨Finset.univ.image wOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_coe, hSroots_card]
  · intro w hw
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hw
    constructor
    · change Nat.card (𝓞 L₂ ⧸ RingHom.ker (φHom c.1 c.2)) = Nat.card k
      exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hφ_surj c.1 c.2)).toEquiv
    · ext a
      simp only [Ideal.mem_comap, wOf, RingHom.mem_ker, hφ_comp c.1 c.2 a]
      exact Ideal.Quotient.eq_zero_iff_mem

/-- Combined Bauer + Splitting lemma: for `L₁ ⊆ L₂` generated by `θ ∈ 𝓞 L₂` with
`2 ≤ finrank L₁ L₂`, `θ^q = b ∈ 𝓞 L₁`, `ζ ∈ 𝓞 L₁` primitive `q`-th root of unity,
and any finite bad set `B`, there is a degree-1 prime `v` of `𝓞 L₁` with `absNorm v ∉ B`
where `b mod v` is NOT a `q`-th power. -/
theorem exists_prime_non_power (L₁ L₂ : Type) [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    [Algebra L₁ L₂] (hd : 2 ≤ Module.finrank L₁ L₂)
    (θ : 𝓞 L₂) (hgen : Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) = ⊤)
    {q : ℕ} (hq : 0 < q) (b ζ : 𝓞 L₁) (hb : b ≠ 0) (hζ : IsPrimitiveRoot ζ q)
    (hθ_pow : θ ^ q = NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) b)
    (B : Finset ℕ) :
    ∃ v : HeightOneSpectrum (𝓞 L₁),
      (Ideal.absNorm v.asIdeal).Prime ∧ Ideal.absNorm v.asIdeal ∉ B ∧
      ∀ r : 𝓞 L₁ ⧸ v.asIdeal, r ^ q ≠ Ideal.Quotient.mk v.asIdeal b := by
  classical
  obtain ⟨C, hC, hcond⟩ := exists_conductor_nat L₁ L₂ θ hgen
  let badN : ℕ := C * q * Ideal.absNorm (Ideal.span {b})
  have hbadN_ne : badN ≠ 0 := by
    have hb_norm : Ideal.absNorm (Ideal.span {b}) ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hb)
    exact mul_ne_zero (mul_ne_zero hC.ne' hq.ne') hb_norm
  let B' : Finset ℕ := B ∪ badN.primeFactors
  obtain ⟨v, hp, hvB', hnot⟩ := bauer_exists_non_split L₁ L₂ hd B'
    (fun v => ∃ r : 𝓞 L₁ ⧸ v.asIdeal, r ^ q = Ideal.Quotient.mk v.asIdeal b)
    (fun v hp hvB' hpow => by
      have hndvd : ¬ Ideal.absNorm v.asIdeal ∣ badN := fun hdvd =>
        hvB' (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hbadN_ne⟩))
      have hpC : ¬ Ideal.absNorm v.asIdeal ∣ C := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
      have hpq : ¬ Ideal.absNorm v.asIdeal ∣ q := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
      have hpb : ¬ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {b}) := fun h => hndvd (dvd_mul_of_dvd_right h _)
      exact d_primes_of_isPow_mod L₁ L₂ θ hgen hq b ζ hb hζ hθ_pow hC hcond v hp hpC hpq hpb hpow)
  refine ⟨v, hp, fun h => hvB' (Finset.mem_union_left _ h), ?_⟩
  push Not at hnot
  exact hnot

end Section4

/-! ## Section 5: Bridge to `R ⊆ K` and Full Proof of `H1` -/

section Section5

/-- From a degree-1 prime `v` of `𝓞 L₁` (`K ⊆ L₁`) with `p = absNorm v ∤ N`, construct a ring
homomorphism `ρ : R →+* 𝓞 L₁ ⧸ v` extending `𝓞 K → 𝓞 L₁ → 𝓞 L₁ ⧸ v`, whose kernel is a nonzero
prime ideal of `R`. -/
lemma exists_ringHom_of_place {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁]
    [Algebra K L₁] (R : Subring K)
    (hInt : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    {N : ℕ} (_ : N ≠ 0) (hClear : ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (v : HeightOneSpectrum (𝓞 L₁)) (hp : (Ideal.absNorm v.asIdeal).Prime)
    (hpN : ¬ Ideal.absNorm v.asIdeal ∣ N) :
    ∃ ρ : R →+* (𝓞 L₁ ⧸ v.asIdeal),
      (RingHom.ker ρ).IsPrime ∧ RingHom.ker ρ ≠ ⊥ ∧
      (∀ (a : 𝓞 K), ρ ⟨(a : K), hInt (a : K) (NumberField.RingOfIntegers.isIntegral_coe a)⟩ =
        Ideal.Quotient.mk v.asIdeal (NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁) a)) := by
  classical
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let π : 𝓞 L₁ →+* (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.mk v.asIdeal
  let ι : 𝓞 K →+* 𝓞 L₁ := NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁)
  have hπN : π (N : 𝓞 L₁) ≠ 0 := by
    intro h0
    have hmem : (N : 𝓞 L₁) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem hmem)
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact hpN (hp.dvd_of_dvd_pow hdvd)
  have hlift : ∀ x : R, ∃ (k : ℕ) (a : 𝓞 K), (N : K) ^ k * (x : K) = (a : K) := by
    intro x
    obtain ⟨k, hk⟩ := hClear x.1 x.2
    exact ⟨k, ⟨(N : K) ^ k * (x : K), hk⟩, rfl⟩
  choose kOf aOf haOf using hlift
  have hwell : ∀ (x : R) (k₁ k₂ : ℕ) (a₁ a₂ : 𝓞 K),
      (N : K) ^ k₁ * (x : K) = (a₁ : K) → (N : K) ^ k₂ * (x : K) = (a₂ : K) →
      (π (N : 𝓞 L₁) ^ k₁)⁻¹ * π (ι a₁) = (π (N : 𝓞 L₁) ^ k₂)⁻¹ * π (ι a₂) := by
    intro x k₁ k₂ a₁ a₂ h1 h2
    have heq : (N : 𝓞 K) ^ k₂ * a₁ = (N : 𝓞 K) ^ k₁ * a₂ := by
      apply IsFractionRing.injective (𝓞 K) K
      simp only [map_mul, map_pow, map_natCast]
      change (N : K) ^ k₂ * (a₁ : K) = (N : K) ^ k₁ * (a₂ : K)
      rw [← h1, ← h2]; ring
    have heq_k := congrArg (fun t => π (ι t)) heq
    simp only [map_mul, map_pow, map_natCast] at heq_k
    have hN_ne : ((N : ℕ) : 𝓞 L₁ ⧸ v.asIdeal) ≠ 0 := by simpa [map_natCast] using hπN
    simp only [map_natCast]
    field_simp [pow_ne_zero k₁ hN_ne, pow_ne_zero k₂ hN_ne]
    linear_combination heq_k
  let ρ : R →+* (𝓞 L₁ ⧸ v.asIdeal) :=
    { toFun := fun x => (π (N : 𝓞 L₁) ^ kOf x)⁻¹ * π (ι (aOf x))
      map_one' := by
        have h := hwell 1 (kOf 1) 0 (aOf 1) 1 (haOf 1) (by simp)
        simpa using h
      map_zero' := by
        have h := hwell 0 (kOf 0) 0 (aOf 0) 0 (haOf 0) (by simp)
        simpa using h
      map_add' := fun x y => by
        have hsum : (N : K) ^ (kOf x + kOf y) * ((x + y : R) : K) =
            (((N : 𝓞 K) ^ kOf y * aOf x + (N : 𝓞 K) ^ kOf x * aOf y : 𝓞 K) : K) := by
          change (N : K) ^ (kOf x + kOf y) * ((x : K) + (y : K)) =
            algebraMap (𝓞 K) K ((N : 𝓞 K) ^ kOf y * aOf x + (N : 𝓞 K) ^ kOf x * aOf y)
          rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
          change (N : K) ^ (kOf x + kOf y) * ((x : K) + (y : K)) =
            (N : K) ^ kOf y * (aOf x : K) + (N : K) ^ kOf x * (aOf y : K)
          rw [← haOf x, ← haOf y, pow_add]; ring
        have h := hwell (x + y) (kOf (x + y)) (kOf x + kOf y) (aOf (x + y))
          ((N : 𝓞 K) ^ kOf y * aOf x + (N : 𝓞 K) ^ kOf x * aOf y) (haOf (x + y)) hsum
        have hN_ne : ((N : ℕ) : 𝓞 L₁ ⧸ v.asIdeal) ≠ 0 := by simpa [map_natCast] using hπN
        rw [h]
        simp only [map_add, map_mul, map_pow, map_natCast, pow_add]
        field_simp [pow_ne_zero (kOf x) hN_ne, pow_ne_zero (kOf y) hN_ne]
      map_mul' := fun x y => by
        have hmul : (N : K) ^ (kOf x + kOf y) * ((x * y : R) : K) = ((aOf x * aOf y : 𝓞 K) : K) := by
          change (N : K) ^ (kOf x + kOf y) * ((x : K) * (y : K)) = algebraMap (𝓞 K) K (aOf x * aOf y)
          rw [map_mul]
          change (N : K) ^ (kOf x + kOf y) * ((x : K) * (y : K)) = (aOf x : K) * (aOf y : K)
          rw [← haOf x, ← haOf y, pow_add]; ring
        have h := hwell (x * y) (kOf (x * y)) (kOf x + kOf y) (aOf (x * y)) (aOf x * aOf y)
          (haOf (x * y)) hmul
        rw [h, map_mul, map_mul, pow_add, mul_inv]
        ring }
  refine ⟨ρ, RingHom.ker_isPrime ρ, ?_, ?_⟩
  · intro hbot
    let pNat := Ideal.absNorm v.asIdeal
    have hp_mem : (pNat : R) ∈ RingHom.ker ρ := by
      rw [RingHom.mem_ker, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem v.asIdeal)
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp_zero : (pNat : K) = 0 := congrArg (fun t : R => (t : K)) hp_mem
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp_zero)
  · intro a
    let x : R := ⟨(a : K), hInt (a : K) (NumberField.RingOfIntegers.isIntegral_coe a)⟩
    have h := hwell x (kOf x) 0 (aOf x) a (haOf x) (by simp [x])
    simpa [ρ, x] using h

lemma finrank_ge_two_of_not_surj {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra L₁ L₂]
    [FiniteDimensional L₁ L₂] {y : L₂} (hy : ∀ a : L₁, algebraMap L₁ L₂ a ≠ y) :
    2 ≤ Module.finrank L₁ L₂ := by
  by_contra hlt
  have hpos : 0 < Module.finrank L₁ L₂ := Module.finrank_pos
  have h1 : Module.finrank L₁ L₂ = 1 := by omega
  have hinj : Function.Injective (Algebra.linearMap L₁ L₂) := (algebraMap L₁ L₂).injective
  have hrank : Module.finrank L₁ (LinearMap.range (Algebra.linearMap L₁ L₂)) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have htop : LinearMap.range (Algebra.linearMap L₁ L₂) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans h1.symm)
  have hmem : y ∈ LinearMap.range (Algebra.linearMap L₁ L₂) := htop.symm ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := hmem
  exact hy a ha

lemma intermediateField_finrank_ge_two {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {L₁ L₂ : IntermediateField K Ω} (h : L₁ ≤ L₂) [FiniteDimensional K L₂]
    {y : Ω} (hy2 : y ∈ L₂) (hy1 : y ∉ L₁) :
    let _ : Algebra L₁ L₂ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    2 ≤ Module.finrank L₁ L₂ := by
  let _ : Algebra L₁ L₂ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L₁ L₂ := ⟨fun k a b => Subtype.ext (by
    change (k • (a : Ω)) * (b : Ω) = k • ((a : Ω) * (b : Ω)); rw [smul_mul_assoc])⟩
  have : FiniteDimensional L₁ L₂ := Module.Finite.of_restrictScalars_finite K L₁ L₂
  exact finrank_ge_two_of_not_surj (L₁ := L₁) (L₂ := L₂) (y := ⟨y, hy2⟩) fun a ha =>
    hy1 (by have hval : (a : Ω) = y := congrArg Subtype.val ha; exact hval ▸ a.2)

lemma isIntegral_of_pow_pos {R A : Type*} [CommRing R] [Nontrivial R] [CommRing A] [Algebra R A]
    {x : A} {q : ℕ} (hq : 0 < q) (h : IsIntegral R (x ^ q)) : IsIntegral R x := by
  obtain ⟨p, hp_monic, hp_eval⟩ := h
  refine ⟨p.comp (X ^ q), hp_monic.comp (Polynomial.monic_X_pow q) (by
    rw [Polynomial.natDegree_X_pow]; exact hq.ne'), ?_⟩
  change Polynomial.aeval x (p.comp (X ^ q)) = 0
  rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]
  exact hp_eval

/-- Main Theorem: standalone proof of `OMA.R_arxiv_2609_16392_R1.H1` (Schinzel's theorem). -/
private lemma residue_unit_isPow_of_root (K L₁ : Type) [Field K] [NumberField K]
    [Field L₁] [NumberField L₁] [Algebra K L₁]
    (R : Subring K) (hInt : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    {N : ℕ} (u : Rˣ) (α : Kˣ) (hα_val : (α : K) = ((u : R) : K))
    (kα : ℕ) (hkα : IsIntegral ℤ ((N : K) ^ kα * (α : K)))
    (v : HeightOneSpectrum (𝓞 L₁)) (hp : (Ideal.absNorm v.asIdeal).Prime)
    (hpN : ¬ Ideal.absNorm v.asIdeal ∣ N)
    (ρ : R →+* 𝓞 L₁ ⧸ v.asIdeal)
    (hρ_int : ∀ a : 𝓞 K, ρ ⟨(a : K), hInt (a : K) (NumberField.RingOfIntegers.isIntegral_coe a)⟩ =
      Ideal.Quotient.mk v.asIdeal (NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁) a))
    {q : ℕ} (hq : 0 < q) (αr : L₁) (hαr : αr ^ q = algebraMap K L₁ (α : K)) :
    let _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    ∃ wF : (𝓞 L₁ ⧸ v.asIdeal)ˣ, (u.isUnit.map ρ).unit = wF ^ q := by
  classical
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let kF := 𝓞 L₁ ⧸ v.asIdeal
  let π : 𝓞 L₁ →+* kF := Ideal.Quotient.mk v.asIdeal
  have hπN : π (N : 𝓞 L₁) ≠ 0 := by
    intro h0
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem
      (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact hpN (hp.dvd_of_dvd_pow hdvd)
  have hαr_int : IsIntegral ℤ ((N : L₁) ^ kα * αr) := by
    have hpow_int : IsIntegral ℤ (((N : L₁) ^ kα * αr) ^ q) := by
      rw [mul_pow, ← pow_mul, hαr]
      have h1 : (N : L₁) ^ (kα * q) * algebraMap K L₁ (α : K) =
          algebraMap K L₁ ((N : K) ^ (kα * (q - 1)) * ((N : K) ^ kα * (α : K))) := by
        simp only [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add]
        congr 2
        calc kα * q = kα * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq]
          _ = kα * (q - 1) + kα := by ring
      rw [h1]
      exact IsIntegral.map (algebraMap K L₁).toIntAlgHom ((IsIntegral.pow (isIntegral_natCast (R := ℤ) (a := N)) _).mul hkα)
    exact isIntegral_of_pow_pos hq hpow_int
  let αrO : 𝓞 L₁ := ⟨(N : L₁) ^ kα * αr, hαr_int⟩
  let w_u : kF := (π (N : 𝓞 L₁) ^ kα)⁻¹ * π αrO
  have hρu_pow : ρ (u : R) = w_u ^ q := by
    have h1 : ρ ((N : R) ^ (kα * q) * (u : R)) = (π αrO) ^ q := by
      have hint_prod : IsIntegral ℤ ((N : K) ^ (kα * q) * (α : K)) := by
        have heq : (N : K) ^ (kα * q) * (α : K) =
            (N : K) ^ (kα * (q - 1)) * ((N : K) ^ kα * (α : K)) := by
          rw [← mul_assoc, ← pow_add]; congr 2
          calc kα * q = kα * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq]
            _ = kα * (q - 1) + kα := by ring
        rw [heq]; exact (IsIntegral.pow (isIntegral_natCast (R := ℤ) (a := N)) _).mul hkα
      let prodO : 𝓞 K := ⟨(N : K) ^ (kα * q) * (α : K), hint_prod⟩
      have hprod_eq : (N : R) ^ (kα * q) * (u : R) =
          ⟨(prodO : K), hInt _ (NumberField.RingOfIntegers.isIntegral_coe prodO)⟩ :=
        Subtype.ext (by simp [prodO, hα_val])
      rw [hprod_eq, hρ_int prodO, ← map_pow]
      congr 1
      apply IsFractionRing.injective (𝓞 L₁) L₁
      change algebraMap K L₁ ((N : K) ^ (kα * q) * (α : K)) = ((N : L₁) ^ kα * αr) ^ q
      rw [mul_pow, ← pow_mul, hαr, map_mul, map_pow, map_natCast]
    rw [map_mul, map_pow, map_natCast] at h1
    have hNne : ((N : ℕ) : kF) ^ (kα * q) ≠ 0 := by
      simpa [map_natCast] using pow_ne_zero (kα * q) hπN
    rw [show w_u = (π (N : 𝓞 L₁) ^ kα)⁻¹ * π αrO from rfl, map_natCast, mul_pow, inv_pow, ← pow_mul]
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
  let uF : kFˣ := (u.isUnit.map ρ).unit
  have hwu_ne : w_u ≠ 0 := fun h0 => by
    have : ρ (u : R) = 0 := by rw [hρu_pow, h0, zero_pow hq.ne']
    exact uF.ne_zero this
  exact ⟨Units.mk0 w_u hwu_ne, Units.ext (by simpa [uF] using hρu_pow)⟩

private theorem schinzel_case2b_residue (K L₁ : Type) [Field K] [NumberField K]
    [Field L₁] [NumberField L₁] [Algebra K L₁]
    (R : Subring K) (hInt : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    {N : ℕ} (hN : N ≠ 0) (hClearN : ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (u : Rˣ) (c0 c1 : R) (hc1K : (c1 : K) ≠ 0)
    (hzero' : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → ∃ n : ℤ, c0 + c1 * ((u ^ n : Rˣ) : R) ∈ p)
    (α : Kˣ) (hα_val : (α : K) = ((u : R) : K))
    (kα : ℕ) (hkα : IsIntegral ℤ ((N : K) ^ kα * (α : K)))
    (m0 : ℕ) (c1' : 𝓞 K) (hc1'_val : (c1' : K) = (N : K) ^ m0 * (c1 : K))
    (β : Kˣ) (hβ_def : (β : K) = -(c0 : K) / (c1 : K))
    (m : ℤ) (d₀ : ℕ) (hd₀_pos : 0 < d₀) (ζ : K) (hd₀_one : ζ ^ d₀ = 1)
    (hβ_ζ : (β : K) = ζ * (α : K) ^ m)
    {ℓ k₀ t : ℕ} (hℓ : ℓ.Prime) (ηO : 𝓞 K) (hηO_prim : IsPrimitiveRoot ηO ℓ)
    (hη_pow : (ηO : K) = ζ ^ t)
    (bO : 𝓞 L₁) (hbO_prim : IsPrimitiveRoot bO (ℓ ^ k₀))
    (αkL1 : L₁) (hαk_pow : αkL1 ^ (ℓ ^ k₀) = algebraMap K L₁ (α : K))
    (v : HeightOneSpectrum (𝓞 L₁)) (hp : (Ideal.absNorm v.asIdeal).Prime)
    (hpN : ¬ Ideal.absNorm v.asIdeal ∣ N) (hpℓ : ¬ Ideal.absNorm v.asIdeal ∣ ℓ)
    (hpc1 : ¬ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {c1'}))
    (hnot_pow : ∀ r : 𝓞 L₁ ⧸ v.asIdeal, r ^ ℓ ≠ Ideal.Quotient.mk v.asIdeal bO) : False := by
  classical
  obtain ⟨ρ, hρ_prime, hρ_ne, hρ_int⟩ := exists_ringHom_of_place R hInt hN hClearN v hp hpN
  obtain ⟨n, hn⟩ := hzero' (RingHom.ker ρ) hρ_prime hρ_ne
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let kF := 𝓞 L₁ ⧸ v.asIdeal
  let π : 𝓞 L₁ →+* kF := Ideal.Quotient.mk v.asIdeal
  let ι : 𝓞 K →+* 𝓞 L₁ := NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁)
  have : NeZero (ℓ ^ k₀) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hπbO : IsPrimitiveRoot (π bO) (ℓ ^ k₀) :=
    hbO_prim.idealQuotient_mk hp.ne_one ((hp.coprime_iff_not_dvd.mpr hpℓ).pow_right k₀)
  have hπ_η : IsPrimitiveRoot (π (ι ηO)) ℓ := by
    have hιη : IsPrimitiveRoot (ι ηO) ℓ :=
      hηO_prim.map_of_injective (by
        intro a b hab
        apply IsFractionRing.injective (𝓞 K) K
        apply (algebraMap K L₁).injective
        have := congrArg (algebraMap (𝓞 L₁) L₁) hab
        simpa [ι] using this)
    exact hιη.idealQuotient_mk hp.ne_one (hp.coprime_iff_not_dvd.mpr hpℓ)
  have : Fintype kF := Fintype.ofFinite kF
  have hcard_kF : Fintype.card kF = Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card]; rfl
  have hcard_units : Fintype.card kFˣ = Ideal.absNorm v.asIdeal - 1 := by
    rw [Fintype.card_units, hcard_kF]
  let bU : kFˣ := Units.mk0 (π bO) (hπbO.ne_zero (pow_ne_zero _ hℓ.ne_zero))
  have hbU_ord : orderOf bU = ℓ ^ k₀ := by
    rw [← orderOf_units]; exact hπbO.eq_orderOf.symm
  have hℓk_dvd : ℓ ^ k₀ ∣ Ideal.absNorm v.asIdeal - 1 := by
    rw [← hcard_units, ← hbU_ord]; exact orderOf_dvd_card
  obtain ⟨s, hs⟩ := hℓk_dvd
  have hs_ndvd : ¬ ℓ ∣ s := by
    intro ⟨s', hs'⟩
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic kFˣ)
    have hord_g : orderOf g = Ideal.absNorm v.asIdeal - 1 := by
      rw [← hcard_units, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
    obtain ⟨e_b, he_b⟩ := Subgroup.mem_zpowers_iff.mp (hg bU)
    have h1 : g ^ (e_b * ((ℓ ^ k₀ : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, he_b, zpow_natCast, ← hbU_ord, pow_orderOf_eq_one]
    have hdvd_e : ((Ideal.absNorm v.asIdeal - 1 : ℕ) : ℤ) ∣ e_b * ((ℓ ^ k₀ : ℕ) : ℤ) := by
      rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hs, hs'] at hdvd_e
    push_cast at hdvd_e
    have hℓ_dvd_e : (ℓ : ℤ) ∣ e_b := by
      obtain ⟨q', hq'⟩ := hdvd_e
      have hne : ((ℓ : ℤ) ^ k₀) ≠ 0 := pow_ne_zero k₀ (Int.natCast_ne_zero.mpr hℓ.ne_zero)
      have h2 : e_b = (ℓ : ℤ) * ((s' : ℤ) * q') := by
        apply mul_right_cancel₀ hne
        calc e_b * (ℓ : ℤ) ^ k₀ = (ℓ : ℤ) ^ k₀ * ((ℓ : ℤ) * (s' : ℤ)) * q' := hq'
          _ = (ℓ : ℤ) * ((s' : ℤ) * q') * (ℓ : ℤ) ^ k₀ := by ring
      exact ⟨(s' : ℤ) * q', h2⟩
    obtain ⟨e', he'⟩ := hℓ_dvd_e
    apply hnot_pow ((g ^ e' : kFˣ) : kF)
    have : (g ^ e') ^ ℓ = bU := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, ← he', he_b]
    exact congrArg Units.val this
  let uF : kFˣ := (u.isUnit.map ρ).unit
  obtain ⟨wF, huF_pow⟩ := residue_unit_isPow_of_root K L₁ R hInt u α hα_val kα hkα
    v hp hpN ρ hρ_int (pow_pos hℓ.pos k₀) αkL1 hαk_pow
  change uF = wF ^ (ℓ ^ k₀) at huF_pow
  have hρc1_ne : ρ c1 ≠ 0 := by
    have h1 : ρ ((N : R) ^ m0 * c1) = π (ι c1') := by
      have heq : (N : R) ^ m0 * c1 = ⟨(c1' : K), hInt _ (NumberField.RingOfIntegers.isIntegral_coe c1')⟩ :=
        Subtype.ext (by simp [hc1'_val])
      rw [heq, hρ_int c1']
    rw [map_mul, map_pow, map_natCast] at h1
    intro h0
    rw [h0, mul_zero] at h1
    have hmem : ι c1' ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
    have hnorm_dvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {c1'}) := by
      have hnat : ((Ideal.absNorm (Ideal.span {c1'}) : ℕ) : 𝓞 K) ∈ Ideal.span {c1'} :=
        Ideal.absNorm_mem _
      obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton.mp hnat
      have hnat_in_v : ((Ideal.absNorm (Ideal.span {c1'}) : ℕ) : 𝓞 L₁) ∈ v.asIdeal := by
        have := congrArg ι hq'
        rw [map_natCast, map_mul] at this
        rw [this]; exact Ideal.mul_mem_right _ _ hmem
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem hnat_in_v)
      rw [Ideal.absNorm_span_natCast] at hdvd
      exact hp.dvd_of_dvd_pow hdvd
    exact hpc1 hnorm_dvd
  have hζ_int : IsIntegral ℤ ζ := ⟨X ^ d₀ - 1, Polynomial.monic_X_pow_sub_C _ hd₀_pos.ne', by simp [hd₀_one]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  have hu_map : ∀ k : ℤ, ρ ((u ^ k : Rˣ) : R) = ((uF ^ k : kFˣ) : kF) := fun k => by
    have h : Units.map (ρ : R →* kF) (u ^ k) = uF ^ k := by
      rw [map_zpow]; congr 1; exact Units.ext rfl
    exact congrArg Units.val h
  have hρ_eq1 : ρ c0 + ρ c1 * ((uF ^ n : kFˣ) : kF) = 0 := by
    have h1 : ρ (c0 + c1 * ((u ^ n : Rˣ) : R)) = 0 := hn
    rw [map_add, map_mul, hu_map n] at h1
    exact h1
  have hρ_eq2 : ρ c0 + ρ c1 * (π (ι ζO) * ((uF ^ m : kFˣ) : kF)) = 0 := by
    have hrel_K : (c0 : K) + (c1 : K) * (ζ * (α : K) ^ m) = 0 := by
      rw [← hβ_ζ, hβ_def, mul_div_cancel₀ _ hc1K]; ring
    let ζR : R := ⟨ζ, hInt ζ hζ_int⟩
    have hrel_R : c0 + c1 * (ζR * ((u ^ m : Rˣ) : R)) = 0 := by
      apply Subtype.ext
      have hu_zpow : (((u ^ m : Rˣ) : R) : K) = (α : K) ^ m := by
        have h : Units.map (R.subtype : R →* K) (u ^ m) = α ^ m := by
          rw [map_zpow]; congr 1; exact Units.ext hα_val.symm
        exact (congrArg Units.val h).trans (Units.val_zpow_eq_zpow_val α m)
      simpa [ζR, hu_zpow] using hrel_K
    have h1 := congrArg ρ hrel_R
    have hζ_map : ρ ζR = π (ι ζO) := hρ_int ζO
    rw [map_zero, map_add, map_mul, map_mul, hζ_map, hu_map m] at h1
    exact h1
  have hu_nm : ((uF ^ (n - m) : kFˣ) : kF) = π (ι ζO) := by
    have h1 : ρ c1 * ((uF ^ n : kFˣ) : kF) = ρ c1 * (π (ι ζO) * ((uF ^ m : kFˣ) : kF)) := by
      linear_combination hρ_eq1 - hρ_eq2
    have h2 := mul_left_cancel₀ hρc1_ne h1
    rw [zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
    have h3 := congrArg (· * (((uF ^ m : kFˣ) : kF))⁻¹) h2
    rwa [mul_assoc, mul_inv_cancel₀ (uF ^ m).ne_zero, mul_one] at h3
  have hη_eq : ((uF ^ ((n - m) * (t : ℤ)) : kFˣ) : kF) = π (ι ηO) := by
    rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, hu_nm, ← map_pow, ← map_pow]
    congr 2
    apply Subtype.ext
    change ζ ^ t = (ηO : K)
    exact hη_pow.symm
  have hη_s : (π (ι ηO)) ^ s = 1 := by
    rw [← hη_eq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, huF_pow,
      ← zpow_natCast, ← zpow_mul]
    have hexp : ((ℓ ^ k₀ : ℕ) : ℤ) * ((n - m) * (t : ℤ) * (s : ℤ)) =
        ((Ideal.absNorm v.asIdeal - 1 : ℕ) : ℤ) * ((n - m) * (t : ℤ)) := by
      rw [hs]; push_cast; ring
    rw [hexp, zpow_mul, zpow_natCast, ← hcard_units, pow_card_eq_one, one_zpow, Units.val_one]
  exact hs_ndvd (hπ_η.dvd_of_pow_eq_one s hη_s)

private theorem schinzel_case2b (K : Type) [Field K] [NumberField K]
    (R : Subring K) (hInt : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    {N : ℕ} (hN : N ≠ 0) (hClearN : ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (u : Rˣ) (c0 c1 : R) (hc1K : (c1 : K) ≠ 0)
    (hzero' : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → ∃ n : ℤ, c0 + c1 * ((u ^ n : Rˣ) : R) ∈ p)
    (α : Kˣ) (hα_val : (α : K) = ((u : R) : K))
    (hroot : ∀ m : ℕ, 0 < m → (α : K) ^ m ≠ 1)
    (kα : ℕ) (hkα : IsIntegral ℤ ((N : K) ^ kα * (α : K)))
    (m0 : ℕ) (c0' c1' : 𝓞 K)
    (hc0'_val : (c0' : K) = (N : K) ^ m0 * (c0 : K))
    (hc1'_val : (c1' : K) = (N : K) ^ m0 * (c1 : K))
    (hc0'_ne : c0' ≠ 0) (hc1'_ne : c1' ≠ 0)
    (β : Kˣ) (hβ_def : (β : K) = -(c0 : K) / (c1 : K))
    (m : ℤ) (d₀ : ℕ) (hd₀_pos : 0 < d₀) (ζ : K) (hd₀_one : ζ ^ d₀ = 1)
    (hβ_ζ : (β : K) = ζ * (α : K) ^ m) (hζ1 : ζ ≠ 1) : False := by
  classical
  have _ := hc0'_val
  have hζ_fin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨d₀, hd₀_pos, hd₀_one⟩
  have hord_ge2 : 2 ≤ orderOf ζ := by
    have hpos := orderOf_pos_iff.mpr hζ_fin
    have hne1 : orderOf ζ ≠ 1 := fun h1 => hζ1 (orderOf_eq_one_iff.mp h1)
    omega
  obtain ⟨ℓ, hℓ, hℓ_dvd⟩ := Nat.exists_prime_and_dvd (by omega : orderOf ζ ≠ 1)
  obtain ⟨t, ht⟩ := hℓ_dvd
  let η : K := ζ ^ t
  have ht_pos : 0 < t := by
    have : 0 < orderOf ζ := by omega
    rw [ht] at this; exact Nat.pos_of_mul_pos_left this
  have hη_ord : orderOf η = ℓ := by
    rw [show η = ζ ^ t from rfl, field_orderOf_pow t ht_pos.ne', ht, mul_comm ℓ t,
      Nat.gcd_eq_right (dvd_mul_right t ℓ), Nat.mul_div_cancel_left _ ht_pos]
  have hη_prim : IsPrimitiveRoot η ℓ := by
    rw [← hη_ord]; exact IsPrimitiveRoot.orderOf η
  have hη_int : IsIntegral ℤ η := ⟨X ^ ℓ - 1, Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero, by
    simp [hη_prim.pow_eq_one]⟩
  let ηO : 𝓞 K := ⟨η, hη_int⟩
  have hηO_prim : IsPrimitiveRoot ηO ℓ :=
    (IsPrimitiveRoot.map_iff_of_injective (IsFractionRing.injective (𝓞 K) K)).mp hη_prim
  obtain ⟨k₀, hk₀, ζk, ζk1, αk, hζk_prim, hζk1_pow, hαk_pow, hζk1_not⟩ :=
    exists_zeta_notMem_kummer K hℓ α hroot
  let Ω := AlgebraicClosure K
  let L₁ : IntermediateField K Ω := IntermediateField.adjoin K {ζk, αk}
  let L₂ : IntermediateField K Ω := IntermediateField.adjoin K {ζk, αk, ζk1}
  have hL1_le_L2 : L₁ ≤ L₂ := IntermediateField.adjoin.mono K _ _ (by
    intro x hx; rcases hx with rfl | rfl <;> simp)
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hL1_le_L2).toRingHom.toAlgebra
  have hint_ζk : IsIntegral K ζk :=
    ⟨X ^ (ℓ ^ k₀) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero), by simp [hζk_prim.pow_eq_one]⟩
  have hint_αk : IsIntegral K αk :=
    ⟨X ^ (ℓ ^ k₀) - C (α : K), Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero), by simp [hαk_pow]⟩
  have hint_ζk1 : IsIntegral K ζk1 :=
    ⟨X ^ (ℓ ^ (k₀ + 1)) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero), by
      simp [pow_succ', pow_mul, hζk1_pow, hζk_prim.pow_eq_one]⟩
  have : FiniteDimensional K L₁ := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl; exact hint_ζk; exact hint_αk
  have : FiniteDimensional K L₂ := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl | rfl; exact hint_ζk; exact hint_αk; exact hint_ζk1
  have : NumberField L₁ := NumberField.of_module_finite K L₁
  have : NumberField L₂ := NumberField.of_module_finite K L₂
  let θL2 : L₂ := ⟨ζk1, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hθ_int : IsIntegral ℤ θL2 := by
    refine ⟨X ^ (ℓ ^ (k₀ + 1)) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero), ?_⟩
    change Polynomial.aeval θL2 (X ^ (ℓ ^ (k₀ + 1)) - 1) = 0
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
    apply Subtype.ext
    change ζk1 ^ (ℓ ^ (k₀ + 1)) = 1
    rw [pow_succ', pow_mul, hζk1_pow, hζk_prim.pow_eq_one]
  let θ : 𝓞 L₂ := ⟨θL2, hθ_int⟩
  have hgen : Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hsub_L2 : L₂.toSubalgebra = Algebra.adjoin K ({ζk, αk, ζk1} : Set Ω) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => by
        rcases hz with rfl | rfl | rfl
        · exact hint_ζk.isAlgebraic
        · exact hint_αk.isAlgebraic
        · exact hint_ζk1.isAlgebraic
    have hy : (y : Ω) ∈ Algebra.adjoin K ({ζk, αk, ζk1} : Set Ω) := hsub_L2 ▸ y.2
    have hsub : Algebra.adjoin K ({ζk, αk, ζk1} : Set Ω) ≤
        ((Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)).restrictScalars K).map L₂.val := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact ⟨algebraMap L₁ L₂ ⟨ζk, IntermediateField.subset_adjoin K _ (by simp)⟩,
          Subalgebra.algebraMap_mem (Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)) _, rfl⟩
      · rw [hz]; exact ⟨algebraMap L₁ L₂ ⟨αk, IntermediateField.subset_adjoin K _ (by simp)⟩,
          Subalgebra.algebraMap_mem (Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)) _, rfl⟩
      · rw [hz]; exact ⟨θL2, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
    obtain ⟨w, hw, hwy⟩ := hsub hy
    have : w = y := Subtype.ext hwy
    exact this ▸ hw
  have hd_ge2 : 2 ≤ Module.finrank L₁ L₂ :=
    intermediateField_finrank_ge_two hL1_le_L2 (IntermediateField.subset_adjoin K _ (by simp)) hζk1_not
  let ζkL1 : L₁ := ⟨ζk, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hζkL1_int : IsIntegral ℤ ζkL1 := by
    refine ⟨X ^ (ℓ ^ k₀) - 1, Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓ.ne_zero), ?_⟩
    change Polynomial.aeval ζkL1 (X ^ (ℓ ^ k₀) - 1) = 0
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
    apply Subtype.ext
    exact hζk_prim.pow_eq_one
  let bO : 𝓞 L₁ := ⟨ζkL1, hζkL1_int⟩
  have hbO_prim : IsPrimitiveRoot bO (ℓ ^ k₀) := by
    have hinj : Function.Injective (L₁.val.toRingHom.comp (algebraMap (𝓞 L₁) L₁)) :=
      Subtype.val_injective.comp (IsFractionRing.injective (𝓞 L₁) L₁)
    exact (IsPrimitiveRoot.map_iff_of_injective (f := L₁.val.toRingHom.comp (algebraMap (𝓞 L₁) L₁)) hinj).mp hζk_prim
  have hbO_ne : bO ≠ 0 := hbO_prim.ne_zero (pow_ne_zero _ hℓ.ne_zero)
  let ζℓO : 𝓞 L₁ := bO ^ (ℓ ^ (k₀ - 1))
  have hζℓO_prim : IsPrimitiveRoot ζℓO ℓ := by
    have h1 : ℓ ^ k₀ = ℓ ^ (k₀ - 1) * ℓ := by rw [← pow_succ, Nat.sub_add_cancel hk₀]
    exact hbO_prim.pow (pow_pos hℓ.pos k₀) h1
  have hθ_pow : θ ^ ℓ = NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) bO := by
    apply Subtype.ext
    apply Subtype.ext
    change ζk1 ^ ℓ = ζk
    exact hζk1_pow
  let badB_num : ℕ := N * ℓ * Ideal.absNorm (Ideal.span {c0'}) * Ideal.absNorm (Ideal.span {c1'})
  have hbadB_ne : badB_num ≠ 0 := by
    have h0 : Ideal.absNorm (Ideal.span {c0'}) ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hc0'_ne)
    have h1 : Ideal.absNorm (Ideal.span {c1'}) ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hc1'_ne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN hℓ.ne_zero) h0) h1
  let B : Finset ℕ := badB_num.primeFactors
  obtain ⟨v, hp, hvB, hnot_pow⟩ := exists_prime_non_power L₁ L₂ hd_ge2 θ hgen hℓ.pos bO ζℓO
    hbO_ne hζℓO_prim hθ_pow B
  have hp_ndvd : ¬ Ideal.absNorm v.asIdeal ∣ badB_num := fun hd =>
    hvB (Nat.mem_primeFactors.mpr ⟨hp, hd, hbadB_ne⟩)
  have hpN : ¬ Ideal.absNorm v.asIdeal ∣ N := fun h =>
    hp_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hpℓ : ¬ Ideal.absNorm v.asIdeal ∣ ℓ := fun h =>
    hp_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hpc1 : ¬ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {c1'}) := fun h =>
    hp_ndvd (dvd_mul_of_dvd_right h _)
  let αkL1 : L₁ := ⟨αk, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hαkL1_pow : αkL1 ^ (ℓ ^ k₀) = algebraMap K L₁ (α : K) := Subtype.ext hαk_pow
  exact schinzel_case2b_residue K L₁ R hInt hN hClearN u c0 c1 hc1K hzero' α hα_val
    kα hkα m0 c1' hc1'_val β hβ_def m d₀ hd₀_pos ζ hd₀_one hβ_ζ hℓ ηO hηO_prim rfl
    bO hbO_prim αkL1 hαkL1_pow v hp hpN hpℓ hpc1 hnot_pow

private theorem schinzel_case2a_residue (K L₁ : Type) [Field K] [NumberField K]
    [Field L₁] [NumberField L₁] [Algebra K L₁]
    (R : Subring K) (hInt : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    {N : ℕ} (hN : N ≠ 0) (hClearN : ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (u : Rˣ) (c0 c1 : R)
    (hzero' : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → ∃ n : ℤ, c0 + c1 * ((u ^ n : Rˣ) : R) ∈ p)
    (α : Kˣ) (hα_val : (α : K) = ((u : R) : K))
    (kα : ℕ) (hkα : IsIntegral ℤ ((N : K) ^ kα * (α : K)))
    (m0 : ℕ) (c0' c1' : 𝓞 K)
    (hc0'_val : (c0' : K) = (N : K) ^ m0 * (c0 : K))
    (hc1'_val : (c1' : K) = (N : K) ^ m0 * (c1 : K))
    {q : ℕ} (hq_pos : 0 < q) (αrL1 : L₁) (hαr_pow : αrL1 ^ q = algebraMap K L₁ (α : K))
    (v : HeightOneSpectrum (𝓞 L₁)) (hp : (Ideal.absNorm v.asIdeal).Prime)
    (hpN : ¬ Ideal.absNorm v.asIdeal ∣ N)
    (hnot_pow : ∀ r : 𝓞 L₁ ⧸ v.asIdeal,
      r ^ q ≠ Ideal.Quotient.mk v.asIdeal
        (NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁) (-c0' * c1' ^ (q - 1)))) : False := by
  classical
  obtain ⟨ρ, hρ_prime, hρ_ne, hρ_int⟩ := exists_ringHom_of_place R hInt hN hClearN v hp hpN
  obtain ⟨n, hn⟩ := hzero' (RingHom.ker ρ) hρ_prime hρ_ne
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 L₁ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let kF := 𝓞 L₁ ⧸ v.asIdeal
  let π : 𝓞 L₁ →+* kF := Ideal.Quotient.mk v.asIdeal
  let ι : 𝓞 K →+* 𝓞 L₁ := NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁)
  let uF : kFˣ := (u.isUnit.map ρ).unit
  obtain ⟨wF, huF_pow⟩ := residue_unit_isPow_of_root K L₁ R hInt u α hα_val kα hkα
    v hp hpN ρ hρ_int hq_pos αrL1 hαr_pow
  change uF = wF ^ q at huF_pow
  have hρc0' : ρ ((N : R) ^ m0 * c0) = π (ι c0') := by
    have heq : (N : R) ^ m0 * c0 = ⟨(c0' : K), hInt _ (NumberField.RingOfIntegers.isIntegral_coe c0')⟩ :=
      Subtype.ext (by simp [hc0'_val])
    rw [heq, hρ_int c0']
  have hρc1' : ρ ((N : R) ^ m0 * c1) = π (ι c1') := by
    have heq : (N : R) ^ m0 * c1 = ⟨(c1' : K), hInt _ (NumberField.RingOfIntegers.isIntegral_coe c1')⟩ :=
      Subtype.ext (by simp [hc1'_val])
    rw [heq, hρ_int c1']
  have hrel_kF : π (ι c0') + π (ι c1') * ((uF ^ n : kFˣ) : kF) = 0 := by
    have h1 : ρ (c0 + c1 * ((u ^ n : Rˣ) : R)) = 0 := hn
    have h2 := congrArg (ρ ((N : R) ^ m0) * ·) h1
    rw [mul_zero, map_add, map_mul, mul_add, ← mul_assoc, ← map_mul, ← map_mul, hρc0', hρc1'] at h2
    have hu_map : ρ ((u ^ n : Rˣ) : R) = ((uF ^ n : kFˣ) : kF) := by
      have h : Units.map (ρ : R →* kF) (u ^ n) = uF ^ n := by
        rw [map_zpow]; congr 1; exact Units.ext rfl
      exact congrArg Units.val h
    rwa [hu_map] at h2
  have hπc0'_eq : -π (ι c0') = π (ι c1') * ((uF ^ n : kFˣ) : kF) := by
    linear_combination -hrel_kF
  apply hnot_pow (((wF ^ n : kFˣ) : kF) * π (ι c1'))
  rw [mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
    zpow_natCast, ← huF_pow]
  have hbO_map : π (ι (-c0' * c1' ^ (q - 1))) = -π (ι c0') * (π (ι c1')) ^ (q - 1) := by
    simp only [map_mul, map_neg, map_pow]
  rw [hbO_map, hπc0'_eq]
  conv_lhs => rw [show q = 1 + (q - 1) from (Nat.add_sub_cancel' hq_pos).symm, pow_add, pow_one]
  ring

private lemma schinzel_case2a_notMem (K : Type) [Field K] [NumberField K]
    (α β : Kˣ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (nS : ℕ) (Ψ : SUnitsSubgroup S → (Fin nS → ℤ))
    (hΨ_mul : ∀ x y, Ψ (x * y) = Ψ x + Ψ y)
    (hΨ_zpow : ∀ x (n : ℤ), Ψ (x ^ n) = n • Ψ x)
    (αS βS : SUnitsSubgroup S)
    (hαS_val : (αS : Kˣ) = α) (hβS_val : (βS : Kˣ) = β)
    {ℓ k : ℕ} (hℓ : ℓ.Prime) (φ : (Fin nS → ℤ) →+ ℤ)
    (hφa : (ℓ : ℤ) ^ (k + 1) ∣ φ (Ψ αS)) (hφb : ¬ (ℓ : ℤ) ^ (k + 1) ∣ φ (Ψ βS))
    (ζq αr βr : AlgebraicClosure K)
    (hζq : IsPrimitiveRoot ζq (ℓ ^ (((1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1).factorization ℓ + k + 1)))
    (hαr : αr ^ (ℓ ^ (((1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1).factorization ℓ + k + 1)) =
      algebraMap K (AlgebraicClosure K) (α : K))
    (hβr : βr ^ (ℓ ^ (((1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1).factorization ℓ + k + 1)) =
      algebraMap K (AlgebraicClosure K) (β : K)) :
    βr ∉ IntermediateField.adjoin K ({ζq, αr} : Set (AlgebraicClosure K)) := by
  classical
  let M : ℕ := (1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1
  have hM_pos : 0 < M := by
    have h2 : 2 ≤ ℓ := hℓ.two_le
    have hf : 1 ≤ (Module.finrank ℚ K).factorial := Nat.factorial_pos _
    have hpow : 3 ≤ (1 + ℓ) ^ (Module.finrank ℚ K).factorial :=
      le_trans (by rw [pow_one]; omega : 3 ≤ (1 + ℓ) ^ 1) (Nat.pow_le_pow_right (by omega) hf)
    omega
  let vM : ℕ := M.factorization ℓ
  let e : ℕ := vM + k + 1
  let q : ℕ := ℓ ^ e
  have hq_pos : 0 < q := pow_pos hℓ.pos e
  let Ω := AlgebraicClosure K
  let L₁ : IntermediateField K Ω := IntermediateField.adjoin K {ζq, αr}
  intro hβr_mem
  let F : IntermediateField K Ω := IntermediateField.adjoin K {ζq}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let ζF : F := ⟨ζq, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hζF : IsPrimitiveRoot ζF q :=
    (IsPrimitiveRoot.map_iff_of_injective (f := F.val.toRingHom) Subtype.val_injective).mp hζq
  have hαF : algebraMap K F (α : K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr α.ne_zero
  have hβF : algebraMap K F (β : K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr β.ne_zero
  have hβr_in_adjoin : βr ∈ IntermediateField.adjoin F ({αr} : Set Ω) := by
    have hsub : L₁ ≤ (IntermediateField.adjoin F ({αr} : Set Ω)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with hx | hx
      · rw [hx]; exact (IntermediateField.adjoin F ({αr} : Set Ω)).algebraMap_mem ζF
      · rw [hx]; exact IntermediateField.subset_adjoin F ({αr} : Set Ω) (Set.mem_singleton _)
    exact hsub hβr_mem
  obtain ⟨m, δ, hδ⟩ := kummer_cyclic_power (F := F) (Ω := Ω) hq_pos hζF hαF hβF hαr hβr hβr_in_adjoin
  have hδ_pow : (δ : Ω) ^ q = algebraMap K Ω ((β : K) * (α : K) ^ (-(m : ℤ))) := by
    have h1 : δ ^ q = algebraMap K F ((β : K) * (α : K) ^ (-(m : ℤ))) := by
      rw [map_mul, map_zpow₀, zpow_neg, zpow_natCast, hδ, mul_assoc,
        mul_comm (δ ^ q), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hαF), one_mul]
    exact congrArg Subtype.val h1
  have hx_ne : (β : K) * (α : K) ^ (-(m : ℤ)) ≠ 0 :=
    mul_ne_zero β.ne_zero (zpow_ne_zero _ α.ne_zero)
  obtain ⟨y, hy⟩ := cyclotomic_descent K hℓ (by omega : 1 ≤ e) le_rfl hζq hx_ne ⟨(δ : Ω), δ.2, hδ_pow⟩
  have hy_ne : y ≠ 0 := fun h0 => by
    rw [h0, zero_pow hq_pos.ne'] at hy; exact pow_ne_zero M hx_ne hy.symm
  let yu : Kˣ := Units.mk0 y hy_ne
  let targetS : SUnitsSubgroup S := βS * αS ^ (-(m : ℤ))
  have htarget_val : ((targetS : Kˣ) : K) = (β : K) * (α : K) ^ (-(m : ℤ)) := by
    simp [targetS, hαS_val, hβS_val]
  have hy_S : yu ∈ SUnitsSubgroup S := by
    intro v hv
    have hpow_v : (v.valuation K (yu : K)) ^ q = 1 := by
      rw [← map_pow]
      show v.valuation K (y ^ q) = 1
      rw [hy, ← htarget_val, map_pow, targetS.2 v hv, one_pow]
    rcases lt_trichotomy (v.valuation K (yu : K)) 1 with hlt | heq | hgt
    · have := pow_lt_one₀ zero_le hlt hq_pos.ne'
      rw [hpow_v] at this; exact absurd this (lt_irrefl _)
    · exact heq
    · have := one_lt_pow₀ hgt hq_pos.ne'
      rw [hpow_v] at this; exact absurd this (lt_irrefl _)
  let yS : SUnitsSubgroup S := ⟨yu, hy_S⟩
  have heq_S : yS ^ (q : ℤ) = targetS ^ (M : ℤ) := by
    apply Subtype.ext; apply Units.ext
    simpa [yS, yu, htarget_val] using hy
  have hΨ_eq := congrArg φ (congrArg Ψ heq_S)
  simp only [hΨ_zpow, targetS, hΨ_mul, map_zsmul, map_add] at hΨ_eq
  simp only [zsmul_eq_mul] at hΨ_eq
  have hdvd_M : (ℓ : ℤ) ^ (vM + k + 1) ∣ (M : ℤ) * (φ (Ψ βS) + -(m : ℤ) * φ (Ψ αS)) :=
    ⟨φ (Ψ yS), by simpa [q, e] using hΨ_eq.symm⟩
  let diff : ℤ := φ (Ψ βS) + -(m : ℤ) * φ (Ψ αS)
  have hdiff_dvd : (ℓ : ℤ) ^ (k + 1) ∣ diff := by
    by_cases hd0 : diff = 0
    · rw [hd0]; exact dvd_zero _
    · have hd_nat : ℓ ^ (vM + k + 1) ∣ M * diff.natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_M
        simpa [Int.natAbs_mul, Int.natAbs_pow, diff] using h1
      have hle := (hℓ.pow_dvd_iff_le_factorization (mul_ne_zero hM_pos.ne' (Int.natAbs_ne_zero.mpr hd0))).mp hd_nat
      rw [Nat.factorization_mul hM_pos.ne' (Int.natAbs_ne_zero.mpr hd0), Finsupp.add_apply] at hle
      have hle2 : k + 1 ≤ diff.natAbs.factorization ℓ := by change vM + k + 1 ≤ vM + _ at hle; omega
      have hd2 := (hℓ.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hd0)).mpr hle2
      exact Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_pow] using hd2)
  have hφb_dvd : (ℓ : ℤ) ^ (k + 1) ∣ φ (Ψ βS) := by
    have h1 : φ (Ψ βS) = diff + (m : ℤ) * φ (Ψ αS) := by simp [diff]
    rw [h1]
    exact dvd_add hdiff_dvd (dvd_mul_of_dvd_right hφa _)
  exact hφb hφb_dvd

private theorem schinzel_case2a (K : Type) [Field K] [NumberField K]
    (R : Subring K) (hInt : ∀ x : K, IsIntegral ℤ x → x ∈ R)
    {N : ℕ} (hN : N ≠ 0) (hClearN : ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (u : Rˣ) (c0 c1 : R)
    (hzero' : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → ∃ n : ℤ, c0 + c1 * ((u ^ n : Rˣ) : R) ∈ p)
    (α : Kˣ) (hα_val : (α : K) = ((u : R) : K))
    (kα : ℕ) (hkα : IsIntegral ℤ ((N : K) ^ kα * (α : K)))
    (m0 : ℕ) (c0' c1' : 𝓞 K)
    (hc0'_val : (c0' : K) = (N : K) ^ m0 * (c0 : K))
    (hc1'_val : (c1' : K) = (N : K) ^ m0 * (c1 : K))
    (hc0'_ne : c0' ≠ 0) (hc1'_ne : c1' ≠ 0)
    (β : Kˣ) (hβ_eq : (β : K) = -(c0' : K) / (c1' : K))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (nS : ℕ) (Ψ : SUnitsSubgroup S → (Fin nS → ℤ))
    (hΨ_mul : ∀ x y, Ψ (x * y) = Ψ x + Ψ y)
    (hΨ_zpow : ∀ x (n : ℤ), Ψ (x ^ n) = n • Ψ x)
    (αS βS : SUnitsSubgroup S)
    (hαS_val : (αS : Kˣ) = α) (hβS_val : (βS : Kˣ) = β)
    (hΨα_ne : Ψ αS ≠ 0) (hmult : ∀ m : ℤ, Ψ βS ≠ m • Ψ αS) : False := by
  classical
  obtain ⟨ℓ, hℓ, φ, k, hφa, hφb⟩ := exists_functional_not_dvd (Ψ αS) (Ψ βS) hΨα_ne hmult
  let M : ℕ := (1 + ℓ) ^ (Module.finrank ℚ K).factorial - 1
  let vM : ℕ := M.factorization ℓ
  let e : ℕ := vM + k + 1
  let q : ℕ := ℓ ^ e
  have hq_pos : 0 < q := pow_pos hℓ.pos e
  let Ω := AlgebraicClosure K
  obtain ⟨ζq, hζq⟩ := exists_isPrimitiveRoot_algClosure K hq_pos
  obtain ⟨αr, hαr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (α : K)) hq_pos
  obtain ⟨βr, hβr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (β : K)) hq_pos
  let L₁ : IntermediateField K Ω := IntermediateField.adjoin K {ζq, αr}
  let L₂ : IntermediateField K Ω := IntermediateField.adjoin K {ζq, αr, βr}
  have hL1_le_L2 : L₁ ≤ L₂ := IntermediateField.adjoin.mono K _ _ (by
    intro x hx; rcases hx with rfl | rfl <;> simp)
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hL1_le_L2).toRingHom.toAlgebra
  have hint_ζq : IsIntegral K ζq :=
    ⟨X ^ q - 1, Polynomial.monic_X_pow_sub_C _ hq_pos.ne', by simp [hζq.pow_eq_one]⟩
  have hint_αr : IsIntegral K αr :=
    ⟨X ^ q - C (α : K), Polynomial.monic_X_pow_sub_C _ hq_pos.ne', by simp [hαr]⟩
  have hint_βr : IsIntegral K βr :=
    ⟨X ^ q - C (β : K), Polynomial.monic_X_pow_sub_C _ hq_pos.ne', by simp [hβr]⟩
  have : FiniteDimensional K L₁ := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl; exact hint_ζq; exact hint_αr
  have : FiniteDimensional K L₂ := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | rfl | rfl; exact hint_ζq; exact hint_αr; exact hint_βr
  have : NumberField L₁ := NumberField.of_module_finite K L₁
  have : NumberField L₂ := NumberField.of_module_finite K L₂
  have hβr_not : βr ∉ L₁ :=
    schinzel_case2a_notMem K α β S nS Ψ hΨ_mul hΨ_zpow αS βS hαS_val hβS_val
      hℓ φ hφa hφb ζq αr βr hζq hαr hβr
  let bK : 𝓞 K := -c0' * c1' ^ (q - 1)
  have hbK_ne : bK ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc0'_ne) (pow_ne_zero _ hc1'_ne)
  let bO : 𝓞 L₁ := NumberField.RingOfIntegers.mapRingHom (algebraMap K L₁) bK
  have hbO_ne : bO ≠ 0 := by
    intro h0
    apply hbK_ne
    apply IsFractionRing.injective (𝓞 K) K
    apply (algebraMap K L₁).injective
    have := congrArg (algebraMap (𝓞 L₁) L₁) h0
    simpa [bO] using this
  let θL2 : L₂ := ⟨algebraMap K Ω (c1' : K) * βr,
    L₂.mul_mem (L₂.algebraMap_mem _) (IntermediateField.subset_adjoin K _ (by simp))⟩
  have hθL2_pow : θL2 ^ q = algebraMap L₁ L₂ (bO : L₁) := by
    apply Subtype.ext
    change (algebraMap K Ω (c1' : K) * βr) ^ q = algebraMap K Ω (bK : K)
    rw [mul_pow, hβr, ← map_pow, ← map_mul]
    congr 1
    rw [hβ_eq]
    have h1 : (c1' : K) ^ q * (-(c0' : K) / (c1' : K)) = -(c0' : K) * (c1' : K) ^ (q - 1) := by
      have hc1'K : (c1' : K) ≠ 0 := fun h0 => hc1'_ne (IsFractionRing.injective (𝓞 K) K (by simpa using h0))
      conv_lhs => rw [show q = (q - 1) + 1 from (Nat.sub_add_cancel hq_pos).symm, pow_succ]
      field_simp [hc1'K]
    simpa [bK] using h1
  have hθ_int : IsIntegral ℤ θL2 := by
    have hpow_int : IsIntegral ℤ (θL2 ^ q) := by
      rw [hθL2_pow]
      exact IsIntegral.map (algebraMap L₁ L₂).toIntAlgHom (NumberField.RingOfIntegers.isIntegral_coe bO)
    exact isIntegral_of_pow_pos hq_pos hpow_int
  let θ : 𝓞 L₂ := ⟨θL2, hθ_int⟩
  have hθ_pow : θ ^ q = NumberField.RingOfIntegers.mapRingHom (algebraMap L₁ L₂) bO := by
    apply Subtype.ext
    exact hθL2_pow
  have hgen : Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hsub_L2 : L₂.toSubalgebra = Algebra.adjoin K ({ζq, αr, βr} : Set Ω) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => by
        rcases hz with rfl | rfl | rfl
        · exact hint_ζq.isAlgebraic
        · exact hint_αr.isAlgebraic
        · exact hint_βr.isAlgebraic
    have hy : (y : Ω) ∈ Algebra.adjoin K ({ζq, αr, βr} : Set Ω) := hsub_L2 ▸ y.2
    have hsub : Algebra.adjoin K ({ζq, αr, βr} : Set Ω) ≤
        ((Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)).restrictScalars K).map L₂.val := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact ⟨algebraMap L₁ L₂ ⟨ζq, IntermediateField.subset_adjoin K _ (by simp)⟩,
          Subalgebra.algebraMap_mem (Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)) _, rfl⟩
      · rw [hz]; exact ⟨algebraMap L₁ L₂ ⟨αr, IntermediateField.subset_adjoin K _ (by simp)⟩,
          Subalgebra.algebraMap_mem (Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)) _, rfl⟩
      · rw [hz]
        have hc1'K : (c1' : K) ≠ 0 := fun h0 => hc1'_ne (IsFractionRing.injective (𝓞 K) K (by simpa using h0))
        have hmem_θ : θL2 ∈ Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) :=
          Algebra.subset_adjoin (show θL2 ∈ ({(θ : L₂)} : Set L₂) from Set.mem_singleton _)
        have hmem_c : algebraMap L₁ L₂ (algebraMap K L₁ (c1' : K)⁻¹) ∈ Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂) :=
          Subalgebra.algebraMap_mem (Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)) _
        refine ⟨algebraMap L₁ L₂ (algebraMap K L₁ (c1' : K)⁻¹) * θL2,
          (Algebra.adjoin L₁ ({(θ : L₂)} : Set L₂)).mul_mem hmem_c hmem_θ, ?_⟩
        change algebraMap K Ω (c1' : K)⁻¹ * (algebraMap K Ω (c1' : K) * βr) = βr
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1'K, map_one, one_mul]
    obtain ⟨w, hw, hwy⟩ := hsub hy
    have : w = y := Subtype.ext hwy
    exact this ▸ hw
  have hd_ge2 : 2 ≤ Module.finrank L₁ L₂ :=
    intermediateField_finrank_ge_two hL1_le_L2 (IntermediateField.subset_adjoin K _ (by simp)) hβr_not
  let ζqL1 : L₁ := ⟨ζq, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hζqL1_int : IsIntegral ℤ ζqL1 := by
    refine ⟨X ^ q - 1, Polynomial.monic_X_pow_sub_C _ hq_pos.ne', ?_⟩
    change Polynomial.aeval ζqL1 (X ^ q - 1) = 0
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
    apply Subtype.ext
    exact hζq.pow_eq_one
  let ζqO : 𝓞 L₁ := ⟨ζqL1, hζqL1_int⟩
  have hζqO_prim : IsPrimitiveRoot ζqO q := by
    have hinj : Function.Injective (L₁.val.toRingHom.comp (algebraMap (𝓞 L₁) L₁)) :=
      Subtype.val_injective.comp (IsFractionRing.injective (𝓞 L₁) L₁)
    exact (IsPrimitiveRoot.map_iff_of_injective (f := L₁.val.toRingHom.comp (algebraMap (𝓞 L₁) L₁)) hinj).mp hζq
  let badA_num : ℕ := N * q * Ideal.absNorm (Ideal.span {c0'}) * Ideal.absNorm (Ideal.span {c1'})
  have hbadA_ne : badA_num ≠ 0 := by
    have h0 : Ideal.absNorm (Ideal.span {c0'}) ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hc0'_ne)
    have h1 : Ideal.absNorm (Ideal.span {c1'}) ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hc1'_ne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN hq_pos.ne') h0) h1
  let B : Finset ℕ := badA_num.primeFactors
  obtain ⟨v, hp, hvB, hnot_pow⟩ := exists_prime_non_power L₁ L₂ hd_ge2 θ hgen hq_pos bO ζqO
    hbO_ne hζqO_prim hθ_pow B
  have hp_ndvd : ¬ Ideal.absNorm v.asIdeal ∣ badA_num := fun hd =>
    hvB (Nat.mem_primeFactors.mpr ⟨hp, hd, hbadA_ne⟩)
  have hpN : ¬ Ideal.absNorm v.asIdeal ∣ N := fun h =>
    hp_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  let αrL1 : L₁ := ⟨αr, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hαrL1_pow : αrL1 ^ q = algebraMap K L₁ (α : K) := Subtype.ext hαr
  exact schinzel_case2a_residue K L₁ R hInt hN hClearN u c0 c1 hzero' α hα_val
    kα hkα m0 c0' c1' hc0'_val hc1'_val hq_pos αrL1 hαrL1_pow v hp hpN hnot_pow

private theorem schinzel_h1 : OMA.R_arxiv_2609_16392_R1.H1 := by
  classical
  intro K _ _ R hInt hClear coeff base hc hb hzero
  obtain ⟨N, hN, hClearN⟩ := hClear
  -- Step 1: Normalize to base 0 = 1, base 1 = u ≠ 1
  let w : Rˣ := (base 0)⁻¹
  let u : Rˣ := base 1 * w
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have hEq : base 1 = base 0 := by
      have := congrArg (· * base 0) h1
      simpa [u, w, mul_assoc] using this
    exact (by decide : (1 : Fin 2) ≠ 0) (hb hEq)
  let c0 : R := coeff 0
  let c1 : R := coeff 1
  have hc0 : c0 ≠ 0 := hc 0
  have hc1 : c1 ≠ 0 := hc 1
  have hzero' : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ →
      ∃ n : ℤ, c0 + c1 * ((u ^ n : Rˣ) : R) ∈ p := by
    intro p hp hne
    obtain ⟨n, hn⟩ := hzero p hp hne
    refine ⟨n, ?_⟩
    have hmul : (c0 + c1 * ((u ^ n : Rˣ) : R)) =
        recurrence coeff base n * ((w ^ n : Rˣ) : R) := by
      unfold recurrence
      rw [Fin.sum_univ_two, add_mul, mul_assoc, mul_assoc]
      have h0 : ((base 0 ^ n : Rˣ) : R) * ((w ^ n : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
      have h1 : ((base 1 ^ n : Rˣ) : R) * ((w ^ n : Rˣ) : R) = ((u ^ n : Rˣ) : R) := by
        rw [← Units.val_mul, ← mul_zpow]
      rw [h0, mul_one, h1]
    rw [hmul]
    exact p.mul_mem_right _ hn
  suffices hgoal : ∃ n : ℤ, c0 + c1 * ((u ^ n : Rˣ) : R) = 0 by
    obtain ⟨n, hn⟩ := hgoal
    refine ⟨n, ?_⟩
    have hmul : recurrence coeff base n * ((w ^ n : Rˣ) : R) = 0 := by
      unfold recurrence
      rw [Fin.sum_univ_two, add_mul, mul_assoc, mul_assoc]
      have h0 : ((base 0 ^ n : Rˣ) : R) * ((w ^ n : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
      have h1 : ((base 1 ^ n : Rˣ) : R) * ((w ^ n : Rˣ) : R) = ((u ^ n : Rˣ) : R) := by
        rw [← Units.val_mul, ← mul_zpow]
      rw [h0, mul_one, h1]
      exact hn
    have hinv : ((w ^ n : Rˣ) : R) * (((w ^ n)⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := congrArg (· * (((w ^ n)⁻¹ : Rˣ) : R)) hmul
    rw [mul_assoc, hinv, mul_one, zero_mul] at this
    exact this
  -- Lift u, c0, c1 to K
  have huK_ne : ((u : R) : K) ≠ 0 := by
    intro h0
    have : (u : R) = 0 := Subtype.ext h0
    exact u.ne_zero this
  let α : Kˣ := Units.mk0 ((u : R) : K) huK_ne
  have hc0K : (c0 : K) ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
  have hc1K : (c1 : K) ≠ 0 := fun h0 => hc1 (Subtype.ext h0)
  let β : Kˣ := Units.mk0 (-(c0 : K) / (c1 : K)) (div_ne_zero (neg_ne_zero.mpr hc0K) hc1K)
  -- Case 1: α is a root of unity
  by_cases hroot : ∃ m : ℕ, 0 < m ∧ (α : K) ^ m = 1
  · obtain ⟨m, hm_pos, hm1⟩ := hroot
    have hum : u ^ (m : ℤ) = 1 := by
      apply Units.ext; apply Subtype.ext
      have hcoe : (((u ^ (m : ℤ) : Rˣ) : R) : K) = (α : K) ^ m := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Subring.coe_pow]; rfl
      rw [hcoe, hm1]; rfl
    let P : R := ∏ j ∈ Finset.range m, (c0 + c1 * ((u ^ (j : ℤ) : Rˣ) : R))
    have hP_zero : P = 0 := by
      by_contra hPne
      obtain ⟨kP, hkP⟩ := hClearN P.1 P.2
      let aP : 𝓞 K := ⟨(N : K) ^ kP * (P : K), hkP⟩
      have haP_ne : aP ≠ 0 := fun h0 => by
        have h1 : (N : K) ^ kP * (P : K) = 0 := congrArg Subtype.val h0
        have hN_ne : (N : K) ^ kP ≠ 0 := pow_ne_zero kP (Nat.cast_ne_zero.mpr hN)
        exact hPne (Subtype.ext ((mul_eq_zero.mp h1).resolve_left hN_ne))
      let M0 : ℕ := N * Ideal.absNorm (Ideal.span {aP})
      obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (M0 + 1)
      have hpN : ¬ p ∣ N := fun hd => by
        have hle : p ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd
        have hNle : N ≤ M0 := Nat.le_mul_of_pos_right N
          (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (mt Ideal.span_singleton_eq_bot.mp haP_ne)))
        omega
      have hpP : ¬ p ∣ Ideal.absNorm (Ideal.span {aP}) := fun hd => by
        have hpos : 0 < Ideal.absNorm (Ideal.span {aP}) := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
          (mt Ideal.span_singleton_eq_bot.mp haP_ne))
        have hle : p ≤ Ideal.absNorm (Ideal.span {aP}) := Nat.le_of_dvd hpos hd
        have hle2 : Ideal.absNorm (Ideal.span {aP}) ≤ M0 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hN)
        omega
      -- Pick any height-one prime v of 𝓞 K over p
      have hspan_p : Ideal.span {((p : ℕ) : 𝓞 K)} ≠ ⊤ := by
        intro htop
        have := congrArg Ideal.absNorm htop
        rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top] at this
        have hge : 2 ^ 1 ≤ p ^ Module.finrank ℤ (𝓞 K) :=
          le_trans (Nat.pow_le_pow_left hp.two_le 1) (Nat.pow_le_pow_right hp.pos Module.finrank_pos)
        omega
      obtain ⟨Q, hQmax, hQp⟩ := Ideal.exists_le_maximal _ hspan_p
      have hQne : Q ≠ ⊥ := fun hbot => by
        have : ((p : ℕ) : 𝓞 K) ∈ Q := hQp (Ideal.subset_span rfl)
        rw [hbot, Ideal.mem_bot] at this
        exact hp.ne_zero (Nat.cast_eq_zero.mp this)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQmax.isPrime, hQne⟩
      have : v.asIdeal.IsMaximal := v.isMaximal
      let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      -- Direct hom ρ : R →+* 𝓞 K ⧸ v.asIdeal (even if absNorm v = p^f, p ∤ N still implies π N ≠ 0!)
      let π : 𝓞 K →+* (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.mk v.asIdeal
      have hp_in_v : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := hQp (Ideal.subset_span rfl)
      have hπN : π (N : 𝓞 K) ≠ 0 := by
        intro h0
        have hmemN : ((N : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h0
        have hcop : IsCoprime ((p : ℕ) : ℤ) ((N : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpN)
        obtain ⟨x, y, hxy⟩ := hcop
        have h1 : (x : 𝓞 K) * ((p : ℕ) : 𝓞 K) + (y : 𝓞 K) * ((N : ℕ) : 𝓞 K) = 1 := by
          exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hxy
        have h1mem := Ideal.add_mem _ (Ideal.mul_mem_left _ (x : 𝓞 K) hp_in_v) (Ideal.mul_mem_left _ (y : 𝓞 K) hmemN)
        rw [h1] at h1mem
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
      -- Build ρ : R →+* 𝓞 K ⧸ v.asIdeal using the same denominator-clearing formula
      have hlift : ∀ x : R, ∃ (k : ℕ) (a : 𝓞 K), (N : K) ^ k * (x : K) = (a : K) := fun x => by
        obtain ⟨k, hk⟩ := hClearN x.1 x.2; exact ⟨k, ⟨(N : K) ^ k * (x : K), hk⟩, rfl⟩
      choose kOf aOf haOf using hlift
      have hwell : ∀ (x : R) (k₁ k₂ : ℕ) (a₁ a₂ : 𝓞 K),
          (N : K) ^ k₁ * (x : K) = (a₁ : K) → (N : K) ^ k₂ * (x : K) = (a₂ : K) →
          (π (N : 𝓞 K) ^ k₁)⁻¹ * π a₁ = (π (N : 𝓞 K) ^ k₂)⁻¹ * π a₂ := by
        intro x k₁ k₂ a₁ a₂ h1 h2
        have heq : (N : 𝓞 K) ^ k₂ * a₁ = (N : 𝓞 K) ^ k₁ * a₂ := by
          apply IsFractionRing.injective (𝓞 K) K
          simp only [map_mul, map_pow, map_natCast]
          change (N : K) ^ k₂ * (a₁ : K) = (N : K) ^ k₁ * (a₂ : K)
          rw [← h1, ← h2]; ring
        have heq_k := congrArg π heq
        simp only [map_mul, map_pow, map_natCast] at heq_k
        have hN_ne : ((N : ℕ) : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by simpa [map_natCast] using hπN
        simp only [map_natCast]
        field_simp [pow_ne_zero k₁ hN_ne, pow_ne_zero k₂ hN_ne]
        linear_combination heq_k
      let ρ : R →+* (𝓞 K ⧸ v.asIdeal) :=
        { toFun := fun x => (π (N : 𝓞 K) ^ kOf x)⁻¹ * π (aOf x)
          map_one' := by simpa using hwell 1 (kOf 1) 0 (aOf 1) 1 (haOf 1) (by simp)
          map_zero' := by simpa using hwell 0 (kOf 0) 0 (aOf 0) 0 (haOf 0) (by simp)
          map_add' := fun x y => by
            have hsum : (N : K) ^ (kOf x + kOf y) * ((x + y : R) : K) =
                (((N : 𝓞 K) ^ kOf y * aOf x + (N : 𝓞 K) ^ kOf x * aOf y : 𝓞 K) : K) := by
              change (N : K) ^ (kOf x + kOf y) * ((x : K) + (y : K)) =
                algebraMap (𝓞 K) K ((N : 𝓞 K) ^ kOf y * aOf x + (N : 𝓞 K) ^ kOf x * aOf y)
              rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
              change (N : K) ^ (kOf x + kOf y) * ((x : K) + (y : K)) =
                (N : K) ^ kOf y * (aOf x : K) + (N : K) ^ kOf x * (aOf y : K)
              rw [← haOf x, ← haOf y, pow_add]; ring
            rw [hwell (x + y) _ _ _ _ (haOf (x + y)) hsum, map_add, map_mul, map_mul,
              map_pow, map_pow]
            have hN_ne : ((N : ℕ) : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by simpa [map_natCast] using hπN
            simp only [map_natCast, pow_add]
            field_simp [pow_ne_zero (kOf x) hN_ne, pow_ne_zero (kOf y) hN_ne]
          map_mul' := fun x y => by
            have hmul : (N : K) ^ (kOf x + kOf y) * ((x * y : R) : K) = ((aOf x * aOf y : 𝓞 K) : K) := by
              change (N : K) ^ (kOf x + kOf y) * ((x : K) * (y : K)) = algebraMap (𝓞 K) K (aOf x * aOf y)
              rw [map_mul]
              change (N : K) ^ (kOf x + kOf y) * ((x : K) * (y : K)) = (aOf x : K) * (aOf y : K)
              rw [← haOf x, ← haOf y, pow_add]; ring
            rw [hwell (x * y) _ _ _ _ (haOf (x * y)) hmul, map_mul, pow_add, mul_inv]; ring }
      have hker_ne : RingHom.ker ρ ≠ ⊥ := by
        intro hbot
        have hpmem : ((p : ℕ) : R) ∈ RingHom.ker ρ := by
          rw [RingHom.mem_ker, map_natCast]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_in_v
        rw [hbot, Ideal.mem_bot] at hpmem
        exact hp.ne_zero (Nat.cast_eq_zero.mp (congrArg (fun t : R => (t : K)) hpmem))
      obtain ⟨n, hn⟩ := hzero' (RingHom.ker ρ) (RingHom.ker_isPrime ρ) hker_ne
      let j : ℕ := (n % (m : ℤ)).toNat
      have hj_lt : j < m := by
        have h1 : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hm_pos)
        have h2 : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hm_pos.ne')
        omega
      have hun : u ^ n = u ^ (j : ℤ) := by
        have hdiv : n = (m : ℤ) * (n / (m : ℤ)) + (j : ℤ) := by
          have hj_eq : (j : ℤ) = n % (m : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg n (Int.natCast_ne_zero.mpr hm_pos.ne'))
          rw [hj_eq]; exact (Int.mul_ediv_add_emod n (m : ℤ)).symm
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, hum, one_zpow, one_mul]
      rw [hun] at hn
      have hP_in_ker : P ∈ RingHom.ker ρ := by
        have hdvd : (c0 + c1 * ((u ^ (j : ℤ) : Rˣ) : R)) ∣ P :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj_lt)
        obtain ⟨q', hq'⟩ := hdvd
        rw [hq']; exact Ideal.mul_mem_right _ _ hn
      have hρP : ρ P = 0 := hP_in_ker
      have hρP_eq : ρ P = (π (N : 𝓞 K) ^ kP)⁻¹ * π aP := hwell P (kOf P) kP (aOf P) aP (haOf P) rfl
      rw [hρP_eq] at hρP
      have hπaP : π aP = 0 := (mul_eq_zero.mp hρP).resolve_left (inv_ne_zero (pow_ne_zero kP hπN))
      have haP_mem : aP ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hπaP
      have hdvd_aP := Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem haP_mem)
      have hp_dvd_v : p ∣ Ideal.absNorm v.asIdeal := by
        have h1 := Ideal.absNorm_dvd_absNorm_of_le (span_le_of_mem hp_in_v)
        rw [Ideal.absNorm_span_natCast] at h1
        obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow hp).mp h1
        have hf_pos : 0 < f := by
          by_contra hf0
          have hf0' : f = 0 := by omega
          rw [hf0', pow_zero] at hf
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hf)
        rw [hf]; exact dvd_pow_self p hf_pos.ne'
      exact hpP (dvd_trans hp_dvd_v hdvd_aP)
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hP_zero
    exact ⟨(j : ℤ), hj0⟩
  -- Case 2: α is NOT a root of unity
  · push Not at hroot
    -- Clear denominators of c0, c1, α, α⁻¹ into 𝓞 K
    obtain ⟨k0, hk0⟩ := hClearN c0.1 c0.2
    obtain ⟨k1, hk1⟩ := hClearN c1.1 c1.2
    obtain ⟨kα, hkα⟩ := hClearN (u : R).1 (u : R).2
    obtain ⟨kαi, hkαi⟩ := hClearN ((u⁻¹ : Rˣ) : R).1 ((u⁻¹ : Rˣ) : R).2
    let m0 := max k0 k1
    have hc0'_int : IsIntegral ℤ ((N : K) ^ m0 * (c0 : K)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k0 k1)
      rw [show (N : K) ^ m0 * (c0 : K) = (N : K) ^ d * ((N : K) ^ k0 * (c0 : K)) by
        rw [show m0 = k0 + d from hd, pow_add]; ring]
      exact (IsIntegral.pow (isIntegral_natCast (R := ℤ) (a := N)) d).mul hk0
    have hc1'_int : IsIntegral ℤ ((N : K) ^ m0 * (c1 : K)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right k0 k1)
      rw [show (N : K) ^ m0 * (c1 : K) = (N : K) ^ d * ((N : K) ^ k1 * (c1 : K)) by
        rw [show m0 = k1 + d from hd, pow_add]; ring]
      exact (IsIntegral.pow (isIntegral_natCast (R := ℤ) (a := N)) d).mul hk1
    let c0' : 𝓞 K := ⟨(N : K) ^ m0 * (c0 : K), hc0'_int⟩
    let c1' : 𝓞 K := ⟨(N : K) ^ m0 * (c1 : K), hc1'_int⟩
    have hc0'_ne : c0' ≠ 0 := fun h0 => by
      have h1 : (N : K) ^ m0 * (c0 : K) = 0 := congrArg Subtype.val h0
      exact hc0K ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero m0 (Nat.cast_ne_zero.mpr hN)))
    have hc1'_ne : c1' ≠ 0 := fun h0 => by
      have h1 : (N : K) ^ m0 * (c1 : K) = 0 := congrArg Subtype.val h0
      exact hc1K ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero m0 (Nat.cast_ne_zero.mpr hN)))
    have hβ_eq : (β : K) = -(c0' : K) / (c1' : K) := by
      change -(c0 : K) / (c1 : K) = -((N : K) ^ m0 * (c0 : K)) / ((N : K) ^ m0 * (c1 : K))
      have hNm : (N : K) ^ m0 ≠ 0 := pow_ne_zero m0 (Nat.cast_ne_zero.mpr hN)
      field_simp [hNm, hc1K]
    -- Build finite place set S containing all primes dividing N * c0' * c1'
    let badProd : 𝓞 K := ((N : ℕ) : 𝓞 K) * c0' * c1'
    have hbadProd_ne : badProd ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN) hc0'_ne) hc1'_ne
    have hS_fin : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {badProd}}.Finite :=
      Ideal.finite_factors (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hbadProd_ne)
    let S : Finset (HeightOneSpectrum (𝓞 K)) := hS_fin.toFinset
    have hval1_of_not_S : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        v.valuation K (N : K) = 1 ∧ v.valuation K (c0' : K) = 1 ∧ v.valuation K (c1' : K) = 1 := by
      intro v hv
      have hndvd : ¬ v.asIdeal ∣ Ideal.span {badProd} := fun h => hv (hS_fin.mem_toFinset.mpr h)
      have hnotmem : badProd ∉ v.asIdeal := fun h => hndvd (Ideal.dvd_iff_le.mpr (span_le_of_mem h))
      have hNnot : ((N : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => hnotmem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
      have hc0not : c0' ∉ v.asIdeal := fun h => hnotmem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
      have hc1not : c1' ∉ v.asIdeal := fun h => hnotmem (Ideal.mul_mem_left _ _ h)
      refine ⟨?_, ?_, ?_⟩
      · have h1 : v.valuation K (algebraMap (𝓞 K) K ((N : ℕ) : 𝓞 K)) = 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact hNnot
        simpa using h1
      · rw [show (c0' : K) = algebraMap (𝓞 K) K c0' from rfl,
          HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact hc0not
      · rw [show (c1' : K) = algebraMap (𝓞 K) K c1' from rfl,
          HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]; exact hc1not
    have hα_S : α ∈ SUnitsSubgroup S := by
      intro v hv
      have hNv := (hval1_of_not_S v hv).1
      have hle1 : v.valuation K (α : K) ≤ 1 := by
        let aα : 𝓞 K := ⟨(N : K) ^ kα * (α : K), hkα⟩
        have h1 : v.valuation K ((N : K) ^ kα * (α : K)) ≤ 1 := v.valuation_le_one aα
        rw [map_mul, map_pow, hNv, one_pow, one_mul] at h1
        exact h1
      have hle2 : v.valuation K ((α : K)⁻¹) ≤ 1 := by
        have hinv_eq : (((u⁻¹ : Rˣ) : R) : K) = (α : K)⁻¹ := by
          have : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
            rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one]
          exact eq_inv_of_mul_eq_one_right this
        let aαi : 𝓞 K := ⟨(N : K) ^ kαi * (α : K)⁻¹, hinv_eq ▸ hkαi⟩
        have h1 : v.valuation K ((N : K) ^ kαi * (α : K)⁻¹) ≤ 1 := v.valuation_le_one aαi
        rw [map_mul, map_pow, hNv, one_pow, one_mul] at h1
        exact h1
      have hge1 : 1 ≤ v.valuation K (α : K) := by
        have hmul : v.valuation K (α : K) * v.valuation K ((α : K)⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ α.ne_zero, map_one]
        have h2 := mul_le_mul_of_nonneg_left (a := v.valuation K (α : K)) hle2 zero_le
        rw [hmul, mul_one] at h2
        exact h2
      exact le_antisymm hle1 hge1
    have hβ_S : β ∈ SUnitsSubgroup S := by
      intro v hv
      obtain ⟨_, hc0v, hc1v⟩ := hval1_of_not_S v hv
      rw [hβ_eq, map_div₀, Valuation.map_neg, hc0v, hc1v, div_one]
    -- Apply S-unit homomorphism Ψ
    obtain ⟨nS, Ψ, hΨ_mul, hΨ_zpow, hΨ_ker⟩ := exists_sUnitHom K S
    let αS : SUnitsSubgroup S := ⟨α, hα_S⟩
    let βS : SUnitsSubgroup S := ⟨β, hβ_S⟩
    have hΨα_ne : Ψ αS ≠ 0 := fun h0 => by
      obtain ⟨m, hm, hm1⟩ := (hΨ_ker αS).mp h0
      exact hroot m hm hm1
    -- Split: Case 2a (∀ m : ℤ, Ψ βS ≠ m • Ψ αS) vs Case 2b (∃ m : ℤ, Ψ βS = m • Ψ αS)
    by_cases hmult : ∃ m : ℤ, Ψ βS = m • Ψ αS
    · -- Case 2b: β = ζ * α^m where ζ is a root of unity in Kˣ
      obtain ⟨m, hm⟩ := hmult
      let ζS : SUnitsSubgroup S := βS * αS ^ (-m)
      have hΨζ : Ψ ζS = 0 := by
        simp only [ζS, hΨ_mul, hΨ_zpow, hm, neg_smul, add_neg_cancel]
      obtain ⟨d₀, hd₀_pos, hd₀_one⟩ := (hΨ_ker ζS).mp hΨζ
      let ζ : K := ((ζS : Kˣ) : K)
      have hβ_ζ : (β : K) = ζ * (α : K) ^ m := by
        have hζeq : ζ = (β : K) * (α : K) ^ (-m) := by
          simp [ζ, ζS, βS, αS]
        rw [hζeq, mul_assoc, ← zpow_add₀ α.ne_zero, neg_add_cancel, zpow_zero, mul_one]
      by_cases hζ1 : ζ = 1
      · -- Direct integer zero at n = m!
        refine ⟨m, ?_⟩
        apply Subtype.ext
        rw [Subring.coe_zero, Subring.coe_add, Subring.coe_mul]
        have hu_zpow : (((u ^ m : Rˣ) : R) : K) = (α : K) ^ m := by
          have := Units.val_zpow_eq_zpow_val (Units.map (R.subtype : R →* K) u) m
          rw [← map_zpow] at this
          exact this
        rw [hu_zpow]
        rw [hζ1, one_mul] at hβ_ζ
        change -(c0 : K) / (c1 : K) = (α : K) ^ m at hβ_ζ
        rw [← hβ_ζ, mul_div_cancel₀ _ hc1K]
        ring
      · exact False.elim (schinzel_case2b K R hInt hN hClearN u c0 c1 hc1K hzero' α rfl hroot
          kα hkα m0 c0' c1' rfl rfl hc0'_ne hc1'_ne β rfl m d₀ hd₀_pos ζ hd₀_one hβ_ζ hζ1)
    · push Not at hmult
      exact False.elim (schinzel_case2a K R hInt hN hClearN u c0 c1 hzero' α rfl
        kα hkα m0 c0' c1' rfl rfl hc0'_ne hc1'_ne β hβ_eq S nS Ψ hΨ_mul hΨ_zpow
        αS βS rfl rfl hΨα_ne hmult)
end Section5

end SchinzelH1

theorem OMA.solution : OMA.R_arxiv_2609_16392_R1.H1 :=
  SchinzelH1.schinzel_h1

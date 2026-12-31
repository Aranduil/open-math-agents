import OMAStatements.S_mo_383573
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Disproof of MathOverflow 383573

We prove `¬ OMA.S_mo_383573.main`: none of the three cyclotomic families
$\mathcal{K}$ (`familyAll`), $\mathcal{K}'$ (`familyPrime`), or $\mathcal{K}_p$
(`familyPrimePow p` for an odd prime $p$) admits a Gauss–Mertens–Siegel-type
asymptotic $\sum_{K \in \mathcal{F}(X)} h(K) R(K) \sim c X^\alpha (\log X)^\beta$
with $c > 0$ and $\alpha > 0$.

Key steps:
1. For every prime power $p^a \ge 3$, $|\Delta_{\mathbb{Q}(\zeta_{p^a})}| = p^{p^{a-1}((p-1)a - 1)}$.
2. By the discriminant tower law applied to prime-power subfields $\mathbb{Q}(\zeta_{p^a}) \subseteq \mathbb{Q}(\zeta_m)$,
   every $m \ge 1$ with $m \not\equiv 2 \pmod 4$ satisfies $m^{\varphi(m)} \le |\Delta_{\mathbb{Q}(\zeta_m)}|^2$.
3. Elementary arithmetic gives $2^{8m} \le m^{\varphi(m)}$ for all sufficiently large $m$, hence
   $|\Delta_{\mathbb{Q}(\zeta_m)}| \ge 2^{4m}$.
4. By pigeonhole on dyadic intervals $(2^k, 2^{k+1}]$ ($N \le k < 2N$), there exist arbitrarily large $X$
   with no cyclotomic discriminant in $(X, 2X]$, so `sumHR F (2 * X) = sumHR F X`.
5. Yet any asymptotic $f(X) \sim c X^\alpha (\log X)^\beta$ with $c > 0, \alpha > 0$ forces
   $f(2X) / f(X) \to 2^\alpha > 1$, a contradiction.
-/

namespace MO383573Proof

open OMA.S_mo_383573 Filter Topology

section DiscriminantBound

private lemma natAbs_discr_of_isCyclotomicExtension_prime_pow
    (L : Type*) [Field L] [NumberField L] (p a : ℕ) [hp : Fact p.Prime]
    [IsCyclotomicExtension {p ^ a} ℚ L] (ha : 1 ≤ a) (hne : p ^ a ≠ 2) :
    (NumberField.discr L).natAbs = p ^ (p ^ (a - 1) * ((p - 1) * a - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ (k + 1)) ℚ L
  let pb := hζ.integralPowerBasisOfPrimePow
  have hdim : pb.dim = (hζ.powerBasis ℚ).dim := by
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim, IsPrimitiveRoot.powerBasis_dim,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _)),
      Polynomial.natDegree_cyclotomic]
  have h1 : (NumberField.discr L : ℚ) =
      Algebra.discr ℚ (pb.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L) := by
    rw [← NumberField.discr_eq_discr L pb.basis]
    exact (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L pb.basis).symm
  have h2 : Algebra.discr ℚ (pb.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L) =
      Algebra.discr ℚ (hζ.powerBasis ℚ).basis := by
    rw [← Algebra.discr_reindex ℚ (pb.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L)
      (finCongr hdim)]
    congr 1
    ext i
    simp only [Function.comp_apply, Module.Basis.localizationLocalization_apply,
      PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen, map_pow, finCongr_symm]
    change ((pb.gen : L)) ^ (((finCongr hdim.symm) i : ℕ)) = _
    simp only [pb, IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen, finCongr_apply, Fin.val_cast]
    rfl
  have h3 := IsCyclotomicExtension.discr_prime_pow_ne_two hζ
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _)) hne
  have h4 : (NumberField.discr L : ℚ) =
      ((-1 : ℤ) ^ ((p ^ (k + 1)).totient / 2) *
        (p : ℤ) ^ (p ^ k * ((p - 1) * (k + 1) - 1)) : ℤ) := by
    rw [h1, h2, h3]
    push_cast
    rfl
  have h5 : NumberField.discr L =
      (-1 : ℤ) ^ ((p ^ (k + 1)).totient / 2) * (p : ℤ) ^ (p ^ k * ((p - 1) * (k + 1) - 1)) :=
    Rat.intCast_inj.mp h4
  rw [h5, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_pow, Int.natAbs_natCast]
  rfl

private lemma prime_pow_ne_two_of_mod_four_ne_two {m p : ℕ} (hm4 : m % 4 ≠ 2)
    (hp : p.Prime) (hm0 : m ≠ 0) (hdvd : p ∣ m) :
    p ^ m.factorization p ≠ 2 := by
  intro h
  have ha : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hp hm0 hdvd
  have hp2 : p = 2 := by
    have hdiv : p ∣ 2 := h ▸ dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv
  subst hp2
  have ha1 : m.factorization 2 = 1 := by
    have : 2 ^ m.factorization 2 = 2 ^ 1 := by simpa using h
    exact Nat.pow_right_injective (by norm_num) this
  have h2m : 2 ∣ m := hdvd
  have h4m : ¬ (4 ∣ m) := by
    intro h4
    have hle : 2 ≤ m.factorization 2 := by
      have h22 : 2 ^ 2 ∣ m := by simpa using h4
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp h22
    omega
  omega

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_t : (t : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j) :=
      hcop.mono (by simp)
    have hdvd_t : (∏ i ∈ t, f i) ∣ n := ih hcop_t (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_at : Nat.Coprime (f a) (∏ i ∈ t, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t)) hdvd_t

private lemma pow_totient_le_cycloAbsDiscr_sq (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m % 4 ≠ 2) :
    m ^ m.totient ≤ (cycloAbsDiscr m) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hdisc_eq : cycloAbsDiscr m = (NumberField.discr (CyclotomicField m ℚ)).natAbs := by
    simp [cycloAbsDiscr, hm0]
  rw [hdisc_eq]
  have hdvd_each : ∀ p ∈ m.primeFactors,
      p ^ (m.factorization p * m.totient) ∣ (NumberField.discr (CyclotomicField m ℚ)).natAbs ^ 2 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hdvd_pm : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    set a := m.factorization p
    have ha : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp hm0 hdvd_pm
    have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
    have hpa_ne_two : p ^ a ≠ 2 := prime_pow_ne_two_of_mod_four_ne_two hm4 hp hm0 hdvd_pm
    have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    let ζ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
    have hζ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
    let η : CyclotomicField m ℚ := ζ ^ (m / p ^ a)
    have hη : IsPrimitiveRoot η (p ^ a) :=
      hζ.pow (NeZero.pos m) (Nat.div_mul_cancel hpa_dvd).symm
    let L : IntermediateField ℚ (CyclotomicField m ℚ) := IntermediateField.adjoin ℚ {η}
    have : IsCyclotomicExtension {p ^ a} ℚ L :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (n := p ^ a) (F := L)
        (hζ := hη)).mpr rfl
    have hL_discr := natAbs_discr_of_isCyclotomicExtension_prime_pow L p a ha hpa_ne_two
    have h_tower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      L (NumberField.RingOfIntegers L) (CyclotomicField m ℚ)
      (NumberField.RingOfIntegers (CyclotomicField m ℚ))
    have hdvd_L : (NumberField.discr L).natAbs ^ Module.finrank L (CyclotomicField m ℚ) ∣
        (NumberField.discr (CyclotomicField m ℚ)).natAbs := by
      rw [h_tower]
      exact dvd_mul_left _ _
    rw [hL_discr, ← pow_mul] at hdvd_L
    have hdvd_sq : p ^ (2 * (p ^ (a - 1) * ((p - 1) * a - 1) *
        Module.finrank L (CyclotomicField m ℚ))) ∣
        (NumberField.discr (CyclotomicField m ℚ)).natAbs ^ 2 := by
      have := pow_dvd_pow_of_dvd hdvd_L 2
      rwa [← pow_mul, mul_comm _ 2] at this
    have hfin : (p ^ a).totient * Module.finrank L (CyclotomicField m ℚ) = m.totient := by
      have h1 := Module.finrank_mul_finrank ℚ L (CyclotomicField m ℚ)
      rw [IsCyclotomicExtension.Rat.finrank (k := p ^ a) L,
        IsCyclotomicExtension.Rat.finrank (k := m) (CyclotomicField m ℚ)] at h1
      exact h1
    have htot_pa : (p ^ a).totient = p ^ (a - 1) * (p - 1) :=
      Nat.totient_prime_pow hp (by omega)
    have hineq : a * m.totient ≤
        2 * (p ^ (a - 1) * ((p - 1) * a - 1) * Module.finrank L (CyclotomicField m ℚ)) := by
      rw [← hfin, htot_pa]
      have h_core : (p - 1) * a ≤ 2 * ((p - 1) * a - 1) := by
        rcases eq_or_lt_of_le hp.two_le with rfl | hp3
        · have ha2 : 2 ≤ a := by
            by_contra hlt
            have ha1 : a = 1 := by omega
            rw [ha1, pow_one] at hpa_ne_two
            exact hpa_ne_two rfl
          omega
        · have : 2 ≤ (p - 1) * a := by
            calc 2 ≤ p - 1 := by omega
              _ = (p - 1) * 1 := (mul_one _).symm
              _ ≤ (p - 1) * a := Nat.mul_le_mul_left _ ha
          omega
      calc a * (p ^ (a - 1) * (p - 1) * Module.finrank L (CyclotomicField m ℚ))
          = p ^ (a - 1) * ((p - 1) * a) * Module.finrank L (CyclotomicField m ℚ) := by ring
        _ ≤ p ^ (a - 1) * (2 * ((p - 1) * a - 1)) * Module.finrank L (CyclotomicField m ℚ) := by
            gcongr
        _ = 2 * (p ^ (a - 1) * ((p - 1) * a - 1) * Module.finrank L (CyclotomicField m ℚ)) := by
            ring
    exact dvd_trans (pow_dvd_pow p hineq) hdvd_sq
  have hprod_dvd : ∏ p ∈ m.primeFactors, p ^ (m.factorization p * m.totient) ∣
      (NumberField.discr (CyclotomicField m ℚ)).natAbs ^ 2 := by
    refine prod_dvd_of_pairwise_coprime m.primeFactors _ _ ?_ hdvd_each
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hprod_eq : ∏ p ∈ m.primeFactors, p ^ (m.factorization p * m.totient) = m ^ m.totient := by
    have hpow : (∏ p ∈ m.primeFactors, p ^ m.factorization p) ^ m.totient =
        ∏ p ∈ m.primeFactors, p ^ (m.factorization p * m.totient) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p _ => (pow_mul p (m.factorization p) m.totient).symm
    rw [← hpow]
    congr 1
    exact Nat.prod_factorization_pow_eq_self hm0
  rw [hprod_eq] at hprod_dvd
  have hpos : 0 < (NumberField.discr (CyclotomicField m ℚ)).natAbs ^ 2 :=
    pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero (CyclotomicField m ℚ))) 2
  exact Nat.le_of_dvd hpos hprod_dvd

end DiscriminantBound

section ElementaryGrowth

private lemma card_add_one_le_max' (S : Finset ℕ) (hS : S.Nonempty) (h2 : ∀ x ∈ S, 2 ≤ x) :
    S.card + 1 ≤ S.max' hS := by
  have hsub : S ⊆ Finset.Icc 2 (S.max' hS) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨h2 x hx, Finset.le_max' S x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hmax2 : 2 ≤ S.max' hS := h2 _ (Finset.max'_mem S hS)
  omega

private lemma prod_le_card_succ_mul_prod_pred (S : Finset ℕ) (h2 : ∀ x ∈ S, 2 ≤ x) :
    ∏ x ∈ S, x ≤ (S.card + 1) * ∏ x ∈ S, (x - 1) := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ r ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set q := S.max' hne
    have hq_mem : q ∈ S := Finset.max'_mem S hne
    have hq_ge : r + 2 ≤ q := by
      have := card_add_one_le_max' S hne h2
      omega
    set T := S.erase q
    have hT_card : T.card = r := by
      rw [Finset.card_erase_of_mem hq_mem, hn]
      omega
    have hT2 : ∀ x ∈ T, 2 ≤ x := fun x hx => h2 x (Finset.mem_of_mem_erase hx)
    have hIH := ih T hT2 hT_card
    have hS_eq : insert q T = S := Finset.insert_erase hq_mem
    have hq_not_T : q ∉ T := Finset.notMem_erase q S
    rw [← hS_eq, Finset.prod_insert hq_not_T, Finset.prod_insert hq_not_T]
    have hstep : q * (r + 1) ≤ (r + 2) * (q - 1) := by
      have hq1 : 1 ≤ q := by omega
      zify [hq1]
      nlinarith
    calc q * ∏ x ∈ T, x
        ≤ q * ((r + 1) * ∏ x ∈ T, (x - 1)) := Nat.mul_le_mul_left q hIH
      _ = (q * (r + 1)) * ∏ x ∈ T, (x - 1) := by ring
      _ ≤ ((r + 2) * (q - 1)) * ∏ x ∈ T, (x - 1) := Nat.mul_le_mul_right _ hstep
      _ = (r + 1 + 1) * ((q - 1) * ∏ x ∈ T, (x - 1)) := by ring

private lemma factorial_succ_le_prod (S : Finset ℕ) (h2 : ∀ x ∈ S, 2 ≤ x) :
    (S.card + 1).factorial ≤ ∏ x ∈ S, x := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ r ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set q := S.max' hne
    have hq_mem : q ∈ S := Finset.max'_mem S hne
    have hq_ge : r + 2 ≤ q := by
      have := card_add_one_le_max' S hne h2
      omega
    set T := S.erase q
    have hT_card : T.card = r := by
      rw [Finset.card_erase_of_mem hq_mem, hn]
      omega
    have hT2 : ∀ x ∈ T, 2 ≤ x := fun x hx => h2 x (Finset.mem_of_mem_erase hx)
    have hIH := ih T hT2 hT_card
    have hS_eq : insert q T = S := Finset.insert_erase hq_mem
    have hq_not_T : q ∉ T := Finset.notMem_erase q S
    rw [← hS_eq, Finset.prod_insert hq_not_T]
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul hq_ge hIH

private lemma le_card_primeFactors_succ_mul_totient (m : ℕ) :
    m ≤ (m.primeFactors.card + 1) * m.totient := by
  have h2 : ∀ p ∈ m.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod := prod_le_card_succ_mul_prod_pred m.primeFactors h2
  have htot := Nat.totient_mul_prod_primeFactors m
  have hrad_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hmul : m * ∏ p ∈ m.primeFactors, p ≤
      ((m.primeFactors.card + 1) * m.totient) * ∏ p ∈ m.primeFactors, p := by
    calc m * ∏ p ∈ m.primeFactors, p
        ≤ m * ((m.primeFactors.card + 1) * ∏ p ∈ m.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left m hprod
      _ = (m.primeFactors.card + 1) * (m * ∏ p ∈ m.primeFactors, (p - 1)) := by ring
      _ = (m.primeFactors.card + 1) * (m.totient * ∏ p ∈ m.primeFactors, p) := by rw [← htot]
      _ = ((m.primeFactors.card + 1) * m.totient) * ∏ p ∈ m.primeFactors, p := by ring
  exact Nat.le_of_mul_le_mul_right hmul hrad_pos

private lemma factorial_primeFactors_le (m : ℕ) (hm : 1 ≤ m) :
    (m.primeFactors.card + 1).factorial ≤ m := by
  have h2 : ∀ p ∈ m.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 := factorial_succ_le_prod m.primeFactors h2
  have h2' : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  exact le_trans h1 (Nat.le_of_dvd (by omega) h2')

private lemma pow_le_factorial_of_large (K n : ℕ) (hn : 2 ^ (2 * K + 1) ≤ n) :
    2 ^ (K * n) ≤ n.factorial := by
  set h := n / 2
  have h_half_ge : 2 ^ (2 * K) ≤ h := by
    have : 2 * 2 ^ (2 * K) ≤ n := by simpa [pow_succ'] using hn
    omega
  have h_prod_ge : (2 ^ (2 * K)) ^ (n - h) ≤ ∏ i ∈ Finset.Ioc h n, i := by
    calc (2 ^ (2 * K)) ^ (n - h)
        = ∏ _i ∈ Finset.Ioc h n, 2 ^ (2 * K) := by
          rw [Finset.prod_const, Nat.card_Ioc]
      _ ≤ ∏ i ∈ Finset.Ioc h n, i := by
          apply Finset.prod_le_prod'
          intro i hi
          have := (Finset.mem_Ioc.mp hi).1
          omega
  have h_sub_fact : ∏ i ∈ Finset.Ioc h n, i ≤ n.factorial := by
    have hsub : Finset.Ioc h n ⊆ Finset.Icc 1 n := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hi).1; omega,
        (Finset.mem_Ioc.mp hi).2⟩
    calc ∏ i ∈ Finset.Ioc h n, i
        ≤ ∏ i ∈ Finset.Icc 1 n, i :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun i hi _ => (Finset.mem_Icc.mp hi).1
      _ = n.factorial := by
          rw [← Finset.prod_Ico_id_eq_factorial]
          rfl
  have hexp : K * n ≤ (2 * K) * (n - h) := by
    have : n ≤ 2 * (n - h) := by omega
    calc K * n ≤ K * (2 * (n - h)) := Nat.mul_le_mul_left K this
      _ = (2 * K) * (n - h) := by ring
  calc 2 ^ (K * n)
      ≤ 2 ^ ((2 * K) * (n - h)) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 ^ (2 * K)) ^ (n - h) := pow_mul 2 (2 * K) (n - h)
    _ ≤ ∏ i ∈ Finset.Ioc h n, i := h_prod_ge
    _ ≤ n.factorial := h_sub_fact

private lemma two_pow_eight_mul_le_pow_totient :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 2 ^ (8 * m) ≤ m ^ m.totient := by
  refine ⟨2 ^ (8 * 2 ^ 17), fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by norm_num)) hm
  set r := m.primeFactors.card + 1
  have hbase : 2 ^ (8 * r) ≤ m := by
    by_cases hr : r ≤ 2 ^ 17
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 8 hr)) hm
    · push Not at hr
      have hfact := pow_le_factorial_of_large 8 r (by omega)
      exact le_trans hfact (factorial_primeFactors_le m hm1)
  have htot := le_card_primeFactors_succ_mul_totient m
  calc 2 ^ (8 * m)
      ≤ 2 ^ (8 * (r * m.totient)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 8 htot)
    _ = (2 ^ (8 * r)) ^ m.totient := by rw [← pow_mul, mul_assoc]
    _ ≤ m ^ m.totient := Nat.pow_le_pow_left hbase m.totient

private lemma two_pow_four_mul_le_cycloAbsDiscr :
    ∃ M : ℕ, ∀ m ∈ familyAll, M ≤ m → 2 ^ (4 * m) ≤ cycloAbsDiscr m := by
  obtain ⟨M, hM⟩ := two_pow_eight_mul_le_pow_totient
  refine ⟨M, fun m hm hMm => ?_⟩
  have h1 := hM m hMm
  have h2 := pow_totient_le_cycloAbsDiscr_sq m hm.1 hm.2
  have h3 : (2 ^ (4 * m)) ^ 2 ≤ (cycloAbsDiscr m) ^ 2 := by
    rw [← pow_mul]
    have : 4 * m * 2 = 8 * m := by ring
    rw [this]
    exact le_trans h1 h2
  nlinarith

end ElementaryGrowth

section DyadicGap

private lemma exists_dyadic_gap (B : ℝ) :
    ∃ X : ℝ, B ≤ X ∧
      ∀ m ∈ familyAll ∪ ({2} : Set ℕ),
        ¬ (X < (cycloAbsDiscr m : ℝ) ∧ (cycloAbsDiscr m : ℝ) ≤ 2 * X) := by
  obtain ⟨M, hM⟩ := two_pow_four_mul_le_cycloAbsDiscr
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max B (cycloAbsDiscr 2 : ℝ))
  set N := max (max N₀ 1) (2 * M + 4)
  have hN_ge_N0 : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_M : 2 * M + 4 ≤ N := le_max_right _ _
  have h2N_gt_B : B < (2 ^ N : ℝ) := by
    have h1 : B < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge_N0
    have h3 : (N : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    linarith
  have h2N_gt_D2 : cycloAbsDiscr 2 < 2 ^ N := by
    have h1 : (cycloAbsDiscr 2 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge_N0
    have h3 : (N : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    exact_mod_cast lt_trans (lt_of_lt_of_le h1 h2) h3
  set L := max M (N / 2 + 1)
  have hL_lt_N : L < N := by omega
  let f : ℕ → ℕ := fun m => Nat.log 2 (cycloAbsDiscr m - 1)
  have hcard : ((Finset.range L).image f).card < (Finset.Ico N (2 * N)).card := by
    calc ((Finset.range L).image f).card
        ≤ (Finset.range L).card := Finset.card_image_le
      _ = L := Finset.card_range L
      _ < N := hL_lt_N
      _ = (Finset.Ico N (2 * N)).card := by rw [Nat.card_Ico]; omega
  obtain ⟨k, hk_mem, hk_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk_ge : N ≤ k := (Finset.mem_Ico.mp hk_mem).1
  have hk_lt : k < 2 * N := (Finset.mem_Ico.mp hk_mem).2
  refine ⟨(2 ^ k : ℝ), ?_, ?_⟩
  · have hpow : (2 ^ N : ℝ) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_ge
    linarith
  · intro m hm ⟨hlo, hhi⟩
    have hlo_nat : 2 ^ k < cycloAbsDiscr m := by exact_mod_cast hlo
    have hhi_nat : cycloAbsDiscr m ≤ 2 ^ (k + 1) := by
      have h2k : (2 : ℝ) * (2 ^ k : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        push_cast [pow_succ']
        ring
      rw [h2k] at hhi
      exact_mod_cast hhi
    have hm_all : m ∈ familyAll := by
      rcases hm with h | h
      · exact h
      · rw [Set.mem_singleton_iff] at h
        subst h
        have : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge
        omega
    have hm_lt_L : m < L := by
      by_cases hMm : M ≤ m
      · have h1 := hM m hm_all hMm
        have h2 : 2 ^ (4 * m) ≤ 2 ^ (2 * N) := by
          have hk1 : k + 1 ≤ 2 * N := by omega
          exact le_trans h1 (le_trans hhi_nat (Nat.pow_le_pow_right (by norm_num) hk1))
        have h4m : 4 * m ≤ 2 * N := (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
        omega
      · omega
    have hfm : f m = k := by
      dsimp only [f]
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega))
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    exact hk_not_img (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt_L, hfm⟩)

end DyadicGap

section AsymptoticContradiction

private lemma not_hasPowerLogAsymptotic_of_subset {F : Set ℕ}
    (hF : F ⊆ familyAll ∪ ({2} : Set ℕ)) : ¬ HasPowerLogAsymptotic F := by
  rintro ⟨c, α, hc, hα, β, hequiv⟩
  let g : ℝ → ℝ := fun X => c * X ^ α * (Real.log X) ^ β
  have hg_pos : ∀ᶠ X : ℝ in atTop, 0 < g X := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hlog : 0 < Real.log X := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    dsimp only [g]
    positivity
  have hfg : Tendsto (fun X => sumHR F X / g X) atTop (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h => h.ne')] at hequiv
    exact hequiv
  have h2_atTop : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have hfg2 : Tendsto (fun X => sumHR F (2 * X) / g (2 * X)) atTop (𝓝 1) :=
    hfg.comp h2_atTop
  have hlog_ratio : Tendsto (fun X : ℝ => Real.log (2 * X) / Real.log X) atTop (𝓝 1) := by
    have h1 : ∀ᶠ X : ℝ in atTop,
        Real.log (2 * X) / Real.log X = Real.log 2 / Real.log X + 1 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hX0 : X ≠ 0 := by linarith
      have hlog0 : Real.log X ≠ 0 := (Real.log_pos hX).ne'
      rw [Real.log_mul (by norm_num) hX0, add_div, div_self hlog0]
    refine Tendsto.congr' (h1.mono fun _ h => h.symm) ?_
    have h0 : Tendsto (fun X : ℝ => Real.log 2 / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using h0.add tendsto_const_nhds
  have hg_ratio : Tendsto (fun X : ℝ => g (2 * X) / g X) atTop (𝓝 ((2 : ℝ) ^ α)) := by
    have h_eq : ∀ᶠ X : ℝ in atTop,
        g (2 * X) / g X = (2 : ℝ) ^ α * (Real.log (2 * X) / Real.log X) ^ β := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hXpos : 0 < X := by linarith
      have hlogX : 0 < Real.log X := Real.log_pos hX
      have hlog2X : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
      dsimp only [g]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hXpos.le,
        Real.div_rpow hlog2X.le hlogX.le]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hXpos α).ne',
        (Real.rpow_pos_of_pos hlogX β).ne']
    refine Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
    have hpow : Tendsto (fun X : ℝ => (Real.log (2 * X) / Real.log X) ^ β) atTop (𝓝 ((1 : ℝ) ^ β)) :=
      (Real.continuousAt_rpow_const (1 : ℝ) β (Or.inl one_ne_zero)).tendsto.comp hlog_ratio
    simpa using tendsto_const_nhds.mul hpow
  have hsum_ratio : Tendsto (fun X : ℝ => sumHR F (2 * X) / sumHR F X) atTop (𝓝 ((2 : ℝ) ^ α)) := by
    have h_comb : Tendsto (fun X : ℝ =>
        (sumHR F (2 * X) / g (2 * X)) * (g (2 * X) / g X) / (sumHR F X / g X))
        atTop (𝓝 (1 * (2 : ℝ) ^ α / 1)) :=
      (hfg2.mul hg_ratio).div hfg one_ne_zero
    rw [one_mul, div_one] at h_comb
    have h_eq : ∀ᶠ X : ℝ in atTop,
        (sumHR F (2 * X) / g (2 * X)) * (g (2 * X) / g X) / (sumHR F X / g X) =
          sumHR F (2 * X) / sumHR F X := by
      have hg2_pos : ∀ᶠ X : ℝ in atTop, 0 < g (2 * X) := h2_atTop.eventually hg_pos
      have hf_pos : ∀ᶠ X : ℝ in atTop, 0 < sumHR F X / g X :=
        hfg.eventually (lt_mem_nhds one_pos)
      filter_upwards [hg_pos, hg2_pos, hf_pos] with X h1 h2 h3
      have hfx : sumHR F X ≠ 0 := by
        intro hzero
        rw [hzero, zero_div] at h3
        exact lt_irrefl 0 h3
      field_simp [h1.ne', h2.ne', hfx]
    exact h_comb.congr' h_eq
  have h2α : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hne_ev : ∀ᶠ X : ℝ in atTop, sumHR F (2 * X) ≠ sumHR F X := by
    filter_upwards [hsum_ratio.eventually (lt_mem_nhds h2α)] with X hgt
    intro heq
    rw [heq] at hgt
    by_cases h0 : sumHR F X = 0
    · rw [h0, div_zero] at hgt; linarith
    · rw [div_self h0] at hgt; linarith
  rw [eventually_atTop] at hne_ev
  obtain ⟨B, hB⟩ := hne_ev
  obtain ⟨X, hBX, hgap⟩ := exists_dyadic_gap B
  have heq : sumHR F (2 * X) = sumHR F X := by
    dsimp only [sumHR]
    congr 1
    ext m
    by_cases hm : m ∈ F
    · have hiff : (cycloAbsDiscr m : ℝ) ≤ 2 * X ↔ (cycloAbsDiscr m : ℝ) ≤ X := by
        constructor
        · intro hle
          by_contra hgt
          push Not at hgt
          exact hgap m (hF hm) ⟨hgt, hle⟩
        · intro hle
          by_cases hX0 : 0 ≤ X
          · linarith
          · have hD0 : (0 : ℝ) ≤ (cycloAbsDiscr m : ℝ) := Nat.cast_nonneg _
            linarith
      simp [hm, hiff]
    · simp [hm]
  exact hB X hBX heq

end AsymptoticContradiction

end MO383573Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383573.main) := by
  rintro (hAll | hPrime | ⟨p, hp, hodd, hPow⟩)
  · exact MO383573Proof.not_hasPowerLogAsymptotic_of_subset Set.subset_union_left hAll
  · refine MO383573Proof.not_hasPowerLogAsymptotic_of_subset ?_ hPrime
    intro p hp
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Or.inr rfl
    · refine Or.inl ⟨hp.one_le, ?_⟩
      have hodd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp |>.resolve_left hp2
      omega
  · refine MO383573Proof.not_hasPowerLogAsymptotic_of_subset ?_ hPow
    rintro m ⟨n, rfl⟩
    refine Or.inl ⟨Nat.one_le_pow n p hp.pos, ?_⟩
    have hpn_odd : Odd (p ^ n) := hodd.pow
    obtain ⟨k, hk⟩ := hpn_odd
    omega

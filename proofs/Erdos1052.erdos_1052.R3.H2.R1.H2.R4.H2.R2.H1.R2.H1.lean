import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R2
import Mathlib

namespace UPL

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

-- shorter proof of `sum_udiv_eq_prod` adapted from merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R2.H3.lean
lemma od_ppe {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn

open Finset in
lemma od_g_pf (e : ℕ → ℕ) (T : Finset ℕ) : (∀ p ∈ T, p.Prime ∧ e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    intro hT
    have ⟨hap, he⟩ := hT a (mem_insert_self a T)
    rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p (mem_insert_of_mem hp)).1.ne_zero),
      Nat.primeFactors_pow _ he, hap.primeFactors, ih fun p hp => hT p (mem_insert_of_mem hp)]
    rfl

open Finset in
lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime ∧ n.factorization p ≠ 0 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Finsupp.mem_support_iff.mp (by simpa using hp)⟩
  have hins : {d ∈ Icc 1 n | d ∣ n ∧ d.Coprime (n / d)} =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    rw [Erdos1052.properUnitaryDivisors, ← Ico_insert_right hn, filter_insert,
      if_pos ⟨dvd_rfl, by simp [Nat.div_self hn]⟩]
  rw [prod_one_add, add_comm, ← show ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = _ from
    sum_insert (by simp [Erdos1052.properUnitaryDivisors]), ← hins]
  refine (sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro T hT
    simp only [mem_powerset] at hT ⊢
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT
    rw [od_ppe hn.ne'] at hsd
    have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hP p (hT hp)).1.pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [Nat.div_eq_of_eq_mul_left hapos hsd.symm]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hq' := mem_sdiff.mp hq
    exact Nat.coprime_pow_primes _ _ (hP p (hT hp)).1 (hP q hq'.1).1 fun h => hq'.2 (h ▸ hp)
  · intro d hd
    simp only [mem_filter] at hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hd.2.1 hn.ne')
  · intro T hT
    simp only [mem_powerset] at hT
    exact od_g_pf _ T fun p hp => hP p (hT hp)
  · intro d hd
    simp only [mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, -⟩, hdn, hcop⟩ := hd
    conv_rhs => rw [← od_ppe (n := d) (by omega)]
    refine prod_congr rfl fun p hp => ?_
    conv_lhs => rw [← Nat.mul_div_cancel' hdn]
    rw [Nat.factorization_mul (by omega) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd1).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (n := n / d) fun h => ?_, add_zero]
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
    rw [hcop.gcd_eq_one] at this
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [sum_udiv_eq_sum_proper_add hn, od_usum n (Nat.pos_of_ne_zero hn)]

theorem not_seven {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1 + 2 ^ a) : p % 8 ≠ 7 := by
  intro h7
  have hfact : Fact p.Prime := ⟨hp⟩
  have hz : ((1 + 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  have hsq : IsSquare (-1 : ZMod p) := ⟨y ^ a, by rw [← hneg, hy, mul_pow]⟩
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

theorem supplier (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hcard : 4 ≤ n.primeFactors.card)
    (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (hmax : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≤ p) :
    (2 ≤ n.factorization 2 ∧ p ∣ 1 + 2 ^ n.factorization 2 ∧ p % 8 ≠ 7) ∨
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q < p ∧ 2 ≤ n.factorization q ∧
        2 * p ∣ 1 + q ^ n.factorization q) := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hdvd : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hsum]
    exact Dvd.dvd.mul_left hpn 2
  obtain ⟨r, hr, hpr_dvd⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hdvd
  have hrp := Nat.prime_of_mem_primeFactors hr
  have her : 0 < n.factorization r :=
    hrp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hr)
  by_cases hr2 : r = 2
  · subst hr2
    left
    have hp8 : p % 8 ≠ 7 := not_seven hpr hp2 hpr_dvd
    refine ⟨?_, hpr_dvd, hp8⟩
    by_contra hlt
    have ha1 : n.factorization 2 = 1 := by omega
    rw [ha1] at hpr_dvd
    have hp3 : p = 3 := by
      have h3 : p ∣ 3 := by simpa using hpr_dvd
      exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3
    have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
      intro q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      by_cases hq2 : q = 2
      · simp [hq2]
      · have h1 := hmax q hq hq2
        have h2 := hq'.two_le
        have h3 : q = 3 := by omega
        simp [h3]
    have hc := Finset.card_le_card hsub
    have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
    omega
  · right
    have hrodd : Odd r := hrp.odd_of_ne_two hr2
    have hrle := hmax r hr hr2
    have hrne : r ≠ p := by
      rintro rfl
      have h1 : r ∣ r ^ n.factorization r := dvd_pow_self r her.ne'
      have h2 : r ∣ 1 := (Nat.dvd_add_left h1).mp hpr_dvd
      exact hrp.one_lt.ne' (Nat.dvd_one.mp h2)
    have hrlt : r < p := lt_of_le_of_ne hrle hrne
    refine ⟨r, hr, hr2, hrlt, ?_, ?_⟩
    · by_contra hlt
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hpr_dvd
      have hle := Nat.le_of_dvd (by omega) hpr_dvd
      have hpodd : Odd p := hpr.odd_of_ne_two hp2
      obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hrodd
      omega
    · have h2d : 2 ∣ 1 + r ^ n.factorization r := by
        have hodd : Odd (r ^ n.factorization r) := hrodd.pow
        obtain ⟨k, hk⟩ := hodd
        omega
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpr).mpr (Ne.symm hp2)
      exact hcop.mul_dvd_of_dvd_of_dvd h2d hpr_dvd

end UPL

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R2.H1 := by
  intro n hn hcard p hp hp2 hmax
  exact UPL.supplier n hn hcard p hp hp2 hmax

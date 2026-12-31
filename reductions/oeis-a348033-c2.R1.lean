import OMAStatements.S_oeis_a348033_c2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @Qwert-ly
-- Source: OEIS A348033 (Sudharsan Rajendiran); corrected statement oeis-a348033-c2.
-- Mathematical attributions: C. Pomerance, On multiply perfect numbers with a
--   special property, Pacific J. Math. 57 (1975), Corollary 1.2 (A019278
--   prime-power classification); T. Yamada, On finiteness of odd superperfect
--   numbers. Earlier divisor estimates and reductions follow open-math-agents
--   #76479 (@YevhenDiachenko0) and #126443 (@JensFred).

namespace OMA.R_oeis_a348033_c2_R1

/-- Remaining prime-power witness case.  No prime power d = P^a with
s = sigma(d), t = sigma(s) satisfies all the necessary conditions proved in
this file: coprimality, non-prime-power s and t, nontrivial overlap of s and t,
P^a not dividing t, a multiplier k with sigma(s*t) = k * P^a * s, a unitary
split s = A * C, and the overlap and joint-divisibility bounds. -/
def H1 : Prop :=
  ¬ ∃ P a s t k A C h z D : ℕ,
    P.Prime ∧ 0 < a ∧ s = ArithmeticFunction.sigma 1 (P ^ a) ∧ t = ArithmeticFunction.sigma 1 s ∧
    Nat.Coprime (P ^ a) s ∧ ¬ IsPrimePow s ∧ ¬ IsPrimePow t ∧
    1 < Nat.gcd s t ∧ ¬ P ^ a ∣ t ∧ 0 < k ∧
    ArithmeticFunction.sigma 1 (s * t) = k * (P ^ a * s) ∧
    s = A * C ∧ Nat.Coprime A (C * t) ∧
    t.factorization P = h ∧ Nat.gcd (h + 1) (a + 1) = z ∧
    s = (∑ i ∈ Finset.range z, P ^ i) * D ∧
    ArithmeticFunction.sigma 1 A ∣ k * (P ^ h * Nat.gcd t D) ∧
    P ^ (h + 1) ≤ k * P ^ z ∧
    P ^ (a + 1) ≤ (k ^ 2 * C * Nat.gcd s t) ^ 2 ∧
    P ^ (a + 1) ≤ k ^ 2 * C * Nat.gcd t D * P ^ z

/-- Remaining composite (non-prime-power) witness case, including the odd
unitary bound 2^e <= sigma(u) where d * sigma(d) = 2^e * u with u odd. -/
def H2 : Prop :=
  ∀ d u e : ℕ, 1 < d → Odd u → d * ArithmeticFunction.sigma 1 d = 2 ^ e * u →
    Nat.Coprime d (ArithmeticFunction.sigma 1 d) →
    ¬ IsPrimePow d →
    ¬ IsPrimePow (ArithmeticFunction.sigma 1 d) →
    ¬ IsPrimePow (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 d)) →
    2 ^ e ≤ ArithmeticFunction.sigma 1 u →
    ¬ d * ArithmeticFunction.sigma 1 d ∣
      ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 d * ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 d))

end OMA.R_oeis_a348033_c2_R1
/-!
# Prime powers and super multiply perfect numbers (A019278)
C. Pomerance, On multiply perfect numbers with a special property,
Pacific J. Math. 57 (1975), doi:10.2140/pjm.1975.57.511.
This file proves Corollary 1.2, both directions, for n and for sigma(n).
The valuation estimate pure_block_bound follows the principle of Lemma 2.1.
The case of sigma(n) was treated earlier by Dandapat, Hunsucker and Pomerance.
Main theorems in namespace A019278:
prime_power_iff, prime_power_set, image_iff, corollary_1_2.
Lean 4.33.1 with Mathlib, no external number-theory oracle.
-/
namespace OMA.S_oeis_a348033_c2
open ArithmeticFunction
-- Elementary divisor estimates from @YevhenDiachenko0, open-math-agents #76479.
private lemma sigma_one_eq_sum (n : ℕ) : sigma 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sigma_gt_self {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma 1 n := by
  rw [sigma_one_eq_sum]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self d (by omega)
  have hle : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega)] at hle
  omega

private lemma sigma_mul_ge_mul_sigma {a k : ℕ} (hk : 0 < k) :
    k * sigma 1 a ≤ sigma 1 (a * k) := by
  rw [sigma_one_eq_sum, sigma_one_eq_sum, Finset.mul_sum]
  have hsub : a.divisors.image (fun d => k * d) ⊆ (a * k).divisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    refine ⟨?_, mul_ne_zero hd.2 hk.ne'⟩
    rw [mul_comm a k]
    exact mul_dvd_mul_left k hd.1
  have h1 : ∑ x ∈ a.divisors.image (fun d => k * d), x ≤ ∑ x ∈ (a * k).divisors, x :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hk.ne' hxy)] at h1
  exact h1

private theorem block_identity {q : ℕ} (hq : Nat.Prime q) (b : ℕ) :
    sigma 1 (q^b) * (q-1) + 1 = q^b * q := by
  rw [sigma_one_apply_prime_pow hq, ← pow_succ]
  simpa only [Nat.sub_add_cancel (show 1 ≤ q from hq.pos)] using geom_sum_mul_add (q-1) (b+1)

private theorem prime_coprime_block {p : ℕ} (hp : p.Prime) (h : ℕ) :
    Nat.Coprime p (sigma 1 (p^h)) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have ht : p ∣ sigma 1 (p^h) * (p-1) := hd.trans (Nat.dvd_mul_right _ _)
  have h1 := Nat.dvd_mul_left p (p^h)
  rw [← block_identity hp h] at h1
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right ht).mpr h1)
/-- If a block of sigma(P^e) has sum P^h, its excess exponent is paid
for by the length e+1. The proof applies LTE to (P^h)^(e+1). -/
private theorem pure_block_bound {P r b e h : ℕ} (hP : P.Prime) (hr : r.Prime)
    (hrOdd : Odd r) (hb : 0 < b)
    (hsource : r^b ∣ sigma 1 (P^e)) (hpure : sigma 1 (r^b) = P^h) :
    b ≤ 1 + padicValNat r (e+1) := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hsub : P^h - 1 = r * sigma 1 (r^a) := by
    rw [← hpure, sigma_one_apply_prime_pow hr, sigma_one_apply_prime_pow hr,
      Finset.sum_range_succ' (fun i => r ^ i) (a+1)]
    simp only [pow_succ', ← Finset.mul_sum, pow_zero, Nat.add_sub_cancel]
  have hx : 1 < P^h := by
    have h1 : 1 < r^(a+1) := by
      simpa using Nat.pow_lt_pow_right hr.one_lt (Nat.succ_pos a)
    have h2 := sigma_gt_self h1
    rw [hpure] at h2
    omega
  have hn : ¬ r ∣ P^h := by
    rw [← hpure]
    exact hr.coprime_iff_not_dvd.mp (prime_coprime_block hr _)
  have hh : r ∣ P^h-1 := by rw [hsub]; exact Nat.dvd_mul_right _ _
  have hval : padicValNat r (P^h-1) = 1 := by
    rw [hsub, padicValNat.mul hr.ne_zero (sigma_pos 1 _ (pow_ne_zero a hr.ne_zero)).ne',
      padicValNat.self hr.one_lt, padicValNat.eq_zero_of_not_dvd
        (hr.coprime_iff_not_dvd.mp (prime_coprime_block hr _)), add_zero]
  have hpow : r^(a+1) ∣ (P^h)^(e+1)-1 := by
    have hd : r^(a+1) ∣ P^(e+1) - 1 := by
      rw [pow_succ P e, ← block_identity hP e, Nat.add_sub_cancel]
      exact hsource.trans (Nat.dvd_mul_right _ _)
    rw [← pow_mul]
    exact hd.trans (Nat.pow_sub_one_dvd_pow_sub_one P (Nat.dvd_mul_left _ _))
  have hlt : 1 < (P^h)^(e+1) := by
    simpa using Nat.pow_lt_pow_right hx (Nat.succ_pos e)
  have hlte := padicValNat.pow_sub_pow hrOdd hx hh hn (Nat.succ_ne_zero e)
  rw [one_pow, hval] at hlte
  rw [← hlte]
  exact (padicValNat_dvd_iff_le (by omega : (P^h)^(e+1)-1 ≠ 0)).mp hpow

private theorem pure_block_dvd_length {P r b e h : ℕ} (hP : P.Prime) (hr : r.Prime)
    (hrOdd : Odd r) (hb : 2 ≤ b)
    (hsource : r^b ∣ sigma 1 (P^e)) (hpure : sigma 1 (r^b) = P^h) :
    r ∣ e+1 := by
  have hbound := pure_block_bound hP hr hrOdd (by omega) hsource hpure
  by_contra hnot
  rw [padicValNat.eq_zero_of_not_dvd hnot] at hbound
  omega

end OMA.S_oeis_a348033_c2

section
-- OddPrimitive
/-! Elementary primitive divisors for orders a and ab with distinct odd primes.
We only use Fermat's little theorem, the gcd of power differences, and LTE. -/
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Finset

private def HasOrd (P n r : ℕ) : Prop :=
  r ∣ P^n - 1 ∧ ∀ m : ℕ, r ∣ P^m - 1 → n ∣ m

private theorem ord_unique {P n m r : ℕ} : HasOrd P n r → HasOrd P m r → n = m :=
  fun h k => Nat.dvd_antisymm (h.2 _ k.1) (k.2 _ h.1)

private theorem one_lt_power {x n : ℕ} (hx : 1 < x) (hn : 0 < n) : 1 < x^n := by
  simpa using Nat.pow_lt_pow_right hx hn

private theorem oddLTE {p x b : ℕ} (hp : p.Prime) (hx : 1 < x)
    (ho : Odd x) (hb : Odd b) (hd : p ∣ x-1) :
    (x^b-1).factorization p = ((x-1)*b).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) h).mp hd)
  have hb0 := hb.pos
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padicValNat.mul (by omega : x-1 ≠ 0) hb0.ne']
  rcases hp.eq_two_or_odd with ht | hodd
  · subst p
    have he : x^b-1 = (∑ i ∈ range b, x^i)*(x-1) := by
      have h := geom_sum_mul_add (x-1) b
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h
      omega
    have hm : (∑ i ∈ range b, x^i) % 2 = b % 2 := by
      rw [Finset.sum_nat_mod]
      have hall (i : ℕ) : x^i % 2 = 1 := Nat.odd_iff.mp ho.pow
      simp only [hall]
      simp
    have hodd := Nat.odd_iff.mp hb
    have hnd : ¬ 2 ∣ (∑ i ∈ range b, x^i) := by omega
    rw [he, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hnd,
      padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ b), zero_add, add_zero]
  · simpa only [one_pow] using
      padicValNat.pow_sub_pow (Nat.odd_iff.mpr hodd) hx hd hn hb0.ne'

private theorem prim_finish {P n r e : ℕ} (hP : P.Prime) (ho : Odd P) (hr : r.Prime)
    (hn : 1 < n) (hno : Odd n) (hd : n ∣ e+1) (h : HasOrd P n r) :
    r ∈ (sigma 1 (P^e)).primeFactors ∧ 2*n+1 ≤ r := by
  have hn1 : ¬r ∣ P-1 := by
    intro hh
    have := h.2 1 (by simpa using hh)
    exact hn.ne' (Nat.eq_one_of_dvd_one this)
  have hrP : ¬r ∣ P := by
    intro he
    have hdv := he.trans (dvd_pow_self P (show n ≠ 0 by omega))
    exact hr.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hP.pos) hdv).mp h.1)
  have hdiv := h.2 (r-1) (Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hr (hr.coprime_iff_not_dvd.mpr hrP).symm))
  have h2 := hr.two_le
  have hord : Odd r := by
    rcases hr.eq_two_or_odd with he | he
    · subst r
      exact (hn1 (by have hh := Nat.odd_iff.mp ho; have := hP.two_le; omega)).elim
    exact Nat.odd_iff.mpr he
  have hdouble := (Nat.coprime_two_right.mpr hno).symm.mul_dvd_of_dvd_of_dvd
    (show 2 ∣ r-1 by have := Nat.odd_iff.mp hord; omega) hdiv
  refine ⟨Nat.mem_primeFactors.mpr ⟨hr, ?_, (sigma_pos 1 _ (pow_ne_zero e hP.ne_zero)).ne'⟩,
    by have := Nat.le_of_dvd (show 0 < r-1 by omega) hdouble; omega⟩
  have H := h.1.trans (Nat.pow_sub_one_dvd_pow_sub_one P hd)
  rw [pow_succ, ← block_identity hP e, Nat.add_sub_cancel] at H
  exact (hr.dvd_mul.mp H).resolve_right hn1

private theorem pow_small {b : ℕ} (hb : 3 ≤ b) : b+1 ≤ 3^(b-1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [show b.succ - 1 = b-1+1 by omega, pow_succ]
    omega

private theorem pow_square {b : ℕ} (hb : 3 ≤ b) : b*b+1 ≤ 3^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    nlinarith

private theorem prim_single {P e a : ℕ} (hP : P.Prime) (ho : Odd P) (ha : a.Prime)
    (hao : Odd a) (hd : a ∣ e+1) :
    ∃ r ∈ (sigma 1 (P^e)).primeFactors, HasOrd P a r ∧ 2*a+1 ≤ r := by
  have hp : 3 ≤ P := by have := hP.two_le; have hh := Nat.odd_iff.mp ho; omega
  have ha3 : 3 ≤ a := by have := ha.two_le; have hh := Nat.odd_iff.mp hao; omega
  have hpow : (P-1)*a < P^a-1 := by
    have h1 := (pow_small ha3).trans (Nat.pow_le_pow_left hp _)
    have h2 := Nat.mul_le_mul_right P h1
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)] at h2
    rw [add_mul, one_mul, mul_comm a P] at h2
    have := Nat.mul_le_mul_right a (Nat.sub_le P 1)
    omega
  by_contra hc
  have hleft : P^a-1 ≠ 0 := by omega
  have hright : 0 < (P-1)*a := Nat.mul_pos (by omega) ha.pos
  apply (not_le_of_gt hpow)
  apply Nat.le_of_dvd hright
  rw [← Nat.factorization_prime_le_iff_dvd hleft hright.ne']
  intro r hr
  by_cases hrd : r ∣ P^a-1
  · by_cases hr1 : r ∣ P-1
    · exact (oddLTE hr hP.one_lt ho hao hr1).le
    have hh : HasOrd P a r := by
      refine ⟨hrd, fun m hm => ?_⟩
      have hg := Nat.dvd_gcd hrd hm
      rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
      rcases (Nat.dvd_prime ha).mp (Nat.gcd_dvd_left a m) with he|he
      · rw [he, pow_one] at hg
        exact (hr1 hg).elim
      · exact he ▸ Nat.gcd_dvd_right a m
    have H := prim_finish hP ho hr ha.one_lt hao hd hh
    exact (hc ⟨r,H.1,hh,H.2⟩).elim
  · rw [Nat.factorization_eq_zero_of_not_dvd hrd]
    exact Nat.zero_le _

private theorem gap {P a b : ℕ} (hp : 3 ≤ P) (ha : 3 ≤ a) (hab : a<b) :
    ((P^a-1)*b)*((P^b-1)*a) < P^(a*b)-1 := by
  have hb : 3 ≤ b := by omega
  have h1 : a*b+1 ≤ P^b :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right b hab.le) 1).trans
      ((pow_square hb).trans (Nat.pow_le_pow_left hp _))
  have h2 : a+b+b ≤ a*b := by nlinarith
  have h3 : P^(a+b)*(a*b+1) ≤ P^(a*b) := by
    calc
      _ ≤ P^(a+b)*P^b := Nat.mul_le_mul_left _ h1
      _ = _ := (pow_add P (a+b) b).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h2
  have h4 : ((P^a-1)*b)*((P^b-1)*a) ≤ P^(a+b)*(a*b) := by
    calc
      _ ≤ (P^a*b)*(P^b*a) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = _ := by rw [pow_add]; ring
  have h5 := one_lt_power (show 1 < P by omega) (show 0 < a+b by omega)
  rw [mul_add, mul_one] at h3
  omega

private theorem cross {a b m : ℕ} (ha : a.Prime) (hn : ¬ a ∣ m) :
    Nat.gcd (a*b) m ∣ b := by
  have hco : Nat.Coprime (Nat.gcd (a*b) m) a :=
    (ha.coprime_iff_not_dvd.mpr hn).symm.of_dvd_left (Nat.gcd_dvd_right _ _)
  exact hco.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)

private theorem prim_pair {P e a b : ℕ} (hP : P.Prime) (ho : Odd P)
    (ha : a.Prime) (hao : Odd a) (hb : b.Prime) (hbo : Odd b)
    (hab : a<b) (hd : a*b ∣ e+1) :
    ∃ r ∈ (sigma 1 (P^e)).primeFactors, HasOrd P (a*b) r ∧ 2*(a*b)+1 ≤ r := by
  have hp : 3 ≤ P := by have := hP.two_le; have hh := Nat.odd_iff.mp ho; omega
  have ha3 : 3 ≤ a := by have := ha.two_le; have hh := Nat.odd_iff.mp hao; omega
  have hpow := gap hp ha3 hab
  have h1 := one_lt_power hP.one_lt ha.pos
  have h2 := one_lt_power hP.one_lt hb.pos
  have hl : 0 < (P^a-1)*b := Nat.mul_pos (by omega) hb.pos
  have hr : 0 < (P^b-1)*a := Nat.mul_pos (by omega) ha.pos
  have hcopa : a.Coprime b := ha.coprime_iff_not_dvd.mpr (by
    intro hyp
    rcases (Nat.dvd_prime hb).mp hyp with he|he <;> omega)
  by_contra hc
  apply (not_le_of_gt hpow)
  apply Nat.le_of_dvd (Nat.mul_pos hl hr)
  rw [← Nat.factorization_prime_le_iff_dvd (by omega : P^(a*b)-1 ≠ 0) (Nat.mul_pos hl hr).ne']
  intro r hpr
  by_cases hrd : r ∣ P^(a*b)-1
  · rw [Nat.factorization_mul hl.ne' hr.ne', Finsupp.add_apply]
    by_cases hra : r ∣ P^a-1
    · rw [pow_mul, oddLTE hpr h1 ho.pow hbo hra]
      exact Nat.le_add_right _ _
    by_cases hrb : r ∣ P^b-1
    · rw [mul_comm a b, pow_mul, oddLTE hpr h2 ho.pow hao hrb]
      exact Nat.le_add_left _ _
    have hh : HasOrd P (a*b) r := by
      refine ⟨hrd, fun m hm => ?_⟩
      have hg := Nat.dvd_gcd hrd hm
      rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
      apply hcopa.mul_dvd_of_dvd_of_dvd
      · by_contra hn
        exact hrb (hg.trans (Nat.pow_sub_one_dvd_pow_sub_one P (cross ha hn)))
      · by_contra hn
        rw [mul_comm a b] at hg
        exact hra (hg.trans (Nat.pow_sub_one_dvd_pow_sub_one P (cross hb hn)))
    have H := prim_finish hP ho hpr (show 1 < a*b by nlinarith) (hao.mul hbo) hd hh
    exact (hc ⟨r,H.1,hh,H.2⟩).elim
  · rw [Nat.factorization_eq_zero_of_not_dvd hrd]
    exact Nat.zero_le _
end A019278
end

section
-- OddCount
/-! Distinct primitive factors for orders in S and in a(S \\ {a}). -/
namespace A019278
open Finset ArithmeticFunction

private theorem count_witnesses {P e T a : ℕ} (hP : P.Prime) (ho : Odd P) (hs : T = sigma 1 (P^e))
    (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ Odd r ∧ r ∣ e+1) (ha : a ∈ S)
    (hmin : ∀ r ∈ S, a ≤ r) :
    ∃ Y : Finset ℕ, Y ⊆ T.primeFactors ∧ Disjoint S Y ∧ S.card ≤ Y.card ∧
      ∀ r ∈ Y, 2*a+1 ≤ r := by
  subst T
  obtain ⟨hap,hao,had⟩ := hS a ha
  let E := (S.erase a).image (a * ·)
  let D := S ∪ E
  have hd : Disjoint S E := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have he := ((Nat.dvd_prime (hS _ hx).1).mp (Nat.dvd_mul_right a b)).resolve_left hap.ne_one
    exact (hS b (mem_erase.mp hb).2).1.ne_one
      (Nat.eq_of_mul_eq_mul_left hap.pos (by simpa using he.symm : a*b = a*1))
  have hc : D.card = S.card + (S.erase a).card := by
    unfold D
    rw [card_union_of_disjoint hd]
    exact congrArg (S.card + ·)
      (card_image_of_injOn (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hap.pos hh))
  have hall (n : ℕ) (hn : n ∈ D) :
      ∃ r ∈ (sigma 1 (P^e)).primeFactors, HasOrd P n r ∧ 2*a+1 ≤ r := by
    rcases mem_union.mp hn with h | h
    · obtain ⟨hp,hh,hdd⟩ := hS n h
      obtain ⟨r,hr,hor,hle⟩ := prim_single hP ho hp hh hdd
      have := hmin n h
      exact ⟨r,hr,hor,by omega⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hne,hmem⟩ := mem_erase.mp hb
      obtain ⟨hp,hh,hdd⟩ := hS b hmem
      have hlt := lt_of_le_of_ne (hmin b hmem) (Ne.symm hne)
      have hab := ((Nat.coprime_primes hap hp).mpr (Ne.symm hne)).mul_dvd_of_dvd_of_dvd had hdd
      obtain ⟨r,hr,hor,hle⟩ := prim_pair hP ho hap hao hp hh hlt hab
      have := Nat.le_mul_of_pos_right a hp.pos
      exact ⟨r,hr,hor,by omega⟩
  classical
  let f := fun n => if h : n ∈ D then (hall n h).choose else 0
  have hf (n : ℕ) (h : n ∈ D) : f n ∈ (sigma 1 (P^e)).primeFactors ∧
      HasOrd P n (f n) ∧ 2*a+1 ≤ f n := by
    simp only [f, dif_pos h]
    exact (hall n h).choose_spec
  let U := D.image f
  have hu : U.card = D.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact ord_unique (hxy ▸ (hf x hx).2.1 : HasOrd P x (f y)) (hf y hy).2.1
  have hu' (r : ℕ) (hr : r ∈ U) : r ∈ (sigma 1 (P^e)).primeFactors ∧ 2*a+1 ≤ r := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    exact ⟨(hf n hn).1,(hf n hn).2.2⟩
  have hsub : U ∩ S ⊆ S.erase a := by
    intro r hr
    obtain ⟨hx,hy⟩ := mem_inter.mp hr
    have := (hu' r hx).2
    exact mem_erase.mpr ⟨by omega,hy⟩
  refine ⟨U \ S,fun r hr => (hu' r (mem_sdiff.mp hr).1).1,sdiff_disjoint.symm,?_,
    fun r hr => (hu' r (mem_sdiff.mp hr).1).2⟩
  have := card_le_card hsub
  have := card_sdiff_add_card_inter U S
  omega
end A019278
end

section
-- OddPower
/-!
# No odd prime power is in A019278
All variables have type ℕ except the rational local ratios.
-/

open ArithmeticFunction Finset OMA.S_oeis_a348033_c2

namespace A019278
namespace OddPower

private def localRatio (P T r : ℕ) : ℚ :=
  (↑(P ^ (sigma 1 (r ^ T.factorization r)).factorization P) : ℚ) /
    ↑(r ^ T.factorization r)

private lemma local_nonneg (P T r : ℕ) : 0 ≤ localRatio P T r := by
  unfold localRatio
  positivity

private lemma product_identity {P T : ℕ} (hT : 0 < T) :
    (∏ r ∈ T.primeFactors, localRatio P T r) =
      (↑(P ^ (sigma 1 T).factorization P) : ℚ) / ↑T := by
  unfold localRatio
  have hn : ∀ r ∈ T.primeFactors, sigma 1 (r ^ T.factorization r) ≠ 0 := by
    intro r hr
    exact (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne'
  have hval : (sigma 1 T).factorization P =
      ∑ r ∈ T.primeFactors, (sigma 1 (r ^ T.factorization r)).factorization P := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hT.ne',
      Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_prod_apply hn]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, Finset.prod_pow_eq_pow_sum,
    ← hval, ← Nat.prod_primeFactors_pow_factorization hT.ne']

private lemma lower_product {P e T : ℕ} (hP : P.Prime) (hs : T = sigma 1 (P^e))
    (hb : P^e ∣ sigma 1 T) :
    1 - 1/(P:ℚ) < ∏ r ∈ T.primeFactors, localRatio P T r := by
  have hT : 0 < T := hs.symm ▸ sigma_pos _ _ (pow_ne_zero e hP.ne_zero)
  have hv := (hP.pow_dvd_iff_le_factorization (sigma_pos 1 T hT.ne').ne').mp hb
  have hh := Nat.pow_le_pow_right hP.pos hv
  have hlow : T*(P-1) < P^(sigma 1 T).factorization P * P :=
    lt_of_lt_of_le (by rw [hs]; exact Nat.lt_of_succ_le (block_identity hP e).le)
      (Nat.mul_le_mul_right P hh)
  have hP1 : 1 ≤ P := hP.pos
  have hlow' : (T:ℚ)*(P-1:ℚ) < (↑(P^(sigma 1 T).factorization P) : ℚ) * P := by
    have : (↑(T*(P-1)) : ℚ) < ↑(P^(sigma 1 T).factorization P * P) := by exact_mod_cast hlow
    simpa only [Nat.cast_mul, Nat.cast_sub hP1, Nat.cast_one] using this
  rw [product_identity hT]
  have hp' : (0:ℚ) < P := by exact_mod_cast hP.pos
  have ht' : (0:ℚ) < T := by exact_mod_cast hT
  conv_lhs => lhs; rw [← div_self hp'.ne']
  rw [← sub_div, div_lt_div_iff₀ hp' ht']
  linarith only [hlow']

private lemma odd_sum_even_power {P : ℕ} (ho : Odd P) (i : ℕ) :
    Odd (∑ j ∈ Finset.range (2*i+1), P^j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2*i.succ+1 = (2*i+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih.add_odd ho.pow).add_odd ho.pow

private lemma even_sum_dvd {P : ℕ} (i : ℕ) :
    P+1 ∣ ∑ j ∈ Finset.range (2*i+2), P^j := by
  induction i with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ i ih =>
    rw [show 2*i.succ+2 = (2*i+2)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]
    apply dvd_add ih
    exact ⟨P^(2*i+2), by rw [pow_succ P (2*i+2)]; ring⟩

private lemma mersenne_prime_power {P b h : ℕ} (ho : Odd P) (hb : 0 < b)
    (heq : P^h+1 = 2^(b+1)) : P+1 = 2^(b+1) := by
  have hop := Nat.odd_iff.mp ho
  have hh : Odd h := by
    rcases Nat.even_or_odd h with he | hodd
    · exfalso
      obtain ⟨k,hk⟩ := he
      have h4 : 4 ∣ P^h+1 := by
        rw [heq]
        exact pow_dvd_pow 2 (show 2 ≤ b+1 by omega)
      obtain ⟨m,hm⟩ := (show Odd (P^k) from ho.pow)
      obtain ⟨w,hw⟩ := h4
      rw [hk, pow_add, hm] at hw
      have : 4*(m*m+m)+2 = 4*w := by nlinarith only [hw]
      omega
    · exact hodd
  have hquot (k : ℕ) : ∃ v, Odd v ∧ P^(2*k+1)+1 = (P+1)*v := by
    induction k with
    | zero => exact ⟨1, odd_one, by simp⟩
    | succ k ih =>
      obtain ⟨v,hv,he⟩ := ih
      refine ⟨v+(P-1)*P^(2*k+1), hv.add_even ((show Even (P-1) by rw [Nat.even_iff]; omega).mul_right _), ?_⟩
      rw [show 2*k.succ+1 = 2*k+1+2 by omega, pow_add]
      have hP := Nat.sub_add_cancel (by omega : 1 ≤ P)
      have ht : (P+1)*(P-1)+1=P^2 := by nlinarith
      rw [← ht, mul_add (P+1), ← he]
      ring
  obtain ⟨k,hk⟩ := hh
  obtain ⟨v,hv,hv'⟩ := hquot k
  rw [← hk, heq] at hv'
  have hdiv : v ∣ 2^(b+1) := hv' ▸ Nat.dvd_mul_left _ _
  have hc : Nat.Coprime v (2^(b+1)) := (Nat.coprime_two_right.mpr hv).pow_right _
  have hv1 : v=1 := Nat.eq_one_of_dvd_one (hc.dvd_of_dvd_mul_left (by simpa using hdiv))
  simpa [hv1] using hv'.symm

private lemma two_not_pure {P e : ℕ} (hP : P.Prime) (ho : Odd P)
    (h2 : 2 ∈ (sigma 1 (P^e)).primeFactors) (h : ℕ) :
    sigma 1 (2 ^ (sigma 1 (P^e)).factorization 2) ≠ P^h := by
  intro hx
  let T := sigma 1 (P^e)
  let b := T.factorization 2
  have hT : T ≠ 0 := (Nat.mem_primeFactors.mp h2).2.2
  have hd : 2 ∣ T := Nat.dvd_of_mem_primeFactors h2
  have hb : 0 < b := (Nat.prime_two.dvd_iff_one_le_factorization hT).mp hd
  have hh : P^h+1=2^(b+1) := by
    rw [← hx]
    simpa [b,T,pow_succ] using block_identity Nat.prime_two b
  have hplus := mersenne_prime_power ho hb hh
  have he : Odd e := by
    rcases Nat.even_or_odd e with hev | hodd
    · obtain ⟨i,hi⟩ := hev
      have hoddT : Odd T := by
        unfold T
        rw [sigma_one_apply_prime_pow hP, hi, ← two_mul]
        exact odd_sum_even_power ho i
      exact False.elim <| (Nat.not_even_iff_odd.mpr hoddT) (even_iff_two_dvd.mpr hd)
    · exact hodd
  obtain ⟨k,hk⟩ := he
  have he' : P+1 ∣ T := by
    unfold T
    rw [sigma_one_apply_prime_pow hP,hk]
    exact even_sum_dvd k
  rw [hplus,Nat.prime_two.pow_dvd_iff_le_factorization hT] at he'
  unfold b at he'
  omega

private def OPrimes (n : ℕ) := n.primeFactors.erase 2

private lemma mem_o {n r : ℕ} : r ∈ OPrimes n ↔ r ≠ 2 ∧ r.Prime ∧ r ∣ n ∧ n ≠ 0 := by
  simp only [OPrimes, Finset.mem_erase, Nat.mem_primeFactors]

private lemma odd_block_not_pure {P e T r : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (hr : r ∈ T.primeFactors) (hr2 : r ≠ 2)
    (hn : r ∉ OPrimes (e+1)) (h : ℕ) : sigma 1 (r ^ T.factorization r) ≠ P^h := by
  intro hx
  have rh := Nat.prime_of_mem_primeFactors hr
  have ro := rh.odd_of_ne_two hr2
  have hb := (rh.dvd_iff_one_le_factorization (Nat.mem_primeFactors.mp hr).2.2).mp
    (Nat.dvd_of_mem_primeFactors hr)
  have h2 : 2 ≤ T.factorization r := by
    by_contra hlt
    have hb' : T.factorization r = 1 := by omega
    rw [hb', sigma_one_apply_prime_pow rh, Finset.sum_range_succ] at hx
    simp only [Finset.sum_range_one, pow_zero, pow_one] at hx
    have he : Even (1+r) := odd_one.add_odd ro
    rw [hx] at he
    exact Nat.not_even_iff_odd.mpr ho.pow he
  have src : r ^ T.factorization r ∣ sigma 1 (P^e) := by
    rw [← hs]
    exact Nat.ordProj_dvd _ _
  exact hn (mem_o.mpr ⟨hr2,rh,pure_block_dvd_length hP rh ro h2 src hx,by omega⟩)

private lemma ratio_le {P T r m k : ℕ} (hr : r.Prime) (hm : 1 < m) (hmr : m ≤ r)
    (hk : 0 < k) (h :
      k * P ^ (sigma 1 (r ^ T.factorization r)).factorization P ≤ sigma 1 (r ^ T.factorization r)) :
    localRatio P T r ≤ (m:ℚ) / ↑(k * (m-1)) := by
  let b := T.factorization r
  let F := sigma 1 (r^b)
  let R := P ^ (F.factorization P)
  have h1 : (m-1)*F ≤ m*r^b := by
    have h2 : m*r^b*(r-1) ≥ (m-1)*F*(r-1) := by
      have hmul : (m-1)*r ≤ m*(r-1) := by
        have h₁ := Nat.sub_add_cancel (show 1 ≤ m by omega)
        have h₂ := Nat.sub_add_cancel (show 1 ≤ r by omega)
        nlinarith
      have h₃ : F*(r-1) ≤ r^b*r := by
        unfold F
        have := block_identity hr b
        omega
      calc
        (m-1)*F*(r-1) = (m-1)*(F*(r-1)) := by ring
        _ ≤ (m-1)*(r^b*r) := Nat.mul_le_mul_left _ h₃
        _ = ((m-1)*r)*r^b := by ring
        _ ≤ m*(r-1)*r^b := Nat.mul_le_mul_right _ hmul
        _ = m*r^b*(r-1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hbound : R*(k*(m-1)) ≤ m*r^b := by
    rw [show R*(k*(m-1)) = (m-1)*(k*R) by ring]
    exact (Nat.mul_le_mul_left _ h).trans h1
  have ht : (0:ℚ) < ↑(r^b) := by exact_mod_cast pow_pos hr.pos b
  have hm' : (0:ℚ) < ↑(k*(m-1)) := by
    exact_mod_cast Nat.mul_pos hk (show 0 < m-1 by omega)
  change (R:ℚ) / ↑(r^b) ≤ _
  rw [div_le_div_iff₀ ht hm']
  exact_mod_cast hbound

private lemma ratio_all {P T r m : ℕ} (hr : r.Prime) (hm : 1 < m) (hmr : m ≤ r) :
    localRatio P T r ≤ (m:ℚ) / ↑(1 * (m-1)) := by
  apply ratio_le hr hm hmr (by decide)
  rw [one_mul]
  exact Nat.le_of_dvd (sigma_pos _ _ (pow_ne_zero _ hr.ne_zero)) (Nat.ordProj_dvd _ _)

private lemma ratio_not_pure {P T r m : ℕ} (hr : r.Prime) (hm : 1 < m) (hmr : m ≤ r)
    (hn : ∀ h, sigma 1 (r ^ T.factorization r) ≠ P^h) :
    localRatio P T r ≤ (m:ℚ) / ↑(2 * (m-1)) := by
  apply ratio_le hr hm hmr (by decide)
  by_contra hneg
  exact hn _ (Nat.eq_of_dvd_of_lt_two_mul
    (sigma_pos _ _ (pow_ne_zero _ hr.ne_zero)).ne' (Nat.ordProj_dvd _ _) (lt_of_not_ge hneg))

private lemma ratio_two {P e T : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (hr : 2 ∈ T.primeFactors) :
    localRatio P T 2 ≤ 2/3 := by
  have hn : ∀ h, sigma 1 (2 ^ T.factorization 2) ≠ P^h := by
    subst T
    exact two_not_pure hP ho hr
  have ht := sigma_pos 1 _ (pow_ne_zero (T.factorization 2) (by decide : 2 ≠ (0:ℕ)))
  let F := sigma 1 (2^T.factorization 2)
  obtain ⟨u,hu⟩ := Nat.ordProj_dvd F P
  have hu1 : 3 ≤ u := by
    have oddF : Odd F := by
      have h := block_identity Nat.prime_two (T.factorization 2)
      simp only [show (2:ℕ)-1 = 1 by decide, mul_one] at h
      unfold F
      rw [Nat.odd_iff]
      omega
    have oddU := Nat.odd_iff.mp (oddF.of_dvd_nat (show u ∣ F from ⟨_,hu.trans (mul_comm _ _)⟩))
    by_contra h
    have : u = 1 := by omega
    rw [this,mul_one] at hu
    exact hn _ hu
  have hbound : 3 * P ^ F.factorization P ≤ F := by
    calc
      _ ≤ u * P ^ F.factorization P := Nat.mul_le_mul_right _ hu1
      _ = _ := (mul_comm _ _).trans hu.symm
  have hh := ratio_le (P:=P) (T:=T) Nat.prime_two (show 1<2 by decide) (le_refl _)
    (by decide : 0 < 3) hbound
  norm_num at hh
  exact hh

private def Sset (N T : ℕ) := OPrimes N ∩ T.primeFactors

private lemma S_prime {N T r : ℕ} (hr : r ∈ Sset N T) :
    r.Prime ∧ Odd r ∧ r ∣ N ∧ r ∈ T.primeFactors := by
  obtain ⟨hr1,hr2⟩ := Finset.mem_inter.mp hr
  obtain ⟨hn,hp,hd,_⟩ := mem_o.mp hr1
  exact ⟨hp,hp.odd_of_ne_two hn,hd,hr2⟩

private lemma S_ge_three {N T r : ℕ} (hr : r ∈ Sset N T) : 3 ≤ r := by
  obtain ⟨hp,ho,_⟩ := S_prime hr
  have := hp.two_le
  have := Nat.odd_iff.mp ho
  omega

private lemma S_two (N T : ℕ) : 2 ∉ Sset N T := by
  intro h
  have := S_ge_three h
  omega

private lemma other_ratio {P e T r : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (hr : r ∈ T.primeFactors) (hr2 : r ≠ 2)
    (hn : r ∉ Sset (e+1) T) (m : ℕ) (hm : 1 < m) (hmr : m ≤ r) :
    localRatio P T r ≤ (m:ℚ) / ↑(2*(m-1)) := by
  apply ratio_not_pure (Nat.prime_of_mem_primeFactors hr) hm hmr
  exact odd_block_not_pure hP ho hs hr hr2 (fun h => hn (Finset.mem_inter.mpr ⟨h,hr⟩))

private lemma product_rest {P e T : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (Y : Finset ℕ) (hY : Y ⊆ T.primeFactors)
    (h2Y : 2 ∉ Y) (hd : Disjoint (Sset (e+1) T) Y) :
    (∏ r ∈ T.primeFactors, localRatio P T r) ≤
    (if 2 ∈ T.primeFactors then (2:ℚ)/3 else 1) *
    ((∏ r ∈ Sset (e+1) T, localRatio P T r)*(∏ r ∈ Y, localRatio P T r)) := by
  let W := Sset (e+1) T ∪ Y
  have hW : W ⊆ T.primeFactors := Finset.union_subset Finset.inter_subset_right hY
  have h2 : 2 ∉ W := by simp [W,S_two,h2Y]
  have ht : (2 ∈ T.primeFactors \ W) ↔ 2 ∈ T.primeFactors := by simp [h2]
  have hrem :
      (∏ r ∈ T.primeFactors \ W, localRatio P T r) ≤
      (∏ r ∈ T.primeFactors \ W, if 2 = r then (2:ℚ)/3 else 1) := by
    apply Finset.prod_le_prod (fun r _ => local_nonneg _ _ _)
    intro r hr
    obtain ⟨hmem,hout⟩ := Finset.mem_sdiff.mp hr
    split
    next hh => subst r; exact ratio_two hP ho hs hmem
    next hh =>
      have hout' : r ∉ Sset (e+1) T := fun h => hout (Finset.mem_union_left _ h)
      have hu := other_ratio hP ho hs hmem (Ne.symm hh) hout' 2 (by decide)
        (Nat.prime_of_mem_primeFactors hmem).two_le
      norm_num at hu
      exact hu
  rw [Finset.prod_ite_eq, if_congr ht rfl rfl] at hrem
  rw [← Finset.prod_sdiff hW]
  change _ * (∏ r ∈ Sset (e+1) T ∪ Y, localRatio P T r) ≤ _
  rw [Finset.prod_union hd]
  exact mul_le_mul_of_nonneg_right hrem (mul_nonneg
    (Finset.prod_nonneg (fun r _ => local_nonneg _ _ _))
    (Finset.prod_nonneg (fun r _ => local_nonneg _ _ _)))

private lemma alpha_bound {P e T a : ℕ} (ha : a ∈ Sset (e+1) T)
    (hmin : ∀ r ∈ Sset (e+1) T, a ≤ r) (u : ℚ) (hub : localRatio P T a ≤ u) :
    (∏ r ∈ Sset (e+1) T, localRatio P T r) ≤
      (5/4:ℚ) ^ ((Sset (e+1) T).card-1) * u := by
  let S := Sset (e+1) T
  have hu : (∏ r ∈ S.erase a, localRatio P T r) ≤ (∏ _r ∈ S.erase a, (5:ℚ)/4) := by
    apply Finset.prod_le_prod (fun r _ => local_nonneg _ _ _)
    intro r hr
    obtain ⟨hne,hrS⟩ := Finset.mem_erase.mp hr
    have ht := hmin r hrS
    have ha3 := S_ge_three ha
    obtain ⟨hrp,hro,_⟩ := S_prime hrS
    have hr5 : 5 ≤ r := by have := Nat.odd_iff.mp hro; omega
    have h := ratio_all (P:=P) (T:=T) hrp (by decide : 1 < 5) hr5
    norm_num at h
    exact h
  rw [Finset.prod_const, Finset.card_erase_of_mem ha] at hu
  rw [← Finset.prod_erase_mul _ _ ha]
  exact mul_le_mul hu hub (local_nonneg _ _ _) (by positivity)

private lemma product_S {P e T a : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (ha : a ∈ Sset (e+1) T)
    (hmin : ∀ r ∈ Sset (e+1) T, a ≤ r) (Y : Finset ℕ) (hY : Y ⊆ T.primeFactors)
    (h2Y : 2 ∉ Y) (hd : Disjoint (Sset (e+1) T) Y)
    (hcard : (Sset (e+1) T).card ≤ Y.card)
    (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hub : localRatio P T a ≤ u) (hvb : ∀ r ∈ Y, localRatio P T r ≤ v) :
    (∏ r ∈ T.primeFactors, localRatio P T r) ≤
      (if 2 ∈ T.primeFactors then (2:ℚ)/3 else 1) *
        ((5/4:ℚ) ^ ((Sset (e+1) T).card-1) * u * v ^ (Sset (e+1) T).card) := by
  have hh : (∏ r ∈ Y, localRatio P T r) ≤ ∏ _r ∈ Y, v :=
    Finset.prod_le_prod (fun r _ => local_nonneg _ _ _) hvb
  rw [Finset.prod_const] at hh
  apply (product_rest hP ho hs Y hY h2Y hd).trans
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  exact mul_le_mul (alpha_bound ha hmin u hub) (hh.trans (pow_le_pow_of_le_one hv hv' hcard))
    (Finset.prod_nonneg (fun r _ => local_nonneg _ _ _)) (by positivity)

private lemma length_odd {P e T : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (h2 : 2 ∉ T.primeFactors) : Odd (e+1) := by
  rcases Nat.even_or_odd e with he | he
  · exact he.add_odd odd_one
  obtain ⟨k,hk⟩ := he
  have hdiv : P+1 ∣ T := by
    rw [hs,sigma_one_apply_prime_pow hP,hk]
    exact even_sum_dvd k
  have ht : 0 < T := hs.symm ▸ sigma_pos _ _ (pow_ne_zero e hP.ne_zero)
  have hpp : 2 ∣ P+1 := even_iff_two_dvd.mp (ho.add_odd odd_one)
  exact False.elim <| h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hpp.trans hdiv,ht.ne'⟩)

private lemma factor_ne_base {P e T a : ℕ} (hP : P.Prime)
    (hs : T = sigma 1 (P^e)) (ha : a ∈ T.primeFactors) : a ≠ P := by
  subst T
  intro h
  subst a
  exact hP.coprime_iff_not_dvd.mp (prime_coprime_block hP _) (Nat.dvd_of_mem_primeFactors ha)

private lemma factor_not_plus {P e T a : ℕ} (hP : P.Prime) (hs : T = sigma 1 (P^e))
    (hN : Odd (e+1)) (ha : a ∈ Sset (e+1) T) (k : ℕ) : ¬ a ∣ P^k+1 := by
  intro hx
  have hd : a ∣ P^(e+1)-1 := by
    rw [pow_succ, ← block_identity hP e, ← hs, Nat.add_sub_cancel]
    exact (Nat.dvd_of_mem_primeFactors (S_prime ha).2.2.2).trans (Nat.dvd_mul_right _ _)
  have hsub : a ∣ (P^k)^(e+1)-1 := by
    rw [← pow_mul]
    exact hd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.dvd_mul_left _ _))
  have hadd : a ∣ (P^k)^(e+1)+1 := by
    simpa only [one_pow] using hx.trans (hN.nat_add_dvd_pow_add_pow (P^k) 1)
  have hpos : 0 < (P^k)^(e+1) := pow_pos (pow_pos hP.pos _) _
  have htwo : a ∣ 2 := by
    have hd' := Nat.dvd_sub hadd hsub
    rwa [show (P^k)^(e+1)+1-((P^k)^(e+1)-1) = 2 by omega] at hd'
  have := Nat.le_of_dvd (by decide : 0 < 2) htwo
  have := S_ge_three ha
  omega

private lemma lower_bound {P e T : ℕ} (hP : P.Prime) (hs : T = sigma 1 (P^e))
    (hb : P^e ∣ sigma 1 T) (L : ℕ) (hL : 0 < L) (hl : L ≤ P) :
    1 - 1/(L:ℚ) < ∏ r ∈ T.primeFactors, localRatio P T r := by
  apply lt_of_le_of_lt _ (lower_product hP hs hb)
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hL)
    (by exact_mod_cast hl)) _

private lemma empty_contra {P e T : ℕ} (hP : P.Prime) (ho : Odd P) (he : 0 < e)
    (hs : T = sigma 1 (P^e)) (hb : P^e ∣ sigma 1 T) (hS : Sset (e+1) T = ∅) : False := by
  have hP3 : 3 ≤ P := by have := hP.two_le; have := Nat.odd_iff.mp ho; omega
  have hlow := lower_bound hP hs hb 3 (by decide) hP3
  by_cases h2 : 2 ∈ T.primeFactors
  · have hu := product_rest hP ho hs ∅ (by simp) (by simp) (by simp)
    rw [if_pos h2,hS,Finset.prod_empty] at hu
    linarith
  have hN := length_odd hP ho hs h2
  obtain ⟨a,ha,hd⟩ := Nat.exists_prime_and_dvd (show e+1 ≠ 1 by omega)
  have hao := hN.of_dvd_nat hd
  have ha3 : 3 ≤ a := by have := ha.two_le; have := Nat.odd_iff.mp hao; omega
  obtain ⟨r,hr,_,hrr⟩ := prim_single hP ho ha hao hd
  rw [← hs] at hr
  have hu := product_rest hP ho hs {r} (Finset.singleton_subset_iff.mpr hr) (by simp; omega) (by simp [hS])
  rw [if_neg h2,hS,Finset.prod_empty,Finset.prod_singleton] at hu
  have hrr' := other_ratio hP ho hs hr (by omega) (by simp [hS]) 7 (by decide) (by omega)
  norm_num at hrr'
  linarith

private lemma geometric_two {n : ℕ} (hc : 2 ≤ n) (d : ℚ) (hd : d ≤ 1) :
    d * ((5/4:ℚ)^(n-1)*(3/2)*(7/12)^n) ≤ 1 - 1/(3:ℚ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hc
  have hp : ((5/4:ℚ)*(7/12))^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ 1 * ((5/4:ℚ)^(2+m-1)*(3/2)*(7/12)^(2+m)) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = ((5/4:ℚ)*(7/12))^m * (5/4*(3/2)*(7/12)^2) := by
      rw [show 2+m-1 = 1+m by omega, pow_add, pow_add, mul_pow]
      ring
    _ ≤ 1 * (5/4*(3/2)*(7/12)^2) := mul_le_mul_of_nonneg_right hp (by norm_num)
    _ ≤ _ := by norm_num

private lemma big_or_two_contra {P e T a : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (hb : P^e ∣ sigma 1 T)
    (ha : a ∈ Sset (e+1) T) (hmin : ∀ r ∈ Sset (e+1) T, a ≤ r)
    (Y : Finset ℕ) (hY : Y ⊆ T.primeFactors)
    (hd : Disjoint (Sset (e+1) T) Y) (hc : (Sset (e+1) T).card ≤ Y.card)
    (hry : ∀ r ∈ Y, 2*a+1 ≤ r) :
    (Sset (e+1) T).card = 1 ∧ 2 ∉ T.primeFactors := by
  have ha3 := S_ge_three ha
  have h2Y : 2 ∉ Y := fun h => by have := hry _ h; omega
  have hub := ratio_all (P:=P) (T:=T) (S_prime ha).1 (by decide : 1<3) ha3
  norm_num at hub
  have hvb : ∀ r ∈ Y, localRatio P T r ≤ 7/12 := by
    intro r hr
    have := hry r hr
    have hu := other_ratio hP ho hs (hY hr) (by omega)
      (fun h => Finset.disjoint_left.mp hd h hr) 7 (by decide) (by omega)
    norm_num at hu
    exact hu
  have hu := product_S hP ho hs ha hmin Y hY h2Y hd hc (3/2) (7/12)
    (by norm_num) (by norm_num) (by norm_num) hub hvb
  have hP3 : 3 ≤ P := by have := hP.two_le; have := Nat.odd_iff.mp ho; omega
  have hlow := (lower_bound hP hs hb 3 (by decide) hP3).trans_le hu
  have h1 : (Sset (e+1) T).card = 1 := by
    have hpos := Finset.card_pos.mpr (show (Sset (e+1) T).Nonempty from ⟨a,ha⟩)
    by_contra hn
    have hg := geometric_two (by omega : 2 ≤ (Sset (e+1) T).card)
      (if 2 ∈ T.primeFactors then (2:ℚ)/3 else 1) (by split <;> norm_num)
    exact hg.not_gt hlow
  refine ⟨h1,fun h2 => ?_⟩
  rw [if_pos h2,h1] at hlow
  norm_num at hlow

private lemma singleton_contra {P e T a : ℕ} (hP : P.Prime) (ho : Odd P)
    (hs : T = sigma 1 (P^e)) (hb : P^e ∣ sigma 1 T)
    (ha : a ∈ Sset (e+1) T) (hmin : ∀ r ∈ Sset (e+1) T, a ≤ r)
    (Y : Finset ℕ) (hY : Y ⊆ T.primeFactors)
    (hd : Disjoint (Sset (e+1) T) Y) (hc : (Sset (e+1) T).card ≤ Y.card)
    (hry : ∀ r ∈ Y, 2*a+1 ≤ r)
    (h1 : (Sset (e+1) T).card = 1) (h2 : 2 ∉ T.primeFactors)
    (L m w : ℕ) (hL : 0 < L) (hm : 1 < m) (hw : 1 < w)
    (hlP : L ≤ P) (hma : m ≤ a) (hwr : ∀ r ∈ Y, w ≤ r)
    (hcmp : ((m:ℚ) / ↑(1*(m-1))) * ((w:ℚ) / ↑(2*(w-1))) ≤ 1 - 1/(L:ℚ)) : False := by
  have ha3 := S_ge_three ha
  have h2Y : 2 ∉ Y := fun h => h2 (hY h)
  have hub := ratio_all (P:=P) (T:=T) (S_prime ha).1 hm hma
  have hvb : ∀ r ∈ Y, localRatio P T r ≤ (w:ℚ) / ↑(2*(w-1)) := by
    intro r hr
    have := hry r hr
    exact other_ratio hP ho hs (hY hr) (by omega)
      (fun h => Finset.disjoint_left.mp hd h hr) w hw (hwr r hr)
  have hv1 : (w:ℚ) / ↑(2*(w-1)) ≤ 1 := by
    have ht : (0:ℚ) < ↑(2*(w-1)) := by exact_mod_cast (by omega : 0 < 2*(w-1))
    rw [div_le_iff₀ ht,one_mul]
    exact_mod_cast (by omega : w ≤ 2*(w-1))
  have hu := product_S hP ho hs ha hmin Y hY h2Y hd hc _ _
    (by positivity) (by positivity) hv1 hub hvb
  rw [if_neg h2, h1, Nat.sub_self, pow_zero, one_mul, pow_one, one_mul] at hu
  exact (hu.trans hcmp).not_gt (lower_bound hP hs hb L hL hlP)

end OddPower

open OddPower

/-- No positive power of an odd prime belongs to A019278. -/
private theorem odd_prime_power_exclusion {P e : ℕ} (hP : P.Prime) (ho : Odd P) (he : 0 < e) :
    ¬ P^e ∣ sigma 1 (sigma 1 (P^e)) := by
  intro hb
  let T := sigma 1 (P^e)
  let S := Sset (e+1) T
  have hs : T = sigma 1 (P^e) := rfl
  have hne : S.Nonempty := by
    by_contra h
    exact empty_contra hP ho he hs hb (Finset.not_nonempty_iff_eq_empty.mp h)
  let a := S.min' hne
  have ha : a ∈ Sset (e+1) T := S.min'_mem hne
  have hmin : ∀ r ∈ Sset (e+1) T, a ≤ r := fun r hr => S.min'_le r hr
  have hS : ∀ r ∈ S, r.Prime ∧ Odd r ∧ r ∣ e+1 := by
    intro r hr
    obtain ⟨hp,hod,hdiv,_⟩ := S_prime hr
    exact ⟨hp,hod,hdiv⟩
  obtain ⟨Y,hY,hd,hc,hry⟩ := count_witnesses hP ho hs S hS ha hmin
  obtain ⟨h1,h2⟩ := big_or_two_contra hP ho hs hb ha hmin Y hY hd hc hry
  have hN := length_odd hP ho hs h2
  have hc1 := singleton_contra hP ho hs hb ha hmin Y hY hd hc hry h1 h2
  have ha3 := S_ge_three ha
  have hao := Nat.odd_iff.mp (S_prime ha).2.1
  have hPo := Nat.odd_iff.mp ho
  have hP2 := hP.two_le
  have hP3 : 3 ≤ P := by omega
  have hneP := factor_ne_base hP hs (S_prime ha).2.2.2
  have hplus := factor_not_plus hP hs hN ha
  by_cases h7 : 7 ≤ a
  · exact hc1 3 7 11 (by decide) (by decide) (by decide) hP3 h7
      (fun r hr => by have := hry r hr; omega) (by norm_num)
  by_cases h5 : a = 5
  · have hP5 : 5 ≤ P := by
      by_contra h
      exact hplus 2 (by rw [h5, show P = 3 by omega]; decide)
    exact hc1 5 5 11 (by decide) (by decide) (by decide) hP5 h5.ge
      (fun r hr => by have := hry r hr; omega) (by norm_num)
  have haeq : a = 3 := by omega
  have hP7 : 7 ≤ P := by
    by_contra h
    exact hplus 1 (by rw [haeq, show P = 5 by omega]; decide)
  by_cases h11 : 11 ≤ P
  · exact hc1 11 3 7 (by decide) (by decide) (by decide) h11 ha3
      (fun r hr => by have := hry r hr; omega) (by norm_num)
  have hP9 : P ≠ 9 := fun hx => (by decide : ¬ Nat.Prime 9) (hx ▸ hP)
  have hPeq : P = 7 := by omega
  have hr11 : ∀ r ∈ Y, 11 ≤ r := by
    intro r hr
    have hp := Nat.prime_of_mem_primeFactors (hY hr)
    have hro := Nat.odd_iff.mp (hp.odd_of_ne_two (fun h => h2 (h ▸ hY hr)))
    have hr9 : r ≠ 9 := fun hx => (by decide : ¬ Nat.Prime 9) (hx ▸ hp)
    have hrP := factor_ne_base hP hs (hY hr)
    have := hry r hr
    omega
  exact hc1 7 3 11 (by decide) (by decide) (by decide) hP7 ha3 hr11 (by norm_num)

end A019278
end

section
-- TwoBlocks
/-! # Powers of two in A019278: local estimates and products.
No primitive-divisor theorem is used. -/
namespace A019278.Two
open ArithmeticFunction OMA.S_oeis_a348033_c2

private def tw (x : ℕ) : ℕ := 2 ^ padicValNat 2 x
private def V (n : ℕ) : ℕ := tw (sigma 1 n)
private def Mer (p : ℕ) : Prop := ∃ j : ℕ, p+1 = 2^j

private theorem tw_le {x : ℕ} (hx : 0 < x) : tw x ≤ x :=
  Nat.le_of_dvd hx pow_padicValNat_dvd

private theorem tw_dvd (x : ℕ) : tw x ∣ x := pow_padicValNat_dvd

private theorem V_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    V (a*b) = V a * V b := by
  unfold V tw
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      padicValNat.mul (sigma_pos 1 _ ha.ne').ne' (sigma_pos 1 _ hb.ne').ne', pow_add]

private theorem V_one : V 1 = 1 := by simp [V, tw]

private theorem sp {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [sigma_one_apply, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne, add_comm]

private theorem odd_ge {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

private theorem linear {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : ¬ Mer p) :
    5 * V p ≤ 2*p := by
  have hp5 : 5 ≤ p := by
    have := odd_ge hp ho
    have h3 : p ≠ 3 := by rintro rfl; exact h ⟨2,rfl⟩
    rw [Nat.odd_iff] at ho
    omega
  unfold V
  rw [sp hp]
  have hx := Nat.two_pow_pos (padicValNat 2 (p+1))
  change 0 < tw (p+1) at hx
  obtain ⟨m, hm⟩ := tw_dvd (p+1)
  have hm3 : 3 ≤ m := by
    by_contra hh
    have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm' with rfl|rfl|rfl
    · simp at hm
    · rw [mul_one] at hm; exact h ⟨_,hm⟩
    · exact h ⟨padicValNat 2 (p+1) + 1, hm.trans (pow_succ _ _).symm⟩
  nlinarith [Nat.mul_le_mul_left (tw (p+1)) hm3]

private theorem exp_grow {p b : ℕ} (hp : 3 ≤ p) (hb : 3 ≤ b) :
    3 * ((p+1)*(b+1)) ≤ 2 * p^b := by
  induction b, hb using Nat.le_induction with
  | base =>
    have h1 : 12*(p+1) ≤ 16*p := by omega
    have h2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp 2)
    rw [show p^3 = p*p^2 by ring]
    norm_num at h2 ⊢
    omega
  | succ b hb ih =>
    have h1 : (p+1)*(b.succ+1) ≤ (p+1)*(b+1)*p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    rw [pow_succ]
    nlinarith only [h1, Nat.mul_le_mul_right p ih]

private theorem nonlinear {p b : ℕ} (hp : p.Prime) (ho : Odd p) (hb : 2 ≤ b) :
    3 * V (p^b) ≤ p^b := by
  have hp3 := odd_ge hp ho
  have hid := block_identity hp b
  have he : p^(b+1)-1 = sigma 1 (p^b) * (p-1) := by
    rw [pow_succ, ← hid, Nat.add_sub_cancel]
  have hσ := sigma_pos 1 _ (pow_ne_zero b hp.ne_zero)
  change 0 < sigma 1 (p^b) at hσ
  by_cases h : Even (b+1)
  · have hb3 : 3 ≤ b := by obtain ⟨x,hx⟩ := h; omega
    have heq := padicValNat.pow_two_sub_one (n:=b+1) hp.one_lt ho.not_two_dvd_nat
      (Nat.succ_ne_zero b) h
    rw [he, padicValNat.mul hσ.ne' (by omega)] at heq
    have hl : padicValNat 2 (sigma 1 (p^b)) + 1 =
        padicValNat 2 (p+1) + padicValNat 2 (b+1) := by omega
    have hf : V (p^b) * 2 = tw (p+1) * tw (b+1) := by
      unfold V tw
      rw [← pow_succ, hl, pow_add]
    have hle := Nat.mul_le_mul (tw_le (x:=p+1) (Nat.succ_pos p)) (tw_le (x:=b+1) (Nat.succ_pos b))
    have hgr := exp_grow hp3 hb3
    omega
  · have hv : Odd (sigma 1 (p^b)) := by
      rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod]
      have all1 (i : ℕ) : p^i % 2 = 1 := Nat.odd_iff.mp ho.pow
      simp_rw [all1]
      simpa using Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    have hpw := Nat.pow_le_pow_right hp.pos (show 1 ≤ b by omega)
    rw [pow_one] at hpw
    unfold V tw
    rw [padicValNat.eq_zero_of_not_dvd hv.not_two_dvd_nat, pow_zero]
    omega

private theorem block_ratio {p b : ℕ} (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) :
    p * V (p^b) ≤ (p+1)*p^b := by
  by_cases h : b=1
  · rw [h, pow_one, mul_comm p]
    exact Nat.mul_le_mul_right p (by unfold V; rw [sp hp]; exact tw_le (Nat.succ_pos p))
  · have h' := nonlinear hp ho (show 2 ≤ b by omega)
    exact Nat.mul_le_mul (by omega) (by omega)

private theorem bad_ratio {p b : ℕ} (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b)
    (h : ¬Mer p) : 5 * V (p^b) ≤ 2*p^b := by
  by_cases he : b=1
  · rw [he, pow_one]; exact linear hp ho h
  · have := nonlinear hp ho (show 2 ≤ b by omega); omega

/-- Strong induction exposing the whole block of the least prime divisor. -/
private theorem blocks {C : ℕ → Prop} (hone : C 1)
    (step : ∀ p b m : ℕ, Nat.Prime p → Odd p → 1 ≤ b → Odd m → p.Coprime m →
      (∀ r : ℕ, Nat.Prime r → r ∣ m → p < r) → C m → C (p^b*m)) :
    ∀ n : ℕ, Odd n → C n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ho
    by_cases hn : n = 1
    · exact hn.symm ▸ hone
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn
    have hpn : p ∣ n := Nat.minFac_dvd _
    have hop := ho.of_dvd_nat hpn
    let b := n.factorization p
    let m := n / p^b
    have hb : 1 ≤ b := (hp.dvd_iff_one_le_factorization ho.pos.ne').mp hpn
    have hbig : 1 < p^b := by
      simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < b from hb)
    have hmn : m ∣ n := Nat.ordCompl_dvd _ _
    have hm : m < n := Nat.div_lt_self ho.pos hbig
    have hcop : p.Coprime m := Nat.coprime_ordCompl hp ho.pos.ne'
    have hmin (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) : p < r := by
      have hle : p ≤ r := Nat.minFac_le_of_dvd hr.two_le (hrm.trans hmn)
      exact lt_of_le_of_ne hle (fun h => hp.coprime_iff_not_dvd.mp hcop (h.symm ▸ hrm))
    have hom := ho.of_dvd_nat hmn
    have h := step p b m hp hop hb hom hcop hmin (ih m hm hom)
    exact (show p^b*m = n from Nat.ordProj_mul_ordCompl_eq_self _ _) ▸ h

private theorem join {a b x y u v z t : ℕ} (h : x*a ≤ y*u) (h' : z*b ≤ t*v) :
    (x*z)*(a*b) ≤ (y*t)*(u*v) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm y]
  exact Nat.mul_le_mul h h'

/-- Product estimate with a lower cutoff on all Mersenne exponents. -/
private theorem tail (n : ℕ) (ho : Odd n) : ∀ k : ℕ, 2 ≤ k →
    (∀ p j : ℕ, Nat.Prime p → p ∣ n → p+1 = 2^j → k ≤ j) →
    (2^k-2) * V n ≤ 2^k * n := by
  refine blocks (C:=fun n => ∀ k : ℕ, 2 ≤ k →
    (∀ p j : ℕ, Nat.Prime p → p ∣ n → p+1 = 2^j → k ≤ j) →
    (2^k-2) * V n ≤ 2^k * n) ?_ ?_ n ho
  · intro k _ _; rw [V_one,mul_one,mul_one]; exact Nat.sub_le _ _
  intro p b m hp hop hb hom hc hmin ih k hk H
  have hp3 := odd_ge hp hop
  rw [V_mul (pow_pos hp.pos b) hom.pos (hc.pow_left b)]
  by_cases hmer : Mer p
  · obtain ⟨j,hj⟩ := hmer
    have hkj := H p j hp ((dvd_pow_self p (show b ≠ 0 by omega)).trans (Nat.dvd_mul_right _ _)) hj
    have hnext : ∀ q i : ℕ, Nat.Prime q → q ∣ m → q+1 = 2^i → j+1 ≤ i := by
      intro q i hq hd hi
      have hlt := hmin q hq hd
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have hi := ih (j+1) (by omega) hnext
    rw [pow_succ, ← hj, show (p+1)*2-2 = 2*p by omega] at hi
    have hi' : p * V m ≤ (p+1)*m := by nlinarith only [hi]
    have hh := join (block_ratio hp hop hb) hi'
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hkj
    have hcmp : (2^k-2)*((p+1)*(p+1)) ≤ 2^k*(p*p) := by
      have h1 : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega))
      have hr : 2^k-2+2 = 2^k := by omega
      have ha : 2^k ≤ p+1 := by omega
      nlinarith only [congrArg (fun a : ℕ => a * (p+1)*(p+1)) hr,
        Nat.mul_le_mul_right (2*p+1) ha, hp3]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = (2^k-2) * ((p*p)*(V (p^b)*V m)) := by ring
      _ ≤ (2^k-2) * ((p+1)*(p+1)*(p^b*m)) := Nat.mul_le_mul_left _ hh
      _ = ((2^k-2)*((p+1)*(p+1)))*(p^b*m) := by ring
      _ ≤ (2^k*(p*p))*(p^b*m) := Nat.mul_le_mul_right _ hcmp
      _ = _ := by ring
  · have h1 := ih k hk (fun q i hq hd hi => H q i hq (hd.trans (Nat.dvd_mul_left m _)) hi)
    have h2 := bad_ratio hp hop hb hmer
    have h3 : V (p^b) ≤ p^b := by omega
    calc
      _ = V (p^b) * ((2^k-2)*V m) := by ring
      _ ≤ p^b * (2^k*m) := Nat.mul_le_mul h3 h1
      _ = _ := by ring

end A019278.Two
end

section
-- TwoLimits
/-! # Combining local bounds and the odd-length branch. -/
namespace A019278.Two
open ArithmeticFunction OMA.S_oeis_a348033_c2

private theorem decomp {n p : ℕ} (hn : Odd n) (hp : p.Prime) :
    ∃ b m : ℕ, b = n.factorization p ∧ Odd m ∧ ¬p ∣ m ∧
      n = p^b*m ∧ V n = V (p^b)*V m := by
  let b := n.factorization p
  let m := n / p^b
  have hm : Odd m := hn.of_dvd_nat (Nat.ordCompl_dvd n p)
  have hc : p.Coprime m := Nat.coprime_ordCompl hp hn.pos.ne'
  have he : n = p^b*m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  refine ⟨b,m,rfl,hm,hp.coprime_iff_not_dvd.mp hc,he,?_⟩
  exact (congrArg V he).trans (V_mul (pow_pos hp.pos b) hm.pos (hc.pow_left b))

private theorem block_all {p : ℕ} (hp : p.Prime) (ho : Odd p) (b : ℕ) :
    p * V (p^b) ≤ (p+1)*p^b := by
  cases b with
  | zero => rw [pow_zero,V_one,mul_one,mul_one]; omega
  | succ b => exact block_ratio hp ho (by omega)

private theorem upper37 {n : ℕ} (hn : Odd n) (h3 : ¬3∣n) (h7 : ¬7∣n) :
    15*V n ≤ 16*n := by
  have hc : ∀ p j : ℕ, Nat.Prime p → p ∣ n → p+1=2^j → 5 ≤ j := by
    intro p j hp hd he
    have hp2 := hp.two_le
    by_contra hlt
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · norm_num at he; omega
    · norm_num at he; omega
    · have : p = 3 := by norm_num at he; omega
      exact h3 (this ▸ hd)
    · have : p = 7 := by norm_num at he; omega
      exact h7 (this ▸ hd)
    · have : p = 15 := by norm_num at he; omega
      rw [this] at hp
      exact (by decide : ¬ Nat.Prime 15) hp
  have h := tail n hn 5 (by decide) hc
  norm_num at h
  omega

private theorem upper3 {n : ℕ} (hn : Odd n) (h3 : ¬3∣n) :
    4*V n ≤ 5*n := by
  obtain ⟨b,m,_,hm,h7,he,hv⟩ := decomp hn (by decide : Nat.Prime 7)
  have h3m : ¬3∣m := fun hd => h3 (hd.trans (he.symm ▸ Nat.dvd_mul_left m (7^b)))
  have h := Nat.mul_le_mul (block_all (by decide : Nat.Prime 7) (by decide) b)
    (upper37 hm h3m h7)
  rw [he] at hv
  rw [he,hv]
  nlinarith only [h, Nat.zero_le (7^b*m)]

private theorem upper {n : ℕ} (hn : Odd n) : 3*V n ≤ 5*n := by
  obtain ⟨b,m,_,hm,h3,he,hv⟩ := decomp hn Nat.prime_three
  have h := Nat.mul_le_mul (block_all Nat.prime_three (by decide) b) (upper3 hm h3)
  rw [hv]
  have h' : 3*(V (3^b)*V m) ≤ 5*(3^b*m) := by nlinarith only [h]
  exact h'.trans_eq (by rw [← he])

private theorem pure_of_high {n : ℕ} (hn : Odd n) (h3 : ¬3∣n) (hh : n < 2*V n) :
    ∃ k : ℕ, sigma 1 n = 2^k := by
  have hb : ∀ p : ℕ, p.Prime → p ∣ n → ∃ j : ℕ, sigma 1 (p^n.factorization p) = 2^j := by
    intro p hp hpn
    have hop := hn.of_dvd_nat hpn
    obtain ⟨b,m,hb,hm,_,he,hv⟩ := decomp hn hp
    have hb1 : 1 ≤ b := hb.symm ▸ (hp.dvd_iff_one_le_factorization hn.pos.ne').mp hpn
    have h3m : ¬3∣m := fun hd => h3 (hd.trans (he.symm ▸ Nat.dvd_mul_left m (p^b)))
    have hratio : 2*p^b < 5*V (p^b) := by
      by_contra hle
      have hprod := Nat.mul_le_mul (le_of_not_gt hle) (upper3 hm h3m)
      have hl : 2*(V (p^b)*V m) ≤ p^b*m := by nlinarith only [hprod]
      rw [← hv, ← he] at hl
      omega
    have he1 : b=1 := by
      by_contra hne
      have hx := nonlinear hp hop (show 2 ≤ b by omega)
      omega
    have hpmer : Mer p := by
      by_contra hbad
      exact (not_le_of_gt hratio) (bad_ratio hp hop hb1 hbad)
    rw [← hb,he1,pow_one,sp hp]
    exact hpmer
  let S := n.primeFactors
  let f := fun p => sigma 1 (p^n.factorization p)
  have haux : ∀ s : Finset ℕ, s ⊆ S → ∃ k : ℕ, ∏ p ∈ s, f p = 2^k := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro; exact ⟨0,by simp⟩
    | @insert a s ha ih =>
      intro hsub
      have haS : a ∈ n.primeFactors := hsub (Finset.mem_insert_self _ _)
      obtain ⟨k,hk⟩ := hb a (Nat.prime_of_mem_primeFactors haS) (Nat.dvd_of_mem_primeFactors haS)
      obtain ⟨l,hl⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      refine ⟨k+l,?_⟩
      rw [Finset.prod_insert ha, hl, pow_add]
      exact congrArg (· * 2^l) hk
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn.pos.ne',
    Nat.prod_factorization_eq_prod_primeFactors]
  exact haux S (by exact Finset.Subset.refl S)

private theorem prime_of_succ {n : ℕ} (hn : 1 < n) (hs : sigma 1 n = n+1) :
    n.Prime := by
  by_contra h
  obtain ⟨p,hpn,hp,hpl⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp h
  obtain ⟨m,he⟩ := hpn
  have hm : 1 < m := by
    by_contra hle
    have hh : p*m ≤ p*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hi := sigma_mul_ge_mul_sigma (a:=p) (show 0 < m by omega)
  rw [← he,hs] at hi
  have hs' := Nat.mul_le_mul_left m (sigma_gt_self hp)
  nlinarith only [hi,hs',he,hm]

private theorem upper_power {n N : ℕ} (hn : Odd n) (hs : n < 2^N) :
    V n ≤ 2^N := by
  have h := upper hn
  let k := padicValNat 2 (sigma 1 n)
  have he : V n = 2^k := rfl
  by_contra hh
  have hk : N < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) (show N+1 ≤ k by omega)
  rw [pow_succ] at hh'
  omega

private theorem lower_power {n e : ℕ} (hn : Odd n) (h : 2^e ∣ sigma 1 n) : 2^e ≤ V n :=
  Nat.pow_le_pow_right (by decide) ((padicValNat_dvd_iff_le (sigma_pos 1 _ hn.pos.ne').ne').mp h)

private theorem no_three_prime {n e : ℕ} (hn : Odd n) (hn1 : 1 < n) (h3 : ¬3∣n)
    (he : n+1=2^(e+1)) (h : 2^e ∣ sigma 1 n) : n.Prime := by
  have hv := lower_power hn h
  have hv' := upper_power hn (show n < 2^(e+1) by omega)
  have hh : n < 2*V n := by rw [pow_succ] at he; omega
  obtain ⟨k,hk⟩ := pure_of_high hn h3 hh
  have hw : V n = sigma 1 n := by
    have ht : 2^k ≤ V n := lower_power hn (by rw [hk])
    exact le_antisymm (tw_le (sigma_pos 1 _ hn.pos.ne')) (hk ▸ ht)
  apply prime_of_succ hn1
  have := sigma_gt_self hn1
  omega

end A019278.Two
end

section
-- TwoPower
/-! # Necessary condition for powers of two in A019278.
For even length 2m we factor the Mersenne number into (2^m-1)(2^m+1).
All Mersenne primes dividing the second factor must equal 3. -/

namespace A019278.Two
open ArithmeticFunction OMA.S_oeis_a348033_c2

private def NoMer (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → ¬ Mer p

private theorem noMer_bound (n : ℕ) (hn : Odd n) : NoMer n →
    V n ≤ n ∧ (1 < n → 5*V n ≤ 2*n) ∧ (1 < n → ¬n.Prime → 3*V n ≤ n) := by
  refine blocks (C:=fun n => NoMer n → V n ≤ n ∧
    (1 < n → 5*V n ≤ 2*n) ∧ (1 < n → ¬n.Prime → 3*V n ≤ n)) ?_ ?_ n hn
  · intro; rw [V_one]; omega
  intro p b m hp hop hb hom hc _ ih hbad
  have hbm : NoMer m := fun q hq hd => hbad q hq (hd.trans (Nat.dvd_mul_left m _))
  have hbp := hbad p hp ((dvd_pow_self p (show b ≠ 0 by omega)).trans (Nat.dvd_mul_right _ _))
  have hbadp := bad_ratio hp hop hb hbp
  obtain ⟨hm,hm',_⟩ := ih hbm
  rw [V_mul (pow_pos hp.pos b) hom.pos (hc.pow_left b)]
  have h1 : 5 * (V (p^b)*V m) ≤ 2*(p^b*m) := by
    nlinarith only [Nat.mul_le_mul hbadp hm]
  refine ⟨by omega,fun _ => h1,?_⟩
  intro _ hnotprime
  by_cases he : m = 1
  · have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb' : b = 1 := by omega
      rw [he,hb',pow_one,mul_one] at hnotprime
      exact hnotprime hp
    rw [he,V_one,mul_one,mul_one]
    exact nonlinear hp hop hb2
  · have h2 := Nat.mul_le_mul hbadp (hm' (by have := hom.pos; omega))
    nlinarith only [h2, Nat.zero_le (p^b*m)]

private theorem mer_dvd_iff {a b : ℕ} (h : 2^a-1 ∣ 2^b-1) : a ∣ b := by
  have hg := Nat.gcd_eq_left h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hp := Nat.two_pow_pos (a.gcd b)
  have hp' := Nat.two_pow_pos a
  have h1 : a ≤ a.gcd b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  by_cases ha : a = 0
  · have h2 : 2^b-1 = 0 := by simpa [ha] using h
    have h3 := Nat.lt_pow_self (n:=b) (by decide : 1 < 2)
    have : b=0 := by omega
    rw [this]
    exact dvd_zero _
  · have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.gcd_dvd_left a b)
    exact Nat.gcd_eq_left_iff_dvd.mp (by omega)

private theorem odd_mer_divisor_plus {p m : ℕ} (hp : p.Prime) (hd : p ∣ 2^m + 1)
    (hmer : Mer p) : p=3 := by
  obtain ⟨j,hj⟩ := hmer
  have hpp : 2^j-1=p := by omega
  have hm := Nat.two_pow_pos m
  have h2 : 2^(2*m)-1 = (2^m-1)*(2^m+1) := by
    rw [mul_comm 2 m,pow_mul]
    have hx : 2^m-1+1=2^m := by omega
    have hh : (2^m-1)*(2^m+1)+1=(2^m)^2 := by
      nlinarith only [congrArg (fun a : ℕ => a * (2^m+1)) hx]
    omega
  have hd2 : 2^j-1 ∣ 2^(2*m)-1 := by
    rw [hpp,h2]
    exact hd.trans (Nat.dvd_mul_left _ _)
  by_cases hje : 2 ∣ j
  · have h3 : 3 ∣ p := by rw [← hpp]; exact Nat.pow_sub_one_dvd_pow_sub_one 2 hje
    exact ((Nat.dvd_prime hp).mp h3).resolve_left (by decide) |>.symm
  · have hco : j.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hje).symm
    have hjm := hco.dvd_of_dvd_mul_left (mer_dvd_iff hd2)
    have hd' := Nat.pow_sub_one_dvd_pow_sub_one 2 hjm
    rw [hpp] at hd'
    have hd2' := Nat.dvd_sub hd hd'
    rw [show 2^m+1-(2^m-1)=2 by omega] at hd2'
    have hp2 := hp.two_le
    have hp' := Nat.le_of_dvd (by decide : 0 < 2) hd2'
    have hj2 : 2^j < 2^2 := by omega
    have hi := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hj2
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 1 by omega)
    rw [pow_one] at h3
    omega

private theorem plus_shape {m : ℕ} (hm : 4 ≤ m) (ho : Odd (2^m+1))
    (hh : 2^m ≤ 2*V (2^m+1)) :
    ∃ p : ℕ, p.Prime ∧ 2^m+1=3*p ∧ sigma 1 (2^m+1)=4*(p+1) := by
  have hl : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  obtain ⟨b,r,_,hr,h3,he,hv⟩ := decomp ho Nat.prime_three
  have hbad : NoMer r := by
    intro p hp hd hmer
    have hd' : p ∣ 2^m+1 := hd.trans (he.symm ▸ Nat.dvd_mul_left r (3^b))
    exact h3 (odd_mer_divisor_plus hp hd' hmer ▸ hd)
  obtain ⟨h1,h2,h3'⟩ := noMer_bound r hr hbad
  have hb1 : b=1 := by
    by_cases hb0 : b=0
    · rw [hb0,pow_zero,one_mul] at he
      rw [hb0,pow_zero,V_one,one_mul] at hv
      have := h2 (by omega)
      omega
    by_contra hne
    have hx := nonlinear Nat.prime_three (by decide) (show 2 ≤ b by omega)
    have hw : 3*(V (3^b)*V r) ≤ 3^b*r := by nlinarith only [Nat.mul_le_mul hx h1]
    omega
  rw [hb1,pow_one] at he hv
  have hprime : r.Prime := by
    by_contra hh'
    have h4 := h3' (by omega) hh'
    have hv3 : V 3 ≤ 4 := by
      unfold V
      rw [sp Nat.prime_three]
      exact tw_le (by decide)
    have hv' : V 3 * V r ≤ 4 * V r := Nat.mul_le_mul_right _ hv3
    omega
  refine ⟨r,hprime,he,?_⟩
  rw [he,isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr h3),
      sp Nat.prime_three, sp hprime]

private theorem plus_length {m : ℕ} (hm : 4 ≤ m) (ho : Odd (2^m+1))
    (hh : 2^m ≤ 2*V (2^m+1)) : m=5 := by
  obtain ⟨p,_,he,hs⟩ := plus_shape hm ho hh
  have hm5 : 5 ≤ m := by
    by_contra h
    have : m=4 := by omega
    rw [this] at he
    norm_num at he
    omega
  have h8 : 8 ∣ 2^m := pow_dvd_pow 2 (show 3 ≤ m by omega)
  have hn : ¬32 ∣ sigma 1 (2^m+1) := by
    rw [hs]
    omega
  by_contra h
  have h64 : 64 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ m by omega)
  have h32 : 2^5 ≤ 2^(padicValNat 2 (sigma 1 (2^m+1))) := by
    change 32 ≤ V (2^m+1)
    omega
  exact hn ((padicValNat_dvd_iff_le (sigma_pos 1 _ ho.pos.ne').ne').mpr
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h32))

private theorem two_sigma (e : ℕ) : sigma 1 (2^e) = 2^(e+1)-1 := by
  have h := block_identity Nat.prime_two e
  rw [show 2-1=1 by decide,mul_one,← pow_succ] at h
  omega

private theorem necessary {e : ℕ} (he : 1 ≤ e) (h : 2^e ∣ sigma 1 (sigma 1 (2^e))) :
    Nat.Prime (2^(e+1)-1) ∨ e=3 ∨ e=9 := by
  rw [two_sigma] at h
  have hl : 4 ≤ 2^(e+1) := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ e+1 by omega)
  have ho : Odd (2^(e+1)-1) := by rw [Nat.odd_iff,pow_succ]; omega
  by_cases h3 : 3 ∣ 2^(e+1)-1
  · have he2 : 2 ∣ e+1 := mer_dvd_iff (a:=2) h3
    obtain ⟨m, hm⟩ := he2
    by_cases hsmall : m<4
    · have hcases : e=1 ∨ e=3 ∨ e=5 := by omega
      rcases hcases with rfl | rfl | rfl
      · left; exact Nat.prime_three
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact (by decide : ¬(2^5 ∣ sigma 1 (2^6-1))) h
    have hm4 : 4 ≤ m := by omega
    have hp : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm4
    have h2 : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
    have hX : Odd (2^m-1) := by rw [Nat.odd_iff]; omega
    have hY : Odd (2^m+1) := by rw [Nat.odd_iff]; omega
    have hc : Nat.Coprime (2^m-1) (2^m+1) := by
      have hco := Nat.coprime_two_right.mpr hX
      rw [show 2^m+1=(2^m-1)+2 by omega,Nat.coprime_self_add_right]
      exact hco
    have ht : 2^(e+1)-1=(2^m-1)*(2^m+1) := by
      rw [hm,mul_comm 2 m,pow_mul]
      have hx : 2^m-1+1=2^m := by omega
      have hh : (2^m-1)*(2^m+1)+1=(2^m)^2 := by
        nlinarith only [congrArg (fun a : ℕ => a * (2^m+1)) hx]
      omega
    have hV := lower_power ho h
    rw [ht,V_mul hX.pos hY.pos hc] at hV
    have hU := upper_power hX (show 2^m-1 <2^m by omega)
    have hYY : 2^m ≤ 2*V (2^m+1) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
      calc
         2^m * 2^m = 2^(e+1) := by rw [←pow_add,hm,two_mul]
         _ = 2 * 2^e := pow_succ' _ _
         _ ≤ 2 * (2^m*V (2^m+1)) := Nat.mul_le_mul_left _ (hV.trans (Nat.mul_le_mul_right _ hU))
         _ = _ := by ring
    have hh := plus_length hm4 hY hYY
    exact Or.inr (Or.inr (by omega))
  · exact Or.inl (no_three_prime ho (by omega) h3 (by omega) h)

end A019278.Two
end

section
-- Transfer, sufficiency
/-! # A019278 for powers of two. -/

namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Two

private theorem mersenne_sigma {e : ℕ} (hp : Nat.Prime (2^(e+1)-1)) :
    sigma 1 (sigma 1 (2^e)) = 2 * 2^e := by
  rw [two_sigma, sp hp, Nat.sub_add_cancel (Nat.two_pow_pos _), pow_succ']

private theorem sigma341 : sigma 1 341 = 384 := by
  change sigma 1 (11*31) = 384
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 31),
    sp (by decide : Nat.Prime 11),sp (by decide : Nat.Prime 31)]
  rfl

private theorem exceptional_sigma {e : ℕ} (h : e=3 ∨ e=9) :
    sigma 1 (sigma 1 (2^e)) = 3 * 2^e := by
  rw [two_sigma]
  rcases h with rfl | rfl
  · change sigma 1 (3*5) = 3*2^3
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 5),
      sp Nat.prime_three, sp (by decide : Nat.Prime 5)]
    rfl
  · change sigma 1 (3*341) = 3*2^9
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 341),
      sp Nat.prime_three, sigma341]
    rfl

private theorem two_good (e : ℕ) (h : Nat.Prime (2^(e+1)-1) ∨ e=3 ∨ e=9) :
    2^e ∣ sigma 1 (sigma 1 (2^e)) := by
  rcases h with hp|hx
  · rw [mersenne_sigma hp]; exact Nat.dvd_mul_left _ _
  · rw [exceptional_sigma hx]; exact Nat.dvd_mul_left _ _

end A019278
end

section
-- Classification
/-!
# A019278, prime powers
The classification is the prime-power case of C. Pomerance's Corollary 1.2,
Pacific J. Math. 57 (1975), doi:10.2140/pjm.1975.57.511.
-/
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2

private theorem prime_power_iff {P e : ℕ} (hp : P.Prime) (he : 0 < e) :
    P^e ∣ sigma 1 (sigma 1 (P^e)) ↔
      P = 2 ∧ (Nat.Prime (2^(e+1)-1) ∨ e=3 ∨ e=9) := by
  constructor
  · intro h
    rcases hp.eq_two_or_odd with h2 | ho
    · subst P
      exact ⟨rfl, Two.necessary he h⟩
    · exact (odd_prime_power_exclusion hp (Nat.odd_iff.mpr ho) he h).elim
  · rintro ⟨rfl,h⟩
    exact two_good e h

private theorem prime_power_set (n : ℕ) :
    (IsPrimePow n ∧ n ∣ sigma 1 (sigma 1 n)) ↔
      ∃ e : ℕ, 0 < e ∧ n = 2^e ∧ (Nat.Prime (2^(e+1)-1) ∨ e=3 ∨ e=9) := by
  rw [isPrimePow_nat_iff]
  constructor
  · rintro ⟨⟨p,e,hp,he,rfl⟩,hd⟩
    obtain ⟨rfl,h⟩ := (prime_power_iff hp he).mp hd
    exact ⟨e,he,rfl,h⟩
  · rintro ⟨e,he,rfl,h⟩
    exact ⟨⟨2,e,Nat.prime_two,he,rfl⟩,two_good e h⟩

end A019278
end

section
-- OddImage
/-! Odd prime-power values of σ(s) when s divides its second iterate. -/

namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2

private theorem sigma_lt_quad {w : ℕ} (hw : 1 < w) : sigma 1 w < w^2 := by
  rw [sigma_one_eq_sum]
  calc
    _ < ∑ _r ∈ w.divisors, w := by
      apply Finset.sum_lt_sum
      · exact fun r hr => Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hr).1
      · exact ⟨1,Nat.one_mem_divisors.mpr (by omega),hw⟩
    _ = w.divisors.card * w := by simp
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right w (Nat.card_divisors_le_self w)

private theorem oddpart_square {w P f : ℕ} (hp : P.Prime) (ho : Odd P) (hw : 1 < w)
    (how : Odd w) (ht : sigma 1 w ∣ P^f) (hc : w ∣ sigma 1 (P^f)) :
    w ∣ (f+1)^2 := by
  have hw0 : w ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hw0 (by positivity)]
  intro r hr
  by_cases hd : r ∣ w
  · have hro := how.of_dvd_nat hd
    let b := w.factorization r
    have hb : 1 ≤ b := (hr.dvd_iff_one_le_factorization hw0).mp hd
    have hdiv : sigma 1 (r^b) ∣ P^f := by
      apply dvd_trans _ ht
      calc
        _ ∣ sigma 1 (r^b * (w/r^b)) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hr hw0).pow_left b)]
          exact Nat.dvd_mul_right _ _
        _ = _ := congrArg _ (Nat.ordProj_mul_ordCompl_eq_self w r)
    obtain ⟨h,_,he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have hb2 : 2 ≤ b := by
      by_contra hh
      rw [show b=1 by omega,sigma_one_apply_prime_pow hr,Finset.sum_range_succ] at he
      simp only [Finset.sum_range_one,pow_zero,pow_one] at he
      have : Even (1+r) := odd_one.add_odd hro
      rw [he] at this
      exact Nat.not_even_iff_odd.mpr ho.pow this
    have hsrc : r^b ∣ sigma 1 (P^f) := (Nat.ordProj_dvd w r).trans hc
    have hv := pure_block_bound hp hr hro hb hsrc he
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_def (f+1) hr]
    change b ≤ _
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

private theorem three_tenth {f : ℕ} (hf : 10 ≤ f) : (f+1)^4 < 3^f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ f hf ih =>
    have hm : (5*(f+2))^4 ≤ (6*(f+1))^4 :=
      Nat.pow_le_pow_left (by omega) _
    rw [mul_pow,mul_pow] at hm
    rw [pow_succ]
    change (f+2)^4 < _
    omega

private theorem three_half {j : ℕ} (hj : 3 ≤ j) : j^4 ≤ 3^(2*j-2) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have hm : (3*(j+1))^4 ≤ (4*j)^4 :=
      Nat.pow_le_pow_left (by omega) _
    rw [mul_pow,mul_pow] at hm
    rw [show 2*(j+1)-2 = 2*j-2 + 2 by omega,pow_add]
    omega

private theorem no_odd_input {s P f : ℕ} (hp : P.Prime) (ho : Odd P)
    (hs : 1 < s) (hos : Odd s) (ht : sigma 1 s = P^f) (hc : s ∣ sigma 1 (P^f)) : False := by
  have hx := oddpart_square hp ho hs hos (dvd_of_eq ht) hc
  have hp3 : 3 ≤ P := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have hf10 : f < 10 := by
    by_contra h
    have hu : 3^f < (f+1)^4 := by
      calc
        _ ≤ P^f := Nat.pow_le_pow_left hp3 f
        _ = sigma 1 s := ht.symm
        _ < s^2 := sigma_lt_quad hs
        _ ≤ ((f+1)^2)^2 := Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hx) _
        _ = _ := by rw [← pow_mul]
    exact (three_tenth (by omega : 10 ≤ f)).not_ge hu.le
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp (hos.of_dvd_nat hrd); omega
  have hrN := hr.dvd_of_dvd_pow (hrd.trans hx)
  have heq : s = r^s.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hqd
    by_contra hn
    have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp (hos.of_dvd_nat hqd); omega
    have hq5 : 5 ≤ q ∨ 5 ≤ r := by
      have := Nat.odd_iff.mp (hos.of_dvd_nat hqd)
      have := Nat.odd_iff.mp (hos.of_dvd_nat hrd)
      omega
    have hqN := hq.dvd_of_dvd_pow (hqd.trans hx)
    have hcop : q.Coprime r := hq.coprime_iff_not_dvd.mpr (by
      intro h
      exact hn (((Nat.dvd_prime hr).mp h).resolve_left hq.ne_one))
    have hm := Nat.le_of_dvd (by omega : 0 < f+1)
      (hcop.mul_dvd_of_dvd_of_dvd hqN hrN)
    rcases hq5 with h|h <;> nlinarith
  have hpow : 0 < s.primeFactorsList.length := by
    by_contra h
    rw [show s.primeFactorsList.length = 0 by omega,pow_zero] at heq
    omega
  apply odd_prime_power_exclusion hr (hos.of_dvd_nat hrd) hpow
  rwa [← heq,ht]

private theorem even_input {s P f : ℕ} (hp : P.Prime) (ho : Odd P) (hs : 1 < s)
    (h2 : 2 ∣ s) (ht : sigma 1 s = P^f) (hc : s ∣ sigma 1 (P^f)) :
    ∃ b : ℕ, s = 2^b := by
  let b := s.factorization 2
  let w := s / 2^b
  have hs0 : s ≠ 0 := by omega
  have hb : 0 < b := (Nat.prime_two.dvd_iff_one_le_factorization hs0).mp h2
  have he : 2^b * w = s := Nat.ordProj_mul_ordCompl_eq_self s 2
  have h2w : Nat.Coprime 2 w := Nat.coprime_ordCompl Nat.prime_two hs0
  have hw0 : 0 < w := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd s 2) (by omega)
  refine ⟨b,?_⟩
  by_cases hw1 : w = 1
  · simpa only [hw1,mul_one] using he.symm
  have hw : 1 < w := by omega
  have hprod : sigma 1 (2^b) * sigma 1 w = P^f := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (h2w.pow_left b),he,ht]
  have h1 : sigma 1 (2^b) = P := by
    obtain ⟨h,_,eh⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_right_eq _ hprod)
    have hge : sigma 1 (2^b)+1 = 2^(b+1) := by
      simpa [pow_succ] using block_identity Nat.prime_two b
    have hpow : P^h+1 = 2^(b+1) := by rwa [← eh]
    have hm := OddPower.mersenne_prime_power ho hb hpow
    omega
  rw [h1] at hprod
  have hwdiv := oddpart_square hp ho hw (Nat.coprime_two_left.mp h2w)
    (dvd_of_mul_left_eq _ hprod) ((Nat.ordCompl_dvd s 2).trans hc)
  have hf : Odd f := by
    rcases Nat.even_or_odd f with heven | hodd
    · obtain ⟨j,hj⟩ := heven
      have hx : Odd (sigma 1 (P^f)) := by
        rw [sigma_one_apply_prime_pow hp,hj,← two_mul]
        exact OddPower.odd_sum_even_power ho j
      exact (Nat.not_even_iff_odd.mpr hx (even_iff_two_dvd.mpr (h2.trans hc))).elim
    exact hodd
  obtain ⟨j,hj⟩ := hf
  have hd : w ∣ (j+1)^2 := by
    rw [show f+1 = 2*(j+1) by omega,mul_pow] at hwdiv
    exact (h2w.symm.pow_right 2).dvd_of_dvd_mul_left hwdiv
  have hj3 : 3 ≤ j+1 := by
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hw1
    have hr2 := hr.two_le
    have hro := Nat.odd_iff.mp ((Nat.coprime_two_left.mp h2w).of_dvd_nat hrd)
    have := Nat.le_of_dvd (by omega : 0 < j+1) (hr.dvd_of_dvd_pow (hrd.trans hd))
    omega
  have hP3 : 3 ≤ P := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  rw [hj,pow_succ'] at hprod
  have hh := Nat.eq_of_mul_eq_mul_left hp.pos hprod
  have hlt : (j+1)^4 < (j+1)^4 := by
    calc
      _ ≤ 3^(2*(j+1)-2) := three_half hj3
      _ = 3^(2*j) := by rw [show 2*(j+1)-2=2*j by omega]
      _ ≤ P^(2*j) := Nat.pow_le_pow_left hP3 _
      _ = sigma 1 w := hh.symm
      _ < w^2 := sigma_lt_quad hw
      _ ≤ ((j+1)^2)^2 := Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hd) _
      _ = _ := by rw [← pow_mul]
  exact (lt_irrefl _ hlt).elim

/-- A member of A019278 with odd prime-power divisor sum must be a power of two. -/
private theorem odd_image {s P f : ℕ} (hp : P.Prime) (ho : Odd P) (hs : 1 < s)
    (ht : sigma 1 s = P^f) (hc : s ∣ sigma 1 (P^f)) : ∃ b : ℕ, s = 2^b := by
  rcases Nat.even_or_odd s with he|he
  · exact even_input hp ho hs (even_iff_two_dvd.mp he) ht hc
  exact (no_odd_input hp ho hs he ht hc).elim

end A019278
end

section
-- TwoImage, preliminaries
/-! # Preimages of prime powers -/
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Two

/-- A preimage of a prime power is coprime to its base. -/
private theorem image_coprime_base {s p f : ℕ} (hp : p.Prime) (hs : 0 < s)
    (ht : sigma 1 s = p^f) : Nat.Coprime s p := by
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro hps
  let a := s.factorization p
  let u := s / p^a
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hs.ne').mp hps
  have hc : Nat.Coprime p u := Nat.coprime_ordCompl hp hs.ne'
  have hd : sigma 1 (p^a) ∣ p^f := by
    rw [← ht]
    calc
      _ ∣ sigma 1 (p^a*u) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a)]
        exact Nat.dvd_mul_right _ _
      _ = sigma 1 s := congrArg _ (Nat.ordProj_mul_ordCompl_eq_self _ _)
  have hc' := (prime_coprime_block hp a).symm.pow_right f
  have hone := Nat.eq_one_of_dvd_one (hc'.dvd_of_dvd_mul_left (by simpa using hd))
  have hpow : 1 < p^a := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < a from ha)
  have := sigma_gt_self hpow
  omega

end A019278
end

section
-- TwoCorollary
/-! # When sigma(s) is a power of two, the unique nontrivial
member s of A019278 is 21. -/
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Two

/-- Every prime block of an odd preimage of a power of two is
a single Mersenne prime. -/
private theorem two_image_block {s f r : ℕ} (ho : Odd s) (ht : sigma 1 s = 2^f)
    (hr : r.Prime) (hd : r ∣ s) : s.factorization r = 1 ∧ Mer r := by
  obtain ⟨b,m,hb,hm,hcop,he,_⟩ := decomp ho hr
  have hb1 : 1 ≤ b := hb.symm ▸ (hr.dvd_iff_one_le_factorization ho.pos.ne').mp hd
  have hc := hr.coprime_iff_not_dvd.mpr hcop
  have hdv : sigma 1 (r^b) ∣ 2^f := by
    rw [← ht,he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left b)]
    exact Nat.dvd_mul_right _ _
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
  have hrO := ho.of_dvd_nat hd
  have hb' : b=1 := by
    by_contra hn
    have h2 := nonlinear hr hrO (show 2 ≤ b by omega)
    have hv : 2^j ≤ V (r^b) := lower_power hrO.pow (by rw [hj])
    have hpow : 1 < r^b := by simpa using Nat.pow_lt_pow_right hr.one_lt (show 0 < b from hb1)
    have := sigma_gt_self hpow
    omega
  rw [hb',pow_one,sp hr] at hj
  exact ⟨hb.symm.trans hb', j, hj⟩

private theorem two_quotient {s f : ℕ} (hs : 1 < s) (ho : Odd s)
    (ht : sigma 1 s = 2^f) (hc : s ∣ sigma 1 (2^f)) :
    2^(f+1)-1 = 3*s := by
  have hst := sigma_gt_self hs
  rw [ht] at hst
  have ht' : 3*2^f ≤ 5*s :=
    (Nat.mul_le_mul_left 3 (lower_power ho (by rw [ht]))).trans (upper ho)
  rw [two_sigma] at hc
  obtain ⟨k,hk⟩ := hc
  rw [pow_succ] at hk
  have h4 : k < 4 := by
    by_contra h
    have := Nat.mul_le_mul_left s (show 4 ≤ k by omega)
    omega
  have h2 : 2 ≤ k := by
    by_contra h
    have := Nat.mul_le_mul_left s (show k ≤ 1 by omega)
    omega
  have h3 : k=3 := by
    by_contra h
    rw [show k=2 by omega] at hk
    omega
  rw [pow_succ,hk,h3,mul_comm]

private theorem small_plus {s f m : ℕ} (ho : Odd s) (ht : sigma 1 s = 2^f)
    (hd : 2^m+1 ∣ 3*s) : 2^m+1 ∣ 9 := by
  obtain ⟨b,r,hb,_,h3,he,_⟩ := decomp ho Nat.prime_three
  have hb1 : b ≤ 1 := by
    by_cases h : b=0
    · omega
    have h3s : 3 ∣ s := by
      rw [he]
      exact (dvd_pow_self 3 h).trans (Nat.dvd_mul_right _ _)
    have := (two_image_block ho ht Nat.prime_three h3s).1
    omega
  have hcop : Nat.Coprime (2^m+1) r := by
    by_contra h
    obtain ⟨q,hq,hqy,hqr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqs : q ∣ s := by rw [he]; exact hqr.trans (Nat.dvd_mul_left _ _)
    have hmer := (two_image_block ho ht hq hqs).2
    have hq3 := odd_mer_divisor_plus hq hqy hmer
    exact h3 (hq3 ▸ hqr)
  rw [he,← mul_assoc] at hd
  have hh := hcop.dvd_of_dvd_mul_right hd
  exact hh.trans (Nat.mul_dvd_mul_left 3 (show 3^b ∣ 3 from pow_dvd_pow 3 hb1))

private theorem two_image {s f : ℕ} (hs : 1 < s) (ht : sigma 1 s = 2^f)
    (hc : s ∣ sigma 1 (2^f)) : s = 21 := by
  have ho := Nat.coprime_two_right.mp (image_coprime_base Nat.prime_two (by omega : 0 < s) ht)
  have he := two_quotient hs ho ht hc
  have h3 : 3 ∣ 2^(f+1)-1 := by rw [he]; exact Nat.dvd_mul_right _ _
  obtain ⟨m,hm⟩ := mer_dvd_iff (a:=2) h3
  have hd : 2^m+1 ∣ 3*s := by
    rw [← he,hm,mul_comm 2 m,pow_mul]
    have hx : 2^m-1+1=2^m := Nat.sub_add_cancel (Nat.two_pow_pos _)
    have hh : (2^m-1)*(2^m+1)+1=(2^m)^2 := by
      nlinarith only [congrArg (fun a : ℕ => a * (2^m+1)) hx]
    rw [← hh,Nat.add_sub_cancel]
    exact Nat.dvd_mul_left _ _
  have hle := Nat.le_of_dvd (by decide : 0 < 9) (small_plus ho ht hd)
  have hm3 : m ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hcases : f=1 ∨ f=3 ∨ f=5 := by omega
  rcases hcases with rfl|rfl|rfl
  · norm_num at he; omega
  · have hs5 : s=5 := by norm_num at he; omega
    rw [hs5,sp (by decide : Nat.Prime 5)] at ht
    norm_num at ht
  · norm_num at he; omega

end A019278
end

section
-- Pomerance
/-! # Full classification for the hypothesis in Pomerance, Corollary 1.2 -/
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2

private theorem image_iff {n : ℕ} (hn : 1 < n) :
    (IsPrimePow (sigma 1 n) ∧ n ∣ sigma 1 (sigma 1 n)) ↔
      n = 21 ∨ ∃ e : ℕ, 0 < e ∧ n = 2^e ∧ Nat.Prime (2^(e+1)-1) := by
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨P,f,hp,_,ht⟩ := (isPrimePow_nat_iff _).mp h
    rw [← ht] at hc
    rcases hp.eq_two_or_odd with h2 | ho
    · subst P
      exact Or.inl (two_image hn ht.symm hc)
    have hod := Nat.odd_iff.mpr ho
    obtain ⟨b,hb⟩ := odd_image hp hod hn ht.symm hc
    have hb0 : 0 < b := by by_contra! h0; rw [show b=0 by omega,pow_zero] at hb; omega
    right
    refine ⟨b,hb0,hb,?_⟩
    rw [hb,Two.two_sigma] at ht
    have hmer := OddPower.mersenne_prime_power hod hb0
      (show P^f+1=2^(b+1) by rw [ht,Nat.sub_add_cancel (Nat.two_pow_pos _)])
    rwa [show 2^(b+1)-1=P by omega]
  · rintro (rfl|⟨b,hb,rfl,hmer⟩)
    · have h21 : sigma 1 21 = 2^5 := by
        change sigma 1 (3*7) = 2^5
        rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 7),
          Two.sp Nat.prime_three,Two.sp (by decide : Nat.Prime 7)]
        rfl
      rw [h21,Two.two_sigma]
      exact ⟨(isPrimePow_nat_iff _).mpr ⟨2,5,Nat.prime_two,by decide,rfl⟩,by decide⟩
    · refine ⟨?_,two_good b (Or.inl hmer)⟩
      rw [Two.two_sigma]
      exact (isPrimePow_nat_iff _).mpr ⟨_,1,hmer,by decide,pow_one _⟩

private theorem corollary_1_2 {n : ℕ} (hn : 1 < n) :
    ((IsPrimePow n ∨ IsPrimePow (sigma 1 n)) ∧ n ∣ sigma 1 (sigma 1 n)) ↔
      n = 8 ∨ n = 21 ∨ n = 512 ∨
      ∃ e : ℕ, 0 < e ∧ n = 2^e ∧ Nat.Prime (2^(e+1)-1) := by
  rw [or_and_right,prime_power_set,image_iff hn]
  constructor
  · rintro (⟨e,he,hn',(hp|rfl|rfl)⟩|h)
    · exact Or.inr (Or.inr (Or.inr ⟨e,he,hn',hp⟩))
    · exact Or.inl hn'
    · exact Or.inr (Or.inr (Or.inl hn'))
    · exact h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
  · rintro (h|h|h|h)
    · exact Or.inl ⟨3,by decide,h,Or.inr (Or.inl rfl)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨9,by decide,h,Or.inr (Or.inr rfl)⟩
    · exact Or.inr (Or.inr h)

end A019278
end

/-!
# A348033-c2: reduction, necessary conditions, and exclusions
The conclusion of the full conjecture is not assumed or asserted.
-/
/-!
# A348033, corrected statement, arbitrary multiplier

Companion to statements/oeis-a348033-c2.lean, Lean 4.33.1.
The statement and count follow the corrected file, credited there to Sudharsan
Rajendiran. OEIS entry by Antti Karttunen. The first three divisor estimates
and the extraction argument follow @YevhenDiachenko0, open-math-agents #76479.
The divisor constraint adapts @JensFred, #126443. See the accompanying note.
No assertion that the residual proposition has been proved.
-/
namespace OMA.S_oeis_a348033_c2

open ArithmeticFunction


private def Corrected : Prop :=
  ∀ x : ℕ, 1 < x → x ∣ sigma 1 (sigma 1 x) → a x = 0

private def OneParameter : Prop :=
  ∀ d : ℕ, 1 < d → Nat.Coprime d (sigma 1 d) →
    ¬ d * sigma 1 d ∣ sigma 1 (sigma 1 d * sigma 1 (sigma 1 d))

private lemma sigma_mul_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) :
    b * sigma 1 a ≤ a * sigma 1 b := by
  rcases hab with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hb
  have h := sigma_mul_ge_mul_sigma (a := a) hk
  calc
    a * k * sigma 1 a = a * (k * sigma 1 a) := by ring
    _ ≤ a * sigma 1 (a * k) := Nat.mul_le_mul_left a h

-- Arbitrary-multiplier version of @JensFred, #126443.
private lemma divisor_sum_constraint {d s a b k : ℕ} (hd : 0 < d) (hs : 1 < s)
    (hds : sigma 1 d = s) (hperfect : sigma 1 (s * sigma 1 s) = k * d * s)
    (ha : a ∣ d) (hb : b ∣ s) :
    sigma 1 a * (sigma 1 b) ^ 2 ≤ k * a * b ^ 2 := by
  let t := sigma 1 s
  have hspos : 0 < s := by omega
  have ht : 0 < t := by
    change 0 < sigma 1 s
    have h := sigma_gt_self hs
    omega
  have ha_bound : d * sigma 1 a ≤ a * s := by
    simpa only [hds] using sigma_mul_le_of_dvd ha hd
  have hb_bound : s * sigma 1 b ≤ b * t := sigma_mul_le_of_dvd hb hspos
  have ht_bound : t * t ≤ k * d * s := by
    have h := sigma_mul_ge_mul_sigma (a := s) (k := t) ht
    change t * t ≤ sigma 1 (s * sigma 1 s) at h
    simpa only [hperfect] using h
  have h :
      (d * s * s) * (sigma 1 a * (sigma 1 b) ^ 2) ≤
        (d * s * s) * (k * a * b ^ 2) := by
    calc
      _ = (d * sigma 1 a) * ((s * sigma 1 b) * (s * sigma 1 b)) := by ring
      _ ≤ (a * s) * ((b * t) * (b * t)) :=
        Nat.mul_le_mul ha_bound (Nat.mul_le_mul hb_bound hb_bound)
      _ = (a * s * (b * b)) * (t * t) := by ring
      _ ≤ (a * s * (b * b)) * (k * d * s) := Nat.mul_le_mul_left _ ht_bound
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (Nat.mul_pos hd hspos) hspos)

private theorem corrected_iff : Corrected ↔ OneParameter := by
  constructor
  · intro h d hd hc hbad
    have hs : 0 < sigma 1 d := sigma_pos _ _ (by omega)
    have hx : 1 < d * sigma 1 d :=
      lt_of_lt_of_le hd (Nat.le_mul_of_pos_right _ hs)
    have hdiv : d * sigma 1 d ∣ sigma 1 (sigma 1 (d * sigma 1 d)) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hc]
      exact hbad
    have hz := h _ hx hdiv
    unfold a at hz
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    apply hz (show d ∈ (d * sigma 1 d).divisors from Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right _ _, by omega⟩)
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < d)]
    exact ⟨hc, mul_comm _ _⟩
  · intro h x hx hdiv
    unfold a
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro d hd ⟨hc, he⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hd1 : 1 < d := by
      by_contra hle
      have : d = 1 := by omega
      rw [this, sigma_one, mul_one] at he
      omega
    have he' : x = d * sigma 1 d := he.symm.trans (mul_comm _ _)
    rw [he', Nat.mul_div_cancel_left _ hd0] at hc
    rw [he', isMultiplicative_sigma.map_mul_of_coprime hc] at hdiv
    exact h d hd1 hc hdiv

/-- Factorization at every prime. The exponents in s and t must first be added. -/
private theorem local_iff {d s t : ℕ} (hd : d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    d * s ∣ sigma 1 (s * t) ↔
    ∀ p : ℕ, p.Prime →
      d.factorization p + s.factorization p ≤
      ∑ q ∈ (s*t).primeFactors,
        (sigma 1 (q ^ (s.factorization q + t.factorization q))).factorization p := by
  have hst := mul_ne_zero hs ht
  have hpos : sigma 1 (s*t) ≠ 0 := (sigma_pos 1 _ hst).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero hd hs) hpos,
    Nat.factorization_mul hd hs]
  have he : sigma 1 (s*t) = ∏ q ∈ (s*t).primeFactors,
       sigma 1 (q ^ (s.factorization q + t.factorization q)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hst,
      Nat.prod_factorization_eq_prod_primeFactors]
    simp only [Nat.factorization_mul hs ht, Finsupp.add_apply]
  rw [he]
  have hn : ∀ q ∈ (s*t).primeFactors,
      sigma 1 (q ^ (s.factorization q + t.factorization q)) ≠ 0 := by
    intro q hq
    exact (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  simp only [Finsupp.add_apply, Nat.factorization_prod_apply hn]

/-- A unitary block of s supported away from t contributes its sigma to k*d
when that sigma is coprime to s. -/
private theorem retained {d u v t k : ℕ}
    (hu : Nat.Coprime u v) (hut : Nat.Coprime u t)
    (hclean : Nat.Coprime (sigma 1 u) (u*v))
    (h : sigma 1 (u*v*t) = k*d*(u*v)) : sigma 1 u ∣ k*d := by
  apply hclean.dvd_of_dvd_mul_right
  rw [← h, mul_assoc u v t, isMultiplicative_sigma.map_mul_of_coprime (hu.mul_right hut)]
  exact Nat.dvd_mul_right _ _

private theorem coprime_step {d s k : ℕ} (hc : Nat.Coprime s (sigma 1 s))
    (h : sigma 1 (s * sigma 1 s) = k*d*s) :
    sigma 1 s ∣ k*d ∧ s ∣ sigma 1 (sigma 1 s) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
  constructor
  · apply hc.symm.dvd_of_dvd_mul_right
    rw [← h]
    exact Nat.dvd_mul_right _ _
  · apply hc.dvd_of_dvd_mul_left
    rw [h]
    exact Nat.dvd_mul_left _ _

private theorem exclude_coprime_multiplier {d s k : ℕ} (hd : 1 < d)
    (he : sigma 1 d = s) (hc : Nat.Coprime s (sigma 1 s))
    (hk : Nat.Coprime (sigma 1 s) k) :
    sigma 1 (s * sigma 1 s) ≠ k*d*s := by
  intro h
  have h1 := sigma_gt_self hd
  rw [he] at h1
  have h2 := sigma_gt_self (show 1 < s by omega)
  have h3 := Nat.le_of_dvd (by omega : 0 < d)
    (hk.dvd_of_dvd_mul_left (coprime_step hc h).1)
  omega

private theorem block_upper {q : ℕ} (hq : Nat.Prime q) (b : ℕ) :
    sigma 1 (q^b) < 2 * q^b := by
  have hx := block_identity hq b
  have hq2 := hq.two_le
  have hi : q^b * q ≤ 2 * q^b * (q-1) := by
    calc
      _ ≤ q^b * (2 * (q-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  by_contra hneg
  have := Nat.mul_le_mul_right (q-1) (le_of_not_gt hneg)
  omega

private theorem supplier {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ sigma 1 n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ p ∣ sigma 1 (q ^ n.factorization q) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn,
    Nat.prod_factorization_eq_prod_primeFactors, hp.prime.dvd_finsetProd_iff] at h
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hb⟩

/-- For odd primes p, even the *first* local test for s=p already fails. -/
private theorem prime_not_dvd_sigma_succ {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬p ∣ sigma 1 (p+1) := by
  intro h
  obtain ⟨q, hq, _, hb⟩ := supplier hp (by omega : p+1 ≠ 0) h
  let e := (p+1).factorization q
  let r := (p+1) / q^e
  have hr : q^e * r = p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hqr : ¬ q ∣ r := Nat.not_dvd_ordCompl hq (by omega : p+1 ≠ 0)
  have hpq : 0 < q^e := pow_pos hq.pos _
  have hT := block_upper hq e
  have hid := block_identity hq e
  have hq2 := hq.two_le
  change p ∣ sigma 1 (q^e) at hb
  have hlow := Nat.le_of_dvd (sigma_pos 1 _ hpq.ne') hb
  have hrp : 0 < r := Nat.pos_of_mul_pos_left (by omega : 0 < q^e * r)
  by_cases hr1 : r = 1
  · rw [hr1, mul_one] at hr
    have htwo : 2 ∣ q^e := by
      rw [hr]
      rcases hp.eq_two_or_odd with he | he
      · omega
      · omega
    have heq : q = 2 := by
      rcases (Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow htwo) with h1 | h2
      · omega
      · exact h2.symm
    have hx : sigma 1 (q^e) = 2*p + 1 := by
      rw [hr, heq] at hid
      rw [hr]
      omega
    rw [hx] at hb
    have h1 := (Nat.dvd_add_iff_right (Nat.dvd_mul_left p 2)).mpr hb
    exact hp.not_dvd_one h1
  · have h2 : 2 * q^e ≤ p + 1 := by
      rw [← hr, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * q^e = p+1 := by omega
    have hr2 : r = 2 := Nat.eq_of_mul_eq_mul_left hpq (hr.trans
      (h3.symm.trans (mul_comm _ _)))
    have hq3 : 3 ≤ q := by
      by_contra hlt
      have : q = 2 := by omega
      exact hqr (by rw [hr2, this])
    have hid' : sigma 1 (q^e) = p := by omega
    rw [hid'] at hid
    have hbalance : (q-2) * (p-1) = 0 := by
      have hh := Nat.sub_add_cancel (by omega : 1 ≤ q)
      have hg := Nat.sub_add_cancel (by omega : 2 ≤ q)
      have hf := Nat.sub_add_cancel (by omega : 1 ≤ p)
      nlinarith [congrArg (fun n : ℕ => n * q) h3]
    exact (Nat.mul_pos (by omega : 0 < q-2) (by omega : 0 < p-1)).ne' hbalance

private theorem prime_sigma_exclusion {d : ℕ} (hd : 1 < d) (hp : (sigma 1 d).Prime) :
    ¬ d * sigma 1 d ∣ sigma 1 (sigma 1 d * sigma 1 (sigma 1 d)) := by
  let p := sigma 1 d
  have hp2 : 2 < p := by
    have := sigma_gt_self hd
    unfold p
    omega
  have hE : sigma 1 p = p+1 := by
    rw [sigma_one_apply, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne, add_comm]
  have hc : Nat.Coprime p (p + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  change ¬ d * p ∣ sigma 1 (p * sigma 1 p)
  rw [hE, isMultiplicative_sigma.map_mul_of_coprime hc, hE]
  intro h
  exact prime_not_dvd_sigma_succ hp hp2 (hc.dvd_of_dvd_mul_left ((Nat.dvd_mul_left p d).trans h))

/-- An overlapping prime power cannot contribute to its own valuation. -/
private theorem missing_self {p b z d s : ℕ} (hp : p.Prime) (hz : Nat.Coprime (p^b) z)
    (h : d*s ∣ sigma 1 (p^b * z)) :
    p ^ ((d*s).factorization p) ∣ sigma 1 z := by
  have hcop := prime_coprime_block hp b
  rw [isMultiplicative_sigma.map_mul_of_coprime hz] at h
  exact (hcop.pow_left _).dvd_of_dvd_mul_left ((Nat.ordProj_dvd _ _).trans h)

/-- A proper divisibility between blocks with the same prime base forces
at least a doubling of the length. -/
private theorem block_gap {q h f : ℕ} (hq : q.Prime) (hlt : h < f)
    (hdv : sigma 1 (q^h) ∣ sigma 1 (q^f)) : 2*h+1 ≤ f := by
  let b := f-(h+1)
  have hb : f+1 = (b+1)+(h+1) := by unfold b; omega
  have hh : sigma 1 (q^f) = sigma 1 (q^b) + q^(b+1)*sigma 1 (q^h) := by
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      sigma_one_apply_prime_pow hq, hb, Finset.sum_range_add, Finset.mul_sum]
    simp only [pow_add]
  rw [hh] at hdv
  have hdiv := (Nat.dvd_add_iff_left (Nat.dvd_mul_left (sigma 1 (q^h)) (q^(b+1)))).mpr hdv
  have hle := Nat.le_of_dvd (sigma_pos 1 _ (pow_ne_zero b hq.ne_zero)) hdiv
  have hlow : q^h ≤ sigma 1 (q^h) := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  have hupper := block_upper hq b
  have hlt' : q^h < q^(b+1) := by
    rw [pow_succ, mul_comm]
    exact lt_of_lt_of_le (lt_of_le_of_lt (hlow.trans hle) hupper) (Nat.mul_le_mul_right _ hq.two_le)
  have := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt'
  omega

/-- If t = sigma(s) is a prime power, an obstruction in just d,s,t. -/
private theorem prime_power_t_bound {d s q f : ℕ} (hd : 1 < d) (hq : q.Prime)
    (he : sigma 1 d = s) (ht : sigma 1 s = q^f)
    (hbad : d*s ∣ sigma 1 (s * sigma 1 s)) :
    d^2*s^2 < 2*(q^f)^3 := by
  have hds := sigma_gt_self hd
  rw [he] at hds
  have hst := sigma_gt_self (show 1 < s by omega)
  rw [ht] at hst
  let h := d.factorization q
  let M := d / q^h
  have hprod : q^h*M = d := Nat.ordProj_mul_ordCompl_eq_self d q
  have hcm : Nat.Coprime q M := Nat.coprime_ordCompl hq (by omega : d ≠ 0)
  have hsmall : h < f := by
    apply (Nat.pow_lt_pow_iff_right hq.one_lt).mp
    have : q^h ≤ d := Nat.le_of_dvd (by omega : 0 < d) (Nat.ordProj_dvd d q)
    omega
  have hqns : Nat.Coprime s (q^f) := by
    -- Every prime of a sigma preimage of a prime power is different from its base.
    by_cases hqs : q ∣ s
    · let a := s.factorization q
      let u := s / q^a
      have ha : 1 ≤ a := (hq.dvd_iff_one_le_factorization (by omega : s ≠ 0)).mp hqs
      have hmult : sigma 1 (q^a) ∣ q^f := by
        rw [← ht]
        calc
          _ ∣ sigma 1 (q^a * u) := by
            have hqu : Nat.Coprime q u := Nat.coprime_ordCompl hq (by omega : s ≠ 0)
            rw [isMultiplicative_sigma.map_mul_of_coprime (hqu.pow_left a)]
            exact Nat.dvd_mul_right _ _
          _ = sigma 1 s := congrArg _ (Nat.ordProj_mul_ordCompl_eq_self s q)
      have hdiv := (prime_coprime_block hq a).symm.pow_right f
      have hcon : sigma 1 (q^a) ∣ 1 := hdiv.dvd_of_dvd_mul_left (by simpa using hmult)
      have hEq := Nat.eq_one_of_dvd_one hcon
      have hqa := pow_pos hq.pos a
      have hg := sigma_gt_self (show 1 < q^a by
        simpa using Nat.pow_lt_pow_right hq.one_lt (show 0 < a from ha))
      omega
    · exact (hq.coprime_iff_not_dvd.mpr hqs).symm.pow_right f
  rw [ht, isMultiplicative_sigma.map_mul_of_coprime hqns, ht] at hbad
  have hleft : sigma 1 (q^h) ∣ s := by
    calc
      _ ∣ sigma 1 (q^h * M) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (hcm.pow_left h)]
        exact Nat.dvd_mul_right _ _
      _ = s := by rw [hprod, he]
  have hms : M*s ∣ sigma 1 (q^f) := by
    apply ((hcm.symm.pow_right f).mul_left hqns).dvd_of_dvd_mul_left
    exact (Nat.mul_dvd_mul_right (show M ∣ d from ⟨q^h, hprod.symm.trans (mul_comm _ _)⟩) s).trans hbad
  have hgap := block_gap hq hsmall (hleft.trans ((Nat.dvd_mul_left s M).trans hms))
  have h1 : 2*(q^h)^2 ≤ q^f := by
    calc
      _ ≤ q*(q^h)^2 := Nat.mul_le_mul_right _ hq.two_le
      _ = q^(2*h+1) := by rw [pow_succ q (2*h), mul_comm 2 h, pow_mul q h 2, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right hq.pos hgap
  have h2 : M*s < 2*q^f :=
    lt_of_le_of_lt (Nat.le_of_dvd (sigma_pos 1 _ (pow_ne_zero f hq.ne_zero)) hms)
      (block_upper hq f)
  have h3 := Nat.pow_lt_pow_left h2 (by decide : (2:ℕ) ≠ 0)
  have h4 : 2*(d^2*s^2) < 2*(2*(q^f)^3) := by
    calc
      _ = 2*(q^h)^2*(M*s)^2 := by rw [← hprod]; ring
      _ ≤ q^f*(M*s)^2 := Nat.mul_le_mul_right _ h1
      _ < q^f*(2*q^f)^2 := Nat.mul_lt_mul_of_pos_left h3 (pow_pos hq.pos f)
      _ = _ := by ring
  omega

/-- Congruence used to enumerate the q-part Q of s. -/
private theorem cofactor_congruence {S P j Q z : ℕ}
    (hs : Q ∣ S*(P+1)) (hb : j*P = 1 + Q*z) :
    Q ∣ S*(j+1) := by
  have h : Q ∣ j*(S*(P+1)) :=
    hs.trans (Nat.dvd_mul_left _ _)
  have hE : j*(S*(P+1)) = Q*(S*z) + S*(j+1) := by
    calc
      _ = S*(j*P) + S*j := by ring
      _ = _ := by rw [hb]; ring
  rw [hE] at h
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right Q _)).mpr h

/-- Cancel P in the equation sigma(st) = k*m*P*s. Here B is the selected
full prime power of st and A is the remaining factor of t. -/
private theorem cofactor_balance {P B A j k m Q v w : ℕ} (hp : 0 < P)
    (hb : sigma 1 B = j*P) (hc : Nat.Coprime B (v*(w*A)))
    (hv : Nat.Coprime v (w*A))
    (h : sigma 1 (B*(v*(w*A))) = k*(m*P)*(Q*(v*w))) :
    j * sigma 1 v * sigma 1 (w*A) = k*m*Q*(v*w) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    isMultiplicative_sigma.map_mul_of_coprime hv, hb] at h
  apply Nat.mul_left_cancel hp
  calc
    _ = j*P*(sigma 1 v * sigma 1 (w*A)) := by ring
    _ = _ := h.trans (by ring)

/-- The part of sigma(v) not removed by c must divide N. -/
private theorem common_bound {H c Z N r : ℕ} (hz : Nat.Coprime Z r)
    (h1 : H ∣ c*Z) (h2 : H ∣ N*r) : H ∣ c*N := by
  have h3 : H ∣ (c*N)*Z := by
    rw [mul_right_comm c N Z]
    exact h1.trans (Nat.dvd_mul_right _ _)
  have h4 : H ∣ (c*N)*r := by
    rw [mul_assoc]
    exact h2.trans (Nat.dvd_mul_left _ _)
  have h := Nat.dvd_gcd h3 h4
  rw [Nat.gcd_mul_left, hz.gcd_eq_one, mul_one] at h
  exact h

/-- The three divisibilities controlling v and w. Z is q^f and N is k*m*Q. -/
private theorem cofactor_constraints {j c v w A Z N : ℕ}
    (hz : Nat.Coprime Z (v*w)) (hvc : Nat.Coprime v c)
    (hdiv : sigma 1 v ∣ c*Z)
    (h : j * sigma 1 v * sigma 1 (w*A) = N*(v*w)) :
    sigma 1 v ∣ c*N ∧ v ∣ j*sigma 1 (w*A) ∧ w ∣ j*c*sigma 1 (w*A) := by
  have hvz := hz.symm.of_dvd_left (Nat.dvd_mul_right v w)
  have hwz := hz.symm.of_dvd_left (Nat.dvd_mul_left w v)
  have hsig : sigma 1 v ∣ N*(v*w) := by
    rw [← h]
    exact (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _)
  refine ⟨common_bound hz hdiv hsig, ?_, ?_⟩
  · have hco : Nat.Coprime v (sigma 1 v) := (hvc.mul_right hvz).of_dvd_right hdiv
    apply hco.dvd_of_dvd_mul_right
    rw [mul_right_comm j, h]
    exact (Nat.dvd_mul_right v w).trans (Nat.dvd_mul_left _ _)
  · apply hwz.dvd_of_dvd_mul_right
    have hw : w ∣ j * sigma 1 v * sigma 1 (w*A) := by
      rw [h]
      exact (Nat.dvd_mul_left w v).trans (Nat.dvd_mul_left _ _)
    apply hw.trans
    rw [mul_right_comm (j*c), mul_assoc j c Z]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left j hdiv) _

private def Residual : Prop :=
  ∀ d : ℕ, 1 < d → Nat.Coprime d (sigma 1 d) → ¬(sigma 1 d).Prime →
    ¬ d * sigma 1 d ∣ sigma 1 (sigma 1 d * sigma 1 (sigma 1 d))

private theorem corrected_iff_residual : Corrected ↔ Residual := by
  rw [corrected_iff]
  constructor
  · exact fun h d hd hc _ => h d hd hc
  · intro h d hd hc
    by_cases hp : (sigma 1 d).Prime
    · exact prime_sigma_exclusion hd hp
    · exact h d hd hc hp

end OMA.S_oeis_a348033_c2

section
-- Length
/-! # A uniform bound for mixed geometric sums.
If sigma(r^b) = c * p^h for primes p,r and c > 1, then b ≤ 2c.
The integer c need not be coprime to p. -/
namespace OMA.S_oeis_a348033_c2
open ArithmeticFunction Finset

namespace Length

private def geom (x n : ℕ) := ∑ i ∈ range n, x^i

private theorem geom_id {x n : ℕ} (hx : 1 < x) : geom x n * (x-1) = x^n-1 := by
  have h := geom_sum_mul_add (x-1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h
  unfold geom
  omega

private theorem geom_ge {x n : ℕ} (hn : 1 ≤ n) : x^(n-1) ≤ geom x n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [geom,sum_range_succ,Nat.succ_sub_one]
  omega

private theorem geom_split {x m a : ℕ} (hx : 1 < x) (hm : 0 < m) :
    geom x (a*m) = geom x m * geom (x^m) a := by
  have hx' : 1 < x^m := by simpa using Nat.pow_lt_pow_right hx hm
  apply Nat.mul_right_cancel (show 0 < x-1 by omega)
  rw [geom_id hx, mul_comm a m, pow_mul, ← geom_id hx', ← geom_id hx]
  ring

private theorem geom_dvd_length {q x n : ℕ} (hq : q.Prime) (hx : 1 < x)
    (h : q ∣ x-1) (hg : q ∣ geom x n) : q ∣ n := by
  have he : ∀ i : ℕ, x^i % q = 1 := by
    intro i
    have hi := (Nat.modEq_of_dvd' (by omega : 1 ≤ x) h).pow i
    rw [one_pow] at hi
    exact Eq.trans hi.symm (Nat.mod_eq_of_lt hq.one_lt)
  have hm := Nat.mod_eq_zero_of_dvd hg
  unfold geom at hm
  rw [sum_nat_mod] at hm
  simp_rw [he] at hm
  exact Nat.dvd_of_mod_eq_zero (by simpa using hm)

private theorem prime_length {r n c : ℕ} (hr : r.Prime) (hn : n.Prime) (hc : 1 < c)
    (hd : c ∣ geom r n) : n ≤ c := by
  let q := c.minFac
  have hq : q.Prime := Nat.minFac_prime hc.ne'
  have hqc : q ∣ c := Nat.minFac_dvd _
  have h1 := hqc.trans hd
  have h2 : q ∣ r^n - 1 := by
    rw [← geom_id hr.one_lt]
    exact h1.trans (Nat.dvd_mul_right _ _)
  have hqr : ¬q ∣ r := by
    intro hh
    have hdv := hh.trans (dvd_pow_self r hn.ne_zero)
    exact hq.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hr.pos) hdv).mp h2)
  have hf := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hq (hq.coprime_iff_not_dvd.mpr hqr).symm)
  have hg := Nat.dvd_gcd h2 hf
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hqc' := Nat.le_of_dvd (by omega : 0 < c) hqc
  rcases (Nat.dvd_prime hn).mp (Nat.gcd_dvd_left n (q-1)) with hg1|hgn
  · rw [hg1, pow_one] at hg
    have he := ((Nat.dvd_prime hn).mp (geom_dvd_length hq hr.one_lt hg h1)).resolve_left hq.ne_one
    omega
  · have hq2 := hq.two_le
    have hdv := Nat.gcd_dvd_right n (q-1)
    rw [hgn] at hdv
    have := Nat.le_of_dvd (by omega : 0 < q-1) hdv
    omega

private theorem common_val {p r m : ℕ} (hp : p.Prime) (hr : r.Prime) (hm : 0 < m)
    (ha : p ∣ geom r m) : padicValNat p (geom (r^m) p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : 1 < r^m := by simpa using Nat.pow_lt_pow_right hr.one_lt hm
  have hd : p ∣ r^m-1 := by
    rw [← geom_id hr.one_lt]
    exact ha.trans (Nat.dvd_mul_right _ _)
  rcases hp.eq_two_or_odd with h2|ho
  · subst p
    have hr2 : r ≠ 2 := by
      intro he
      subst r
      have hn : 2 ∣ 2^m := dvd_pow_self 2 hm.ne'
      omega
    have hrO := hr.eq_two_or_odd.resolve_left hr2
    have h4 : 4 ∣ r^m-1 := by
      rw [← geom_id hr.one_lt]
      exact Nat.mul_dvd_mul ha (by omega : 2 ∣ r-1)
    have hg : geom (r^m) 2 = r^m+1 := by simp [geom, Finset.sum_range_succ,add_comm]
    rw [hg]
    have hne : r^m+1 ≠ 0 := by omega
    have h1 := (padicValNat_dvd_iff_le (p:=2) (n:=1) hne).mp (by omega)
    have h2 := mt (padicValNat_dvd_iff_le (p:=2) (n:=2) hne).mpr (by norm_num; omega)
    omega
  · have hnd : ¬p ∣ r^m := by
      intro h
      exact hp.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) h).mp hd)
    have hs := padicValNat.pow_sub_pow (n:=p) (Nat.odd_iff.mpr ho) hx hd hnd hp.ne_zero
    have hg := (pow_pos (pow_pos hr.pos m) (p-1)).trans_le (geom_ge hp.pos)
    rw [one_pow, ← geom_id hx, padicValNat.mul hg.ne' (by omega), padicValNat.self hp.one_lt] at hs
    omega

private theorem remove_power {x p c h : ℕ} (hp : p.Prime)
    (hx : x ∣ c*p^h) (hn : ¬p ∣ x) : x ∣ c :=
  ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right h).dvd_of_dvd_mul_right hx

private theorem remove_one {x p c h : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hd : x ∣ c*p^h) (hd' : p ∣ x) (hv : padicValNat p x = 1) : x ∣ p*c := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := hd'
  have h0 : ¬p ∣ z := by
    intro hh
    have h2 : p^2 ∣ x := by rw [hz,pow_two]; exact Nat.mul_dvd_mul_left _ hh
    have := (padicValNat_dvd_iff_le hx.ne').mp h2
    omega
  have h1 := remove_power hp ((show z ∣ x by rw [hz]; exact Nat.dvd_mul_left _ _).trans hd) h0
  rw [hz]
  exact Nat.mul_dvd_mul_left _ h1

private theorem exponential {r m a : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) (ha : 2 ≤ a) :
    a*r^(m-1) ≤ geom (r^m) a := by
  have h0 := Nat.lt_pow_self (n:=a-1) (show 1 < r from hr)
  have h1 : a ≤ r^(a-1) := by omega
  have h2 : a-1+(m-1) ≤ m*(a-1) := by
    have h3 : 1 ≤ a-1 := by omega
    have h4 : m-1+1 = m := by omega
    nlinarith only [Nat.mul_le_mul_left (m-1) h3,
      congrArg (fun x : ℕ => x * (a-1)) h4]
  calc
    _ ≤ r^(a-1)*r^(m-1) := Nat.mul_le_mul_right _ h1
    _ = r^(a-1+(m-1)) := (pow_add _ _ _).symm
    _ ≤ r^(m*(a-1)) := Nat.pow_le_pow_right (by omega) h2
    _ = (r^m)^(a-1) := pow_mul _ _ _
    _ ≤ _ := geom_ge (by omega)

private theorem composite_bound {p r m a c h : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hm : 2 ≤ m) (ha : a.Prime) (hc : 1 < c) (hs : geom r (a*m) = c*p^h) :
    r^(m-1) ≤ c := by
  have hx : 1 < r^m := by simpa using Nat.pow_lt_pow_right hr.one_lt (show 0 < m by omega)
  have hcl : 0 < c := by omega
  rw [geom_split hr.one_lt (by omega)] at hs
  have hdA : geom r m ∣ c*p^h := by rw [← hs]; exact Nat.dvd_mul_right _ _
  have hdB : geom (r^m) a ∣ c*p^h := by rw [← hs]; exact Nat.dvd_mul_left _ _
  have hB := exponential hr.two_le hm ha.two_le
  by_cases hA : p ∣ geom r m
  · by_cases hb : p ∣ geom (r^m) a
    · have hd : p ∣ r^m-1 := by
        rw [← geom_id hr.one_lt]
        exact hA.trans (Nat.dvd_mul_right _ _)
      have he := ((Nat.dvd_prime ha).mp (geom_dvd_length hp hx hd hb)).resolve_left hp.ne_one
      subst a
      have hv := common_val hp hr (by omega : 0 < m) hA
      have h0 := (Nat.mul_pos hp.pos (pow_pos hr.pos (m-1))).trans_le hB
      have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos hcl) (remove_one hp h0 hdB hb hv)
      exact Nat.le_of_mul_le_mul_left (hB.trans hle) hp.pos
    · have hle := Nat.le_of_dvd hcl (remove_power hp hdB hb)
      have := Nat.mul_le_mul_right (r^(m-1)) ha.pos
      omega
  · exact (geom_ge (by omega)).trans (Nat.le_of_dvd hcl (remove_power hp hdA hA))

private theorem square_bound {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) :
    m^2 ≤ 2*r^(m-1)+1 := by
  have h : m^2 ≤ 2*2^(m-1)+1 := by
    by_cases hm2 : m=2
    · subst m; decide
    have hm3 : 3 ≤ m := by omega
    clear hm hm2
    induction m, hm3 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [show m.succ-1 = m-1+1 by omega,pow_succ 2 (m-1)]
      nlinarith
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)) _)

end Length

/-- Uniform linear bound on the exponent of a mixed block.
The residual factor c may itself contain p. -/
private theorem mixed_length {p r b c h : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hb : 0 < b) (hs : sigma 1 (r^b) = c*p^h) (hc : 1 < c) : b ≤ 2*c := by
  rw [sigma_one_apply_prime_pow hr] at hs
  change Length.geom r (b+1) = c*p^h at hs
  by_cases hn : (b+1).Prime
  · have hd : c ∣ Length.geom r (b+1) := by rw [hs]; exact Nat.dvd_mul_right _ _
    have := Length.prime_length hr hn hc hd
    omega
  let a := (b+1).minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hsq : a^2 ≤ b+1 := Nat.minFac_sq_le_self (by omega) hn
  obtain ⟨m,hm⟩ := (show a ∣ b+1 from Nat.minFac_dvd _)
  have ham : a ≤ m := Nat.le_of_mul_le_mul_left (by rw [← pow_two, ←hm]; exact hsq) ha.pos
  have hm2 := ha.two_le.trans ham
  rw [hm] at hs
  have h1 := Length.composite_bound hp hr hm2 ha hc hs
  have h2 := Length.square_bound hr.two_le hm2
  have h3 := Nat.mul_le_mul_right m ham
  rw [← pow_two] at h3
  omega

end OMA.S_oeis_a348033_c2
end

section
-- Feedback
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2

private theorem isolate {M P e d : ℕ} (hp : P.Prime) (hm : M ≠ 0) (hpm : ¬P ∣ M)
    (h : d * (M * P^e) ∣ sigma 1 ((M * P^e) * sigma 1 (M * P^e))) :
    let F := M * sigma 1 M
    let a := F.factorization P
    let B := F / P^a
    ∃ J : ℕ, sigma 1 (B * sigma 1 (P^e)) = P^e * J ∧
      M*d ∣ sigma 1 (P^(e+a))*J := by
  intro F a B
  have hF : F ≠ 0 := mul_ne_zero hm (sigma_pos _ _ hm).ne'
  have hB : P.Coprime B := Nat.coprime_ordCompl hp hF
  have hFB : P^a * B = F := Nat.ordProj_mul_ordCompl_eq_self F P
  have hcop := (hB.mul_right (prime_coprime_block hp e)).pow_left (e+a)
  have h1 : M * P^e * sigma 1 (M * P^e) =
      P^(e+a) * (B * sigma 1 (P^e)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right e), pow_add]
    calc
      _ = P^e * F * sigma 1 (P^e) := by unfold F; ring
      _ = _ := by rw [← hFB]; ring
  rw [h1, isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have h2 : P^e ∣ d * (M * P^e) :=
    (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_left _ _)
  obtain ⟨J,hJ⟩ := ((prime_coprime_block hp (e+a)).pow_left e).dvd_of_dvd_mul_left (h2.trans h)
  refine ⟨J,hJ,?_⟩
  rw [hJ] at h
  apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp
  convert h using 1 <;> ring

private theorem sum_mod_base {r b : ℕ} (hr : r.Prime) :
    1 ≡ sigma 1 (r^b) [MOD r] := by
  have hpos := sigma_pos 1 _ (pow_ne_zero b hr.ne_zero)
  apply (Nat.modEq_iff_dvd' hpos).2
  have h := block_identity hr b
  have hi : sigma 1 (r^b) * (r-1) + sigma 1 (r^b) = sigma 1 (r^b) * r := by
    rw [← Nat.mul_succ, show (r-1).succ = r by have := hr.pos; omega]
  have he : sigma 1 (r^b) - 1 = sigma 1 (r^b)*r - r^b*r := by omega
  rw [he]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)

private theorem eliminate {r P c N h b : ℕ} (hr : r.Prime) (hp : P.Prime) (hc : 0 < c)
    (h1 : sigma 1 (r^b) = c*P^h) (h2 : r ∣ P^N - 1) : r ∣ c^N - 1 := by
  have h3 := sum_mod_base (b:=b) hr
  rw [h1] at h3
  have h4 := h3.pow N
  rw [one_pow, mul_pow, ← pow_mul, mul_comm h N, pow_mul] at h4
  have h5 := ((Nat.modEq_iff_dvd' (pow_pos hp.pos N)).mpr h2).pow h
  rw [show Nat.succ 0 = 1 by rfl, one_pow] at h5
  have h6 := (Nat.ModEq.refl (n:=r) (c^N)).mul h5
  rw [mul_one] at h6
  exact (Nat.modEq_iff_dvd' (pow_pos hc N)).mp (h4.trans h6.symm)

private theorem block_alternative {r P c n h b d M J : ℕ} (hr : r.Prime) (hp : P.Prime)
    (hc : 0 < c) (hb : r^b ∣ d) (h1 : sigma 1 (r^b) = c*P^h)
    (h2 : M*d ∣ sigma 1 (P^n)*J) : r^b ∣ J ∨ r ∣ c^(n+1)-1 := by
  by_cases hh : r ∣ sigma 1 (P^n)
  · right
    apply eliminate (h:=h) hr hp hc h1
    rw [pow_succ, ← block_identity hp n, Nat.add_sub_cancel]
    exact hh.trans (Nat.dvd_mul_right _ _)
  · left
    exact ((hr.coprime_iff_not_dvd.mpr hh).pow_left b).dvd_of_dvd_mul_left
      (hb.trans ((Nat.dvd_mul_left d M).trans h2))

end A019278
end

section
-- Transfer
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Two
/-- If the second iterate is a multiple of s, cancel s from the A348033 test. -/
private theorem transfer {d s t k : ℕ} (hs : 0 < s)
    (h : d*s ∣ t * (k*s)) : d ∣ k*t := by
  apply (Nat.mul_dvd_mul_iff_left hs).mp
  convert h using 1 <;> ring

private theorem exceptional_exclude {d e : ℕ} (hd : 1 < d) (hs : sigma 1 d = 2^e)
    (ho : Odd d) (he : e=3 ∨ e=9) (h : d ∣ 3*(2^(e+1)-1)) : False := by
  have hlt := sigma_gt_self hd
  rw [hs] at hlt
  have hv : 2^e ≤ V d := lower_power ho (by rw [hs])
  have hu := upper ho
  obtain ⟨k,hk⟩ := h
  rw [pow_succ] at hk
  have hk7 : 7 ≤ k := by
    by_contra h
    have := Nat.mul_le_mul_left d (show k ≤ 6 by omega)
    omega
  have hk9 : k ≤ 9 := by
    by_contra h
    have := Nat.mul_le_mul_left d (show 10 ≤ k by omega)
    omega
  have hk' : k=7 ∨ k=8 ∨ k=9 := by omega
  have hcases : (d=5 ∧ e=3) ∨ (d=341 ∧ e=9) := by
    rcases hk' with rfl|rfl|rfl <;> rcases he with rfl|rfl <;> norm_num at hk ⊢ <;> omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [sp (by decide : Nat.Prime 5)] at hs
    norm_num at hs
  · rw [sigma341] at hs
    norm_num at hs

private theorem two_exclude {d e : ℕ} (hd : 1 < d) (hs : sigma 1 d = 2^e)
    (hc : Nat.Coprime d (2^e)) (he : 1 ≤ e)
    (h : d * 2^e ∣ sigma 1 (2^e * sigma 1 (2^e))) : False := by
  have hc2 : Nat.Coprime d 2 := Nat.Coprime.of_dvd_right (dvd_pow_self 2 (by omega)) hc
  have ht := (prime_coprime_block Nat.prime_two e).pow_left e
  rw [isMultiplicative_sigma.map_mul_of_coprime ht] at h
  have hx := ht.dvd_of_dvd_mul_left ((Nat.dvd_mul_left (2^e) d).trans h)
  rcases necessary he hx with hp|he'
  · rw [mersenne_sigma hp] at h
    have hdt := hc2.dvd_of_dvd_mul_left (transfer (Nat.two_pow_pos e) h)
    rw [two_sigma] at hdt
    have hEq := ((Nat.dvd_prime hp).mp hdt).resolve_left hd.ne'
    have hlt := sigma_gt_self hd
    rw [hs] at hlt
    rw [pow_succ] at hEq
    omega
  · rw [exceptional_sigma he'] at h
    have hdt := transfer (Nat.two_pow_pos e) h
    rw [two_sigma] at hdt
    exact exceptional_exclude hd hs (Nat.coprime_two_right.mp hc2) he' hdt

end A019278
end

section
-- TwoImage
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Two
private theorem two_image_exclude {d s f : ℕ} (hd : 1 < d) (hs : sigma 1 d = s)
    (ht : sigma 1 s = 2^f) (hc : Nat.Coprime d s)
    (h : d*s ∣ sigma 1 (s * sigma 1 s)) : False := by
  have hds := sigma_gt_self hd
  rw [hs] at hds
  have hst := sigma_gt_self (show 1 < s by omega)
  rw [ht] at hst
  have hcs := image_coprime_base Nat.prime_two (by omega : 0 < s) ht
  have ho := Nat.coprime_two_right.mp hcs
  have ht' : 3*2^f ≤ 5*s := (Nat.mul_le_mul_left 3 (lower_power ho (by rw [ht]))).trans (upper ho)
  let a := d.factorization 2
  let M := d / 2^a
  have he : 2^a*M = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hcm : Nat.Coprime 2 M := Nat.coprime_ordCompl Nat.prime_two (by omega : d ≠ 0)
  have hom := Nat.coprime_two_left.mp hcm
  have hM : M ∣ d := Nat.ordCompl_dvd d 2
  rw [ht, isMultiplicative_sigma.map_mul_of_coprime (hcs.pow_right f), ht] at h
  have hMd := (hcm.symm.pow_right f).dvd_of_dvd_mul_left
    ((hM.trans (Nat.dvd_mul_right _ s)).trans h)
  have hsd := (hcs.pow_right f).dvd_of_dvd_mul_left ((Nat.dvd_mul_left s d).trans h)
  have hdvd := (Nat.Coprime.of_dvd_left hM hc).mul_dvd_of_dvd_of_dvd hMd hsd
  rw [two_sigma, pow_succ] at hdvd
  have hle := Nat.le_of_dvd (by omega : 0 < 2^f*2-1) hdvd
  have hm : M < 4 := by
    by_contra h
    have := Nat.mul_le_mul_right s (show 4 ≤ M by omega)
    omega
  have hs' : s = sigma 1 (2^a) * sigma 1 M := by
    rw [← hs, ← isMultiplicative_sigma.map_mul_of_coprime (hcm.pow_left a), he]
  have hm1 : M = 1 := by
    have h0 := hom.pos
    rw [Nat.odd_iff] at hom
    by_contra h'
    have hm3 : M=3 := by omega
    rw [hm3, sp Nat.prime_three] at hs'
    rw [Nat.odd_iff] at ho
    omega
  rw [hm1, mul_one] at he
  rw [hm1, one_mul] at hdvd
  rw [← he, two_sigma] at hs
  have hf : f = a+1 := by
    have h1 : a+1 ≤ f := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have h2 : f < a+1+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [pow_succ]; omega)
    omega
  rw [← pow_succ, ← hs, hf] at hdvd
  have hl := mer_dvd_iff hdvd
  have h1 : a+1 ∣ 1 := by simpa using Nat.dvd_sub hl (dvd_refl (a+1))
  have h0 := Nat.eq_one_of_dvd_one h1
  rw [show a=0 by omega,pow_zero] at he
  omega

end A019278
end

section
-- Exclusion and collision
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Two
private theorem exclude_power_sum {d s : ℕ} (hd : 1 < d) (hs : sigma 1 d = s)
    (hc : Nat.Coprime d s) (hpw : IsPrimePow s) :
    ¬ d*s ∣ sigma 1 (s * sigma 1 s) := by
  intro h
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hpw
  have ht := (prime_coprime_block hp e).pow_left e
  have h' := (Nat.dvd_mul_left (p^e) d).trans h
  rw [isMultiplicative_sigma.map_mul_of_coprime ht] at h'
  have heq := ((prime_power_iff hp he).mp (ht.dvd_of_dvd_mul_left h')).1
  subst p
  exact two_exclude hd hs hc he h

private theorem reduced : Corrected ↔
    ∀ d : ℕ, 1 < d → Nat.Coprime d (sigma 1 d) → ¬ IsPrimePow (sigma 1 d) →
      ¬ d * sigma 1 d ∣ sigma 1 (sigma 1 d * sigma 1 (sigma 1 d)) := by
  rw [corrected_iff]
  constructor
  · exact fun h d hd hc _ => h d hd hc
  · intro h d hd hc
    by_cases h' : IsPrimePow (sigma 1 d)
    · exact exclude_power_sum hd rfl hc h'
    · exact h d hd hc h'

private theorem collision {P B e : ℕ} (hp : P.Prime) (ho : Odd P) (he : 0 < e)
    (h : P^e ∣ sigma 1 (B * sigma 1 (P^e))) :
    P ∣ sigma 1 B ∨ ∃ q : ℕ, q.Prime ∧ q ∣ B ∧ q ∣ sigma 1 (P^e) := by
  by_cases hcop : B.Coprime (sigma 1 (P^e))
  · left
    by_contra hn
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at h
    exact odd_prime_power_exclusion hp ho he
      (((hp.coprime_iff_not_dvd.mpr hn).pow_left e).dvd_of_dvd_mul_left h)
  · exact Or.inr (Nat.Prime.not_coprime_iff_dvd.mp hcop)

end A019278
end

section
-- Reduction
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2

private theorem exclude_power_image {d s : ℕ} (hd : 1 < d) (hs : sigma 1 d = s)
    (hc : Nat.Coprime d s) (hpw : IsPrimePow (sigma 1 s)) :
    ¬ d*s ∣ sigma 1 (s * sigma 1 s) := by
  intro h
  obtain ⟨P,f,hp,_,ht⟩ := (isPrimePow_nat_iff _).mp hpw
  rcases hp.eq_two_or_odd with h2 | ho
  · subst P
    exact two_image_exclude hd hs ht.symm hc h
  have hgt := sigma_gt_self hd
  rw [hs] at hgt
  have hco := (image_coprime_base hp (by omega : 0 < s) ht.symm).pow_right f
  have hh := (Nat.dvd_mul_left s d).trans h
  rw [← ht, isMultiplicative_sigma.map_mul_of_coprime hco, ← ht] at hh
  obtain ⟨b,hb⟩ := odd_image hp (Nat.odd_iff.mpr ho) (by omega) ht.symm
    (hco.dvd_of_dvd_mul_left hh)
  have hb0 : 0 < b := by by_contra! h0; rw [show b=0 by omega,pow_zero] at hb; omega
  exact exclude_power_sum hd hs hc
    ((isPrimePow_nat_iff _).mpr ⟨2,b,Nat.prime_two,hb0,hb.symm⟩) h

private theorem corrected_iff_two_nonpowers : Corrected ↔
    ∀ d : ℕ, 1 < d → Nat.Coprime d (sigma 1 d) → ¬ IsPrimePow (sigma 1 d) →
      ¬ IsPrimePow (sigma 1 (sigma 1 d)) →
      ¬ d * sigma 1 d ∣ sigma 1 (sigma 1 d * sigma 1 (sigma 1 d)) := by
  rw [reduced]
  constructor
  · exact fun h d hd hc hu _ => h d hd hc hu
  · intro h d hd hc hu
    by_cases h' : IsPrimePow (sigma 1 (sigma 1 d))
    · exact exclude_power_image hd rfl hc h'
    · exact h d hd hc hu h'

private theorem cycle_condition {P M e d : ℕ} (hp : P.Prime) (ho : Odd P) (he : 0 < e)
    (hm : M ≠ 0) (hpm : ¬P ∣ M)
    (h : d * (M * P^e) ∣ sigma 1 ((M * P^e) * sigma 1 (M * P^e))) :
    let F := M * sigma 1 M
    let B := F / P^F.factorization P
    ∃ q : ℕ, q.Prime ∧ q ∣ B ∧
      (P ∣ sigma 1 (q^B.factorization q) ∨ q ∣ sigma 1 (P^e)) := by
  intro F B
  obtain ⟨J,hJ,_⟩ := isolate hp hm hpm h
  have hF : F ≠ 0 := mul_ne_zero hm (sigma_pos _ _ hm).ne'
  have hb : B ≠ 0 := by
    have hx : P^F.factorization P * B = F := Nat.ordProj_mul_ordCompl_eq_self F P
    intro hz
    rw [hz,mul_zero] at hx
    exact hF hx.symm
  rcases collision (B:=B) hp ho he ⟨J,hJ⟩ with h1|⟨q,hq,hbq,hqt⟩
  · obtain ⟨q,hq,hbq,hqt⟩ := supplier hp hb h1
    exact ⟨q,hq,hbq,Or.inl hqt⟩
  · exact ⟨q,hq,hbq,Or.inr hqt⟩
end A019278
end

section
-- Active
/-! An odd prime in s must receive a contribution from outside its own divisor sum. -/
namespace A019278
open ArithmeticFunction OMA.S_oeis_a348033_c2 Finset

private theorem local_sum {P n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hs : n.primeFactors ⊆ S) :
    (sigma 1 n).factorization P =
      ∑ q ∈ S, (sigma 1 (q ^ n.factorization q)).factorization P := by
  have hh : ∀ q ∈ n.primeFactors, sigma 1 (q ^ n.factorization q) ≠ 0 := by
    intro q hq
    exact (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn,
      Nat.prod_factorization_eq_prod_primeFactors,Nat.factorization_prod_apply hh]
  refine sum_subset hs ?_
  intro q _ hnq
  have hzero : n.factorization q = 0 := by
    by_contra hq
    exact hnq (Nat.mem_primeFactors.mpr ⟨of_not_not (fun h => hq (Nat.factorization_eq_zero_of_not_prime _ h)),Nat.dvd_of_factorization_pos hq,hn⟩)
  simp [hzero]

private theorem active_or_self {P e B T : ℕ} (hp : P.Prime) (hb : B ≠ 0) (ht : T ≠ 0)
    (h : P^e ∣ sigma 1 (B*T)) :
    (∃ q : ℕ, q.Prime ∧ q ∣ B ∧ P ∣ sigma 1 (q ^ (B*T).factorization q)) ∨
      P^e ∣ sigma 1 T := by
  by_cases hx : ∃ q : ℕ, q.Prime ∧ q ∣ B ∧ P ∣ sigma 1 (q ^ (B*T).factorization q)
  · exact Or.inl hx
  right
  have hn := mul_ne_zero hb ht
  have hS : T.primeFactors ⊆ (B*T).primeFactors := by
    intro q hq
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨h1,h2.trans (Nat.dvd_mul_left _ _),hn⟩
  have hle : (sigma 1 (B*T)).factorization P ≤ (sigma 1 T).factorization P := by
    rw [local_sum hn _ (Finset.Subset.refl _),local_sum ht _ hS]
    apply sum_le_sum
    intro q hq
    by_cases hd : q ∣ B
    · have hz : ¬ P ∣ sigma 1 (q ^ (B*T).factorization q) :=
        fun hh => hx ⟨q,Nat.prime_of_mem_primeFactors hq,hd,hh⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hz]
      exact Nat.zero_le _
    · rw [Nat.factorization_mul hb ht,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,zero_add]
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp] at hle
  let : Fact P.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le (sigma_pos _ _ ht).ne').mpr
    (((padicValNat_dvd_iff_le (sigma_pos _ _ hn).ne').mp h).trans hle)

private theorem actual_supplier {P M e d : ℕ} (hp : P.Prime) (ho : Odd P) (he : 0 < e)
    (hm : M ≠ 0) (hpm : ¬P ∣ M)
    (h : d * (M * P^e) ∣ sigma 1 ((M * P^e) * sigma 1 (M * P^e))) :
    let F := M * sigma 1 M
    let B := F / P^F.factorization P
    let T := sigma 1 (P^e)
    ∃ q : ℕ, q.Prime ∧ q ∣ B ∧ P ∣ sigma 1 (q ^ (B*T).factorization q) := by
  intro F B T
  obtain ⟨J,hJ,_⟩ := isolate hp hm hpm h
  have hF : F ≠ 0 := mul_ne_zero hm (sigma_pos _ _ hm).ne'
  have hb : B ≠ 0 := by
    have hx : P^F.factorization P * B = F := Nat.ordProj_mul_ordCompl_eq_self F P
    intro hz
    rw [hz,mul_zero] at hx
    exact hF hx.symm
  have ht : T ≠ 0 := (sigma_pos 1 _ (pow_ne_zero e hp.ne_zero)).ne'
  exact (active_or_self (e:=e) hp hb ht ⟨J,hJ⟩).resolve_right
    (odd_prime_power_exclusion hp ho he)

end A019278
end

/-! # Restriction to a set with no incoming edges -/
namespace A019278
open ArithmeticFunction

/-- The exterior factor may be dropped if none of its prime bases contributes
to the required valuations in the full product, even in case of overlap. -/
private theorem descent {X B T : ℕ} (hx : X ≠ 0) (hb : B ≠ 0) (ht : T ≠ 0)
    (h : X ∣ sigma 1 (B*T))
    (closed : ∀ p q : ℕ, p.Prime → p ∣ X → q.Prime → q ∣ B →
      ¬ p ∣ sigma 1 (q ^ (B*T).factorization q)) : X ∣ sigma 1 T := by
  rw [← Nat.factorization_prime_le_iff_dvd hx (sigma_pos 1 _ ht).ne']
  intro p hp
  by_cases hd : p ∣ X
  · have ha := (Nat.ordProj_dvd X p).trans h
    have hdv := (active_or_self hp hb ht ha).resolve_left (by
      rintro ⟨q,hq,hqB,hpq⟩
      exact closed p q hp hd hq hqB hpq)
    let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def (sigma 1 T) hp]
    exact (padicValNat_dvd_iff_le (sigma_pos _ _ ht).ne').mp hdv
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

private theorem closed_subset {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : Nat.Coprime x y)
    (h : x*y ∣ sigma 1 (x*y*sigma 1 (x*y)))
    (closed : ∀ p q : ℕ, p.Prime → p ∣ x → q.Prime → q ∣ y*sigma 1 y →
      ¬ p ∣ sigma 1 (q ^ (x*y*sigma 1 (x*y)).factorization q)) :
    x ∣ sigma 1 (x*sigma 1 x) := by
  have hxy : x*y*sigma 1 (x*y) = (y*sigma 1 y)*(x*sigma 1 x) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    ring
  rw [hxy] at h closed
  exact descent hx (mul_ne_zero hy (sigma_pos 1 _ hy).ne')
    (mul_ne_zero hx (sigma_pos 1 _ hx).ne') ((Nat.dvd_mul_right x y).trans h) closed

end A019278


/-! An explicit subpower upper bound for the sum of divisors. -/
namespace A348033Global
open ArithmeticFunction OMA.S_oeis_a348033_c2
private def wt (q K n : ℕ) := if q ∣ n then K else 1
private def cost (n : ℕ) := wt 2 240 n * wt 3 11 n * wt 5 2 n

private theorem wt_mul {q K a b : ℕ} (hp : q.Prime) (hc : Nat.Coprime a b) :
    wt q K (a*b) = wt q K a * wt q K b := by
  unfold wt
  by_cases ha : q ∣ a
  · have hb : ¬ q ∣ b := fun h => hp.not_dvd_one (hc ▸ Nat.dvd_gcd ha h : q ∣ 1)
    simp [hp.dvd_mul, ha, hb]
  · simp [hp.dvd_mul, ha]

private theorem cost_mul {a b : ℕ} (hc : Nat.Coprime a b) :
    cost (a*b) = cost a * cost b := by
  unfold cost
  rw [wt_mul Nat.prime_two hc, wt_mul Nat.prime_three hc, wt_mul (by decide : Nat.Prime 5) hc]
  ring

private theorem scalar {n A B K : ℕ} (hB : 0 < B) (h : B * sigma 1 n ≤ A * n)
    (hc : A^12 ≤ B^12 * K * n) : sigma 1 n ^12 ≤ K * n^13 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hB 12)
  calc
    B^12 * sigma 1 n ^12 = (B * sigma 1 n)^12 := (mul_pow ..).symm
    _ ≤ (A * n)^12 := Nat.pow_le_pow_left h _
    _ = A^12 * n^12 := mul_pow .. 
    _ ≤ (B^12 * K * n) * n^12 := Nat.mul_le_mul_right _ hc
    _ = B^12 * (K * n^13) := by ring

private theorem ratio {p c : ℕ} (hp : p.Prime) (hpc : c+1 ≤ p) (e : ℕ) :
    c * sigma 1 (p^e) ≤ (c+1) * p^e := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hp.one_lt)
  calc
    _ = c * (sigma 1 (p^e) * (p-1)) := mul_assoc .. 
    _ ≤ c * (p^e * p) := Nat.mul_le_mul_left _ (by have := block_identity hp e; omega)
    _ = (c * p) * p^e := by ring
    _ ≤ ((c+1) * (p-1)) * p^e := by
      apply Nat.mul_le_mul_right
      rw [Nat.mul_sub_left_distrib]
      have : c * p + (c+1)*1 ≤ (c+1)*p := by simp only [add_mul, one_mul, mul_one]; omega
      omega
    _ = _ := by ring

private theorem wt_le {q K n : ℕ} (h : 1 ≤ K) : 1 ≤ wt q K n ∧ wt q K n ≤ K := by
  unfold wt
  split <;> omega

private theorem cost_lb (n : ℕ) :
    1 ≤ cost n ∧ (2 ∣ n → 240 ≤ cost n) ∧ (3 ∣ n → 11 ≤ cost n) ∧ (5 ∣ n → 2 ≤ cost n) := by
  have h2 := (wt_le (q:=2) (n:=n) (K:=240) (by decide)).1
  have h3 := (wt_le (q:=3) (n:=n) (K:=11) (by decide)).1
  have h5 := (wt_le (q:=5) (n:=n) (K:=2) (by decide)).1
  unfold cost
  refine ⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_, ?_⟩
  · intro h
    rw [show wt 2 240 n = 240 by simp [wt, h]]
    exact le_trans (by decide : 240 ≤ 240*1*1) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h5)
  · intro h
    rw [show wt 3 11 n = 11 by simp [wt, h]]
    exact le_trans (by decide : 11 ≤ 1*11*1) (Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h5)
  · intro h
    rw [show wt 5 2 n = 2 by simp [wt, h]]
    exact le_trans (by decide : 2 ≤ 1*1*2) (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3))

private theorem local_bound {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sigma 1 (p^e) ^12 ≤ cost (p^e) * (p^e)^13 := by
  have hl := cost_lb (p^e)
  have hd : p ∣ p^e := dvd_pow_self _ he.ne'
  by_cases h2 : p = 2
  · subst p
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hl.2.1 hd))
    by_cases hb : 5 ≤ e
    · apply scalar (B:=1) (A:=2) (by decide) (ratio hp (by decide) e)
      have : 2^5 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) hb
      omega
    · have : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> rw [A019278.Two.two_sigma] <;> decide
  by_cases h3 : p = 3
  · subst p
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hl.2.2.1 hd))
    by_cases hb : 3 ≤ e
    · apply scalar (B:=2) (A:=3) (by decide) (ratio hp (by decide) e)
      have : 3^3 ≤ (3:ℕ)^e := Nat.pow_le_pow_right (by decide) hb
      omega
    · have : e = 1 ∨ e = 2 := by omega
      rcases this with rfl|rfl <;> rw [sigma_one_apply_prime_pow hp] <;> decide
  by_cases h5 : p = 5
  · subst p
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hl.2.2.2 hd))
    by_cases hb : 2 ≤ e
    · apply scalar (B:=4) (A:=5) (by decide) (ratio hp (by decide) e)
      have : 5^2 ≤ (5:ℕ)^e := Nat.pow_le_pow_right (by decide) hb
      omega
    · have : e = 1 := by omega
      subst e
      rw [sigma_one_apply_prime_pow hp]
      decide
  have hp7 : 7 ≤ p := by
    have h4 : p ≠ 4 := by rintro rfl; contradiction
    have h6 : p ≠ 6 := by rintro rfl; contradiction
    have := hp.two_le
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ hl.1)
  apply scalar (B:=6) (A:=7) (by decide) (ratio hp hp7 e)
  have := Nat.le_of_dvd (pow_pos hp.pos e) hd
  omega

private theorem combined (n : ℕ) : sigma 1 n ^12 ≤ cost n * n^13 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he => exact local_bound hp he
  | zero => simp
  | one => simp [cost, wt]
  | coprime a b _ _ hc ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, mul_pow, cost_mul hc, mul_pow]
    exact (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))

private theorem sigma_twelfth (n : ℕ) : sigma 1 n ^ 12 ≤ 5280 * n ^ 13 := by
  refine (combined n).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.mul_le_mul (Nat.mul_le_mul (wt_le (by decide : 1 ≤ 240)).2
    (wt_le (by decide : 1 ≤ 11)).2) (wt_le (by decide : 1 ≤ 2)).2

end A348033Global


/-! Exclude witnesses d = p^a with gcd(σ(d), σ(σ(d))) = 1. -/
namespace A348033Global
open ArithmeticFunction OMA.S_oeis_a348033_c2 A019278

private theorem small_multiplier {z r : ℕ} (hz : 0 < z) (hm : sigma 1 z = r * z) (h : z < r ^ 6) :
    r^2 < 18 := by
  have hu := sigma_twelfth z
  rw [hm, mul_pow, show z^13 = z * z^12 from pow_succ' _ _, ← mul_assoc] at hu
  have hu' := Nat.le_of_mul_le_mul_right hu (pow_pos hz 12)
  have hv : r^6 * r^6 < 5280 * r^6 := by
    rw [← pow_add]
    exact lt_of_le_of_lt hu' (Nat.mul_lt_mul_of_pos_left h (by decide))
  have hw := Nat.lt_of_mul_lt_mul_right hv
  by_contra! hbad
  have h18 := Nat.pow_le_pow_left hbad 3
  rw [← pow_mul, show 2 * 3 = (6:ℕ) by decide] at h18
  omega

private theorem subblock {p e h : ℕ} (hp : p.Prime) (hlt : h < e) :
    ∃ B : ℕ, 0 < B ∧ B < p^(e-h) ∧
      sigma 1 (p^e) = p^(e-h) * sigma 1 (p^h) + B := by
  obtain ⟨j,hj⟩ : ∃ j, e-h = j+1 := ⟨e-h-1, by omega⟩
  have he : e = h+(j+1) := by omega
  have h1 := block_identity hp j
  have h2 := block_identity hp h
  have h3 := block_identity hp e
  have hl : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  rw [hj]
  refine ⟨sigma 1 (p^j), sigma_pos _ _ (pow_ne_zero _ hp.ne_zero), ?_, ?_⟩
  · rw [pow_succ]
    have := Nat.le_mul_of_pos_right (sigma 1 (p^j)) hl
    omega
  · apply Nat.eq_of_mul_eq_mul_right hl
    apply Nat.add_right_cancel (m := 1)
    calc
      _ = p^e * p := h3
      _ = p^(j+1) * (p^h*p) := by rw [he, pow_add]; ring
      _ = p^(j+1) * (sigma 1 (p^h)*(p-1)+1) := by rw [h2]
      _ = p^(j+1) * sigma 1 (p^h) * (p-1) + (p^j * p) := by rw [pow_succ]; ring
      _ = _ := by rw [← h1]; ring

private theorem size_from_dvd {P H B s r : ℕ}
    (hh : 0 < H) (hb : 0 < B) (hb' : B < P)
    (heq : s = P*H+B) (hr : 0 < r) (hdv : s ∣ H*r) :
    P < r ∧ s < P*r := by
  have hle := Nat.le_of_dvd (mul_pos hh hr) hdv
  have hpr : P < r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=H)
    rw [mul_comm H P]
    omega
  have hd : s ∣ B*r := by
    have hsub : s ∣ s*r - P*(H*r) := Nat.dvd_sub (Nat.dvd_mul_right _ _)
      (hdv.trans (Nat.dvd_mul_left _ _))
    rw [heq, add_mul, mul_assoc P H r, Nat.add_sub_cancel_left] at hsub
    exact heq.symm ▸ hsub
  exact ⟨hpr, lt_of_le_of_lt (Nat.le_of_dvd (mul_pos hb hr) hd)
    (Nat.mul_lt_mul_of_pos_right hb' hr)⟩

private theorem make_multiplier {d s P H b c : ℕ} (hs : sigma 1 d = s)
    (hb : 0 < b) (hc : 0 < c) (hP : 0 < P)
    (hd' : d = b * P) (ht : sigma 1 s = b * c) (hb' : sigma 1 b = H)
    (hds : Nat.Coprime d s) (hst : Nat.Coprime s (sigma 1 s))
    (hbc : Nat.Coprime b c) (hPc : Nat.Coprime P c) (hPH : Nat.Coprime P H)
    (hbad : d*s ∣ sigma 1 (s * sigma 1 s)) :
    ∃ r : ℕ, 0 < r ∧ sigma 1 c = P*r ∧ s ∣ H*r ∧ sigma 1 (d*s*c) = r*(d*s*c) := by
  have hsc := Nat.Coprime.of_dvd_right (show c ∣ sigma 1 s by rw [ht]; exact Nat.dvd_mul_left _ _) hst
  have hdc : Nat.Coprime d c := by rw [hd']; exact hbc.mul_left hPc
  have hfull : Nat.Coprime (d*s) c := hdc.mul_left hsc
  rw [isMultiplicative_sigma.map_mul_of_coprime hst, ht,
    isMultiplicative_sigma.map_mul_of_coprime hbc, hb', hd', mul_assoc, mul_assoc b c] at hbad
  have h1 := (Nat.mul_dvd_mul_iff_left hb).mp hbad
  have h2 := (hPc.mul_left hsc).dvd_of_dvd_mul_left h1
  have h3 := hPH.dvd_of_dvd_mul_left ((Nat.dvd_mul_right _ _).trans h2)
  obtain ⟨r,hr⟩ := h3
  have hc' := sigma_pos 1 _ hc.ne'
  rw [hr] at h2 hc'
  rw [mul_left_comm H P r] at h2
  refine ⟨r, Nat.pos_of_mul_pos_left hc', hr, (Nat.mul_dvd_mul_iff_left hP).mp h2, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime hfull, isMultiplicative_sigma.map_mul_of_coprime hds,
      hs, ht, hr, hd']
  ring


private theorem small_s {s : ℕ} (hl : 1 < s) (hu : s < 18) (hc : Nat.Coprime s (sigma 1 s)) :
    IsPrimePow s := by
  have hcases : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨
      s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 := by omega
  rw [isPrimePow_nat_iff]
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,1,by decide,by decide,rfl⟩
  · exact ⟨3,1,by decide,by decide,rfl⟩
  · exact ⟨2,2,by decide,by decide,rfl⟩
  · exact ⟨5,1,by decide,by decide,rfl⟩
  · exact False.elim ((by decide : ¬Nat.Coprime 6 (sigma 1 6)) hc)
  · exact ⟨7,1,by decide,by decide,rfl⟩
  · exact ⟨2,3,by decide,by decide,rfl⟩
  · exact ⟨3,2,by decide,by decide,rfl⟩
  · exact False.elim ((by decide : ¬Nat.Coprime 10 (sigma 1 10)) hc)
  · exact ⟨11,1,by decide,by decide,rfl⟩
  · exact False.elim ((by decide : ¬Nat.Coprime 12 (sigma 1 12)) hc)
  · exact ⟨13,1,by decide,by decide,rfl⟩
  · exact False.elim ((by decide : ¬Nat.Coprime 14 (sigma 1 14)) hc)
  · exact False.elim ((by decide : ¬Nat.Coprime 15 (sigma 1 15)) hc)
  · exact ⟨2,4,by decide,by decide,rfl⟩
  · exact ⟨17,1,by decide,by decide,rfl⟩

private theorem power_dvd_t {p e s : ℕ} (hp : p.Prime) (he : 0 < e)
    (hs : sigma 1 (p^e) = s) (hst : Nat.Coprime s (sigma 1 s))
    (hdv : p^e ∣ sigma 1 s) (hbad : p^e*s ∣ sigma 1 (s * sigma 1 s)) : False := by
  subst s
  obtain ⟨rfl,h⟩ := (prime_power_iff hp he).mp hdv
  rcases h with h|h
  · exact prime_sigma_exclusion (one_lt_pow₀ hp.one_lt he.ne') (by rw [Two.two_sigma]; exact h) hbad
  · rw [exceptional_sigma h, Two.two_sigma] at hst
    rcases h with rfl|rfl
    · exact (by decide : ¬ Nat.Coprime (2^(3+1)-1) (3 * 2^3)) hst
    · exact (by decide : ¬ Nat.Coprime (2^(9+1)-1) (3 * 2^9)) hst

private theorem exclude_power_witness {p e s : ℕ} (hp : p.Prime) (he : 0 < e)
    (hs : sigma 1 (p^e) = s) (hst : Nat.Coprime s (sigma 1 s)) :
    ¬ p^e * s ∣ sigma 1 (s * sigma 1 s) := by
  intro hbad
  have hd : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
  have hds : Nat.Coprime (p^e) s := hs ▸ (prime_coprime_block hp e).pow_left e
  have hgt : p^e < s := hs ▸ sigma_gt_self hd
  have hsl : 1 < s := hd.trans hgt
  have ht := sigma_pos 1 s (by omega)
  let h := (sigma 1 s).factorization p
  let c := sigma 1 s / p^h
  have ht' : sigma 1 s = p^h * c := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hpc : Nat.Coprime p c := Nat.coprime_ordCompl hp ht.ne'
  have hc : 0 < c := Nat.pos_of_mul_pos_left (ht' ▸ ht : 0 < p^h * c)
  by_cases hh : e ≤ h
  · apply power_dvd_t hp he hs hst _ hbad
    exact (pow_dvd_pow p hh).trans (Nat.ordProj_dvd _ _)
  have hlt : h < e := by omega
  have hsplit : p^e = p^h * p^(e-h) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
  obtain ⟨B,hB,hBP,hBE⟩ := subblock hp hlt
  rw [hs] at hBE
  obtain ⟨r,hr,hcr,hdv,hz⟩ := make_multiplier hs (pow_pos hp.pos h) hc
    (pow_pos hp.pos (e-h)) hsplit ht' rfl hds hst (hpc.pow_left h) (hpc.pow_left (e-h))
      ((prime_coprime_block hp h).pow_left (e-h)) hbad
  have hH := sigma_pos 1 _ (pow_ne_zero h hp.ne_zero)
  obtain ⟨hPr,hsPr⟩ := size_from_dvd hH hB hBP hBE hr hdv
  have hcs : c ≤ sigma 1 c := by
    by_cases h1 : c = 1
    · simp [h1]
    · have := sigma_gt_self (show 1 < c by omega)
      omega
  have hPr2 : p^(e-h)*r < r^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hPr hr
  rw [hcr] at hcs
  have hs2 := hsPr.trans hPr2
  have hzlt : p^e * s * c < r^6 := by
    calc
      _ < r^2 * r^2 * r^2 := Nat.mul_lt_mul_of_le_of_lt
        (Nat.mul_le_mul (hgt.trans hs2).le hs2.le) (hcs.trans_lt hPr2) (by positivity)
      _ = _ := by ring
  have hr2 := small_multiplier (by positivity) hz hzlt
  exact exclude_power_sum hd hs hds (small_s hsl (hs2.trans hr2) hst) hbad

end A348033Global


/-! Exact cancellation at 2 and its incompatibility with large unitary witnesses. -/
namespace A348033Global
open ArithmeticFunction OMA.S_oeis_a348033_c2 A019278

private theorem mersenne_extension {u e : ℕ} (hu : Odd u)
    (hr : Nat.Prime (2^(e+1)-1)) (hsep : ¬(2^(e+1)-1) ∣ sigma 1 u) :
    (2^e * u ∣ sigma 1 (sigma 1 (2^e * u))) ↔ u ∣ sigma 1 (sigma 1 u) := by
  have hco := (Nat.coprime_two_left.mpr hu).pow_left e
  have hco' : Nat.Coprime (sigma 1 (2^e)) (sigma 1 u) := by
    rw [Two.two_sigma]
    exact hr.coprime_iff_not_dvd.mpr hsep
  rw [isMultiplicative_sigma.map_mul_of_coprime hco,
      isMultiplicative_sigma.map_mul_of_coprime hco', mersenne_sigma hr,
      mul_comm 2 (2^e), mul_assoc, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
  exact ⟨(Nat.coprime_two_right.mpr hu).dvd_of_dvd_mul_left,
    fun h => h.trans (Nat.dvd_mul_left _ _)⟩

private theorem sigma_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : sigma 1 a ≤ sigma 1 b := by
  obtain ⟨j,rfl⟩ := h
  have hj := Nat.pos_of_mul_pos_left hb
  exact (Nat.le_mul_of_pos_left _ hj).trans (sigma_mul_ge_mul_sigma hj)

/-- The odd part u bounds 2^e for every unitary witness. No assumption on σ(σ(x)). -/
private theorem unitary_odd_bound {u e d s : ℕ} (hu : Odd u)
    (hs : sigma 1 d = s) (hco : Nat.Coprime d s) (hx : d*s = 2^e * u) :
    (2 ∣ d → (2^(e+1)-1) ∣ u) ∧ (¬ 2 ∣ d → 2^e ∣ s ∧ d ∣ u) ∧
      2^e ≤ sigma 1 u := by
  have hp := Nat.two_pow_pos e
  have hsp : 0 < s := Nat.pos_of_mul_pos_left (hx.symm ▸ mul_pos hp hu.pos : 0 < d*s)
  have hdv : 2^e ∣ d*s := hx.symm ▸ Nat.dvd_mul_right _ _
  by_cases he : 2 ∣ d
  · have hcs : Nat.Coprime 2 s := hco.of_dvd_left he
    have hde := (hcs.pow_left e).dvd_of_dvd_mul_right hdv
    obtain ⟨v,hv⟩ := hde
    rw [hv, mul_assoc] at hx
    have hvs := Nat.eq_of_mul_eq_mul_left hp hx
    have hvodd := (Nat.odd_mul.mp (hvs.symm ▸ hu : Odd (v*s))).1
    have hsdiv : sigma 1 (2^e) ∣ s := by
      rw [← hs, hv, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr hvodd).pow_left e)]
      exact Nat.dvd_mul_right _ _
    have hdiv := hsdiv.trans (show s ∣ u by rw [← hvs]; exact Nat.dvd_mul_left _ _)
    rw [Two.two_sigma] at hdiv
    refine ⟨fun _ => hdiv, fun h => False.elim (h he), ?_⟩
    have hle := Nat.le_of_dvd hu.pos hdiv
    rw [pow_succ] at hle
    have hus : u ≤ sigma 1 u := by
      by_cases h1 : u = 1
      · simp [h1]
      · exact le_trans (Nat.le_succ _) (sigma_gt_self (by have := hu.pos; omega))
    omega
  · have hdc := Nat.prime_two.coprime_iff_not_dvd.mpr he
    have hds := (hdc.pow_left e).dvd_of_dvd_mul_left hdv
    have hdu : d ∣ u := (hdc.symm.pow_right e).dvd_of_dvd_mul_left
      (by rw [← hx]; exact Nat.dvd_mul_right _ _)
    have hle := (Nat.le_of_dvd hsp hds).trans (hs ▸ sigma_mono hdu hu.pos : s ≤ sigma 1 u)
    exact ⟨fun h => False.elim (he h), fun _ => ⟨hds, hdu⟩, hle⟩

end A348033Global


/-! Quantitative overlap between s = σ(d) and t = σ(s) for a prime power d. -/
namespace A348033Global
open ArithmeticFunction OMA.S_oeis_a348033_c2 A019278

private theorem exception3 : sigma 1 (15 * (3 * 2^3)) = 15*13*6 := by
  change sigma 1 (2^3 * 3^2 * 5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^3 * 3^2) 5),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^3) (3^2)),
    Two.two_sigma, sigma_one_apply_prime_pow Nat.prime_three, Two.sp (by decide : Nat.Prime 5)]
  decide

private theorem exception9 : sigma 1 (1023 * (3 * 2^9)) = 1023*13*384 := by
  rw [show 1023 * (3 * 2^9) = (2^9 * 3^2 * 341 : ℕ) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^9 * 3^2) 341),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^9) (3^2)),
    Two.two_sigma, sigma_one_apply_prime_pow Nat.prime_three, A019278.sigma341]
  decide

private theorem power_not_dvd_t {p e s : ℕ} (hp : p.Prime) (he : 0 < e)
    (hs : sigma 1 (p^e) = s) (hbad : p^e * s ∣ sigma 1 (s * sigma 1 s)) :
    ¬ p^e ∣ sigma 1 s := by
  intro ht
  subst s
  obtain ⟨rfl,h⟩ := (prime_power_iff hp he).mp ht
  rcases h with h|h
  · exact prime_sigma_exclusion (one_lt_pow₀ hp.one_lt he.ne') (by rw [Two.two_sigma]; exact h) hbad
  · rw [exceptional_sigma h, Two.two_sigma] at hbad
    rcases h with rfl|rfl
    · change 2^3 * 15 ∣ sigma 1 (15 * (3 * 2^3)) at hbad
      rw [exception3] at hbad
      exact (by decide : ¬ 2^3 * 15 ∣ 15*13*6) hbad
    · change 2^9 * 1023 ∣ sigma 1 (1023 * (3 * 2^9)) at hbad
      rw [exception9] at hbad
      exact (by decide : ¬ 2^9 * 1023 ∣ 1023*13*384) hbad

/-- Each unshared unitary part has its entire divisor sum in both σ(s) and σ(st). -/
private theorem retained_gcd {d s t A C k : ℕ} (hds : Nat.Coprime d s) (hst : sigma 1 s = t)
    (hAC : s = A*C) (hco : Nat.Coprime A (C*t))
    (heq : sigma 1 (s*t) = k*(d*s)) :
    sigma 1 A ∣ k * (Nat.gcd t d * Nat.gcd t s) := by
  have h1 : sigma 1 A ∣ t := by
    rw [← hst, hAC, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_mul_iff_right.mp hco).1]
    exact Nat.dvd_mul_right _ _
  have h2 : sigma 1 A ∣ k * (d*s) := by
    rw [← heq, hAC, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hco]
    exact Nat.dvd_mul_right _ _
  rw [← hds.gcd_mul t, ← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (h1.trans (Nat.dvd_mul_left _ _)) h2

private theorem length_loss {p h e K : ℕ} (hp : p.Prime) (hK : 0 < K)
    (hdiv : sigma 1 (p^h) ∣ K * sigma 1 (p^e)) :
    p^(h+1) ≤ K * p^(Nat.gcd (h+1) (e+1)) := by
  have h1 := Nat.mul_dvd_mul_right hdiv (p-1)
  have hid (u : ℕ) : sigma 1 (p^u) * (p-1) = p^(u+1)-1 := by
    rw [pow_succ, ← block_identity hp u, Nat.add_sub_cancel]
  rw [hid h, mul_assoc, hid e] at h1
  have h2 := Nat.dvd_gcd (Nat.dvd_mul_left (p^(h+1)-1) K) h1
  rw [Nat.gcd_mul_left, Nat.pow_sub_one_gcd_pow_sub_one] at h2
  have hz : 0 < Nat.gcd (h+1) (e+1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hz' := one_lt_pow₀ hp.one_lt hz.ne'
  have hle := Nat.le_of_dvd (mul_pos hK (Nat.sub_pos_of_lt hz')) h2
  rw [Nat.mul_sub_left_distrib, mul_one] at hle
  have hl := Nat.le_mul_of_pos_right K (show 0 < p^(Nat.gcd (h+1) (e+1)) by positivity)
  omega

private theorem twice_gcd {h e : ℕ} (hle : h < e) :
    Nat.gcd (h+1) (e+1) * 2 ≤ e+1 := by
  have hg : Nat.gcd (h+1) (e+1) ≤ h+1 := Nat.gcd_le_left (e+1) (by omega)
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right (h+1) (e+1)
  have hb2 : 2 ≤ b := by
    by_contra! hv
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> simp at hb; omega
  exact (Nat.mul_le_mul_left _ hb2).trans hb.ge

private theorem overlap_transfer {p e h A C k g : ℕ} (hp : p.Prime) (hh : h < e)
    (hs : p^e ≤ A*C) (ha : A ≤ k * (p^h * g))
    (hk : p^(h+1) ≤ k * p^(Nat.gcd (h+1) (e+1))) :
    p^(e+1) ≤ (k^2 * C * g)^2 := by
  let z := Nat.gcd (h+1) (e+1)
  have hx : p^(e+1) ≤ (k^2 * C * g) * p^z := by
    calc
      _ = p^e * p := pow_succ _ _
      _ ≤ k * (p^h * g) * C * p :=
        Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul_right _ ha))
      _ = (k * C * g) * p^(h+1) := by rw [pow_succ]; ring
      _ ≤ (k * C * g) * (k * p^z) := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have hz : (p^z)^2 ≤ p^(e+1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (twice_gcd hh)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos (e+1))
  calc
    _ = (p^(e+1))^2 := (sq _).symm
    _ ≤ ((k^2 * C * g) * p^z)^2 := Nat.pow_le_pow_left hx 2
    _ = (k^2 * C * g)^2 * (p^z)^2 := by rw [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ hz


/-- For every factorization s = A C with A coprime to C t, C must contain a
substantial part of s.  Taking C to be supported precisely on gcd(s,t) gives
the most restrictive bound. -/
private theorem power_overlap {p e s t A C k : ℕ} (hp : p.Prime) (he : 0 < e)
    (hs : sigma 1 (p^e) = s) (ht : sigma 1 s = t)
    (hAC : s = A*C) (hco : Nat.Coprime A (C*t)) (hk : 0 < k)
    (heq : sigma 1 (s*t) = k*(p^e*s)) :
    p^(e+1) ≤ (k^2 * C * Nat.gcd t s)^2 ∧ p^(e+1) ≤ (k*C)^4 := by
  have hds : Nat.Coprime (p^e) s := hs ▸ (prime_coprime_block hp e).pow_left e
  have hps : Nat.Coprime p s := hs ▸ prime_coprime_block hp e
  have hsl : p^e < s := hs ▸ sigma_gt_self (one_lt_pow₀ hp.one_lt he.ne')
  have hsp : 0 < s := by omega
  have htp : 0 < t := ht ▸ sigma_pos 1 s hsp.ne'
  let h := t.factorization p
  let c := t / p^h
  have htc : t = p^h*c := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hpc : Nat.Coprime p c := Nat.coprime_ordCompl hp htp.ne'
  have hbad : p^e*s ∣ sigma 1 (s * sigma 1 s) := by
    rw [ht, heq]; exact Nat.dvd_mul_left _ _
  have hh : h < e := by
    by_contra! hge
    apply power_not_dvd_t hp he hs hbad
    rw [ht]
    exact (pow_dvd_pow p hge).trans (Nat.ordProj_dvd _ _)
  have hg : Nat.gcd t (p^e) = p^h := by
    rw [htc, (hpc.symm.pow_right e).gcd_mul_right_cancel]
    exact Nat.gcd_eq_left_iff_dvd.mpr (pow_dvd_pow p hh.le)
  have hA := retained_gcd hds ht hAC hco heq
  rw [hg] at hA
  have hap : 0 < A := Nat.pos_of_mul_pos_right (hAC ▸ hsp : 0 < A*C)
  have hal : A ≤ sigma 1 A := by
    by_cases hv : A = 1
    · simp [hv]
    · exact le_trans (Nat.le_succ _) (sigma_gt_self (by omega))
  have hAL := hal.trans (Nat.le_of_dvd (mul_pos hk
    (mul_pos (pow_pos hp.pos h) (Nat.gcd_pos_of_pos_left _ htp))) hA)
  have hdiv : sigma 1 (p^h) ∣ k * sigma 1 (p^e) := by
    have h1 : sigma 1 (p^h) ∣ k * (p^e*s) := by
      rw [← heq, htc, mul_left_comm s (p^h) c,
        isMultiplicative_sigma.map_mul_of_coprime ((hps.mul_right hpc).pow_left h)]
      exact Nat.dvd_mul_right _ _
    rw [hs]
    apply ((prime_coprime_block hp h).pow_left e).symm.dvd_of_dvd_mul_left
    rw [mul_left_comm]
    exact h1
  have hmain := overlap_transfer hp hh (hAC ▸ hsl.le : p^e ≤ A*C) hAL (length_loss hp hk hdiv)
  have hgc : Nat.gcd t s ≤ C := by
    rw [Nat.gcd_comm, hAC, (Nat.coprime_mul_iff_right.mp hco).2.gcd_mul_left_cancel]
    exact Nat.gcd_le_left _ (Nat.pos_of_mul_pos_left (hAC ▸ hsp : 0 < A*C))
  refine ⟨hmain, hmain.trans ?_⟩
  calc
    _ ≤ (k^2 * C * C)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hgc) 2
    _ = (k*C)^4 := by ring

end A348033Global


/-! Remove the geometric sum F_z before counting the common contribution. -/
namespace A348033Global
open ArithmeticFunction OMA.S_oeis_a348033_c2
open OMA.S_oeis_a348033_c2.Length

private theorem geom_sigma_dvd {p h z : ℕ} (hp : p.Prime) (hz : 0 < z) (hd : z ∣ h+1) :
    geom p z ∣ sigma 1 (p^h) := by
  rw [sigma_one_apply_prime_pow hp]
  change geom p z ∣ geom p (h+1)
  obtain ⟨v,hv⟩ := hd
  rw [hv, mul_comm z v, geom_split hp.one_lt hz]
  exact Nat.dvd_mul_right _ _

private theorem joint_remove {s t A C D k d b c R : ℕ}
    (hAC : s = A*C) (hco : Nat.Coprime A (C*t))
    (hbt : t = b*c) (hbc : Nat.Coprime b c) (hbs : Nat.Coprime b s)
    (hR : 0 < R) (hRd : R ∣ sigma 1 b) (hD : s = R*D)
    (heq : sigma 1 (s*t) = k*(d*s)) : sigma 1 A ∣ k * (d*D) := by
  have hB := hbs.mul_right hbc
  have hac : Nat.Coprime A (C*c) := by
    apply Nat.Coprime.of_dvd_right _ hco
    rw [hbt]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _)
  have hu : R * sigma 1 A ∣ k * (d*s) := by
    rw [← heq, hbt, mul_left_comm s b c, isMultiplicative_sigma.map_mul_of_coprime hB,
        hAC, mul_assoc A C c, isMultiplicative_sigma.map_mul_of_coprime hac]
    exact Nat.mul_dvd_mul hRd (Nat.dvd_mul_right _ _)
  rw [hD, mul_left_comm d R D, mul_left_comm k R (d*D)] at hu
  exact (Nat.mul_dvd_mul_iff_left hR).mp hu

/-- The three conditions in (16). D is the quotient s/F_z and may have common
factors with F_z. No cancellation of overlapping factors of s and t is assumed. -/
private theorem joint_conditions {p e h s t A C D k z : ℕ}
    (hp : p.Prime) (he : 0 < e) (hs : sigma 1 (p^e) = s) (ht : sigma 1 s = t)
    (hAC : s = A*C) (hco : Nat.Coprime A (C*t)) (hk : 0 < k)
    (heq : sigma 1 (s*t) = k*(p^e*s)) (hh : t.factorization p = h)
    (hz : Nat.gcd (h+1) (e+1) = z) (hD : s = geom p z * D) :
    h < e ∧ z*2 ≤ e+1 ∧ sigma 1 A ∣ k*(p^h * Nat.gcd t D) ∧
    p^(h+1) ≤ k*p^z ∧ p^(e+1) ≤ k^2*C*Nat.gcd t D*p^z := by
  have hps : Nat.Coprime p s := hs ▸ prime_coprime_block hp e
  have hsl : p^e < s := hs ▸ sigma_gt_self (one_lt_pow₀ hp.one_lt he.ne')
  have hsp : 0 < s := by omega
  have htp : 0 < t := ht ▸ sigma_pos 1 s hsp.ne'
  let c := t / p^h
  have htc : t = p^h*c := by
    unfold c
    rw [← hh]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hpc : Nat.Coprime p c := by
    unfold c
    rw [← hh]
    exact Nat.coprime_ordCompl hp htp.ne'
  have hlt : h < e := by
    by_contra! hge
    apply power_not_dvd_t hp he hs
    · rw [ht, heq]; exact Nat.dvd_mul_left _ _
    · rw [ht, htc]; exact (pow_dvd_pow p hge).trans (Nat.dvd_mul_right _ _)
  have hz0 : 0 < z := by rw [← hz]; exact Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hge : z*2 ≤ e+1 := by
    have hg : z ≤ h+1 := Nat.le_of_dvd (by omega) (hz ▸ Nat.gcd_dvd_left (h+1) (e+1))
    obtain ⟨b,hb⟩ := (hz ▸ Nat.gcd_dvd_right (h+1) (e+1) : z ∣ e+1)
    have hb2 : 2 ≤ b := by
      by_contra! hv
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp at hb
      omega
    exact (Nat.mul_le_mul_left _ hb2).trans hb.ge
  have hr : 0 < geom p z := Nat.pos_of_mul_pos_right (hD ▸ hsp : 0 < geom p z * D)
  have hrd := geom_sigma_dvd hp hz0 (hz ▸ Nat.gcd_dvd_left (h+1) (e+1) : z ∣ h+1)
  have hrem := joint_remove hAC hco htc (hpc.pow_left h) (hps.pow_left h) hr hrd hD heq
  have hat : sigma 1 A ∣ t := by
    rw [← ht, hAC, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_mul_iff_right.mp hco).1]
    exact Nat.dvd_mul_right _ _
  have hA := Nat.dvd_gcd (hat.trans (Nat.dvd_mul_left _ k)) hrem
  have hcD : Nat.Coprime (p^e) D :=
    (hps.pow_left e).of_dvd_right (by rw [hD]; exact Nat.dvd_mul_left _ _)
  have hg : Nat.gcd t (p^e) = p^h := by
    rw [htc, (hpc.symm.pow_right e).gcd_mul_right_cancel]
    exact Nat.gcd_eq_left_iff_dvd.mpr (pow_dvd_pow p hlt.le)
  rw [Nat.gcd_mul_left, hcD.gcd_mul, hg] at hA
  have hdiv : sigma 1 (p^h) ∣ k * sigma 1 (p^e) := by
    have h1 : sigma 1 (p^h) ∣ k * (p^e*s) := by
      rw [← heq, htc, mul_left_comm s (p^h) c,
        isMultiplicative_sigma.map_mul_of_coprime ((hps.mul_right hpc).pow_left h)]
      exact Nat.dvd_mul_right _ _
    rw [hs]
    apply ((prime_coprime_block hp h).pow_left e).symm.dvd_of_dvd_mul_left
    rw [mul_left_comm]
    exact h1
  have hlen := length_loss hp hk hdiv
  rw [hz] at hlen
  refine ⟨hlt,hge,hA,hlen,?_⟩
  have hap : 0 < A := Nat.pos_of_mul_pos_right (hAC ▸ hsp : 0 < A*C)
  have hal : A ≤ sigma 1 A := by
    by_cases hv : A = 1
    · simp [hv]
    · exact le_trans (Nat.le_succ _) (sigma_gt_self (by omega))
  have hAL := hal.trans (Nat.le_of_dvd (mul_pos hk
    (mul_pos (pow_pos hp.pos h) (Nat.gcd_pos_of_pos_left _ htp))) hA)
  calc
    _ = p^e * p := pow_succ _ _
    _ ≤ k * (p^h * Nat.gcd t D) * C * p :=
      Nat.mul_le_mul_right _ ((hAC ▸ hsl.le : p^e ≤ A*C).trans (Nat.mul_le_mul_right _ hAL))
    _ = (k * C * Nat.gcd t D) * p^(h+1) := by rw [pow_succ]; ring
    _ ≤ (k * C * Nat.gcd t D) * (k * p^z) := Nat.mul_le_mul_left _ hlen
    _ = _ := by ring

end A348033Global

namespace OMA.R_oeis_a348033_c2_R1

open ArithmeticFunction A019278 A348033Global OMA.S_oeis_a348033_c2.Length

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348033_c2.main := by
  intro h1 h2
  apply A019278.corrected_iff_two_nonpowers.mpr
  intro d hd hc hnsp hntp hbad
  by_cases hdp : IsPrimePow d
  · obtain ⟨P, a, hP, ha, rfl⟩ := (isPrimePow_nat_iff d).mp hdp
    let s : ℕ := sigma 1 (P ^ a)
    let t : ℕ := sigma 1 s
    have hs_pos : 0 < s := by
      have h := sigma_pos 1 (P ^ a) (pow_ne_zero a hP.ne_zero)
      simpa [s] using h
    have ht_pos : 0 < t := by
      have h := sigma_pos 1 s hs_pos.ne'
      simpa [t] using h
    by_cases hcop : Nat.Coprime s t
    · exact A348033Global.exclude_power_witness hP ha rfl hcop hbad
    · have hgcdgt : 1 < Nat.gcd s t := by
        have hpos : 0 < Nat.gcd s t := Nat.gcd_pos_of_pos_left t hs_pos
        have hne : Nat.gcd s t ≠ 1 := by
          intro h
          exact hcop ((Nat.coprime_iff_gcd_eq_one).mpr h)
        omega
      have hndvd : ¬ P ^ a ∣ t := by
        have h := A348033Global.power_not_dvd_t hP ha rfl hbad
        simpa [t] using h
      obtain ⟨k, hk⟩ := hbad
      have hkpos : 0 < k := by
        have hsig : 0 < sigma 1 (s * t) := sigma_pos 1 _ (mul_ne_zero hs_pos.ne' ht_pos.ne')
        rw [hk] at hsig
        exact Nat.pos_of_mul_pos_left hsig
      have hkeq : sigma 1 (s * t) = k * (P ^ a * s) := by
        rw [hk]
        ring
      let h : ℕ := t.factorization P
      let z : ℕ := Nat.gcd (h + 1) (a + 1)
      have hz0 : 0 < z := by
        change 0 < Nat.gcd (h + 1) (a + 1)
        exact Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
      have hzdiv : z ∣ a + 1 := by
        change Nat.gcd (h + 1) (a + 1) ∣ a + 1
        exact Nat.gcd_dvd_right _ _
      have hgeom : geom P z ∣ s := by
        have hg := geom_sigma_dvd hP hz0 hzdiv
        simpa [s] using hg
      obtain ⟨D, hD⟩ := hgeom
      have hgeomD : s = (∑ i ∈ Finset.range z, P ^ i) * D := by
        simpa [geom] using hD
      have hAC : s = 1 * s := (one_mul s).symm
      have hco : Nat.Coprime 1 (s * t) := Nat.coprime_one_left _
      have hov := A348033Global.power_overlap (p := P) (e := a) (s := s) (t := t)
        (A := 1) (C := s) (k := k) hP ha rfl rfl hAC hco hkpos hkeq
      have hov2 : P ^ (a + 1) ≤ (k ^ 2 * s * Nat.gcd s t) ^ 2 := by
        simpa [Nat.gcd_comm] using hov.1
      have hjoint := A348033Global.joint_conditions (p := P) (e := a) (h := h)
        (s := s) (t := t) (A := 1) (C := s) (D := D) (k := k) (z := z)
        hP ha rfl rfl hAC hco hkpos hkeq rfl rfl hD
      refine h1 ⟨P, a, s, t, k, 1, s, h, z, D, ?_⟩
      refine ⟨hP, ha, rfl, rfl, hc, hnsp, hntp, hgcdgt, hndvd, hkpos, hkeq,
        hAC, hco, rfl, rfl, hgeomD, ?_, ?_, hov2, ?_⟩
      · exact hjoint.2.2.1
      · exact hjoint.2.2.2.1
      · exact hjoint.2.2.2.2
  · let s : ℕ := sigma 1 d
    let t : ℕ := sigma 1 s
    let n : ℕ := d * s
    have hs_pos : 0 < s := by
      have h := sigma_pos 1 d (by omega)
      simpa [s] using h
    have hn0 : n ≠ 0 := by
      have hd0 : 0 < d := by omega
      have hpos : 0 < d * s := mul_pos hd0 hs_pos
      simpa [n] using hpos.ne'
    let e : ℕ := n.factorization 2
    let u : ℕ := n / 2 ^ e
    have hxprod : 2 ^ e * u = n := by
      change 2 ^ (n.factorization 2) * (n / 2 ^ (n.factorization 2)) = n
      exact Nat.ordProj_mul_ordCompl_eq_self n 2
    have hxd : d * s = 2 ^ e * u := by
      simpa [n] using hxprod.symm
    have hcu : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two hn0
    have hu : Odd u := Nat.coprime_two_left.mp hcu
    have hbound : 2 ^ e ≤ sigma 1 u := by
      have h := A348033Global.unitary_odd_bound (u := u) (e := e) (d := d) (s := s)
        hu rfl hc hxd
      exact h.2.2
    exact h2 d u e hd hu hxd hc hdp hnsp hntp hbound hbad

end OMA.R_oeis_a348033_c2_R1

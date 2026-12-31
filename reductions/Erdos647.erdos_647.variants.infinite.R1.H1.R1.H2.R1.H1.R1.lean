import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1
import Mathlib

/-!
# Cube-root sieve and signed Liouville correlations
Reduction of Erdos647.erdos_647.variants.infinite.R1.H1.R1.H2.R1.H1 by @kumagi.
Source: https://www.erdosproblems.com/647 and the special Dickson system in #286367.

For m = a*x-1 retain only m with m < minFac(m)^3. Such an m above one
is prime or a product of two primes counted with multiplicity. On this
sifted set, -liouville is the sign which selects the prime option.
The powerset expansion counts simultaneous successes exactly.

H1 asks only for unbounded sifted points. H2 asks for one-sided bounds
on nonconstant sign correlations on the sifted set. In particular H2
permits empty intervals. In any such interval above 2 where the bounds
hold, at least a fraction 1/4^N of the survivors give all-prime tuples.
The hypotheses are sufficient conditions, with
no assertion of necessity for this correlation estimate. Both are open
inputs. No unsifted correlation result is being applied to the sifted set.
-/

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1_H1_R1
open Finset ArithmeticFunction Filter

/-- Arbitrarily large cube-root rough tuples. -/
def H1 : Prop := ∀ N L : ℕ, ∃ x : ℕ, L < x ∧
    ∀ a ∈ Icc 1 N, a*x-1 < (a*x-1).minFac^3

/-- For each nonempty subfamily, a lower bound on its signed correlation.
The progression absorbs all primes through N. Only larger factors enter the filter. -/
def H2 : Prop := ∀ N : ℕ, ∀ᶠ X : ℕ in atTop,
    let W := primorial N
    let R := (Ioc X (2*X)).filter fun x => W ∣ x ∧
      ∀ a ∈ Icc 1 N, ∀ p ∈ (a*x-1).primeFactors, N < p → a*x-1 < p^3
    ∀ S ∈ (Icc 1 N).powerset, S ≠ ∅ →
      -(R.card : ℤ) ≤ 2^N * ∑ x ∈ R, (-1 : ℤ)^S.card * liouville (∏ a ∈ S, (a*x-1))

lemma factors_bound (m : ℕ) (hm : 1 < m) : m.minFac ^ cardFactors m ≤ m := by
  have aux (l : List ℕ) (h : ∀ p ∈ l, m.minFac ≤ p) :
      m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
  have b := aux m.primeFactorsList (fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp))
  rwa [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at b

lemma sign_test {m : ℕ} (hm : 1 < m) (hr : m < m.minFac^3) :
    1 + (-liouville m) = if m.Prime then 2 else 0 := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have h₁ := cardFactors_pos_iff_one_lt.mpr hm
  have h₂ : cardFactors m < 3 := by
    by_contra! h
    exact hr.not_ge ((Nat.pow_le_pow_right hp.pos h).trans (factors_bound m hm))
  rw [liouville_apply (by omega : m ≠ 0)]
  simp only [← cardFactors_eq_one_iff_prime]
  rcases (show cardFactors m = 1 ∨ cardFactors m = 2 by omega) with h | h <;> norm_num [h]

lemma character (S : Finset ℕ) (x : ℕ) :
    ∏ a ∈ S, (-liouville (a*x-1)) =
      (-1 : ℤ)^S.card * liouville (∏ a ∈ S, (a*x-1)) := by
  induction S using Finset.induction_on with
  | empty => simp [liouville_apply_one]
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, liouville_apply_mul, ih, card_insert_of_notMem ha, pow_succ]
    ring

lemma point (A : Finset ℕ) (x : ℕ) (hx : 2 < x)
    (ha : ∀ a ∈ A, 0 < a)
    (hr : ∀ a ∈ A, a*x-1 < (a*x-1).minFac^3) :
    (∑ S ∈ A.powerset, (-1 : ℤ)^S.card * liouville (∏ a ∈ S, (a*x-1))) =
      if ∀ a ∈ A, (a*x-1).Prime then (2:ℤ)^A.card else 0 := by
  simp_rw [← character]
  rw [← Finset.prod_one_add]
  have ht (a : ℕ) (h : a ∈ A) : 1 < a*x-1 := by
    have := Nat.le_mul_of_pos_left x (ha a h)
    omega
  split
  next hp =>
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun a h => (sign_test (ht a h) (hr a h)).trans (if_pos (hp a h))
  next hn =>
    push Not at hn
    obtain ⟨a,h,hn⟩ := hn
    exact Finset.prod_eq_zero h ((sign_test (ht a h) (hr a h)).trans (if_neg hn))

/-- The exact Fourier identity on any finite sifted sample. -/
theorem tally (A R : Finset ℕ) (ha : ∀ a ∈ A, 0 < a)
    (hr : ∀ x ∈ R, 2 < x ∧ ∀ a ∈ A, a*x-1 < (a*x-1).minFac^3) :
    (∑ S ∈ A.powerset, ∑ x ∈ R, (-1 : ℤ)^S.card * liouville (∏ a ∈ S, (a*x-1))) =
      2^A.card * ((R.filter fun x => ∀ a ∈ A, (a*x-1).Prime).card : ℤ) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ R, if ∀ a ∈ A, (a*x-1).Prime then (2:ℤ)^A.card else 0 :=
      Finset.sum_congr rfl fun x hx => point A x (hr x hx).1 ha (hr x hx).2
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Retaining the empty character gives a quantitative surplus of at least
one copy of the sample size, after multiplication by the number of characters. -/
lemma surplus (P : Finset (Finset ℕ)) (h : ∅ ∈ P) (f : Finset ℕ → ℤ)
    (b : ∀ S ∈ P, S ≠ ∅ → -f ∅ ≤ (P.card : ℤ) * f S) :
    f ∅ ≤ (P.card : ℤ) * ∑ S ∈ P, f S := by
  have hx : ∑ _ ∈ P.erase ∅, -f ∅ ≤ ∑ S ∈ P.erase ∅, (P.card : ℤ) * f S :=
    sum_le_sum fun S hs => b S (mem_erase.mp hs).2 (mem_erase.mp hs).1
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem h, Nat.cast_sub (card_pos.mpr ⟨∅, h⟩),
    Nat.cast_one, ← Finset.mul_sum] at hx
  rw [← add_sum_erase P f h]
  linarith

theorem density (A R : Finset ℕ) (ha : ∀ a ∈ A, 0 < a)
    (hr : ∀ x ∈ R, 2 < x ∧ ∀ a ∈ A, a*x-1 < (a*x-1).minFac^3)
    (b : ∀ S ∈ A.powerset, S ≠ ∅ →
      -(R.card : ℤ) ≤ 2^A.card * ∑ x ∈ R, (-1 : ℤ)^S.card * liouville (∏ a ∈ S, (a*x-1))) :
    R.card ≤ 4^A.card * (R.filter fun x => ∀ a ∈ A, (a*x-1).Prime).card := by
  let f := fun S : Finset ℕ => ∑ x ∈ R, (-1 : ℤ)^S.card * liouville (∏ a ∈ S, (a*x-1))
  have h₀ : f ∅ = R.card := by simp [f, liouville_apply_one]
  have ht := surplus A.powerset (by simp) f (by
    rw [h₀, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact b)
  rw [h₀, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at ht
  unfold f at ht
  rw [tally A R ha hr, ← mul_assoc, ← mul_pow, show (2:ℤ)*2=4 by norm_num] at ht
  exact_mod_cast ht

/-- Once x exceeds N^3, the small-prime part of the sieve forces a
single progression, since a runs through all the units modulo p ≤ N. -/
theorem forced {x N : ℕ} (hx : N^3 < x)
    (hr : ∀ a ∈ Icc 1 N, a*x-1 < (a*x-1).minFac^3) :
    primorial N ∣ x := by
  unfold primorial
  refine prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime) ?_
  intro p hp
  rw [mem_filter, mem_range] at hp
  have pp := hp.2
  have hpn : p ≤ N := by omega
  by_contra hn
  obtain ⟨a,ha,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (pp.coprime_iff_not_dvd.mpr hn).symm pp.one_lt
  have ha' : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at he)
  have hdiv : p ∣ a*x-1 := by
    refine ⟨x*a/p, ?_⟩
    have := Nat.mod_add_div (x*a) p
    rw [Nat.mul_comm a x]
    rw [he] at this
    omega
  have le := (Nat.minFac_le_of_dvd pp.two_le hdiv).trans hpn
  have hu := (hr a (mem_Icc.mpr ⟨ha', by omega⟩)).trans_le (Nat.pow_le_pow_left le 3)
  have := Nat.le_mul_of_pos_left x ha'
  omega

/-- Conversely the progression absorbs every prime through N.
Consequently the large-prime tests recover the full sieve. -/
lemma sieve_iff {x N : ℕ} (hx : 2 < x) (hw : primorial N ∣ x) :
    (∀ a ∈ Icc 1 N, a*x-1 < (a*x-1).minFac^3) ↔
    (∀ a ∈ Icc 1 N, ∀ p ∈ (a*x-1).primeFactors, N < p → a*x-1 < p^3) := by
  constructor
  · intro h a ha p hp _
    obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (h a ha).trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pp.two_le hd) 3)
  intro h a ha
  have hax := Nat.le_mul_of_pos_left x (mem_Icc.mp ha).1
  have pp := Nat.minFac_prime (show a*x-1 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (a*x-1)
  apply h a ha _ (pp.mem_primeFactors hd (by omega))
  by_contra! hn
  have h₁ : (a*x-1).minFac ∣ a*x :=
    dvd_mul_of_dvd_right (((pp.dvd_primorial_iff).mpr hn).trans hw) a
  have h₂ := Nat.dvd_sub h₁ hd
  rw [show a*x-(a*x-1)=1 by omega] at h₂
  exact pp.not_dvd_one h₂

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ N L
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h₂ N)
  obtain ⟨x,hx,hr⟩ := h₁ N (B + L + N^3 + 3)
  let X := x - 1
  have hX : B ≤ X ∧ L ≤ X ∧ 2 ≤ X := by unfold X; omega
  let R := (Ioc X (2*X)).filter fun y => primorial N ∣ y ∧
    ∀ a ∈ Icc 1 N, ∀ p ∈ (a*y-1).primeFactors, N < p → a*y-1 < p^3
  have hw := forced (by omega) hr
  have mem : x ∈ R := mem_filter.mpr
    ⟨mem_Ioc.mpr (by unfold X; omega), hw, (sieve_iff (by omega) hw).mp hr⟩
  have b := hB X hX.1
  have hcard : (Icc 1 N).card = N := by simp
  have hd := density (Icc 1 N) R (fun a ha => (mem_Icc.mp ha).1)
    (fun y hy => by
      obtain ⟨hy, hw', h⟩ := mem_filter.mp hy
      have hy' := lt_of_le_of_lt hX.2.2 (mem_Ioc.mp hy).1
      exact ⟨hy', (sieve_iff hy' hw').mpr h⟩)
    (by rw [hcard]; exact b)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp
    (Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨x,mem⟩).trans_le hd))
  obtain ⟨hy, hp⟩ := mem_filter.mp hy
  exact ⟨y, lt_of_le_of_lt hX.2.1 (mem_Ioc.mp (mem_filter.mp hy).1).1,
    fun a ha h => hp a (mem_Icc.mpr ⟨ha,h⟩)⟩

end OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1_H1_R1

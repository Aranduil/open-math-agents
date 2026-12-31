import OMAReductions.R_OeisA234642_conjecture_R1_H1_R1
import Mathlib

/-!
# A234642, ordinary remainders at odd arguments

Credit: @retiredrats
Source: https://oeis.org/A234642
See @givanse on the prime pair observation (R1.H1.R1) and
@AdrienPortier on multiplying a witness by primes already in its
support (R3). We include 3 among the prime factors. Even after
removing every two-prime witness, no Goldbach conjecture is needed
as an assumption on all large inputs. The remaining test permits
any quotient k, including k ≥ 2. We prove necessity as well.
-/

namespace OMA.R_OeisA234642_conjecture_R1_H1_R1_H2_R2
open OeisA234642

/-- The bounded problem is an independent prime-pair certificate.
The extra room also permits use with the half-totient problem. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 36 ≤ n → n ≤ 4194304 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 17 ≤ q ∧ p < q ∧ n = p+q

/-- On the exceptions, remove one full prime power. For fixed s,k,d
the displayed equality is linear in the new prime p. -/
def H2 : Prop :=
  ∀ m : ℕ, 4194304 ≤ m → Odd m → ¬ IsPrimePow m →
    (∀ p q a b : ℕ, p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
      m ≠ p^a*q^b*(p+q-1)) →
    ∃ p a s k d : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 < s ∧ Odd s ∧ ¬ IsPrimePow s ∧ ¬ p ∣ s ∧
      0 < k ∧ m = p^a*d ∧ d < (p-1)*s.totient ∧ p*s = d + k*((p-1)*s.totient)

lemma simple {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 3 ≤ p) (ql : 3 ≤ q) (neq : p ≠ q) :
    p*q % ((p-1)*(q-1)) = p+q-1 := by
  have large : 3 ≤ (p-2)*(q-2) := by
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    by_cases five : 5 ≤ p
    · exact Nat.mul_le_mul (show 3 ≤ p-2 by omega) (show 1 ≤ q-2 by omega)
    · exact Nat.mul_le_mul (show 1 ≤ p-2 by omega) (show 3 ≤ q-2 by omega)
  have eq : p*q = (p+q-1)+(p-1)*(q-1) := by
    zify [show 1 ≤ p by omega,show 1 ≤ q by omega,show 1 ≤ p+q by omega]
    ring
  have lt : p+q-1 < (p-1)*(q-1) := by
    zify [show 1 ≤ p by omega,show 1 ≤ q by omega,show 1 ≤ p+q by omega,
      show 2 ≤ p by omega,show 2 ≤ q by omega] at large ⊢
    nlinarith
  rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt lt]

theorem two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 3 ≤ p) (ql : 3 ≤ q) (neq : p ≠ q) (a b : ℕ) :
    Odd (p^(a+1)*q^(b+1)) ∧
      ModTotientEq (p^a*q^b*(p+q-1)) (p^(a+1)*q^(b+1)) := by
  have od := (hp.odd_of_ne_two (by omega)).pow (n:=a+1)
  have oq := (hq.odd_of_ne_two (by omega)).pow (n:=b+1)
  have both := od.mul oq
  refine ⟨both, Nat.totient_pos.mpr both.pos, ?_⟩
  have cop := (Nat.coprime_primes hp hq).mpr neq
  rw [Nat.totient_mul ((cop.pow_left _).pow_right _), Nat.totient_prime_pow_succ hp,
    Nat.totient_prime_pow_succ hq, pow_succ p a, pow_succ q b, mul_mul_mul_comm (p^a) p,
    mul_mul_mul_comm (p^a) (p-1), Nat.mul_mod_mul_left, simple hp hq pl ql neq]

lemma extract {p s : ℕ} (hp : p.Prime) (unit : ¬ p ∣ s) (a : ℕ) :
    (p^(a+1)*s) % (p^(a+1)*s).totient =
      p^a * ((p*s) % ((p-1)*s.totient)) := by
  rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr unit).pow_left _),
    Nat.totient_prime_pow_succ hp, pow_succ, mul_assoc, mul_assoc, Nat.mul_mod_mul_left]

/-- Conversely, every unaccounted-for witness has this shape. In
particular the condition on s does not exclude a possible solution. -/
theorem necessary (m : ℕ) (gt : 1 < m) (np : ¬ IsPrimePow m)
    (miss : ∀ p q a b : ℕ, p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
      m ≠ p^a*q^b*(p+q-1)) {u : ℕ} (odd : Odd u) (valid : ModTotientEq m u) :
    ∃ p a s k d : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 < s ∧ Odd s ∧ ¬ IsPrimePow s ∧ ¬ p ∣ s ∧
      0 < k ∧ m = p^a*d ∧ d < (p-1)*s.totient ∧ p*s = d + k*((p-1)*s.totient) := by
  obtain ⟨pos,eq⟩ := valid
  have room := Nat.mod_lt u pos
  have lim := Nat.totient_le u
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have pl : 3 ≤ p := by
    have po := Nat.odd_iff.mp (odd.of_dvd_nat dv)
    have := hp.two_le
    omega
  obtain ⟨j,s,unit,hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd odd.pos.ne' p hp.ne_one
  subst u
  cases j with
  | zero => simp at dv; exact (unit dv).elim
  | succ a =>
    have os := odd.of_dvd_nat (dvd_mul_left s (p^(a+1)))
    have sp := os.pos
    have big : 1 < s := by
      by_contra! low
      have es : s = 1 := by omega
      have e := eq
      rw [extract hp unit, es, Nat.totient_one, mul_one, mul_one,
        show p % (p-1) = 1 by
          have h : p = 1+(p-1) := by omega
          conv_lhs => lhs; rw [h]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)], mul_one] at e
      apply np
      refine (isPrimePow_nat_iff _).mpr ⟨p,a,hp,?_,e⟩
      exact Nat.pos_of_ne_zero (fun z => by rw [z,pow_zero] at e; omega)
    have rest : ¬ IsPrimePow s := by
      intro pp
      obtain ⟨q,b,hq,hb,es⟩ := (isPrimePow_nat_iff _).mp pp
      cases b with
      | zero => omega
      | succ b =>
        subst s
        have qt := os.of_dvd_nat (dvd_pow_self q (Nat.succ_ne_zero b))
        have ql : 3 ≤ q := by
          have := hq.two_le
          rw [Nat.odd_iff] at qt
          omega
        have neq : p ≠ q := by
          rintro rfl
          exact unit (dvd_pow_self p (Nat.succ_ne_zero b))
        exact miss p q a b hp hq pl ql neq
          (eq.symm.trans (two_primes hp hq pl ql neq a b).2.2)
    let T := (p-1)*s.totient
    have positive : 0 < T := Nat.mul_pos (by omega) (Nat.totient_pos.mpr sp)
    have bound : T ≤ p*s := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.totient_le _)
    refine ⟨p,a,s,p*s/T,p*s%T,hp,pl,big,os,rest,unit,Nat.div_pos bound positive,
      eq.symm.trans (extract hp unit a),Nat.mod_lt _ positive,?_⟩
    exact (Nat.mod_add_div' (p*s) T).symm

set_option maxHeartbeats 2000000 in
lemma initial (m : ℕ) (om : Odd m) (lt : m < 35) :
    ∃ u : ℕ, Odd u ∧ ModTotientEq m u := by
  let us : List ℕ := [3,9,25,15,21,35,33,39,65,51,45,95,69,63,161,87,93]
  have check : ∀ i : Fin 17, Odd (us.getD i.val 0) ∧
      ModTotientEq (2*i.val+1) (us.getD i.val 0) := by decide +kernel
  obtain ⟨j,rfl⟩ := om
  exact ⟨_,check ⟨j, by omega⟩⟩

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R1_H1_R1.H2 := by
  intro finite tail m odd _ np
  by_cases sm : m < 35
  · exact initial m odd sm
  by_cases medium : m < 4194304
  · obtain ⟨p,q,hp,hq,pl,ql,lt,e⟩ := finite (m+1)
      (by have := Nat.odd_iff.mp odd; omega) (by omega) medium
    have h := two_primes hp hq (by omega) (by omega) lt.ne 0 0
    rw [show m = p^0*q^0*(p+q-1) by simp only [pow_zero,one_mul]; omega]
    exact ⟨_,h⟩
  by_cases pair : ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧
      m = p^a*q^b*(p+q-1)
  · obtain ⟨p,q,a,b,hp,hq,pl,ql,ne,rfl⟩ := pair
    exact ⟨_,two_primes hp hq pl ql ne a b⟩
  push Not at pair
  obtain ⟨p,a,s,k,d,hp,pl,_,os,_,unit,_,rfl,lt,eq⟩ :=
    tail m (by omega) odd np pair
  have od : Odd (p^(a+1)*s) := (hp.odd_of_ne_two (by omega)).pow.mul os
  refine ⟨_,od,Nat.totient_pos.mpr od.pos,?_⟩
  rw [extract hp unit, eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]

end OMA.R_OeisA234642_conjecture_R1_H1_R1_H2_R2

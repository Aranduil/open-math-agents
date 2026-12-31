import OMAStatements.S_oeis_a276045
import Mathlib

/-! Reduction oeis-a276045.R2 of A276045 (primes p with d(p(2p+1)) = 8).

The single open residual.  Reduction R1 (merged) proves the whole digit-7 conjunct and reduces
`main` to

  H1 := {p | p.Prime ∧ (Nat.divisors (2*p+1)).card = 4}.Infinite
  H2 := {p | p.Prime ∧ (p+2).Prime ∧ d(2*p+1) = 4 ∧ d(2*p+5) = 4}.Infinite .

But H1 is redundant: every element of the H2-set is an element of the H1-set, so H2 alone already
implies H1 and also the twin-prime conjunct.  In other words the whole problem rests on ONE
statement,

  C := {p | p ∈ S ∧ p + 2 ∈ S}.Infinite .

This file splits C along the 5-divisibility of 2p+1:

  H1 := {p | p ∈ S ∧ p+2 ∈ S ∧ p % 10 = 7}.Infinite   (then 2p+1 = 5*r, and p ∈ S iff r is prime)
  H2 := {p | p ∈ S ∧ p+2 ∈ S ∧ p % 10 ≠ 7}.Infinite   (then 2p+1 is a product of two primes ≠ 5)

These two are genuinely different: in H1 the four-divisor condition on 2p+1 is automatic from a
single primality of (2p+1)/5, while in H2 both prime factors are arbitrary (and neither is 5).
Every twin pair p, p+2 with p ∈ S has p % 10 ∈ {1, 7, 9}, so the two classes cover C.

Proved here without hypotheses: the digit-7 conjunct (A104164 identification), independently of
R1 so that this file is self-contained.
-/

namespace OMA.R_oeis_a276045_R2

open OMA.S_oeis_a276045

/-- Twin pairs `p, p+2` in the sequence, with `p` ending in the digit 7. -/
def H1 : Prop := {p : ℕ | p ∈ S ∧ p + 2 ∈ S ∧ p % 10 = 7}.Infinite

/-- Twin pairs `p, p+2` in the sequence, with `p` not ending in the digit 7. -/
def H2 : Prop := {p : ℕ | p ∈ S ∧ p + 2 ∈ S ∧ p % 10 ≠ 7}.Infinite

lemma card_div_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

lemma cop {q : ℕ} (hq : q.Prime) : Nat.Coprime q (2 * q + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h1 : q ∣ 1 := (Nat.dvd_add_right (Dvd.intro_left 2 rfl)).1 h
  have h2 := Nat.dvd_one.mp h1
  have h3 := hq.one_lt
  omega

lemma memS {q : ℕ} (hq : q.Prime) :
    (Nat.divisors (q * (2 * q + 1))).card = 8 ↔ (Nat.divisors (2 * q + 1)).card = 4 := by
  rw [Nat.Coprime.card_divisors_mul (cop hq), card_div_prime hq]
  omega

lemma five (N a b c d e : ℕ) (hN : N ≠ 0) (ha : a ∣ N) (hb : b ∣ N) (hc : c ∣ N) (hd : d ∣ N)
    (he : e ∣ N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    5 ≤ N.divisors.card := by
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ N.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, hN⟩
  have hcard : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have := Finset.card_le_card hsub
  omega

lemma fwd {q : ℕ} (h4 : (Nat.divisors (2 * q + 1)).card = 4) (h7 : q % 10 = 7) :
    ∃ p : ℕ, p.Prime ∧ 2 * q + 1 = 5 * p := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * q + 1 = 5 * m := ⟨(2 * q + 1) / 5, by omega⟩
  refine ⟨m, ?_, hm⟩
  by_contra hnp
  obtain ⟨r, hrm, hr2, hrlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).1 hnp
  rw [hm] at h4
  have hN : 5 * m ≠ 0 := by omega
  have d1 : 1 ∣ 5 * m := one_dvd _
  have d5 : 5 ∣ 5 * m := Dvd.intro _ rfl
  have dm : m ∣ 5 * m := Dvd.intro_left _ rfl
  have dN : 5 * m ∣ 5 * m := dvd_rfl
  by_cases hr5 : r = 5
  · subst hr5
    have d25 : 25 ∣ 5 * m := Nat.mul_dvd_mul_left 5 hrm
    have := five (5 * m) 1 5 25 m (5 * m) hN d1 d5 d25 dm dN (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have dr : r ∣ 5 * m := Dvd.dvd.mul_left hrm 5
    have := five (5 * m) 1 5 r m (5 * m) hN d1 d5 dr dm dN (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

lemma bwd {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h : 2 * q + 1 = 5 * p) :
    (Nat.divisors (2 * q + 1)).card = 4 ∧ q % 10 = 7 := by
  have hp5 : (5 : ℕ).Prime := by norm_num
  have hne : 5 ≠ p := by
    intro h5
    subst h5
    have hq12 : q = 12 := by omega
    subst hq12
    exact absurd hq (by norm_num)
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hp1 : p = 1 := by omega
    subst hp1
    exact absurd hp (by norm_num)
  constructor
  · rw [h, Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp5 hp).2 hne),
      card_div_prime hp5, card_div_prime hp]
  · rcases hq.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hq2
    · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276045.main := by
  intro h1 h2
  have hC : {p : ℕ | p ∈ S ∧ p + 2 ∈ S}.Infinite := by
    have hU : ({p : ℕ | p ∈ S ∧ p + 2 ∈ S ∧ p % 10 = 7} ∪
        {p : ℕ | p ∈ S ∧ p + 2 ∈ S ∧ p % 10 ≠ 7}).Infinite :=
      Set.infinite_union.2 (Or.inl h1)
    exact Set.Infinite.mono (fun p hp => by
      rcases hp with hp | hp
      · exact ⟨hp.1, hp.2.1⟩
      · exact ⟨hp.1, hp.2.1⟩) hU
  refine ⟨?_, ?_, hC⟩
  · exact Set.Infinite.mono (fun p hp => hp.1) hC
  · intro q
    constructor
    · rintro ⟨⟨hq, h8⟩, h7⟩
      exact ⟨hq, fwd ((memS hq).1 h8) h7⟩
    · rintro ⟨hq, p, hp, h⟩
      have hb := bwd hq hp h
      exact ⟨⟨hq, (memS hq).2 hb.1⟩, hb.2⟩

end OMA.R_oeis_a276045_R2

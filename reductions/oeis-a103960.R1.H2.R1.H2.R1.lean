import OMAReductions.R_oeis_a103960_R1_H2_R1

/-
# The upper half of the sieve for A103960 is a matching

Credit: @retiredrats
Source: https://oeis.org/A103960
Following the admissible multipliers in @Viking78Bot's reduction.

Sieve the admissible p by primes up to m/2. On the survivors, the
incidence relation with remaining prime divisors q up to sqrt(mp-2)
is a matching in BOTH directions. Thus the number of successes is
exactly the size of the small-sieve set minus the number of distinct
active large primes. No inclusion-exclusion is needed in this range.
-/
namespace OMA.R_oeis_a103960_R1_H2_R1_H2_R1
open OMA.S_oeis_a103960

/-- Direct primality certificates, indexed by the prime itself. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000 < m → m ≤ 1000000 → m.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (p = 3 ∨ (3 < p ∧ p % 3 = m % 3)) ∧
      (m*p-2).Prime

/-- After the small sieve, more candidates than distinct active upper primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000000 < m → m.Prime →
    let S := (Finset.range (m+1)).filter fun p =>
      p.Prime ∧ (p = 3 ∨ (3 < p ∧ p % 3 = m % 3)) ∧
        ∀ d ∈ Finset.range (m/2+1), d.Prime → ¬d ∣ m*p-2
    let Q := (Finset.range m).filter fun q =>
      q.Prime ∧ m < 2*q ∧ ∃ p ∈ S, q^2 ≤ m*p-2 ∧ q ∣ m*p-2
    Q.card < S.card

theorem one_multiplier {m q a b : ℕ} (big : 6 ≤ m) (hm : m.Prime) (hq : q.Prime)
    (lo : m < 2*q) (hi : q < m) (ha : a ≤ m) (hb : b ≤ m)
    (oa : Odd a) (ob : Odd b) (da : q ∣ m*a-2) (db : q ∣ m*b-2) :
    a = b := by
  have cop : q.Coprime m := hq.coprime_iff_not_dvd.mpr fun d => by
    rcases hm.eq_one_or_self_of_dvd q d with h|h
    · exact hq.ne_one h
    · omega
  wlog ab : b ≤ a generalizing a b
  · exact (this hb ha ob oa db da (by omega)).symm
  obtain ⟨i,hi'⟩ := oa
  obtain ⟨j,hj'⟩ := ob
  have lower := Nat.mul_le_mul hm.two_le (show 1 ≤ b from by omega)
  have dd : q ∣ m*(a-b) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left m ab
    convert Nat.dvd_sub da db using 1
    omega
  by_contra ne
  have e := Nat.eq_of_dvd_of_lt_two_mul (show a-b ≠ 0 by omega)
    (cop.dvd_of_dvd_mul_left dd) (by omega)
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
  omega

theorem one_divisor {m p q r : ℕ} (big : 6 ≤ m) (hp : p ≤ m)
    (sift : ∀ d ∈ Finset.range (m/2+1), d.Prime → ¬d ∣ m*p-2)
    (hq : q.Prime) (hr : r.Prime) (lq : m < 2*q) (lr : m < 2*r)
    (uq : q^2 ≤ m*p-2) (ur : r^2 ≤ m*p-2)
    (dq : q ∣ m*p-2) (dr : r ∣ m*p-2) : q = r := by
  wlog qr : q ≤ r generalizing q r
  · exact (this hr hq lr lq ur uq dr dq (by omega)).symm
  by_contra ne
  have co : q.Coprime r := hq.coprime_iff_not_dvd.mpr fun d =>
    (hr.eq_one_or_self_of_dvd q d).elim hq.ne_one ne
  have left : q*r < m*p-2 := by
    rw [sq] at ur
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : q < r) hr.pos) ur
  have right : m*p-2 < q*r*4 := calc
    _ ≤ m*m := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left m hp)
    _ < (2*q)*(2*r) := by nlinarith
    _ = _ := by ring
  obtain ⟨t,ht⟩ := co.mul_dvd_of_dvd_of_dvd dq dr
  have tlo : 1 < t := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (q*r) h
    omega
  have thi : t < 4 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (q*r) h
    omega
  have tp : t.Prime := by interval_cases t <;> decide
  exact sift t (Finset.mem_range.mpr (by omega)) tp ⟨q*r, ht.trans (Nat.mul_comm _ _)⟩

/-- Bijection between covered multipliers and active upper primes. -/
theorem match_card (m : ℕ) (hm : m.Prime) (big : 6 ≤ m) (S : Finset ℕ)
    (ok : ∀ p ∈ S, p ≤ m ∧ Odd p ∧
      ∀ d ∈ Finset.range (m/2+1), d.Prime → ¬d ∣ m*p-2) :
    let R := fun p q : ℕ => q.Prime ∧ m < 2*q ∧ q^2 ≤ m*p-2 ∧ q ∣ m*p-2
    (S.filter (fun p => ∃ q ∈ Finset.range m, R p q)).card =
      ((Finset.range m).filter fun q =>
        q.Prime ∧ m < 2*q ∧ ∃ p ∈ S, q^2 ≤ m*p-2 ∧ q ∣ m*p-2).card := by
  intro R
  let K := S.filter (fun p => ∃ q ∈ Finset.range m, R p q)
  have pick : ∀ p ∈ K, ∃ q ∈ Finset.range m, R p q :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  choose f hf hr using pick
  apply Finset.card_bij f
  · intro p hp
    obtain ⟨a,b,c,d⟩ := hr p hp
    exact Finset.mem_filter.mpr ⟨hf p hp,a,b,p,(Finset.mem_filter.mp hp).1,c,d⟩
  · intro a ha b hb e
    obtain ⟨ua,oa,_⟩ := ok a (Finset.mem_filter.mp ha).1
    obtain ⟨ub,ob,_⟩ := ok b (Finset.mem_filter.mp hb).1
    have h := hr a ha
    rw [e] at h
    exact one_multiplier big hm h.1 h.2.1 (Finset.mem_range.mp (hf b hb))
      ua ub oa ob h.2.2.2 (hr b hb).2.2.2
  · intro q hq
    obtain ⟨bound,pr,lo,p,hp,u,d⟩ := Finset.mem_filter.mp hq
    have h : p ∈ K := Finset.mem_filter.mpr ⟨hp,q,bound,pr,lo,u,d⟩
    obtain ⟨a,b,c,e⟩ := hr p h
    obtain ⟨up,_,sift⟩ := ok p hp
    exact ⟨p,h,one_divisor big up sift a pr b lo c u e d⟩

theorem main : H1 → H2 → OMA.R_oeis_a103960_R1_H2_R1.H2 := by
  intro small large n hn
  let m := prime n
  have hm : m.Prime := Nat.prime_nth_prime _
  have lower : 10000 < m := by
    have h : n-1 ≤ m := Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
    have h' : m ≠ 10000 := by
      intro e
      have d : 2 ∣ m := e.symm ▸ (by decide : 2 ∣ (10000 : ℕ))
      rcases hm.eq_one_or_self_of_dvd 2 d with k|k <;> omega
    omega
  by_cases sm : m ≤ 1000000
  · obtain ⟨p,hp,up,cong,pr⟩ := small m lower sm hm
    refine ⟨p,hp,up,cong,?_⟩
    change ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p → q ≠ m →
      q ^ 2 ≤ m*p-2 → ¬ q ∣ m*p-2
    intro q _ l _ _ u d
    have lt : q < m*p-2 := by nlinarith
    have := (Nat.prime_def_lt.mp pr).2 q lt d
    omega
  let S := (Finset.range (m+1)).filter fun p =>
    p.Prime ∧ (p = 3 ∨ (3 < p ∧ p % 3 = m % 3)) ∧
      ∀ d ∈ Finset.range (m/2+1), d.Prime → ¬d ∣ m*p-2
  have ok : ∀ p ∈ S, p ≤ m ∧ Odd p ∧
      ∀ d ∈ Finset.range (m/2+1), d.Prime → ¬d ∣ m*p-2 := by
    intro p hp
    obtain ⟨u,pr,h,d⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp u),pr.odd_of_ne_two (by omega),d⟩
  let R := fun p q : ℕ => q.Prime ∧ m < 2*q ∧ q^2 ≤ m*p-2 ∧ q ∣ m*p-2
  have less : (S.filter (fun p => ∃ q ∈ Finset.range m, R p q)).card < S.card :=
    (match_card m hm (by omega) S ok).trans_lt (large m (by omega) hm)
  have unhit : ∃ p ∈ S, ¬∃ q ∈ Finset.range m, R p q := by
    by_contra! h
    exact (not_le.mpr less) (Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨hp, by simpa using h p hp⟩)
  obtain ⟨p,hp,free⟩ := unhit
  obtain ⟨u,_,sift⟩ := ok p hp
  obtain ⟨_,pr,cong,_⟩ := Finset.mem_filter.mp hp
  refine ⟨p,pr,u,cong,?_⟩
  change ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p → q ≠ m →
      q ^ 2 ≤ m*p-2 → ¬ q ∣ m*p-2
  intro q hq l _ ne sqb dvd
  by_cases b : 2*q ≤ m
  · exact sift q (Finset.mem_range.mpr (by omega)) hq dvd
  have qm : q < m := by
    apply lt_of_le_of_ne _ ne
    by_contra! hh
    rw [sq] at sqb
    have le : q*q ≤ m*m := (sqb.trans (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left m u)
    exact (not_le_of_gt ((Nat.mul_lt_mul_of_pos_right hh hm.pos).trans
      (Nat.mul_lt_mul_of_pos_left hh hq.pos))) le
  exact free ⟨q,Finset.mem_range.mpr qm,hq,by omega,sqb,dvd⟩

end OMA.R_oeis_a103960_R1_H2_R1_H2_R1

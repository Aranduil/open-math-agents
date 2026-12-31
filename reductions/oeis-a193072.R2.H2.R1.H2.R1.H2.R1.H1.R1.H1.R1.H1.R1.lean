import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1 (inert_block local_three triple_blocks)

/-!
We use the geometric sums, prime support lemmas and minimality test of
@MonMothma1ABY in the imported reductions. We also adapt the argument
in root_ordered to a larger interval.

Put t = v₃(c). Every prime congruent to 2 modulo 3 has the same valuation
in c as in D = (3^(t+1)-1)/2. This determines the product U from all
primes outside the split set P (the primes congruent to 1 modulo 3 in c).

Consider a graph on split primes. The roots divide U. The children of x
divide x²+x+1. Omit q throughout. Start with the empty set and add all
available vertices at each round. We stop enlarging sets of size above t.
Under the putative square equality, each new vertex belongs to P, so the
set B after t rounds has stabilized, with at most t vertices.

The product F(B) uses just one layer at each reached prime. It divides S
and equals the divisor sum of a particular divisor d of W. At any split
prime p the factors x²+x+1 with 2x < 3p together supply at most one p.

If d is smaller than W, minimality forces a third copy at some reached
prime p. Indeed an unreached prime has no incoming factor. The extra
layer at p forces the strict inequality |B| < t. This gives the first
obstruction. Otherwise d = W, all split exponents are two and counting
factors of three gives |B| = t. This gives the second obstruction.

For small t we use two disjoint lists of forced primes. In each list
every entry is a root or follows from an earlier entry. At least one
list survives deletion of q. Other exclusions use a prime occurring just
once in a shorter geometric sum. In particular t must be at least 58.

Both remaining questions use only first powers in the graph inputs.
For fixed t the only choices of q that can ever affect growth occur
in the run without deletion. No trial of c or higher layers is needed.
-/

/-- When growth stops short of the budget, rule out a third copy at a reached prime.
Only the seed and sufficiently large sources can give the first two copies together. -/
def H1 : Prop :=
  ∀ t : ℕ, 58 ≤ t → Even t →
  (11 ∣ t+1 → 23 ∣ t+1) → (17 ∣ t+1 → 1871 ∣ t+1) →
  (23 ∣ t+1 → 47 ∣ t+1) → (25 ∣ t+1 → 8951 ∣ t+1) →
  (29 ∣ t+1 → 59 ∣ t+1) → (31 ∣ t+1 → 683 ∣ t+1) →
  (35 ∣ t+1 → 71 ∣ t+1) → (37 ∣ t+1 → 13097927 ∣ t+1) →
  (41 ∣ t+1 → 83 ∣ t+1) → (43 ∣ t+1 → 431 ∣ t+1) →
  (47 ∣ t+1 → 1223 ∣ t+1) → (49 ∣ t+1 → 491 ∣ t+1) →
  (53 ∣ t+1 → 107 ∣ t+1) →
  let D := ∑ i ∈ range (t+1), (3:ℕ)^i
  let E := D.primeFactors.filter fun p => p%3 = 2
  (∀ p ∈ E, ∃ k : ℕ, D.factorization p+1 = 3^k) →
  let U := D * ∏ p ∈ E, ∑ i ∈ range (D.factorization p+1), p^i
  ∀ q : ℕ, q.Prime → q%3 = 1 →
  let F := fun B : Finset ℕ => U * ∏ p ∈ B, (p^2+p+1)
  let grow := fun B : Finset ℕ => if t < B.card then B else
    B ∪ ((F B).primeFactors.filter fun p => p%3 = 1 ∧ p ≠ q)
  let B := grow^[t] ∅
  B.card < t → ∀ p ∈ B,
    p^2 ∣ U * ∏ z ∈ B.filter (fun z => 3*p ≤ 2*z), (z^2+z+1) →
    (F B).factorization p ≤ 2

/-- At the exact budget, rule out two copies of the omitted prime. -/
def H2 : Prop :=
  ∀ t : ℕ, 58 ≤ t → Even t →
  (11 ∣ t+1 → 23 ∣ t+1) → (17 ∣ t+1 → 1871 ∣ t+1) →
  (23 ∣ t+1 → 47 ∣ t+1) → (25 ∣ t+1 → 8951 ∣ t+1) →
  (29 ∣ t+1 → 59 ∣ t+1) → (31 ∣ t+1 → 683 ∣ t+1) →
  (35 ∣ t+1 → 71 ∣ t+1) → (37 ∣ t+1 → 13097927 ∣ t+1) →
  (41 ∣ t+1 → 83 ∣ t+1) → (43 ∣ t+1 → 431 ∣ t+1) →
  (47 ∣ t+1 → 1223 ∣ t+1) → (49 ∣ t+1 → 491 ∣ t+1) →
  (53 ∣ t+1 → 107 ∣ t+1) →
  let D := ∑ i ∈ range (t+1), (3:ℕ)^i
  let E := D.primeFactors.filter fun p => p%3 = 2
  (∀ p ∈ E, ∃ k : ℕ, D.factorization p+1 = 3^k) →
  let U := D * ∏ p ∈ E, ∑ i ∈ range (D.factorization p+1), p^i
  ∀ q : ℕ, q.Prime → q%3 = 1 →
  let F := fun B : Finset ℕ => U * ∏ p ∈ B, (p^2+p+1)
  let grow := fun B : Finset ℕ => if t < B.card then B else
    B ∪ ((F B).primeFactors.filter fun p => p%3 = 1 ∧ p ≠ q)
  let B := grow^[t] ∅
  B.card = t → (∀ p ∈ B, (F B).factorization p ≤ 2) →
  q ∣ U * ∏ z ∈ B.filter (fun z => 3*q ≤ 2*z), (z^2+z+1) →
  (F B).factorization q ≠ 2

lemma fixed_seed_val {c q : ℕ} (hc : c ≠ 0) (h3 : 0 < c.factorization 3)
    (hi : ∀ p ∈ c.primeFactors, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k)
    (hq : q.Prime) (hqr : q%3 = 1) :
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    let G := fun p => ∑ i ∈ range (r p), p^i
    c.primeFactors.prod G = c*q^2 →
    ∀ b : ℕ, b.Prime → b%3 = 2 →
      c.factorization b = (∑ i ∈ range (c.factorization 3+1), 3^i).factorization b := by
  intro r G he b hb hr
  have hmem : 3 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at h3
    omega,hc⟩
  have hpos (p : ℕ) (hp : p ∈ c.primeFactors) : G p ≠ 0 := by
    have h : 0 < r p := by unfold r; split <;> positivity
    exact (sum_pos (fun i _ => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      ⟨0,mem_range.mpr h⟩).ne'
  have hv := congrArg (fun x : ℕ => x.factorization b) he
  have hnd : ¬ b ∣ q^2 := fun h => diff_prime hq hb (by omega) (hb.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero, Nat.factorization_prod hpos,
      Finsupp.finsetSum_apply, sum_eq_single_of_mem 3 hmem] at hv
  · exact hv.symm
  intro p hp hn
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : p%3 ≠ 0 := fun h => diff_prime hpr Nat.prime_three (Ne.symm hn)
    (Nat.dvd_of_mod_eq_zero h)
  have hk : ∃ k : ℕ, r p = 3^k := by
    unfold r
    split
    · exact ⟨_, rfl⟩
    · exact hi p hp (by omega)
  obtain ⟨k,hk⟩ := hk
  apply Nat.factorization_eq_zero_of_not_dvd
  unfold G
  rw [hk]
  exact inert_block hb hr hpr.one_lt k

lemma collision_bound {q x y : ℕ} (hq : q.Prime) (hr : q%3 = 1)
    (hx : x%3 = 1) (hy : y%3 = 1)
    (hbx : 2*x < 3*q) (hby : 2*y < 3*q)
    (hdx : q ∣ x^2+x+1) (hdy : q ∣ y^2+y+1) : x = y := by
  wlog hle : y ≤ x generalizing x y
  · exact (this hy hx hby hbx hdy hdx (by omega)).symm
  have h : q ∣ (x-y)*(x+y+1) := by
    have he : (x-y)*(x+y+1) + (y^2+y+1) = x^2+x+1 := by
      obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le hle
      rw [he,Nat.add_sub_cancel_left]
      ring
    rw [← he] at hdx
    exact (Nat.dvd_add_iff_left hdy).mpr hdx
  have aux (z : ℕ) (hz : z%3 = 0) (hd : q ∣ z) (hlt : z < 3*q) : z = 0 := by
    have h3 : 3 ∣ z := Nat.dvd_of_mod_eq_zero hz
    have hcop : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hd' := hcop.mul_dvd_of_dvd_of_dvd h3 hd
    exact by by_contra hn; exact hlt.not_ge (Nat.le_of_dvd (by omega) hd')
  by_contra hne
  rcases hq.dvd_mul.mp h with h|h
  · have := aux (x-y) (by omega) h (by omega)
    omega
  · have := aux (x+y+1) (by omega) h (by omega)
    omega

lemma small_square_bound {q x : ℕ} (hq : q.Prime) (hr : q%3 = 1)
    (hx : x%3 = 1) (hb : 2*x < 3*q) : (x^2+x+1).factorization q ≤ 1 := by
  by_contra! ht
  have hd : q^2 ∣ x^2+x+1 :=
    (pow_dvd_pow q ht).trans (Nat.ordProj_dvd _ _)
  have h3 : 3 ∣ x^2+x+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (x^2) x,Nat.pow_mod, hx]
  have hcop : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have h1 := Nat.le_of_dvd (by positivity) ((hcop.pow_right 2).mul_dvd_of_dvd_of_dvd h3 hd)
  have h2 := Nat.pow_le_pow_left (show 2*x+1 ≤ 3*q by omega) 2
  nlinarith [hq.two_le]

lemma seed_identity {c : ℕ} (hc : c ≠ 0) (h3 : 0 < c.factorization 3)
    (ho : Even (c.factorization 3))
    (hi : ∀ p ∈ c.primeFactors, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k) :
    let D := ∑ i ∈ range (c.factorization 3+1), 3^i
    let E := D.primeFactors.filter fun p => p%3 = 2
    let U := D * ∏ p ∈ E, ∑ i ∈ range (D.factorization p+1), p^i
    let J := c.primeFactors.filter fun p => p%3 ≠ 1
    (∀ b : ℕ, b.Prime → b%3 = 2 → c.factorization b = D.factorization b) →
    (∀ p ∈ E, ∃ k : ℕ, D.factorization p + 1 = 3^k) ∧
    U ≠ 0 ∧ U.factorization 3 = 0 ∧
    U = ∏ p ∈ J, ∑ i ∈ range (c.factorization p+1), p^i := by
  intro D E U J hv
  have hd : D ≠ 0 := (sum_pos (fun _ _ => pow_pos (by decide : 0 < (3:ℕ)) _)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩).ne'
  have he (p : ℕ) (hp : p ∈ E) :
      p ∈ c.primeFactors ∧ p%3 = 2 ∧ c.factorization p = D.factorization p := by
    obtain ⟨h,hp2⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    have eq := hv p pr hp2
    have pos := pr.factorization_pos_of_dvd hd dv
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega),hc⟩,hp2,eq⟩
  have hJ : J = insert 3 E := by
    ext p
    rw [mem_insert]
    constructor
    · intro h
      obtain ⟨h,hr⟩ := mem_filter.mp h
      by_cases ha : p = 3
      · exact Or.inl ha
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
      have hn : p%3 ≠ 0 := fun e => diff_prime pr Nat.prime_three (Ne.symm ha)
        (Nat.dvd_of_mod_eq_zero e)
      have h2 : p%3 = 2 := by omega
      have pos := pr.factorization_pos_of_dvd hc dv
      rw [hv p pr h2] at pos
      exact Or.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hd⟩,h2⟩)
    · rintro (rfl|h)
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_three,Nat.dvd_of_factorization_pos h3.ne',hc⟩,by decide⟩
      exact mem_filter.mpr ⟨(he p h).1, by have := (he p h).2.1; omega⟩
  have hk (p : ℕ) (hp : p ∈ E) : ∃ k : ℕ, D.factorization p+1 = 3^k := by
    rw [← (he p hp).2.2]
    exact hi p (he p hp).1 (he p hp).2.1
  have hG (p : ℕ) (hp : p ∈ E) : (∑ i ∈ range (D.factorization p+1), p^i) ≠ 0 :=
    (sum_pos (fun i _ => pow_pos (Nat.prime_of_mem_primeFactors (he p hp).1).pos _)
      ⟨0,mem_range.mpr (Nat.succ_pos _)⟩).ne'
  refine ⟨hk,mul_ne_zero hd (prod_ne_zero_iff.mpr hG),?_,?_⟩
  · have hz : D.factorization 3 = 0 := by
      obtain ⟨j,hj⟩ := ho
      unfold D
      rw [show c.factorization 3 = 2*j by omega,local_three (by decide : 1 < (3:ℕ)),
        if_neg (by decide)]
    unfold U
    rw [Nat.factorization_mul hd (prod_ne_zero_iff.mpr hG), Finsupp.add_apply,
      hz, zero_add, Nat.factorization_prod hG, Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro p hp
    obtain ⟨k,hk⟩ := hk p hp
    obtain ⟨j,hj⟩ := (by decide : Odd (3:ℕ)).pow (n:=k)
    have := (he p hp).2.1
    rw [hk,hj,local_three (Nat.prime_of_mem_primeFactors (he p hp).1).one_lt,if_neg (by omega)]
  · have hn : 3 ∉ E := by intro h; have := (he 3 h).2.1; omega
    rw [hJ,prod_insert hn]
    exact congrArg (D * ·) (prod_congr rfl fun p hp => by rw [(he p hp).2.2])

lemma reach_fixed {P : Finset ℕ} {g : Finset ℕ → Finset ℕ}
    (h : ∀ B ⊆ P, B ⊆ g B ∧ g B ⊆ P) (t : ℕ) (hcard : P.card ≤ t) :
    let B := g^[t] ∅
    B ⊆ P ∧ g B = B := by
  have aux (n : ℕ) : g^[n] ∅ ⊆ P ∧ (g (g^[n] ∅) = g^[n] ∅ ∨ n ≤ (g^[n] ∅).card) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨ha,hb⟩ := h _ ih.1
      refine ⟨hb,?_⟩
      by_cases he : g (g^[n] ∅) = g^[n] ∅
      · rw [he]
        exact Or.inl he
      exact Or.inr ((ih.2.resolve_left he).trans_lt
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha,Ne.symm he⟩)))
  intro B
  obtain ⟨hB,hh⟩ := aux t
  refine ⟨hB,hh.elim id (fun hle => ?_)⟩
  exact (eq_of_subset_of_card_le (h B hB).1 ((card_le_card (h B hB).2).trans
    (hcard.trans hle))).symm

set_option maxHeartbeats 600000 in
lemma cut_state {A : Finset ℕ} {r : ℕ → ℕ} (ha : ∀ p ∈ A, Nat.Prime p)
    (hr : ∀ p ∈ A, 1 < r p)
    (hs : ∀ p ∈ A, p%3 = 1 → ∃ k : ℕ, r p = 3^(k+1)) :
    let G := fun p => ∑ i ∈ range (r p), p^i
    let J := A.filter fun p => p%3 ≠ 1
    let P := A.filter fun p => p%3 = 1
    let W := ∏ p ∈ A, p^(r p-1)
    ∀ B ⊆ P, let F := J.prod G * ∏ p ∈ B, (p^2+p+1)
      F ∣ A.prod G ∧
      ∃ d ∈ W.divisors, sigma 1 d = F ∧
        (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) ∧
        (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p = if p ∈ B then 2 else 0) := by
  intro G J P W B hB F
  let T := J ∪ B
  let s := fun p : ℕ => if p%3 = 1 then 3 else r p
  let d := ∏ p ∈ T, p^(s p-1)
  have ht : T ⊆ A := union_subset (filter_subset _ _) (hB.trans (filter_subset _ _))
  have hb (p : ℕ) (hp : p ∈ B) : p%3 = 1 := (mem_filter.mp (hB hp)).2
  have hdis : Disjoint J B := disjoint_left.mpr fun p h h' => (mem_filter.mp h).2 (hb p h')
  have hval (p : ℕ) (hp : p ∈ T) : 1 < s p ∧ s p ≤ r p := by
    unfold s
    split
    · next h =>
      obtain ⟨k,hk⟩ := hs p (ht hp) h
      rw [hk]
      exact ⟨by decide,Nat.le_self_pow (by omega) _⟩
    exact ⟨hr p (ht hp),le_rfl⟩
  obtain ⟨hw,hwA,hwr,_⟩ := seed_product A r ha hr
  obtain ⟨hd,hdT,hds,hsg⟩ := seed_product T s (fun p hp => ha p (ht hp))
    (fun p hp => (hval p hp).1)
  have he : (∏ p ∈ T, ∑ i ∈ range (s p), p^i) = F := by
    unfold T F
    rw [prod_union hdis]
    congr 1
    · exact prod_congr rfl fun p hp => by rw [show s p = r p from if_neg (mem_filter.mp hp).2]
    · apply prod_congr rfl
      intro p hp
      rw [show s p = 3 from if_pos (hb p hp)]
      simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one]
      ring
  refine ⟨?_, d, Nat.mem_divisors.mpr ⟨?_, hw⟩, hsg.trans he,?_,?_⟩
  · rw [← he]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ G ht)
    apply prod_dvd_prod_of_dvd
    intro p hp
    unfold G s
    split
    · next h =>
      obtain ⟨k,hk⟩ := hs p (ht hp) h
      rw [hk,triple_blocks (ha p (ht hp)).one_lt]
      have h3 : ∑ i ∈ range 3, p^i = p^2+p+1 := by
        simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one]
        ring
      rw [h3]
      exact dvd_mul_right _ _
    exact dvd_refl _
  · refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun p => p^(r p-1)) ht)
    apply prod_dvd_prod_of_dvd
    intro p hp
    exact pow_dvd_pow p (Nat.sub_le_sub_right (hval p hp).2 1)
  · intro p hp hn
    have hpa : p ∈ A := hwA ▸ hp
    have hpt : p ∈ T := mem_union_left _ (mem_filter.mpr ⟨hpa,hn⟩)
    exact Nat.succ.inj ((hds p hpt).trans ((if_neg hn).trans (hwr p hpa).symm))
  · intro p hwP hp
    split
    · next h =>
      have he' := hds p (mem_union_right J h)
      rw [show s p = 3 from if_pos hp] at he'
      exact Nat.succ.inj he'
    · next h =>
      apply Nat.factorization_eq_zero_of_not_dvd
      intro he'
      have htt : p ∈ T := hdT ▸ Nat.mem_primeFactors.mpr
        ⟨ha p (by rw [← hwA]; exact hwP),he',hd⟩
      exact (mem_filter.mp ((mem_union.mp htt).resolve_right h)).2 hp

lemma mandatory_large {B : Finset ℕ} {U q : ℕ} (hU : U ≠ 0)
    (hB : ∀ p ∈ B, p%3 = 1) (hq : Nat.Prime q) (hr : q%3 = 1) :
    let F := U * ∏ p ∈ B, (p^2+p+1)
    let L := U * ∏ p ∈ B.filter (fun p => 3*q ≤ 2*p), (p^2+p+1)
    q^(F.factorization q - 1) ∣ L := by
  intro F L
  let S := B.filter fun p => 3*q ≤ 2*p
  let G := fun p : ℕ => p^2+p+1
  have hs : S ⊆ B := filter_subset _ _
  have hlow (p : ℕ) (h : p ∈ B \ S) : 2*p < 3*q := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    exact lt_of_not_ge fun h' => hn (mem_filter.mpr ⟨h,h'⟩)
  have hsmall : ∑ p ∈ B \ S, (G p).factorization q ≤ 1 := by
    by_cases hex : ∃ p ∈ B \ S, q ∣ G p
    · obtain ⟨p,hp,hd⟩ := hex
      have hp3 := hB p (mem_sdiff.mp hp).1
      rw [sum_eq_single_of_mem p hp]
      · exact small_square_bound hq hr hp3 (hlow p hp)
      intro y hy hne
      exact Nat.factorization_eq_zero_of_not_dvd fun hd' => hne
        (collision_bound hq hr (hB y (mem_sdiff.mp hy).1) hp3 (hlow y hy) (hlow p hp) hd' hd)
    rw [sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd
      (fun h => hex ⟨p,hp,h⟩))]
    decide
  have hpos (T : Finset ℕ) : (U*T.prod G).factorization q =
      U.factorization q + ∑ p ∈ T, (G p).factorization q := by
    have hn (p : ℕ) (_ : p ∈ T) : G p ≠ 0 := Nat.succ_ne_zero _
    rw [Nat.factorization_mul hU (prod_ne_zero_iff.mpr hn), Finsupp.add_apply,
      Nat.factorization_prod hn, Finsupp.finsetSum_apply]
  have hle : F.factorization q - 1 ≤ L.factorization q := by
    change (U*B.prod G).factorization q - 1 ≤ (U*S.prod G).factorization q
    rw [hpos,hpos]
    have := sum_sdiff hs (f := fun p => (G p).factorization q)
    omega
  exact (pow_dvd_pow q hle).trans (Nat.ordProj_dvd _ _)

lemma first_count {B : Finset ℕ} {U : ℕ} (hU : U ≠ 0) (hz : U.factorization 3 = 0)
    (hb : ∀ p ∈ B, Nat.Prime p ∧ p%3 = 1) :
    (U * ∏ p ∈ B, (p^2+p+1)).factorization 3 = B.card := by
  have hn (p : ℕ) (_ : p ∈ B) : p^2+p+1 ≠ 0 := Nat.succ_ne_zero _
  rw [Nat.factorization_mul hU (prod_ne_zero_iff.mpr hn), Finsupp.add_apply, hz, zero_add,
    Nat.factorization_prod hn, Finsupp.finsetSum_apply]
  calc
    _ = ∑ _p ∈ B, (1:ℕ) := sum_congr rfl fun p hp =>
      phi_three (hb p hp).1.one_lt (hb p hp).2
    _ = _ := by simp

lemma layers_count {A : Finset ℕ} {r : ℕ → ℕ} (ha : ∀ p ∈ A, Nat.Prime p)
    (hr : ∀ p ∈ A, 1 < r p) (k : ℕ → ℕ)
    (hs : ∀ p ∈ A, p%3 = 1 → r p = 3^(k p+1))
    (ho : ∀ p ∈ A, p%3 ≠ 1 → Odd (r p)) :
    let G := fun p => ∑ i ∈ range (r p), p^i
    let P := A.filter fun p => p%3 = 1
    (A.prod G).factorization 3 = P.card + ∑ p ∈ P, k p := by
  intro G P
  have hn (p : ℕ) (hp : p ∈ A) : G p ≠ 0 := (sum_pos
    (fun i _ => pow_pos (ha p hp).pos _) ⟨0,mem_range.mpr (by have := hr p hp; omega)⟩).ne'
  rw [Nat.factorization_prod hn,Finsupp.finsetSum_apply]
  calc
    _ = ∑ p ∈ P, (G p).factorization 3 := by
      symm
      apply sum_subset (show P ⊆ A from filter_subset _ _)
      intro p hp hnp
      have h : p%3 ≠ 1 := fun h => hnp (mem_filter.mpr ⟨hp,h⟩)
      obtain ⟨i,hi⟩ := ho p hp h
      unfold G
      rw [hi,local_three (ha p hp).one_lt,if_neg h]
    _ = ∑ p ∈ P, (1 + k p) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨h,h3⟩ := mem_filter.mp hp
      unfold G
      rw [hs p h h3,three_of_block (ha p h).one_lt h3,add_comm]
    _ = _ := by rw [sum_add_distrib]; simp

lemma split_fixed {t q c U : ℕ} {P : Finset ℕ} (hp : P.card ≤ t)
    (hP : P = c.primeFactors.filter fun p => p%3 = 1)
    (hc : c ≠ 0) (hq : q.Prime)
    (h : ∀ B ⊆ P, (U * ∏ p ∈ B, (p^2+p+1)) ∣ c*q^2) :
    let F := fun B : Finset ℕ => U * ∏ p ∈ B, (p^2+p+1)
    let grow := fun B : Finset ℕ => if t < B.card then B else
      B ∪ ((F B).primeFactors.filter fun p => p%3 = 1 ∧ p ≠ q)
    let B := grow^[t] ∅
    B ⊆ P ∧ ∀ p ∈ P, p ∉ B → ¬ q ∣ c → (F B).factorization p = 0 := by
  intro F grow B
  have hg (C : Finset ℕ) (hh : C ⊆ P) : C ⊆ grow C ∧ grow C ⊆ P := by
    have hle := (card_le_card hh).trans hp
    unfold grow
    rw [if_neg (not_lt.mpr hle)]
    refine ⟨subset_union_left,union_subset hh ?_⟩
    intro p hmem
    obtain ⟨hp',hr,hpq⟩ := mem_filter.mp hmem
    obtain ⟨pr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp'
    have hpc : p ∣ c := (pr.dvd_mul.mp (hdiv.trans (h C hh))).resolve_right
      (fun he => diff_prime hq pr hpq (pr.dvd_of_dvd_pow he))
    rw [hP]
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hpc,hc⟩,hr⟩
  obtain ⟨hB,he⟩ := reach_fixed hg t hp
  refine ⟨hB,?_⟩
  intro p hpm hn hnq
  have hpm' : p ∈ c.primeFactors.filter (fun p => p%3 = 1) := hP ▸ hpm
  obtain ⟨hpc,hr⟩ := mem_filter.mp hpm'
  have hpq : p ≠ q := fun heq => hnq (heq ▸ Nat.dvd_of_mem_primeFactors hpc)
  by_contra hne
  have hmem : p ∈ (F B).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hpc, Nat.dvd_of_factorization_pos hne,
      by intro h0; rw [h0] at hne; simp at hne⟩
  have hae : p ∈ grow B := by
    unfold grow
    rw [if_neg (not_lt.mpr ((card_le_card hB).trans hp))]
    exact mem_union_right _ (mem_filter.mpr ⟨hmem,hr,hpq⟩)
  change grow B = B at he
  rw [he] at hae
  exact hn hae

set_option maxHeartbeats 800000 in
lemma no_extra {c q U : ℕ} {B : Finset ℕ} (hnq : ¬ q ∣ c) (hU : U ≠ 0) :
    let A := c.primeFactors
    let P := A.filter fun p => p%3 = 1
    let k := fun p : ℕ => Nat.log 3 (c.factorization p)
    let r := fun p : ℕ => if p%3 = 1 then 3^(k p+1) else c.factorization p+1
    let W := ∏ p ∈ A, p^(r p-1)
    let F := U * ∏ p ∈ B, (p^2+p+1)
    B ⊆ P → W.primeFactors = A →
    (∀ p ∈ A, W.factorization p + 1 = r p) →
    c.factorization 3 = P.card + ∑ p ∈ P, k p →
    (∀ p ∈ P, p ∉ B → ¬ q ∣ c → F.factorization p = 0) →
    (B.card < c.factorization 3 → ∀ p ∈ B,
      p^2 ∣ U * ∏ z ∈ B.filter (fun z => 3*p ≤ 2*z), (z^2+z+1) →
      F.factorization p ≤ 2) →
    (∃ d ∈ W.divisors, sigma 1 d = F ∧
      (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) ∧
      (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p = if p ∈ B then 2 else 0)) →
    (∀ d ∈ W.divisors,
      (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) →
      (∀ p ∈ W.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
      (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p < W.factorization p →
        (sigma 1 d).factorization p ≤ d.factorization p) → d = W) →
    sigma 1 W = F ∧ (∀ p ∈ B, W.factorization p = 2) := by
  intro A P k r W F hB hw hv ht hout hshort hex hmin
  obtain ⟨d,hd,hdf,hfix,hds⟩ := hex
  have hbp (p : ℕ) (hp : p ∈ B) : p%3 = 1 := (mem_filter.mp (hB hp)).2
  have he : d = W := by
    apply hmin d hd hfix
    · intro p hp hr
      rw [hds p hp hr]
      split
      · exact ⟨1,rfl⟩
      exact ⟨0,rfl⟩
    intro p hp hr hlt
    have ha : p ∈ A := hw ▸ hp
    have hpm : p ∈ P := mem_filter.mpr ⟨ha,hr⟩
    rw [hdf, hds p hp hr]
    rw [hds p hp hr] at hlt
    split
    · next h =>
      rw [if_pos h] at hlt
      have hk : 0 < k p := by
        by_contra! hn
        have hx := hv p ha
        rw [show r p = 3^(k p+1) from if_pos hr, Nat.eq_zero_of_le_zero hn] at hx
        omega
      have small : B.card < c.factorization 3 := by
        have hu : k p ≤ ∑ z ∈ P, k z := single_le_sum (fun z _ => Nat.zero_le (k z)) hpm
        have := card_le_card hB
        omega
      by_contra! hgt
      have hl := mandatory_large hU hbp (Nat.prime_of_mem_primeFactors ha) hr
      have hh : p^2 ∣ U * ∏ z ∈ B.filter (fun z => 3*p ≤ 2*z), (z^2+z+1) :=
        (pow_dvd_pow p (show 2 ≤ F.factorization p-1 by omega)).trans hl
      exact hgt.not_ge (hshort small p h hh)
    · next hn => exact (hout p hpm hn hnq).le
  rw [he] at hdf hds
  refine ⟨hdf, fun p hp => ?_⟩
  have hp' : p ∈ W.primeFactors := by rw [hw]; exact (mem_filter.mp (hB hp)).1
  exact (hds p hp' (hbp p hp)).trans (if_pos hp)

lemma seed_implication {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : b.Prime)
    (hb2 : b%3 = 2) (hd : b ∣ ∑ i ∈ range a, 3^i)
    (hs : ¬ b^2 ∣ ∑ i ∈ range a, 3^i)
    (hE : let D := ∑ i ∈ range m, 3^i
          ∀ p ∈ D.primeFactors.filter (fun p => p%3 = 2), ∃ k : ℕ, D.factorization p+1 = 3^k)
    (ham : a ∣ m) : b ∣ m := by
  obtain ⟨k,rfl⟩ := ham
  let x := ∑ i ∈ range a, 3^i
  let y := ∑ i ∈ range k, ((3:ℕ)^a)^i
  have hx : x ≠ 0 := (sum_pos (fun _ _ => pow_pos (by decide : 0 < (3:ℕ)) _)
    ⟨0,mem_range.mpr ha⟩).ne'
  have hy : y ≠ 0 := (sum_pos (fun _ _ => pow_pos (pow_pos (by decide : 0 < (3:ℕ)) a) _)
    ⟨0,mem_range.mpr (Nat.pos_of_mul_pos_left hm)⟩).ne'
  have hm' : (∑ i ∈ range (a*k), 3^i) = x*y :=
    OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1.compose_blocks (by decide) ha
  change ∀ p ∈ (∑ i ∈ range (a*k), (3:ℕ)^i).primeFactors.filter (fun p => p%3 = 2),
    ∃ j : ℕ, (∑ i ∈ range (a*k), (3:ℕ)^i).factorization p + 1 = 3^j at hE
  rw [hm'] at hE
  obtain ⟨j,hj⟩ := hE b (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hb,dvd_mul_of_dvd_left hd y,mul_ne_zero hx hy⟩,hb2⟩)
  rw [Nat.factorization_mul hx hy,Finsupp.add_apply] at hj
  have h1 : 0 < x.factorization b := hb.factorization_pos_of_dvd hx hd
  have h2 : x.factorization b < 2 := by
    by_contra! he
    exact hs ((pow_dvd_pow b he).trans (Nat.ordProj_dvd x b))
  have hby : b ∣ y := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hj
    cases j with
    | zero => simp at hj; omega
    | succ j => rw [pow_succ] at hj; omega
  have hx1 : ((3:ℕ) : ZMod b)^a = 1 := by
    have hx0 : (x : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ b).mpr hd
    have hid : x*2+1 = (3:ℕ)^a := geom_sum_mul_add (2:ℕ) a
    rw [← Nat.cast_pow, ← hid,Nat.cast_add,Nat.cast_mul,hx0]
    simp
  have hh : (y : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ b).mpr hby
  unfold y at hh
  rw [Nat.cast_sum] at hh
  simp only [Nat.cast_pow,hx1,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff k b).mp hh) _

lemma rep_three (a : ℕ) : (∑ i ∈ range a, (3:ℕ)^i) = (3^a - 1)/2 := by
  have h : (∑ i ∈ range a, (3:ℕ)^i)*2+1 = (3:ℕ)^a := geom_sum_mul_add (2:ℕ) a
  omega

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
lemma constraints {t : ℕ} :
    let D := ∑ i ∈ range (t+1), (3:ℕ)^i
    let E := D.primeFactors.filter fun p => p%3 = 2
    (∀ p ∈ E, ∃ k : ℕ, D.factorization p+1 = 3^k) →
    (11 ∣ t+1 → 23 ∣ t+1) ∧ (17 ∣ t+1 → 1871 ∣ t+1) ∧
    (23 ∣ t+1 → 47 ∣ t+1) ∧ (25 ∣ t+1 → 8951 ∣ t+1) ∧
    (29 ∣ t+1 → 59 ∣ t+1) ∧ (31 ∣ t+1 → 683 ∣ t+1) ∧
    (35 ∣ t+1 → 71 ∣ t+1) ∧ (37 ∣ t+1 → 13097927 ∣ t+1) ∧
    (41 ∣ t+1 → 83 ∣ t+1) ∧ (43 ∣ t+1 → 431 ∣ t+1) ∧
    (47 ∣ t+1 → 1223 ∣ t+1) ∧ (49 ∣ t+1 → 491 ∣ t+1) ∧
    (53 ∣ t+1 → 107 ∣ t+1) := by
  intro D E hE
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    refine seed_implication (Nat.succ_pos t) ?_ ?_ ?_ ?_ ?_ hE
    all_goals try rw [rep_three]
    all_goals norm_num

lemma tree_bound {P : Finset ℕ} {q D : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ D → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P)
    (l : List ℕ)
    (hl : (∀ p ∈ l, Nat.Prime p) ∧ l.Nodup ∧ ∀ p ∈ l, p%3 = 1 ∧
      (p ∣ D ∨ ∃ x ∈ l.take (l.idxOf p), p ∣ x^2+x+1))
    (hne : q ∉ l) : l.length ≤ P.card := by
  have aux (n : ℕ) (p : ℕ) (hp : p ∈ l) (hi : l.idxOf p < n) : p ∈ P := by
    induction n generalizing p with
    | zero => omega
    | succ n ih =>
      have pr := hl.1 p hp
      obtain ⟨h3,h⟩ := hl.2.2 p hp
      have hq : p ≠ q := fun hh => hne (hh ▸ hp)
      rcases h with hd | ⟨x,hx,hd⟩
      · exact hr p pr h3 hq hd
      have lt : l.idxOf x < l.idxOf p := by
        have ha := List.idxOf_append_of_mem (l₂:=l.drop (l.idxOf p)) hx
        rw [List.take_append_drop] at ha
        rw [ha]
        exact (List.idxOf_lt_length_of_mem hx).trans_le (List.length_take_le ..)
      exact he _ (ih x (List.mem_of_mem_take hx) (by omega)) _ pr h3 hq hd
  rw [← List.toFinset_card_of_nodup hl.2.1]
  exact card_le_card (fun p hp => aux _ p (List.mem_toFinset.mp hp) (Nat.lt_succ_self _))

lemma fold_power (p a : ℕ) (l : List ℕ) :
    (a : ZMod p)^(l.foldl (fun x i => 2*x+i) 0) =
    ((l.foldl (fun x i => x^2*a^i%p) 1 : ℕ) : ZMod p) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pow_add, pow_mul',
      ih, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow]


set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
lemma long_prime : Nat.Prime 3737657091169 := by
  have test (e : ℕ) (l : List ℕ) (he : e = l.foldl (fun x i => 2*x+i) 0) :
      (((37:ℕ) : ZMod 3737657091169)^e = 1) ↔
        (l.foldl (fun x i => x^2*37^i%3737657091169) 1 : ℕ) % 3737657091169 = 1%3737657091169 := by
    rw [he,fold_power,← (ZMod.val_injective 3737657091169).eq_iff,
      ZMod.val_natCast,ZMod.val_one_eq_one_mod]
  apply lucas_primality _ ((37:ℕ) : ZMod 3737657091169)
  · exact (test 3737657091168 [1,1,0,1,1,0,0,1,1,0,0,0,1,1,1,1,0,1,1,0,1,1,1,0,0,1,0,0,1,0,0,1,0,0,0,1,1,0,0,0,0,0] (by decide +kernel)).mpr (by decide +kernel)
  intro p hp hd
  have hd' : p ∣ 2*3*7*11*13*19*151*4519 := hp.dvd_of_dvd_pow
    (show p ∣ (2*3*7*11*13*19*151*4519)^5 from hd.trans (by decide +kernel))
  simp only [hp.dvd_mul,(by norm_num : Nat.Prime 2).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 3).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 7).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 11).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 13).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 19).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 151).dvd_iff_eq hp.ne_one,
    (by norm_num : Nat.Prime 4519).dvd_iff_eq hp.ne_one] at hd'
  rcases hd' with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact (test 1868828545584 [1,1,0,1,1,0,0,1,1,0,0,0,1,1,1,1,0,1,1,0,1,1,1,0,0,1,0,0,1,0,0,1,0,0,0,1,1,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 1245885697056 [1,0,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,1,0,0,1,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 533951013024 [1,1,1,1,1,0,0,0,1,0,1,0,0,0,1,1,1,1,1,0,1,0,1,1,1,1,0,0,0,0,0,1,0,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 339787008288 [1,0,0,1,1,1,1,0,0,0,1,1,1,0,0,1,1,1,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 287512083936 [1,0,0,0,0,1,0,1,1,1,1,0,0,0,1,0,0,0,0,1,1,1,0,0,0,1,1,1,1,0,1,1,1,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 196718794272 [1,0,1,1,0,1,1,1,0,0,1,1,0,1,0,1,0,1,1,0,1,0,1,0,0,1,0,1,1,0,0,0,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 24752695968 [1,0,1,1,1,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)
  · exact (test 827098272 [1,1,0,0,0,1,0,1,0,0,1,1,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0,0,0] (by decide +kernel)).not.mpr (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma trees_14 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 954202249 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    15 ≤ P.card := by
  let L : List ℕ := [13,61,97,3169,4561,7,37,67,31,331,439,5233,42073,409,55897]
  let R : List ℕ := [19,127,5419,313,181,79,43,139,499,109,571,103,151,631,307]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by norm_num,by decide +kernel⟩) hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma trees_18 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 581130733 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    19 ≤ P.card := by
  let L : List ℕ := [1597,43,73,271,631,307,433,37,7,19,67,31,127,331,733,1693,13,61,97]
  let R : List ℕ := [363889,193,1063,1783,829,211,1087,199,283,367,1279,229,181,79,139,499,109,571,103]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by norm_num,by decide +kernel⟩) hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma trees_20 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 5230176601 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    21 ≤ P.card := by
  let L : List ℕ := [13,61,97,3169,3348577,3737657091169,181,79,7,19,43,127,139,499,109,571,103,151,631,307,433]
  let R : List ℕ := [1093,398581,1621,9631,204781,67,31,331,5233,42073,409,55897,937,75931,787,37,158791,229,292969,163,2823283]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by simp only [List.forall_mem_cons,long_prime]; norm_num,by decide +kernel⟩) hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma trees_26 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 3812798742493 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    27 ≤ P.card := by
  let L : List ℕ := [109,7,19,127,571,103,151,757,1093,3571,139,181,79,43,499,631,307,733,5419,31,313,331,1009,37,67,5233,9181]
  let R : List ℕ := [13,61,97,433,1693,487,3169,8209,241,11317,19441,619,6733,877,907,991,277,193,1783,829,211,1087,199,283,73,367,1279]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by norm_num,by decide +kernel⟩) hq

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
lemma trees_38 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 2026277576509488133 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    39 ≤ P.card := by
  let L : List ℕ := [13,61,97,313,181,79,7,19,43,127,139,499,109,571,103,151,631,307,433,37,67,31,331,733,1093,1693,487,3169,3571,5233,5419,1009,9181,1423,9439,11317,42073,409,55897]
  let R : List ℕ := [6553,283,73,367,1801,3463,7333,41983,751,1531,26893,811,1759,7759,28549,199,397,1699,2389,2803,13267,7669,41149,50587,65551,75703,154543,797161,2619871,157,8269,3256411,1543,63781,2539,5869,2383,12541,576151]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by norm_num,by decide +kernel⟩) hq

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
lemma trees_44 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 1477156353275416849321 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    45 ≤ P.card := by
  let L : List ℕ := [13,61,97,181,79,7,19,43,127,139,499,109,571,103,151,631,307,433,37,67,31,331,733,1093,1693,487,3169,3571,5233,5419,313,1009,9181,1423,9439,11317,42073,409,55897,937,75931,787,96493,158791,229]
  let R : List ℕ := [757,1621,4561,439,9631,14713,204781,927001,24223,13633,163,4177,14347,1747,135283,1231,1051,145417,283,73,367,601,1801,3463,9277,997,823,751,4111,3259,26893,811,1759,7759,28549,199,397,1699,2389,2803,13267,7669,38917,41443,1453]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by norm_num,by decide +kernel⟩) hq

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
lemma trees_56 {P : Finset ℕ} {q : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ 785021449541040805820267281 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    57 ≤ P.card := by
  let L : List ℕ := [13,61,97,1597,43,73,271,631,307,433,37,7,19,67,31,127,331,733,1693,151,487,1093,1801,3169,5233,5419,313,181,79,139,499,109,571,103,1009,3571,9181,1423,9439,11317,24571,42073,409,55897,937,75931,787,96493,154543,158791,292969,163,398581,1621,9631,204781,2823283]
  let R : List ℕ := [229,248749,350731,1129,769,6367,17713,2347,397,661,1699,2389,2803,44563,145861,363889,193,1063,1783,829,211,1087,199,283,367,1279,2383,3463,12541,13267,7669,65551,75703,215143,377011,576151,104677,151009,6067,29137,2619871,157,8269,3256411,1543,63781,2539,5869,2149687,373,463,3769,2287,91801,146221,174169,534811]
  have hdis : ∀ p ∈ L, p ∉ R := by unfold L R; decide +kernel
  by_cases hq : q ∈ L
  · exact tree_bound hr he R (by unfold R; exact ⟨by norm_num,by decide +kernel⟩) (hdis q hq)
  exact tree_bound hr he L (by unfold L; exact ⟨by norm_num,by decide +kernel⟩) hq

set_option maxHeartbeats 900000 in
lemma next_prefix {P : Finset ℕ} {q t : ℕ}
    (hn : P.card ≤ t) (ht : 28 ≤ t) (ho : Even t)
    (h11 : 11 ∣ t+1 → 23 ∣ t+1)
    (h17 : 17 ∣ t+1 → 1871 ∣ t+1)
    (h29 : 29 ∣ t+1 → 59 ∣ t+1)
    (h31 : 31 ∣ t+1 → 683 ∣ t+1)
    (h35 : 35 ∣ t+1 → 71 ∣ t+1)
    (h37 : 37 ∣ t+1 → 13097927 ∣ t+1)
    (h41 : 41 ∣ t+1 → 83 ∣ t+1)
    (h43 : 43 ∣ t+1 → 431 ∣ t+1)
    (h47 : 47 ∣ t+1 → 1223 ∣ t+1)
    (h49 : 49 ∣ t+1 → 491 ∣ t+1)
    (h53 : 53 ∣ t+1 → 107 ∣ t+1)
    (hr : ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ (3^(t+1)-1)/2 → p ∈ P)
    (he : ∀ x ∈ P, ∀ p : ℕ, p.Prime → p%3 = 1 → p ≠ q → p ∣ x^2+x+1 → p ∈ P) :
    58 ≤ t := by
  by_contra! hb
  obtain ⟨i,hi⟩ := ho
  have cases : t = 28 ∨ t = 30 ∨ t = 32 ∨ t = 34 ∨ t = 36 ∨ t = 38 ∨ t = 40 ∨ t = 42 ∨ t = 44 ∨ t = 46 ∨ t = 48 ∨ t = 50 ∨ t = 52 ∨ t = 54 ∨ t = 56 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact (by decide : ¬59 ∣ 28+1) (h ▸ h29 (by rw [h]))
  · exact (by decide : ¬683 ∣ 30+1) (h ▸ h31 (by rw [h]))
  · exact (by decide : ¬23 ∣ 32+1) (h ▸ h11 (by rw [h]; decide))
  · exact (by decide : ¬71 ∣ 34+1) (h ▸ h35 (by rw [h]))
  · exact (by decide : ¬13097927 ∣ 36+1) (h ▸ h37 (by rw [h]))
  · rw [h] at hr
    have := trees_38 hr he
    omega
  · exact (by decide : ¬83 ∣ 40+1) (h ▸ h41 (by rw [h]))
  · exact (by decide : ¬431 ∣ 42+1) (h ▸ h43 (by rw [h]))
  · rw [h] at hr
    have := trees_44 hr he
    omega
  · exact (by decide : ¬1223 ∣ 46+1) (h ▸ h47 (by rw [h]))
  · exact (by decide : ¬491 ∣ 48+1) (h ▸ h49 (by rw [h]))
  · exact (by decide : ¬1871 ∣ 50+1) (h ▸ h17 (by rw [h]; decide))
  · exact (by decide : ¬107 ∣ 52+1) (h ▸ h53 (by rw [h]))
  · exact (by decide : ¬23 ∣ 54+1) (h ▸ h11 (by rw [h]; decide))
  · rw [h] at hr
    have := trees_56 hr he
    omega

set_option maxHeartbeats 500000 in
lemma prefix_bound {c q t : ℕ} {P : Finset ℕ}
    (hc : c ≠ 0) (hq : q.Prime) (hP : P = c.primeFactors.filter fun p => p%3 = 1)
    (hn : P.card ≤ t) (ht : 14 ≤ t) (ho : Even t)
    (h11 : 11 ∣ t+1 → 23 ∣ t+1)
    (h17 : 17 ∣ t+1 → 1871 ∣ t+1)
    (h23 : 23 ∣ t+1 → 47 ∣ t+1)
    (h25 : 25 ∣ t+1 → 8951 ∣ t+1)
    (h29 : 29 ∣ t+1 → 59 ∣ t+1)
    (h31 : 31 ∣ t+1 → 683 ∣ t+1)
    (h35 : 35 ∣ t+1 → 71 ∣ t+1)
    (h37 : 37 ∣ t+1 → 13097927 ∣ t+1)
    (h41 : 41 ∣ t+1 → 83 ∣ t+1)
    (h43 : 43 ∣ t+1 → 431 ∣ t+1)
    (h47 : 47 ∣ t+1 → 1223 ∣ t+1)
    (h49 : 49 ∣ t+1 → 491 ∣ t+1)
    (h53 : 53 ∣ t+1 → 107 ∣ t+1) :
    let D := ∑ i ∈ range (t+1), (3:ℕ)^i
    let E := D.primeFactors.filter fun p => p%3 = 2
    let U := D * ∏ p ∈ E, ∑ i ∈ range (D.factorization p+1), p^i
    (∀ p ∈ E, ∃ k : ℕ, D.factorization p+1 = 3^k) →
    (∀ B ⊆ P, (U * ∏ p ∈ B, (p^2+p+1)) ∣ c*q^2) → 58 ≤ t := by
  intro D E U hE hdiv
  have hU : U ∣ c*q^2 := by simpa using hdiv ∅ (empty_subset _)
  have hD : D ∣ c*q^2 := dvd_trans (dvd_mul_right D _) hU
  have get (p : ℕ) (hp : p.Prime) (h3 : p%3 = 1) (hpq : p ≠ q)
      (hd : p ∣ c*q^2) : p ∈ P := by
    have hc' : p ∣ c := (hp.dvd_mul.mp hd).resolve_right
      (fun h => diff_prime hq hp hpq (hp.dvd_of_dvd_pow h))
    rw [hP]
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hc',hc⟩,h3⟩
  have edge (x : ℕ) (hx : x ∈ P) (p : ℕ) (hp : p.Prime) (h3 : p%3 = 1)
      (hpq : p ≠ q) (hd : p ∣ x^2+x+1) : p ∈ P := by
    have h := hdiv {x} (singleton_subset_iff.mpr hx)
    rw [prod_singleton] at h
    exact get p hp h3 hpq ((dvd_mul_of_dvd_right hd U).trans h)
  have small (d : ℕ) (h : d ∣ c*q^2) (p : ℕ) (hp : p.Prime)
      (h3 : p%3 = 1) (hpq : p ≠ q) (hd : p ∣ d) : p ∈ P :=
    get p hp h3 hpq (hd.trans h)
  by_cases lo : 28 ≤ t
  · have hraw : (3^(t+1)-1)/2 ∣ c*q^2 := by rw [← rep_three]; exact hD
    exact next_prefix hn lo ho h11 h17 h29 h31 h35 h37 h41 h43 h47 h49 h53
      (small _ hraw) edge
  exfalso
  obtain ⟨i,hi⟩ := ho
  have hcases : t = 14 ∨ t = 16 ∨ t = 18 ∨ t = 20 ∨ t = 22 ∨ t = 24 ∨ t = 26 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · have hd : D = 7174453 := by unfold D; rw [h,rep_three]; norm_num
    have h11 : 11 ∈ E := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨by norm_num,by rw [hd]; decide,by rw [hd]; decide⟩,by decide⟩
    obtain ⟨k,hk⟩ := hE 11 h11
    have hv : 0 < D.factorization 11 :=
      (by norm_num : Nat.Prime 11).factorization_pos_of_dvd (by rw [hd]; decide) (by rw [hd]; decide)
    have hh : 133 ∣ ∑ i ∈ range (D.factorization 11+1), (11:ℕ)^i := by
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        rw [hk,triple_blocks (by decide : 1 < (11:ℕ))]
        exact dvd_mul_right _ _
    have hp : 954202249 ∣ c*q^2 := by
      have h0 := hh.trans (dvd_prod_of_mem (fun p => ∑ i ∈ range (D.factorization p+1), p^i) h11)
      have hh' : D*133 ∣ c*q^2 := (Nat.mul_dvd_mul_left D h0).trans hU
      rw [hd] at hh'
      exact hh'
    have := trees_14 (small _ hp) edge
    omega
  · exact (by decide : ¬1871 ∣ 16+1) (h ▸ h17 (by rw [h]))
  · have hd : D = 581130733 := by unfold D; rw [h,rep_three]; norm_num
    rw [hd] at hD
    have := trees_18 (small _ hD) edge
    omega
  · have hd : D = 5230176601 := by unfold D; rw [h,rep_three]; norm_num
    rw [hd] at hD
    have := trees_20 (small _ hD) edge
    omega
  · exact (by decide : ¬47 ∣ 22+1) (h ▸ h23 (by rw [h]))
  · exact (by decide : ¬8951 ∣ 24+1) (h ▸ h25 (by rw [h]))
  · have hd : D = 3812798742493 := by unfold D; rw [h,rep_three]; norm_num
    rw [hd] at hD
    have := trees_26 (small _ hD) edge
    omega

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hc ht ho A hi r G S n _hn hn hd q hq hqr hnq _hcost _L _hL W hmin he
  let t := c.factorization 3
  let D := ∑ i ∈ range (t+1), (3:ℕ)^i
  let E := D.primeFactors.filter fun p => p%3 = 2
  let U := D * ∏ p ∈ E, ∑ i ∈ range (D.factorization p+1), p^i
  let P := A.filter fun p => p%3 = 1
  let J := A.filter fun p => p%3 ≠ 1
  let k := fun p : ℕ => Nat.log 3 (c.factorization p)
  have heq : S = c*q^2 := by rw [← he]; exact (Nat.mul_div_cancel' hd).symm
  have ht0 : 0 < c.factorization 3 := by omega
  have hf := fixed_seed_val hc ht0 hi hq hqr heq
  obtain ⟨hE,hU,hz,hu⟩ := seed_identity hc ht0 ho hi hf
  have hu' : U = J.prod G := by
    change U = ∏ p ∈ J, ∑ i ∈ range (c.factorization p+1), p^i at hu
    rw [hu]
    apply prod_congr rfl
    intro p hp
    have hr : r p = c.factorization p+1 := if_neg (mem_filter.mp hp).2
    unfold G
    rw [hr]
  have ha (p : ℕ) (hp : p ∈ A) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hr (p : ℕ) (hp : p ∈ A) : 1 < r p := by
    have hh := (ha p hp).factorization_pos_of_dvd hc (Nat.dvd_of_mem_primeFactors hp)
    unfold r
    split
    · exact Nat.one_lt_pow (by omega) (by decide)
    omega
  have hs (p : ℕ) (_ : p ∈ A) (hp3 : p%3 = 1) : r p = 3^(k p+1) := if_pos hp3
  have hodd (p : ℕ) (hp : p ∈ A) (hp3 : p%3 ≠ 1) : Odd (r p) := by
    rw [show r p = c.factorization p+1 from if_neg hp3]
    by_cases hh : p = 3
    · subst p
      obtain ⟨i,hh⟩ := ho
      exact ⟨i,by omega⟩
    have hn0 : p%3 ≠ 0 := fun h =>
      diff_prime (ha p hp) Nat.prime_three (Ne.symm hh) (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨i,hi⟩ := hi p hp (by omega)
    rw [hi]
    exact (by decide : Odd (3:ℕ)).pow
  have hcnt : t = P.card + ∑ p ∈ P, k p := by
    have h := layers_count ha hr k hs hodd
    change S.factorization 3 = P.card + ∑ p ∈ P, k p at h
    have h3q : ¬ 3 ∣ q^2 := fun h => (show ¬ 3 ∣ q by omega) (Nat.prime_three.dvd_of_dvd_pow h)
    rw [heq,Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3q,add_zero] at h
    exact h
  let F := fun B : Finset ℕ => U * ∏ p ∈ B, (p^2+p+1)
  let grow := fun B : Finset ℕ => if t < B.card then B else
    B ∪ ((F B).primeFactors.filter fun p => p%3 = 1 ∧ p ≠ q)
  let B := grow^[t] ∅
  have cut := cut_state ha hr (fun p hp h => ⟨k p,hs p hp h⟩)
  have hdiv (C : Finset ℕ) (hC : C ⊆ P) : F C ∣ c*q^2 := by
    unfold F
    rw [hu',← heq]
    exact (cut C hC).1
  obtain ⟨hB,hout⟩ := split_fixed (P:=P) (t:=t) (U:=U) hn rfl hc hq hdiv
  obtain ⟨ha11,ha17,ha23,ha25,ha29,ha31,ha35,ha37,ha41,ha43,ha47,ha49,ha53⟩ := constraints (t:=t) hE
  have hlow : 58 ≤ t := prefix_bound hc hq (P:=P) (t:=t) rfl hn ht ho
    ha11 ha17 ha23 ha25 ha29 ha31 ha35 ha37 ha41 ha43 ha47 ha49 ha53 hE hdiv
  have hshort := h1 t hlow ho ha11 ha17 ha23 ha25 ha29 ha31 ha35 ha37 ha41 ha43 ha47 ha49 ha53 hE q hq hqr
  have hfull := h2 t hlow ho ha11 ha17 ha23 ha25 ha29 ha31 ha35 ha37 ha41 ha43 ha47 ha49 ha53 hE q hq hqr
  obtain ⟨_,hw,hv,hwS⟩ := seed_product A r ha hr
  have hex : ∃ d ∈ W.divisors, sigma 1 d = F B ∧
      (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) ∧
      (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p = if p ∈ B then 2 else 0) := by
    have hFB : F B = J.prod G * ∏ p ∈ B, (p^2+p+1) := by unfold F; rw [hu']
    rw [hFB]
    exact (cut B hB).2
  obtain ⟨hwe,hw2⟩ := no_extra (B:=B) hnq hU hB hw hv hcnt hout hshort hex hmin
  have hfe : F B = c*q^2 := hwe.symm.trans (hwS.trans heq)
  have hbp (p : ℕ) (hp : p ∈ B) : Nat.Prime p ∧ p%3 = 1 :=
    ⟨ha p (mem_filter.mp (hB hp)).1,(mem_filter.mp (hB hp)).2⟩
  have hbc : B.card = t := by
    have h := first_count hU hz hbp
    change (F B).factorization 3 = B.card at h
    have h3q : ¬ 3 ∣ q^2 := fun h => (show ¬ 3 ∣ q by omega) (Nat.prime_three.dvd_of_dvd_pow h)
    rw [hfe,Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3q,add_zero] at h
    exact h.symm
  have hlocal (p : ℕ) (hp : p ∈ B) : (F B).factorization p ≤ 2 := by
    have hpa := (mem_filter.mp (hB hp)).1
    have hpq : ¬ p ∣ q^2 := fun h => diff_prime hq (ha p hpa)
      (by intro hp'; exact hnq (hp' ▸ Nat.dvd_of_mem_primeFactors hpa))
      ((ha p hpa).dvd_of_dvd_pow h)
    rw [hfe,Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpq,add_zero]
    have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (c.factorization p)
    have hvp := hv p hpa
    rw [hw2 p hp,hs p hpa (hbp p hp).2] at hvp
    exact Nat.le_of_lt_succ (hl.trans_eq hvp.symm)
  have hval : (F B).factorization q = 2 := by
    rw [hfe,Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnq,Nat.factorization_pow_self hq,zero_add]
  have hlarge := mandatory_large hU (fun p hp => (hbp p hp).2) hq hqr
  dsimp only at hlarge
  unfold F at hval
  rw [hval,show 2-1 = (1:ℕ) by decide,pow_one] at hlarge
  exact hfull hbc hlocal hlarge hval

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

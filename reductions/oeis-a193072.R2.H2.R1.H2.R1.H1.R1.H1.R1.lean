import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

-- Uses the descending factors of the parent reduction by @MonMothma1ABY.
-- The earlier note 3356235 by @MonMothma1ABY suggested separating
-- vertices where the product of the descending factors exceeds the input.

/- A single descending chain. Write a(p) for the number of children
minus one. Only the case in which the first edge loses less than
4*a(m)/3 units of integer log base 9 is left here. The first child
product must also exceed m. The test for excluded small factors uses
only the chain and two generations below each of its vertices. -/
def H1 : Prop :=
  ∀ (m q : ℕ) (l : List ℕ),
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    (m :: q :: l).IsChain (fun p q => q ∈ K p) →
    (∀ p ∈ m :: q :: l, 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty) →
    (∀ p ∈ m :: q :: l, ∀ x ∈ insert p (K p ∪ (K p).biUnion K),
       ∀ t ∈ (h x).primeFactors, 243 ≤ t) →
    m < (∏ r ∈ K m, r) →
    3*(Nat.log 9 m - Nat.log 9 q) < 4*((K m).card-1) →
    4 * ((m :: q :: l).map (fun p => (K p).card-1)).sum ≤ 3 * (Nat.log 9 m - 1)

/- A separate estimate for competing paths. S need not be closed.
A/G is the product of the primes in S that occur in none of the
local child products. E is the set of vertices where the child
product exceeds the input. The two restrictions involving E follow
from the terminal product estimate below.

An injective choice f on D gives disjoint paths. Each w is the
sum of the excess arities along one such path starting at p. A
member of W starts a path and has a sibling on a chosen continuation
worth at least as much. The sum measures only interactions between
different paths. In particular, a path with no competing branches
contributes zero to this estimate. -/
def H2 : Prop :=
  ∀ S : Finset ℕ,
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let V := fun p => ∏ q ∈ K p, q
    let A := ∏ p ∈ S, p
    let G := Nat.gcd A (∏ p ∈ S, V p)
    let E := S.filter fun p => p < V p
    (∀ p ∈ S, 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty) →
    (∀ p ∈ S, ∀ x ∈ insert p (K p ∪ (K p).biUnion K),
       ∀ t ∈ (h x).primeFactors, 243 ≤ t) →
    3 ≤ E.card →
    A^2 < 10*G^2*(∏ p ∈ E, (V p+p-1)/p) →
    ∀ (D : Finset ℕ) (f w : ℕ → ℕ) (W : Finset ℕ),
    D ⊆ S → Set.InjOn f (↑D) →
    (∀ p ∈ D, f p ∈ K p ∩ S) →
    (∀ p ∈ S, w p = (K p).card - 1 + if p ∈ D then w (f p) else 0) →
    W ⊆ S \ D.image f →
    (∀ q ∈ W, ∃ p ∈ D, q ∈ K p ∧ w q ≤ w (f p)) →
    8 * (∑ q ∈ W, w q * (2*S.sup w + ∑ r ∈ W.erase q, w r)) ≤
      3 * (Nat.log 9 (A / G) - 1)^2

-- The gcd tests certify the six possible terminal values below 729.
-- Use a separate test at 5 because 385 and 715 divide the sieve product.
set_option maxRecDepth 2048 in
lemma lowCheck : ∀ j : Fin 81, let i := 247 + 6*j.val
    let d := Nat.gcd i 37182145
    let e := Nat.gcd ((i^2+i+1)/3) 333622898293756793449
    (d = 1 ∨ d = i) → (Nat.gcd i 5 = 1 ∨ Nat.gcd i 5 = i) → (e = 1 ∨ e = (i^2+i+1)/3) →
    i ∈ ({271,409,421,661,673,727} : Finset ℕ) := by
  decide +kernel

-- This second table tests all vertices, including the composite output at 631.
set_option maxRecDepth 2048 in
lemma smallScreen : ∀ j : Fin 81, let i := 247 + 6*j.val
    let d := Nat.gcd i 37182145
    let n := (i^2+i+1)/3
    (d = 1 ∨ d = i) → (Nat.gcd i 5 = 1 ∨ Nat.gcd i 5 = i) →
    7 ∣ n ∨ 13 ∣ n ∨ 19 ∣ n ∨ 31 ∣ n ∨ 37 ∣ n ∨ 43 ∣ n ∨ 61 ∣ n ∨ 73 ∣ n ∨ 97 ∣ n ∨ 163 ∣ n ∨ 181 ∣ n ∨
      i = 631 ∨ i ∈ ({271,409,421,661,673,727} : Finset ℕ) := by
  decide +kernel

-- With E the sum of the other path weights, compare the mixed sum
-- both with 2*M*E and with E*(M+E). Switch estimates at M = E.
lemma cross_bound {W : Finset ℕ} {w : ℕ → ℕ} {t M : ℕ}
    (hw : ∀ q ∈ W, w q ≤ M) (hm : 4*M ≤ 3*t)
    (hx : 8 * (∑ q ∈ W, w q * (2*M + ∑ r ∈ W.erase q, w r)) ≤ 3*t^2) :
    M + ∑ q ∈ W, w q ≤ t := by
  let E := ∑ q ∈ W, w q
  have hlarge : 16*M*E ≤ 3*t^2 := by
    refine le_trans ?_ hx
    rw [show 16*M*E = 8*(E*(2*M)) by ring]
    unfold E
    rw [sum_mul]
    exact Nat.mul_le_mul_left 8 (sum_le_sum fun i hi => Nat.mul_le_mul_left _ (by omega))
  have hsmall : 8*E*(M+E) ≤ 3*t^2 := by
    refine le_trans ?_ hx
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    conv_lhs => lhs; unfold E
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have := hw i hi
    have hsum : (∑ r ∈ W.erase i, w r) + w i = E := sum_erase_add _ _ hi
    exact Nat.mul_le_mul_left _ (by omega)
  change M + E ≤ t
  by_contra! hh
  by_cases h : M ≤ E
  · nlinarith [Nat.pow_le_pow_left hh.le 2, Nat.mul_le_mul_right (M+E) h]
  · have hp : 0 < M := by omega
    zify at hm hlarge hh h hp
    nlinarith [show 0 ≤ (3*(t:ℤ)-4*M)*(2*(M:ℤ)-t) from mul_nonneg (by omega) (by omega),
      mul_lt_mul_of_pos_left hh hp]

set_option maxHeartbeats 5500000 in
lemma combine (h1 : H1) (h2 : H2) (m : ℕ) (T : Finset ℕ) :
    let z := fun p : ℕ => (p^2+p+1)/3
    m ∈ T →
    (∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1) →
    (∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ (z p).primeFactors ∧ 3*q ≤ 2*p+1) →
    (∀ p ∈ T, ∀ q ∈ (z p).primeFactors, 243 ≤ q ∧ (3*q ≤ 2*p+1 → q ∈ T)) →
    9 ^ (T.filter fun p => (z p).Prime).card ≤ m := by
  let h (p : ℕ) := (p^2+p+1)/3
  let kids (p : ℕ) := (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
  let cp (p : ℕ) := ∏ q ∈ kids p, q
  let charge (p : ℕ) := (cp p + p - 1) / p

  have growth {p : ℕ} (hp : 243 ≤ p) :
      p < h p ∧ 3*h p ≤ p^2+p+1 ∧ p^2 ≤ 3*h p := by
    unfold h
    have : 3 * (p + 1) ≤ p^2+p+1 := by nlinarith
    omega

  have cp_dvd (p : ℕ) : cp p ∣ h p :=
    (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q)
      (show kids p ⊆ (h p).primeFactors from filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd (h p))

  have cp_pos (p : ℕ) : 0 < cp p := by
    apply prod_pos
    intro q hq
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos

  have gain {p : ℕ} (hp : 243 ≤ p) :
      cp p ≤ p * charge p ∧ 1 ≤ charge p ∧ 3 * charge p ≤ p+4 := by
    have ht := growth hp
    have hi := Nat.le_of_dvd (show 0 < h p by omega) (cp_dvd p)
    have hz := cp_pos p
    unfold charge
    have hd := Nat.div_add_mod (cp p+p-1) p
    have hr := Nat.mod_lt (cp p+p-1) (show p > 0 by omega)
    have hl : cp p ≤ p * ((cp p+p-1)/p) := by omega
    refine ⟨hl,?_,?_⟩
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
    · have ht' := ht.2.1
      have huv : p * ((cp p+p-1)/p) + 1 ≤ cp p + p := by omega
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
      nlinarith

  have terminal {p : ℕ} (hp : 243 ≤ p) (ht : (h p).Prime) : kids p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hq',hb⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq') ht).mp
      (Nat.dvd_of_mem_primeFactors hq')
    have := growth hp
    omega

  have flat {p : ℕ} (hp : 243 ≤ p) (hc : cp p ≤ p) : charge p = 1 := by
    have hg := (gain hp).2.1
    apply le_antisymm _ hg
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega))

  -- Assign a single parent even when several paths meet, then cancel
  -- each intermediate vertex once on the two sides of the product.
  have telescope {T L : Finset ℕ} {m : ℕ} {w c : ℕ → ℕ}
      (hm : m ∈ T) (hL : L ⊆ T) (hw : ∀ q ∈ T, 0 < w q)
      (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ T \ L, q ∈ kids p)
      (hloc : ∀ p ∈ T \ L, ∀ K ⊆ kids p, K ⊆ T →
        (∏ q ∈ K, w q) ≤ w p * c p) :
      (∏ q ∈ L, w q) ≤ w m * (∏ p ∈ T \ L, c p) := by
    classical
    have hh (q : ℕ) (hq : q ∈ T.erase m) :=
      hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1
    choose! g hg hg' using hh
    have hf := prod_fiberwise_of_maps_to hg w
    have hb : (∏ q ∈ T.erase m, w q) ≤ (∏ p ∈ T \ L, w p * c p) := by
      rw [← hf]
      apply prod_le_prod'
      intro p hp'
      apply hloc p hp'
      · intro q hq
        obtain ⟨hqr, hqp⟩ := mem_filter.mp hq
        rw [← hqp]
        exact hg' _ hqr
      · exact (filter_subset _ _).trans (erase_subset _ _)
    rw [prod_mul_distrib] at hb
    apply Nat.le_of_mul_le_mul_left _
      (show 0 < ∏ q ∈ T \ L, w q from prod_pos fun q hq => hw q (mem_sdiff.mp hq).1)
    rw [prod_sdiff hL, ← mul_prod_erase T w hm, mul_left_comm _ (w m)]
    exact Nat.mul_le_mul_left _ hb

  let leaves (T : Finset ℕ) := T.filter fun p => (h p).Prime
  let heavy (T : Finset ℕ) := T.filter fun p => p < cp p

  have basic_product {T : Finset ℕ} {m : ℕ} (hm : m ∈ T)
      (hb : ∀ q ∈ T, 243 ≤ q)
      (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ kids p) :
      (∏ q ∈ leaves T, q) ≤ m * (∏ p ∈ heavy T, charge p) := by
    have hsub : heavy T ⊆ T \ leaves T := by
      intro p hpp
      obtain ⟨hpT,he⟩ := mem_filter.mp hpp
      refine mem_sdiff.mpr ⟨hpT,fun hl => ?_⟩
      have := hb p hpT
      unfold cp at he
      rw [terminal this (mem_filter.mp hl).2,prod_empty] at he
      omega
    have heq : (∏ p ∈ heavy T, charge p) = ∏ p ∈ T \ leaves T, charge p := by
      apply prod_subset hsub
      intro p hpm hpn
      have hpt := (mem_sdiff.mp hpm).1
      exact flat (hb p hpt) (le_of_not_gt fun e => hpn (mem_filter.mpr ⟨hpt,e⟩))
    rw [heq]
    refine telescope (w := fun p => p) hm (filter_subset _ _)
      (fun q hq => lt_of_lt_of_le (by decide) (hb q hq)) ?_ ?_
    · intro q hq hn
      obtain ⟨p,hpt,hk⟩ := hp q hq hn
      refine ⟨p,mem_sdiff.mpr ⟨hpt,?_⟩,hk⟩
      intro hl
      rw [terminal (hb p hpt) (mem_filter.mp hl).2] at hk
      exact notMem_empty _ hk
    · intro p hpt K hK _
      exact (Nat.le_of_dvd (cp_pos p)
        (prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hK)).trans
          (gain (hb _ (mem_sdiff.mp hpt).1)).1

  let small : Finset ℕ := {271,409,421,661,673,727}

  -- Distinctness lets us pay for the six exceptional primes only once.
  have terminal_prod {L : Finset ℕ}
      (ht : ∀ p ∈ L, 243 ≤ p ∧ p % 3 = 1 ∧ p.Prime ∧ (p < 729 → (h p).Prime)) :
      729 ^ L.card ≤ 10 * ∏ p ∈ L, p := by
    let w (p : ℕ) := min p 729
    have hD : (∏ p ∈ small, 729) ≤ 10 * ∏ p ∈ small, w p := by
      norm_num [small, w, min_def]
    have hs : L ∩ small ⊆ small := inter_subset_right
    have hq : (∏ _p ∈ L ∩ small, 729) ≤ 10 * ∏ p ∈ L ∩ small, w p := by
      apply Nat.le_of_mul_le_mul_left _
        (show 0 < ∏ _p ∈ small \ (L ∩ small), 729 from prod_pos fun _ _ => by decide)
      rw [prod_sdiff hs]
      refine hD.trans ?_
      rw [← prod_sdiff hs (f := w),mul_left_comm _ 10]
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (prod_le_prod' fun p _ => min_le_right _ _)
    rw [← prod_const]
    have hr : L ∩ small ⊆ L := inter_subset_left
    rw [← prod_sdiff hr,← prod_sdiff hr (f := fun p : ℕ => p),mul_left_comm 10]
    apply Nat.mul_le_mul _ (hq.trans (Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => min_le_left _ _)))
    apply prod_le_prod'
    intro p hpm
    obtain ⟨hL,hn⟩ := mem_sdiff.mp hpm
    obtain ⟨hb,h3,hp,hh⟩ := ht _ hL
    by_contra! hlt
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨j,hj⟩ : ∃ j : Fin 81, p = 247 + 6*j.val :=
      ⟨⟨(p-247)/6,by omega⟩,by simp only; omega⟩
    apply hn
    refine mem_inter.mpr ⟨hL,?_⟩
    specialize hh hlt
    rw [hj] at hp hh ⊢
    exact lowCheck j ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left _ _))
      ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left _ _))
      ((Nat.dvd_prime hh).mp (Nat.gcd_dvd_left _ _))

  have high_gain {T : Finset ℕ} {m : ℕ} (hm : m ∈ T)
      (hb : ∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1)
      (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ kids p)
      (hf : m < 9 ^ (leaves T).card) :
      m^2 < 10 * ∏ p ∈ heavy T, charge p := by
    have ht := terminal_prod (L := leaves T) fun p hq => by
      obtain ⟨ht,hpr⟩ := mem_filter.mp hq
      obtain ⟨h1,_,h2,h3⟩ := hb p ht
      exact ⟨h1,h3,h2,fun _ => hpr⟩
    have hl := basic_product hm (fun q hq => (hb _ hq).1) hp
    have hx : m ^ 3 < 10 * (m * ∏ p ∈ heavy T, charge p) := by
      calc
        _ < (9 ^ (leaves T).card)^3 := Nat.pow_lt_pow_left hf (by decide)
        _ = 729 ^ (leaves T).card := by rw [← pow_mul, mul_comm, pow_mul]; rfl
        _ ≤ _ := ht.trans (Nat.mul_le_mul_left _ hl)
    rw [pow_succ,mul_comm (m^2),mul_left_comm 10 m] at hx
    exact lt_of_mul_lt_mul_left' hx

  -- Even the two largest possible factors of the upper bound
  -- cannot support a failure. A nonroot is at most (2*m+1)/3.
  have need_three {m : ℕ} {B : Finset ℕ}
      (hm : 243 ≤ m)
      (hn : ∀ q ∈ B, q ≠ m → 3*q ≤ 2*m+1)
      (hb : ∀ q ∈ B, 243 ≤ q)
      (hf : m^2 < 10 * ∏ p ∈ B, charge p) : 3 ≤ B.card := by
    by_contra! h
    have unif (q : ℕ) (hq : q ∈ B) : 3 * charge q ≤ m+4 := by
      have := (gain (hb q hq)).2.2
      by_cases e : q = m
      · omega
      · have := hn q hq e
        omega
    have small' (q : ℕ) (hq : q ∈ B) (hne : q ≠ m) : 9 * charge q ≤ 2*m+13 := by
      have := hn q hq hne
      have := (gain (hb q hq)).2.2
      omega
    have ub (x y : ℕ) (hx : 3*x ≤ m+4) (hy : 9*y ≤ 2*m+13) :
        10*(x*y) ≤ m^2 := by
      nlinarith [Nat.mul_le_mul hx hy,Nat.mul_le_mul_left m hm]
    rcases B.eq_empty_or_nonempty with hB|hB
    · rw [hB, prod_empty] at hf
      nlinarith
    obtain ⟨x,hx⟩ := hB
    rw [← mul_prod_erase B charge hx] at hf
    rcases (B.erase x).eq_empty_or_nonempty with he|he
    · rw [he,prod_empty] at hf
      exact (ub (charge x) 1 (unif _ hx) (by omega)).not_gt hf
    obtain ⟨y,hy⟩ := he
    obtain ⟨hne,hyb⟩ := mem_erase.mp hy
    have heu : (B.erase x).erase y = ∅ := by
      apply card_eq_zero.mp
      rw [card_erase_of_mem hy, card_erase_of_mem hx]
      omega
    rw [← mul_prod_erase _ charge hy, heu, prod_empty, mul_one] at hf
    by_cases hym : y = m
    · rw [mul_comm (charge x)] at hf
      exact (ub _ _ (unif _ hyb) (small' _ hx (by omega))).not_gt hf
    · exact (ub _ _ (unif _ hx) (small' _ hyb hym)).not_gt hf

  -- The product of the nonroot primes divides both arguments of the gcd.
  have rad_bound {S : Finset ℕ} {m : ℕ} (hm : m ∈ S)
      (hb : ∀ p ∈ S, p.Prime)
      (hp : ∀ q ∈ S, q ≠ m → ∃ p ∈ S, q ∈ kids p) :
      let A := ∏ p ∈ S, p
      let G := Nat.gcd A (∏ p ∈ S, cp p)
      0 < G ∧ A ≤ m * G := by
    intro A G
    have hv : 0 < ∏ p ∈ S, cp p := prod_pos fun p _ => cp_pos p
    have ha : 0 < A := prod_pos fun p hp => (hb p hp).pos
    have hg : 0 < G := Nat.gcd_pos_of_pos_left _ ha
    refine ⟨hg,?_⟩
    have hs : S.erase m ⊆ (∏ p ∈ S, cp p).primeFactors := by
      intro q hq
      obtain ⟨hn,ht⟩ := mem_erase.mp hq
      obtain ⟨p,hpt,hk⟩ := hp q ht hn
      have hdiv : q ∣ cp p := dvd_prod_of_mem (fun x : ℕ => x) hk
      exact Nat.mem_primeFactors.mpr ⟨hb _ ht,hdiv.trans (dvd_prod_of_mem cp hpt),hv.ne'⟩
    have hd : (∏ p ∈ S.erase m, p) ∣ G := Nat.dvd_gcd
      (prod_dvd_prod_of_subset _ _ (fun x => x) (erase_subset _ _))
      ((prod_dvd_prod_of_subset _ _ (fun x => x) hs).trans (Nat.prod_primeFactors_dvd _))
    have he : A = m * (∏ p ∈ S.erase m, p) := (mul_prod_erase S (fun x => x) hm).symm
    exact he.le.trans (Nat.mul_le_mul_left m (Nat.le_of_dvd hg hd))

  have strict {p q : ℕ} (he : q ∈ kids p) : q < p := by
    have := (mem_filter.mp he).2
    have := (Nat.prime_of_mem_primeFactors (mem_filter.mp he).1).one_lt
    omega

  -- Compute the maximum path sum, with children assigned to one parent.
  have heights {S : Finset ℕ} {C : ℕ → Finset ℕ} (a : ℕ → ℕ)
      (hc : ∀ p ∈ S, C p ⊆ kids p ∩ S) :
      ∃ w : ℕ → ℕ, ∀ p ∈ S, w p = a p + (C p).sup w := by
    have he : ∀ n : ℕ, ∃ w : ℕ → ℕ, ∀ p ∈ S, p < n → w p = a p + (C p).sup w := by
      intro n
      induction n with
      | zero => exact ⟨fun _ => 0,fun p _ hp => by omega⟩
      | succ n ih =>
        obtain ⟨w,hw⟩ := ih
        let u := fun i => if i = n then a n + (C n).sup w else w i
        refine ⟨u,?_⟩
        intro p hp hpn
        have hu : (C p).sup u = (C p).sup w := by
          apply sup_congr rfl
          intro q hq
          have hlt := strict (mem_inter.mp (hc p hp hq)).1
          exact if_neg (by omega)
        rw [hu]
        by_cases h : p = n
        · subst p
          exact if_pos rfl
        · exact (if_neg h).trans (hw p hp (by omega))
    obtain ⟨w,hw⟩ := he (S.sup id + 1)
    exact ⟨w,fun p hp => hw p hp (Nat.lt_succ_of_le (le_sup (f := id) hp))⟩

  have on_path {S : Finset ℕ} {C : ℕ → Finset ℕ} {w a : ℕ → ℕ}
      (hc : ∀ p ∈ S, C p ⊆ kids p ∩ S)
      (hw : ∀ p ∈ S, w p = a p + (C p).sup w) (p : ℕ) (hp : p ∈ S) :
      ∃ l : List ℕ, (p :: l).IsChain (fun i j => j ∈ kids i) ∧
        (∀ i ∈ p :: l, i ∈ S) ∧ w p = ((p :: l).map a).sum := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rw [hw p hp]
      rcases (C p).eq_empty_or_nonempty with he|he
      · exact ⟨[],List.IsChain.singleton _,by simpa,by simp [he]⟩
      obtain ⟨q,hq,hs⟩ := exists_mem_eq_sup _ he w
      obtain ⟨hk,hqs⟩ := mem_inter.mp (hc p hp hq)
      obtain ⟨l,hl,hls,heq⟩ := ih q (strict hk) hqs
      refine ⟨q::l,List.IsChain.cons_cons hk hl,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|h
        · exact hp
        · exact hls _ h
      · rw [List.map_cons, List.sum_cons, hs, heq]

  -- Retain a child with greatest path sum at each step. The unchosen
  -- children start new paths. Injectivity makes the cancellation exact.
  have path_cover {S : Finset ℕ} {m : ℕ} (hm : m ∈ S)
      (hp : ∀ q ∈ S, q ≠ m → ∃ p ∈ S, q ∈ kids p) (a : ℕ → ℕ) :
      ∃ (D : Finset ℕ) (f w : ℕ → ℕ) (W : Finset ℕ),
        D ⊆ S ∧ Set.InjOn f (↑D) ∧
        (∀ p ∈ D, f p ∈ kids p ∩ S) ∧
        (∀ p ∈ S, w p = a p + if p ∈ D then w (f p) else 0) ∧
        W ⊆ S \ D.image f ∧
        (∀ q ∈ W, ∃ p ∈ D, q ∈ kids p ∧ w q ≤ w (f p)) ∧
        (∀ p ∈ S, ∃ l : List ℕ, (p :: l).IsChain (fun i j => j ∈ kids i) ∧
          (∀ i ∈ p :: l, i ∈ S) ∧ w p = ((p :: l).map a).sum) ∧
        (∑ p ∈ S, a p) = w m + ∑ q ∈ W, w q := by
    classical
    have h (q : ℕ) (hq : q ∈ S.erase m) := hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1
    choose! g hg hk using h
    let C := fun p => (S.erase m).filter fun q => g q = p
    have hc : ∀ p ∈ S, C p ⊆ kids p ∩ S := by
      intro p _ q hq
      obtain ⟨he,rfl⟩ := mem_filter.mp hq
      exact mem_inter.mpr ⟨hk _ he,(mem_erase.mp he).2⟩
    obtain ⟨w,hw⟩ := heights a hc
    let D := S.filter fun p => (C p).Nonempty
    have hD : D ⊆ S := filter_subset _ _
    have hbest (p : ℕ) (hp : p ∈ D) : ∃ q ∈ C p, (C p).sup w = w q :=
      exists_mem_eq_sup _ (mem_filter.mp hp).2 _
    choose! f hf hmax using hbest
    have hin : Set.InjOn f (↑D) := by
      intro i hi j hj he
      have hi' : g (f i) = i := (mem_filter.mp (hf _ hi)).2
      have hj' : g (f j) = j := (mem_filter.mp (hf _ hj)).2
      exact hi'.symm.trans ((congrArg g he).trans hj')
    have hs : D.image f ⊆ S.erase m := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp (hf _ hp)).1
    let W := S.erase m \ D.image f
    have hstep (p : ℕ) (hpt : p ∈ S) :
        w p = a p + if p ∈ D then w (f p) else 0 := by
      rw [hw _ hpt]
      split
      · next hp => rw [hmax _ hp]
      · next hn =>
        have he : C p = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
          hn (mem_filter.mpr ⟨hpt,h⟩)
        simp [he]
    refine ⟨D,f,w,W,hD,hin,fun p h => hc p (hD h) (hf _ h),
      hstep,?_,?_,on_path hc hw,?_⟩
    · intro q hq
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hq
      exact mem_sdiff.mpr ⟨(mem_erase.mp ht).2,hn⟩
    · intro q hq
      have hqr := (mem_sdiff.mp hq).1
      have hm' : q ∈ C (g q) := mem_filter.mpr ⟨hqr,rfl⟩
      have hd : g q ∈ D := mem_filter.mpr ⟨hg _ hqr,⟨q,hm'⟩⟩
      exact ⟨g q,hd,hk _ hqr,(le_sup (f := w) hm').trans_eq (hmax _ hd)⟩
    · have hsum := sum_congr rfl hstep
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hD,
        ← sum_image hin] at hsum
      have hs' : (∑ q ∈ W, w q) + ∑ q ∈ D.image f, w q = ∑ q ∈ S.erase m, w q :=
        sum_sdiff hs
      have htot := sum_erase_add S w hm
      rw [← hs',hsum,add_assoc,add_comm (∑ x ∈ D.image f, w x),← add_assoc] at htot
      exact (add_comm _ _).trans (Nat.add_right_cancel htot) |>.symm

  -- It suffices to keep vertices having at least one descending child.
  -- Counting their outgoing edges bounds the number of terminals.
  have core {T : Finset ℕ} {m : ℕ} (hm : m ∈ T)
      (hb : ∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1)
      (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ kids p)
      (hf : m < 9^(leaves T).card) :
      let S := T.filter fun p => (kids p).Nonempty
      m ∈ S ∧ heavy S = heavy T ∧ 3 ≤ (heavy T).card ∧
      (∀ q ∈ S, q ≠ m → ∃ p ∈ S, q ∈ kids p) ∧
      (leaves T).card ≤ 1 + ∑ p ∈ S, ((kids p).card - 1) := by
    intro S
    have hm0 := (hb _ hm).1
    have hc : 3 ≤ (heavy T).card := by
      apply need_three hm0 _ (fun q hq => (hb q (mem_filter.mp hq).1).1) (high_gain hm hb hp hf)
      intro q hq hn
      obtain ⟨p,hpt,hk⟩ := hp q (mem_filter.mp hq).1 hn
      have := (hb p hpt).2.1
      have := (mem_filter.mp hk).2
      omega
    have hh : heavy S = heavy T := by
      ext p
      simp only [heavy,S,mem_filter]
      refine ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨ht,hl⟩ => ⟨⟨ht,?_⟩,hl⟩⟩
      by_contra! he
      unfold cp at hl
      rw [he,prod_empty] at hl
      have := (hb p ht).1
      omega
    have hpa (q : ℕ) (hq : q ∈ T) (hn : q ≠ m) : ∃ p ∈ S, q ∈ kids p := by
      obtain ⟨p,hpt,hk⟩ := hp q hq hn
      exact ⟨p,mem_filter.mpr ⟨hpt,⟨q,hk⟩⟩,hk⟩
    have hms : m ∈ S := by
      have ht := card_le_card (show heavy T ⊆ T from filter_subset _ _)
      have hn : (T.erase m).Nonempty :=
        card_pos.mp (by rw [card_erase_of_mem hm]; omega)
      let q := (T.erase m).max' hn
      obtain ⟨hne,hqt⟩ := mem_erase.mp (show q ∈ T.erase m from max'_mem _ _)
      obtain ⟨p,hps,hk⟩ := hpa _ hqt hne
      have he : p = m := by
        by_contra hp'
        exact (strict hk).not_ge (le_max' _ _ (mem_erase.mpr ⟨hp',(mem_filter.mp hps).1⟩))
      exact he ▸ hps
    refine ⟨hms,hh,hc,fun q hq => hpa _ (mem_filter.mp hq).1,?_⟩
    have hsub : S ⊆ T \ leaves T := by
      intro p hps
      obtain ⟨ht,hk⟩ := mem_filter.mp hps
      refine mem_sdiff.mpr ⟨ht,fun hl => ?_⟩
      rw [terminal (hb _ ht).1 (mem_filter.mp hl).2] at hk
      exact not_nonempty_empty hk
    have he := card_le_card hsub
    have hu : (T \ leaves T).card + (leaves T).card = T.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsub' : T.erase m ⊆ S.biUnion kids := by
      intro q hq
      obtain ⟨hn,ht⟩ := mem_erase.mp hq
      exact mem_biUnion.mpr (hpa _ ht hn)
    have hv := (card_le_card hsub').trans card_biUnion_le
    rw [card_erase_of_mem hm] at hv
    change (leaves T).card ≤ 1 + ∑ p ∈ S, ((kids p).card - 1)
    rw [sum_tsub_distrib S (fun p hps => card_pos.mpr (mem_filter.mp hps).2),
      sum_const,nsmul_eq_mul,mul_one]
    simp only [Nat.cast_id]
    have hh' : S.card + (leaves T).card ≤ 1 + ∑ p ∈ S, (kids p).card := by omega
    omega

  have finish (h1 : H1) (h2 : H2) {T : Finset ℕ} {m : ℕ} (hm : m ∈ T)
      (hb : ∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1)
      (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ kids p)
      (ha : ∀ p ∈ T, ∀ t ∈ (h p).primeFactors, 243 ≤ t ∧ (3*t ≤ 2*p+1 → t ∈ T)) :
      9^(leaves T).card ≤ m := by
    by_contra! hf
    let S := T.filter fun p => (kids p).Nonempty
    obtain ⟨hms,hh,hc,hps,hle⟩ := core hm hb hp hf
    have hs (p : ℕ) (hp : p ∈ S) : 243 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (kids p).Nonempty := by
      obtain ⟨ht,hn⟩ := mem_filter.mp hp
      obtain ⟨h0,_,h1,h2⟩ := hb _ ht
      exact ⟨h0,h1,h2,hn⟩
    have screen (p : ℕ) (hp : p ∈ S) (x : ℕ)
        (hx : x ∈ insert p (kids p ∪ (kids p).biUnion kids)) :
        ∀ t ∈ (h x).primeFactors, 243 ≤ t := by
      have child (p : ℕ) (hp : p ∈ T) (q : ℕ) (hq : q ∈ kids p) : q ∈ T :=
        (ha p hp q (mem_filter.mp hq).1).2 (mem_filter.mp hq).2
      have ht := (mem_filter.mp hp).1
      have hxt : x ∈ T := by
        rcases mem_insert.mp hx with rfl|he
        · exact ht
        rcases mem_union.mp he with hy|hy
        · exact child _ ht _ hy
        obtain ⟨y,hy,hyx⟩ := mem_biUnion.mp hy
        exact child y (child _ ht y hy) _ hyx
      exact fun t ht => (ha _ hxt t ht).1
    have tiny (p : ℕ) (hpt : p ∈ T) (hl : p < 729) : (h p).Prime := by
      obtain ⟨hb',_,hp',h3⟩ := hb p hpt
      have hodd := hp'.eq_two_or_odd.resolve_left (by omega)
      obtain ⟨j,hj⟩ : ∃ j : Fin 81, p = 247 + 6*j.val :=
        ⟨⟨(p-247)/6,by omega⟩,by simp only; omega⟩
      have hcheck : 7 ∣ h p ∨ 13 ∣ h p ∨ 19 ∣ h p ∨ 31 ∣ h p ∨ 37 ∣ h p ∨ 43 ∣ h p ∨
          61 ∣ h p ∨ 73 ∣ h p ∨ 97 ∣ h p ∨ 163 ∣ h p ∨ 181 ∣ h p ∨
          p = 631 ∨ p ∈ small := by
        rw [hj] at hp' ⊢
        exact smallScreen j ((Nat.dvd_prime hp').mp (Nat.gcd_dvd_left _ _))
          ((Nat.dvd_prime hp').mp (Nat.gcd_dvd_left _ _))
      have exclude (v : ℕ) (hv : v.Prime) (hle : v < 243) (hd : v ∣ h p) : False :=
        hle.not_ge (ha p hpt v (Nat.mem_primeFactors.mpr
          ⟨hv,hd,(lt_trans hp'.pos (growth hb').1).ne'⟩)).1
      rcases hcheck with a0|a1|a2|a3|a4|a5|a6|a7|a8|a9|a10|h631|hsmall
      · exact False.elim (exclude 7 (by norm_num) (by decide) a0)
      · exact False.elim (exclude 13 (by norm_num) (by decide) a1)
      · exact False.elim (exclude 19 (by norm_num) (by decide) a2)
      · exact False.elim (exclude 31 (by norm_num) (by decide) a3)
      · exact False.elim (exclude 37 (by norm_num) (by decide) a4)
      · exact False.elim (exclude 43 (by norm_num) (by decide) a5)
      · exact False.elim (exclude 61 (by norm_num) (by decide) a6)
      · exact False.elim (exclude 73 (by norm_num) (by decide) a7)
      · exact False.elim (exclude 97 (by norm_num) (by decide) a8)
      · exact False.elim (exclude 163 (by norm_num) (by decide) a9)
      · exact False.elim (exclude 181 (by norm_num) (by decide) a10)
      · rw [h631] at hpt
        have h307 := (ha 631 hpt 307 (Nat.mem_primeFactors.mpr
          ⟨by norm_num,by decide,by decide⟩)).2 (by decide)
        have h43 := (ha 307 h307 43 (Nat.mem_primeFactors.mpr
          ⟨by norm_num,by decide,by decide⟩)).1
        omega
      · simp only [small,mem_insert,mem_singleton] at hsmall
        rcases hsmall with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [h]

    have big (p : ℕ) (hps : p ∈ S) : 729 ≤ p := by
      obtain ⟨ht,hn⟩ := mem_filter.mp hps
      by_contra! hlt
      rw [terminal (hb p ht).1 (tiny p ht hlt)] at hn
      exact not_nonempty_empty hn

    have drop (p : ℕ) (hpt : p ∈ T) (q : ℕ) (hq : q ∈ kids p) : q ∈ T :=
      (ha p hpt q (mem_filter.mp hq).1).2 (mem_filter.mp hq).2

    -- For a single vertex use the same six exceptions on its children.
    -- Comparing powers shows that k children cost at least (4*k-4)/3
    -- units of integer log base 9 in addition to the initial unit.
    have single (p : ℕ) (hps : p ∈ S) :
        4*((kids p).card - 1) ≤ 3*(Nat.log 9 p - 1) := by
      have hp' := big p hps
      have ht' := (mem_filter.mp hps).1
      have hprod : 729^(kids p).card ≤ 10*cp p := by
        apply terminal_prod
        intro q hq
        have hqt := drop p ht' q hq
        obtain ⟨hq0,_,hqp,hq3⟩ := hb q hqt
        exact ⟨hq0,hq3,hqp,tiny q hqt⟩
      have hcp := Nat.le_of_dvd (show 0 < h p by have := growth (hb p ht').1; omega) (cp_dvd p)
      have hu : 10*cp p ≤ 9*p^2 := by
        have := (growth (hb p ht').1).2.1
        nlinarith
      have hx : 9^(3*(kids p).card) < 9^(1+(Nat.log 9 p+1)*2) := by
        rw [pow_mul, pow_add, pow_mul]
        exact (hprod.trans hu).trans_lt (Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 9) p) (by decide)) (by decide))
      have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 9)).mp hx
      have hz := (show 3 ≤ Nat.log 9 729 by decide).trans (Nat.log_mono_right hp')
      omega

    -- Discard affordable first edges by induction. If the child product
    -- is at most p then the children other than q already pay 81 each.
    have path_pay (l : List ℕ) (p : ℕ)
        (hc : (p :: l).IsChain fun x y => y ∈ kids x) (hin : ∀ i ∈ p :: l, i ∈ S) :
        4 * ((p :: l).map (fun i => (kids i).card-1)).sum ≤ 3 * (Nat.log 9 p-1) := by
      induction l generalizing p with
      | nil =>
        simpa using single p (hin p (by simp))
      | cons q l ih =>
        have hps := hin p (by simp)
        have hqs := hin q (by simp)
        have hqt := (mem_filter.mp hqs).1
        obtain ⟨hk,hc'⟩ := List.isChain_cons_cons.mp hc
        have hq0 := (hb q hqt).1
        have hq1 := (show 1 ≤ Nat.log 9 243 by decide).trans (Nat.log_mono_right hq0)
        by_cases hd : 3*(Nat.log 9 p - Nat.log 9 q) < 4*((kids p).card-1)
        · have hh : p < cp p := by
            by_contra! hle
            have hmul : 9^(2*((kids p).card-1))*q ≤ p := by
              calc
                _ = (∏ _i ∈ (kids p).erase q, 81)*q := by
                    rw [prod_const,card_erase_of_mem hk,pow_mul]
                    rfl
                _ ≤ (∏ i ∈ (kids p).erase q, i)*q := by
                    apply Nat.mul_le_mul_right
                    apply prod_le_prod'
                    intro i hi
                    exact le_trans (by decide : 81 ≤ 243)
                      (hb i (drop p (mem_filter.mp hps).1 i (mem_erase.mp hi).2)).1
                _ = cp p := prod_erase_mul _ _ hk
                _ ≤ _ := hle
            have hle' : 9^(2*((kids p).card-1) + Nat.log 9 q) ≤ p := by
              rw [pow_add]
              exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega : q ≠ 0))).trans hmul
            have := Nat.le_log_of_pow_le (by decide : 1 < 9) hle'
            omega
          exact h1 p q l hc (fun i hi => ⟨big i (hin i hi),(hs i (hin i hi)).2⟩)
            (fun i hi => screen i (hin i hi)) hh hd
        · have hi := ih q hc' fun i hii => hin i (List.mem_cons_of_mem _ hii)
          have hmon : Nat.log 9 q ≤ Nat.log 9 p := Nat.log_mono_right (strict hk).le
          rw [List.map_cons, List.sum_cons]
          omega

    -- Apply the mixed estimate to the disjoint path cover. The maximum
    -- path sum is controlled independently by the chain estimate.
    let A := ∏ p ∈ S, p
    let G := A.gcd (∏ p ∈ S, cp p)
    have hgp : 0 < G ∧ A ≤ m*G := rad_bound hms (fun p h => (hs _ h).2.1) hps
    have hb3 : 3 ≤ (heavy S).card := by rw [hh]; exact hc
    have he : A^2 < 10*G^2*(∏ p ∈ heavy S, charge p) := by
      rw [hh]
      calc
        _ ≤ (m*G)^2 := Nat.pow_le_pow_left hgp.2 _
        _ = m^2*G^2 := mul_pow _ _ _
        _ < (10 * ∏ p ∈ heavy T, charge p) * G^2 :=
          Nat.mul_lt_mul_of_pos_right (high_gain hm hb hp hf) (pow_pos hgp.1 _)
        _ = _ := by ring
    obtain ⟨D,f,w,W,hd,hi,hfmem,hw,hws,hwit,hpath,hsum⟩ :=
      path_cover hms hps (fun p => (kids p).card-1)
    have hx : 8 * (∑ q ∈ W, w q * (2*S.sup w + ∑ r ∈ W.erase q, w r)) ≤
        3 * (Nat.log 9 m - 1)^2 := by
      have hh' := h2 S (fun p hp => ⟨big p hp,(hs p hp).2⟩) screen hb3 he D f w W hd hi hfmem hw hws hwit
      exact hh'.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
        (Nat.sub_le_sub_right (Nat.log_mono_right (Nat.div_le_of_le_mul (hgp.2.trans_eq (mul_comm m G)))) 1) 2))
    have hm' : 4*S.sup w ≤ 3 * (Nat.log 9 m - 1) := by
      obtain ⟨p,hpt,heq⟩ := exists_mem_eq_sup S ⟨m,hms⟩ w
      obtain ⟨l,hc,hls,hl⟩ := hpath p hpt
      rw [heq,hl]
      have hh' := path_pay l p hc hls
      exact hh'.trans (Nat.mul_le_mul_left 3 (Nat.sub_le_sub_right
        (Nat.log_mono_right (hb p (mem_filter.mp hpt).1).2.1) 1))
    have ht : S.sup w + ∑ q ∈ W, w q ≤ Nat.log 9 m - 1 :=
      cross_bound (fun q hq => le_sup (f := w) (mem_sdiff.mp (hws hq)).1) hm' hx
    have hm0 := (hb m hm).1
    have hr : w m ≤ S.sup w := le_sup hms
    have hlog : 1 ≤ Nat.log 9 m :=
      le_trans (by decide : 1 ≤ Nat.log 9 243) (Nat.log_mono_right hm0)
    rw [hsum] at hle
    have hl : (leaves T).card ≤ 1 + (w m + ∑ q ∈ W, w q) := hle
    exact hf.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 9) (by omega :
      (leaves T).card ≤ Nat.log 9 m)).trans (Nat.pow_log_le_self _ (by omega)))

  intro z hm hb hp ha
  apply finish h1 h2 hm hb _ ha
  intro q hq hn
  obtain ⟨p,hpt,hk⟩ := hp q hq hn
  exact ⟨p,hpt,mem_filter.mpr hk⟩

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m T _ hm hb hp ha _ _
  exact combine h1 h2 m T hm hb hp ha

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R2 of step oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R2

-- The vertex, edge and output conditions below are those of the parent
-- reduction by @MonMothma1ABY. The product test uses the observation
-- about large child products in note 3356235 by @MonMothma1ABY.

open Finset

/- Retain only forks. The map f follows the only child and stops at
the next fork or when there is no child. Bound the number of retained
primes, independently of how many factors each of them supplies. It
suffices to do so at high product growth with at least three gains
and one fork that cannot pay for its successors at this rate. -/
def H1 : Prop :=
  ∀ A : Finset ℕ,
    let h : ℕ → ℕ := fun p : ℕ => (p^2+p+1)/3
    let K : ℕ → Finset ℕ := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let f : ℕ → ℕ := fun p => if (K p).card = 1 then (K p).sup id else p
    let R := fun p q : ℕ => ∃ r ∈ K p, ∃ j : ℕ, f^[j] r = q
    let V := fun p => ∏ q ∈ K p, q
    (∀ p ∈ A, 243 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ 2 ≤ (K p).card) →
    (∀ p ∈ A, ∀ x ∈ insert p (K p ∪ (K p).biUnion K),
      ∀ r ∈ (h x).primeFactors, 243 ≤ r) →
    (∃ a ∈ A, ∀ q ∈ A, q ≠ a → ∃ p ∈ A, R p q) →
    3 ≤ (A.filter fun p => p < V p).card →
    (A.sup id)^2 * (∏ p ∈ A, p) < 12 * ∏ p ∈ A, V p →
    (∃ p ∈ A, ∃ Q : Finset ℕ, Q ⊆ A ∧ Q.Nonempty ∧ (∀ q ∈ Q, R p q) ∧
      p^2 < 3^11 * (∏ q ∈ Q, q)^2) →
    3^(11*A.card) ≤ (A.sup id)^2

/- Retain only primes with at least three children. Skip unary and
binary links. D consists of distinct prime divisors after deleting
every factor that was among the two largest at any retained prime.
The two numerical screens remove both sparse sets of remaining
factors and sets whose product already gives the count estimate. -/
def H2 : Prop :=
  ∀ (m : ℕ) (W : Finset ℕ),
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let top := fun p => (K p).filter fun q => ((K p).filter fun r => q < r).card < 2
    let D := W.biUnion K \ W.biUnion top
    (∀ p ∈ insert m W, 243 ≤ p ∧ p ≤ m ∧ p.Prime ∧ p%3 = 1) →
    (∀ p ∈ insert m W, ∀ x ∈ insert p (K p ∪ (K p).biUnion K),
      ∀ r ∈ (h x).primeFactors, 243 ≤ r) →
    (∀ r ∈ (h m).primeFactors, r < m) →
    (∀ p ∈ W, 3 ≤ (K p).card) →
    (∀ q ∈ W, q ≠ m → ∃ p ∈ insert m W, ∃ r ∈ K p,
      Relation.ReflTransGen (fun a b => (K a).card < 3 ∧ b ∈ K a ∧ ∀ x ∈ K a, 243 ≤ x) r q) →
    2 ≤ W.card →
    5 ≤ D.card → 7*W.card < 4*(D.card+1) →
    m^2 < 150000 * (∏ q ∈ D, q) →
    3^(22*(D.card+1)) ≤ m^7

-- Low values for which h has no small prime factor. Extend the screening
-- idea in smallScreen by @MonMothma1ABY to the cutoff 1000.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma screen_to_thousand : ∀ j : Fin 126,
    let i := 247 + 6*j.val
    let n := (i^2+i+1)/3
    5 ∣ i ∨ 7 ∣ i ∨ 11 ∣ i ∨ 13 ∣ i ∨ 17 ∣ i ∨ 19 ∣ i ∨ 23 ∣ i ∨ 29 ∣ i ∨ 31 ∣ i ∨
    7 ∣ n ∨ 13 ∣ n ∨ 19 ∣ n ∨ 31 ∣ n ∨ 37 ∣ n ∨ 43 ∣ n ∨ 61 ∣ n ∨ 67 ∣ n ∨
    73 ∣ n ∨ 97 ∣ n ∨ 163 ∣ n ∨ 181 ∣ n ∨ 211 ∣ n ∨
    i ∈ ({271,409,421,631,661,673,727,859,883,937} : Finset ℕ) := by
  decide +kernel

lemma screen_mem {p : ℕ} (hp : 243 ≤ p) (hp' : p.Prime) (hp3 : p%3 = 1)
    (hv : ∀ q ∈ ((p^2+p+1)/3).primeFactors, 243 ≤ q) (ht : p < 1000) :
    p ∈ ({271,409,421,631,661,673,727,859,883,937} : Finset ℕ) := by
  have hodd := hp'.eq_two_or_odd.resolve_left (by omega)
  have hc := screen_to_thousand ⟨(p-247)/6, by omega⟩
  dsimp only at hc
  rw [show 247+6*((p-247)/6)=p by omega] at hc
  have exc (q : ℕ) (hq : q.Prime) (hl : q < 243) (hd : q ∣ (p^2+p+1)/3) : False :=
    (not_le_of_gt hl) (hv q (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩))
  have small (q : ℕ) (hq : q.Prime) (hl : q < 243) (hd : q ∣ p) : False := by
    have := (Nat.prime_dvd_prime_iff_eq hq hp').mp hd
    omega
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (small 5 (by norm_num) (by decide) h).elim
  · exact (small 7 (by norm_num) (by decide) h).elim
  · exact (small 11 (by norm_num) (by decide) h).elim
  · exact (small 13 (by norm_num) (by decide) h).elim
  · exact (small 17 (by norm_num) (by decide) h).elim
  · exact (small 19 (by norm_num) (by decide) h).elim
  · exact (small 23 (by norm_num) (by decide) h).elim
  · exact (small 29 (by norm_num) (by decide) h).elim
  · exact (small 31 (by norm_num) (by decide) h).elim
  · exact (exc 7 (by norm_num) (by decide) h).elim
  · exact (exc 13 (by norm_num) (by decide) h).elim
  · exact (exc 19 (by norm_num) (by decide) h).elim
  · exact (exc 31 (by norm_num) (by decide) h).elim
  · exact (exc 37 (by norm_num) (by decide) h).elim
  · exact (exc 43 (by norm_num) (by decide) h).elim
  · exact (exc 61 (by norm_num) (by decide) h).elim
  · exact (exc 67 (by norm_num) (by decide) h).elim
  · exact (exc 73 (by norm_num) (by decide) h).elim
  · exact (exc 97 (by norm_num) (by decide) h).elim
  · exact (exc 163 (by norm_num) (by decide) h).elim
  · exact (exc 181 (by norm_num) (by decide) h).elim
  · exact (exc 211 (by norm_num) (by decide) h).elim
  · exact h

lemma price_bound {S A : Finset ℕ} {a d : ℕ}
    (ha' : 0 < a) (ht : a^A.card ≤ d * ∏ p ∈ A, p)
    (ha : ∀ p ∈ A, p ≤ a) (hs : ∀ p ∈ S, p < a → p ∈ A) :
    a^S.card ≤ d * ∏ p ∈ S, p := by
  let C := S ∩ A
  have ca : C ⊆ A := inter_subset_right
  have cs : C ⊆ S := inter_subset_left
  have hc : a^C.card ≤ d * ∏ p ∈ C, p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^(A \ C).card by positivity)
    calc
      _ = a^A.card := by rw [← pow_add,card_sdiff_add_card_eq_card ca]
      _ ≤ _ := ht
      _ = d * ((∏ p ∈ A \ C, p) * ∏ p ∈ C, p) := by rw [prod_sdiff ca]
      _ ≤ d * (a^(A \ C).card * ∏ p ∈ C, p) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        rw [← prod_const]
        exact prod_le_prod' fun p h => ha p (mem_sdiff.mp h).1
      _ = _ := by ring
  have hd : a^(S \ C).card ≤ ∏ p ∈ S \ C, p := by
    rw [← prod_const]
    apply prod_le_prod'
    intro p hp
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun h => hn (mem_inter.mpr ⟨hp',hs p hp' h⟩)
  calc
    _ = a^(S \ C).card * a^C.card := by rw [← pow_add,card_sdiff_add_card_eq_card cs]
    _ ≤ _ := Nat.mul_le_mul hd hc
    _ = d * ((∏ p ∈ S \ C, p) * ∏ p ∈ C, p) := by ring
    _ = _ := by rw [prod_sdiff cs]

lemma product_thousand {S : Finset ℕ}
    (hv : ∀ p ∈ S, 243 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧
      ∀ q ∈ ((p^2+p+1)/3).primeFactors, 243 ≤ q) :
    1000^S.card ≤ 150 * ∏ p ∈ S, p := by
  let A : Finset ℕ := {271,409,421,631,661,673,727,859,883,937}
  have ht : 1000^A.card ≤ 150 * ∏ p ∈ A, p := by decide +kernel
  have ha : ∀ p ∈ A, p ≤ 1000 := by decide +kernel
  apply price_bound (by decide) ht ha
  intro p hp hh
  obtain ⟨hl,hp',h3,hr⟩ := hv p hp
  exact screen_mem hl hp' h3 hr hh

lemma product_seven {S : Finset ℕ}
    (hv : ∀ p ∈ S, 243 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧
      ∀ q ∈ ((p^2+p+1)/3).primeFactors, 243 ≤ q) :
    729^S.card ≤ 12 * ∏ p ∈ S, p := by
  let A : Finset ℕ := {271,409,421,631,661,673,727}
  have ht : 729^A.card ≤ 12 * ∏ p ∈ A, p := by decide +kernel
  have ha : ∀ p ∈ A, p ≤ 729 := by decide +kernel
  apply price_bound (by decide) ht ha
  intro p hp hh
  obtain ⟨hl,hp',h3,hr⟩ := hv p hp
  have h := screen_mem hl hp' h3 hr (by omega)
  simp only [mem_insert,mem_singleton] at h
  simp only [A,mem_insert,mem_singleton]
  omega

-- Remove the two largest factors. The lower part consists precisely of
-- those q with at least two strictly larger witnesses.
lemma head_count (S : Finset ℕ) :
    (S.filter fun q => (S.filter fun r => q < r).card < 2).card ≤ 2 := by
  let H := S.filter fun q => (S.filter fun r => q < r).card < 2
  change H.card ≤ 2
  by_contra! h
  have hH : H.Nonempty := card_pos.mp (by omega)
  let x := H.min' hH
  have hx : x ∈ H := min'_mem _ _
  have hb := (mem_filter.mp hx).2
  have hs : H.erase x ⊆ S.filter fun r => x < r := by
    intro r hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hr
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,lt_of_le_of_ne (min'_le H r hm) (Ne.symm hn)⟩
  have := card_le_card hs
  rw [card_erase_of_mem hx] at this
  omega

lemma head_pair {S : Finset ℕ} (hs : 2 ≤ S.card) :
    2 ≤ (S.filter fun q => (S.filter fun r => q < r).card < 2).card := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  let x := S.max' hn
  have hx : x ∈ S := max'_mem _ _
  have ht : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  let y := (S.erase x).max' ht
  have hy : y ∈ S.erase x := max'_mem _ _
  have hxy := mem_erase.mp hy
  have hu : ({x,y} : Finset ℕ) ⊆ S.filter fun q => (S.filter fun r => q < r).card < 2 := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨hxy.2,?_⟩)⟩
    · have he : (S.filter fun r => x < r) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        obtain ⟨hm,hlt⟩ := mem_filter.mp hr
        exact (not_lt_of_ge (le_max' _ r hm)) hlt
      rw [he,card_empty]
      decide
    · have he : (S.filter fun r => y < r) ⊆ {x} := by
        intro r hr
        obtain ⟨hm,hlt⟩ := mem_filter.mp hr
        apply mem_singleton.mpr
        by_contra hn
        exact (not_lt_of_ge (le_max' (S.erase x) r (mem_erase.mpr ⟨hn,hm⟩))) hlt
      have := card_le_card he
      rw [card_singleton] at this
      omega
  have := card_le_card hu
  rw [card_pair (Ne.symm hxy.1)] at this
  exact this

lemma branch_arithmetic {m b e l : ℕ} (hL : l ≤ 1+b+e)
    (hB : 3^(11*b) ≤ m^2) (hE : 3^(22*(e+1)) ≤ m^7) :
    9^l ≤ m := by
  have h : (9^l)^11 ≤ m^11 := by
    calc
      _ = 3^(2*(l*11)) := by rw [← pow_mul, pow_mul 3 2]; rfl
      _ ≤ 3^(11*b*2 + 22*(e+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3^(11*b))^2 * 3^(22*(e+1)) := by rw [pow_add,pow_mul 3 (11*b)]
      _ ≤ (m^2)^2 * m^7 := Nat.mul_le_mul (Nat.pow_le_pow_left hB _) hE
      _ = m^11 := by rw [←pow_mul,←pow_add]
  exact le_of_not_gt (fun hh => (not_lt_of_ge h) (Nat.pow_lt_pow_left hh (by decide)))

-- Count both head factors only at a fork. A factor that is a head at
-- one fork never has to be counted a second time as surplus at another.
lemma vertex_cover {m : ℕ} {T I : Finset ℕ} {K : ℕ → Finset ℕ}
    (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ I, q ∈ K p) :
    let A := I.filter fun p => 2 ≤ (K p).card
    let W := I.filter fun p => 3 ≤ (K p).card
    let top := fun p => (K p).filter fun q => ((K p).filter fun r => q < r).card < 2
    let D := W.biUnion K \ W.biUnion top
    T.card ≤ I.card + 1 + A.card + D.card := by
  intro A W top D
  have ht : T ⊆ insert m (I.biUnion top ∪ D) := by
    intro q hq
    by_cases h : q = m
    · exact mem_insert.mpr (.inl h)
    obtain ⟨p,hp',hkp⟩ := hp q hq h
    apply mem_insert_of_mem
    by_cases hm : q ∈ I.biUnion top
    · exact mem_union_left _ hm
    have h₂ : 2 ≤ ((K p).filter fun r => q < r).card :=
      le_of_not_gt (fun hg => hm (mem_biUnion.mpr ⟨p,hp',mem_filter.mpr ⟨hkp,hg⟩⟩))
    have hs : ((K p).filter fun r => q < r) ⊆ (K p).erase q := by
      intro r hr
      obtain ⟨hr',hlt⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨hlt.ne',hr'⟩
    have hx := card_le_card hs
    rw [card_erase_of_mem hkp] at hx
    have hw : p ∈ W := mem_filter.mpr ⟨hp',by omega⟩
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hw,hkp⟩,?_⟩)
    intro hh
    obtain ⟨r,hr,ht⟩ := mem_biUnion.mp hh
    exact hm (mem_biUnion.mpr ⟨r,(mem_filter.mp hr).1,ht⟩)
  have hcard : (I.biUnion top).card ≤ I.card + A.card := by
    calc
      _ ≤ ∑ p ∈ I, (top p).card := card_biUnion_le
      _ ≤ ∑ p ∈ I, (1 + if 2 ≤ (K p).card then 1 else 0 : ℕ) := by
        apply sum_le_sum
        intro p _
        split
        · exact head_count (K p)
        · next hi =>
          have hs : (top p).card ≤ (K p).card := card_le_card (filter_subset _ _)
          omega
      _ = _ := by simp [sum_add_distrib, A]
  have hle := (card_le_card ht).trans (card_insert_le _ _)
  have ht' := card_union_le (I.biUnion top) D
  omega

-- Every individual fork pays for its own surplus, with no bound on its degree.
lemma one_fork {p : ℕ} {S : Finset ℕ}
    (hp : 243 ≤ p) (hs : 2 ≤ S.card) (hb : ∀ q ∈ S, 243 ≤ q)
    (hprod : (∏ q ∈ S, q) ≤ (p^2+p+1)/3) :
    let A := S.filter fun q => (S.filter fun r => q < r).card < 2
    150000 * (∏ q ∈ S \ A, q) ≤ p^2 := by
  intro A
  have hA : A ⊆ S := filter_subset _ _
  have hv : 243^2 ≤ ∏ q ∈ A, q := by
    calc
      _ ≤ 243^A.card := Nat.pow_le_pow_right (by decide) (head_pair hs)
      _ = ∏ _q ∈ A, 243 := (prod_const _).symm
      _ ≤ _ := prod_le_prod' fun q hq => hb q (hA hq)
  have hh : (∏ q ∈ S \ A, q) * 243^2 ≤ (p^2+p+1)/3 := by
    apply le_trans (Nat.mul_le_mul_left _ hv)
    rw [prod_sdiff hA]
    exact hprod
  have hineq : 8*((p^2+p+1)/3) ≤ 3*p^2 := by
    have hx : 3*((p^2+p+1)/3) ≤ p^2+p+1 := by omega
    nlinarith
  omega

lemma fork_min {p : ℕ} {S : Finset ℕ} (hs : 2 ≤ S.card)
    (hb : ∀ q ∈ S, 243 ≤ q)
    (hprod : (∏ q ∈ S, q) ≤ (p^2+p+1)/3) :
    3^11 ≤ p^2 := by
  have hv : 243^2 ≤ (p^2+p+1)/3 := by
    calc
      _ ≤ 243^S.card := Nat.pow_le_pow_right (by decide) hs
      _ = ∏ _q ∈ S, 243 := (prod_const _).symm
      _ ≤ _ := (prod_le_prod' hb).trans hprod
  by_cases hl : 421 ≤ p
  · exact le_trans (by decide : 3^11 ≤ (421:ℕ)^2) (Nat.pow_le_pow_left hl _)
  have := Nat.pow_le_pow_left (show p ≤ 420 by omega) 2
  omega

lemma surplus_pay {m : ℕ} {D : Finset ℕ}
    (hsmall : 1000^D.card ≤ 150 * ∏ q ∈ D, q)
    (hpay : 150000 * (∏ q ∈ D, q) ≤ m^2) :
    3^(22*(D.card+1)) ≤ m^7 := by
  have hl : 1000^(D.card+1) ≤ m^2 := by
    rw [pow_succ]
    omega
  have hh : (3^(22*(D.card+1)))^2 ≤ (m^7)^2 := by
    calc
      _ = (3^44)^(D.card+1) := by rw [←pow_mul,←pow_mul]; congr 1; ring
      _ ≤ (1000^7)^(D.card+1) := Nat.pow_le_pow_left (by decide) _
      _ = (1000^(D.card+1))^7 := by rw [←pow_mul,←pow_mul,mul_comm]
      _ ≤ (m^2)^7 := Nat.pow_le_pow_left hl _
      _ = _ := by rw [←pow_mul,←pow_mul]
  exact le_of_not_gt fun h => (not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))) hh

-- Contract the one-child vertices. Each such vertex pays the entire
-- product below its first edge, and repeated targets are used only once.
lemma telescope {m : ℕ} {T I Z : Finset ℕ} {K : ℕ → Finset ℕ}
    (hm : m ∈ T) (h0 : ∀ p ∈ T, 0 < p)
    (hs : I ⊆ T) (he : (∏ p ∈ I, p) * (∏ p ∈ Z, p) = ∏ p ∈ T, p)
    (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ I, q ∈ K p)
    (hd : ∀ p ∈ I, ∀ q ∈ K p, 0 < q ∧ q ≤ p) :
    let A := I.filter fun p => 2 ≤ (K p).card
    let V := fun p => ∏ q ∈ K p, q
    (∏ p ∈ A, p) * (∏ p ∈ Z, p) ≤ m * ∏ p ∈ A, V p := by
  classical
  intro A V
  have cov (q : ℕ) (hq : q ∈ T.erase m) : ∃ p ∈ I, q ∈ K p :=
    hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1
  choose! f hf using cov
  have hcov : (∏ q ∈ T.erase m, q) ≤ ∏ p ∈ I, V p := by
    rw [← prod_fiberwise_of_maps_to (fun q hq => (hf q hq).1) (fun i => i)]
    apply prod_le_prod'
    intro p hpi
    apply prod_le_prod_of_subset_of_one_le'
    · intro q hq
      obtain ⟨hq',rfl⟩ := mem_filter.mp hq
      exact (hf q hq').2
    · exact fun q hq _ => (hd p hpi q hq).1
  have hu : (∏ p ∈ I \ A, V p) ≤ ∏ p ∈ I \ A, p := by
    apply prod_le_prod'
    intro p hp'
    obtain ⟨hpi,hna⟩ := mem_sdiff.mp hp'
    have hh : (K p).card < 2 := lt_of_not_ge fun h => hna (mem_filter.mpr ⟨hpi,h⟩)
    rcases (show (K p).card = 0 ∨ (K p).card = 1 by omega) with h|h
    · unfold V
      rw [card_eq_zero.mp h,prod_empty]
      exact h0 p (hs hpi)
    obtain ⟨q,hq⟩ := card_eq_one.mp h
    unfold V
    rw [hq,prod_singleton]
    exact (hd p hpi q (by simp [hq])).2
  have ha : A ⊆ I := filter_subset _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ∏ p ∈ I \ A, p from
    prod_pos fun p h => h0 p (hs (mem_sdiff.mp h).1))
  calc
    _ = ∏ p ∈ T, p := by rw [← mul_assoc,prod_sdiff ha,he]
    _ = m * ∏ p ∈ T.erase m, p := (mul_prod_erase T (fun x => x) hm).symm
    _ ≤ m * ∏ p ∈ I, V p := Nat.mul_le_mul_left m hcov
    _ = m * ((∏ p ∈ I \ A, V p) * ∏ p ∈ A, V p) := by rw [prod_sdiff ha]
    _ ≤ m * ((∏ p ∈ I \ A, p) * ∏ p ∈ A, V p) :=
      Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hu)
    _ = _ := by ring

lemma demand {m : ℕ} {A Z : Finset ℕ} {V : ℕ → ℕ}
    (ha : 0 < ∏ p ∈ A, p)
    (htt : (∏ p ∈ A, p) * (∏ p ∈ Z, p) ≤ m * ∏ p ∈ A, V p)
    (hz : 729^Z.card ≤ 12 * ∏ p ∈ Z, p)
    (hbad : m < 9^Z.card) :
    m^2 * (∏ p ∈ A, p) < 12 * ∏ p ∈ A, V p := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m from Nat.zero_le _)
  have h : m^3 < 729^Z.card := by
    rw [show (729:ℕ) = 9^3 by decide, ←pow_mul, mul_comm 3, pow_mul]
    exact Nat.pow_lt_pow_left hbad (by decide)
  calc
    _ = (∏ p ∈ A, p) * m^3 := by ring
    _ < (∏ p ∈ A, p) * (12 * ∏ p ∈ Z, p) := Nat.mul_lt_mul_of_pos_left (h.trans_le hz) ha
    _ = 12 * ((∏ p ∈ A, p) * ∏ p ∈ Z, p) := by ring
    _ ≤ 12 * (m * ∏ p ∈ A, V p) := Nat.mul_le_mul_left _ htt
    _ = _ := by ring

lemma many_forks {m : ℕ} {A : Finset ℕ} {V : ℕ → ℕ}
    (hm : 243 ≤ m) (hA : ∀ p ∈ A, 243 ≤ p ∧ p ≤ m ∧ (p ≠ m → 3*p ≤ 2*m+1))
    (hv : ∀ p ∈ A, V p ≤ (p^2+p+1)/3)
    (hcost : m^2 * (∏ p ∈ A, p) < 12 * ∏ p ∈ A, V p) :
    3 ≤ (A.filter fun p => p < V p).card := by
  let E := A.filter fun p => p < V p
  have he : E ⊆ A := filter_subset _ _
  have he' : m^2 * (∏ p ∈ E, p) < 12 * ∏ p ∈ E, V p := by
    by_contra! hu
    have hu' : (∏ p ∈ A \ E, V p) ≤ ∏ p ∈ A \ E, p := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨ha,h⟩)
    apply (not_le_of_gt hcost)
    calc
      _ = (∏ p ∈ A \ E, V p) * (12 * ∏ p ∈ E, V p) := by rw [mul_left_comm,prod_sdiff he]
      _ ≤ (∏ p ∈ A \ E, p) * (m^2 * ∏ p ∈ E, p) := Nat.mul_le_mul hu' hu
      _ = _ := by rw [mul_left_comm,prod_sdiff he]
  have hsmall (p : ℕ) (hp : p ∈ E) : 20*V p ≤ 7*p*p := by
    have hh := (hA p (he hp)).1
    have heq : 3*V p ≤ p^2+p+1 := by have := hv p (he hp); omega
    nlinarith
  change 3 ≤ E.card
  by_contra! h
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with h0|h1|h2
  · rw [card_eq_zero.mp h0,prod_empty,prod_empty] at he'
    nlinarith
  · obtain ⟨p,hp⟩ := card_eq_one.mp h1
    have hpe : p ∈ E := by simp [hp]
    obtain ⟨hlo,hhi,_⟩ := hA p (he hpe)
    rw [hp,prod_singleton,prod_singleton] at he'
    nlinarith [hsmall p hpe,Nat.mul_le_mul_right p (show p ≤ m^2 by nlinarith)]
  obtain ⟨p,q,hpq,hset⟩ := card_eq_two.mp h2
  have hpe : p ∈ E := by simp [hset]
  have hqe : q ∈ E := by simp [hset]
  obtain ⟨hlo,hhi,hle⟩ := hA p (he hpe)
  obtain ⟨hlo',hhi',hle'⟩ := hA q (he hqe)
  have hprod : 100*(p*q) ≤ 67*m^2 := by
    by_cases hl : p = m
    · have := hle' (by omega)
      nlinarith [Nat.mul_le_mul_right m (show 100*q ≤ 67*m by omega)]
    · have := hle hl
      nlinarith [Nat.mul_le_mul_right m (show 100*p ≤ 67*m by omega),
        Nat.mul_le_mul_left p hhi']
  rw [hset,prod_pair hpq,prod_pair hpq] at he'
  nlinarith [Nat.mul_le_mul (hsmall p hpe) (hsmall q hqe),Nat.mul_le_mul_right (p*q) hprod,
    Nat.zero_le (p*p*q*q)]

-- Contract every run of vertices with fewer than d children.
lemma contract {m : ℕ} {T I : Finset ℕ} {K : ℕ → Finset ℕ}
    (hb : ∀ p ∈ I, p ≤ m)
    (hsub : I ⊆ T) (hd : ∀ p ∈ I, ∀ q ∈ K p, q < p)
    (hp : ∀ q ∈ T, q ≠ m → ∃ p ∈ I, q ∈ K p) (d : ℕ)
    (hl : ∀ p ∈ I, ∀ x ∈ K p, 243 ≤ x) :
    let A := I.filter fun p => d ≤ (K p).card
    ∀ q ∈ A, q ≠ m → ∃ p ∈ insert m A, ∃ r ∈ K p,
      Relation.ReflTransGen (fun a b => (K a).card < d ∧ b ∈ K a ∧ ∀ x ∈ K a, 243 ≤ x) r q := by
  intro A
  suffices aux : ∀ n, ∀ q ∈ T, m - q = n → q ≠ m → ∃ p ∈ insert m A, ∃ r ∈ K p,
      Relation.ReflTransGen (fun a b => (K a).card < d ∧ b ∈ K a ∧ ∀ x ∈ K a, 243 ≤ x) r q by
    exact fun q hq => aux (m-q) q (hsub (mem_filter.mp hq).1) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq he hn
    obtain ⟨x,hx,hqx⟩ := hp q hq hn
    by_cases ht : x ∈ insert m A
    · exact ⟨x,ht,q,hqx,.refl⟩
    have hx' : x ≠ m := fun hh => ht (mem_insert.mpr (.inl hh))
    have hxk : (K x).card < d := lt_of_not_ge fun h =>
      ht (mem_insert_of_mem (mem_filter.mpr ⟨hx,h⟩))
    have := hb x hx
    have := hd x hx q hqx
    obtain ⟨p,hp',r,hr,hrx⟩ := ih (m-x) (by omega) x (hsub hx) rfl hx'
    exact ⟨p,hp',r,hr,hrx.tail ⟨hxk,hqx,hl x hx⟩⟩

-- With the threshold two the contracted segment is deterministic.
lemma unary_iterate {K : ℕ → Finset ℕ} {r q : ℕ}
    (h : Relation.ReflTransGen (fun a b => (K a).card < 2 ∧ b ∈ K a ∧ ∀ x ∈ K a, 243 ≤ x) r q) :
    let f := fun a => if (K a).card = 1 then (K a).sup id else a
    ∃ j : ℕ, f^[j] r = q := by
  intro f
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨hcard,hb,_⟩ := hab
    have hh := card_pos.mpr (show (K a).Nonempty from ⟨b,hb⟩)
    have hk : (K a).card = 1 := by omega
    obtain ⟨c,hc⟩ := card_eq_one.mp hk
    rw [hc,mem_singleton] at hb
    refine ⟨j+1,?_⟩
    rw [Function.iterate_succ_apply',hj]
    simp [f,hc,hb]

-- The uncharged initial run cannot introduce two distinct forks.
lemma first_fork {m : ℕ} {A : Finset ℕ} {K : ℕ → Finset ℕ}
    (hd : ∀ p ∈ A, 2 ≤ (K p).card)
    (hm : 2 ≤ (K m).card → m ∈ A) (hne : A.Nonempty)
    (hlm : ∀ x ∈ K m, 243 ≤ x)
    (h : ∀ q ∈ A, q ≠ m → ∃ p ∈ insert m A, ∃ r ∈ K p,
      Relation.ReflTransGen (fun a b => (K a).card < 2 ∧ b ∈ K a ∧ ∀ x ∈ K a, 243 ≤ x) r q) :
    let f := fun a => if (K a).card = 1 then (K a).sup id else a
    ∃ a ∈ A, ∀ q ∈ A, q ≠ a → ∃ p ∈ A, ∃ r ∈ K p, ∃ j : ℕ, f^[j] r = q := by
  intro f
  have hc (q : ℕ) (hq : q ∈ A) :
      (∃ j : ℕ, f^[j] m = q) ∨ (∃ p ∈ A, ∃ r ∈ K p, ∃ j : ℕ, f^[j] r = q) := by
    by_cases he : q = m
    · exact .inl ⟨0,he.symm⟩
    obtain ⟨p,hp,r,hr,hh⟩ := h q hq he
    by_cases ha : p ∈ A
    · exact .inr ⟨p,ha,r,hr,unary_iterate hh⟩
    have hp' := (mem_insert.mp hp).resolve_right ha
    subst p
    have hl : (K m).card < 2 := lt_of_not_ge fun hl => ha (hm hl)
    exact .inl (unary_iterate (hh.head ⟨hl,hr,hlm⟩))
  have hfix (q : ℕ) (hq : q ∈ A) (n : ℕ) : f^[n] q = q := by
    have h1 : f q = q := if_neg (by have := hd q hq; omega)
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h1]
  by_cases hex : ∃ a ∈ A, ∃ i : ℕ, f^[i] m = a
  · obtain ⟨a,ha,i,hi⟩ := hex
    refine ⟨a,ha,fun q hq hn => (hc q hq).resolve_left ?_⟩
    rintro ⟨j,hj⟩
    apply hn
    calc
      q = f^[i] q := (hfix q hq i).symm
      _ = f^[i+j] m := by rw [Function.iterate_add_apply,hj]
      _ = f^[j] a := by rw [add_comm,Function.iterate_add_apply,hi]
      _ = a := hfix a ha j
  obtain ⟨a,ha⟩ := hne
  exact ⟨a,ha,fun q hq _ => (hc q hq).resolve_left fun h => hex ⟨q,hq,h⟩⟩

-- If each fork can pay for its next forks at this rate, multiplication
-- cancels all but the initial fork. Pick one predecessor at joins.
lemma close_group {A : Finset ℕ} {R : ℕ → ℕ → Prop}
    (hb : ∀ p ∈ A, 3^11 ≤ p^2)
    (hc : ∃ a ∈ A, ∀ q ∈ A, q ≠ a → ∃ p ∈ A, R p q)
    (hbad : (A.sup id)^2 < 3^(11*A.card)) :
    ∃ p ∈ A, ∃ Q : Finset ℕ, Q ⊆ A ∧ Q.Nonempty ∧ (∀ q ∈ Q, R p q) ∧
      p^2 < 3^11 * (∏ q ∈ Q, q)^2 := by
  classical
  obtain ⟨a,ha,hp⟩ := hc
  have hpa (q : ℕ) (hq : q ∈ A.erase a) : ∃ p ∈ A, R p q :=
    hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1
  choose! g hg using hpa
  let Q (p : ℕ) := (A.erase a).filter fun q => g q = p
  have he : (∏ p ∈ A, ∏ q ∈ Q p, q) = ∏ q ∈ A.erase a, q :=
    prod_fiberwise_of_maps_to (fun q hq => (hg q hq).1) (fun x => x)
  by_contra! hn
  have hrow (p : ℕ) (hp : p ∈ A) : 3^11 * (∏ q ∈ Q p, q)^2 ≤ p^2 := by
    by_cases hq : (Q p).Nonempty
    · apply hn p hp (Q p) ((filter_subset _ _).trans (erase_subset _ _)) hq
      intro q h
      obtain ⟨hq',hgq⟩ := mem_filter.mp h
      exact hgq ▸ (hg q hq').2
    rw [not_nonempty_iff_eq_empty.mp hq,prod_empty,one_pow,mul_one]
    exact hb p hp
  have hpow := prod_le_prod' hrow
  rw [prod_mul_distrib, prod_const, prod_pow, he, prod_pow, ←pow_mul,
    ← mul_prod_erase A (fun t => t) ha, mul_pow] at hpow
  have hpos : 0 < (∏ q ∈ A.erase a, q)^2 := by
    apply pow_pos
    apply prod_pos
    intro q hq
    have := hb q (mem_erase.mp hq).2
    by_contra! hh
    rw [show q = 0 by omega] at this
    norm_num at this
  exact (not_le_of_gt hbad) ((Nat.le_of_mul_le_mul_right hpow hpos).trans
    (Nat.pow_le_pow_left (le_sup (f := id) ha) _))

lemma extra_needed {m b e l : ℕ} (hl : l ≤ 1+b+e)
    (hb : 3^(11*b) ≤ m^2) (h : m < 9^l) :
    7*b < 4*(e+1) := by
  have ht := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [show (9:ℕ) = 3^2 by decide, ←pow_mul,←pow_mul] at ht
  by_contra! hn
  exact (not_le_of_gt ht) ((Nat.pow_le_pow_right (by decide) (by omega)).trans hb)

set_option maxHeartbeats 4800000 in
lemma combine (h₁ : H1) (h₂ : H2) (m : ℕ) (T : Finset ℕ) :
    let h := fun p : ℕ => (p^2+p+1)/3
    m ∈ T →
    (∀ q ∈ T, 243 ≤ q ∧ q ≤ m ∧ q.Prime ∧ q % 3 = 1) →
    (∀ q ∈ T, q ≠ m → ∃ p ∈ T, q ∈ (h p).primeFactors ∧ 3*q ≤ 2*p+1) →
    (∀ p ∈ T, ∀ q ∈ (h p).primeFactors, 243 ≤ q ∧ (3*q ≤ 2*p+1 → q ∈ T)) →
    (∀ q ∈ (h m).primeFactors, q < m) →
    9 ^ (T.filter fun p => (h p).Prime).card ≤ m := by
  intro h
  let K (p : ℕ) := (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
  let top (p : ℕ) := (K p).filter fun q => ((K p).filter fun r => q < r).card < 2
  let V (p : ℕ) := ∏ q ∈ K p, q
  let Z := T.filter fun p => (h p).Prime
  let I := T.filter fun p => ¬ (h p).Prime
  let A := I.filter fun p => 2 ≤ (K p).card
  let W := I.filter fun p => 3 ≤ (K p).card
  let D := W.biUnion K \ W.biUnion top
  intro hm hw hp hk hend
  have hm0 := (hw m hm).1
  have si : I ⊆ T := filter_subset _ _
  have sa : A ⊆ T := (filter_subset _ _).trans si
  have sw : W ⊆ T := (filter_subset _ _).trans si
  have smw : insert m W ⊆ T := insert_subset_iff.mpr ⟨hm,sw⟩
  have h0 (p : ℕ) (ha : p ∈ T) : 0 < p := (hw p ha).2.2.1.pos
  have rough (p : ℕ) (ha : p ∈ T) : 243 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧
      ∀ q ∈ (h p).primeFactors, 243 ≤ q :=
    ⟨(hw p ha).1,(hw p ha).2.2.1,(hw p ha).2.2.2,fun q hq => (hk p ha q hq).1⟩
  have closed (p : ℕ) (ha : p ∈ T) : K p ⊆ T := by
    intro q hq
    obtain ⟨hq',hb⟩ := mem_filter.mp hq
    exact (hk p ha q hq').2 hb
  have nearby (p : ℕ) (ha : p ∈ T) (x : ℕ) (hx : x ∈ insert p (K p ∪ (K p).biUnion K)) :
      ∀ r ∈ (h x).primeFactors, 243 ≤ r := by
    apply (rough x _).2.2.2
    rcases mem_insert.mp hx with rfl|hx
    · exact ha
    rcases mem_union.mp hx with hx|hx
    · exact closed p ha hx
    obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
    exact closed q (closed p ha hq) hx
  have lower (p : ℕ) (ha : p ∈ T) (q : ℕ) (hq : q ∈ K p) : 243 ≤ q :=
    (hw q (closed p ha hq)).1
  have down (p : ℕ) (ha : p ∈ T) (q : ℕ) (hq : q ∈ K p) : q < p := by
    have := lower p ha q hq
    have hh : 3*q ≤ 2*p+1 := (mem_filter.mp hq).2
    omega
  have inside (p : ℕ) (ha : p ∈ T) (q : ℕ) (hq : q ∈ K p) : p ∈ I := by
    refine mem_filter.mpr ⟨ha,?_⟩
    intro ht
    have hf := (mem_filter.mp hq).1
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hf) ht).mp
      (Nat.dvd_of_mem_primeFactors hf)
    have hg : p < h p := by
      have := (hw p ha).1
      unfold h
      have : 3*(p+1) ≤ p^2+p+1 := by nlinarith
      omega
    have := down p ha q hq
    omega
  have parent (q : ℕ) (hq : q ∈ T) (hne : q ≠ m) : ∃ p ∈ I, q ∈ K p := by
    obtain ⟨p,ht,hf,hb⟩ := hp q hq hne
    have hq' : q ∈ K p := mem_filter.mpr ⟨hf,hb⟩
    exact ⟨p,inside p ht q hq',hq'⟩
  have cost (p : ℕ) (ha : p ∈ T) : V p ≤ h p := by
    have hh := (hw p ha).1
    exact Nat.le_of_dvd (show 0 < h p by unfold h; omega)
      ((prod_dvd_prod_of_subset _ _ (fun q : ℕ => q)
        (show K p ⊆ (h p).primeFactors from filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd (h p)))
  have hpaths (d : ℕ) := contract (fun p h => (hw p (si h)).2.1) si
    (fun p h => down p (si h)) parent d (fun p h => lower p (si h))
  have hbadA : ∀ p ∈ A, 243 ≤ p ∧ p ≤ m ∧ (p ≠ m → 3*p ≤ 2*m+1) := by
    intro p ha
    refine ⟨(hw p (sa ha)).1,(hw p (sa ha)).2.1,fun hn => ?_⟩
    obtain ⟨q,hq,_,hb⟩ := hp p (sa ha) hn
    have := (hw q hq).2.1
    omega
  change 9^Z.card ≤ m
  by_contra! hbad
  have ht : (∏ p ∈ I, p) * (∏ p ∈ Z, p) = ∏ p ∈ T, p := by
    rw [mul_comm]
    exact prod_filter_mul_prod_filter_not T (fun p => (h p).Prime) (fun i => i)
  have hprod : (∏ p ∈ A, p) * (∏ p ∈ Z, p) ≤ m * ∏ p ∈ A, V p :=
    telescope hm h0 si ht parent fun p h q hq =>
      ⟨h0 q (closed p (si h) hq),(down p (si h) q hq).le⟩
  have hZ : 729^Z.card ≤ 12 * ∏ p ∈ Z, p :=
    product_seven fun p h => rough p (mem_filter.mp h).1
  have hc := demand (prod_pos fun p h => h0 p (sa h)) hprod hZ hbad
  have hmany := many_forks hm0 hbadA (fun p h => cost p (sa h)) hc
  have ha' : A.Nonempty := card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 3) (hmany.trans (card_le_card (filter_subset _ _))))
  have deg (p : ℕ) (ha : p ∈ A) : 2 ≤ (K p).card := (mem_filter.mp ha).2
  have rootmem (hk : 2 ≤ (K m).card) : m ∈ A := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (K m).card by omega)
    exact mem_filter.mpr ⟨inside m hm q hq,hk⟩
  have hfst := first_fork deg rootmem ha' (lower m hm) (hpaths 2)
  have hsup : (A.sup id)^2 ≤ m^2 :=
    Nat.pow_le_pow_left (Finset.sup_le_iff.mpr (fun p h => (hw p (sa h)).2.1)) _
  have hB : 3^(11*A.card) ≤ m^2 := by
    by_cases hgood : 3^(11*A.card) ≤ (A.sup id)^2
    · exact hgood.trans hsup
    have hmin (p : ℕ) (hp : p ∈ A) := fork_min (deg p hp) (lower p (sa hp)) (cost p (sa hp))
    have hlocal := close_group hmin hfst (lt_of_not_ge hgood)
    refine le_trans (h₁ A ?_ (fun p h => nearby p (sa h)) hfst hmany ?_ hlocal) hsup
    · intro p ha
      obtain ⟨hl,_,hpr,h3⟩ := hw p (sa ha)
      exact ⟨hl,hpr,h3,deg p ha⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hsup) hc
  have hwdeg (p : ℕ) (hp : p ∈ W) : 3 ≤ (K p).card := (mem_filter.mp hp).2
  have hv : T.card ≤ I.card + 1 + A.card + D.card := vertex_cover parent
  have hcard : Z.card + I.card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun p => (h p).Prime)
  have hneed := extra_needed (show Z.card ≤ 1+A.card+D.card by omega) hB hbad
  have hA3 : 3 ≤ A.card := hmany.trans (card_le_card (filter_subset _ _))
  have hva : W.card ≤ A.card := card_le_card fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,le_trans (by decide : 2 ≤ 3) (hwdeg p hp)⟩
  have hd5 : 5 ≤ D.card := by omega
  have hd : D ≠ ∅ := card_pos.mp (by omega) |>.ne_empty
  have hD : 3^(22*(D.card+1)) ≤ m^7 := by
    by_cases hpay : 150000 * (∏ q ∈ D, q) ≤ m^2
    · refine surplus_pay (product_thousand fun q hq => rough q ?_) hpay
      obtain ⟨p,hp,hq⟩ := mem_biUnion.mp (mem_sdiff.mp hq).1
      exact closed p (sw hp) hq
    have hw2 : 2 ≤ W.card := by
      by_contra! hlow
      rcases (show W.card = 0 ∨ W.card = 1 by omega) with he|he
      · apply hd
        simp [D,card_eq_zero.mp he]
      obtain ⟨p,he⟩ := card_eq_one.mp he
      have hp : p ∈ W := by rw [he]; exact mem_singleton_self _
      have ht := sw hp
      have he' : D = K p \ top p := by simp [D,he]
      apply hpay
      rw [he']
      exact (one_fork (hw p ht).1 (le_trans (by decide : 2 ≤ 3) (hwdeg p hp))
        (lower p ht) (cost p ht)).trans (Nat.pow_le_pow_left (hw p ht).2.1 2)
    exact h₂ m W (fun p h => hw p (smw h)) (fun p h => nearby p (smw h))
      hend hwdeg (hpaths 3) hw2 hd5 (show 7*W.card < 4*(D.card+1) by omega) (lt_of_not_ge hpay)
  exact (not_le_of_gt hbad) (branch_arithmetic (by omega) hB hD)

-- Proof of the implication
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ m T h hm hw hp hk hend _
  exact combine h₁ h₂ m T hm hw hp hk hend

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R2

import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2
-- Credit: @a458312

/-
Reconstruction from six powers when the largest prime is at least 2^86.

Write a=2*product of scales, b=product of moments and c=product of
geometric sums on the smaller seven primes. Then f=c/(a-b) is the
last exponent, and (f*b+c-1)/((f+1)*a-((f+1)*b+c))+1 is the last prime.
The relative error in replacing b by a is at most 1/40000000000.
Consequently any one of the seven exponents is determined by the other
six. The normalized moments for the seventh prime have disjoint ranges
at this precision. Checking 28 pairs of adjacent endpoints and six
tails gives a selector for that prime as well.

H1 and H2 are the large-prime tests, grouped by the computed seventh
prime. H3 uses the same reconstruction in the intermediate interval.
In each case the only free data are the exponents on 5,7,11,13,17,19.
H4 covers the finite lower range. It still recovers the last prime
by division and has separate rank and height bounds up to 743.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

/- Use logarithmic weights for the first seven primes and a separate weight for the last. -/

lemma small_weighted_power {p d k : ℕ} (hp : 5 ≤ p) (h : p^d ≤ 2^k) :
    d*(p^16).log2 ≤ 16*k := by
  have v : 2^((p^16).log2) ≤ p^16 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self _ (pow_pos (by omega : 0 < p) 16).ne'
  have b : 2^(d*(p^16).log2) ≤ 2^(16*k) := by
    rw [mul_comm d,mul_comm 16, pow_mul,pow_mul]
    refine (Nat.pow_le_pow_left v _).trans ?_
    rw [← pow_mul,mul_comm 16,pow_mul]
    exact Nat.pow_le_pow_left h _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

lemma weighted_ranks {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s)
    (lo : ∀ i ∈ s.erase z,5 ≤ i ∧ i ≤ 73)
    {b w : ℕ} (zw : 2^w ≤ z)
    (upper : ∀ i ∈ s, i^e i ≤ 2^(b*2^((s.filter fun j => j^e j < i^e i).card))) :
    (∏ i ∈ s,(e i+1))*((∏ i ∈ s.erase z,(i^16).log2)*w) ≤ (b+w)*(16*(b+7))^7*2^28 ∧
    w*e z ≤ b*128 := by
  let r (i : ℕ) := (s.filter fun j => j^e j < i^e i).card
  have cs : (s.erase z).card=7 := by rw [card_erase_of_mem hz,hs]
  have point (i : ℕ) (hi : i ∈ s.erase z) : (e i+1)*(i^16).log2 ≤ 16*(b+7)*2^r i := by
    obtain ⟨hl,hu⟩ := lo i hi
    have g : e i*(i^16).log2 ≤ 16*(b*2^r i) :=
      small_weighted_power hl (upper i (mem_of_mem_erase hi))
    have h : (i^16).log2 ≤ 112 := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_mono_right (b:=2) ((Nat.pow_le_pow_left hu 16).trans (by decide : 73^16 ≤ 2^112))).trans_eq
        (Nat.log_pow (by decide : 1 < 2) 112)
    have v : 0 < 2^r i := by positivity
    linarith only [g,h,v]
  have wbd : w*e z ≤ b*2^r z := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left zw (e z)).trans (upper z hz)
  have zbd : (e z+1)*w ≤ (b+w)*2^r z := by
    have p : 0 < 2^r z := by positivity
    linarith only [wbd,Nat.mul_le_mul_left w p]
  have step : (∏ i ∈ s.erase z,(e i+1)*(i^16).log2) ≤ ∏ i ∈ s.erase z,16*(b+7)*2^r i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) point
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum,cs] at step
  have sum : 2*(∑ i ∈ s,r i)+s.card ≤ s.card*s.card := total_rank _ (fun j => j^e j)
  rw [← add_sum_erase _ _ hz,hs] at sum
  have bd : r z+(∑ i ∈ s.erase z,r i) ≤ 28 := by omega
  constructor
  · rw [← prod_erase_mul _ _ hz,mul_mul_mul_comm,mul_comm]
    apply (Nat.mul_le_mul zbd step).trans
    rw [mul_mul_mul_comm,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bd)
  have m : s.filter (fun j => j^e j < z^e z) ⊆ s.erase z := by
    intro i hi
    obtain ⟨h,lt⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun h => (lt_irrefl (z^e z)) (h ▸ lt),h⟩
  have l : r z ≤ 7 := (card_le_card m).trans_eq cs
  exact wbd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) l))

/- Minimum logarithmic weight of the seven smaller primes. -/

lemma weight_min {s : Finset ℕ} {z : ℕ} (hz : z ∈ s) (pr : ∀ i ∈ s,Nat.Prime i)
    (shape : ∃ d t u v : ℕ, s.erase z = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < z ∧
    ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
    (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
    (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
    (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
    (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
    (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
    (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29))) :
    29 ≤ z ∧ 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2) ∧
    (∏ i ∈ s.erase z,(i-1)) ≤ 59719680 ∧ (∀ i ∈ s.erase z,i ≤ 73) := by
  obtain ⟨d,t,u,v,row,hd,dt,tu,uv,vz,h⟩ := shape
  have pv := pr v (mem_of_mem_erase (a:=z) (by rw [row];simp))
  have pz := pr z hz
  have ranges : 13 ≤ d ∧ 17 ≤ t ∧ 19 ≤ u ∧ v ≤ 73 := by
    rcases h with a|a|a|a|a|a|a <;> omega
  have lv : 23 ≤ v := by
    by_contra! e
    have low : 20 ≤ v := by omega
    interval_cases v <;> revert pv <;> decide
  have lz : 29 ≤ z := by
    by_contra! e
    have low : 24 ≤ z := by omega
    interval_cases z <;> revert pz <;> decide
  have c (m n : ℕ) {x : ℕ} (a : m ≤ x) (g : 2^n ≤ m^16) : n ≤ (x^16).log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (g.trans (Nat.pow_le_pow_left a 16))
  refine ⟨lz,?_,?_,?_⟩
  · rw [row]
    simp only [prod_insert (show 5 ∉ ({7,11,d,t,u,v} : Finset ℕ) by simp; omega),
      prod_insert (show 7 ∉ ({11,d,t,u,v} : Finset ℕ) by simp; omega),
      prod_insert (show 11 ∉ ({d,t,u,v} : Finset ℕ) by simp; omega),
      prod_insert (show d ∉ ({t,u,v} : Finset ℕ) by simp; omega),
      prod_insert (show t ∉ ({u,v} : Finset ℕ) by simp; omega),
      prod_insert (show u ∉ ({v} : Finset ℕ) by simp; omega),prod_singleton]
    exact Nat.mul_le_mul (c 5 37 le_rfl (by decide)) (Nat.mul_le_mul (c 7 44 le_rfl (by decide))
      (Nat.mul_le_mul (c 11 55 le_rfl (by decide)) (Nat.mul_le_mul (c 13 59 ranges.1 (by decide))
        (Nat.mul_le_mul (c 17 65 ranges.2.1 (by decide)) (Nat.mul_le_mul
          (c 19 67 ranges.2.2.1 (by decide)) (c 23 72 lv (by decide)))))))
  · rw [row]
    rw [prod_insert (by simp;omega),prod_insert (by simp;omega),prod_insert (by simp;omega),
      prod_insert (by simp;omega),prod_insert (by simp;omega),prod_insert (by simp;omega),prod_singleton]
    rcases h with ⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩
    all_goals norm_num only [Nat.reduceSub]; omega
  intro i hi
  rw [row] at hi
  simp only [mem_insert,mem_singleton] at hi
  omega

lemma fee_above {s : Finset ℕ} {z : ℕ} (row : 743 < z → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase z={5,7,11,13,17,19,q})
    (l : 743 < z) : (∏ i ∈ s.erase z,(i-1)) ≤ 29859840 := by
  obtain ⟨q,hq,r⟩ := row l
  rw [r]
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel

/- A size bound for the marked factor and a stronger unmarked bound for finite prime intervals. -/

lemma common_budget {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s)
    (lo : ∀ i ∈ s.erase z,5 ≤ i ∧ i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    {b w : ℕ} (zw : 2^w ≤ z) (u : ∀ i ∈ s, i^e i ≤ 2^(b*2^((s.filter fun j => j^e j < i^e i).card))) :
    (∀ i ∈ s, i^e i ≤ 2^(b*2^((s.filter fun j => j^e j < i^e i).card))) ∧
    (∏ i ∈ s,(e i+1))*(1656493581600*w) ≤ (b+w)*(16*(b+7))^7*2^28 ∧
    w*e z ≤ b*128 := by
  obtain ⟨x,y⟩ := weighted_ranks (e:=e) hs hz lo zw u
  exact ⟨u,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w price)).trans x,y⟩

lemma before_limit {s : Finset ℕ} {e : ℕ → ℕ} {z k : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ k * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    {b w : ℕ} (zw : 2^w ≤ z) (bound : k*z^2 ≤ 2^b) :
    (∀ i ∈ s, i^e i ≤ 2^(b*2^((s.filter fun j => j^e j < i^e i).card))) ∧
    (∏ i ∈ s,(e i+1))*(1656493581600*w) ≤ (b+w)*(16*(b+7))^7*2^28 ∧
    w*e z ≤ b*128 := by
  have pos (i : ℕ) (hi : i ∈ s) : 0 < i^e i := pow_pos (by have := hp i hi; omega) _
  have cap (i : ℕ) (hi : i ∈ s) :
      i^e i ≤ 2^b * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j := by
    refine (threshold _ ⟨i,hi,le_rfl⟩).trans (Nat.mul_le_mul_right _ (le_trans ?_ bound))
    apply Nat.mul_le_mul_left
    split
    · exact le_rfl
    exact Nat.one_le_pow _ _ (show 0<z from lt_of_lt_of_le (by decide) (hp _ hz))
  apply common_budget (e:=e) hs hz (fun i hi => ⟨hp i (mem_of_mem_erase hi),lo i hi⟩) price zw
  intro i hi
  rw [pow_mul]
  exact rank_ceiling (v:=fun i => i^e i) pos cap i hi

lemma after_limit {s : Finset ℕ} {e : ℕ → ℕ} {z k : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ k * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    (he : 0 < e z) {w m : ℕ} (zw : 2^w ≤ z) (bound : k ≤ 2^m) :
    let b := 3*m
    (∀ i ∈ s, i^e i ≤ 2^(b*2^((s.filter fun j => j^e j < i^e i).card))) ∧
    (∏ i ∈ s,(e i+1))*(1656493581600*w) ≤ (b+w)*(16*(b+7))^7*2^28 ∧
    w*e z ≤ b*128 := by
  have zero : 0 ∉ s := fun h => by have := hp 0 h; omega
  have pos (i : ℕ) (hi : i ∈ s) : 0 < i^e i := pow_pos (by have := hp i hi; omega) _
  have b := marked_size (s:=s) (k:=2^m) (r:=z) (fun i => i^e i) zero pos
    (by have := hp _ hz;omega) ⟨z,hz,Nat.le_self_pow he.ne' _⟩ (by positivity)
    (fun t h => (threshold t h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)))
  apply common_budget (e:=e) hs hz (fun i hi => ⟨hp i (mem_of_mem_erase hi),lo i hi⟩) price zw
  intro i hi
  rw [mul_comm 3, mul_assoc,pow_mul 2 m]
  exact b.2.2 i hi

/- Above the 86-bit threshold the last exponent is unique given the smaller factors. -/

set_option maxHeartbeats 1300000 in
lemma high_price {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    (he : 0 < e z) (hf : (∏ i ∈ s.erase z,(i-1)) ≤ 29859840)
    (initial : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^147)
    (far : 2^86 ≤ z) :
    2*(∏ i ∈ s,(e i+1))*e z < z ∧ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 567 := by
  let k := 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2
  let u := (∏ i ∈ s,(e i+1))
  have fee : k ≤ 24*u*29859840^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)
  change k ≤ 2^147 at initial
  by_cases high : 2^90 ≤ z
  · have price_at {m : ℕ} (h : k ≤ 2^m) :
        u*(1656493581600*90) ≤ (3*m+90)*(16*(3*m+7))^7*2^28 ∧ 90*e z ≤ (3*m)*128 :=
      (after_limit (e:=e) hs hz hp lo price threshold he high h).2
    have a := (price_at initial).1
    have b := (price_at (m:=134) (by omega)).1
    have small : k ≤ 2^133 := by omega
    obtain ⟨c,d⟩ := price_at small
    have l : u ≤ 2^79 := by omega
    have p : e z ≤ 567 := by omega
    refine ⟨?_,small,l,p⟩
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 l) p).trans_lt
      (lt_of_lt_of_le (by decide : 2*2^79*567 < 2^90) high)
  have by_rank {m : ℕ} (h : k ≤ 2^m) :
      u*(1656493581600*86) ≤ (m+180+86)*(16*(m+180+7))^7*2^28 ∧ 86*e z ≤ (m+180)*128 := by
    have c : k*z^2 ≤ 2^(m+180) := by
      rw [pow_add]
      exact Nat.mul_le_mul h ((Nat.pow_le_pow_left (le_of_not_ge high) 2).trans (by decide))
    exact (before_limit (e:=e) hs hz hp lo price threshold far c).2
  have a := (by_rank initial).1
  have k₁ : k ≤ 2^131 := by omega
  obtain ⟨c,d⟩ := by_rank k₁
  have l : u ≤ 2^76 := by omega
  have p : e z ≤ 462 := by omega
  refine ⟨?_,k₁.trans (by decide),l.trans (by decide),p.trans (by decide)⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 l) p).trans_lt
    (lt_of_lt_of_le (by decide : 2*2^76*462 < 2^86) far)

/- The two intervals in which the large-prime reconstruction need not apply. -/

set_option maxHeartbeats 1300000 in
lemma small_price {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    (hf : (∏ i ∈ s.erase z,(i-1)) ≤ 59719680) (initial : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^147)
    (low : 29 ≤ z) (high : z ≤ 743) :
    24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^128 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^72 ∧ e z ≤ 4736 ∧
    24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2*z^2 ≤ 2^148 := by
  let k := 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2
  let u := (∏ i ∈ s,(e i+1))
  have fee : k ≤ 24*u*59719680^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)
  change k ≤ 2^147 at initial
  have above : 2^4 ≤ z := by omega
  have below : z^2 ≤ 2^20 := (Nat.pow_le_pow_left (by omega : z ≤ 2^10) 2).trans (by decide)
  have at_rank {m : ℕ} (h : k ≤ 2^m) :
      u*(1656493581600*4) ≤ (m+20+4)*(16*(m+20+7))^7*2^28 ∧ 4*e z ≤ (m+20)*128 := by
    have c : k*z^2 ≤ 2^(m+20) := by rw [pow_add]; exact Nat.mul_le_mul h below
    exact (before_limit (e:=e) hs hz hp lo price threshold above c).2
  have h0 := (at_rank initial).1
  have h1 := (at_rank (m:=130) (by omega)).1
  have cap : k ≤ 2^128 := by omega
  obtain ⟨a,b⟩ := at_rank cap
  have t : u ≤ 2^72 := by omega
  have d : e z ≤ 4736 := by omega
  refine ⟨cap,t,d,?_⟩
  exact (Nat.mul_le_mul cap below).trans (by rw [← pow_add])

set_option maxHeartbeats 1300000 in
lemma middle_price {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    (hf : (∏ i ∈ s.erase z,(i-1)) ≤ 29859840) (initial : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^147)
    (low : 743 < z) (high : z < 2^86) :
    24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 4337 ∧
    24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2*z^2 ≤ 2^305 := by
  let k := 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2
  let u := (∏ i ∈ s,(e i+1))
  have fee : k ≤ 24*u*29859840^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)
  change k ≤ 2^147 at initial
  have above : 2^9 ≤ z := by omega
  have below : z^2 ≤ 2^172 := (Nat.pow_le_pow_left (by omega : z ≤ 2^86) 2).trans (by decide)
  have at_rank {m : ℕ} (h : k ≤ 2^m) :
      u*(1656493581600*9) ≤ (m+172+9)*(16*(m+172+7))^7*2^28 ∧ 9*e z ≤ (m+172)*128 := by
    have c : k*z^2 ≤ 2^(m+172) := by rw [pow_add]; exact Nat.mul_le_mul h below
    exact (before_limit (e:=e) hs hz hp lo price threshold above c).2
  have h0 := (at_rank initial).1
  have h1 := (at_rank (m:=134) (by omega)).1
  have cap : k ≤ 2^133 := by omega
  obtain ⟨a,b⟩ := at_rank cap
  have t : u ≤ 2^79 := by omega
  have d : e z ≤ 4337 := by omega
  refine ⟨cap,t,d,?_⟩
  exact (Nat.mul_le_mul cap below).trans (by rw [← pow_add])

/- Aggregate the rank bounds without spending an extra rank at the top. -/

lemma dyadic_rank_sum (s : Finset ℕ) (x : ℕ → ℕ) :
    (∑ i ∈ s, 2^((s.filter fun j => x j < x i).card))+1 ≤ 2^s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,top⟩ := s.exists_max_image x h
    let r := s.erase i
    have same (j : ℕ) (hj : j ∈ r) :
        s.filter (fun k => x k < x j) = r.filter (fun k => x k < x j) := by
      have g := top j (mem_of_mem_erase hj)
      ext k
      simp only [r,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨fun e => h.2.not_ge (e.symm ▸ g),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    have sub : s.filter (fun k => x k < x i) ⊆ r := by
      intro k hk
      obtain ⟨m,l⟩ := mem_filter.mp hk
      exact mem_erase.mpr ⟨fun e => (lt_irrefl (x i)) (e ▸ l),m⟩
    have c := ih r (erase_ssubset hi)
    have a : (∑ j ∈ r,2^((s.filter fun k => x k < x j).card)) =
        ∑ j ∈ r,2^((r.filter fun k => x k < x j).card) :=
      sum_congr rfl fun j hj => by rw [same j hj]
    rw [← add_sum_erase _ _ hi,a,add_assoc]
    have p : r.card+1=s.card := card_erase_add_one hi
    rw [← p,pow_succ,mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (card_le_card sub)) c

lemma size_from_ranks {s : Finset ℕ} {e : ℕ → ℕ} {b : ℕ} (hs : s.card=8)
    (hp : ∀ i ∈ s,5 ≤ i) (h : ∀ i ∈ s, i^e i ≤ 2^(b*2^((s.filter fun j => j^e j < i^e i).card))) :
    (∏ i ∈ s,i^e i) ≤ 2^(b*255) ∧ ∀ i ∈ s, 37*e i ≤ 2048*b := by
  let r (i : ℕ) := (s.filter fun j => j^e j < i^e i).card
  constructor
  · have step : (∏ i ∈ s,i^e i) ≤ ∏ i ∈ s, 2^(b*2^r i) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) h
    have sum : (∑ i ∈ s,2^r i)+1 ≤ 2^s.card := dyadic_rank_sum s (fun j => j^e j)
    rw [hs] at sum
    rw [prod_pow_eq_pow_sum,← mul_sum] at step
    exact step.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  intro i hi
  have g : 37 ≤ (i^16).log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) ((by decide : 2^37 ≤ 5^16).trans (Nat.pow_le_pow_left (hp i hi) 16))
  have sub : s.filter (fun k => k^e k < i^e i) ⊆ s.erase i := by
    intro k hk
    obtain ⟨m,l⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨fun v => (lt_irrefl (i^e i)) (v ▸ l),m⟩
  have t : r i ≤ 7 := (card_le_card sub).trans_eq (by rw [card_erase_of_mem hi,hs])
  have u : 2^r i ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) t
  have p : e i*(i^16).log2 ≤ 16*(b*2^r i) := small_weighted_power (hp i hi) (h i hi)
  linarith only [Nat.mul_le_mul_left (e i) g,p,Nat.mul_le_mul_left b u]

/- Bounds specialized to each interval for the largest prime. -/

set_option maxHeartbeats 1300000 in
lemma region_bounds {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    (he : 0 < e z) (hf : (∏ i ∈ s.erase z,(i-1)) ≤ 59719680)
    (initial : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^147) (lz : 29 ≤ z) (row : 743 < z → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase z={5,7,11,13,17,19,q}) :
    (z ≤ 743 → 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^128 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^72 ∧ e z ≤ 4736 ∧
    (∏ i ∈ s,i^e i) ≤ 2^37740 ∧ (∀ i ∈ s,e i ≤ 8192) ∧
    (∀ i ∈ s, i^e i ≤ 2^(148*2^((s.filter fun j => j^e j < i^e i).card)))) ∧
    (743 < z → z < 2^86 → 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 4337 ∧
    (∏ i ∈ s,i^e i) ≤ 2^77775 ∧ (∀ i ∈ s,e i ≤ 16882) ∧
    (∀ i ∈ s, i^e i ≤ 2^(305*2^((s.filter fun j => j^e j < i^e i).card)))) ∧
    (2^86 ≤ z → 2*(∏ i ∈ s,(e i+1))*e z < z ∧ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 567 ∧
    (∏ i ∈ s,i^e i) ≤ 2^101745 ∧ (∀ i ∈ s,e i ≤ 22085) ∧
    (∀ i ∈ s, i^e i ≤ 2^(399*2^((s.filter fun j => j^e j < i^e i).card)))) := by
  refine ⟨?_,?_,?_⟩
  · intro l
    obtain ⟨p,t,u,k⟩ := small_price (e:=e) hs hz hp lo price threshold hf initial lz l
    have r := (before_limit (e:=e) hs hz hp lo price threshold (w:=4) (by omega) k).1
    obtain ⟨n,w⟩ := size_from_ranks (e:=e) hs hp r
    rw [show 148*255=37740 by decide] at n
    refine ⟨p,t,u,n,?_,r⟩
    intro i hi
    have g := w i hi
    omega
  · intro l y
    obtain ⟨p,t,u,k⟩ := middle_price (e:=e) hs hz hp lo price threshold
      (fee_above row l) initial l y
    have r := (before_limit (e:=e) hs hz hp lo price threshold (w:=9) (by omega) k).1
    obtain ⟨n,w⟩ := size_from_ranks (e:=e) hs hp r
    rw [show 305*255=77775 by decide] at n
    refine ⟨p,t,u,n,?_,r⟩
    intro i hi
    have g := w i hi
    omega
  intro l
  obtain ⟨m,p,t,u⟩ := high_price (e:=e) hs hz hp lo price threshold he
    (fee_above row (lt_of_lt_of_le (by decide) l)) initial l
  have r := (after_limit (e:=e) hs hz hp lo price threshold he l p).1
  obtain ⟨n,w⟩ := size_from_ranks (e:=e) hs hp r
  rw [show (3*133)*255=101745 by decide] at n
  refine ⟨m,p,t,u,n,?_,r⟩
  intro i hi
  have g := w i hi
  omega

/- Ordering normalized moments without rational division. -/

lemma fraction_chain {a b d m n k : ℕ} (p : 0 < n)
    (u : a*n ≤ b*m) (v : b*k ≤ d*n) : a*k ≤ d*m := by
  apply Nat.le_of_mul_le_mul_right _ p
  linarith only [Nat.mul_le_mul_right k u,Nat.mul_le_mul_right m v]

lemma ordered_moments {p i j : ℕ} (hp : 2 ≤ p) (le : i ≤ j) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    M p i*Z p j ≤ M p j*Z p i := by
  intro M Z
  let G (d : ℕ) := ∑ x ∈ range (d+1),p^x
  have pos := show 0 < p by omega
  have geom (d : ℕ) : (p-1)*G d+1=p*p^d := (local_facts.1 hp _).1
  have mom (d : ℕ) : (p-1)*M p d+G d=p*Z p d := (local_facts.1 hp _).2
  have step (d : ℕ) : M p d*Z p (d+1) ≤ M p (d+1)*Z p d := by
    have recg : G (d+1)=p*G d+1 := by
      have g := geom (d+1)
      rw [pow_succ] at g
      apply Nat.eq_of_mul_eq_mul_left (show 0<p-1 by omega)
      linarith only [g,Nat.sub_add_cancel (by omega : 1 ≤ p),congrArg (fun x : ℕ => p*x) (geom d)]
    have sm : d+1 ≤ G d := by
      calc
        _ = ∑ _x ∈ range (d+1), 1 := by simp
        _ ≤ _ := sum_le_sum fun x _ => Nat.one_le_pow _ _ pos
    have v : G (d+1)*Z p d ≤ G d*Z p (d+1) := by
      have z := sm.trans (Nat.le_mul_of_pos_left _ pos)
      unfold Z
      rw [recg,pow_succ]
      linarith only [Nat.mul_le_mul_right (p^d) z]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [v,congrArg (fun x : ℕ => x*Z p d) (mom (d+1)),
      congrArg (fun x : ℕ => x*Z p (d+1)) (mom d)]
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact fraction_chain (show 0 < Z p j from local_facts.2.1 hp _) ih (step j)

lemma upper_moment {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    M p i*(p-1) ≤ p*Z p i := by
  intro M Z
  rw [mul_comm]
  exact le_of_add_le_left (local_facts.1 hp i).2.le

/- Finite comparisons for an infinite pair of sequences of moments. -/

lemma scale_mono {a b m n : ℕ} (h : a*n ≤ b*m) (k : ℕ) : k*a*n ≤ k*b*m := by
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ h

lemma separation_test {p q i j c : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hi : 0 < i) :
    let V (p d : ℕ) := (p*((d+1)*(p-1)-1)*p^d+1)/(p-1)^2
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    40000000000*q*Z p c ≤ 39999999999*V p c*(q-1) →
    (∀ x : ℕ, 1 ≤ x → x < c → ∃ k : ℕ,
      40000000000*V q k*Z p x ≤ 39999999999*V p x*Z q k ∧
      40000000000*V p x*Z q (k+1) ≤ 39999999999*V q (k+1)*Z p x) →
    40000000000*M q j*Z p i ≤ 39999999999*M p i*Z q j ∨
    40000000000*M p i*Z q j ≤ 39999999999*M q j*Z p i := by
  intro V M Z high sep
  have eq {p : ℕ} (h : 2 ≤ p) (x : ℕ) : V p x=M p x := by
    have e : (p-1)^2*M p x=p*((x+1)*(p-1)-1)*p^x+1 := (local_facts.2.2.2.1 h x).1
    unfold V
    rw [← e,Nat.mul_div_cancel_left _ (pow_pos (show 0<p-1 by omega) _)]
  have jp (x : ℕ) : 0 < Z q x := local_facts.2.1 hq x
  by_cases y : c ≤ i
  · left
    rw [eq hp] at high
    have u := fraction_chain (show 0 < q-1 by omega)
      (scale_mono (upper_moment hq j) 40000000000) high
    exact fraction_chain (show 0 < Z p c from local_facts.2.1 hp c)
      u (scale_mono (ordered_moments hp y) 39999999999)
  obtain ⟨k,l,r⟩ := sep i hi (not_le.mp y)
  rw [eq hq,eq hp] at l
  rw [eq hp,eq hq] at r
  rcases le_or_gt j k with u|u
  · exact Or.inl (fraction_chain (jp k) (scale_mono (ordered_moments hq u) 40000000000) l)
  exact Or.inr (fraction_chain (jp (k+1)) r
    (scale_mono (ordered_moments hq (show k+1 ≤ j from u)) 39999999999))

/- The gaps between the four possible seventh primes exceed the error in the truncated equation. -/

set_option maxHeartbeats 3200000 in
lemma disjoint_moments {p q i j : ℕ} (hp : p ∈ ({23,29,31,37} : Finset ℕ))
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (lt : p < q) (hi : 0 < i) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    40000000000*M q j*Z p i ≤ 39999999999*M p i*Z q j ∨
    40000000000*M p i*Z q j ≤ 39999999999*M q j*Z p i := by
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> try omega
  · refine separation_test (c:=4) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨5,by decide +kernel,by decide +kernel⟩
    · exact ⟨16,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=3) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨8,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=2) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨3,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=15) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨2,by decide +kernel,by decide +kernel⟩
    · exact ⟨4,by decide +kernel,by decide +kernel⟩
    · exact ⟨5,by decide +kernel,by decide +kernel⟩
    · exact ⟨8,by decide +kernel,by decide +kernel⟩
    · exact ⟨10,by decide +kernel,by decide +kernel⟩
    · exact ⟨14,by decide +kernel,by decide +kernel⟩
    · exact ⟨18,by decide +kernel,by decide +kernel⟩
    · exact ⟨25,by decide +kernel,by decide +kernel⟩
    · exact ⟨34,by decide +kernel,by decide +kernel⟩
    · exact ⟨48,by decide +kernel,by decide +kernel⟩
    · exact ⟨73,by decide +kernel,by decide +kernel⟩
    · exact ⟨130,by decide +kernel,by decide +kernel⟩
    · exact ⟨404,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=4) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨5,by decide +kernel,by decide +kernel⟩
    · exact ⟨20,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=6) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨3,by decide +kernel,by decide +kernel⟩
    · exact ⟨8,by decide +kernel,by decide +kernel⟩
    · exact ⟨20,by decide +kernel,by decide +kernel⟩
    · exact ⟨153,by decide +kernel,by decide +kernel⟩

/- Determine the seventh prime by at most three exact comparisons. -/

lemma reject_cross {a b m n x y : ℕ} (p : 0 < n)
    (hi : 39999999999*(a*n) ≤ 40000000000*(b*m)) (lo : b*x < a*y)
    (u : 40000000000*m*y ≤ 39999999999*x*n) : False := by
  linarith only [Nat.mul_le_mul_right y hi,Nat.mul_le_mul_left b u,
    Nat.mul_lt_mul_of_pos_right lo p]

lemma select_prime {a b q : ℕ} (hq : q ∈ ({23,29,31,37} : Finset ℕ)) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    fit q → q = (if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37) := by
  intro M Z j fit valid
  have pos (p : ℕ) (u : p ∈ ({23,29,31,37} : Finset ℕ)) :
      0 < Z p (j p) := by
    simp only [mem_insert,mem_singleton] at u
    exact local_facts.2.1 (by omega : 2 ≤ p) _
  have no (p : ℕ) (u : p ∈ ({23,29,31,37} : Finset ℕ)) (lt : p < q) :
      ¬fit p := by
    intro w
    have d := disjoint_moments (i:=j p) (j:=j q) u hq lt w.1
    rcases d with x|x
    · exact reject_cross (pos _ hq) valid.2.2 w.2.1 x
    exact reject_cross (pos _ u) w.2.2 valid.2.1 x
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · rw [if_pos valid]
  · rw [if_neg (no 23 (by decide) (by decide)),if_pos valid]
  · rw [if_neg (no 23 (by decide) (by decide)),if_neg (no 29 (by decide) (by decide)),if_pos valid]
  rw [if_neg (no 23 (by decide) (by decide)),if_neg (no 29 (by decide) (by decide)),
    if_neg (no 31 (by decide) (by decide))]

/- Recovery of a further exponent from either side of an asymptotic ratio. -/

set_option maxHeartbeats 1400000 in
lemma pivot_division {p d x h m a b : ℕ}
    (dp : 0 < d) (bp : 0 < b) (extra : h+1 ≤ x) (pe : p=d+1)
    (w : d^2*m+p*x=p*d*h*x+1)
    (lo : b*m < a*h*x) (hi : 39999999999*(a*h*x) ≤ 40000000000*(b*m))
    (small : p*h*(h+1) < 40000000000) :
    d*a < p*b ∧ h=p*b/(d*(p*b-d*a)) := by
  have xp : 0 < x := by omega
  have good : (h+1)*d*(d*a)+p*b < (h+1)*d*(p*b) := by
    by_contra! h₁
    have g := Nat.mul_le_mul_right (39999999999*h*x) h₁
    have s := Nat.mul_lt_mul_of_pos_right small (show 0 < d*b*x by positivity)
    have t : d*x+(h+1) ≤ p*x := by rw [pe,add_mul,one_mul];omega
    linarith only [g,s,Nat.mul_le_mul_right ((h+1)*d^2) hi,
      congrArg (fun y : ℕ => 40000000000*b*(h+1)*y) w,
      Nat.mul_le_mul_left (40000000000*b) t,Nat.zero_le (p*b*h*x)]
  have score : d*a < p*b :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ (p*b)) good) (Nat.zero_le _)
  let L := p*b-d*a
  have t : L+d*a=p*b := Nat.sub_add_cancel score.le
  have y : h*(d*L) ≤ p*b := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [congrArg (fun z : ℕ => h*d*x*z) t,
      congrArg (fun z : ℕ => b*z) w,Nat.mul_lt_mul_of_pos_left lo (pow_pos dp 2),bp]
  have z : p*b < (h+1)*(d*L) := by
    linarith only [good,congrArg (fun z : ℕ => (h+1)*d*z) t]
  have pos := Nat.mul_pos dp (Nat.sub_pos_of_lt score)
  exact ⟨score,le_antisymm ((Nat.le_div_iff_mul_le pos).mpr y)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr z))⟩

lemma enough_space {p : ℕ} (hp : 5 ≤ p) {e : ℕ} (he : 0 < e) :
    (e+1)+1 ≤ p^e := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one];omega
    | succ k =>
      have t := Nat.mul_le_mul (ih (Nat.succ_pos k)) hp
      rw [pow_succ]
      omega

/- A seven-factor product in the projected range determines every single exponent given the other six. -/

lemma narrow_estimate {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (hs : s.card=7) (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q}) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let a := 2*(∏ i ∈ s,Z i (e i))
    let b := ∏ i ∈ s,M i (e i)
    let c := ∏ i ∈ s,G i (e i)
    a ≤ b+c → 39999999999*a ≤ 40000000000*b ∧ 54000000000 ≤ ∏ i ∈ s,(e i+1) := by
  intro M G Z a b c high
  have two (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide) (hp _ hi).1
  let R := ∏ i ∈ s,i
  let F := ∏ i ∈ s,(i-1)
  let N := ∏ i ∈ s,i^e i
  let T := ∏ i ∈ s,(e i+1)
  have f : 0 < F := prod_pos fun i hi => by have := hp i hi;omega
  have y : F*c ≤ R*N := by
    unfold F c R N
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact le_of_add_le_left (local_facts.1 (two i hi) (e i)).1.le
  obtain ⟨low,_,_,_,w⟩ := divisor_weight.1 (s:=s) (e:=e) two (fun i hi => (hp i hi).2) hs hq row high
  change 106000000000*R ≤ 4*F*T at w
  have z : a=2*(T*N) := by unfold a Z;rw [prod_mul_distrib]
  have u : 40000000000*c ≤ a := by
    rw [z]
    apply Nat.le_of_mul_le_mul_left _ f
    linarith only [y,Nat.mul_le_mul_right N w,Nat.zero_le (F*c)]
  exact ⟨by omega,low⟩

lemma one_missing {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hm : p ∈ s)
    (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i) (top : p ≤ 37) (ex : e p ≤ 28224) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    let a := 2*(∏ i ∈ s.erase p,Z i (e i))
    let b := ∏ i ∈ s.erase p,M i (e i)
    b*M p (e p) < a*Z p (e p) →
    39999999999*(a*Z p (e p)) ≤ 40000000000*(b*M p (e p)) →
    (p-1)*a < p*b ∧ e p+1=p*b/((p-1)*(p*b-(p-1)*a)) := by
  intro M Z a b lo hi
  have h := hp p hm
  have bp : 0 < b := by
    refine prod_pos ?_
    intro i v
    have facts := hp i (mem_of_mem_erase v)
    exact (Nat.zero_le _).trans_lt (local_facts.2.2.1 (p:=i) (by omega) facts.2).1
  have gap : (p-1)^2*M p (e p)+p*p^e p=p*(p-1)*(e p+1)*p^e p+1 := by
    have m : (p-1)^2*M p (e p) = p*((e p+1)*(p-1)-1)*p^e p + 1 :=
      (local_facts.2.2.2.1 (p:=p) (by omega) (e p)).1
    have g : 1 ≤ (e p+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    linarith only [m,congrArg (fun x : ℕ => p*x*p^e p) (Nat.sub_add_cancel g)]
  have l : p*(e p+1)*(e p+1+1)<40000000000 :=
    (Nat.mul_le_mul (Nat.mul_le_mul top (Nat.succ_le_succ ex)) (Nat.succ_le_succ
      (Nat.succ_le_succ ex))).trans_lt (by decide)
  unfold Z at lo hi
  rw [← mul_assoc a] at lo hi
  exact pivot_division (by omega : 0 < p-1) bp (enough_space h.1 h.2) (by omega) gap lo hi l

/- Two quotient formulas at the largest prime. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405142
-- Credit: @a458312

lemma sum_bounds {q b c f : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f) :
    let l := f*b+c
    let s := ∑ j ∈ range f, q^j*((j+1)*b+c)
    l*q^(f-1) ≤ s ∧ (q-1)*s < l*q^f := by
  dsimp only
  constructor
  · have h := Finset.single_le_sum (f:=fun j => q^j*((j+1)*b+c))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show f-1 < f by omega))
    rw [Nat.sub_add_cancel hf, mul_comm (q^(f-1))] at h
    exact h
  · have lim : (∑ j ∈ range f, q^j*((j+1)*b+c)) ≤
        (∑ j ∈ range f, q^j)*(f*b+c) := by
      rw [sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)) _)
    have geom : (q-1)*(∑ j ∈ range f, q^j) + 1 = q^f := by
      clear lim hf
      induction f with
      | zero => simp
      | succ f ih =>
        rw [sum_range_succ,pow_succ]
        have e := congrArg (fun z : ℕ => z*q^f)
          (Nat.sub_add_cancel (show 1 ≤ q by omega))
        linarith only [ih,e]
    have eq := congrArg (fun z : ℕ => z*(f*b+c)) geom
    have pos : 0 < f*b+c := by positivity
    linarith only [Nat.mul_le_mul_left (q-1) lim,eq,pos]

lemma force_last {q f a b c : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f)
    (e : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let h := (f+1)*a-((f+1)*b+c)
    0 < h ∧ q = (f*b+c-1)/h+1 := by
  let h := (f+1)*a-((f+1)*b+c)
  let r := ∑ j ∈ range f, q^j*((j+1)*b+c)
  have he : h*q^f = r := by
    have shift : (f+1)*a*q^f = ((f+1)*b+c)*q^f + r := by
      have er : r = (∑ j ∈ range f,q^j*(j+1))*b + (∑ j ∈ range f,q^j)*c := by
        unfold r
        rw [sum_mul,sum_mul,← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [sum_range_succ,sum_range_succ] at e
      linarith only [e,er]
    unfold h
    rw [Nat.sub_mul,shift,Nat.add_sub_cancel_left]
  have low : (f*b+c)*q^(f-1) ≤ r := (sum_bounds hq hb hf).1
  have high : (q-1)*r < (f*b+c)*q^f := (sum_bounds hq hb hf).2
  rw [← he] at low high
  have qpos : 0 < q := by omega
  have lh : (q-1)*h < f*b+c := by
    apply (Nat.mul_lt_mul_right (show 0 < q^f by positivity)).mp
    rwa [mul_assoc]
  have rh : f*b+c ≤ q*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(f-1) by positivity)
    rw [mul_comm q h, mul_assoc, ← pow_succ', Nat.sub_add_cancel hf]
    exact low
  have pos : 0 < f*b+c := by positivity
  have hp : 0 < h := by by_contra! h0; rw [show h = 0 by omega,mul_zero] at rh; omega
  have upper := (Nat.div_lt_iff_lt_mul hp).mpr (show f*b+c-1 < q*h by omega)
  have lower := (Nat.le_div_iff_mul_le hp).mpr (show (q-1)*h ≤ f*b+c-1 by omega)
  exact ⟨hp,show q = (f*b+c-1)/h+1 by omega⟩

lemma recover_height {z t f n b c : ℕ}
    (p : 0 < n) (g : n ≤ c)
    (small : b*(f+1)+c < 2*(t*n)*(f+1))
    (near : z*(2*(t*n)*(f+1)) ≤ z*(b*(f+1)+c)+2*(t*n)*(f+1))
    (far : 2*(t*(f+1))*f < z) :
    0 < 2*(t*n)-b ∧ f = c/(2*(t*n)-b) := by
  have hb : b < 2*(t*n) :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ c) small) (Nat.zero_le _)
  let u := 2*(t*n)-b
  have idn : u+b=2*(t*n) := Nat.sub_add_cancel hb.le
  have pos : 0 < u := Nat.sub_pos_of_lt hb
  have upper : c < (f+1)*u := by
    linarith only [small,congrArg (fun x : ℕ => x*(f+1)) idn]
  have low : f*u < c := by
    by_contra! h
    have d : z*u ≤ 2*(t*n)*(f+1) := by
      linarith only [near,Nat.mul_le_mul_left z h,congrArg (fun x : ℕ => z*(x*(f+1))) idn]
    have w := Nat.mul_le_mul_left z (g.trans h)
    have v := Nat.mul_le_mul_left f d
    linarith only [w,v,Nat.mul_lt_mul_of_pos_right far p]
  exact ⟨pos,le_antisymm ((Nat.le_div_iff_mul_le pos).mpr low.le)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr upper))⟩

lemma leading_parameters {s : Finset ℕ} {e : ℕ → ℕ} {z f : ℕ}
    (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i) (hz : 5 ≤ z) (hf : 0 < f) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let a := 2*(∏ i ∈ s,Z i (e i))
    let b := ∏ i ∈ s,M i (e i)
    let c := ∏ i ∈ s,G i (e i)
    let d := (f+1)*a-((f+1)*b+c)
    b*M z f+c*G z f = a*Z z f →
    b < a ∧ 0 < d ∧ z=(f*b+c-1)/d+1 ∧
    (2*((∏ i ∈ s,(e i+1))*(f+1))*f < z → f=c/(a-b) ∧ a ≤ b+c) := by
  intro M G Z a b c d eq
  have pm (i : ℕ) (hi : i ∈ s) : 0 < M i (e i) ∧ i^e i ≤ G i (e i) := by
    obtain ⟨hl,he⟩ := hp i hi
    have g := local_facts.2.2.1 (p:=i) (by omega) he
    exact ⟨(Nat.zero_le _).trans_lt g.1,g.2.1.le⟩
  have pb : 0 < b := prod_pos fun i hi => (pm i hi).1
  have m : a*(z^f*(f+1))=b*M z f+c*G z f := by rw [eq,mul_comm (z^f)]
  obtain ⟨pd,digit⟩ : 0 < d ∧ z=(f*b+c-1)/d+1 := force_last (by omega) pb hf m
  have deficit : b*(f+1)+c < a*(f+1) := by
    unfold d at pd
    rw [mul_comm (f+1) a,mul_comm (f+1) b] at pd
    omega
  have ub : b < a :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ c) deficit) (Nat.zero_le _)
  refine ⟨ub,pd,digit,?_⟩
  intro far
  have bound : z*d ≤ a*(f+1) := by
    rw [digit,add_mul,one_mul]
    have v := Nat.div_mul_le_self (f*b+c-1) d
    have d₁ : d+(b*(f+1)+c) = a*(f+1) := by
      unfold d
      rw [mul_comm (f+1) a,mul_comm (f+1) b,Nat.sub_add_cancel deficit.le]
    have l : f*b+c-1 ≤ b*(f+1)+c := by rw [Nat.mul_succ,mul_comm f b];omega
    omega
  have near : z*(a*(f+1)) ≤ z*(b*(f+1)+c)+a*(f+1) := by
    have dc : d+(b*(f+1)+c)=a*(f+1) := by
      unfold d
      rw [mul_comm (f+1) a,mul_comm (f+1) b,Nat.sub_add_cancel deficit.le]
    linarith only [bound,congrArg (fun x : ℕ => z*x) dc]
  let n := ∏ i ∈ s,i^e i
  have val : a=2*((∏ i ∈ s,(e i+1))*n) := by unfold a Z;rw [prod_mul_distrib]
  have np : 0<n := prod_pos fun i hi => pow_pos (by have := hp i hi;omega) _
  have g : n ≤ c := prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (pm i hi).2
  rw [val] at deficit near
  obtain ⟨_,u⟩ := recover_height np g deficit near far
  rw [← val] at u
  have x := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ub)).mp
    (show 1 ≤ c/(a-b) by rw [← u];exact hf)
  rw [one_mul] at x
  exact ⟨u,by omega⟩

/- Six remaining exponents suffice for a fixed choice of the seven smaller primes. -/

lemma eliminate_three {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (hs : s.card=7) (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q})
    {z f : ℕ} (hz : 5 ≤ z) (hf : 0 < f)
    (ex : ∀ i ∈ s,e i ≤ 28224) (large : 2*((∏ i ∈ s,(e i+1))*(f+1))*f < z) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let a := 2*(∏ i ∈ s,Z i (e i))
    let b := ∏ i ∈ s,M i (e i)
    let c := ∏ i ∈ s,G i (e i)
    let d := (f+1)*a-((f+1)*b+c)
    b*M z f+c*G z f = a*Z z f →
    b < a ∧ 0 < d ∧ z=(f*b+c-1)/d+1 ∧ f=c/(a-b) ∧
    39999999999*a ≤ 40000000000*b ∧ 54000000000 ≤ (∏ i ∈ s,(e i+1)) ∧
    ∀ p ∈ s,
      let u := 2*(∏ i ∈ s.erase p,Z i (e i))
      let v := ∏ i ∈ s.erase p,M i (e i)
      (p-1)*u < p*v ∧ e p+1=p*v/((p-1)*(p*v-(p-1)*u)) := by
  intro M G Z a b c d eq
  obtain ⟨le,pos,dig,after⟩ := leading_parameters (e:=e) hp hz hf eq
  obtain ⟨height,high⟩ := after large
  obtain ⟨sharp,many⟩ := narrow_estimate (e:=e) hs hp hq row high
  refine ⟨le,pos,dig,height,sharp,many,?_⟩
  intro p hm
  have top : p ≤ 37 := by
    have ql : q ≤ 37 := by
      simp only [mem_insert,mem_singleton] at hq
      omega
    rw [row] at hm
    simp only [mem_insert,mem_singleton] at hm
    omega
  apply one_missing (e:=e) hm hp top (ex _ hm)
  · change (∏ i ∈ s.erase p,M i (e i))*M p (e p) <
      (2*(∏ i ∈ s.erase p,Z i (e i)))*Z p (e p)
    rw [prod_erase_mul _ _ hm,mul_assoc,prod_erase_mul _ _ hm]
    exact le
  change 39999999999*((2*(∏ i ∈ s.erase p,Z i (e i)))*Z p (e p)) ≤
    40000000000*((∏ i ∈ s.erase p,M i (e i))*M p (e p))
  rw [mul_assoc 2,prod_erase_mul _ _ hm,prod_erase_mul _ _ hm]
  exact sharp

/- The last two prime powers are forced by the first six. -/

set_option maxHeartbeats 1300000 in
lemma from_six {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (hs : s.card=7) (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q})
    {z f : ℕ} (hz : 5 ≤ z) (hf : 0 < f)
    (ex : ∀ i ∈ s,e i ≤ 28224) (large : 2*((∏ i ∈ s,(e i+1))*(f+1))*f < z) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let F := C/(A-B)
    let D := (F+1)*A-((F+1)*B+C)
    let P := (F*B+C-1)/D+1
    (∏ i ∈ s,M i (e i))*M z f+(∏ i ∈ s,G i (e i))*G z f = (2*(∏ i ∈ s,Z i (e i)))*Z z f →
    q=Q ∧ e q=l ∧ f=F ∧ z=P ∧ B < A ∧ 0 < D ∧ fit Q := by
  intro M G Z t a b c j fit Q l A B C F D P eq
  have pq : q ∈ s := by rw [row];simp
  have miss : s.erase q=t := by
    rw [row]
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨le,pos,dig,w,sharp,_,single⟩ :=
    eliminate_three hs hp hq row hz hf ex large eq
  have sj : (q-1)*a < q*b ∧ e q+1=q*b/((q-1)*(q*b-(q-1)*a)) := by
    have u := single q pq
    rw [miss] at u
    exact u
  have jq : j q=e q := by unfold j;rw [← sj.2,Nat.add_sub_cancel]
  have va : 2*(∏ i ∈ s,Z i (e i))=a*Z q (e q) := by
    unfold a
    rw [← miss,mul_assoc,prod_erase_mul _ _ pq]
  have vb : (∏ i ∈ s,M i (e i))=b*M q (e q) := by
    unfold b
    rw [← miss,prod_erase_mul _ _ pq]
  have vc : (∏ i ∈ s,G i (e i))=c*G q (e q) := by
    unfold c
    rw [← miss,prod_erase_mul _ _ pq]
  change (∏ i ∈ s,M i (e i)) < 2*(∏ i ∈ s,Z i (e i)) at le
  change 39999999999*(2*(∏ i ∈ s,Z i (e i))) ≤ 40000000000*(∏ i ∈ s,M i (e i)) at sharp
  rw [va,vb] at le sharp
  have ok : fit q := by
    unfold fit
    rw [jq]
    exact ⟨(hp _ pq).2,le,sharp⟩
  have choose : q=Q := select_prime (a:=a) (b:=b) hq ok
  have jl : l=e q := by unfold l;rw [← choose,jq]
  have aa : 2*(∏ i ∈ s,Z i (e i))=A := by unfold A;rw [← choose,jl,va]
  have bb : (∏ i ∈ s,M i (e i))=B := by unfold B;rw [← choose,jl,vb]
  have cc : (∏ i ∈ s,G i (e i))=C := by unfold C;rw [← choose,jl,vc]
  have ff : f=F := by unfold F;rw [← aa,← bb,← cc];exact w
  have dpos : 0 < D := by unfold D;rw [← ff,← aa,← bb,← cc];exact pos
  have fin : z=P := by unfold P D;rw [← ff,← aa,← bb,← cc];exact dig
  exact ⟨choose,jl.symm,ff,fin,by unfold A B;rw [← choose,jl];exact le,
    dpos,by rw [← choose];exact ok⟩

/- All reconstructions on the original support of eight primes. -/

lemma section_equation {s : Finset ℕ} (e : ℕ → ℕ) {z : ℕ} (hz : z ∈ s) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    (∏ i ∈ s,M i (e i))+(∏ i ∈ s,G i (e i))=2*(∏ i ∈ s,Z i (e i)) →
    (∏ i ∈ s.erase z,M i (e i))*M z (e z)+(∏ i ∈ s.erase z,G i (e i))*G z (e z) =
      (2*(∏ i ∈ s.erase z,Z i (e i)))*Z z (e z) := by
  intro M G Z eq
  rw [prod_erase_mul _ _ hz,prod_erase_mul _ _ hz,mul_assoc 2,prod_erase_mul _ _ hz]
  exact eq

lemma numerical_ranges {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (shape : ∃ d t u v : ℕ, s.erase z = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < z ∧
    ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
    (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
    (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
    (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
    (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
    (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
    (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29)))
    (row : 743 < z → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase z={5,7,11,13,17,19,q})
    (initial : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^147)
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) :
    (z ≤ 743 → 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^128 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^72 ∧ e z ≤ 4736 ∧
    (∏ i ∈ s,i^e i) ≤ 2^37740 ∧ (∀ i ∈ s,e i ≤ 8192) ∧
    (∀ i ∈ s, i^e i ≤ 2^(148*2^((s.filter fun j => j^e j < i^e i).card)))) ∧
    (743 < z → z < 2^86 → 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 4337 ∧
    (∏ i ∈ s,i^e i) ≤ 2^77775 ∧ (∀ i ∈ s,e i ≤ 16882) ∧
    (∀ i ∈ s, i^e i ≤ 2^(305*2^((s.filter fun j => j^e j < i^e i).card)))) ∧
    (2^86 ≤ z → 2*(∏ i ∈ s,(e i+1))*e z < z ∧ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 567 ∧
    (∏ i ∈ s,i^e i) ≤ 2^101745 ∧ (∀ i ∈ s,e i ≤ 22085) ∧
    (∀ i ∈ s, i^e i ≤ 2^(399*2^((s.filter fun j => j^e j < i^e i).card)))) := by
  obtain ⟨lz,w,fee,lo⟩ := weight_min hz (fun i hi => (hp i hi).1) shape
  exact region_bounds (e:=e) hs hz (fun i hi => (hp i hi).2.1) lo w threshold (hp _ hz).2.2
    fee initial lz row

set_option maxHeartbeats 1500000 in
lemma compute_pair {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (row : 743 < z → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase z={5,7,11,13,17,19,q}) (far : 2^86 ≤ z)
    (cost : 2*(∏ i ∈ s,(e i+1))*e z < z)
    (ex : ∀ i ∈ s,e i ≤ 22085) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let F := C/(A-B)
    let D := (F+1)*A-((F+1)*B+C)
    let P := (F*B+C-1)/D+1
    (∏ i ∈ s,M i (e i))+(∏ i ∈ s,G i (e i))=2*(∏ i ∈ s,Z i (e i)) →
    Q ∈ ({23,29,31,37} : Finset ℕ) ∧ s.erase z=insert Q t ∧
    e Q=l ∧ e z=F ∧ z=P ∧ B < A ∧ 0 < D ∧ fit Q := by
  intro M G Z t a b c j fit Q l A B C F D P eq
  obtain ⟨q,hq,r⟩ := row (lt_of_lt_of_le (by decide) far)
  have hc : (s.erase z).card=7 := by rw [card_erase_of_mem hz,hs]
  have h (i : ℕ) (hi : i ∈ s.erase z) := (hp i (mem_of_mem_erase hi)).2
  have large : 2*((∏ i ∈ s.erase z,(e i+1))*(e z+1))*e z < z := by
    rw [prod_erase_mul _ _ hz]
    exact cost
  have step (i : ℕ) (hi : i ∈ s.erase z) : e i ≤ 28224 :=
    (ex i (mem_of_mem_erase hi)).trans (by decide)
  obtain ⟨choice,u,v,w,ab,dp,ok⟩ := from_six (e:=e) hc h hq r (hp _ hz).2.1 (hp _ hz).2.2 step
    large (section_equation e hz eq)
  change q=Q at choice
  have rr : s.erase z=insert q t := by
    rw [r]
    clear * - q hq t
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide
  refine ⟨by rw [← choice];exact hq,by rw [← choice];exact rr,?_,v,w,ab,dp,ok⟩
  rw [← choice]
  exact u

def H1 : Prop :=
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  ∀ e : ℕ → ℕ,
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let F := C/(A-B)
    let D := (F+1)*A-((F+1)*B+C)
    let P := (F*B+C-1)/D+1
    let z := P
    let s := insert z (insert Q t)
    (Q ∈ ({29,31,37} : Finset ℕ) ∧ 2^192 ≤ z) →
    (e Q=l ∧ e z=F ∧ B < A ∧ 0 < D ∧ fit Q) →
    (s.card=8 ∧ (∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) ∧
      (∀ i ∈ s,i ≤ z) ∧ 2000*(∏ i ∈ s,(i-1)) < 999*(∏ i ∈ s,i)) →
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p,M i (e i)
      let Y := ∏ i ∈ s.erase p,G i (e i)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s,Z i (e i)) [MOD p^(e p+1)]) →
    (∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) →
    (24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 567 ∧
    (∏ i ∈ s,i^e i) ≤ 2^101745 ∧ (∀ i ∈ s,e i ≤ 22085) ∧
    (∀ i ∈ s, i^e i ≤ 2^(399*2^((s.filter fun j => j^e j < i^e i).card)))) →
    (∏ i ∈ s,M i (e i))+(∏ i ∈ s,G i (e i))≠2*(∏ i ∈ s,Z i (e i))

def H2 : Prop :=
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  ∀ e : ℕ → ℕ,
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let F := C/(A-B)
    let D := (F+1)*A-((F+1)*B+C)
    let P := (F*B+C-1)/D+1
    let z := P
    let s := insert z (insert Q t)
    (Q=23 ∧ 2^192 ≤ z) →
    (e Q=l ∧ e z=F ∧ B < A ∧ 0 < D ∧ fit Q) →
    (s.card=8 ∧ (∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) ∧
      (∀ i ∈ s,i ≤ z) ∧ 2000*(∏ i ∈ s,(i-1)) < 999*(∏ i ∈ s,i)) →
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p,M i (e i)
      let Y := ∏ i ∈ s.erase p,G i (e i)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s,Z i (e i)) [MOD p^(e p+1)]) →
    (∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) →
    (24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 567 ∧
    (∏ i ∈ s,i^e i) ≤ 2^101745 ∧ (∀ i ∈ s,e i ≤ 22085) ∧
    (∀ i ∈ s, i^e i ≤ 2^(399*2^((s.filter fun j => j^e j < i^e i).card)))) →
    (∏ i ∈ s,M i (e i))+(∏ i ∈ s,G i (e i))≠2*(∏ i ∈ s,Z i (e i))

def H3 : Prop :=
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  ∀ e : ℕ → ℕ,
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let F := C/(A-B)
    let D := (F+1)*A-((F+1)*B+C)
    let P := (F*B+C-1)/D+1
    let z := P
    let s := insert z (insert Q t)
    (Q ∈ ({23,29,31,37} : Finset ℕ) ∧ 2^86 ≤ z ∧ z < 2^192) →
    (e Q=l ∧ e z=F ∧ B < A ∧ 0 < D ∧ fit Q) →
    (s.card=8 ∧ (∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) ∧
      (∀ i ∈ s,i ≤ z) ∧ 2000*(∏ i ∈ s,(i-1)) < 999*(∏ i ∈ s,i)) →
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p,M i (e i)
      let Y := ∏ i ∈ s.erase p,G i (e i)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s,Z i (e i)) [MOD p^(e p+1)]) →
    (∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) →
    (24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 567 ∧
    (∏ i ∈ s,i^e i) ≤ 2^101745 ∧ (∀ i ∈ s,e i ≤ 22085) ∧
    (∀ i ∈ s, i^e i ≤ 2^(399*2^((s.filter fun j => j^e j < i^e i).card)))) →
    (∏ i ∈ s,M i (e i))+(∏ i ∈ s,G i (e i))≠2*(∏ i ∈ s,Z i (e i))

def H4 : Prop :=
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  ∀ (u : Finset ℕ) (e : ℕ → ℕ) (f : ℕ),
    let a := 2*(∏ i ∈ u,Z i (e i))
    let b := ∏ i ∈ u,M i (e i)
    let c := ∏ i ∈ u,G i (e i)
    let d := (f+1)*a-((f+1)*b+c)
    let z := (f*b+c-1)/d+1
    let s := insert z u
    (u.card=7 ∧ (∀ i ∈ u,i ≤ 73 ∧ i < z) ∧ 29 ≤ z ∧ z < 2^86 ∧
      0 < f ∧ f ≤ 4736 ∧ e z=f ∧ b < a ∧ 0 < d) →
    (743 < z → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase z={5,7,11,13,17,19,q}) →
    (s.card=8 ∧ (∀ i ∈ s,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) ∧
      (∀ i ∈ s,i ≤ z) ∧ 2000*(∏ i ∈ s,(i-1)) < 999*(∏ i ∈ s,i)) →
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p,M i (e i)
      let Y := ∏ i ∈ s.erase p,G i (e i)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s,Z i (e i)) [MOD p^(e p+1)]) →
    (∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) →
    (z ≤ 743 → 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^128 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^72 ∧ e z ≤ 4736 ∧
    (∏ i ∈ s,i^e i) ≤ 2^37740 ∧ (∀ i ∈ s,e i ≤ 8192) ∧
    (∀ i ∈ s, i^e i ≤ 2^(148*2^((s.filter fun j => j^e j < i^e i).card)))) →
    (743 < z → 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ s,(e i+1)) ≤ 2^79 ∧ e z ≤ 4337 ∧
    (∏ i ∈ s,i^e i) ≤ 2^77775 ∧ (∀ i ∈ s,e i ≤ 16882) ∧
    (∀ i ∈ s, i^e i ≤ 2^(305*2^((s.filter fun j => j^e j < i^e i).card)))) →
    (∏ i ∈ s,M i (e i))+(∏ i ∈ s,G i (e i))≠2*(∏ i ∈ s,Z i (e i))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5200 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2.H2 := by
  intro h₁ h₂ h₃ h₄ s e hs hp core z hz mx margin shape _fee upper row
    _narrow _k initial _count _primeBound _height _ex _rank threshold eq
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  have facts := And.intro hs (And.intro hp (And.intro mx margin))
  have residues := core.2.2.2.2
  obtain ⟨low,mid,high⟩ := numerical_ranges hs hz hp shape row initial threshold
  by_cases far : 2^86 ≤ z
  · obtain ⟨cost,caps⟩ := high far
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let F := C/(A-B)
    let D := (F+1)*A-((F+1)*B+C)
    let P := (F*B+C-1)/D+1
    have result :
        Q ∈ ({23,29,31,37} : Finset ℕ) ∧ s.erase z=insert Q t ∧
        e Q=l ∧ e z=F ∧ z=P ∧ B < A ∧ 0 < D ∧ fit Q :=
      compute_pair (e:=e) hs hz hp row far cost caps.2.2.2.2.1 eq
    obtain ⟨hq,base,jq,fz,dz,ab,dp,ok⟩ := result
    let u := insert P (insert Q t)
    have test :
        (e Q=l ∧ e P=F ∧ B < A ∧ 0 < D ∧ fit Q) →
        (u.card=8 ∧ (∀ i ∈ u,Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) ∧
          (∀ i ∈ u,i ≤ P) ∧ 2000*(∏ i ∈ u,(i-1)) < 999*(∏ i ∈ u,i)) →
        (∀ p ∈ u,
          let W := ∏ i ∈ u.erase p,M i (e i)
          let Y := ∏ i ∈ u.erase p,G i (e i)
          W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ u,Z i (e i)) [MOD p^(e p+1)]) →
        (∀ t : ℕ, (∃ i ∈ u,t ≤ i^e i) →
          t ≤ 24*(∏ i ∈ u,(e i+1))*(∏ i ∈ u.erase P,(i-1))^2 * (if P < t then P^2 else 1) * ∏ j ∈ u.filter (fun j => j^e j < t), j^e j) →
        (24*(∏ i ∈ u,(e i+1))*(∏ i ∈ u.erase P,(i-1))^2 ≤ 2^133 ∧ (∏ i ∈ u,(e i+1)) ≤ 2^79 ∧ e P ≤ 567 ∧
    (∏ i ∈ u,i^e i) ≤ 2^101745 ∧ (∀ i ∈ u,e i ≤ 22085) ∧
    (∀ i ∈ u, i^e i ≤ 2^(399*2^((u.filter fun j => j^e j < i^e i).card)))) →
        (∏ i ∈ u,M i (e i))+(∏ i ∈ u,G i (e i))≠2*(∏ i ∈ u,Z i (e i)) := by
      by_cases huge : 2^192 ≤ z
      · by_cases x : Q=23
        · exact h₂ e ⟨x,by change 2^192 ≤ P;rw [← dz];exact huge⟩
        have hq' : Q ∈ ({29,31,37} : Finset ℕ) := by
          simp only [mem_insert,mem_singleton] at hq ⊢
          exact (or_iff_right x).mp hq
        exact h₁ e ⟨hq',by change 2^192 ≤ P;rw [← dz];exact huge⟩
      exact h₃ e ⟨hq,by change 2^86 ≤ P;rw [← dz];exact far,
        by change P < 2^192;rw [← dz];exact not_le.mp huge⟩
    have restore : u=s := by unfold u;rw [← dz,← base,insert_erase hz]
    rw [restore,← dz] at test
    exact test ⟨jq,fz,ab,dp,ok⟩ facts residues threshold caps eq
  have top (i : ℕ) (hi : i ∈ s.erase z) : i ≤ 73 ∧ i < z :=
    ⟨upper i hi,lt_of_le_of_ne (mx i (mem_of_mem_erase hi)) (mem_erase.mp hi).1⟩
  have v := leading_parameters (s:=s.erase z) (e:=e)
    (fun i hi => (hp i (mem_of_mem_erase hi)).2) (hp _ hz).2.1 (hp _ hz).2.2
    (section_equation e hz eq)
  obtain ⟨ub,pd,dig,_⟩ := v
  have t := h₄ (s.erase z) e (e z)
  dsimp only at t
  rw [← dig,insert_erase hz] at t
  have bot := (weight_min hz (fun i hi => (hp i hi).1) shape).1
  have ex : e z ≤ 4736 := by
    rcases le_or_gt z 743 with h|h
    · exact (low h).2.2.1
    exact (mid h (not_le.mp far)).2.2.1.trans (by decide)
  exact t ⟨by rw [card_erase_of_mem hz,hs],top,bot,not_le.mp far,(hp z hz).2.2,ex,rfl,ub,pd⟩
    row facts residues threshold low (fun h => mid h (not_le.mp far)) eq

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1

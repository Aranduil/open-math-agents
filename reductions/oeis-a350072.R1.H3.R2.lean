import OMAReductions.R_oeis_a350072_R1
import Mathlib

/-!
# A350072, a repeated largest prime

Write P for the largest input prime and Q for its successor. Assume every
smaller input prime occurs just once. After removing all powers of Q, the
last geometric sum must fit in the capacity left by the smaller primes.
There are at most two small inputs with Q dividing their quadratic, so
telescoping gives a bound strictly below P^4. For composite length other
than 9 a Q-coprime part already exceeds P^4. Length 9 is handled using the
forced residue chain of @yuka30240 (oeis-a350072.R1).
For the remaining prime lengths, an order test lets the residue chain survive
even when the exceptional base does not have a quadratic row. This forces
the minimum to be at least 768 and the last row to consume Q at least twice.

Original conjecture by Antti Karttunen. The proof uses the parent reduction by
@yuka30240. The telescoping estimate generalizes the product estimate from
oeis-a350072.R1.H2.R2. The final comparison with valuations follows
@para1lel, oeis-a350072.R1.H3.R1.
-/

namespace OMA.R_oeis_a350072_R1_H3_R2
open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le next_value successor_injective
  geom_blocks geom_mono_length geom_mod_pow geom_large cubic_sum shift_exponent
  cubic_prime_residue least_cubic)

lemma different_roots {a b Q : ℕ} (prime : Q.Prime) (aQ : a < Q) (bQ : b < Q)
    (ne : a ≠ b) (da : Q ∣ a^2+a+1) (db : Q ∣ b^2+b+1) : a+b+1=Q := by
  wlog ab : a < b generalizing a b
  · rw [add_comm a]
    exact this bQ aQ ne.symm db da (by omega)
  have eq : (b-a)*(a+b+1)+(a^2+a+1) = b^2+b+1 := by
    have he : b-a+a=b := by omega
    generalize b-a=d at he ⊢
    rw [← he]
    ring
  have dd : Q ∣ (b-a)*(a+b+1) := (Nat.dvd_add_iff_left da).mpr (eq.symm ▸ db)
  have d := (prime.dvd_mul.mp dd).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨k,hk⟩ := d
  have h : k < 2 := by
    by_contra! big
    have := Nat.mul_le_mul_left Q big
    omega
  interval_cases k <;> simp at hk
  omega

/-- Count both roots, with multiplicity. A restriction to the residue 5 mod 6
reduces the bound to one whenever it is available. -/
lemma low_count (T : Finset ℕ) {Q : ℕ} (pq : Q.Prime) (lt : ∀ p ∈ T, 0 < p ∧ p < Q) :
    (∏ p ∈ T, (p^2+p+1)).factorization Q ≤ 2 ∧
    ((∀ p ∈ T, p%6=5) → (∏ p ∈ T, (p^2+p+1)).factorization Q ≤ 1) := by
  let D := T.filter fun p => Q ∣ p^2+p+1
  have dif (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) (ne : a ≠ b) : a+b+1=Q := by
    obtain ⟨ma,da⟩ := mem_filter.mp ha
    obtain ⟨mb,db⟩ := mem_filter.mp hb
    exact different_roots pq (lt a ma).2 (lt b mb).2 ne da db
  have tot : (∏ p ∈ T, (p^2+p+1)).factorization Q ≤ D.card := by
    rw [Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)]
    have c : ∑ p ∈ D, (p^2+p+1).factorization Q ≤ D.card • (1:ℕ) := by
      apply sum_le_card_nsmul
      intro p hp
      obtain ⟨pos,l⟩ := lt p (mem_filter.mp hp).1
      by_contra! big
      have dv := (pq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (p^2+p))).mpr
        (show 2 ≤ (p^2+p+1).factorization Q from big)
      have le := Nat.le_of_dvd (by omega) dv
      nlinarith only [le,pos,Nat.pow_le_pow_left (show p+1 ≤ Q from l) 2]
    rw [sum_subset (filter_subset _ _) (by
      intro p hp hn
      exact Nat.factorization_eq_zero_of_not_dvd (fun d => hn (mem_filter.mpr ⟨hp,d⟩)))] at c
    simpa using c
  constructor
  · apply tot.trans
    by_contra! big
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp big
    have := dif a ha b hb ab
    have := dif a ha c hc ac
    omega
  intro res
  apply tot.trans
  by_contra! big
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
  have eq := dif a ha b hb ab
  have ra := res a (mem_filter.mp ha).1
  have rb := res b (mem_filter.mp hb).1
  have rq := cubic_prime_residue pq (by omega) (mem_filter.mp ha).2
  omega

lemma telescope (T : Finset ℕ) (m P : ℕ) (mP : m ≤ P)
    (h : ∀ p ∈ T, m ≤ p ∧ p.Prime ∧ nextPrime p ≤ P) :
    m^2 * (∏ p ∈ T, nextPrime p ^ 2) ≤ P^2 * ∏ p ∈ T, (p^2+p+1) := by
  induction T using Finset.induction_on_max generalizing P with
  | empty => simpa using Nat.pow_le_pow_left mP 2
  | insert p T top ih =>
    obtain ⟨lo,pr,ub⟩ := h p (mem_insert_self ..)
    have step := ih p lo (fun v hv =>
      ⟨(h v (mem_insert_of_mem hv)).1,(h v (mem_insert_of_mem hv)).2.1,next_le (top v hv) pr⟩)
    have ne : p ∉ T := fun hp => (top p hp).false
    rw [prod_insert ne, prod_insert ne, mul_left_comm, ← mul_assoc (P^2)]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left ub 2) (step.trans
      (Nat.mul_le_mul_right _ (show p^2 ≤ p^2+p+1 by omega)))).trans_eq (by ring)

/-- Strip Q from the left side before applying the size estimate. -/
lemma strip {A B Q G e : ℕ} (pq : Q.Prime) (nz : A ≠ 0) (gz : G ≠ 0)
    (hd : G*A ∣ Q^e*B) :
    G*A ∣ Q^(A.factorization Q + G.factorization Q)*B := by
  let n := G*A
  have nn : n ≠ 0 := Nat.mul_ne_zero gz nz
  have dc : n / Q^(n.factorization Q) ∣ B := by
    apply ((Nat.coprime_ordCompl pq nn).symm.pow_right e).dvd_of_dvd_mul_left
    exact (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n Q)).trans hd
  rw [add_comm, ← show n.factorization Q = G.factorization Q + A.factorization Q by
    rw [show n=G*A from rfl,Nat.factorization_mul gz nz,Finsupp.add_apply]]
  have h := Nat.mul_dvd_mul_left (Q^(n.factorization Q)) dc
  rw [Nat.ordProj_mul_ordCompl_eq_self n Q] at h
  exact h

lemma remaining {A B Q G P m j e : ℕ} (pq : Q.Prime) (nz : A ≠ 0) (bz : 0 < B)
    (gz : G ≠ 0) (hd : G*A ∣ Q^e*B) (lo : m^2*B ≤ P^2*A)
    (count : A.factorization Q ≤ j) :
    m^2*G ≤ P^2*Q^(j+G.factorization Q) := by
  have d := Nat.le_of_dvd (Nat.mul_pos (pow_pos pq.pos _) bz) (strip pq nz gz hd)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero nz)
  calc
    _ = m^2*(G*A) := by ring
    _ ≤ m^2*(Q^(A.factorization Q+G.factorization Q)*B) := Nat.mul_le_mul_left _ d
    _ = Q^(A.factorization Q+G.factorization Q)*(m^2*B) := by ring
    _ ≤ Q^(j+G.factorization Q)*(P^2*A) := Nat.mul_le_mul
      (Nat.pow_le_pow_right pq.pos (by omega)) lo
    _ = _ := by ring

/-- A factor of the repunit forces a nontrivial order. -/
lemma order_info {P Q L : ℕ} (pp : P.Prime) (pq : Q.Prime) (lt : P < Q)
    (d : Q ∣ ∑ i ∈ range L, P^i) :
    1 < orderOf (P : ZMod Q) ∧ orderOf (P : ZMod Q) ∣ L ∧ orderOf (P : ZMod Q) ∣ Q-1 := by
  let : Fact Q.Prime := ⟨pq⟩
  have nz : (P : ZMod Q) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt pp.pos lt) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have no : (P : ZMod Q) ≠ 1 := by
    intro h
    rw [← Nat.cast_one (R := ZMod Q)] at h
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    change P % Q = 1 % Q at e
    rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt pq.one_lt] at e
    exact pp.ne_one e
  have div := ZMod.orderOf_dvd_card_sub_one nz
  have pos := Nat.pos_of_dvd_of_pos div (by have := pq.one_lt; omega)
  have ne : orderOf (P : ZMod Q) ≠ 1 := fun h => no (orderOf_eq_one_iff.mp h)
  exact ⟨by omega, orderOf_dvd_of_pow_eq_one (geom_mod_pow d), div⟩

/-- The smallest prime factor of the block length is less than Q if the
first sub-block is divisible by Q. Therefore the second sub-block is not. -/
lemma split_blocks {P Q u v : ℕ} (pp : P.Prime) (pq : Q.Prime) (lt : P < Q)
    (fac : (u*v).minFac = v) (vp : 0 < v)
    (d : Q ∣ ∑ i ∈ range u, P^i) : ¬ Q ∣ ∑ i ∈ range v, (P^u)^i := by
  obtain ⟨one,du,dq⟩ := order_info pp pq lt d
  have le := Nat.minFac_le_of_dvd one (dvd_mul_of_dvd_left du v)
  rw [fac] at le
  have ub := Nat.le_of_dvd (show 0 < Q-1 by have := pq.one_lt; omega) dq
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at hz
  rw [geom_mod_pow d] at hz
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
  exact Nat.not_dvd_of_pos_of_lt vp (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz)

lemma block_more {P k L : ℕ} (h : k < L) (pos : 0 < k) :
    P^k < ∑ i ∈ range L, P^i := by
  have mon := geom_mono_length P (show k+1 ≤ L from h)
  rw [sum_range_succ] at mon
  have hh := geom_mono_length P (show 1 ≤ k from pos)
  simp at hh
  omega

lemma composite_split {L : ℕ} (odd : Odd L) (big : 5 ≤ L) (comp : ¬ L.Prime) :
    ∃ u v : ℕ, L = u*v ∧ (u*v).minFac=v ∧ 3 ≤ v ∧ 3 ≤ u ∧ (u < 5 → L=9) := by
  let v := L.minFac
  have pv : v.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u,hu⟩ := Nat.minFac_dvd L
  change L=v*u at hu
  have eq : L = u*v := hu.trans (mul_comm v u)
  have v3 : 3 ≤ v := by
    have := pv.two_le
    by_contra! h
    rw [show v=2 by omega] at hu
    rw [hu] at odd
    exact (Nat.not_even_iff_odd.mpr odd) (even_two_mul u)
  have vu : v ≤ u := by
    have h := Nat.minFac_sq_le_self (by omega : 0<L) comp
    change v^2 ≤ L at h
    rw [hu,sq] at h
    exact Nat.le_of_mul_le_mul_left h pv.pos
  refine ⟨u,v,eq,by rw [← eq],v3,by omega,?_⟩
  intro h
  have ou : Odd u := (Nat.odd_mul.mp (eq ▸ odd : Odd (u*v))).1
  have ov : Odd v := pv.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := ou
  have u3 : u=3 := by omega
  have hv : v=3 := by omega
  rw [eq,u3,hv]

lemma large_coprime {P Q L : ℕ} (pp : P.Prime) (pq : Q.Prime) (lt : P < Q)
    (odd : Odd L) (big : 5 ≤ L) (comp : ¬ L.Prime) (ne : L ≠ 9) :
    ∃ D : ℕ, P^4 < D ∧ D ∣ (∑ i ∈ range L, P^i) ∧ ¬ Q ∣ D := by
  obtain ⟨u,v,rfl,fac,v3,_,nine⟩ := composite_split odd big comp
  have u5 : 5 ≤ u := le_of_not_gt fun h => ne (nine h)
  rw [geom_blocks]
  by_cases d : Q ∣ ∑ i ∈ range u, P^i
  · refine ⟨_,?_,dvd_mul_left _ _,split_blocks pp pq lt fac (by omega) d⟩
    have h := block_more (P := P^u) (show 1 < v by omega) (by decide)
    rw [pow_one] at h
    exact (Nat.pow_le_pow_right pp.pos (show 4 ≤ u by omega)).trans_lt h
  exact ⟨_,block_more (show 4 < u by omega) (by decide),dvd_mul_right _ _,d⟩

/-- The part prime to Q lies strictly below P^4. This holds without any
congruence or connectivity assumption on the other primes. -/
lemma cofactor_lt {P : ℕ} {T : Finset ℕ} (pp : P.Prime)
    (below : ∀ p ∈ T, p.Prime ∧ p < P) {G e : ℕ}
    (gz : G ≠ 0)
    (hd : G*(∏ p ∈ T, (p^2+p+1)) ∣ nextPrime P^e*(∏ p ∈ T, nextPrime p^2))
    {D : ℕ} (d : D ∣ G) (cop : ¬ nextPrime P ∣ D) : D ≤ P^4 := by
  obtain ⟨lt,pq⟩ := next_spec P
  have cnt := (low_count T pq (fun p hp => ⟨(below p hp).1.pos, (below p hp).2.trans lt⟩)).1
  have lo := telescope T 2 P pp.two_le fun p hp =>
    ⟨(below p hp).1.two_le,(below p hp).1,next_le (below p hp).2 pp⟩
  have nz : (∏ p ∈ T, (p^2+p+1)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have bz : 0 < ∏ p ∈ T, nextPrime p^2 := prod_pos fun p _ => pow_pos (next_spec p).2.pos _
  have rem := remaining pq nz bz (ne_zero_of_dvd_ne_zero gz d)
    ((Nat.mul_dvd_mul d (dvd_refl _)).trans hd) lo cnt
  rw [Nat.factorization_eq_zero_of_not_dvd cop,add_zero] at rem
  obtain ⟨q,pr,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul P pp.ne_zero
  have hi := Nat.mul_le_mul_left (P^2) (Nat.pow_le_pow_left ((next_le l pr).trans u) 2)
  exact Nat.le_of_mul_le_mul_left (rem.trans (hi.trans_eq (by ring))) (by decide : 0 < 2^2)

-- Adapted from squarefree_residues.
-- Credit: @yuka30240
-- Source: reductions/oeis-a350072.R1.lean
-- The only capacity used in that argument is at 7. As soon as 5 is
-- present so is 29, so this capacity remains two.
lemma sub_residues (T S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime)
    (sub : T ⊆ S)
    (fixed : ∀ u ∈ ({2,3,5,11,29,61,89,8009,6659} : Finset ℕ), u ∈ S → u ∈ T)
    (small : 5 ∈ S → 29 ∈ S → e 5 = 1)
    (hd : (∏ p ∈ T, (p ^ 2 + p + 1)) ∣ ∏ u ∈ S, nextPrime u ^ (2 * e u)) :
    ∀ p ∈ T, 8 ≤ p ∧ p % 6 = 5 := by
  have force {p u q : ℕ} (hf : u ∈ ({2,3,5,11,29,61,89,8009,6659} : Finset ℕ)) (hp : p ∈ T) (hu : u.Prime) (huq : u < q)
      (hq : q.Prime) (hgap : ∀ k ∈ Ioo u q, ¬ k.Prime)
      (hfactor : q ∣ p ^ 2 + p + 1) : u ∈ T := by
    have h := (hfactor.trans (dvd_prod_of_mem (fun v => v ^ 2 + v + 1) hp)).trans hd
    obtain ⟨v, hv, hqv⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    have hnext := (Nat.prime_dvd_prime_iff_eq hq (next_spec v).2).mp (hq.dvd_of_dvd_pow hqv)
    apply fixed u hf
    rwa [successor_injective hu (hS v hv) ((next_value huq hq hgap).trans hnext)]
  have forceFive {p : ℕ} (hp : p ∈ T) (hf : 7 ∣ p ^ 2 + p + 1) : 5 ∈ T :=
    force (by decide) hp (by decide) (by decide) (by decide) (by decide) hf
  have forceEleven {p : ℕ} (hp : p ∈ T) (hf : 13 ∣ p ^ 2 + p + 1) : 11 ∈ T :=
    force (by decide) hp (by decide) (by decide) (by decide) (by decide) hf
  have forceTwentyNine (hp : 5 ∈ T) : 29 ∈ T :=
    force (q := 31) (by decide) hp (by decide) (by decide) (by decide) (by decide) (by decide)
  have forceSixtyOne (hp : 29 ∈ T) : 61 ∈ T :=
    force (q := 67) (by decide) hp (by decide) (by decide) (by decide) (by decide) (by decide)
  have noTwo : 2 ∉ T := by
    intro h2
    have h5 := forceFive h2 (by decide)
    have h29 := forceTwentyNine h5
    have h11 := forceEleven h29 (by decide)
    have h61 := forceSixtyOne h29
    have h89 : 89 ∈ T :=
      force (q := 97) (by decide) h61 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h8009 : 8009 ∈ T :=
      force (q := 8011) (by decide) h89 (by norm_num1) (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1)
        (by norm_num1)
    have h6659 : 6659 ∈ T :=
      force (q := 6661) (by decide) h8009 (by norm_num1) (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1)
        (by norm_num1)
    have hs : ({2, 11, 6659} : Finset ℕ) ⊆ T := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have hsmall : 7 ^ 3 ∣ ∏ p ∈ ({2, 11, 6659} : Finset ℕ), (p ^ 2 + p + 1) := by decide
    have hbig := (hsmall.trans (prod_dvd_prod_of_subset _ _ _ hs)).trans hd
    have hn : (∏ u ∈ S, nextPrime u ^ (2 * e u)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun u _ => pow_ne_zero _ (next_spec u).2.ne_zero)
    have hv := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7) hn).mp hbig
    have hn5 : nextPrime 5 = 7 := next_value (by decide) (by decide) (by decide)
    rw [← hn5, shift_exponent S (fun u => 2 * e u) hS (sub h5), small (sub h5) (sub h29)] at hv
    omega
  have noOneModThree {p : ℕ} (hp : p ∈ T) (hr : p % 3 = 1) : False := by
    have hr' : p ≡ 1 [MOD 3] := hr
    have hd3 : 3 ∣ p ^ 2 + p + 1 := Nat.modEq_zero_iff_dvd.mp
      ((((hr'.pow 2).add hr').add (Nat.ModEq.refl 1)).trans (by decide))
    exact noTwo (force (by decide) hp (by decide) (by decide) (by decide) (by decide) hd3)
  have noThree : 3 ∉ T := by
    intro h3
    have h11 := forceEleven h3 (by decide)
    have h61 := forceSixtyOne (forceTwentyNine (forceFive h11 (by decide)))
    exact noOneModThree h61 (by decide)
  intro p hp
  have hprime := hS p (sub hp)
  have hodd := hprime.eq_two_or_odd.resolve_left (fun h => noTwo (h ▸ hp))
  have h3 : ¬ 3 ∣ p := fun h => noThree
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp h).symm ▸ hp)
  have h1 : p % 3 ≠ 1 := noOneModThree hp
  have h0 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hm2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
  have hm3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
  have hb := Nat.mod_lt p (by decide : 0 < 6)
  have not5 : p ≠ 5 := by
    rintro rfl
    exact noOneModThree (forceSixtyOne (forceTwentyNine hp)) (by decide)
  generalize hres : p % 6 = v at hm2 hm3 hb ⊢
  have eq : v = 5 := by
    interval_cases v <;> norm_num at hm2 hm3 ⊢ <;> first | exact h1 hm3.symm | omega
  exact ⟨by omega,eq⟩

lemma forced_residues (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime)
    (small : 5 ∈ S → 29 ∈ S → e 5 = 1)
    (hd : (∏ p ∈ S, (p ^ 2 + p + 1)) ∣ ∏ u ∈ S, nextPrime u ^ (2 * e u)) :
    ∀ p ∈ S, 8 ≤ p ∧ p % 6 = 5 := by
  exact sub_residues S S e hS (Subset.refl _) (fun _ _ h => h) small hd

lemma valuation_lt {q z n : ℕ} (pq : q.Prime) (pos : 0 < z) (h : z < q^n) :
    z.factorization q < n :=
  lt_of_not_ge (fun le => h.not_ge (Nat.le_of_dvd pos
    ((pq.pow_dvd_iff_le_factorization pos.ne').mpr le)))

lemma ninth_valuation {P Q : ℕ} (pp : P.Prime) (pq : Q.Prime) (lt : P < Q) :
    (∑ i ∈ range 9, P^i).factorization Q ≤ 5 := by
  let X := ∑ i ∈ range 3, P^i
  let Y := ∑ i ∈ range 3, (P^3)^i
  have xpos : 0 < X := by dsimp [X]; rw [cubic_sum]; omega
  have ypos : 0 < Y := by dsimp [Y]; rw [cubic_sum]; omega
  have ex : (∑ i ∈ range 9, P^i) = X*Y := geom_blocks P 3 3
  rw [ex, Nat.factorization_mul xpos.ne' ypos.ne', Finsupp.add_apply]
  by_cases d : Q ∣ X
  · have no : ¬ Q ∣ Y := split_blocks (u := 3) (v := 3) pp pq lt (by norm_num) (by decide) d
    rw [Nat.factorization_eq_zero_of_not_dvd no,add_zero]
    have h : X < Q^2 := by
      dsimp [X]
      rw [cubic_sum]
      nlinarith only [Nat.pow_le_pow_left (show P+1 ≤ Q from lt) 2,pp.pos]
    have := valuation_lt pq xpos h
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd d, zero_add]
  have h : Y < Q^6 := by
    dsimp [Y]
    rw [cubic_sum,show (6:ℕ)=3*2 by decide, pow_mul]
    have l : P^3+1 ≤ Q^3 := Nat.pow_lt_pow_left lt (by decide)
    nlinarith only [Nat.pow_le_pow_left l 2, pow_pos pp.pos 3]
  exact Nat.le_of_lt_succ (valuation_lt pq ypos h)

lemma ninth_excluded {P : ℕ} {T : Finset ℕ} (pp : P.Prime) (floor : 8 ≤ P)
    (below : ∀ p ∈ T, p.Prime ∧ p < P ∧ 8 ≤ p ∧ p%6=5) {e : ℕ}
    (hd : (∑ i ∈ range 9, P^i)*(∏ p ∈ T, (p^2+p+1)) ∣
      nextPrime P^e*(∏ p ∈ T, nextPrime p^2)) : False := by
  obtain ⟨lt,pq⟩ := next_spec P
  have cnt := (low_count T pq (fun p hp => ⟨(below p hp).1.pos, (below p hp).2.1.trans lt⟩)).2
    fun p hp => (below p hp).2.2.2
  have lo := telescope T 8 P floor fun p hp =>
    ⟨(below p hp).2.2.1,(below p hp).1,next_le (below p hp).2.1 pp⟩
  have nz : (∏ p ∈ T, (p^2+p+1)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have bz : 0 < ∏ p ∈ T, nextPrime p^2 := prod_pos fun p _ => pow_pos (next_spec p).2.pos _
  have lg := block_more (P := P) (show 8 < 9 by decide) (by decide)
  have rem := remaining pq nz bz (by omega) hd lo cnt
  obtain ⟨q,pr,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul P pp.ne_zero
  have b := ninth_valuation pp pq lt
  have hi := Nat.mul_le_mul_left (P^2) (Nat.pow_le_pow_left ((next_le l pr).trans u) 6)
  have bad : 8^2*P^8 < 8^2*P^8 := calc
    _ < 8^2*(∑ i ∈ range 9, P^i) := Nat.mul_lt_mul_of_pos_left lg (by decide)
    _ ≤ _ := rem
    _ ≤ P^2 * nextPrime P^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pq.pos (by omega))
    _ ≤ P^2 * (2*P)^6 := hi
    _ = _ := by ring
  exact bad.false

/- With only the largest prime repeated, divisibility forces prime length,
the maximal-prime congruence and a bound for the part left after removing Q.
No strong connectivity or analytic prime-gap hypothesis is required. -/
set_option maxHeartbeats 850000 in
theorem top_constraints {S : Finset ℕ} {e : ℕ → ℕ} {P : ℕ}
    (top : P ∈ S) (pp : P.Prime) (big : 2 ≤ e P)
    (below : ∀ p ∈ S, p ≠ P → p.Prime ∧ p < P ∧ e p = 1)
    (hd : (∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣ ∏ p ∈ S, nextPrime p^(2*e p)) :
    let L := 2*e P+1
    let X := ∑ i ∈ range L, P^i
    L.Prime ∧ L ∣ nextPrime P-1 ∧ nextPrime P ∣ X ∧
    4*X ≤ P^2 * nextPrime P^(2+X.factorization (nextPrime P)) := by
  let L := 2*e P+1
  let X := ∑ i ∈ range L, P^i
  let T := S.erase P
  have lo (p : ℕ) (hp : p ∈ T) := below p (mem_of_mem_erase hp) (mem_erase.mp hp).1
  have low (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p < P := ⟨(lo p hp).1,(lo p hp).2.1⟩
  have hx : (∏ p ∈ T, ∑ i ∈ range (2*e p+1), p^i) = ∏ p ∈ T, (p^2+p+1) := by
    exact prod_congr rfl fun p hp => by rw [(lo p hp).2.2]; exact cubic_sum p
  have hy : (∏ p ∈ T, nextPrime p^(2*e p)) = ∏ p ∈ T, nextPrime p^2 := by
    exact prod_congr rfl fun p hp => by rw [(lo p hp).2.2, mul_one]
  have fact : X*(∏ p ∈ T, (p^2+p+1)) ∣ nextPrime P^(2*e P)*(∏ p ∈ T, nextPrime p^2) := by
    rw [← hx,← hy]
    exact (mul_prod_erase S (fun p => ∑ i ∈ range (2*e p+1), p^i) top).dvd.trans
      (hd.trans (mul_prod_erase S (fun p => nextPrime p^(2*e p)) top).symm.dvd)
  have five : 5 ≤ L := by unfold L; omega
  have lb : P^4 < X := block_more five (by decide)
  have nz : X ≠ 0 := by omega
  have cop {D : ℕ} (d : D ∣ X) (no : ¬ nextPrime P ∣ D) := cofactor_lt pp low nz fact d no
  have qd : nextPrime P ∣ X := by
    by_contra no
    exact lb.not_ge (cop (dvd_refl X) no)
  obtain ⟨lt,pq⟩ := next_spec P
  have prime : L.Prime := by
    by_contra bad
    by_cases nine : L = 9
    · have pr (p : ℕ) (hp : p ∈ S) : p.Prime := by
        by_cases eq : p = P
        · exact eq.symm ▸ pp
        exact (below p hp eq).1
      have small (h5 : 5 ∈ S) (h29 : 29 ∈ S) : e 5 = 1 := by
        apply (below 5 h5 _).2.2
        intro eq
        have h := (below 29 h29 (by omega)).2.1
        omega
      have each (p : ℕ) (hp : p ∈ S) : p^2+p+1 ∣ ∑ i ∈ range (2*e p+1), p^i := by
        rw [← cubic_sum]
        by_cases eq : p = P
        · subst p
          change (∑ i ∈ range 3, P^i) ∣ ∑ i ∈ range L, P^i
          rw [nine,geom_blocks P 3 3]
          exact dvd_mul_right _ _
        rw [(below p hp eq).2.2]
      have res := forced_residues S e pr small ((prod_dvd_prod_of_dvd _ _ each).trans hd)
      have t : X = ∑ i ∈ range 9, P^i := by unfold X; rw [nine]
      rw [t] at fact
      exact ninth_excluded pp (res P top).1 (fun p hp =>
        ⟨(low p hp).1,(low p hp).2,res p (mem_of_mem_erase hp)⟩) fact
    obtain ⟨D,lg,d,no⟩ := large_coprime pp pq lt (show Odd L from ⟨e P,rfl⟩) five bad nine
    exact lg.not_ge (cop d no)
  obtain ⟨ord,d1,d2⟩ := order_info pp pq lt qd
  have oe := (Nat.dvd_prime prime).mp d1
  have len : L ∣ nextPrime P-1 := (oe.resolve_left ord.ne') ▸ d2
  refine ⟨prime,len,qd,?_⟩
  have cnt := (low_count T pq (fun p hp => ⟨(low p hp).1.pos, (low p hp).2.trans lt⟩)).1
  have tel := telescope T 2 P pp.two_le fun p hp =>
    ⟨(low p hp).1.two_le,(low p hp).1,next_le (low p hp).2 pp⟩
  exact remaining pq (prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _))
    (prod_pos fun p _ => pow_pos (next_spec p).2.pos _) nz fact tel cnt

theorem composite_excluded {S : Finset ℕ} {e : ℕ → ℕ} {P : ℕ}
    (top : P ∈ S) (pp : P.Prime) (big : 2 ≤ e P)
    (below : ∀ p ∈ S, p ≠ P → p.Prime ∧ p < P ∧ e p = 1)
    (comp : ¬ (2*e P+1).Prime) :
    ¬ (∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣ ∏ p ∈ S, nextPrime p^(2*e p) :=
  fun hd => comp (top_constraints top pp big below hd).1

/-- An order test that uses two small exponents instead of factoring q-1. -/
lemma order_test {P L u q a b : ℕ} (pl : L.Prime) (dl : L ∣ nextPrime P-1)
    (root : (P : ZMod (nextPrime P))^L = 1)
    (n : nextPrime u = q) (fac : q-1=a*b)
    (left : u^a % q ≠ 1) (right : u^b % q ≠ 1) : u ≠ P := by
  intro eq
  subst u
  subst q
  have test (m : ℕ) (d : L ∣ m) : P^m % nextPrime P = 1 := by
    obtain ⟨c,rfl⟩ := d
    have h : ((P^(L*c) : ℕ) : ZMod (nextPrime P)) = ((1:ℕ) : ZMod (nextPrime P)) := by
      push_cast
      rw [pow_mul,root,one_pow]
    have t := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    change P^(L*c) % nextPrime P = 1 % nextPrime P at t
    rwa [Nat.mod_eq_of_lt (next_spec P).2.one_lt] at t
  rw [fac] at dl
  exact (pl.dvd_mul.mp dl).elim (fun d => left (test _ d)) (fun d => right (test _ d))

/-- For the exceptional top row, none of the small primes in the residue
argument can be the exceptional vertex itself. -/
lemma fixed_rows {P L : ℕ} (big : 5 ≤ L) (pl : L.Prime) (dl : L ∣ nextPrime P-1)
    (root : (P : ZMod (nextPrime P))^L = 1) :
    ∀ u ∈ ({2,3,5,11,29,61,89,8009,6659} : Finset ℕ), u ≠ P := by
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro eq
    subst P
    rw [show nextPrime 2 = 3 from next_value (by decide) (by decide) (by decide)] at dl
    have := Nat.le_of_dvd (by decide) dl
    omega
  · exact order_test (q := 5) (a := 2) (b := 2) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 7) (a := 2) (b := 3) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 13) (a := 3) (b := 4) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 31) (a := 5) (b := 6) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 67) (a := 6) (b := 11) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k <;> norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 97) (a := 8) (b := 12) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k <;> norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 8011) (a := 89) (b := 90) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact order_test (q := 6661) (a := 74) (b := 90) pl dl root
      (next_value (by decide) (by norm_num1)
        (by intro k hk; obtain ⟨hl, hr⟩ := mem_Ioo.mp hk; interval_cases k; norm_num1))
      (by decide) (by decide +kernel) (by decide +kernel)

-- The minimum m must have m²+m+1 prime. Only the following candidates
-- below 768 need to be removed, and each forces a short explicit chain.
-- Testing coprimality with k! checks all potential divisors up to k.
-- Only numbers at most 768² occur in this certificate.
lemma possible_prime {p : ℕ} (h : p.Prime) : (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) p = true := by
  dsimp only
  split
  · exact decide_eq_true h
  · split
    · exact beq_iff_eq.mpr (h.coprime_factorial_of_lt (by omega : 28 < p))
    · exact beq_iff_eq.mpr (h.coprime_factorial_of_lt (by omega : 768 < p))

lemma clear_factors {p k : ℕ} (lo : 1 < p) (hi : p ≤ k^2)
    (g : p.gcd (Nat.factorial k) = 1) : p.Prime := by
  by_contra n
  have large := (Nat.coprime_factorial_iff lo.ne').mp (show p.Coprime (Nat.factorial k) from g)
  exact large.not_ge ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.minFac_sq_le_self (by omega) n).trans hi))

lemma checked {p : ℕ} (cap : p ≤ 768^2) (h : (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) p = true) : p.Prime := by
  dsimp only at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · exact clear_factors (by omega) (by omega : p ≤ 28^2) (beq_iff_eq.mp h)
  exact clear_factors (by omega) cap (beq_iff_eq.mp h)

lemma next_checked {v q : ℕ} (lt : v < q) (pq : q.Prime)
    (hs : ∀ i : ℕ, i < q - (v+1) → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (v+1+i) = false) : nextPrime v = q := by
  apply next_value lt pq
  intro k hk pk
  obtain ⟨l,h⟩ := mem_Ioo.mp hk
  have bad := hs (k-(v+1)) (by omega)
  rw [Nat.add_sub_of_le (show v+1 ≤ k by omega), possible_prime pk] at bad
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 4096 in
lemma chunk0 : ∀ j : ℕ, j < 128 →
    let n := j + 0
    n % 6 = 5 → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) n = true → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (n^2+n+1) = true → n = 5 ∨ n = 17 ∨ n = 41 ∨ n = 59 ∨ n = 71 ∨ n = 89 ∨ n = 101 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 4096 in
lemma chunk1 : ∀ j : ℕ, j < 128 →
    let n := j + 128
    n % 6 = 5 → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) n = true → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (n^2+n+1) = true → n = 131 ∨ n = 167 ∨ n = 173 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 4096 in
lemma chunk2 : ∀ j : ℕ, j < 128 →
    let n := j + 256
    n % 6 = 5 → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) n = true → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (n^2+n+1) = true → n = 293 ∨ n = 383 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 4096 in
lemma chunk3 : ∀ j : ℕ, j < 128 →
    let n := j + 384
    n % 6 = 5 → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) n = true → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (n^2+n+1) = true → False := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 4096 in
lemma chunk4 : ∀ j : ℕ, j < 128 →
    let n := j + 512
    n % 6 = 5 → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) n = true → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (n^2+n+1) = true → False := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 4096 in
lemma chunk5 : ∀ j : ℕ, j < 128 →
    let n := j + 640
    n % 6 = 5 → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) n = true → (fun p : ℕ => if p ≤ 28 then decide p.Prime else if p ≤ 768 then p.gcd (Nat.factorial 28) == 1 else p.gcd (Nat.factorial 768) == 1) (n^2+n+1) = true → n = 677 ∨ n = 701 ∨ n = 743 ∨ n = 761 := by
  decide +kernel

lemma eligible_minimum {m : ℕ} (b : m < 768) (r : m%6=5)
    (pr : m.Prime) (f : (m^2+m+1).Prime) :
    m = 5 ∨ m = 17 ∨ m = 41 ∨ m = 59 ∨ m = 71 ∨ m = 89 ∨ m = 101 ∨ m = 131 ∨ m = 167 ∨ m = 173 ∨ m = 293 ∨ m = 383 ∨ m = 677 ∨ m = 701 ∨ m = 743 ∨ m = 761 := by
  by_cases b0 : m < 128
  · have h := chunk0 (m-0) (by omega)
    try dsimp only at h
    simp only [Nat.sub_zero, Nat.add_zero] at h
    have := h r (possible_prime pr) (possible_prime f)
    omega
  by_cases b1 : m < 256
  · have h := chunk1 (m-128) (by omega)
    try dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 128 ≤ m)] at h
    have := h r (possible_prime pr) (possible_prime f)
    omega
  by_cases b2 : m < 384
  · have h := chunk2 (m-256) (by omega)
    try dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 256 ≤ m)] at h
    have := h r (possible_prime pr) (possible_prime f)
    omega
  by_cases b3 : m < 512
  · have h := chunk3 (m-384) (by omega)
    try dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 384 ≤ m)] at h
    exact (h r (possible_prime pr) (possible_prime f)).elim
  by_cases b4 : m < 640
  · have h := chunk4 (m-512) (by omega)
    try dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 512 ≤ m)] at h
    exact (h r (possible_prime pr) (possible_prime f)).elim
  by_cases b5 : m < 768
  · have h := chunk5 (m-640) (by omega)
    try dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 640 ≤ m)] at h
    have := h r (possible_prime pr) (possible_prime f)
    omega
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in

theorem prime_floor (S : Finset ℕ) {P L : ℕ} (pl : L.Prime) (dl : L ∣ nextPrime P-1)
    (root : (P : ZMod (nextPrime P))^L = 1)
    (pr : ∀ p ∈ S, p.Prime) (top : P ∈ S) (maxP : ∀ p ∈ S, p ≤ P) (nt : S.Nontrivial)
    (res : ∀ p ∈ S.erase P, 8 ≤ p ∧ p%6=5)
    (closed : ∀ p ∈ S.erase P, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) :
    ∀ u ∈ S, 768 ≤ u := by
  let m := S.min' ⟨P,top⟩
  have hm : m ∈ S := S.min'_mem _
  have lo (v : ℕ) (hv : v ∈ S) : m ≤ v := S.min'_le _ hv
  have hm' : m ∈ S.erase P := by
    obtain ⟨x,hx⟩ := nt.erase_nonempty (a := P)
    obtain ⟨ne,h⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne_of_lt ((lo x h).trans_lt ((maxP x h).lt_of_ne ne)),hm⟩
  intro u hu
  apply le_trans _ (lo u hu)
  by_contra! b
  have force {p v q : ℕ} (hp : p ∈ S.erase P) (pv : v.Prime) (pq : q.Prime)
      (eq : nextPrime v = q) (dvd : q ∣ p^2+p+1) : v ∈ S := by
    obtain ⟨z,hz,ez⟩ := closed p hp q pq dvd
    have e := successor_injective pv (pr z hz) (eq.trans ez.symm)
    exact e.symm ▸ hz
  have step {p v q : ℕ} (hp : p ∈ S.erase P) (pv : v.Prime) (pq : q.Prime)
      (eq : nextPrime v = q) (fac : q=p^2+p+1) (a : v^p%q ≠ 1) (b : v^(p+1)%q ≠ 1) :
      v ∈ S.erase P := by
    have e : q-1=p*(p+1) := by rw [fac,Nat.add_sub_cancel]; ring
    exact mem_erase.mpr ⟨order_test pl dl root eq e a b,force hp pv pq eq fac.dvd⟩
  obtain ⟨t,ht,_,he⟩ := least_cubic (pr m hm) lo (closed m hm')
  have f : (m^2+m+1).Prime := he ▸ (next_spec t).2
  have casesM := eligible_minimum b (res m hm').2 (pr m hm) f
  clear he
  generalize m = v at hm' lo casesM
  rcases casesM with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · -- m = 5
    exact absurd (res _ hm').1 (by decide)
  · -- m = 17
    have h293 : 293 ∈ S.erase P := step (q := 307) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have h86137 : 86137 ∈ S.erase P := step (q := 86143) h293
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    exact absurd (res _ h86137).2 (by decide)
  · -- m = 41
    have h1721 : 1721 ∈ S.erase P := step (q := 1723) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a17 : 17 ∈ S := force (q := 19) h1721
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 17 a17) (by decide)
  · -- m = 59
    have h3539 : 3539 ∈ S.erase P := step (q := 3541) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a5 : 5 ∈ S := force (q := 7) h3539
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 5 a5) (by decide)
  · -- m = 71
    have h5107 : 5107 ∈ S.erase P := step (q := 5113) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    exact absurd (res _ h5107).2 (by decide)
  · -- m = 89
    have h8009 : 8009 ∈ S.erase P := step (q := 8011) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a6659 : 6659 ∈ S := force (q := 6661) h8009
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    have h6659 : 6659 ∈ S.erase P := mem_erase.mpr ⟨by have := maxP _ (mem_of_mem_erase h8009); omega, a6659⟩
    have a5 : 5 ∈ S := force (q := 7) h6659
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 5 a5) (by decide)
  · -- m = 101
    have h10301 : 10301 ∈ S.erase P := step (q := 10303) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a5 : 5 ∈ S := force (q := 7) h10301
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 5 a5) (by decide)
  · -- m = 131
    have h17291 : 17291 ∈ S.erase P := step (q := 17293) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a113 : 113 ∈ S := force (q := 127) h17291
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 113 a113) (by decide)
  · -- m = 167
    have h28051 : 28051 ∈ S.erase P := step (q := 28057) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    exact absurd (res _ h28051).2 (by decide)
  · -- m = 173
    have h30097 : 30097 ∈ S.erase P := step (q := 30103) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    exact absurd (res _ h30097).2 (by decide)
  · -- m = 293
    have h86137 : 86137 ∈ S.erase P := step (q := 86143) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    exact absurd (res _ h86137).2 (by decide)
  · -- m = 383
    have h147047 : 147047 ∈ S.erase P := step (q := 147073) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a69857 : 69857 ∈ S := force (q := 69859) h147047
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    have h69857 : 69857 ∈ S.erase P := mem_erase.mpr ⟨by have := maxP _ (mem_of_mem_erase h147047); omega, a69857⟩
    have a5 : 5 ∈ S := force (q := 7) h69857
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 5 a5) (by decide)
  · -- m = 677
    have h458993 : 458993 ∈ S.erase P := step (q := 459007) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a2753 : 2753 ∈ S := force (q := 2767) h458993
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    have h2753 : 2753 ∈ S.erase P := mem_erase.mpr ⟨by have := maxP _ (mem_of_mem_erase h458993); omega, a2753⟩
    have a5 : 5 ∈ S := force (q := 7) h2753
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 5 a5) (by decide)
  · -- m = 701
    have h492083 : 492083 ∈ S.erase P := step (q := 492103) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a5 : 5 ∈ S := force (q := 7) h492083
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 5 a5) (by decide)
  · -- m = 743
    have h552791 : 552791 ∈ S.erase P := step (q := 552793) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a157 : 157 ∈ S := force (q := 163) h552791
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 157 a157) (by decide)
  · -- m = 761
    have h579881 : 579881 ∈ S.erase P := step (q := 579883) hm'
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)
    have a11 : 11 ∈ S := force (q := 13) h579881
      (checked (by decide) (by decide +kernel)) (checked (by decide) (by decide +kernel))
      (next_checked (by decide) (checked (by decide) (by decide +kernel)) (by decide +kernel))
      (by decide)
    exact absurd (lo 11 a11) (by decide)

-- Credit: @para1lel
-- Source: reductions/oeis-a350072.R1.H3.R1.lean
theorem product_dvd_of_no_overflow {S : Finset ℕ} {G B : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hG : ∀ p ∈ S, G p ≠ 0)
    (hclosed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ G p → ∃ u ∈ S, nextPrime u = q)
    (hcap : ∀ u ∈ S, (∑ p ∈ S, (G p).factorization (nextPrime u)) ≤ B u) :
    (∏ p ∈ S, G p) ∣ ∏ u ∈ S, nextPrime u ^ B u := by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hG)
    (prod_ne_zero_iff.mpr (fun u _ => pow_ne_zero _ (next_spec u).2.ne_zero))).mp
  intro q
  by_cases hp : q.Prime
  · by_cases hd : q ∣ ∏ p ∈ S, G p
    · obtain ⟨p,hpS,hdp⟩ := (hp.prime.dvd_finsetProd_iff G).mp hd
      obtain ⟨u,hu,rfl⟩ := hclosed p hpS q hp hdp
      rw [Nat.factorization_prod_apply hG,shift_exponent S B hS hu]
      exact hcap u hu
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/- The inequalities below leave a single prime-length obstruction. The top
successor Q divides one and only one copy among the lower rows, and must
divide the last row at least twice. -/
set_option maxHeartbeats 1500000 in
theorem normal_form {S : Finset ℕ} {e : ℕ → ℕ} {P : ℕ}
    (top : P ∈ S) (pp : P.Prime) (big : 2 ≤ e P) (nt : S.Nontrivial)
    (below : ∀ p ∈ S, p ≠ P → p.Prime ∧ p < P ∧ e p = 1)
    (hd : (∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣ ∏ p ∈ S, nextPrime p^(2*e p)) :
    let T := S.erase P
    let r := 2*e P+1
    let Q := nextPrime P
    let X := ∑ i ∈ range r, P^i
    r.Prime ∧ r ∣ Q-1 ∧ 768^2 ≤ Q ∧ 768 ≤ P ∧
    (∀ p ∈ T, p.Prime ∧ 768 ≤ p ∧ p%6=5 ∧ p < P) ∧
    (∏ p ∈ T, (p^2+p+1)).factorization Q ≤ 1 ∧ Q^2 ∣ X ∧
    768^2*X ≤ P^2 * Q^(1+X.factorization Q) ∧
    X*(∏ p ∈ T, (p^2+p+1)) ∣ Q^(r-1)*(∏ p ∈ T, nextPrime p^2) := by
  let r := 2*e P+1
  let X := ∑ i ∈ range r, P^i
  let T := S.erase P
  let Q := nextPrime P
  have lo (p : ℕ) (hp : p ∈ T) := below p (mem_of_mem_erase hp) (mem_erase.mp hp).1
  have low (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p < P := ⟨(lo p hp).1,(lo p hp).2.1⟩
  have all (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ P := by
    by_cases eq : p = P
    · subst p
      exact ⟨pp,le_rfl⟩
    exact ⟨(below p hp eq).1,(below p hp eq).2.1.le⟩
  have pr (p : ℕ) (hp : p ∈ S) := (all p hp).1
  have maxP (p : ℕ) (hp : p ∈ S) := (all p hp).2
  have hx : (∏ p ∈ T, ∑ i ∈ range (2*e p+1), p^i) = ∏ p ∈ T, (p^2+p+1) :=
    prod_congr rfl fun p hp => by rw [(lo p hp).2.2]; exact cubic_sum p
  have hy : (∏ p ∈ T, nextPrime p^(2*e p)) = ∏ p ∈ T, nextPrime p^2 :=
    prod_congr rfl fun p hp => by rw [(lo p hp).2.2,mul_one]
  have d : (∏ p ∈ T, (p^2+p+1)) ∣ ∏ p ∈ S, nextPrime p^(2*e p) := by
    rw [← hx]
    exact (prod_dvd_prod_of_subset _ _ _ (erase_subset P S)).trans hd
  have fact : X*(∏ p ∈ T, (p^2+p+1)) ∣ Q^(r-1)*(∏ p ∈ T, nextPrime p^2) := by
    rw [← hx,← hy]
    exact (mul_prod_erase S (fun p => ∑ i ∈ range (2*e p+1), p^i) top).dvd.trans
      (hd.trans (mul_prod_erase S (fun p => nextPrime p^(2*e p)) top).symm.dvd)
  have five : 5 ≤ r := by unfold r; omega
  obtain ⟨pl,dl,qd,_⟩ := top_constraints top pp big below hd
  have root : (P : ZMod Q)^r = 1 := geom_mod_pow qd
  have fixed := fixed_rows five pl dl root
  have res := sub_residues T S e pr (erase_subset P S)
    (fun u hu h => mem_erase.mpr ⟨fixed u hu,h⟩)
    (fun h5 _ => (below 5 h5 (fixed 5 (by decide))).2.2) d
  have closed (p : ℕ) (hp : p ∈ T) (q : ℕ) (pq : q.Prime) (f : q ∣ p^2+p+1) :
      ∃ u ∈ S, nextPrime u = q := by
    have dd := (f.trans (dvd_prod_of_mem (fun x => x^2+x+1) hp)).trans d
    obtain ⟨u,hu,du⟩ := (pq.prime.dvd_finsetProd_iff _).mp dd
    exact ⟨u,hu,((Nat.prime_dvd_prime_iff_eq pq (next_spec u).2).mp
      (pq.dvd_of_dvd_pow du)).symm⟩
  have floor := prime_floor S pl dl root pr top maxP nt res closed
  have lP := floor P top
  have lQ : 768^2 ≤ Q := by
    let m := S.min' ⟨P,top⟩
    have hm : m ∈ S := S.min'_mem _
    have mm (p : ℕ) (hp : p ∈ S) : m ≤ p := S.min'_le _ hp
    obtain ⟨x,hx'⟩ := nt.erase_nonempty (a := P)
    have ml := (mm x (mem_of_mem_erase hx')).trans_lt (low x hx').2
    obtain ⟨u,hu,_,eq⟩ := least_cubic (pr m hm) mm (closed m (mem_erase.mpr ⟨ml.ne,hm⟩))
    have ub : nextPrime u ≤ Q := by
      rcases (maxP u hu).eq_or_lt with h|h
      · subst u; exact le_rfl
      exact (next_le h pp).trans (next_spec P).1.le
    rw [eq] at ub
    exact (Nat.pow_le_pow_left (floor m hm) 2).trans (by omega)
  obtain ⟨lt,pq⟩ := next_spec P
  have cnt := (low_count T pq (fun p hp => ⟨(low p hp).1.pos, (low p hp).2.trans lt⟩)).2
    fun p hp => (res p hp).2
  have tel := telescope T 768 P lP fun p hp =>
    ⟨floor _ (mem_of_mem_erase hp),(low p hp).1,next_le (low p hp).2 pp⟩
  have lb : P^4 < X := block_more five (by decide)
  have nz : X ≠ 0 := by omega
  have rem : 768^2*X ≤ P^2 * Q^(1+X.factorization Q) :=
    remaining pq (prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _))
      (prod_pos fun p _ => pow_pos (next_spec p).2.pos _) nz fact tel cnt
  refine ⟨pl,dl,lQ,lP,fun p hp => ⟨(low p hp).1,floor p (mem_of_mem_erase hp),
    (res p hp).2,(low p hp).2⟩,cnt,?_,rem,fact⟩
  apply (pq.pow_dvd_iff_le_factorization nz).mpr
  by_contra! h
  obtain ⟨q,pr',l,u⟩ := Nat.exists_prime_lt_and_le_two_mul P pp.ne_zero
  have bad : 768^2*P^4 < 768^2*P^4 := calc
    _ < 768^2*X := Nat.mul_lt_mul_of_pos_left lb (by decide)
    _ ≤ _ := rem
    _ ≤ P^2 * Q^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pq.pos (by
      change X.factorization Q < 2 at h
      omega))
    _ ≤ P^2 * (2*P)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((next_le l pr').trans u) 2)
    _ ≤ _ := by linarith only [show 0 ≤ P^4 from Nat.zero_le _]
  exact bad.false

/-- Some prime below the largest input prime repeats. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 2 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) →
    (∃ p ∈ S, ∃ u ∈ S, p < u ∧ 2 ≤ e p) →
    let G := fun p => ∑ i ∈ range (2 * e p + 1), p ^ i
    (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →
      ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ G p) →
    ¬ (∏ p ∈ S, G p) ∣ ∏ u ∈ S, nextPrime u ^ (2 * e u)

/-- A single exceptional row, of prime length r. The other rows are
quadratics. There are no variable multiplicities on the smaller primes. -/
def H2 : Prop :=
  ∀ (P r : ℕ) (T : Finset ℕ), P.Prime → 768 ≤ P → r.Prime → 5 ≤ r →
    let Q := nextPrime P
    let X := ∑ i ∈ range r, P^i
    768^2 ≤ Q → r ∣ Q-1 → Q^2 ∣ X →
    768^2*X ≤ P^2 * Q^(1+X.factorization Q) →
    (∀ p ∈ T, p.Prime ∧ 768 ≤ p ∧ p%6=5 ∧ p < P) →
    (∏ p ∈ T, (p^2+p+1)).factorization Q ≤ 1 →
    ¬ X*(∏ p ∈ T, (p^2+p+1)) ∣ Q^(r-1)*(∏ p ∈ T, nextPrime p^2)

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1.H3 := by
  intro lower last S e hc facts repeated G closed conn
  by_contra! cap
  have pos (p : ℕ) (hp : p ∈ S) : G p ≠ 0 := by
    have he := (facts p hp).2
    exact (Nat.zero_lt_one.trans
      (geom_large (facts p hp).1.one_lt (by omega : 1 < 2*e p+1))).ne'
  have hd := product_dvd_of_no_overflow (B := fun p => 2*e p)
    (fun p hp => (facts p hp).1) pos closed cap
  by_cases some : ∃ p ∈ S, ∃ u ∈ S, p < u ∧ 2 ≤ e p
  · exact lower S e hc facts some conn hd
  obtain ⟨P,hP,big⟩ := repeated
  have other (p : ℕ) (hp : p ∈ S) (ne : p ≠ P) : p.Prime ∧ p < P ∧ e p = 1 := by
    have lt := (lt_or_gt_of_ne ne).resolve_right fun h => some ⟨P,hP,p,hp,h,big⟩
    have b : ¬ 2 ≤ e p := fun h => some ⟨p,hp,P,hP,lt,h⟩
    exact ⟨(facts p hp).1,lt,by have := (facts p hp).2; omega⟩
  have pp := (facts P hP).1
  obtain ⟨pl,dl,lQ,lP,res,cnt,sq,rem,fact⟩ :=
    normal_form hP pp big (one_lt_card_iff_nontrivial.mp hc) other hd
  exact last P (2*e P+1) (S.erase P) pp lP pl (by omega) lQ dl sq rem res cnt fact

end OMA.R_oeis_a350072_R1_H3_R2

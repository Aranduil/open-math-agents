import OMAStatements.S_oeis_a243837

/-!
# Primitive roots in consecutive prime blocks

Source: https://oeis.org/A243837 (Zhi-Wei Sun)
Credit: @winsid96

A failure for a pair q,p has a witness p-1 = r*k with r prime
and q^k = 1 modulo p. For a block of width at most D with p > D,
this forces p to divide d^(2*k)-1 for a gap 2 ≤ d ≤ D.
We bound the number of starting indices affected by k ≤ K by
2*(m+1)*D*K^2. The estimates for bounded r and the intermediate
range (r > R, k > K) are the two remaining hypotheses.
-/

namespace OMA.R_oeis_a243837_R1

open Finset
open scoped Classical

section

/-- Among divisors of d^(2k)−1, the primes larger than D ≥ d each
cost at least a factor d in the product. -/
lemma fewDivisors {D d k : ℕ} (hd : 2 ≤ d) (hD : d ≤ D) (hk : 1 ≤ k) :
    ((d^(2*k)-1).primeFactors.filter fun p => D < p).card ≤ 2*k := by
  let S := (d^(2*k)-1).primeFactors.filter fun p => D < p
  have pos : 1 < d^(2*k) := one_lt_pow₀ hd (by omega)
  have bound : d^S.card ≤ d^(2*k)-1 := calc
    d^S.card = ∏ _p ∈ S, d := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun _ h => hD.trans (mem_filter.mp h).2.le)
    _ ≤ _ := Nat.le_of_dvd (by omega) (dvd_trans
      (prod_dvd_prod_of_subset S (d^(2*k)-1).primeFactors (fun p => p) (filter_subset (fun p => D < p) _)) (Nat.prod_primeFactors_dvd _))
  change S.card ≤ _
  by_contra! h
  exact (pow_lt_pow_right₀ (by omega : 1 < d) h).not_ge
    (bound.trans (Nat.sub_le _ _))

lemma exceptionalCount (D K : ℕ) :
    ((Icc 2 D).biUnion fun d =>
      (Icc 1 K).biUnion fun k =>
        ((d^(2*k)-1).primeFactors.filter fun p => D < p)).card ≤ D * (K * (2*K)) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _d ∈ Icc 2 D, K*(2*K) := by
      apply sum_le_sum
      intro d hd
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _k ∈ Icc 1 K, 2*K := by
          apply sum_le_sum
          intro k hk
          obtain ⟨lo,hi⟩ := mem_Icc.mp hd
          obtain ⟨start,stop⟩ := mem_Icc.mp hk
          exact (fewDivisors lo hi start).trans (by omega)
        _ = _ := by simp [Nat.card_Icc]
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)

end

section

/-- Failure of primitivity is detected at a prime divisor of the
index, with a complementary exponent k. -/
lemma obstruction {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (bad : ¬ IsPrimitiveRoot (q : ZMod p) (p-1)) :
    ∃ r k : ℕ, r.Prime ∧ 1 ≤ k ∧ p-1 = r*k ∧ (q : ZMod p)^k = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nonzero : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  obtain ⟨b,hb⟩ := orderOf_dvd_iff_pow_eq_one.mpr
    (ZMod.pow_card_sub_one_eq_one nonzero)
  have bne : b ≠ 1 := by
    intro e
    rw [e,mul_one] at hb
    exact bad (IsPrimitiveRoot.iff_orderOf.mpr hb.symm)
  obtain ⟨r,prime,c,hc⟩ := Nat.exists_prime_and_dvd bne
  let k := orderOf (q : ZMod p) * c
  have eq : p-1 = r*k := by rw [hb,hc]; unfold k;ring
  have pos : 1 ≤ k := by
    have := hp.two_le
    by_contra! h
    rw [show k = 0 by omega,mul_zero] at eq
    omega
  exact ⟨r,k,prime,pos,eq,by unfold k;rw [pow_mul,pow_orderOf_eq_one,one_pow]⟩

lemma gapPower {p q d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (gap : p+d = q ∨ q+d = p) (h : (q : ZMod p)^k = 1) :
    p ∣ d^(2*k)-1 := by
  have sq : (d : ZMod p)^2 = (q : ZMod p)^2 := by
    rcases gap with l|r
    · rw [← l, Nat.cast_add, ZMod.natCast_self, zero_add]
    · have s : (q : ZMod p) + d = 0 := by rw [← Nat.cast_add,r,ZMod.natCast_self]
      have e : (d : ZMod p) = -q := eq_neg_of_add_eq_zero_left (by rw [add_comm,s])
      rw [e,neg_sq]
  have pos : 1 < d^(2*k) := one_lt_pow₀ hd (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub pos.le, Nat.cast_pow,
    Nat.cast_one,pow_mul,sq,← pow_mul,mul_comm 2 k,pow_mul,h,one_pow,sub_self]

end

section

lemma blockGap {P : ℕ → ℕ} (mono : StrictMono P) (pr : ∀ r, (P r).Prime)
    {n D m : ℕ} (large : D < n) (low : 2 ≤ D) (width : P (n+m) ≤ P n + D)
    {i j : Fin (m+1)} (ne : i ≠ j) :
    ∃ d ∈ Icc 2 D, P (n+j.val)+d = P (n+i.val) ∨ P (n+i.val)+d = P (n+j.val) := by
  have bounds (a : Fin (m+1)) :
      P n ≤ P (n+a.val) ∧ P (n+a.val) ≤ P n + D ∧ Odd (P (n+a.val)) := by
    have min : n+a.val ≤ P (n+a.val) := mono.id_le _
    exact ⟨mono.monotone (by omega), (mono.monotone (by omega : n+a.val ≤ n+m)).trans width,
      (pr _).odd_of_ne_two (by omega)⟩
  have neq : P (n+i.val) ≠ P (n+j.val) := by
    intro e
    exact ne (Fin.ext (Nat.add_left_cancel (mono.injective e)))
  obtain ⟨a,b,⟨u,eu⟩⟩ := bounds i
  obtain ⟨c,d,⟨v,ev⟩⟩ := bounds j
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨P (n+j.val)-P (n+i.val), mem_Icc.mpr (by omega), Or.inr (by omega)⟩
  · exact ⟨P (n+i.val)-P (n+j.val), mem_Icc.mpr (by omega), Or.inl (by omega)⟩

lemma shiftedCount {P : ℕ → ℕ} (mono : StrictMono P) (A E : Finset ℕ) (m : ℕ) :
    (A.filter fun n => ∃ j : Fin (m+1), P (n+j.val) ∈ E).card ≤ (m+1)*E.card := by
  let S := fun j : Fin (m+1) => A.filter fun n => P (n+j.val) ∈ E
  have incl : (A.filter fun n => ∃ j : Fin (m+1), P (n+j.val) ∈ E) ⊆ univ.biUnion S := by
    intro n hn
    obtain ⟨ha,j,hj⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨ha,hj⟩⟩
  apply (card_le_card incl).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j : Fin (m+1), E.card := by
      apply sum_le_sum
      intro j _
      apply card_le_card_of_injOn (fun n => P (n+j.val))
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ h => Nat.add_right_cancel (mono.injective h)
    _ = _ := by simp

end

section

lemma localCriterion {P : ℕ → ℕ} (mono : StrictMono P) (pr : ∀ i, (P i).Prime)
    {n D K m R : ℕ} (large : D < n) (low : 2 ≤ D) (width : P (n+m) ≤ P n+D)
    (early : ∀ i j : Fin (m+1), i ≠ j → ∀ r k : ℕ,
      r.Prime → r ≤ R → P (n+j.val)-1 = r*k →
        (P (n+i.val) : ZMod (P (n+j.val)))^k ≠ 1)
    (middle : ¬ (∃ i j : Fin (m+1), i ≠ j ∧ ∃ r k : ℕ,
      r.Prime ∧ R < r ∧ K < k ∧ P (n+j.val)-1 = r*k ∧
        (P (n+i.val) : ZMod (P (n+j.val)))^k = 1))
    (avoid : ¬ ∃ j : Fin (m+1), P (n+j.val) ∈
      ((Icc 2 D).biUnion fun d =>
      (Icc 1 K).biUnion fun k =>
        ((d^(2*k)-1).primeFactors.filter fun p => D < p))) :
    ∀ i j : Fin (m+1), i ≠ j →
      IsPrimitiveRoot (P (n+i.val) : ZMod (P (n+j.val))) (P (n+j.val)-1) := by
  intro i j ne
  by_contra bad
  have neq : P (n+j.val) ≠ P (n+i.val) := fun h =>
    ne (Fin.ext (Nat.add_left_cancel (mono.injective h.symm)))
  obtain ⟨r,k,hp,hk,eq,hpow⟩ := obstruction (pr _) (pr _) neq bad
  have gt : R < r := lt_of_not_ge fun h => early i j ne r k hp h eq hpow
  have small : k ≤ K := le_of_not_gt fun h => middle ⟨i,j,ne,r,k,hp,gt,h,eq,hpow⟩
  obtain ⟨d,hd,gap⟩ := blockGap mono pr large low width ne
  have lo := (mem_Icc.mp hd).1
  have pos : 1 < d^(2*k) := one_lt_pow₀ lo (by omega)
  have lb : n+j.val ≤ P (n+j.val) := mono.id_le _
  apply avoid
  refine ⟨j,mem_biUnion.mpr ⟨d,hd,mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,small⟩,?_⟩⟩⟩
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pr _,gapPower lo hk gap hpow,by omega⟩,by omega⟩

lemma finiteTest {P : ℕ → ℕ} (mono : StrictMono P) (pr : ∀ i, (P i).Prime)
    {D K c m R : ℕ} (low : 2 ≤ D) (size : 4*c*(m+1) < D) (hk : 1 ≤ K) :
    let X := D^2*K^2
    let A := Ioc X (2*X)
    let S := A.filter fun n => P (n+m) ≤ P n + D ∧
    ∀ i j : Fin (m+1), i ≠ j → ∀ r k : ℕ,
      r.Prime → r ≤ R → P (n+j.val)-1 = r*k →
        (P (n+i.val) : ZMod (P (n+j.val)))^k ≠ 1
    let T := A.filter fun n => ∃ i j : Fin (m+1), i ≠ j ∧ ∃ r k : ℕ,
      r.Prime ∧ R < r ∧ K < k ∧ P (n+j.val)-1 = r*k ∧
        (P (n+i.val) : ZMod (P (n+j.val)))^k = 1
    X ≤ c*S.card → 2*c*T.card ≤ X →
      ∃ n ∈ A, ∀ i j : Fin (m+1), i ≠ j →
      IsPrimitiveRoot (P (n+i.val) : ZMod (P (n+j.val))) (P (n+j.val)-1) := by
  intro X A S T many few
  let E := (Icc 2 D).biUnion fun d =>
      (Icc 1 K).biUnion fun k =>
        ((d^(2*k)-1).primeFactors.filter fun p => D < p)
  let V := A.filter fun n => ∃ j : Fin (m+1), P (n+j.val) ∈ E
  have vBound : 2*c*V.card < X := calc
    2*c*V.card ≤ 2*c*((m+1)*(D*(K*(2*K)))) := by
      apply Nat.mul_le_mul_left
      exact (shiftedCount mono A E m).trans (Nat.mul_le_mul_left _ (exceptionalCount D K))
    _ = (4*c*(m+1))*(D*K^2) := by ring
    _ < D*(D*K^2) := Nat.mul_lt_mul_of_pos_right size (by positivity)
    _ = X := by unfold X;ring
  have enough : ¬ S ⊆ T ∪ V := by
    intro sub
    have h := Nat.mul_le_mul_left (2*c) ((card_le_card sub).trans (card_union_le T V))
    rw [Nat.mul_add,Nat.mul_assoc 2 c S.card] at h
    omega
  obtain ⟨n,hs,hclear⟩ := Finset.not_subset.mp enough
  obtain ⟨ha,width,early⟩ := mem_filter.mp hs
  have middle := (not_or.mp (mt mem_union.mpr hclear)).1
  have avoid := (not_or.mp (mt mem_union.mpr hclear)).2
  have dx : D ≤ X := by
    unfold X
    exact le_trans (by nlinarith : D ≤ D^2) (by nlinarith [show 1 ≤ K^2 by nlinarith])
  have large := lt_of_le_of_lt dx (mem_Ioc.mp ha).1
  exact ⟨n,ha,localCriterion (K := K) mono pr large low width early
    (fun h => middle (mem_filter.mpr ⟨ha,h⟩)) (fun h => avoid (mem_filter.mpr ⟨ha,h⟩))⟩

end

/-- A positive proportion for blocks passing the tests at finitely
many small prime divisors. For fixed m and t the lower bound has
to be independent of the cutoff R. -/
def H1 : Prop :=
  ∀ m t : ℕ, 1 ≤ m → 1 ≤ t →
    ∃ c : ℕ, 1 ≤ c ∧ ∀ R B : ℕ, ∃ D : ℕ, B < D ∧
    (let P := Nat.nth Nat.Prime
     let K := D^t
     let X := D^2*K^2
     let A := Ioc X (2*X)
     X ≤ c * (A.filter fun n => P (n+m) ≤ P n + D ∧
       ∀ i j : Fin (m+1), i ≠ j → ∀ r k : ℕ,
         r.Prime → r ≤ R → P (n+j.val)-1 = r*k →
           (P (n+i.val) : ZMod (P (n+j.val)))^k ≠ 1).card)

/-- A density estimate for the intermediate prime divisors.
The complementary exponents through K are handled unconditionally. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, 1 ≤ t ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ R B : ℕ, ∀ D : ℕ, B < D →
    let P := Nat.nth Nat.Prime
    let K := D^t
    let X := D^2*K^2
    let A := Ioc X (2*X)
    L * (A.filter fun n => ∃ i j : Fin (m+1), i ≠ j ∧ ∃ r k : ℕ,
        r.Prime ∧ R < r ∧ K < k ∧ P (n+j.val)-1 = r*k ∧
          (P (n+i.val) : ZMod (P (n+j.val)))^k = 1).card ≤ X

open OMA.S_oeis_a243837

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243837.main := by
  intro small mid m hm
  obtain ⟨t,ht,medium⟩ := mid m hm
  obtain ⟨c,hc,positive⟩ := small m t hm ht
  obtain ⟨R,B,tailBound⟩ := medium (2*c) (by omega)
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨D,hD,lower⟩ := positive R (B + b + 4*c*(m+1) + 2)
  let K := D^t
  let P := Nat.nth Nat.Prime
  have dp : 0 < D := by omega
  have hk : 1 ≤ K := Nat.succ_le_of_lt (by unfold K; positivity)
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pr : ∀ i, (P i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  obtain ⟨n,hn,good⟩ := finiteTest (m := m) (c := c) (R := R) (D := D)
    mono pr (by omega) (by omega) hk lower (tailBound D (by omega))
  have dx : D ≤ D^2*K^2 := by
    exact le_trans (by nlinarith : D ≤ D^2) (by nlinarith [show 1 ≤ K^2 by nlinarith])
  have dn := lt_of_le_of_lt dx (mem_Ioc.mp hn).1
  refine ⟨n+1,⟨by omega,?_⟩,by omega⟩
  intro i j ne
  have transfer : ∀ a p : ℕ, a = P (n+i.val) → p = P (n+j.val) →
      IsPrimitiveRoot (a : ZMod p) (p-1) := by
    rintro _ _ rfl rfl
    exact good i j ne
  apply transfer <;> unfold primeAt P <;> congr 1 <;> omega

end OMA.R_oeis_a243837_R1

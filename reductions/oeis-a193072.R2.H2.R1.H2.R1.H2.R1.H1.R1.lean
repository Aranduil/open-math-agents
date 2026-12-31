import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open OMA.R_oeis_a193072_R2_H2_R1
open OMA.R_oeis_a193072_R2_H2_R1.PrimitiveDivisors
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1

/-!
Reverse the search of @MonMothma1ABY. A forbidden state gives an odd
square with divisor sum three times itself. Using the order results of
@ddanila, we exclude supports of size eight and nine. Also, a support
without 5 would need at least sixteen primes.

Write a local geometric length as one plus the exponent of its prime.
Keep the length t at 3. At every other prime remove all factors of 3
from the length, dropping lengths that become one. This gives B and a.
Multiplying a length by 3 appends the factor x²+x+1 to the numerator
and x² to the denominator, where x is the prime to the current length.
No prime congruent to 2 modulo 3 divides this new numerator factor.
Hence their full lengths are already determined by the product D.

For primes congruent to 1 modulo 3, exactly t length multiplications
remain by the valuation at 3. If u/v is the current ratio, every prime
of the reduced numerator requires a further multiplication at that
prime. Taking the least one removes all choices at each move.
With one move left the reduced numerator must be exactly x².

The two hypotheses exclude this necessary square, first for B equal to
the singleton containing 3 and then for general remaining lengths.
Neither exclusion follows just from the finite tests below.
-/

/-- No prime other than 3 has a nontrivial length after removing powers of 3. -/
def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → Odd t →
  let B : Finset ℕ := {3}
  let a := fun _ : ℕ => t
  let D := ∏ p ∈ B, ∑ i ∈ range (a p), p^i
  let E := D.primeFactors.filter fun q => q % 3 = 2
  let J := B ∪ E
  let r := fun p => if p%3 = 2 then D.factorization p+1 else a p
  10 ≤ J.card+t → (J.card+t ≤ 15 → 5 ∈ E) →
  (∀ p ∈ J, 1 < r p ∧ Odd (r p)) →
  (∀ p ∈ E, r p / 3^((r p).factorization 3) = if p ∈ B then a p else 1) →
  let u := ∏ p ∈ J, ∑ i ∈ range (r p), p^i
  let v := 3 * ∏ p ∈ J, p^(r p-1)
  let move := fun z : ℕ × ℕ =>
    let p := (z.1 / z.1.gcd z.2).minFac
    let x := p^(z.2.factorization p + 1)
    (z.1 * (x^2+x+1), z.2*x^2)
  let z := move^[t-1] (u,v)
  let q := (z.1 / z.1.gcd z.2).minFac
  let x := q^(z.2.factorization q + 1)
  z.1 / z.1.gcd z.2 ≠ x^2

/-- The nontrivial lengths at primes other than 3 are odd and prime to 3. -/
def H2 : Prop :=
  ∀ (B : Finset ℕ) (a : ℕ → ℕ), 3 ∈ B → B ≠ {3} →
  (∀ p ∈ B, p.Prime ∧ Odd p ∧ 1 < a p ∧ Odd (a p) ∧ (p ≠ 3 → ¬ 3 ∣ a p)) →
  let t := a 3
  let D := ∏ p ∈ B, ∑ i ∈ range (a p), p^i
  let E := D.primeFactors.filter fun q => q % 3 = 2
  let J := B ∪ E
  let r := fun p => if p%3 = 2 then D.factorization p+1 else a p
  10 ≤ J.card+t → (J.card+t ≤ 15 → 5 ∈ E) →
  (∀ p ∈ J, 1 < r p ∧ Odd (r p)) →
  (∀ p ∈ E, r p / 3^((r p).factorization 3) = if p ∈ B then a p else 1) →
  let u := ∏ p ∈ J, ∑ i ∈ range (r p), p^i
  let v := 3 * ∏ p ∈ J, p^(r p-1)
  let move := fun z : ℕ × ℕ =>
    let p := (z.1 / z.1.gcd z.2).minFac
    let x := p^(z.2.factorization p + 1)
    (z.1 * (x^2+x+1), z.2*x^2)
  let z := move^[t-1] (u,v)
  let q := (z.1 / z.1.gcd z.2).minFac
  let x := q^(z.2.factorization q + 1)
  z.1 / z.1.gcd z.2 ≠ x^2

lemma last_power {p a b j : ℕ} (hp : 1 < p) (h : b*(p-1) < a*p)
    (he : (a*p-b*(p-1))*p^(j+1) = a*p) :
    a*(∑ i ∈ range (j+1), p^i) = b*p^j := by
  have e : a*p*p^(j+1) = a*p + b*(p-1)*p^(j+1) := by
    rw [Nat.sub_mul] at he
    have := Nat.mul_le_mul_right (p^(j+1)) h.le
    omega
  have e' : a*p^(j+1) = a + b*(p-1)*p^j := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < p)
    calc
      _ = a*p*p^(j+1) := by ring
      _ = _ := by rw [e,pow_succ];ring
  have g : (∑ i ∈ range (j+1), p^i)*(p-1) = p^(j+1)-1 := geom_sum_mul_of_one_le hp.le _
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp)
  rw [mul_assoc a, g,Nat.mul_sub,Nat.mul_one,e']
  rw [Nat.add_sub_cancel_left]
  ring

lemma assign_prime {A : Finset ℕ} {p e : ℕ} (g : ℕ → ℕ)
    (hp : p ∉ A) :
    let f := fun q => if q = p then e else g q
    (∏ q ∈ insert p A, ∑ i ∈ range (2*f q+1), q^i) =
      (∏ q ∈ A, ∑ i ∈ range (2*g q+1), q^i) * (∑ i ∈ range (2*e+1), p^i) ∧
    (∏ q ∈ insert p A, q^(2*f q)) = (∏ q ∈ A, q^(2*g q)) * p^(2*e) := by
  intro f
  have eq (q : ℕ) (hq : q ∈ A) : f q = g q := if_neg (by rintro rfl; contradiction)
  have ep : f p = e := if_pos rfl
  rw [prod_insert hp,prod_insert hp,ep]
  constructor
  · rw [mul_comm]
    exact congrArg (· * _) (prod_congr rfl fun q hq => by rw [eq q hq])
  · rw [mul_comm]
    exact congrArg (· * _) (prod_congr rfl fun q hq => by rw [eq q hq])

set_option maxHeartbeats 1400000 in
lemma reflect_states (k n : ℕ) :
    let W : Finset ℕ := {3}
    let next := fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ∀ (u v m h : ℕ) (S : Finset ℕ),
      (u,v,m,h,S) ∈ (fun T : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) => T.biUnion next)^[n]
        {(1,3,1,k,∅)} →
      ∃ (A : Finset ℕ) (g : ℕ → ℕ),
        (∀ q ∈ A, q.Prime ∧ Odd q ∧ 0 < g q ∧ q ≤ m ∧ q ∉ S) ∧
        (∀ q ∈ S, q.Prime ∧ Odd q ∧ q ≤ m) ∧
        (3 ≤ m → 3 ∈ A ∨ 3 ∈ S) ∧ A.card + S.card + h = k ∧
        u = (∏ q ∈ A, ∑ i ∈ range (2*g q+1), q^i) * ∏ q ∈ S, q ∧
        v = 3 * (∏ q ∈ A, q^(2*g q)) * ∏ q ∈ S, (q-1) := by
  intro W next
  induction n with
  | zero =>
    intro u v m h S he
    simp only [Function.iterate_zero_apply,mem_singleton,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨∅,fun _ => 1,by simp⟩
  | succ n ih =>
    intro u' v' m' h' S' he
    rw [Function.iterate_succ_apply'] at he
    obtain ⟨⟨u,v,m,h,S⟩,hprev,hh⟩ := mem_biUnion.mp he
    obtain ⟨A,g,ha,hs,h3,hk,hu,hv⟩ := ih u v m h S hprev
    dsimp only [next] at hh
    split at hh
    · obtain ⟨p,hp,hz⟩ := mem_image.mp hh
      obtain ⟨hp,hpr,ho,hw,_⟩ := mem_filter.mp hp
      obtain ⟨hm,hb⟩ := mem_Ioc.mp hp
      have hpos : 0 < h := by
        by_contra! hle
        rw [show h = 0 by omega, zero_mul,Nat.zero_div] at hb
        omega
      have hps : p ∉ S := fun hp => hm.not_ge (hs p hp).2.2
      simp only [Prod.mk.injEq] at hz
      rcases hz with ⟨rfl,rfl,rfl,rfl,rfl⟩
      refine ⟨A,g,?_,?_,?_,?_,?_,?_⟩
      · intro q hq
        obtain ⟨h1,h2,h4,h5,h6⟩ := ha q hq
        exact ⟨h1,h2,h4,by omega,fun hq' => (mem_insert.mp hq').elim (by omega) h6⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨hpr,ho,le_rfl⟩
        obtain ⟨h1,h2,h4⟩ := hs q hq
        exact ⟨h1,h2,by omega⟩
      · intro hp3
        by_cases h : 3 ≤ m
        · exact (h3 h).imp_right (fun hq => mem_insert_of_mem hq)
        have he := hw 3 (mem_singleton_self _) (by omega)
        exact Or.inr (mem_insert.mpr (.inl (by omega)))
      · rw [card_insert_of_notMem hps]; omega
      · rw [hu,prod_insert hps];ring
      · rw [hv,prod_insert hps];ring
    · obtain ⟨p,hp,he⟩ := mem_biUnion.mp hh
      obtain ⟨e,he,hz⟩ := mem_image.mp he
      have hepos : 1 ≤ e := (mem_Icc.mp (mem_filter.mp he).1).1
      have hpa : p ∉ A := fun h => (ha p h).2.2.2.2 hp
      obtain ⟨hpr,ho,hm⟩ := hs p hp
      simp only [Prod.mk.injEq] at hz
      rcases hz with ⟨rfl,rfl,rfl,rfl,rfl⟩
      refine ⟨insert p A,fun q => if q = p then e else g q,?_,?_,?_,?_,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with hq|hq
        · subst q
          exact ⟨hpr,ho,by simpa using (show 0 < e by omega),hm,notMem_erase _ _⟩
        obtain ⟨h1,h2,h4,h5,h6⟩ := ha q hq
        have hne : q ≠ p := by rintro rfl; contradiction
        exact ⟨h1,h2,by simpa only [if_neg hne] using h4,h5,fun h => h6 (mem_erase.mp h).2⟩
      · exact fun q hq => hs q (mem_erase.mp hq).2
      · intro hl
        rcases h3 hl with h|h
        · exact Or.inl (mem_insert_of_mem h)
        by_cases eq : 3 = p
        · exact Or.inl (mem_insert.mpr (Or.inl eq))
        exact Or.inr (mem_erase.mpr ⟨eq,h⟩)
      · rw [card_insert_of_notMem hpa,card_erase_of_mem hp]
        have := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
        omega
      · rw [(assign_prime (e:=e) g hpa).1,hu,← mul_prod_erase S (fun q => q) hp,
          mul_left_comm, Nat.mul_div_cancel_left _ hpr.pos]
        ring
      · rw [(assign_prime (e:=e) g hpa).2,hv,← mul_prod_erase S (fun q => q-1) hp,
          mul_left_comm, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hpr.one_lt)]
        ring

lemma complete_search (k : ℕ) :
    let W : Finset ℕ := {3}
    let next := fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ∀ u v m p : ℕ, (u,v,m,0,{p}) ∈
      (fun T : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) => T.biUnion next)^[2*k-1] {(1,3,1,k,∅)} →
      (∀ q ∈ W, q ≤ m) → v < u → ∀ j : ℕ, 3 ≤ j → Odd j → (u-v)*p^j = u →
      ∃ (A : Finset ℕ) (g : ℕ → ℕ), A.card = k ∧ 3 ∈ A ∧
        (∀ q ∈ A, q.Prime ∧ Odd q ∧ 0 < g q) ∧
        (∏ q ∈ A, ∑ i ∈ range (2*g q+1), q^i) = 3 * (∏ q ∈ A, q^(2*g q)) := by
  intro W next u v m p h hw hl j hj ho eq
  obtain ⟨A,g,ha,hs,h3,hk,hu,hv⟩ := reflect_states k (2*k-1) u v m 0 {p} h
  have hp := (hs p (mem_singleton_self _)).1
  have hn : p ∉ A := fun h => (ha p h).2.2.2.2 (mem_singleton_self _)
  obtain ⟨e,rfl⟩ := ho
  refine ⟨insert p A,fun q => if q = p then e else g q,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hn]
    simpa using hk
  · rcases h3 (hw 3 (mem_singleton_self _)) with h|h
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))
  · intro q hq
    rcases mem_insert.mp hq with hq|hq
    · subst q
      exact ⟨hp,(hs p (mem_singleton_self _)).2.1,by simp;omega⟩
    obtain ⟨h1,h2,h4,_⟩ := ha q hq
    have hne : q ≠ p := by rintro rfl; contradiction
    exact ⟨h1,h2,by simpa only [if_neg hne] using h4⟩
  · rw [(assign_prime (e:=e) g hn).1,(assign_prime (e:=e) g hn).2,← mul_assoc 3]
    rw [prod_singleton] at hu hv
    rw [hu,hv] at hl eq
    exact last_power hp.one_lt hl eq

lemma elimination (one : H1) (many : H2)
    (B : Finset ℕ) (a : ℕ → ℕ) (h3 : 3 ∈ B)
    (hp : ∀ p ∈ B, p.Prime ∧ Odd p ∧ 1 < a p ∧ Odd (a p) ∧ (p ≠ 3 → ¬ 3 ∣ a p)) :
  let t := a 3
  let D := ∏ p ∈ B, ∑ i ∈ range (a p), p^i
  let E := D.primeFactors.filter fun q => q % 3 = 2
  let J := B ∪ E
  let r := fun p => if p%3 = 2 then D.factorization p+1 else a p
  10 ≤ J.card+t → (J.card+t ≤ 15 → 5 ∈ E) →
  (∀ p ∈ J, 1 < r p ∧ Odd (r p)) →
  (∀ p ∈ E, r p / 3^((r p).factorization 3) = if p ∈ B then a p else 1) →
  let u := ∏ p ∈ J, ∑ i ∈ range (r p), p^i
  let v := 3 * ∏ p ∈ J, p^(r p-1)
  let move := fun z : ℕ × ℕ =>
    let p := (z.1 / z.1.gcd z.2).minFac
    let x := p^(z.2.factorization p + 1)
    (z.1 * (x^2+x+1), z.2*x^2)
  let z := move^[t-1] (u,v)
  let q := (z.1 / z.1.gcd z.2).minFac
  let x := q^(z.2.factorization q + 1)
  z.1 / z.1.gcd z.2 ≠ x^2 := by
  by_cases hem : B = {3}
  · subst B
    intro t D E J r hc h5 hr hf
    obtain ⟨_,_,hl,ho,_⟩ := hp 3 h3
    have h := one t (by obtain ⟨j,hj⟩ := ho; unfold t;omega) ho
    let r' := fun p : ℕ => if p%3 = 2 then D.factorization p+1 else t
    have eq (p : ℕ) (hm : p ∈ J) : r p = r' p := by
      rcases mem_union.mp hm with h|h
      · obtain rfl := mem_singleton.mp h
        rfl
      · simp only [r,r',if_pos (mem_filter.mp h).2]
    have hrr : ∀ p ∈ J, 1 < r' p ∧ Odd (r' p) := fun p hm => eq p hm ▸ hr p hm
    have hff : ∀ p ∈ E, r' p / 3^((r' p).factorization 3) = if p ∈ ({3} : Finset ℕ) then t else 1 := by
      intro p hp
      have hn : p ∉ ({3} : Finset ℕ) := by
        have := (mem_filter.mp hp).2
        simp only [mem_singleton]
        omega
      rw [← eq p (mem_union.mpr (Or.inr hp)),hf p hp,if_neg hn,if_neg hn]
    have eqD : (∏ _p ∈ ({3} : Finset ℕ), ∑ i ∈ range t, _p^i) = D := by
      unfold D t
      rw [prod_singleton,prod_singleton]
    dsimp only at h
    rw [eqD] at h
    have hw := h hc h5 hrr hff
    have he1 : (∏ p ∈ J, ∑ i ∈ range (r p), p^i) = (∏ p ∈ J, ∑ i ∈ range (r' p), p^i) :=
      prod_congr rfl fun p hp => by rw [eq p hp]
    have he2 : (∏ p ∈ J, p^(r p-1)) = (∏ p ∈ J, p^(r' p-1)) :=
      prod_congr rfl fun p hp => by rw [eq p hp]
    rw [he1,he2]
    exact hw
  exact many B a h3 hem hp

lemma other_mod_three {p : ℕ} (hp : p % 3 ≠ 1) (e : ℕ) :
    (∑ i ∈ range (2*e+1), p^i) % 3 = 1 := by
  have hdiv : 3 ∣ p*(1+p) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod,Nat.add_mod]
    have h : p%3 = 0 ∨ p%3 = 2 := by omega
    rcases h with h|h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    have he : (∑ i ∈ range (2*(e+1)+1), p^i) =
       (∑ i ∈ range (2*e+1), p^i) + p^(2*e)*(p*(1+p)) := by
      rw [show 2*(e+1)+1=2*e+1+1+1 by omega, sum_range_succ,sum_range_succ _ (2*e+1),
        pow_succ p (2*e+1),pow_succ p (2*e)]
      ring
    rw [he,Nat.add_mod,ih, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv _)]

lemma local_three {p : ℕ} (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range (2*e+1), p^i).factorization 3 =
     if p%3 = 1 then (2*e+1).factorization 3 else 0 := by
  split
  · rename_i h
    have h1 : 3 ∣ p-1 := by omega
    have h2 : ¬ 3 ∣ p := by omega
    have h3 : 0 < ∑ i ∈ range (2*e+1), p^i := sum_pos (fun i _ => pow_pos (by omega) _)
      ⟨0,mem_range.mpr (by omega)⟩
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hv := padicValNat.pow_sub_pow (p:=3) (y:=1) (x:=p) (n:=2*e+1)
      (by decide) hp h1 h2 (by omega)
    rw [one_pow,← geom_sum_mul_of_one_le hp.le,
      padicValNat.mul h3.ne' (by omega)] at hv
    rw [Nat.factorization_def (pp:=by decide),Nat.factorization_def (pp:=by decide)]
    omega
  · rename_i h
    exact Nat.factorization_eq_zero_of_not_dvd (by
      rw [Nat.dvd_iff_mod_eq_zero,other_mod_three h e]
      decide)

lemma total_three {A : Finset ℕ} {g : ℕ → ℕ} (h3 : 3 ∈ A)
    (hp : ∀ p ∈ A, p.Prime ∧ Odd p ∧ 0 < g p)
    (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) = 3 * (∏ p ∈ A, p^(2*g p))) :
    (∑ p ∈ A, if p%3 = 1 then (2*g p+1).factorization 3 else 0) = 2*g 3+1 := by
  have hn (p : ℕ) (h : p ∈ A) : (∑ i ∈ range (2*g p+1), p^i) ≠ 0 :=
    (sum_pos (fun _ _ => pow_pos (hp p h).1.pos _) ⟨0,mem_range.mpr (by omega)⟩).ne'
  have hm (p : ℕ) (h : p ∈ A) : p^(2*g p) ≠ 0 := pow_ne_zero _ (hp p h).1.ne_zero
  have hv := congrArg (fun n : ℕ => n.factorization 3) he
  rw [Nat.factorization_prod hn,Nat.factorization_mul (by decide) (prod_ne_zero_iff.mpr hm),
    Nat.factorization_prod hm,Finsupp.add_apply,Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply,(show Nat.Prime 3 by decide).factorization_self] at hv
  have hr : (∑ p ∈ A, (p^(2*g p)).factorization 3) = 2*g 3 := by
    rw [sum_eq_single_of_mem 3 h3]
    · rw [Nat.factorization_pow,Finsupp.smul_apply,(hp 3 h3).1.factorization_self,
        smul_eq_mul,mul_one]
    · intro p h hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow hd
      exact hne (((hp p h).1.eq_one_or_self_of_dvd _ this).resolve_left (by decide)).symm
  rw [hr,add_comm 1] at hv
  exact (sum_congr rfl fun p h => (local_three (hp p h).1.one_lt (g p)).symm).trans hv

lemma compose_blocks {p a b : ℕ} (hp : 1 < p) (ha : 0 < a) :
    (∑ i ∈ range (a*b), p^i) = (∑ i ∈ range a, p^i) * (∑ i ∈ range b, (p^a)^i) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp)
  rw [geom_sum_mul_of_one_le hp.le, mul_right_comm,
    geom_sum_mul_of_one_le hp.le, mul_comm (p^a-1),
    geom_sum_mul_of_one_le (Nat.one_lt_pow ha.ne' hp).le, pow_mul]

lemma triple_blocks {x : ℕ} (hx : 1 < x) (k : ℕ) :
    (∑ i ∈ range (3^(k+1)), x^i) =
      (x^2+x+1) * ∑ i ∈ range (3^k), (x^3)^i := by
  rw [pow_succ',compose_blocks hx (by decide : 0 < 3)]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one]
  ring

lemma triple_powers (x k : ℕ) :
    x^(3^(k+1)-1) = x^2*(x^3)^(3^k-1) := by
  rw [← pow_mul, ← pow_add,pow_succ']
  congr 1
  have : 0 < 3^k := by positivity
  omega

lemma power_update {v p q : ℕ} (hv : 0 < v) (hp : p.Prime) (hq : q.Prime) :
    let X := p^(v.factorization p+1)
    q^((v*X^2).factorization q+1) =
      if q = p then X^3 else q^(v.factorization q+1) := by
  intro X
  have hx : 0 < X := pow_pos hp.pos _
  rw [Nat.factorization_mul hv.ne' (by positivity),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : q = p
  · subst q
    rw [if_pos rfl]
    unfold X
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,← pow_mul]
    congr 1
    omega
  · have hnd : ¬ q ∣ X :=
      fun hq' => h (((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hq')).symm)
    rw [if_neg h,Nat.factorization_eq_zero_of_not_dvd hnd,mul_zero,add_zero]

lemma final_ratio {u v x : ℕ} (hu : 0 < u)
    (he : u * (x^2+x+1) = v * x^2) : u/(u.gcd v) = x^2 := by
  have hcop : Nat.Coprime (x^2) (x^2+x+1) := by
    apply Nat.Coprime.pow_left
    have hh : x^2+x+1 = 1 + x*(x+1) := by ring
    rw [hh,mul_comm x (x+1),Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right x
  have h := Nat.gcd_pos_of_pos_left v hu
  have hd : u/(u.gcd v) * (x^2+x+1) = v/(u.gcd v)*x^2 := by
    apply Nat.eq_of_mul_eq_mul_left h
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),he]
  apply Nat.dvd_antisymm
  · exact (Nat.coprime_div_gcd_div_gcd h).dvd_of_dvd_mul_left (hd ▸ dvd_mul_right _ _)
  · exact hcop.dvd_of_dvd_mul_right (hd.symm ▸ dvd_mul_left _ _)

lemma some_factor {A : Finset ℕ} {F : ℕ → ℕ} {q : ℕ} (hq : q.Prime)
    (hd : q ∣ A.prod F) : ∃ p ∈ A, q ∣ F p := by
  induction A using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hq.not_dvd_one hd).elim
  | @insert p A hn ih =>
    rw [prod_insert hn] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact ⟨p,mem_insert_self _ _,h⟩
    obtain ⟨r,hr,hq⟩ := ih h
    exact ⟨r,mem_insert_of_mem hr,hq⟩

lemma strict_cost {A : Finset ℕ} (X L : ℕ → ℕ) (hx : ∀ p ∈ A, 0 < X p)
    (hl : ∀ p ∈ A, 0 < L p) (h : ∃ p ∈ A, 1 < L p) :
    (∏ p ∈ A, (X p)^(L p-1)) < (∏ p ∈ A, ∑ i ∈ range (L p), (X p)^i) := by
  obtain ⟨p,hp,hg⟩ := h
  rw [← prod_erase_mul _ _ hp,← prod_erase_mul _ (fun q => ∑ i ∈ range (L q), (X q)^i) hp]
  have he (q : ℕ) (hq : q ∈ A) :
      (∑ i ∈ range (L q), (X q)^i) =
        (∑ i ∈ range (L q-1), (X q)^i) + (X q)^(L q-1) := by
    exact (congrArg (fun n => ∑ i ∈ range n, (X q)^i)
      (Nat.sub_add_cancel (hl q hq)).symm).trans (sum_range_succ _ _)
  have hh : (X p)^(L p-1) < ∑ i ∈ range (L p), (X p)^i := by
    rw [he p hp]
    exact lt_add_of_pos_left _ (sum_pos (fun _ _ => pow_pos (hx p hp) _)
      ⟨0,mem_range.mpr (by omega)⟩)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh
    (prod_pos (s:=A.erase p) (f:=fun q => (X q)^(L q-1))
      (fun q hq => pow_pos (hx q (mem_erase.mp hq).2) _)))
  apply Nat.mul_le_mul_right
  apply prod_le_prod'
  intro q hq
  rw [he q (mem_erase.mp hq).2]
  exact Nat.le_add_left _ _

lemma height_val {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p)
    (r : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    (3 * ∏ q ∈ A, q^(r q-1)).factorization p =
      (if p = 3 then 1 else 0) + if p ∈ A then r p-1 else 0 := by
  have hm (q : ℕ) (h : q ∈ A) : q^(r q-1) ≠ 0 := pow_ne_zero _ (ha q h).1.ne_zero
  have h3 : (3:ℕ).factorization p = if p = 3 then 1 else 0 := by
    split
    · next he => subst p; exact hp.factorization_self
    · next he => exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
        he (((show Nat.Prime 3 by decide).dvd_iff_eq hp.ne_one).mp h).symm)
  rw [Nat.factorization_mul (by decide) (prod_ne_zero_iff.mpr hm),Finsupp.add_apply,h3,
    Nat.factorization_prod hm,Finsupp.finsetSum_apply]
  congr 1
  have hz (q : ℕ) (h : q ∈ A) (hne : q ≠ p) : (q^(r q-1)).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hne (((ha q h).1.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd))
  split
  · next h =>
    rw [sum_eq_single_of_mem p h hz,Nat.factorization_pow,Finsupp.smul_apply,
      hp.factorization_self,smul_eq_mul,mul_one]
  · next h => exact sum_eq_zero fun q hq => hz q hq (by rintro rfl;contradiction)

lemma projected_equation {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p)
    {g : ℕ → ℕ} (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) =
      3 * (∏ p ∈ A, p^(2*g p)))
    (r d : ℕ → ℕ) (h3 : d 3 = 0) (hr : ∀ p ∈ A, 0 < r p)
    (hd : ∀ p ∈ A, r p * 3^d p = 2*g p+1) :
    let u := ∏ p ∈ A, ∑ i ∈ range (r p), p^i
    let v := 3 * ∏ p ∈ A, p^(r p-1)
    u * (∏ p ∈ A, ∑ i ∈ range (3^d p), (p^(v.factorization p+1))^i) =
      v * (∏ p ∈ A, (p^(v.factorization p+1))^(3^d p-1)) := by
  intro u v
  have ht (p : ℕ) (hp : p ∈ A) (hne : p ≠ 3) : v.factorization p+1 = r p := by
    unfold v
    rw [height_val ha r (ha p hp).1,if_neg hne,if_pos hp,zero_add,Nat.sub_add_cancel (hr p hp)]
  have hleft (p : ℕ) (hp : p ∈ A) :
      (∑ i ∈ range (r p), p^i) * (∑ i ∈ range (3^d p), (p^(v.factorization p+1))^i) =
        ∑ i ∈ range (2*g p+1), p^i := by
    rw [← hd p hp]
    by_cases hn : p = 3
    · subst p; simp [h3]
    rw [ht p hp hn, compose_blocks (ha p hp).1.one_lt (hr p hp)]
  have hright (p : ℕ) (hp : p ∈ A) :
      p^(r p-1)*(p^(v.factorization p+1))^(3^d p-1) = p^(2*g p) := by
    rw [← pow_mul,← pow_add]
    congr 1
    have eq := hd p hp
    have hs := hr p hp
    by_cases hn : p = 3
    · subst p
      simp only [h3,pow_zero,mul_one,Nat.sub_self,mul_zero,add_zero] at eq ⊢
      omega
    rw [ht p hp hn,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (r p) (show 1 ≤ 3^d p by exact Nat.one_le_pow _ _ (by decide))
    omega
  change (∏ p ∈ A, ∑ i ∈ range (r p), p^i) * _ = (3 * ∏ p ∈ A, p^(r p-1)) * _
  rw [← prod_mul_distrib, mul_assoc 3,← prod_mul_distrib,
    prod_congr rfl hleft,prod_congr rfl hright,he]

lemma projected_size (odd_prod : ∀ (f : ℕ → ℕ) (T : Finset ℕ), (∀ p ∈ T, Odd (f p)) → Odd (∏ p ∈ T, f p))
    {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p)
    (r : ℕ → ℕ) (hr : ∀ p ∈ A, Odd (r p)) (h3 : 3 ∈ A) (hl : 1 < r 3) :
    let u := ∏ p ∈ A, ∑ i ∈ range (r p), p^i
    let v := 3 * ∏ p ∈ A, p^(r p-1)
    Odd v ∧ v < 3*u := by
  intro u v
  constructor
  · have h : Odd (∏ p ∈ A, p^(r p-1)) := by
      apply odd_prod
      exact fun p hp => (ha p hp).2.pow
    exact (by decide : Odd (3:ℕ)).mul h
  exact Nat.mul_lt_mul_of_pos_left
    (strict_cost (fun p => p) r (fun p h => (ha p h).1.pos)
      (fun p h => by obtain ⟨a,ha⟩ := hr p h;omega) ⟨3,h3,hl⟩) (by decide)

lemma index_dvd {p q d : ℕ} (hq : q.Prime) (h : orderOf (p : ZMod q) = d) (hd : 0 < d) :
    d ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (p : ZMod q) ≠ 0 := by
    have e := pow_orderOf_eq_one (p : ZMod q)
    rw [h] at e
    intro eq
    rw [eq,zero_pow hd.ne'] at e
    exact zero_ne_one e
  rw [← h]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

lemma inert_prime {q x : ℕ} (hq : q.Prime) (hr : q % 3 = 2) :
    ¬ q ∣ x^2+x+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro hd
  have he := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at he
  have hpow : (x : ZMod q)^3 = 1 := by
    linear_combination ((x:ZMod q)-1) * he
  have hor := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)
  rcases hor with h|h
  · rw [orderOf_eq_one_iff.mp h] at he
    have h3 : ((3:ℕ) : ZMod q) = 0 := by norm_num at he ⊢; exact he
    have := ((show Nat.Prime 3 by decide).dvd_iff_eq hq.ne_one).mp
      ((ZMod.natCast_eq_zero_iff _ q).mp h3)
    omega
  have := index_dvd hq h (by decide)
  omega

lemma inert_block {q x : ℕ} (hq : q.Prime) (hr : q % 3 = 2)
    (hx : 1 < x) (n : ℕ) :
    ¬ q ∣ ∑ i ∈ range (3^n), x^i := by
  induction n generalizing x with
  | zero => simpa using hq.not_dvd_one
  | succ n ih =>
    rw [triple_blocks hx]
    intro he
    exact (hq.dvd_mul.mp he).elim (inert_prime hq hr)
      (ih (Nat.one_lt_pow (by decide) hx))

lemma frozen_valuation {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p)
    {g : ℕ → ℕ} (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) =
      3 * (∏ p ∈ A, p^(2*g p)))
    (a b : ℕ → ℕ) (hp : ∀ p ∈ A, 0 < a p)
    (hd : ∀ p ∈ A, a p * 3^b p = 2*g p+1)
    {q : ℕ} (hq : q.Prime) (hr : q % 3 = 2) :
    (∏ p ∈ A, ∑ i ∈ range (a p), p^i).factorization q =
      if q ∈ A then 2*g q else 0 := by
  let D := fun p => ∑ i ∈ range (a p), p^i
  let E := fun p => ∑ i ∈ range (3^b p), (p^a p)^i
  have hg : A.prod D * A.prod E = 3 * (∏ p ∈ A, p^(2*g p)) := by
    rw [← he,← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    rw [← hd p h,compose_blocks (ha p h).1.one_lt (hp p h)]
  have hnd : ¬ q ∣ A.prod E := by
    intro h
    obtain ⟨p,hp',h⟩ := some_factor hq h
    exact inert_block hq hr (Nat.one_lt_pow (hp p hp').ne' (ha p hp').1.one_lt) (b p) h
  have hm : 0 < A.prod D * A.prod E := by
    rw [hg]
    exact Nat.mul_pos (by decide) (prod_pos fun p h => pow_pos (ha p h).1.pos _)
  have hD := Nat.pos_of_mul_pos_right hm
  have hE := Nat.pos_of_mul_pos_left hm
  have h := height_val ha (fun p => 2*g p+1) hq
  simp only [Nat.add_sub_cancel,if_neg (show q ≠ 3 by omega),zero_add] at h
  rw [← hg,Nat.factorization_mul hD.ne' hE.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd,add_zero] at h
  exact h

lemma seed_support {A : Finset ℕ} {g : ℕ → ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p ∧ 0 < g p)
    (h3 : 3 ∈ A)
    (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) = 3 * (∏ p ∈ A, p^(2*g p)))
    (a b : ℕ → ℕ) (ha3 : a 3 = 2*g 3+1) (hp : ∀ p ∈ A, 0 < a p)
    (hd : ∀ p ∈ A, a p * 3^b p = 2*g p+1) :
    let B := A.filter fun p => 1 < a p
    let D := ∏ p ∈ B, ∑ i ∈ range (a p), p^i
    let E := D.primeFactors.filter fun q => q % 3 = 2
    let J := B ∪ E
    let r := fun p => if p%3 = 2 then D.factorization p+1 else a p
    let d := fun p => if p%3 = 1 then b p else 0
    3 ∈ B ∧ J ⊆ A ∧
    (∀ p ∈ A, p%3 = 2 → p ∈ E ∧ r p = 2*g p+1) ∧
    (∀ p ∈ A, Odd (r p) ∧ r p * 3^d p = 2*g p+1) ∧
    (∀ p ∈ A, p ∉ J → r p = 1 ∧ 0 < d p) ∧
    (∀ p ∈ J, 1 < r p) := by
  intro B D E J r d
  have ha' (p : ℕ) (h : p ∈ A) : p.Prime ∧ Odd p := ⟨(ha p h).1,(ha p h).2.1⟩
  have hb : B ⊆ A := filter_subset _ _
  have hd0 : D = ∏ p ∈ A, ∑ i ∈ range (a p), p^i := by
    apply prod_subset hb
    intro p h hn
    have hh : ¬ 1 < a p := fun h1 => hn (mem_filter.mpr ⟨h,h1⟩)
    have h1 := hp p h
    simp [show a p = 1 by omega]
  have dpos : D ≠ 0 := by
    rw [hd0]
    exact (prod_pos fun p h => sum_pos (fun _ _ => pow_pos (ha p h).1.pos _)
      ⟨0,mem_range.mpr (hp p h)⟩).ne'
  have e (q : ℕ) (hq : q.Prime) (hr : q%3 = 2) :
      D.factorization q = if q ∈ A then 2*g q else 0 := by
    rw [hd0]
    exact frozen_valuation ha' he a b hp hd hq hr
  have live (q : ℕ) (hq : q.Prime) :
      q ∈ D.primeFactors ↔ 1 ≤ D.factorization q := by
    rw [← hq.pow_dvd_iff_le_factorization dpos,pow_one,Nat.mem_primeFactors]
    exact ⟨fun h => h.2.1,fun h => ⟨hq,h,dpos⟩⟩
  have sub : J ⊆ A := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact hb h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    have hpr := (Nat.mem_primeFactors.mp h1).1
    have hq := (live p hpr).mp h1
    by_contra hn
    rw [e p hpr h2,if_neg hn] at hq
    omega
  have hrest (p : ℕ) (h : p ∈ A) (hc : p%3 = 2) : p ∈ E ∧ r p = 2*g p+1 := by
    have hpr := (ha p h).1
    have eq := e p hpr hc
    rw [if_pos h] at eq
    have hp := (ha p h).2.2
    exact ⟨mem_filter.mpr ⟨(live p hpr).mpr (by omega),hc⟩,by simp only [r,if_pos hc,eq]⟩
  have hr (p : ℕ) (h : p ∈ A) : Odd (r p) ∧ r p * 3^d p = 2*g p+1 := by
    have eq : r p * 3^d p = 2*g p+1 := by
      by_cases hc : p%3 = 2
      · simp only [(hrest p h hc).2,d,if_neg (show p%3 ≠ 1 by omega),pow_zero,mul_one]
      by_cases hl : p%3 = 1
      · simpa only [r,d,if_neg hc,if_pos hl] using hd p h
      have hdiv : 3 ∣ p := by omega
      have heq := ((ha p h).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdiv
      subst p
      simp [r,d,ha3]
    exact ⟨(show Odd (2*g p+1) from ⟨g p,rfl⟩).of_dvd_nat ⟨_,eq.symm⟩,eq⟩
  refine ⟨mem_filter.mpr ⟨h3,by have := (ha 3 h3).2.2;omega⟩,sub,hrest,hr,?_,?_⟩
  · intro p h hn
    have hl : ¬ 1 < a p := fun ht => hn (mem_union.mpr (.inl (mem_filter.mpr ⟨h,ht⟩)))
    have hc : p%3 ≠ 2 := fun ht => hn (mem_union.mpr (.inr (hrest p h ht).1))
    have hs : r p = 1 := by
      rw [show r p = a p from if_neg hc]
      have := hp p h
      omega
    refine ⟨hs,Nat.pos_of_ne_zero fun h0 => ?_⟩
    have := (hr p h).2
    rw [hs,h0,pow_zero,mul_one] at this
    have := (ha p h).2.2
    omega
  · intro p h
    by_cases hc : p%3 = 2
    · rw [(hrest p (sub h) hc).2]
      have := (ha p (sub h)).2.2
      omega
    have hp := (mem_union.mp h).resolve_right fun h => hc (mem_filter.mp h).2
    simpa only [r,if_neg hc] using (mem_filter.mp hp).2

lemma next_index {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p)
    {u v : ℕ} (ho : Odd v) (hu : v < 3*u)
    (d : ℕ → ℕ) (hd : 0 < ∑ p ∈ A, d p)
    (he : u * (∏ p ∈ A, ∑ i ∈ range (3^d p), (p^(v.factorization p+1))^i) =
          v * (∏ p ∈ A, (p^(v.factorization p+1))^(3^d p-1))) :
    let q := (u/u.gcd v).minFac
    q ∈ A ∧ 0 < d q := by
  intro q
  let X := fun p : ℕ => p^(v.factorization p+1)
  let H := fun p => X p ^ (3^d p-1)
  let G := fun p => ∑ i ∈ range (3^d p), X p^i
  have hu0 : 0 < u := by omega
  have hcost : A.prod H < A.prod G := by
    refine strict_cost X (fun p => 3^d p) (fun p h => pow_pos (ha p h).1.pos _)
      (fun _ _ => by positivity) ?_
    have hz : ∃ p ∈ A, d p ≠ 0 := by
      by_contra! h0
      exact hd.ne' (sum_eq_zero h0)
    obtain ⟨p,hp,hdp⟩ := hz
    exact ⟨p,hp,Nat.one_lt_pow hdp (by decide)⟩
  change u*A.prod G = v*A.prod H at he
  have hlt : u < v := lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left hcost hu0).trans_eq he) (Nat.zero_le _)
  have hr : u/u.gcd v ≠ 1 := by
    intro h1
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
    rw [h1,one_mul] at h
    have hv := Nat.gcd_dvd_right u v
    rw [h] at hv
    obtain ⟨k,hk⟩ := hv
    have hk1 : 1 < k := lt_of_mul_lt_mul_left (by simpa [hk] using hlt : u*1 < u*k) (by omega)
    have hk3 : k < 3 := lt_of_mul_lt_mul_left (by rw [← hk,mul_comm u 3];exact hu) (by omega)
    rw [show k = 2 by omega] at hk
    obtain ⟨a,ha⟩ := ho
    omega
  have hq : q.Prime := Nat.minFac_prime hr
  have hg := Nat.gcd_pos_of_pos_left v hu0
  have hdiv : u/u.gcd v ∣ A.prod H := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), ← he]
    exact dvd_mul_right _ _
  obtain ⟨p,hp,hp'⟩ := some_factor hq ((Nat.minFac_dvd _).trans hdiv)
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hp')
  rw [(ha p hp).1.dvd_iff_eq hq.ne_one] at hqp
  rw [← hqp]
  refine ⟨hp,Nat.pos_of_ne_zero fun h => hq.not_dvd_one ?_⟩
  simpa [H,h] using hp'

lemma consume {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p)
    {v p : ℕ} (hv : 0 < v) (hp : p ∈ A)
    (d : ℕ → ℕ) (hd : 0 < d p)
    (F : ℕ → ℕ → ℕ) (L : ℕ → ℕ)
    (hf : ∀ x k : ℕ, 1 < x → F x (k+1) = L x * F (x^3) k) :
    let X := p^(v.factorization p+1)
    let f := fun q => if q = p then d p-1 else d q
    (∏ q ∈ A, F (q^(v.factorization q+1)) (d q)) =
      L X * ∏ q ∈ A, F (q^((v*X^2).factorization q+1)) (f q) := by
  intro X f
  let G := fun q : ℕ => F (q^(v.factorization q+1)) (d q)
  let H := fun q : ℕ => F (q^((v*X^2).factorization q+1)) (f q)
  have he : (A.erase p).prod G = (A.erase p).prod H := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hh := power_update hv (ha p hp).1 (ha q hq).1
    dsimp only at hh
    rw [if_neg hne] at hh
    unfold G H f X
    rw [hh,if_neg hne]
  have hx : G p = L X * H p := by
    have hh := power_update hv (ha p hp).1 (ha p hp).1
    dsimp only at hh
    rw [if_pos rfl] at hh
    have hx : 1 < X := Nat.one_lt_pow (by omega) (ha p hp).1.one_lt
    have hw := hf X (d p-1) hx
    rw [Nat.sub_add_cancel hd] at hw
    unfold G H f X
    rw [hh,if_pos rfl]
    exact hw
  change A.prod G = L X * A.prod H
  rw [← mul_prod_erase A G hp,← mul_prod_erase A H hp,he,hx,mul_assoc]

lemma decrement {A : Finset ℕ} {p : ℕ} (hp : p ∈ A)
    (d : ℕ → ℕ) (hd : 0 < d p) :
    let f := fun q => if q = p then d p-1 else d q
    (∑ q ∈ A, f q) + 1 = ∑ q ∈ A, d q := by
  intro f
  have he : (A.erase p).sum f = (A.erase p).sum d :=
    sum_congr rfl fun q hq => if_neg (mem_erase.mp hq).1
  rw [← sum_erase_add A f hp,← sum_erase_add A d hp,he,add_assoc]
  unfold f
  rw [if_pos rfl,Nat.sub_add_cancel hd]

lemma greedy_end {A : Finset ℕ} (ha : ∀ p ∈ A, p.Prime ∧ Odd p) (n : ℕ) :
  let move := fun z : ℕ × ℕ =>
    let p := (z.1 / z.1.gcd z.2).minFac
    let x := p^(z.2.factorization p + 1)
    (z.1 * (x^2+x+1), z.2*x^2)
  ∀ (u v : ℕ) (d : ℕ → ℕ), Odd v → v < 3*u → (∑ p ∈ A, d p) = n+1 →
    u * (∏ p ∈ A, ∑ i ∈ range (3^d p), (p^(v.factorization p+1))^i) =
      v * (∏ p ∈ A, (p^(v.factorization p+1))^(3^d p-1)) →
    let z := move^[n] (u,v)
    let q := (z.1 / z.1.gcd z.2).minFac
    let x := q^(z.2.factorization q + 1)
    z.1 / z.1.gcd z.2 = x^2 := by
  intro move
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v d ho hr hn he
    let q := (u/u.gcd v).minFac
    obtain ⟨hq,hd⟩ := next_index ha ho hr d (by omega) he
    have hv : 0 < v := by obtain ⟨i,h⟩ := ho;omega
    let x := q^(v.factorization q+1)
    let f := fun p => if p = q then d q-1 else d p
    have hf : ∑ p ∈ A, f p = n := by
      have := decrement hq d hd
      change (∑ p ∈ A, f p)+1 = _ at this
      omega
    have hl := consume ha hv hq d hd (fun y j => ∑ i ∈ range (3^j), y^i)
      (fun y => y^2+y+1) (fun y j h => triple_blocks h j)
    have hh := consume ha hv hq d hd (fun y j => y^(3^j-1))
      (fun y => y^2) (fun y j _ => triple_powers y j)
    dsimp only at hl hh
    rw [hl,hh,← mul_assoc,← mul_assoc v] at he
    change u*(x^2+x+1) * (∏ p ∈ A, ∑ i ∈ range (3^f p), (p^((v*x^2).factorization p+1))^i) =
      v*x^2 * (∏ p ∈ A, (p^((v*x^2).factorization p+1))^(3^f p-1)) at he
    cases n with
    | zero =>
      have hz := (sum_eq_zero_iff_of_nonneg (fun p _ => Nat.zero_le (f p))).mp hf
      have h1 : (∏ p ∈ A, ∑ i ∈ range (3^f p), (p^((v*x^2).factorization p+1))^i) = 1 :=
        prod_eq_one fun p hp => by rw [hz p hp];simp
      have h2 : (∏ p ∈ A, (p^((v*x^2).factorization p+1))^(3^f p-1)) = 1 :=
        prod_eq_one fun p hp => by rw [hz p hp];simp
      rw [h1,h2,mul_one,mul_one] at he
      exact final_ratio (x:=x) (v:=v) (u:=u) (by omega) he
    | succ m =>
      rw [Function.iterate_succ_apply]
      have odd : Odd x := (ha q hq).2.pow
      have hlt : v*x^2 < 3*(u*(x^2+x+1)) := by
        have hx : 0 < x := pow_pos (ha q hq).1.pos _
        rw [← mul_assoc]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr (pow_pos hx 2))
          (Nat.mul_le_mul_left _ (by omega))
      exact ih m (by omega) _ _ f (ho.mul (odd.pow)) hlt hf he

set_option maxHeartbeats 1600000 in
lemma compression (one : H1) (many : H2)
    (odd_prod : ∀ (f : ℕ → ℕ) (T : Finset ℕ), (∀ p ∈ T, Odd (f p)) → Odd (∏ p ∈ T, f p))
    {A : Finset ℕ} {g : ℕ → ℕ} (h3 : 3 ∈ A)
    (ha : ∀ p ∈ A, p.Prime ∧ Odd p ∧ 0 < g p)
    (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) = 3 * (∏ p ∈ A, p^(2*g p)))
    (hc : 10 ≤ A.card) (h5 : A.card ≤ 15 → 5 ∈ A) : False := by
  let s := fun p => 2*g p+1
  let b := fun p => if p = 3 then 0 else (s p).factorization 3
  let a := fun p => s p / 3^b p
  have ha3 : a 3 = 2*g 3+1 := by simp [a,b,s]
  have hp (p : ℕ) (_ : p ∈ A) : 0 < a p := by
    by_cases h : p = 3
    · subst p;omega
    simpa only [a,b,if_neg h] using Nat.ordCompl_pos 3 (show s p ≠ 0 by unfold s;omega)
  have hd (p : ℕ) (_ : p ∈ A) : a p * 3^b p = 2*g p+1 := by
    by_cases h : p = 3
    · subst p;simp [a,b,s]
    rw [mul_comm]
    simpa only [a,b,if_neg h,s] using Nat.ordProj_mul_ordCompl_eq_self (s p) 3
  let B := A.filter fun p => 1 < a p
  let t := a 3
  let D := ∏ p ∈ B, ∑ i ∈ range (a p), p^i
  let E := D.primeFactors.filter fun q => q % 3 = 2
  let J := B ∪ E
  let r := fun p => if p%3 = 2 then D.factorization p+1 else a p
  let d := fun p => if p%3 = 1 then b p else 0
  obtain ⟨hB,hJ,hE,hR,hN,hL⟩ := seed_support ha h3 he a b ha3 hp hd
  have hpB (p : ℕ) (h : p ∈ B) :
      p.Prime ∧ Odd p ∧ 1 < a p ∧ Odd (a p) ∧ (p ≠ 3 → ¬ 3 ∣ a p) := by
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    have ho : Odd (2*g p+1) := ⟨g p,rfl⟩
    refine ⟨(ha p hm).1,(ha p hm).2.1,hl,ho.of_dvd_nat ⟨_,(hd p hm).symm⟩,?_⟩
    intro hn
    simpa only [a,b,if_neg hn] using
      Nat.not_dvd_ordCompl (show Nat.Prime 3 by decide) (show s p ≠ 0 by unfold s;omega)
  have hf (p : ℕ) (h : p ∈ E) :
      r p / 3^((r p).factorization 3) = if p ∈ B then a p else 1 := by
    have hq : p ∈ A := hJ (mem_union.mpr (Or.inr h))
    have he2 := (mem_filter.mp h).2
    have hne : p ≠ 3 := by omega
    have eq : r p / 3^((r p).factorization 3) = a p := by
      have hh : r p = 2*g p+1 := (hE p hq he2).2
      rw [hh]
      simp only [a,b,s,if_neg hne]
    rw [eq]
    split
    · rfl
    · next hn =>
      have hl : ¬ 1 < a p := fun hl => hn (mem_filter.mpr ⟨hq,hl⟩)
      have := hp p hq
      omega
  have count : ∑ p ∈ A, d p = t := by
    unfold t
    rw [ha3,← total_three h3 ha he]
    apply sum_congr rfl
    intro p _
    by_cases h : p = 3
    · subst p;simp [d]
    simp only [s,d,b,if_neg h]
  have bound : A.card ≤ J.card+t := by
    have hle : (A \ J).card ≤ t := by
      calc
        _ = ∑ _p ∈ A \ J, 1 := by simp
        _ ≤ ∑ p ∈ A \ J, d p := sum_le_sum fun p h =>
          (hN p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2).2
        _ ≤ ∑ p ∈ A, d p := sum_le_sum_of_subset sdiff_subset
        _ = _ := count
    have hcnt := card_sdiff_add_card_eq_card hJ
    change (A \ J).card + J.card = A.card at hcnt
    omega
  have hm : J.card+t ≤ 15 → 5 ∈ E := fun h => (hE 5 (h5 (by omega)) (by decide)).1
  have hj (p : ℕ) (h : p ∈ J) : 1 < r p ∧ Odd (r p) :=
    ⟨hL p h,(hR p (hJ h)).1⟩
  have outcome := elimination one many B a hB hpB (hc.trans bound) hm hj hf
  have haa (p : ℕ) (h : p ∈ A) : p.Prime ∧ Odd p := ⟨(ha p h).1,(ha p h).2.1⟩
  have hr (p : ℕ) (h : p ∈ A) : Odd (r p) := (hR p h).1
  have hp0 (p : ℕ) (h : p ∈ A) : 0 < r p := by obtain ⟨w,hw⟩ := hr p h;omega
  have hh3 : 1 < r 3 := hL 3 (mem_union.mpr (Or.inl hB))
  obtain ⟨hov,hlv⟩ := projected_size odd_prod haa r hr h3 hh3
  have h0 := projected_equation haa he r d (by simp [d]) hp0 (fun p h => (hR p h).2)
  have eq1 : (∏ p ∈ A, ∑ i ∈ range (r p), p^i) = (∏ p ∈ J, ∑ i ∈ range (r p), p^i) := by
    exact (prod_subset hJ fun p h hn => by have hh : r p = 1 := (hN p h hn).1; simp [hh]).symm
  have eq2 : (∏ p ∈ A, p^(r p-1)) = (∏ p ∈ J, p^(r p-1)) := by
    exact (prod_subset hJ fun p h hn => by have hh : r p = 1 := (hN p h hn).1; simp [hh]).symm
  have hh := greedy_end haa (t-1) _ _ d hov hlv (by have ht : t = 2*g 3+1 := ha3;omega) h0
  rw [eq1,eq2] at hh
  exact outcome hh

lemma less_ratio {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) :
    (y:ℚ)/↑(y-1) ≤ (x:ℚ)/↑(x-1) := by
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < y-1 by omega))
     (by exact_mod_cast (show 0 < x-1 by omega))]
  exact_mod_cast (show y*(x-1) ≤ x*(y-1) by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,mul_comm y];omega)

lemma compare_prices (A B : Finset ℕ) (t : ℕ) (ht : 1 < t)
    (hb : ∀ p ∈ B, 1 < p ∧ p ≤ t) (hc : A.card ≤ B.card)
    (ha : ∀ p ∈ A, p < t → p ∈ B) :
    (∏ p ∈ A, (p:ℚ)/↑(p-1)) ≤ ∏ p ∈ B, (p:ℚ)/↑(p-1) := by
  let I := A ∩ B
  let f := fun p : ℕ => (p:ℚ)/↑(p-1)
  have ia : I ⊆ A := inter_subset_left
  have ib : I ⊆ B := inter_subset_right
  have hpos (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have ht1 : 1 ≤ f t := by
    unfold f
    rw [one_le_div (by exact_mod_cast (show 0 < t-1 by omega))]
    exact_mod_cast Nat.sub_le t 1
  change A.prod f ≤ B.prod f
  rw [← prod_sdiff ia, ← prod_sdiff ib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p _ => hpos p)
  calc
    _ ≤ ∏ _p ∈ A \ I, f t := prod_le_prod (fun p _ => hpos p) (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      apply less_ratio ht
      exact le_of_not_gt fun hlt => h' (mem_inter.mpr ⟨h,ha p h hlt⟩))
    _ ≤ ∏ _p ∈ B \ I, f t := by
      rw [prod_const,prod_const,card_sdiff_of_subset ia,card_sdiff_of_subset ib]
      exact pow_le_pow_right₀ ht1 (by omega)
    _ ≤ _ := prod_le_prod (fun _ _ => hpos t) (by
      intro p hp
      obtain ⟨h1,h2⟩ := hb p (mem_sdiff.mp hp).1
      exact less_ratio h1 h2)

lemma abundance_floor {A : Finset ℕ} {g : ℕ → ℕ}
    (hp : ∀ p ∈ A, p.Prime ∧ Odd p ∧ 0 < g p)
    (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) = 3 * (∏ p ∈ A, p^(2*g p))) :
    3 ≤ ∏ p ∈ A, (p:ℚ)/↑(p-1) := by
  let L := fun p => p^(2*g p)
  let G := fun p => ∑ i ∈ range (2*g p+1), p^i
  have hlo : 0 < A.prod L := prod_pos fun p h => pow_pos (hp p h).1.pos _
  have hstep : (∏ p ∈ A, G p*(p-1)) ≤ ∏ p ∈ A, L p*p := by
    apply prod_le_prod' 
    intro p h
    unfold G L
    rw [geom_sum_mul_of_one_le (hp p h).1.one_lt.le,pow_succ]
    exact Nat.sub_le _ _
  rw [prod_mul_distrib, prod_mul_distrib] at hstep
  change A.prod G = 3 * A.prod L at he
  rw [he,mul_comm 3,mul_assoc] at hstep
  have hn := le_of_mul_le_mul_left hstep hlo
  rw [prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod]
  have hd : 0 < ∏ p ∈ A, (p-1) := prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast hn
lemma skip_five (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ Odd p)
    (hc : A.card ≤ 15) (hno : 5 ∉ A) :
    (∏ p ∈ A, (p:ℚ)/↑(p-1)) ≤ ∏ p ∈ ({3,7,11,13,17,19,23,29,31,37,41,43,47,53,59} : Finset ℕ), (p:ℚ)/↑(p-1) := by
  refine compare_prices _ _ 59 (by decide) (by decide +kernel) ?_ ?_
  · exact hc.trans (by decide +kernel)
  · have aux : ∀ p : Fin 59, p.val.Prime → Odd p.val → p.val ≠ 5 → p.val ∈
        ({3,7,11,13,17,19,23,29,31,37,41,43,47,53,59} : Finset ℕ) := by decide +kernel
    intro p h hlt
    exact aux ⟨p,hlt⟩ (hp p h).1 (hp p h).2 (by change p ≠ 5;rintro rfl;contradiction)

lemma skip_seven (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ Odd p)
    (hc : A.card ≤ 11) (hno : 7 ∉ A) :
    (∏ p ∈ A, (p:ℚ)/↑(p-1)) ≤ ∏ p ∈ ({3,5,11,13,17,19,23,29,31,37,41} : Finset ℕ), (p:ℚ)/↑(p-1) := by
  refine compare_prices _ _ 41 (by decide) (by decide +kernel) ?_ ?_
  · exact hc.trans (by decide +kernel)
  · have aux : ∀ p : Fin 41, p.val.Prime → Odd p.val → p.val ≠ 7 → p.val ∈
        ({3,5,11,13,17,19,23,29,31,37,41} : Finset ℕ) := by decide +kernel
    intro p h hlt
    exact aux ⟨p,hlt⟩ (hp p h).1 (hp p h).2 (by change p ≠ 7;rintro rfl;contradiction)

lemma skip_seventeen (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ Odd p)
    (hc : A.card ≤ 8) (hno : 17 ∉ A) :
    (∏ p ∈ A, (p:ℚ)/↑(p-1)) ≤ ∏ p ∈ ({3,5,7,11,13,19,23,29} : Finset ℕ), (p:ℚ)/↑(p-1) := by
  refine compare_prices _ _ 29 (by decide) (by decide +kernel) ?_ ?_
  · exact hc.trans (by decide +kernel)
  · have aux : ∀ p : Fin 29, p.val.Prime → Odd p.val → p.val ≠ 17 → p.val ∈
        ({3,5,7,11,13,19,23,29} : Finset ℕ) := by decide +kernel
    intro p h hlt
    exact aux ⟨p,hlt⟩ (hp p h).1 (hp p h).2 (by change p ≠ 17;rintro rfl;contradiction)

lemma first_seven (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ Odd p)
    (hc : A.card ≤ 7) :
    (∏ p ∈ A, (p:ℚ)/↑(p-1)) ≤ ∏ p ∈ ({3,5,7,11,13,17,19} : Finset ℕ), (p:ℚ)/↑(p-1) := by
  refine compare_prices _ _ 19 (by decide) (by decide +kernel) ?_ ?_
  · exact hc.trans (by decide +kernel)
  · have aux : ∀ p : Fin 19, p.val.Prime → Odd p.val → p.val ∈
        ({3,5,7,11,13,17,19} : Finset ℕ) := by decide +kernel
    intro p h hlt
    exact aux ⟨p,hlt⟩ (hp p h).1 (hp p h).2

lemma large_from_small :
    ∀ p : Fin 151, p.val.Prime → p.val % 5 = 1 →
      ∃ q ∈ ([3221,17351,579281,21491,211,491,973001] : List ℕ),
        1 < q ∧ q.gcd (Nat.factorial 150) = 1 ∧ q ∣ ∑ i ∈ range 5, p.val^i := by
  decide +kernel

lemma high_pair :
    ∀ p : Fin 103, p.val.Prime → p.val % 17 ≠ 1 := by
  decide +kernel

lemma fifth_witness {p : ℕ} (hp : p.Prime) (hl : p < 151) (hc : p % 5 = 1) :
    ∃ q : ℕ, q.Prime ∧ 151 ≤ q ∧ q ∣ ∑ i ∈ range 5, p^i := by
  obtain ⟨m,_,hm,hg,hd⟩ := large_from_small ⟨p,hl⟩ hp hc
  have hpr := Nat.minFac_prime hm.ne'
  have hv := Nat.minFac_dvd m
  refine ⟨m.minFac,hpr,?_,hv.trans hd⟩
  by_contra! hu
  have h : m.minFac ∣ (Nat.gcd m (Nat.factorial 150)) :=
    Nat.dvd_gcd hv (Nat.dvd_factorial hpr.pos (by omega))
  rw [hg] at h
  exact hpr.not_dvd_one h

lemma force_low_primes {A : Finset ℕ} (hp : ∀ p ∈ A, p.Prime ∧ Odd p)
    (hr : 3 ≤ ∏ p ∈ A, (p:ℚ)/↑(p-1)) :
    (A.card ≤ 15 → 5 ∈ A) ∧ (A.card ≤ 11 → 7 ∈ A) := by
  constructor
  · intro hc
    by_contra hn
    have h := hr.trans (skip_five A hp hc hn)
    exact (not_le_of_gt (by decide +kernel :
      (∏ p ∈ ({3,7,11,13,17,19,23,29,31,37,41,43,47,53,59} : Finset ℕ),
        (p:ℚ)/↑(p-1)) < 3)) h
  · intro hc
    by_contra hn
    have h := hr.trans (skip_seven A hp hc hn)
    exact (not_le_of_gt (by decide +kernel :
      (∏ p ∈ ({3,5,11,13,17,19,23,29,31,37,41} : Finset ℕ), (p:ℚ)/↑(p-1)) < 3)) h

lemma at_least_ten {A : Finset ℕ} (hp : ∀ p ∈ A, p.Prime ∧ Odd p)
    (hr : 3 ≤ ∏ p ∈ A, (p:ℚ)/↑(p-1))
    (hf : 5 ∈ A → ∃ p ∈ A, 151 ≤ p)
    (hs : 17 ∈ A → ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 103 ≤ p ∧ 103 ≤ q) :
    10 ≤ A.card := by
  by_contra! h
  let f := fun p : ℕ => (p:ℚ)/↑(p-1)
  have hn (p : ℕ) : 0 ≤ f p := by unfold f;positivity
  change 3 ≤ A.prod f at hr
  by_cases ht : 17 ∈ A
  · obtain ⟨p,hpA,q,hqA,hne,hp',hq'⟩ := hs ht
    have hq : q ∈ A.erase p := mem_erase.mpr ⟨hne.symm,hqA⟩
    let B : Finset ℕ := {3,5,7,11,13,17,19}
    have hi : ((A.erase p).erase q).prod f ≤ B.prod f := by
      apply first_seven
      · exact fun r hr => hp r (mem_erase.mp (mem_erase.mp hr).2).2
      · rw [card_erase_of_mem hq,card_erase_of_mem hpA];omega
    rw [← prod_erase_mul _ f hpA, ← prod_erase_mul _ f hq] at hr
    have hh : 3 ≤ B.prod f * f 103 * f 103 :=
      hr.trans (mul_le_mul (mul_le_mul hi (less_ratio (by decide) hq') (hn q)
        (prod_nonneg fun p _ => hn p)) (less_ratio (by decide) hp') (hn p)
          (mul_nonneg (prod_nonneg fun p _ => hn p) (hn 103)))
    exact (not_le_of_gt (by unfold B f;decide +kernel : B.prod f * f 103 * f 103 < 3)) hh
  · obtain ⟨p,hpA,hp'⟩ := hf ((force_low_primes hp hr).1 (by omega))
    let B : Finset ℕ := {3,5,7,11,13,19,23,29}
    have hi : (A.erase p).prod f ≤ B.prod f := by
      apply skip_seventeen
      · exact fun r hr => hp r (mem_erase.mp hr).2
      · rw [card_erase_of_mem hpA];omega
      · exact fun h => ht (mem_erase.mp h).2
    rw [← prod_erase_mul _ f hpA] at hr
    have hh : 3 ≤ B.prod f * f 151 :=
      hr.trans (mul_le_mul hi (less_ratio (by decide) hp') (hn p) (prod_nonneg fun p _ => hn p))
    exact (not_le_of_gt (by unfold B f;decide +kernel : B.prod f * f 151 < 3)) hh

lemma closed_at {A : Finset ℕ} {g : ℕ → ℕ} (h3 : 3 ∈ A)
    (hp : ∀ p ∈ A, p.Prime ∧ Odd p ∧ 0 < g p)
    (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) = 3 * (∏ p ∈ A, p^(2*g p)))
    {q : ℕ} (hq : q.Prime) :
    q ∈ A ↔ ∃ p ∈ A, q ∣ ∑ i ∈ range (2*g p+1), p^i := by
  constructor
  · intro h
    apply some_factor (F:=fun p => ∑ i ∈ range (2*g p+1), p^i) hq
    rw [he]
    exact dvd_mul_of_dvd_right ((dvd_pow_self q
      (show 2*g q ≠ 0 by have := (hp q h).2.2;omega)).trans
      (dvd_prod_of_mem (fun p => p^(2*g p)) h)) _
  · rintro ⟨p,hp',hd⟩
    have h := hd.trans (dvd_prod_of_mem (fun p => ∑ i ∈ range (2*g p+1), p^i) hp')
    rw [he] at h
    rcases hq.dvd_mul.mp h with h|h
    · have he := ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ h).resolve_left hq.ne_one
      rwa [he]
    obtain ⟨r,hr,hd'⟩ := some_factor hq h
    have he := ((hp r hr).1.eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow hd')).resolve_left hq.ne_one
    rwa [he]

lemma fermat_index {p q k d : ℕ} (hq : q.Prime) (hd : q-1 = 2^d) (hk : Odd k)
    (h : (p % q = 1 ∧ q ∣ k) ∨ (p % q ≠ 1 ∧ orderOf (p : ZMod q) ∣ k)) :
    p % q = 1 ∧ q ∣ k := by
  rcases h with h|⟨hn,h⟩
  · exact h
  have hk' : 0 < k := by obtain ⟨j,hj⟩ := hk;omega
  have ho := Nat.pos_of_dvd_of_pos h hk'
  have hi := index_dvd (p:=p) hq rfl ho
  rw [hd] at hi
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hi
  have he0 : e = 0 := by
    by_contra he0
    have := (dvd_pow_self 2 he0).trans (he ▸ h : 2^e ∣ k)
    obtain ⟨j,hj⟩ := hk
    omega
  rw [he0,pow_zero] at he
  have hc := orderOf_eq_one_iff.mp he
  have hm : (p : ZMod q) = ((1:ℕ) : ZMod q) := by simpa using hc
  have := (ZMod.natCast_eq_natCast_iff p 1 q).mp hm
  change p % q = 1 % q at this
  exact (hn (this.trans (Nat.mod_eq_of_lt hq.one_lt))).elim

lemma structural {A : Finset ℕ} {g : ℕ → ℕ}
    (criterion : ∀ {p q k : ℕ} (_ : q.Prime), q ∣ (∑ i ∈ range k, p^i) ↔
      (p % q = 1 ∧ q ∣ k) ∨ (p % q ≠ 1 ∧ orderOf (p : ZMod q) ∣ k))
    (primitive : ∀ {p n : ℕ}, 3 ≤ p → 1 < n → Odd n →
      ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n)
    (factor : ∀ {p d k q : ℕ}, 1 < d → q.Prime → orderOf (p : ZMod q) = d → d ∣ k →
      q ∣ ∑ i ∈ range k, p^i)
    (block : ∀ {p d L : ℕ}, p.Prime → d ∣ L → (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range L, p^i)
    (h3 : 3 ∈ A) (hp : ∀ p ∈ A, p.Prime ∧ Odd p ∧ 0 < g p)
    (he : (∏ p ∈ A, ∑ i ∈ range (2*g p+1), p^i) = 3 * (∏ p ∈ A, p^(2*g p))) :
    10 ≤ A.card ∧ (A.card ≤ 15 → 5 ∈ A) ∧ (A.card ≤ 11 → 7 ∈ A) ∧
    (5 ∈ A → ∃ p ∈ A, 151 ≤ p) ∧
    (17 ∈ A → ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 103 ≤ p ∧ 103 ≤ q) := by
  have hA (p : ℕ) (h : p ∈ A) : p.Prime ∧ Odd p := ⟨(hp p h).1,(hp p h).2.1⟩
  have hr := abundance_floor hp he
  have hf : 5 ∈ A → ∃ p ∈ A, 151 ≤ p := by
    intro h5
    obtain ⟨p,hpA,hd⟩ := (closed_at h3 hp he (by decide : Nat.Prime 5)).mp h5
    obtain ⟨hc,hj⟩ := fermat_index (d:=2) (by decide : Nat.Prime 5) (by decide)
      (show Odd (2*g p+1) from ⟨g p,rfl⟩) ((criterion (by decide : Nat.Prime 5)).mp hd)
    rcases le_or_gt 151 p with h|h
    · exact ⟨p,hpA,h⟩
    obtain ⟨q,hq,hl,hdiv⟩ := fifth_witness (hp p hpA).1 h hc
    exact ⟨q,(closed_at h3 hp he hq).mpr ⟨p,hpA,hdiv.trans (block (hp p hpA).1 hj)⟩,hl⟩
  have hs : 17 ∈ A → ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 103 ≤ p ∧ 103 ≤ q := by
    intro h17
    obtain ⟨p,hpA,hd⟩ := (closed_at h3 hp he (by decide : Nat.Prime 17)).mp h17
    obtain ⟨hc,hj⟩ := fermat_index (d:=4) (by decide : Nat.Prime 17) (by decide)
      (show Odd (2*g p+1) from ⟨g p,rfl⟩) ((criterion (by decide : Nat.Prime 17)).mp hd)
    have hpl : 103 ≤ p := le_of_not_gt fun hl => high_pair ⟨p,hl⟩ (hp p hpA).1 hc
    obtain ⟨q,hq,ho⟩ := primitive (show 3 ≤ p by omega) (by decide : 1 < 17) (by decide)
    have hqA := (closed_at h3 hp he hq).mpr ⟨p,hpA,factor (by decide : 1 < 17) hq ho hj⟩
    have hn : p ≠ q := by
      intro eq
      let _ : Fact q.Prime := ⟨hq⟩
      have hpow := pow_orderOf_eq_one (p : ZMod q)
      rw [ho,eq, ZMod.natCast_self, zero_pow (by decide : 17 ≠ 0)] at hpow
      exact zero_ne_one hpow
    have hdq := index_dvd hq ho (by decide : 0 < 17)
    have hq1 := hq.one_lt
    have hqc : q % 17 = 1 := by omega
    exact ⟨p,hpA,q,hqA,hn,hpl,le_of_not_gt fun hl => high_pair ⟨q,hl⟩ hq hqc⟩
  exact ⟨at_least_ten hA hr hf hs,(force_low_primes hA hr).1,(force_low_primes hA hr).2,hf,hs⟩

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro one many k _ W next u v m p h hw hl j hj ho eq
  obtain ⟨A,g,_,h3,hp,he⟩ := complete_search k u v m p h hw hl j hj ho eq
  obtain ⟨h10,h5,_⟩ := structural prime_dvd_geometric_sum_iff exists_prime_of_exact_odd_order
    prime_dvd_geometric_sum_of_exact_order geom_dvd h3 hp he
  exact compression one many OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1.odd_multiply h3 hp he h10 h5

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1

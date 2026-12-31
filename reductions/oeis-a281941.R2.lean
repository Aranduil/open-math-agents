import OMAStatements.S_oeis_a281941
import Mathlib

-- Reduction oeis-a281941.R2 of A281941, part (i)
-- Credit: @Daikine-yurp

namespace OMA.R_oeis_a281941_R2

open OMA.S_oeis_a281941

/- Two simultaneous square conditions in OEIS A281941(i).

The two new roots are u and v with w = u² and w+x+y+z = v². The
differences of x,y,z give an Eisenstein norm D and the exact equation

    3n = 3u⁴ + (v²-u²)² + 2D.

fixedSum recovers the correct sign modulo three. Theorem normCriterion
then reduces the representation problem to an inert-prime test. The
Hadamard transform exchanges the roles of the two square conditions,
and four_iff allows division by four in both directions.

Theorem through covers every n < 2^30 by kernel computation and descent.
More precisely, classify proves that for every primitive input m in that
range and every n=4^k*m, the sum x+y+z is divisible by three in every
representation if and only if m is one of 7,15,79,159,599. Here primitive
only means 4 ∤ m. The computation packs proposed pairs of roots into
16-bit records and certifies each of 68 intervals independently.

Two limitations on possible uniform arguments hold at all scales.
* exactCap constructs arbitrarily large represented integers 2 mod 4
  with any prescribed least upper bound on the two roots.
* localSieve proves that every fixed finite prime sieve eventually
  admits a candidate with u ≤ 1, uniformly in n with 4 ∤ n.

The open hypotheses split by parity after removing fourth powers
and the two direct families. Only primes up to the square root of
the cofactor left after stripping threes need testing. Theorem
exactReduction proves the converse too. No extrapolation of the
finite exception list enters either remaining question.
-/

/-- Odd inputs outside the diagonal family n=t⁴+2N. Here N is an
Eisenstein norm. The second square root must be odd. -/
def H1 : Prop :=
  ∀ n : ℕ, 1073741824 ≤ n → Odd n → (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (∀ t : ℕ, Odd t → t^4 ≤ n →
      ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ Odd (((n-t^4)/2).factorization p)) →
    ∃ u j D : ℕ, 3*n = 3*u^4 + ((2*(j:ℤ)+1)^2-(u:ℤ)^2).natAbs^2 + 2*D ∧
      (D=0 ∨
        let d := D/3^(D.factorization 3)
        d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p))

/-- At n=2m with m odd the even second root gives a smaller
quartic and an odd residual D. Only primes 5 mod 6 need testing.
The family m=2t⁴+N has been removed unconditionally. -/
def H2 : Prop :=
  ∀ m : ℕ, 536870912 ≤ m → Odd m → (∀ k : ℕ, 1 < k → ¬ k^4 ∣ 2*m) →
    (∀ t : ℕ, 2*t^4 ≤ m →
      ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ Odd ((m-2*t^4).factorization p)) →
    ∃ u j D : ℕ, 3*m = 2*(3*j^4+((u:ℤ)^2-(j:ℤ)^2).natAbs^2)+D ∧
      let d := D/3^(D.factorization 3)
      d%6=1 ∧ ∀ p : ℕ, p.Prime → p%6=5 → p*p ≤ d → Even (d.factorization p)

private theorem ordered (x y z : ℤ) :
    ∃ a b c : ℤ, |a| ≤ |b| ∧ |b| ≤ |c| ∧
      a+b+c=x+y+z ∧ a^2+b^2+c^2=x^2+y^2+z^2 := by
  rcases le_total |x| |y| with h|h
  · rcases le_total |y| |z| with g|g
    · exact ⟨x,y,z,h,g,rfl,rfl⟩
    rcases le_total |x| |z| with e|e
    · exact ⟨x,z,y,e,g,by ring,by ring⟩
    · exact ⟨z,x,y,e,h,by ring,by ring⟩
  · rcases le_total |x| |z| with g|g
    · exact ⟨y,x,z,h,g,by ring,by ring⟩
    rcases le_total |y| |z| with e|e
    · exact ⟨y,z,x,e,g,by ring,by ring⟩
    · exact ⟨z,y,x,e,h,by ring,by ring⟩

private theorem counted (n : ℕ) :
    {t : ℤ × ℤ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have h := Set.finite_Icc (-(n:ℤ)) n
  refine (h.prod (h.prod (h.prod h))).subset ?_
  rintro ⟨w,x,y,z⟩ hx
  change P n w x y z at hx
  have he := hx.1
  have bound (t : ℤ) (ht : t^2 ≤ (n:ℤ)) : t ∈ Set.Icc (-(n:ℤ)) n := by
    constructor <;> nlinarith
  exact ⟨bound w (by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]),
    bound x (by nlinarith [sq_nonneg w,sq_nonneg y,sq_nonneg z]),
    bound y (by nlinarith [sq_nonneg w,sq_nonneg x,sq_nonneg z]),
    bound z (by nlinarith [sq_nonneg w,sq_nonneg x,sq_nonneg y])⟩

/-- Removing the ordering costs no information for positivity, since
only the three coordinates with equal coefficients need reordering. -/
theorem witness (n : ℕ) :
    0 < a n ↔ ∃ u v : ℕ, ∃ x y z : ℤ,
      (n:ℤ) = (u:ℤ)^4 + x^2 + y^2 + z^2 ∧ x+y+z = (v:ℤ)^2 - (u:ℤ)^2 := by
  rw [a,Set.ncard_pos (counted n)]
  constructor
  · rintro ⟨⟨w,x,y,z⟩,hw⟩
    change P n w x y z at hw
    obtain ⟨hn,_,_,⟨u,hu⟩,⟨v,hv⟩⟩ := hw
    refine ⟨u.natAbs,v.natAbs,x,y,z,?_,?_⟩
    · rw [show (4:ℕ)=2*2 from rfl,pow_mul,Int.natAbs_sq]
      rw [hu] at hn
      linear_combination -hn
    · rw [Int.natAbs_sq,Int.natAbs_sq]
      linear_combination hv-hu
  · rintro ⟨u,v,x,y,z,hn,hs⟩
    obtain ⟨i,j,k,hi,hj,he,hq⟩ := ordered x y z
    refine ⟨((u:ℤ)^2,i,j,k),?_⟩
    change P n ((u:ℤ)^2) i j k
    exact ⟨by linear_combination hq-hn,hi,hj,⟨u,by ring⟩,⟨v,by linear_combination he+hs⟩⟩

/- The next seven lemmas are due to @kumagi, from PR 381781.
They characterize the integral Eisenstein norms by prime exponents. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L35-L48 (via LTS Wiki)
lemma four_of_even (a b : ℤ) (h : 2 ∣ a^2+a*b+b^2) : 4 ∣ a^2+a*b+b^2 := by
  have red : (a : ZMod 2)^2 + a*b + b^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using h :
      ((2:ℕ) : ℤ) ∣ a^2+a*b+b^2)
    push_cast at this
    exact this
  have chk : ∀ x y : ZMod 2, x^2+x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha,hb⟩ := chk _ _ red
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb
  refine ⟨x^2+x*y+y^2, ?_⟩
  rw [hx,hy]
  norm_num
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L52-L100 (via LTS Wiki)
/-- A collision on a square grid produces a positive multiple of p
strictly below 3p. Parity rules out 2p. -/
lemma grid {p : ℕ} (odd : p%2 = 1) (r : ZMod p) (root : r^2+r+1 = 0) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  let k := p.sqrt
  by_cases hsq : k*k = p
  · refine ⟨k,0,?_⟩
    simp [sq,← Nat.cast_mul,hsq]
  have small : (k:ℤ)^2 < (p:ℤ) := by
    rw [sq,← Nat.cast_mul]
    exact Int.ofNat_lt.mpr (lt_of_le_of_ne (Nat.sqrt_le p) hsq)
  let : NeZero p := ⟨by omega⟩
  let f : Fin (k+1) × Fin (k+1) → ZMod p := fun v => v.1.val - r*v.2.val
  have gap : Fintype.card (ZMod p) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨i,j⟩,⟨u,v⟩,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f gap
  let a : ℤ := (i.val:ℤ) - u.val
  let b : ℤ := (j.val:ℤ) - v.val
  have rel : (a:ZMod p) = r*b := by
    unfold a b
    push_cast
    dsimp only [f] at h
    linear_combination h
  have dvd : (p:ℤ) ∣ a^2+a*b+b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [rel]
    linear_combination (b:ZMod p)^2*root
  have ap : a^2 ≤ (k:ℤ)^2 := by
    have ar : -(k:ℤ) ≤ a ∧ a ≤ k := by unfold a; omega
    nlinarith [ar.1,ar.2]
  have bp : b^2 ≤ (k:ℤ)^2 := by
    have br : -(k:ℤ) ≤ b ∧ b ≤ k := by unfold b; omega
    nlinarith [br.1,br.2]
  have pos : 0 < a^2+a*b+b^2 := by
    by_contra! bad
    have az : a = 0 := by nlinarith [sq_nonneg (a+b),sq_nonneg b]
    have bz : b = 0 := by nlinarith
    exact ne (Prod.ext (Fin.ext (by change i.val = u.val; unfold a at az; omega)) (Fin.ext (by change j.val = v.val; unfold b at bz; omega)))
  have top : a^2+a*b+b^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨m,hm⟩ := dvd
  rw [hm] at pos top
  have mpos : 0 < m := by by_contra! hh; nlinarith
  have mlt : m < 3 := by by_contra! hh; nlinarith
  refine ⟨a,b,?_⟩
  rcases (by omega : m = 1 ∨ m = 2) with e|e
  · simpa [e] using hm
  · rw [e] at hm
    have := four_of_even a b (by omega)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L102-L126 (via LTS Wiki)
lemma prime_norm {p : ℕ} (hp : p.Prime) (ok : p%3 ≠ 2) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  by_cases he : p = 3
  · subst p; exact ⟨1,1,by norm_num⟩
  have odd : p%2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have nd : ¬3 ∣ p := fun h =>
    (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have nu : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    simp [this] at hu
  have cube : (u : ZMod p)^3 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    simpa using congrArg (fun x : (ZMod p)ˣ => x.val) this
  apply grid odd (u:ZMod p)
  apply (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1) = 0 by
    linear_combination cube)).resolve_left
  exact sub_ne_zero.mpr nu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L128-L135 (via LTS Wiki)
lemma norm_mul (m n : ℕ)
    (hm : ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)) (hn : ∃ a b : ℤ, a^2+a*b+b^2 = (n:ℤ)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = ((m*n:ℕ):ℤ) := by
  obtain ⟨a,b,hab⟩ := hm
  obtain ⟨c,d,hcd⟩ := hn
  refine ⟨a*c-b*d,a*d+b*c+b*d,?_⟩
  rw [Nat.cast_mul,← hab,← hcd]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L137-L159 (via LTS Wiki)
theorem norm_of_parity (D : ℕ)
    (h : ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ) := by
  by_cases hd : D = 0
  · exact ⟨0,0,by simp [hd]⟩
  let P (m : ℕ) := ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)
  have unit : P 1 := ⟨1,0,by norm_num⟩
  change P D
  conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hd]
  refine Finset.prod_induction _ P norm_mul unit ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases e : p%3 = 2
  · obtain ⟨j,hj⟩ := h p pp e
    rw [hj,pow_add]
    exact ⟨(p^j:ℕ),0,by simp [sq]⟩
  · have aux (k : ℕ) : P (p^k) := by
      induction k with
      | zero => simpa using unit
      | succ k ih =>
        rw [pow_succ]
        exact norm_mul _ _ ih (prime_norm pp e)
    exact aux _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L161-L183 (via LTS Wiki)
lemma inert_zero {p : ℕ} [Fact p.Prime] (he : p%3 = 2)
    (a b : ZMod p) (h : a^2+a*b+b^2 = 0) : a = 0 ∧ b = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  let r := a/b
  have root : r^2+r+1 = 0 := by
    unfold r
    field_simp
    linear_combination h
  have r3 : r^3 = 1 := by linear_combination (r-1)*root
  have rn : r ≠ 0 := fun hh => by simp [hh] at r3
  have e := ZMod.pow_card_sub_one_eq_one rn
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ,pow_mul,r3,one_pow,one_mul] at e
  rw [e] at root
  have d : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 p).mp
    norm_num at root ⊢
    exact root
  have := (Nat.dvd_prime Nat.prime_three).mp d
  have := hp.two_le
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L185-L218 (via LTS Wiki)
lemma parity_of_norm (D : ℕ) (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p) := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro p hp he
    by_cases hd : D = 0
    · simp [hd]
    by_cases dv : p ∣ D
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,b,h⟩ := norm
      have red : (a:ZMod p)^2 + a*b + b^2 = 0 := by
        have co := congrArg (fun k : ℤ => (k:ZMod p)) h
        push_cast at co
        exact co.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
      obtain ⟨ha,hb⟩ := inert_zero he _ _ red
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
      let m := (u^2+u*v+v^2).toNat
      have nn : 0 ≤ u^2+u*v+v^2 := by nlinarith [sq_nonneg (u+v)]
      have mnorm : u^2+u*v+v^2 = (m:ℤ) := (Int.toNat_of_nonneg nn).symm
      have dm : D = p^2*m := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [← h,hu,hv,← mnorm]
        ring
      have mn : m ≠ 0 := by intro e; simp [e] at dm; contradiction
      have smaller : m < D := by
        rw [dm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero mn) (one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨t,ht⟩ := ih m smaller ⟨u,v,mnorm⟩ p hp he
      rw [dm,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) mn, Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,hp.factorization_self,ht]
      exact ⟨1+t,by simp; omega⟩
    · simp [Nat.factorization_eq_zero_of_not_dvd dv]

/-- A represented norm cannot be 2 modulo three. -/
private theorem mod3_of_norm (d : ℕ)
    (h : ∃ a b : ℤ, a^2+a*b+b^2=(d:ℤ)) : d%3 ≠ 2 := by
  obtain ⟨a,b,he⟩ := h
  have he' : (d:ℤ)=(a-b)^2+3*(a*b) := by rw [← he];ring
  have hh : ((a-b)%3)^2%3=(a-b)^2%3 := (Int.mod_modEq (a-b) 3).pow 2
  have h3 : (a-b)%3=0 ∨ (a-b)%3=1 ∨ (a-b)%3=2 := by omega
  rcases h3 with h|h|h <;> norm_num [h] at hh <;> omega

/-- Once d is 1 mod 3 we only need primes up to the square root.
A larger inert divisor would leave a smaller cofactor 2 mod 3.
All inert exponents in that cofactor have already been checked. -/
theorem smallPrimes (d : ℕ) (h : d%3=1) :
    (∀ p : ℕ, p.Prime → p%3=2 → Even (d.factorization p)) ↔
    (∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p)) := by
  refine ⟨fun hd p hp h2 _ => hd p hp h2,?_⟩
  intro small p hp h2
  by_cases hs : p*p ≤ d
  · exact small p hp h2 hs
  by_cases hpd : p ∣ d
  · obtain ⟨k,hk⟩ := hpd
    have hk0 : k ≠ 0 := by intro e; simp [hk,e] at h
    have hkp : k < p := by
      by_contra! hle
      apply hs
      rw [hk]
      exact Nat.mul_le_mul_left p hle
    have hkr : k%3=2 := by
      rw [hk,Nat.mul_mod,h2] at h
      omega
    exfalso
    apply mod3_of_norm k _ hkr
    apply norm_of_parity
    intro q hq h3
    by_cases hqk : q ∣ k
    · have hqle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hqk
      have hq2 : q*q ≤ d := by rw [hk];exact Nat.mul_le_mul (by omega) hqle
      have he := small q hq h3 hq2
      have hn : ¬q ∣ p := by
        intro hqp
        have := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
        omega
      rw [hk,Nat.factorization_mul hp.ne_zero hk0,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn,zero_add] at he
      exact he
    · simp [Nat.factorization_eq_zero_of_not_dvd hqk]
  · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

/-- Strip the ramified prime before applying the small-divisor test.
This is an equivalence, including at primes larger than the cutoff. -/
theorem sieve_iff (D : ℕ) (hD : D ≠ 0) :
    (∃ a b : ℤ, a^2+a*b+b^2=(D:ℤ)) ↔
    let d := D / 3^(D.factorization 3)
    d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p) := by
  let d := D / 3^(D.factorization 3)
  have h3 : ¬3 ∣ d := Nat.not_dvd_ordCompl Nat.prime_three hD
  have he (p : ℕ) (h : p%3=2) : d.factorization p = D.factorization p := by
    unfold d
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne (show p ≠ 3 by omega)]
  constructor
  · intro norm
    have hd : ∀ p : ℕ, p.Prime → p%3=2 → Even (d.factorization p) :=
      fun p hp h => by rw [he p h];exact parity_of_norm D norm p hp h
    have := mod3_of_norm d (norm_of_parity d hd)
    exact ⟨show d%3=1 by omega,fun p hp h _ => hd p hp h⟩
  · intro test
    apply norm_of_parity
    intro p hp h
    rw [← he p h]
    exact (smallPrimes d test.1).mpr test.2 p hp h

/-- Prescribing the signed sum and the sum of squares is exactly a binary
norm condition. The congruence on the two differences is automatic up
to simultaneous negation, by factoring a difference of squares mod 3. -/
theorem fixedSum (m t : ℤ) :
    (∃ x y z : ℤ, m=x^2+y^2+z^2 ∧ x+y+z=t) ↔
      ∃ r s : ℤ, 3*m=t^2+2*(r^2+r*s+s^2) := by
  constructor
  · rintro ⟨x,y,z,rfl,rfl⟩
    exact ⟨x-y,y-z,by ring⟩
  · rintro ⟨r,s,he⟩
    have dv : (3:ℤ) ∣ (t-(r-s))*(t+(r-s)) := by
      exact ⟨m-r^2-s^2,by linear_combination -he⟩
    rcases Int.prime_three.dvd_or_dvd dv with ⟨y,hy⟩|⟨y,hy⟩
    · refine ⟨y+r,y,y-s,?_,by linear_combination -hy⟩
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination he+(t+3*y+r-s)*hy
    · refine ⟨y-r,y,y+s,?_,by linear_combination -hy⟩
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination he+(t+3*y-r+s)*hy

/-- Test a proposed pair of square roots independently of sorting. -/
theorem fixedPair (n u v : ℕ) :
    (∃ x y z : ℤ, (n:ℤ) = (u:ℤ)^4+x^2+y^2+z^2 ∧ x+y+z=(v:ℤ)^2-(u:ℤ)^2) ↔
    ∃ D : ℕ, 3*n = 3*u^4 + ((v:ℤ)^2-(u:ℤ)^2).natAbs^2 + 2*D ∧
      ∃ r s : ℤ, r^2+r*s+s^2 = (D:ℤ) := by
  have key := fixedSum ((n:ℤ)-(u:ℤ)^4) ((v:ℤ)^2-(u:ℤ)^2)
  constructor
  · rintro ⟨x,y,z,hn,hs⟩
    obtain ⟨r,s,he⟩ := key.mp ⟨x,y,z,by linear_combination hn,hs⟩
    have hp : 0 ≤ r^2+r*s+s^2 := by nlinarith [sq_nonneg (r+s)]
    refine ⟨(r^2+r*s+s^2).toNat,?_,r,s,(Int.toNat_of_nonneg hp).symm⟩
    apply Int.ofNat_inj.mp
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Int.natAbs_sq,Int.toNat_of_nonneg hp]
    linear_combination he
  · rintro ⟨D,hd,r,s,he⟩
    have hh := congrArg (Nat.cast : ℕ → ℤ) hd
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
    rw [Int.natAbs_sq] at hh
    obtain ⟨x,y,z,hn,hs⟩ := key.mpr ⟨r,s,by linear_combination hh-2*he⟩
    exact ⟨x,y,z,by linear_combination hn,hs⟩

theorem normCriterion (n : ℕ) :
    0 < a n ↔
    ∃ u v D : ℕ, 3*n = 3*u^4 + ((v:ℤ)^2-(u:ℤ)^2).natAbs^2 + 2*D ∧
      ∀ p : ℕ, p.Prime → p%3=2 → Even (D.factorization p) := by
  rw [witness]
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨D,hd,he⟩ := (fixedPair n u v).mp h
    exact ⟨u,v,D,hd,parity_of_norm D he⟩
  · rintro ⟨u,v,D,hd,he⟩
    exact ⟨u,v,(fixedPair n u v).mpr ⟨D,hd,norm_of_parity D he⟩⟩

theorem quartic (n : ℕ) :
    0 < a n ↔ ∃ u v r s : ℤ,
      3*(n:ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) := by
  rw [witness]
  constructor
  · rintro ⟨u,v,x,y,z,hn,hs⟩
    obtain ⟨r,s,he⟩ := (fixedSum ((n:ℤ)-(u:ℤ)^4) ((v:ℤ)^2-(u:ℤ)^2)).mp
      ⟨x,y,z,by linear_combination hn,hs⟩
    exact ⟨u,v,r,s,by linear_combination he⟩
  · rintro ⟨u,v,r,s,he⟩
    obtain ⟨x,y,z,hn,hs⟩ := (fixedSum ((n:ℤ)-u^4) (v^2-u^2)).mpr
      ⟨r,s,by linear_combination he⟩
    refine ⟨u.natAbs,v.natAbs,x,y,z,?_,by rw [Int.natAbs_sq,Int.natAbs_sq,hs]⟩
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,Int.natAbs_sq]
    linear_combination hn

/-- The two square conditions are exchanged by the Hadamard transform.
On the quartic equation the map is (u,v,r,s) ↦ (v,2u,2r,2s).
The inverse is integral for every solution at a multiple of four. -/
theorem fourResidue (n : ℕ) (P : ℤ → Prop) :
    (∃ u v r s : ℤ, 3*((4*n:ℕ):ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      P ((r^2+r*s+s^2)%3)) ↔
    (∃ u v r s : ℤ, 3*(n:ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      P ((r^2+r*s+s^2)%3)) := by
  have scale (x y : ℤ) : ((2*x)^2+2*x*(2*y)+(2*y)^2)%3=(x^2+x*y+y^2)%3 := by
    rw [show (2*x)^2+2*x*(2*y)+(2*y)^2=4*(x^2+x*y+y^2) by ring]
    omega
  push_cast
  constructor
  · rintro ⟨u,v,r,s,he,hspec⟩
    have hv : (2:ℤ) ∣ v^4 := by
      refine ⟨6*(n:ℤ)-2*u^4+v^2*u^2-(r^2+r*s+s^2),?_⟩
      linear_combination -he
    obtain ⟨t,ht⟩ := Int.prime_two.dvd_of_dvd_pow hv
    rw [ht] at he
    have hd : (2:ℤ) ∣ r^2+r*s+s^2 := by
      refine ⟨3*(n:ℤ)-u^4+2*t^2*u^2-4*t^4,?_⟩
      apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
      linear_combination -he
    have hmod : (r:ZMod 2)^2+r*s+s^2=0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
        (show ((2:ℕ):ℤ) ∣ r^2+r*s+s^2 by simpa using hd)
      push_cast at h
      exact h
    obtain ⟨hr,hs⟩ := inert_zero (p:=2) rfl _ _ hmod
    obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mp hr
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mp hs
    rw [hi,hj] at he hspec
    push_cast at he hspec
    rw [scale] at hspec
    refine ⟨t,u,i,j,?_,hspec⟩
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination he
  · rintro ⟨u,v,r,s,he,hspec⟩
    exact ⟨v,2*u,2*r,2*s,by linear_combination 4*he,by rwa [scale]⟩

theorem four_iff (n : ℕ) : 0 < a (4*n) ↔ 0 < a n := by
  rw [quartic,quartic]
  simpa only [and_true] using fourResidue n (fun _ => True)

/-- Consequently every solution also works at every fourth-power
multiple, without any restriction on its new fourth-power divisor. -/
theorem fourthLift (n k : ℕ) (hn : 0 < a n) : 0 < a (k^4*n) := by
  obtain ⟨u,v,r,s,he⟩ := (quartic n).mp hn
  apply (quartic _).mpr
  refine ⟨k*u,k*v,(k:ℤ)^2*r,(k:ℤ)^2*s,?_⟩
  push_cast
  linear_combination (k:ℤ)^4*he

private theorem unit_transfer (n : ℕ) :
    (∃ u v D : ℕ, 3*n=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
      D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ)) ↔
    ∃ u v r s : ℤ, 3*(n:ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      (r^2+r*s+s^2)%3=1 := by
  constructor
  · rintro ⟨u,v,D,h,hd,r,s,he⟩
    have hh := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hh
    rw [Int.natAbs_sq] at hh
    exact ⟨u,v,r,s,by rw [he];exact hh,by rw [he];omega⟩
  · rintro ⟨u,v,r,s,h,hd⟩
    have nn : 0 ≤ r^2+r*s+s^2 := by nlinarith [sq_nonneg (r+s)]
    refine ⟨u.natAbs,v.natAbs,(r^2+r*s+s^2).toNat,?_,by omega,r,s,(Int.toNat_of_nonneg nn).symm⟩
    apply Int.ofNat_inj.mp
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    rw [Int.natAbs_sq,Int.natAbs_sq,Int.natAbs_sq,Int.toNat_of_nonneg nn,
      show (4:ℕ)=2*2 from rfl,pow_mul,Int.natAbs_sq]
    linear_combination h

private theorem res_three (m t d : ℤ) (he : 3*m=t^2+2*d) : d%3=1 ↔ ¬3 ∣ t := by
  have hm : (t%3)^2%3 = t^2%3 := (Int.mod_modEq t 3).pow 2
  rcases (by omega : t%3=0 ∨ t%3=1 ∨ t%3=2) with h|h|h <;>
    norm_num [h] at hm <;> omega

/-- Having a residual prime to three is equivalent to being able to
choose a representation with x+y+z not divisible by three. -/
theorem unit_iff (n : ℕ) :
    (∃ u v r s : ℤ, 3*(n:ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      (r^2+r*s+s^2)%3=1) ↔
    ∃ w x y z : ℤ, P n w x y z ∧ ¬3 ∣ x+y+z := by
  constructor
  · rintro ⟨u,v,r,s,h,hd⟩
    have hm : 3*((n:ℤ)-u^4)=(v^2-u^2)^2+2*(r^2+r*s+s^2) := by linear_combination h
    obtain ⟨x,y,z,hn,hs⟩ := (fixedSum ((n:ℤ)-u^4) (v^2-u^2)).mpr ⟨r,s,hm⟩
    obtain ⟨i,j,k,hi,hj,hs',hq⟩ := ordered x y z
    refine ⟨u^2,i,j,k,⟨?_,hi,hj,⟨u,by ring⟩,⟨v,?_⟩⟩,?_⟩
    · linear_combination hq-hn
    · linear_combination hs'+hs
    · rw [hs',hs]
      exact (res_three _ _ _ hm).mp hd
  · rintro ⟨w,x,y,z,⟨hn,_,_,⟨u,hu⟩,⟨v,hv⟩⟩,hs⟩
    have ht : x+y+z=v^2-u^2 := by linear_combination hv-hu
    rw [hu] at hn
    obtain ⟨r,s,he⟩ := (fixedSum ((n:ℤ)-u^4) (v^2-u^2)).mp
      ⟨x,y,z,by linear_combination -hn,ht⟩
    exact ⟨u,v,r,s,by linear_combination he,(res_three _ _ _ he).mpr (by rwa [← ht])⟩

/-- The second bound follows by completing a square in the first root.
Both are inclusive since zero coordinates are allowed. -/
theorem pairBounds {n u v D : ℕ}
    (h : 3*n=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D) :
    u^4 ≤ n ∧ v^4 ≤ 4*n := by
  refine ⟨by omega,?_⟩
  have he := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [Int.natAbs_sq] at he
  have hh : 3*(v:ℤ)^4 + (4*(u:ℤ)^2-(v:ℤ)^2)^2 + 8*D = 12*(n:ℤ) := by
    linear_combination -4*he
  have v4 : (v:ℤ)^4 ≤ 4*(n:ℤ) := by nlinarith [sq_nonneg (4*(u:ℤ)^2-(v:ℤ)^2)]
  exact_mod_cast v4

private theorem inert_sq {p D : ℕ} (hp : p.Prime) (h : Even (D.factorization p))
    (hd : p ∣ D) : p^2 ∣ D := by
  obtain ⟨t,rfl⟩ := hd
  by_cases h0 : t=0
  · simp [h0]
  have ht : p ∣ t := by
    by_contra bad
    rw [Nat.factorization_mul hp.ne_zero h0,Finsupp.add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd bad] at h
    obtain ⟨j,hj⟩ := h
    omega
  rw [sq]
  exact Nat.mul_dvd_mul_left p ht

/-- The five exceptions have ordinary witnesses. -/
theorem five_good (n : ℕ) (h : n ∈ ({7,15,79,159,599} : Finset ℕ)) : 0 < a n := by
  apply (quartic n).mpr
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,1,3,0,by decide⟩
  · exact ⟨1,1,4,1,by decide⟩
  · exact ⟨1,1,9,3,by decide⟩
  · exact ⟨1,1,13,4,by decide⟩
  · exact ⟨3,3,19,13,by decide⟩

/-- After bounding u and v, three small inert primes suffice to
exclude all residuals 1 mod 3 at the five inputs. -/
theorem five_only (n : ℕ) (h : n ∈ ({7,15,79,159,599} : Finset ℕ)) :
    ¬ (∃ u v r s : ℤ, 3*(n:ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      (r^2+r*s+s^2)%3=1) := by
  have test : ∀ n ∈ ({7,15,79,159,599} : Finset ℕ), ∀ u : Fin 5, ∀ v : Fin 7,
      let q := 3*u.val^4 + ((v.val:ℤ)^2-(u.val:ℤ)^2).natAbs^2
      let d := (3*n-q)/2
      3*n=q+2*d → d%3=1 → (2 ∣ d → 4 ∣ d) → (5 ∣ d → 25 ∣ d) →
        (11 ∣ d → 121 ∣ d) → False := by decide +kernel
  intro bad
  obtain ⟨u,v,D,he,h3,hr⟩ := (unit_transfer n).mpr bad
  obtain ⟨hu,hv⟩ := pairBounds he
  have hn : n ≤ 599 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  have lu : u < 5 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 4
    norm_num at this
    omega
  have lv : v < 7 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 4
    norm_num at this
    omega
  have dd : (3*n-(3*u^4 + ((v:ℤ)^2-(u:ℤ)^2).natAbs^2))/2 = D := by omega
  have ht := test n h ⟨u,lu⟩ ⟨v,lv⟩
  dsimp only at ht
  rw [dd] at ht
  have hp := parity_of_norm D hr
  exact ht he h3 (inert_sq Nat.prime_two (hp 2 Nat.prime_two rfl))
    (inert_sq (p:=5) (by decide) (hp 5 (by decide) rfl))
    (inert_sq (p:=11) (by decide) (hp 11 (by decide) rfl))

theorem powers4 (n k : ℕ) :
    (0 < a (4^k*n) ↔ 0 < a n) ∧
    ((∃ u v r s : ℤ, 3*((4^k*n:ℕ):ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      (r^2+r*s+s^2)%3=1) ↔
      ∃ u v r s : ℤ, 3*(n:ℤ) = 3*u^4+(v^2-u^2)^2+2*(r^2+r*s+s^2) ∧
      (r^2+r*s+s^2)%3=1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact ⟨(four_iff _).trans ih.1,(fourResidue _ (fun t => t=1)).trans ih.2⟩

/- The relative-offset recursion generalizes my check for A338162.R1.H1. -/
private theorem markAt (f : ℕ → ℕ) (hf : Monotone f) (seed d i r : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k g u =>
        let j := u + ((1:ℕ) <<< k)
        g u ||| (g j <<< (f j - f u))) d i).testBit r = true) :
    ∃ j u : ℕ, j < i + ((1:ℕ) <<< d) ∧ seed.testBit u = true ∧ r + f i = u + f j := by
  induction d generalizing i r with
  | zero =>
    change seed.testBit r = true at h
    exact ⟨i,r,by simp,h,rfl⟩
  | succ d ih =>
    let g := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k g u =>
        let j := u + ((1:ℕ) <<< k)
        g u ||| (g j <<< (f j - f u))) d
    let j := i + ((1:ℕ) <<< d)
    have hd : (1:ℕ) <<< (d+1) = ((1:ℕ) <<< d)+((1:ℕ) <<< d) := by
      rw [Nat.one_shiftLeft,Nat.one_shiftLeft,pow_succ,Nat.mul_two]
    change (g i ||| (g j <<< (f j - f i))).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hl|hr
    · obtain ⟨a,u,ha,hu,he⟩ := ih _ _ hl
      exact ⟨a,u,by rw [hd, ← Nat.add_assoc]; exact lt_of_lt_of_le ha (Nat.le_add_right _ _),hu,he⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨a,u,ha,hu,he⟩ := ih j _ hr.2
      have ht : i ≤ j := Nat.le_add_right _ _
      have := hf ht
      change r-(f j-f i) + f j = u + f a at he
      exact ⟨a,u,by unfold j at ha; omega,hu,by omega⟩

private theorem mark (a b s d r : ℕ) :
    let grow := fun (a b seed d : ℕ) =>
    let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) d 0
    (grow a b s d).testBit r = true →
      ∃ i u : ℕ, i < (1:ℕ) <<< d ∧ s.testBit u = true ∧ r=u+i*(a*i+b) := by
  intro grow h
  have hm : Monotone (fun i : ℕ => i*(a*i+b)) := by
    intro i j hij
    exact Nat.mul_le_mul hij (Nat.add_le_add_right (Nat.mul_le_mul_left a hij) b)
  obtain ⟨i,u,hi,hu,he⟩ := markAt _ hm s d 0 r h
  exact ⟨i,u,by simpa using hi,hu,by simpa using he⟩

private theorem tile (a k n : ℕ) (hn : n < 2*((1:ℕ) <<< k))
    (ha : a.testBit (n%2)=true) :
    (Nat.rec (motive := fun _ => ℕ) a
      (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft 2 i))) k).testBit n=true := by
  induction k generalizing n with
  | zero =>
    change n < 2 at hn
    rwa [Nat.mod_eq_of_lt hn] at ha
  | succ k ih =>
    let z := Nat.rec (motive := fun _ => ℕ) a
      (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft 2 i))) k
    change (z ||| (z <<< ((2:ℕ) <<< k))).testBit n=true
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.shiftLeft_eq]
    rw [Nat.one_shiftLeft,pow_succ] at hn
    by_cases h : n < 2*2^k
    · exact Or.inl (ih n (by rwa [Nat.one_shiftLeft]) ha)
    · right
      exact ⟨by omega, ih _ (by rw [Nat.one_shiftLeft]; omega) (by
        have e : (n-2*2^k)%2=n%2 := by omega
        rwa [e])⟩

private theorem axis (d r : ℕ) :
    let grow := fun (a b seed dep : ℕ) =>
      let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
        (fun k f i =>
          let j := Nat.add i (Nat.shiftLeft 1 k)
          Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) dep 0
    (Nat.lor (grow 3 2 1 d) (grow 3 4 2 d)).testBit r=true →
      ∃ x : ℕ, 3*r+1=x^2 := by
  intro grow h
  change (grow 3 2 1 d ||| grow 3 4 2 d).testBit r=true at h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨i,t,_,ht,hr⟩ := mark 3 2 1 d r h
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
    exact ⟨3*i+1,by rw [hr];ring⟩
  · obtain ⟨i,t,_,ht,hr⟩ := mark 3 4 2 d r h
    change ((1:ℕ) <<< 1).testBit t = true at ht
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
    have ht1 : t=1 := by omega
    exact ⟨3*i+2,by rw [hr,ht1];ring⟩

/-- Index the proposed root pairs by a cost function. A leaf is
admitted only if its residue matches. An out-of-order merge may drop
solutions but cannot introduce any false ones. -/
private theorem addPair (cost : ℕ → ℕ) (seed p e i t : ℕ) :
    let q := fun i => Nat.div (cost i) 6
    (Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => if Nat.beq (Nat.mod (cost i) 6) (Nat.mul 3 p) then seed else 0)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        if Nat.ble (q i) (q j) then
          Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))
        else f i) e i).testBit t=true →
      ∃ j r : ℕ, seed.testBit r=true ∧ 6*(t+q i)+3*p=cost j+6*r := by
  intro q h
  induction e generalizing i t with
  | zero =>
    change (if Nat.beq (cost i % 6) (3*p) then seed else 0).testBit t=true at h
    split at h
    · next hq =>
      have he : cost i%6=3*p := Nat.eq_of_beq_eq_true hq
      refine ⟨i,t,h,?_⟩
      change 6*(t+cost i/6)+3*p=cost i+6*t
      omega
    · simp at h
  | succ e ih =>
    let g := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => if Nat.beq (Nat.mod (cost i) 6) (Nat.mul 3 p) then seed else 0)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        if Nat.ble (q i) (q j) then
          Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))
        else f i) e
    let j := i + ((1:ℕ) <<< e)
    change (if Nat.ble (q i) (q j) then g i ||| (g j <<< (q j-q i)) else g i).testBit t=true at h
    split at h
    · next hq =>
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih i t h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨a,r,hs,he⟩ := ih j _ h.2
      have hle : q i ≤ q j := Nat.le_of_ble_eq_true hq
      exact ⟨a,r,hs,by omega⟩
    · exact ih i t h

private theorem fromMask (pattern L R k bits m : ℕ) (hk : R-L ≤ 2*((1:ℕ) <<< k))
    (hL : L%2=0) (l : L ≤ m) (r : m < R) (want : pattern.testBit (m%2)=true) :
    let grid := Nat.rec (motive := fun _ => ℕ) pattern
      (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft 2 i))) k
    let mask := Nat.land grid (Nat.sub (Nat.shiftLeft 1 (Nat.sub R L)) 1)
    Nat.land mask bits = mask → bits.testBit (m-L)=true := by
  intro grid mask h
  have hit : grid.testBit (m-L)=true := tile pattern k (m-L) (by omega) (by
    rwa [show (m-L)%2=m%2 from by omega])
  have hm : mask.testBit (m-L)=true := by
    change (grid &&& (((1:ℕ) <<< (R-L))-1)).testBit (m-L)=true
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    exact ⟨hit,by omega⟩
  have hh : (mask &&& bits).testBit (m-L)=true := by rw [show mask &&& bits=mask from h];exact hm
  rw [Nat.testBit_and,Bool.and_eq_true] at hh
  exact hh.2

private theorem decodeCost (u v : ℕ) :
    let b := Nat.add (Nat.sub (u^2) (v^2)) (Nat.sub (v^2) (u^2))
    Nat.add (Nat.add (Nat.mul 3 (Nat.mul (u^2) (u^2))) (Nat.mul b b)) 2 =
      3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2 := by
  intro b
  have hb : b=((v:ℤ)^2-(u:ℤ)^2).natAbs := by
    change u^2-v^2+(v^2-u^2)=_
    rw [← Nat.cast_pow,← Nat.cast_pow]
    omega
  rw [hb]
  change 3*(u^2*u^2)+_ * _+2=_
  ring

/-- Each hit in a window gives a genuine Eisenstein norm, relatively
prime to 3. No precomputation of the bit values is trusted. -/
private theorem window (roots p pattern skips d e J b L R k : ℕ)
    (hj : J*J ≤ L) (hl : L%2=0) (hk : R-L ≤ 2*((1:ℕ) <<< k)) :
    let grow := fun (a b seed dep : ℕ) =>
      let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
        (fun k f i =>
          let j := Nat.add i (Nat.shiftLeft 1 k)
          Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) dep 0
    let base := Nat.lor (grow 3 2 1 d) (grow 3 4 2 d)
    let cost := fun i =>
      let t := Nat.shiftRight roots (Nat.mul i 16)
      let a := Nat.pow (Nat.land (Nat.shiftRight t 8) 255) 2
      let b := Nat.pow (Nat.land t 255) 2
      let h := Nat.add (Nat.sub a b) (Nat.sub b a)
      Nat.add (Nat.add (Nat.mul 3 (Nat.mul a a)) (Nat.mul h h)) 2
    let q := fun i => Nat.div (cost i) 6
    let block := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => if Nat.beq (Nat.mod (cost i) 6) (Nat.mul 3 p) then base else 0)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        if Nat.ble (q i) (q j) then
          Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))
        else f i) e 0
    let lit := Nat.shiftRight (grow 1 (Nat.mul 2 J) block b)
      (Nat.sub L (Nat.mul J J))
    let bits := Nat.lor lit (Nat.shiftRight skips L)
    let grid := Nat.rec (motive := fun _ => ℕ) pattern
      (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft 2 i))) k
    let mask := Nat.land grid (Nat.sub (Nat.shiftLeft 1 (Nat.sub R L)) 1)
    q 0=0 → Nat.land mask bits = mask →
      ∀ m : ℕ, L ≤ m → m < R → pattern.testBit (m%2)=true → skips.testBit m=false →
        ∃ u v D : ℕ, 3*(2*m+p)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  intro grow base cost q block lit bits grid mask hz h m l r want avoid
  have hit := fromMask pattern L R k bits m hk hl l r want h
  change (lit ||| (skips >>> L)).testBit (m-L)=true at hit
  rw [Nat.testBit_or,Nat.testBit_shiftRight,show L+(m-L)=m by omega,
    avoid,Bool.or_false] at hit
  change ((grow 1 (2*J) block b) >>> (L-J*J)).testBit (m-L)=true at hit
  rw [Nat.testBit_shiftRight] at hit
  obtain ⟨j,t,_,ht,he⟩ := mark 1 (2*J) block b _ hit
  obtain ⟨i,s,hs,hi⟩ := addPair cost base p e 0 t ht
  change 6*(t+q 0)+3*p=cost i+6*s at hi
  rw [hz] at hi
  obtain ⟨a,ha⟩ := axis d _ hs
  let code := Nat.shiftRight roots (Nat.mul i 16)
  let u := Nat.land (Nat.shiftRight code 8) 255
  let v := Nat.land code 255
  have hcost : cost i=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2 := decodeCost u v
  rw [hcost] at hi
  have hm : m=t+(J+j)^2 := by
    have h' : (J+j)^2=J*J+j*(1*j+2*J) := by ring
    omega
  refine ⟨u,v,a^2+3*(J+j)^2,by omega,by omega,(a:ℤ)-(J+j:ℕ),2*((J+j:ℕ):ℤ),?_⟩
  push_cast
  ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem evenWindow0 :
    ∀ m : ℕ, 0 ≤ m → m < 9000000 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x0020181c032018140f221222181a1816170c0620171e16001520092016061712161e17180c20160c011e1220021e0f20041e1502051e1504071e141e161215081618081e151c150a131e0a1e0b1e150e1400151a111e0d1e1510001c1406101e0e1e031c15161514061c140c121c1300091c1418130614120c1c0f1c001a031a121a130c13181202061a120413121208091a120a0f1a0c1a121611001118120e0118021812141210110604180518101807180818110c10000e180a1811120d180b181006001603160f16100c061610120f020f040f1409160c160f080f0a00140e0003140f100f0e0e0606140e120c1409140e0c0d000d1201120d060212041205120d0c0b1207120c020a1208120c040c100c0800100c0e0c0a03100b0006100b0609100b0c0a00000e030e0a06090e0a0c060e09020904010c090a0908020c080c040c0800070c050c0806000a0700030a060a0706060206080604000803080500050601060406020604000304030200040200000201000000
  intro m lo hi want good
  exact window roots 0 2 0x0 8 8 0 12 0 9000000 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem evenWindow1 :
    ∀ m : ℕ, 9000000 ≤ m → m < 88000000 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x1e0220241e041f12201e1e08012a022a0f2c1e0a042a1b2c052a1d2a072a1e0e1e281f18122c082a1f24182c1e101d00152c1c2a0a2a1f1e1d060b2a1e261e140d2a1d0c1e160e2a00281a2a03281e221e1a102a192a1c0006281e201e1c112a1c061d12172a132a1b28162a142a1d2409281c0c1d180c281d1e1b021c241b261b04002603261c1218280f281b081b0a0626122815281c181b0e09261c1e1a001b101a061b221a240c2618261b141b20012402241b161a0c04240f26192405241b1c1b1a1526122619000724082419061a120a2417240b241a1e190c1a1816240d24002218220e241802032218041424102413241124191206221808191e180a182009221918180e1700181015220c2217060020181c032018140f221222181a1816170c0620171e16001520092016061712161e17180c20160c011e1220021e0f20041e1502051e1504071e141e161215081618081e151c150a131e0a1e0b1e150e1400151a111e0d1e1510001c1406101e0e1e031c15161514061c140c121c1300091c1418130614120c1c0f1c001a031a121a130c13181202061a120413121208091a120a0f1a0c1a121611001118120e0118021812141210110604180518101807180818110c10000e180a1811120d180b181006001603160f16100c061610120f020f040f1409160c160f080f0a00140e0003140f100f0e0e0606140e120c1409140e0c0d000d1201120d060212041205120d0c0b1207120c020a1208120c040c100c0800100c0e0c0a03100b0006100b0609100b0c0a00000e030e0a06090e0a0c060e09020904010c090a0908020c080c040c0800070c050c0806000a0700030a060a0706060206080604000803080500050601060406020604000304030200040200000201000000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 23213124 with h|lo
  · exact window roots 0 2 0x0 9 9 2770 11 9000000 23213124 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 45239076 with h|lo
  · exact window roots 0 2 0x0 9 9 4678 11 23213124 45239076 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 75238276 with h|lo
  · exact window roots 0 2 0x0 9 9 6626 11 45239076 75238276 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 0 2 0x0 9 9 8596 11 75238276 88000000 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem evenWindow2 :
    ∀ m : ℕ, 88000000 ≤ m → m < 166000000 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x250c0634272c2236272224342618263027282726133609341436203625122402240416360c341f362408261e173625302432240a1d3619361c361a36262a0f34262425180032240e03322134241006322300123423060932251e2414252a242e153424161e34230c233025240c32213218341b34242c241a22000f32223023120130241c0230220604300530242824200730242624221232220c08301e3223180a3015320b30232a203021021b322104221218320d30212e2108231e1f300e30210a2324002e032e1030222a210e2218062e1130212c1d30211020001330092e1c3020061430221e211422241a301630193017300c2e2116200c1e2e2128002c211a0f2e032c1f00202a2126211c20121f06062c21222120122e1b2e1e2c092c1f0c1f2a152e182e20180c2c1e0220241e041f12201e1e08012a022a0f2c1e0a042a1b2c052a1d2a072a1e0e1e281f18122c082a1f24182c1e101d00152c1c2a0a2a1f1e1d060b2a1e261e140d2a1d0c1e160e2a00281a2a03281e221e1a102a192a1c0006281e201e1c112a1c061d12172a132a1b28162a142a1d2409281c0c1d180c281d1e1b021c241b261b04002603261c1218280f281b081b0a0626122815281c181b0e09261c1e1a001b101a061b221a240c2618261b141b20012402241b161a0c04240f26192405241b1c1b1a1526122619000724082419061a120a2417240b241a1e190c1a1816240d24002218220e241802032218041424102413241124191206221808191e180a182009221918180e1700181015220c2217060020181c032018140f221222181a1816170c0620171e16001520092016061712161e17180c20160c011e1220021e0f20041e1502051e1504071e141e161215081618081e151c150a131e0a1e0b1e150e1400151a111e0d1e1510001c1406101e0e1e031c15161514061c140c121c1300091c1418130614120c1c0f1c001a031a121a130c13181202061a120413121208091a120a0f1a0c1a121611001118120e0118021812141210110604180518101807180818110c10000e180a1811120d180b181006001603160f16100c061610120f020f040f1409160c160f080f0a00140e0003140f100f0e0e0606140e120c1409140e0c0d000d1201120d060212041205120d0c0b1207120c020a1208120c040c100c0800100c0e0c0a03100b0006100b0609100b0c0a00000e030e0a06090e0a0c060e09020904010c090a0908020c080c040c0800070c050c0806000a0700030a060a0706060206080604000803080500050601060406020604000304030200040200000201000000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 128187684 with h|lo
  · exact window roots 0 2 0x0 9 9 9274 11 88000000 128187684 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 0 2 0x0 9 9 11234 11 128187684 166000000 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem evenWindow3 :
    ∀ m : ℕ, 166000000 ≤ m → m < 240000000 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x093a143c253c2b242a1a2b300c3a163c273a29122a1c173c2b2a28002a34233c2806193c0f3a2936223c1a3c2a202a320038280c203c03381c3c1f3c1d3c2a2229180638123a27382a2e2a2628362a2c2a280938243a281227022704153a291e27080c38270a2930183a213a2818270e0f38292427101b3a1e3a0136292a023624382636043605362600273426060736123827142830281e083625360a36260c27320b36153828242138282a271a0d3618380e3626122500271c1e3825061b3823360034272e1036033427201136250c0634272c2236272224342618263027282726133609341436203625122402240416360c341f362408261e173625302432240a1d3619361c361a36262a0f34262425180032240e03322134241006322300123423060932251e2414252a242e153424161e34230c233025240c32213218341b34242c241a22000f32223023120130241c0230220604300530242824200730242624221232220c08301e3223180a3015320b30232a203021021b322104221218320d30212e2108231e1f300e30210a2324002e032e1030222a210e2218062e1130212c1d30211020001330092e1c3020061430221e211422241a301630193017300c2e2116200c1e2e2128002c211a0f2e032c1f00202a2126211c20121f06062c21222120122e1b2e1e2c092c1f0c1f2a152e182e20180c2c1e0220241e041f12201e1e08012a022a0f2c1e0a042a1b2c052a1d2a072a1e0e1e281f18122c082a1f24182c1e101d00152c1c2a0a2a1f1e1d060b2a1e261e140d2a1d0c1e160e2a00281a2a03281e221e1a102a192a1c0006281e201e1c112a1c061d12172a132a1b28162a142a1d2409281c0c1d180c281d1e1b021c241b261b04002603261c1218280f281b081b0a0626122815281c181b0e09261c1e1a001b101a061b221a240c2618261b141b20012402241b161a0c04240f26192405241b1c1b1a1526122619000724082419061a120a2417240b241a1e190c1a1816240d24002218220e241802032218041424102413241124191206221808191e180a182009221918180e1700181015220c2217060020181c032018140f221222181a1816170c0620171e16001520092016061712161e17180c20160c011e1220021e0f20041e1502051e1504071e141e161215081618081e151c150a131e0a1e0b1e150e1400151a111e0d1e1510001c1406101e0e1e031c15161514061c140c121c1300091c1418130614120c1c0f1c001a031a121a130c13181202061a120413121208091a120a0f1a0c1a121611001118120e0118021812141210110604180518101807180818110c10000e180a1811120d180b181006001603160f16100c061610120f020f040f1409160c160f080f0a00140e0003140f100f0e0e0606140e120c1409140e0c0d000d1201120d060212041205120d0c0b1207120c020a1208120c040c100c0800100c0e0c0a03100b0006100b0609100b0c0a00000e030e0a06090e0a0c060e09020904010c090a0908020c080c040c0800070c050c0806000a0700030a060a0706060206080604000803080500050601060406020604000304030200040200000201000000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 219928900 with h|lo
  · exact window roots 0 2 0x0 9 10 12782 11 166000000 219928900 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 0 2 0x0 9 10 14742 11 219928900 240000000 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem evenWindow4 :
    ∀ m : ℕ, 240000000 ≤ m → m < 340000000 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x17422f242d1028422f360f4019422c002d141a422e1e2c062f2a003e2a402642033e2d162f301c4225421240063e1d422c0c23421f4222422042093e2d1a2e242d3a2e362c3c15402c122d1c0c3e2b002a3e27402e2a2b062d382e3018402b3c2d200f3e2b0c2c182d22013c023c1b402440043c053c2d34123e1e402d26073c21402b122d32083c2d282a022a04273e2c1e2d2e2d2c0a3c2a082c36153e293c0b3c2a0a2a3a2b180d3c2a0e0e3c283c183e2c242a10243e2b362c30103c003a29001b3e2c2a033a2a38113c2a1429062b1e213e1e3e063a2a16263c133c290c093a143c253c2b242a1a2b300c3a163c273a29122a1c173c2b2a28002a34233c2806193c0f3a2936223c1a3c2a202a320038280c203c03381c3c1f3c1d3c2a2229180638123a27382a2e2a2628362a2c2a280938243a281227022704153a291e27080c38270a2930183a213a2818270e0f38292427101b3a1e3a0136292a023624382636043605362600273426060736123827142830281e083625360a36260c27320b36153828242138282a271a0d3618380e3626122500271c1e3825061b3823360034272e1036033427201136250c0634272c2236272224342618263027282726133609341436203625122402240416360c341f362408261e173625302432240a1d3619361c361a36262a0f34262425180032240e03322134241006322300123423060932251e2414252a242e153424161e34230c233025240c32213218341b34242c241a22000f32223023120130241c0230220604300530242824200730242624221232220c08301e3223180a3015320b30232a203021021b322104221218320d30212e2108231e1f300e30210a2324002e032e1030222a210e2218062e1130212c1d30211020001330092e1c3020061430221e211422241a301630193017300c2e2116200c1e2e2128002c211a0f2e032c1f00202a2126211c20121f06062c21222120122e1b2e1e2c092c1f0c1f2a152e182e20180c2c1e0220241e041f12201e1e08012a022a0f2c1e0a042a1b2c052a1d2a072a1e0e1e281f18122c082a1f24182c1e101d00152c1c2a0a2a1f1e1d060b2a1e261e140d2a1d0c1e160e2a00281a2a03281e221e1a102a192a1c0006281e201e1c112a1c061d12172a132a1b28162a142a1d2409281c0c1d180c281d1e1b021c241b261b04002603261c1218280f281b081b0a0626122815281c181b0e09261c1e1a001b101a061b221a240c2618261b141b20012402241b161a0c04240f26192405241b1c1b1a1526122619000724082419061a120a2417240b241a1e190c1a1816240d24002218220e241802032218041424102413241124191206221808191e180a182009221918180e1700181015220c2217060020181c032018140f221222181a1816170c0620171e16001520092016061712161e17180c20160c011e1220021e0f20041e1502051e1504071e141e161215081618081e151c150a131e0a1e0b1e150e1400151a111e0d1e1510001c1406101e0e1e031c15161514061c140c121c1300091c1418130614120c1c0f1c001a031a121a130c13181202061a120413121208091a120a0f1a0c1a121611001118120e0118021812141210110604180518101807180818110c10000e180a1811120d180b181006001603160f16100c061610120f020f040f1409160c160f080f0a00140e0003140f100f0e0e0606140e120c1409140e0c0d000d1201120d060212041205120d0c0b1207120c020a1208120c040c100c0800100c0e0c0a03100b0006100b0609100b0c0a00000e030e0a06090e0a0c060e09020904010c090a0908020c080c040c0800070c050c0806000a0700030a060a0706060206080604000803080500050601060406020604000304030200040200000201000000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 269156836 with h|lo
  · exact window roots 0 2 0x0 9 10 15382 10 240000000 269156836 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 300190276 with h|lo
  · exact window roots 0 2 0x0 9 10 16302 10 269156836 300190276 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 333135504 with h|lo
  · exact window roots 0 2 0x0 9 10 17228 10 300190276 333135504 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 0 2 0x0 9 10 18158 10 333135504 340000000 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem evenWindow5 :
    ∀ m : ℕ, 340000000 ≤ m → m < 536870912 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x104e3a3627523a3c36022a523604114e1b503848364c360839443718360a392c004c344e034c134e392e064c360e3824144e30501e503610094c394039323748164e393e371e393436140c4c2150174e393a3938324e35002d503616382a350624503842194e0f4c314e2a50350c27501a4e361a3724334c3830361c124c004a1c4e034a3512383c2f4e1d4e064a383636463548340037422e4e094a36203406154c372a1f4e204e35183622334a0c4a340c2c4e3644224e2b4e234e3448184c304c3730294e254e284e264e373c0f4a362634123736351e36281b4c3302330436400148124a0248330804480548330a362c341807482d4c363e08481e4c362e330e3542304a35243248154a0a483310363a36320b48334636383634214c2a4c0d48341e3314244c274c3148184a32000e4832063316352a344210483344320c353c11482d4a1b4a0046331a353003463424353606461348331c2f4832121e4a144809462a4a310031062e48342a214a16483320343c0c463046274a3340244a17483218310c3322324234300f4634361948333e2c481a483326311200442b48321e304403443328124630021c483004314206441d483008333a300a2948332c094431181f4833382d46332e284815462048300e33343332264822483224254823480c443010323c18463014311e2f000f442f06322a2f4230162a4630402d441b460142024232362f0c0442124432300542313c301a074231242e4208421e462746303e301c2f120a422146154424460b422e002e06312a0d42302031362a440e4218442e0c2f18313030222c42303a1042114200401b44034030262e1230382d402f3c27442b42064030282d022f1e13422d041e442d080940144224443034302c21442d0a3032302e2e1816420c402d0e2e3c29422d3e17422f242d1028422f360f4019422c002d141a422e1e2c062f2a003e2a402642033e2d162f301c4225421240063e1d422c0c23421f4222422042093e2d1a2e242d3a2e362c3c15402c122d1c0c3e2b002a3e27402e2a2b062d382e3018402b3c2d200f3e2b0c2c182d22013c023c1b402440043c053c2d34123e1e402d26073c21402b122d32083c2d282a022a04273e2c1e2d2e2d2c0a3c2a082c36153e293c0b3c2a0a2a3a2b180d3c2a0e0e3c283c183e2c242a10243e2b362c30103c003a29001b3e2c2a033a2a38113c2a1429062b1e213e1e3e063a2a16263c133c290c093a143c253c2b242a1a2b300c3a163c273a29122a1c173c2b2a28002a34233c2806193c0f3a2936223c1a3c2a202a320038280c203c03381c3c1f3c1d3c2a2229180638123a27382a2e2a2628362a2c2a280938243a281227022704153a291e27080c38270a2930183a213a2818270e0f38292427101b3a1e3a0136292a023624382636043605362600273426060736123827142830281e083625360a36260c27320b36153828242138282a271a0d3618380e3626122500271c1e3825061b3823360034272e1036033427201136250c0634272c2236272224342618263027282726133609341436203625122402240416360c341f362408261e173625302432240a1d3619361c361a36262a0f34262425180032240e03322134241006322300123423060932251e2414252a242e153424161e34230c233025240c32213218341b34242c241a22000f32223023120130241c0230220604300530242824200730242624221232220c08301e3223180a3015320b30232a203021021b322104221218320d30212e2108231e1f300e30210a2324002e032e1030222a210e2218062e1130212c1d30211020001330092e1c3020061430221e211422241a301630193017300c2e2116200c1e2e2128002c211a0f2e032c1f00202a2126211c20121f06062c21222120122e1b2e1e2c092c1f0c1f2a152e182e20180c2c1e0220241e041f12201e1e08012a022a0f2c1e0a042a1b2c052a1d2a072a1e0e1e281f18122c082a1f24182c1e101d00152c1c2a0a2a1f1e1d060b2a1e261e140d2a1d0c1e160e2a00281a2a03281e221e1a102a192a1c0006281e201e1c112a1c061d12172a132a1b28162a142a1d2409281c0c1d180c281d1e1b021c241b261b04002603261c1218280f281b081b0a0626122815281c181b0e09261c1e1a001b101a061b221a240c2618261b141b20012402241b161a0c04240f26192405241b1c1b1a1526122619000724082419061a120a2417240b241a1e190c1a1816240d24002218220e241802032218041424102413241124191206221808191e180a182009221918180e1700181015220c2217060020181c032018140f221222181a1816170c0620171e16001520092016061712161e17180c20160c011e1220021e0f20041e1502051e1504071e141e161215081618081e151c150a131e0a1e0b1e150e1400151a111e0d1e1510001c1406101e0e1e031c15161514061c140c121c1300091c1418130614120c1c0f1c001a031a121a130c13181202061a120413121208091a120a0f1a0c1a121611001118120e0118021812141210110604180518101807180818110c10000e180a1811120d180b181006001603160f16100c061610120f020f040f1409160c160f080f0a00140e0003140f100f0e0e0606140e120c1409140e0c0d000d1201120d060212041205120d0c0b1207120c020a1208120c040c100c0800100c0e0c0a03100b0006100b0609100b0c0a00000e030e0a06090e0a0c060e09020904010c090a0908020c080c040c0800070c050c0806000a0700030a060a0706060206080604000803080500050601060406020604000304030200040200000201000000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 371949796 with h|lo
  · exact window roots 0 2 0x0 9 10 18262 10 340000000 371949796 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 405619600 with h|lo
  · exact window roots 0 2 0x0 9 10 19116 10 371949796 405619600 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 441084004 with h|lo
  · exact window roots 0 2 0x0 9 10 19978 10 405619600 441084004 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 478296900 with h|lo
  · exact window roots 0 2 0x0 9 10 20846 10 441084004 478296900 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 517289536 with h|lo
  · exact window roots 0 2 0x0 9 10 21720 10 478296900 517289536 25
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 0 2 0x0 9 10 22600 10 517289536 536870912 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow0 :
    ∀ m : ℕ, 0 ≤ m → m < 4194304 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x09251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 8 8 0 11 0 4194304 21
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow1 :
    ∀ m : ℕ, 4194304 ≤ m → m < 30000000 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x072d21291f2d2117122f082d1b2f200f21190a2d152f1f030b2d182f2125211d2123211f1f090d2d1d2d20150e2d002b2027032b1c2d1e2b102d1f0f062b112d1e01201b1e051a2d132d1e072021092b192d142d1f27172d162d1f151e291e0b0c2b1e0d1b2b00291f1b1d031e1103290f2b1f211e1306291d091e25122b182b1d2709291e17152b1e231e191d0f1b291c031e1f1e1d0c291c271c09012702271d150f290427052718291d2107271c0f122908271d1b1b0115291b051a271b070a270b2719271b0b1c151c210d271b0d00250e2703251c1b1b2317271a0310271b11062516271127142713271b131a0909251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 13749264 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 9 1660 11 4194304 13749264 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 9 3508 11 13749264 30000000 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow2 :
    ∀ m : ℕ, 30000000 ≤ m → m < 60000000 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x25030935272f271d24352137250926151537271f0c352533272b27231837272927251e37250f1b370f35261b0133023324010433240505332407262d07332135123525150833240b23332621240d0a33262724310b33153522331e352411252d251b0d33183523031b3524130e33242f2309003103312521103325272033241706311133230f24191f3313330931242b220314332131241d1d332429163322090c31241f1c33232d173323151a331933242524230f31002f220f032f212f222d231b2101062f21051e31210712312327092f23212215210b1531210d1b310c2f18312111221b2003202d1e2f2227212b012d0f2f2113022d042d20092221052d072d21291f2d2117122f082d1b2f200f21190a2d152f1f030b2d182f2125211d2123211f1f090d2d1d2d20150e2d002b2027032b1c2d1e2b102d1f0f062b112d1e01201b1e051a2d132d1e072021092b192d142d1f27172d162d1f151e291e0b0c2b1e0d1b2b00291f1b1d031e1103290f2b1f211e1306291d091e25122b182b1d2709291e17152b1e231e191d0f1b291c031e1f1e1d0c291c271c09012702271d150f290427052718291d2107271c0f122908271d1b1b0115291b051a271b070a270b2719271b0b1c151c210d271b0d00250e2703251c1b1b2317271a0310271b11062516271127142713271b131a0909251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 53816896 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 9 5288 11 30000000 53816896 24
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 9 7196 11 53816896 60000000 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow3 :
    ∀ m : ℕ, 60000000 ≤ m → m < 117000000 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x21472f093017244731211645322d0c433233174530192b452f0f2d430f4319453127301d1a4531392945303d2e03004103412f152f3f301f284512431c452e0906411d45312d3133303b26451f4509412d412545204530232e0f2345224515432e3f2f1b30252a430c4130372d01302918432d052e152d0730350f41302b3031302f2d0b2f2127432d0d013f1b43023f2f39043f053f12412a412c3f073f2e1b2d111e43083f24432d3d21432f272d130a3f2c0315410b3f2f332b3f2e392c092f2d2d170d3f2e212d3b0e3f18412d1927412c0f103f003d1b41113f2e27033d293f2d1d2e332b032441063d1e412c152e2d2d1f133f21412b092d37283f093d143f2a3d2c392d232d352b0f0c3d163f2d252c1b173f263f2a012d312d29253f0f3d2a05193f2d2f2d2b2a3b2a072b152b391a3f003b033b2a0b233f1c3f2c21223f1d3f2a0d063b123d203f1f3f273d2c33093b2b1b2a112c27153d2a1329032c2d0c3b290929392a37243d183d2a172b212b33273b0f3b2a19290f01391b3d0239213d04392a35283905391e3d2b272b2d123b073928032a1d0839291528092a1f0a390b39153b243b2a312a230d39280f2a2f26392a250e39183b291b2a2b2a292933213b2701273727051b3b253910390037270703371e3b281511390637270b2921270d133909372833273523391439292d29272711281b22390c37163926032713173926092039193924371f390f371a39282127171d391c390035282d03352719260f2731063528271237263325030935272f271d24352137250926151537271f0c352533272b27231837272927251e37250f1b370f35261b0133023324010433240505332407262d07332135123525150833240b23332621240d0a33262724310b33153522331e352411252d251b0d33183523031b3524130e33242f2309003103312521103325272033241706311133230f24191f3313330931242b220314332131241d1d332429163322090c31241f1c33232d173323151a331933242524230f31002f220f032f212f222d231b2101062f21051e31210712312327092f23212215210b1531210d1b310c2f18312111221b2003202d1e2f2227212b012d0f2f2113022d042d20092221052d072d21291f2d2117122f082d1b2f200f21190a2d152f1f030b2d182f2125211d2123211f1f090d2d1d2d20150e2d002b2027032b1c2d1e2b102d1f0f062b112d1e01201b1e051a2d132d1e072021092b192d142d1f27172d162d1f151e291e0b0c2b1e0d1b2b00291f1b1d031e1103290f2b1f211e1306291d091e25122b182b1d2709291e17152b1e231e191d0f1b291c031e1f1e1d0c291c271c09012702271d150f290427052718291d2107271c0f122908271d1b1b0115291b051a271b070a270b2719271b0b1c151c210d271b0d00250e2703251c1b1b2317271a0310271b11062516271127142713271b131a0909251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 72386064 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 10 7484 10 60000000 72386064 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 86378436 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 10 8270 10 72386064 86378436 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 102010000 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 10 9076 10 86378436 102010000 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 9 10 9900 10 102010000 117000000 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow4 :
    ∀ m : ℕ, 117000000 ≤ m → m < 301000000 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x2c092f2d2d170d3f2e212d3b0e3f18412d1927412c0f103f003d1b41113f2e27033d293f2d1d2e332b032441063d1e412c152e2d2d1f133f21412b092d37283f093d143f2a3d2c392d232d352b0f0c3d163f2d252c1b173f263f2a012d312d29253f0f3d2a05193f2d2f2d2b2a3b2a072b152b391a3f003b033b2a0b233f1c3f2c21223f1d3f2a0d063b123d203f1f3f273d2c33093b2b1b2a112c27153d2a1329032c2d0c3b290929392a37243d183d2a172b212b33273b0f3b2a19290f01391b3d0239213d04392a35283905391e3d2b272b2d123b073928032a1d0839291528092a1f0a390b39153b243b2a312a230d39280f2a2f26392a250e39183b291b2a2b2a292933213b2701273727051b3b253910390037270703371e3b281511390637270b2921270d133909372833273523391439292d29272711281b22390c37163926032713173926092039193924371f390f371a39282127171d391c390035282d03352719260f2731063528271237263325030935272f271d24352137250926151537271f0c352533272b27231837272927251e37250f1b370f35261b0133023324010433240505332407262d07332135123525150833240b23332621240d0a33262724310b33153522331e352411252d251b0d33183523031b3524130e33242f2309003103312521103325272033241706311133230f24191f3313330931242b220314332131241d1d332429163322090c31241f1c33232d173323151a331933242524230f31002f220f032f212f222d231b2101062f21051e31210712312327092f23212215210b1531210d1b310c2f18312111221b2003202d1e2f2227212b012d0f2f2113022d042d20092221052d072d21291f2d2117122f082d1b2f200f21190a2d152f1f030b2d182f2125211d2123211f1f090d2d1d2d20150e2d002b2027032b1c2d1e2b102d1f0f062b112d1e01201b1e051a2d132d1e072021092b192d142d1f27172d162d1f151e291e0b0c2b1e0d1b2b00291f1b1d031e1103290f2b1f211e1306291d091e25122b182b1d2709291e17152b1e231e191d0f1b291c031e1f1e1d0c291c271c09012702271d150f290427052718291d2107271c0f122908271d1b1b0115291b051a271b070a270b2719271b0b1c151c210d271b0d00250e2703251c1b1b2317271a0310271b11062516271127142713271b131a0909251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 122456356 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 10554 9 117000000 122456356 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 128187684 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 10810 9 122456356 128187684 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 134189056 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 11072 9 128187684 134189056 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 140469904 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 11340 9 134189056 140469904 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 146991376 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 11612 9 140469904 146991376 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 153809604 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 11890 9 146991376 153809604 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 160934596 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 12174 9 153809604 160934596 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 168324676 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 12462 9 160934596 168324676 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 176039824 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 12756 9 168324676 176039824 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 184036356 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 13054 9 176039824 184036356 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 192376900 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 13358 9 184036356 192376900 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 201015684 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 13666 9 192376900 201015684 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 209960100 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 13978 9 201015684 209960100 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 219217636 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 14294 9 209960100 219217636 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 228795876 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 14614 9 219217636 228795876 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 238702500 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 14938 9 228795876 238702500 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 248945284 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 15266 9 238702500 248945284 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 259532100 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 15598 9 248945284 259532100 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 270470916 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 15934 9 259532100 270470916 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 281769796 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 16274 9 270470916 281769796 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 293436900 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 16618 9 281769796 293436900 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 16964 9 293436900 301000000 22
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow5 :
    ∀ m : ℕ, 301000000 ≤ m → m < 426000000 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x313f13453227301330411e4714452f030943274732392c4521472f093017244731211645322d0c433233174530192b452f0f2d430f4319453127301d1a4531392945303d2e03004103412f152f3f301f284512431c452e0906411d45312d3133303b26451f4509412d412545204530232e0f2345224515432e3f2f1b30252a430c4130372d01302918432d052e152d0730350f41302b3031302f2d0b2f2127432d0d013f1b43023f2f39043f053f12412a412c3f073f2e1b2d111e43083f24432d3d21432f272d130a3f2c0315410b3f2f332b3f2e392c092f2d2d170d3f2e212d3b0e3f18412d1927412c0f103f003d1b41113f2e27033d293f2d1d2e332b032441063d1e412c152e2d2d1f133f21412b092d37283f093d143f2a3d2c392d232d352b0f0c3d163f2d252c1b173f263f2a012d312d29253f0f3d2a05193f2d2f2d2b2a3b2a072b152b391a3f003b033b2a0b233f1c3f2c21223f1d3f2a0d063b123d203f1f3f273d2c33093b2b1b2a112c27153d2a1329032c2d0c3b290929392a37243d183d2a172b212b33273b0f3b2a19290f01391b3d0239213d04392a35283905391e3d2b272b2d123b073928032a1d0839291528092a1f0a390b39153b243b2a312a230d39280f2a2f26392a250e39183b291b2a2b2a292933213b2701273727051b3b253910390037270703371e3b281511390637270b2921270d133909372833273523391439292d29272711281b22390c37163926032713173926092039193924371f390f371a39282127171d391c390035282d03352719260f2731063528271237263325030935272f271d24352137250926151537271f0c352533272b27231837272927251e37250f1b370f35261b0133023324010433240505332407262d07332135123525150833240b23332621240d0a33262724310b33153522331e352411252d251b0d33183523031b3524130e33242f2309003103312521103325272033241706311133230f24191f3313330931242b220314332131241d1d332429163322090c31241f1c33232d173323151a331933242524230f31002f220f032f212f222d231b2101062f21051e31210712312327092f23212215210b1531210d1b310c2f18312111221b2003202d1e2f2227212b012d0f2f2113022d042d20092221052d072d21291f2d2117122f082d1b2f200f21190a2d152f1f030b2d182f2125211d2123211f1f090d2d1d2d20150e2d002b2027032b1c2d1e2b102d1f0f062b112d1e01201b1e051a2d132d1e072021092b192d142d1f27172d162d1f151e291e0b0c2b1e0d1b2b00291f1b1d031e1103290f2b1f211e1306291d091e25122b182b1d2709291e17152b1e231e191d0f1b291c031e1f1e1d0c291c271c09012702271d150f290427052718291d2107271c0f122908271d1b1b0115291b051a271b070a270b2719271b0b1c151c210d271b0d00250e2703251c1b1b2317271a0310271b11062516271127142713271b131a0909251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 312370276 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 17162 9 301000000 312370276 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 324072004 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 17490 9 312370276 324072004 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 336135556 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 17822 9 324072004 336135556 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 348494224 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 18156 9 336135556 348494224 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 361228036 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 18494 9 348494224 361228036 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 374267716 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 18834 9 361228036 374267716 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 387696100 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 19178 9 374267716 387696100 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 401441296 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 19524 9 387696100 401441296 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 415588996 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 19874 9 401441296 415588996 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 20226 9 415588996 426000000 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem oddWindow6 :
    ∀ m : ℕ, 426000000 ≤ m → m < 536870912 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let roots : ℕ := 0x214d0c493305174b33072a4d362b3521244d330b274d2f4b3347330d0f49194b3445363d362f1a4b341b363b36312e4b331136373635004712493527034733131c4b30490647353f1d4b32032c4b09473209331734211f4b2b4b1549204b352d33190c47294b224b320f284b35393245234b3343264b254b35331849343f3047331d0f4734272d4931033215331f334131451b49310901450245124704450545342d34390745332308451e492a49310f3433321b33250a4515470b45333d214927492d47244930010d452f45332931153005333b30070e451847323f332b32213043300b1045300d3337332f2e453335333111451b470043311b2a47034330110643313f13453227301330411e4714452f030943274732392c4521472f093017244731211645322d0c433233174530192b452f0f2d430f4319453127301d1a4531392945303d2e03004103412f152f3f301f284512431c452e0906411d45312d3133303b26451f4509412d412545204530232e0f2345224515432e3f2f1b30252a430c4130372d01302918432d052e152d0730350f41302b3031302f2d0b2f2127432d0d013f1b43023f2f39043f053f12412a412c3f073f2e1b2d111e43083f24432d3d21432f272d130a3f2c0315410b3f2f332b3f2e392c092f2d2d170d3f2e212d3b0e3f18412d1927412c0f103f003d1b41113f2e27033d293f2d1d2e332b032441063d1e412c152e2d2d1f133f21412b092d37283f093d143f2a3d2c392d232d352b0f0c3d163f2d252c1b173f263f2a012d312d29253f0f3d2a05193f2d2f2d2b2a3b2a072b152b391a3f003b033b2a0b233f1c3f2c21223f1d3f2a0d063b123d203f1f3f273d2c33093b2b1b2a112c27153d2a1329032c2d0c3b290929392a37243d183d2a172b212b33273b0f3b2a19290f01391b3d0239213d04392a35283905391e3d2b272b2d123b073928032a1d0839291528092a1f0a390b39153b243b2a312a230d39280f2a2f26392a250e39183b291b2a2b2a292933213b2701273727051b3b253910390037270703371e3b281511390637270b2921270d133909372833273523391439292d29272711281b22390c37163926032713173926092039193924371f390f371a39282127171d391c390035282d03352719260f2731063528271237263325030935272f271d24352137250926151537271f0c352533272b27231837272927251e37250f1b370f35261b0133023324010433240505332407262d07332135123525150833240b23332621240d0a33262724310b33153522331e352411252d251b0d33183523031b3524130e33242f2309003103312521103325272033241706311133230f24191f3313330931242b220314332131241d1d332429163322090c31241f1c33232d173323151a331933242524230f31002f220f032f212f222d231b2101062f21051e31210712312327092f23212215210b1531210d1b310c2f18312111221b2003202d1e2f2227212b012d0f2f2113022d042d20092221052d072d21291f2d2117122f082d1b2f200f21190a2d152f1f030b2d182f2125211d2123211f1f090d2d1d2d20150e2d002b2027032b1c2d1e2b102d1f0f062b112d1e01201b1e051a2d132d1e072021092b192d142d1f27172d162d1f151e291e0b0c2b1e0d1b2b00291f1b1d031e1103290f2b1f211e1306291d091e25122b182b1d2709291e17152b1e231e191d0f1b291c031e1f1e1d0c291c271c09012702271d150f290427052718291d2107271c0f122908271d1b1b0115291b051a271b070a270b2719271b0b1c151c210d271b0d00250e2703251c1b1b2317271a0310271b11062516271127142713271b131a0909251b1f1b1718251b1d1b191a0f0c2519031a210023032319090f2515251a1506231823122519211a1b190f09231801180518070c231915180b15230121191b0221180d172104210f23181f052112231703072118111621181d0821181317090a21181918170b2114210d21170f1603001f13210e21031f11211021171b1609061f151f1715091f1501160f161b1505151d15070c1f121f001d16150f1f031d150b150d061d140315191511091d15171513141b121d14090c1d0f1d011b131b021b1303140f041b051b1415071b1309081b111b0a1b101b12010b1b130f121912050e1b0d1b13150019120703191217120b0619120d11031213121109190f1911090c190017111503171003110f06170f171015100909170c170f01100f01150f0502150f0704150e1505150f130f0b07150d150f110f0d08150e030b150a1500130e0903130e0f0d0306130c1309130d090d0f00110c110c0103110c050c07061109110c0d0c0b0b030b0f010f020f0a0f0b09040f050f0a03080f070f0a09000d090d0901030d0905060d090b09070803000b030b0809060b07030709010902090601050904090607060500070503030704030005030503010203010300010000
  intro m lo hi want good
  rcases Nat.lt_or_ge m 439489296 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 20452 9 426000000 439489296 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 453349264 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 20780 9 439489296 453349264 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 467510884 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 21110 9 453349264 467510884 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 482065936 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 21444 9 467510884 482065936 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 496933264 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 21780 9 482065936 496933264 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 512116900 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 22118 9 496933264 512116900 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  rcases Nat.lt_or_ge m 527712784 with h|lo
  · exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 22460 9 512116900 527712784 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo h want good
  exact window roots 1 3 0x800000000000000000000000000000000000000000000000000000080000000008000000088 10 10 22804 9 527712784 536870912 23
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        m lo hi want good

private theorem evenFull :
    ∀ m : ℕ, 0 ≤ m → m < 536870912 → (2:ℕ).testBit (m%2)=true →
      (0x0:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+0)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  intro m lo hi want avoid
  rcases Nat.lt_or_ge m 9000000 with h|lo
  · exact evenWindow0 m lo h want avoid
  rcases Nat.lt_or_ge m 88000000 with h|lo
  · exact evenWindow1 m lo h want avoid
  rcases Nat.lt_or_ge m 166000000 with h|lo
  · exact evenWindow2 m lo h want avoid
  rcases Nat.lt_or_ge m 240000000 with h|lo
  · exact evenWindow3 m lo h want avoid
  rcases Nat.lt_or_ge m 340000000 with h|lo
  · exact evenWindow4 m lo h want avoid
  exact evenWindow5 m lo hi want avoid

private theorem oddFull :
    ∀ m : ℕ, 0 ≤ m → m < 536870912 → (3:ℕ).testBit (m%2)=true →
      (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false → ∃ u v D : ℕ, 3*(2*m+1)=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
          D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  intro m lo hi want avoid
  rcases Nat.lt_or_ge m 4194304 with h|lo
  · exact oddWindow0 m lo h want avoid
  rcases Nat.lt_or_ge m 30000000 with h|lo
  · exact oddWindow1 m lo h want avoid
  rcases Nat.lt_or_ge m 60000000 with h|lo
  · exact oddWindow2 m lo h want avoid
  rcases Nat.lt_or_ge m 117000000 with h|lo
  · exact oddWindow3 m lo h want avoid
  rcases Nat.lt_or_ge m 301000000 with h|lo
  · exact oddWindow4 m lo h want avoid
  rcases Nat.lt_or_ge m 426000000 with h|lo
  · exact oddWindow5 m lo h want avoid
  exact oddWindow6 m lo hi want avoid

/-- The kernel checked 68 consecutive windows for n=2m+p.
The even-input windows need just the odd positions of m. -/
theorem throughPrimitive (n : ℕ) (hi : n < 1073741824) (hn : ¬4 ∣ n)
    (h : n ∉ ({7,15,79,159,599} : Finset ℕ)) :
    ∃ u v D : ℕ, 3*n=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧
      D%3=1 ∧ ∃ x y : ℤ, x^2+x*y+y^2=(D:ℤ) := by
  let m := n/2
  have hm : m < 536870912 := by unfold m;omega
  rcases (by omega : n%2=0 ∨ n%2=1) with h0|h1
  · have e : n=2*m+0 := by unfold m;omega
    have ht : (2:ℕ).testBit (m%2)=true := by
      rw [show m%2=1 by omega]
      decide
    rw [e]
    exact evenFull m (Nat.zero_le _) hm ht (by simp)
  · have e : n=2*m+1 := by unfold m;omega
    have ht : (3:ℕ).testBit (m%2)=true := by
      rcases (by omega : m%2=0 ∨ m%2=1) with hh|hh <;> rw [hh] <;> decide
    have hx : (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ).testBit m=false := by
      have mask : (0x800000000000000000000000000000000000000000000000000000080000000008000000088:ℕ) =
          2^3 ||| 2^7 ||| 2^39 ||| 2^79 ||| 2^299 := by decide +kernel
      rw [mask]
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not]
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      omega
    rw [e]
    exact oddFull m (Nat.zero_le _) hm ht hx

/-- On every ray 4^k*m from the checked primitive range, not only is
there a representation, we determine exactly whether 3 divides the
sum of the final three coordinates in *every* representation. -/
theorem classify (m k : ℕ) (hi : m < 1073741824) (hm : ¬4 ∣ m) :
    0 < a (4^k*m) ∧
    ((∀ w x y z : ℤ, P (4^k*m) w x y z → 3 ∣ x+y+z) ↔
      m ∈ ({7,15,79,159,599} : Finset ℕ)) := by
  have he := powers4 m k
  have hc := (he.2.symm.trans (unit_iff _))
  by_cases h : m ∈ ({7,15,79,159,599} : Finset ℕ)
  · refine ⟨he.1.mpr (five_good _ h),fun _ => h,?_⟩
    intro _ w x y z hp
    by_contra hh
    exact five_only m h (hc.mpr ⟨w,x,y,z,hp,hh⟩)
  · obtain ⟨u,v,r,s,heq,hd⟩ := (unit_transfer m).mp (throughPrimitive m hi hm h)
    refine ⟨he.1.mpr ((quartic m).mpr ⟨u,v,r,s,heq⟩),?_,fun hin => (h hin).elim⟩
    intro hall
    obtain ⟨w,x,y,z,hp,hs⟩ := hc.mp ⟨u,v,r,s,heq,hd⟩
    exact (hs (hall w x y z hp)).elim

theorem through (n : ℕ) (hi : n < 1073741824) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n=0
    · subst n;exact (quartic _).mpr ⟨0,0,0,0,by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      exact (four_iff m).mpr (ih m (by omega) (by omega))
    simpa using (classify n 0 hi h4).1

/- A quantitative obstruction to a constant search box.

All possible bounds on the two roots really occur. The inputs below
are represented and are 2 mod 4, so dividing out powers of 4 cannot
remove this obstruction. -/

open Polynomial in
private theorem diagonal_mod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (k c : ℕ) :
    ∃ r s : ℕ, c+2*(r^2+3*s^2) ≡ k [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have nz (t : ℕ) (ht : 0 < t) (hs : t < p) : (t : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ht hs
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast nz 3 (by decide) hp3
  let d : ZMod p := (k-c)/2
  have odd : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨x,y,he⟩ := FiniteField.exists_root_sum_quadratic
    (f:=(X:(ZMod p)[X])^2-C d) (g:=C 3*X^2)
    (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow 2 h3)
    (by rw [ZMod.card,odd])
  simp only [eval_sub,eval_C,eval_mul,eval_pow,eval_X] at he
  refine ⟨x.val,y.val,(ZMod.natCast_eq_natCast_iff _ _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have hh : 2*d=(k:ZMod p)-c := by unfold d; exact mul_div_cancel₀ _ h2
  linear_combination 2*he+hh

/-- Represent the desired residue modulo p, but deliberately miss the
lift modulo p². Changing both arguments by a factor 1+p suffices. -/
private theorem miss_lift {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {k c : ℕ} (hk : k < c) (hc : c < p) :
    ∃ r s : ℕ, c+2*(r^2+3*s^2) ≡ k [MOD p] ∧
      ¬ c+2*(r^2+3*s^2) ≡ k [MOD p^2] := by
  obtain ⟨r,s,h⟩ := diagonal_mod hp hp3 k c
  by_cases hd : c+2*(r^2+3*s^2) ≡ k [MOD p^2]
  · let e := 2*(r^2+3*s^2)
    have hn : ¬p ∣ e := by
      intro he
      have hh : c ≡ k [MOD p] := (Nat.left_modEq_add_iff.mpr he).trans h
      exact hk.ne (hh.eq_of_lt_of_lt hc (hk.trans hc)).symm
    have ht : ¬p ∣ p+2 := by
      intro ht
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
        ((Nat.dvd_add_right (dvd_refl p)).mp ht)
    refine ⟨(1+p)*r,(1+p)*s,?_⟩
    rw [show c+2*(((1+p)*r)^2+3*((1+p)*s)^2)=c+e+p*(e*(p+2)) by unfold e;ring]
    refine ⟨(Nat.left_modEq_add_iff.mpr (dvd_mul_right p (e*(p+2)))).symm.trans h,?_⟩
    intro bad
    have he : p^2 ∣ p*(e*(p+2)) := Nat.left_modEq_add_iff.mp (hd.trans bad.symm)
    rw [sq,Nat.mul_dvd_mul_iff_left hp.pos] at he
    exact (hp.dvd_mul.mp he).elim hn ht
  · exact ⟨r,s,h,hd⟩

/-- Simultaneously spoil every smaller offset. Keep an entire
progression for each variable, so that the final n can be arbitrarily
large. The first two congruences ensure the correct residues at 2 and 3. -/
private theorem avoid_offsets (c w K : ℕ) (le : K ≤ c) :
    ∃ m R S : ℕ, 0 < m ∧ ∀ r s : ℕ, r ≡ R [MOD m] → s ≡ S [MOD m] →
      r ≡ 4*w+3 [MOD 6] ∧ s ≡ 0 [MOD 6] ∧
      ∀ k : ℕ, k < K → ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ 3 < p ∧
        c+2*(r^2+3*s^2) ≡ k [MOD p] ∧ ¬ c+2*(r^2+3*s^2) ≡ k [MOD p^2] := by
  induction K with
  | zero =>
    exact ⟨6,4*w+3,0,by decide,fun _ _ hr hs => ⟨hr,hs,by intros;omega⟩⟩
  | succ K ih =>
    obtain ⟨m,R,S,hm,old⟩ := ih (by omega)
    obtain ⟨p,hp,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq
      (m+c+3) (q:=3) (a:=2) (by decide) (by decide)
    obtain ⟨i,j,lo,hi⟩ := miss_lift prime (by omega) (k:=K) (c:=c) le (by omega)
    have co : m.Coprime (p^2) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm,prime.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt hm (by omega)
    obtain ⟨x,hx,hxi⟩ := Nat.chineseRemainder co R i
    obtain ⟨y,hy,hyj⟩ := Nat.chineseRemainder co S j
    refine ⟨m*p^2,x,y,Nat.mul_pos hm (pow_pos prime.pos 2),?_⟩
    intro r s hr hs
    obtain ⟨hrm,hrp⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr hr
    obtain ⟨hsm,hsp⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr hs
    obtain ⟨h1,h2,h3⟩ := old r s (hrm.trans hx) (hsm.trans hy)
    refine ⟨h1,h2,?_⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · exact h3 k lt
    · have he : c+2*(r^2+3*s^2) ≡ c+2*(i^2+3*j^2) [MOD p^2] :=
        ((((hrp.trans hxi).pow 2).add (((hsp.trans hyj).pow 2).mul_left 3)).mul_left 2).add_left c
      exact ⟨p,prime,res,by omega,(he.of_dvd (by rw [sq];exact dvd_mul_right p p)).trans lo,
        fun bad => hi (he.symm.trans bad)⟩

private theorem obstruct {p k D : ℕ} (hp : p.Prime) (hlarge : 3 < p)
    (h₁ : k+2*D ≡ k [MOD p]) (h₂ : ¬ k+2*D ≡ k [MOD p^2])
    (he : Even (D.factorization p)) : False := by
  have h := Nat.left_modEq_add_iff.mp h₁.symm
  obtain ⟨b,rfl⟩ := (hp.dvd_mul.mp h).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hb : ¬p ∣ b := by
    rintro ⟨q,rfl⟩
    apply h₂
    exact (Nat.left_modEq_add_iff.mpr ⟨2*q,by ring⟩).symm
  have hb0 : b ≠ 0 := by intro hz; apply hb; rw [hz]; exact dvd_zero _
  rw [Nat.factorization_mul hp.ne_zero hb0,Finsupp.add_apply,hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hb] at he
  obtain ⟨t,ht⟩ := he
  omega

private theorem cost_lt (u v T : ℕ) (hu : u < T) (hv : v < T) :
    3*u^4 + ((v:ℤ)^2-(u:ℤ)^2).natAbs^2 < 4*T^4 := by
  have h1 : (u:ℤ)^2 < (T:ℤ)^2 := by exact_mod_cast Nat.pow_lt_pow_left hu (by decide : 2≠0)
  have h2 : (v:ℤ)^2 < (T:ℤ)^2 := by exact_mod_cast Nat.pow_lt_pow_left hv (by decide : 2≠0)
  have h3 : (u:ℤ)^4 < (T:ℤ)^4 := by exact_mod_cast Nat.pow_lt_pow_left hu (by decide : 4≠0)
  apply Int.ofNat_lt.mp
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Int.natAbs_sq]
  nlinarith [mul_pos (show 0 < (T:ℤ)^2-((v:ℤ)^2-(u:ℤ)^2) by nlinarith)
    (show 0 < (T:ℤ)^2+((v:ℤ)^2-(u:ℤ)^2) by nlinarith)]

/-- For every T, arbitrarily large represented inputs n≡2 mod 4 have
least possible max(u,v) exactly T, where w=u² and w+x+y+z=v².
In particular no fixed list of root pairs suffices, even after removing
all multiples of four from the universal representation problem. -/
theorem exactCap (T B : ℕ) :
    ∃ n > B, n%4=2 ∧ 0 < a n ∧
      (∃ x y z : ℤ, (n:ℤ)=(T:ℤ)^4+x^2+y^2+z^2 ∧ x+y+z=0-(T:ℤ)^2) ∧
      ∀ u v : ℕ, (∃ x y z : ℤ,
        (n:ℤ)=(u:ℤ)^4+x^2+y^2+z^2 ∧ x+y+z=(v:ℤ)^2-(u:ℤ)^2) → T ≤ max u v := by
  obtain ⟨m,R,S,hm,ha⟩ := avoid_offsets (4*T^4) (T^2) (4*T^4) le_rfl
  let r := m*(3*B+3)+R
  have hrl : 3*B+3 ≤ r := by
    unfold r
    exact (Nat.le_mul_of_pos_left _ hm).trans (Nat.le_add_right _ _)
  obtain ⟨hr,hs,avoid⟩ := ha r S Nat.ModEq.modulus_mul_add (Nat.ModEq.refl _)
  have hr3 : r ≡ T^2 [MOD 3] :=
    (hr.of_dvd (by decide : 3 ∣ 6)).trans (by unfold Nat.ModEq;omega)
  have hd : 3 ∣ 4*T^4+2*(r^2+3*S^2) := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine ((((hr3.pow 2).add_right (3*S^2)).mul_left 2).add_left (4*T^4)).trans ?_
    exact Nat.modEq_zero_iff_dvd.mpr ⟨2*(T^4+S^2),by ring⟩
  obtain ⟨n,hn⟩ := hd
  have hnb : B < n := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r
    omega
  have hn4 : n%4=2 := by
    have h1 : r ≡ 1 [MOD 2] :=
      (hr.of_dvd (by decide : 2 ∣ 6)).trans (by unfold Nat.ModEq;omega)
    have h2 : S ≡ 0 [MOD 2] := hs.of_dvd (by decide)
    have h3 : r^2%2=1 := h1.pow 2
    have h4 : S^2%2=0 := h2.pow 2
    omega
  have good := (fixedPair n T 0).mpr (by
    refine ⟨r^2+3*S^2,?_,(r:ℤ)-S,2*(S:ℤ),?_⟩
    · apply Int.ofNat_inj.mp
      rw [← hn]
      push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [Int.natAbs_sq]
      push_cast
      ring
    · push_cast
      ring)
  refine ⟨n,hnb,hn4,(witness n).mpr ⟨T,0,good⟩,by simpa using good,?_⟩
  intro u v h
  by_contra! hlt
  obtain ⟨D,hD,hrep⟩ := (fixedPair n u v).mp h
  obtain ⟨p,hp,h3,hp3,lo,hi⟩ := avoid _ (cost_lt u v T
    (lt_of_le_of_lt (le_max_left _ _) hlt) (lt_of_le_of_lt (le_max_right _ _) hlt))
  rw [hn,hD] at lo hi
  exact obstruct hp hp3 lo hi (parity_of_norm D hrep p hp h3)

/- Adapted from @Deldor14’s QuarticWindow.mask_crt. The residues are arbitrary
and the primes need only exceed 3. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a069137.R1.H2.R1.H1.lean#L713-L738 (via LTS Wiki)
private theorem compatible (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 5 ≤ q) (M : ℕ) (res : ℕ → ℕ) :
    ∃ b < 6*(∏ q ∈ T,q), b ≡ M [MOD 6] ∧ ∀ q ∈ T, b ≡ res q [MOD q] := by
  classical
  let Q := ∏ q ∈ T,q
  have n0 : ∀ q ∈ T, q≠0 := fun q h => (hT q h).1.ne_zero
  have pos : 0 < Q := Finset.prod_pos (fun q h => (hT q h).1.pos)
  have pair : Set.Pairwise (↑T : Set ℕ) (fun i j => Nat.Coprime i j) := by
    intro i hi j hj ne
    apply (hT i hi).1.coprime_iff_not_dvd.mpr
    intro d
    exact ne (((hT j hj).1.eq_one_or_self_of_dvd i d).resolve_left (hT i hi).1.ne_one)
  let c := Nat.chineseRemainderOfFinset res id T n0 pair
  have c6 : Nat.Coprime 6 Q := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.symm
    apply (hT q hq).1.coprime_iff_not_dvd.mpr
    intro d
    have h5 := (hT q hq).2
    have dvd : q ∣ 2*3 := d
    rcases (hT q hq).1.dvd_mul.mp dvd with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  let b := Nat.chineseRemainder c6 M c.val
  refine ⟨b.val,Nat.chineseRemainder_lt_mul c6 _ _ (by decide) pos.ne',b.property.1,?_⟩
  intro q hq
  have dvdQ : q ∣ Q := Finset.dvd_prod_of_mem id hq
  exact (b.property.2.of_dvd dvdQ).trans (c.property q hq)

private theorem costIdentity (u v : ℕ) :
    3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*u^2*v^2=4*u^4+v^4 := by
  apply Int.ofNat_inj.mp
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  rw [Int.natAbs_sq]
  ring

private theorem mod_twelve (n u v q : ℕ) (hn : ¬ 4 ∣ n)
    (hu : u=n%4/3) (hv : v ≡ n%4 [MOD 6])
    (hq : q+2*u^2*v^2=4*u^4+v^4) : (3*n)%12=(q+2)%12 := by
  have h2 : (v%12)^2%12 = v^2%12 := (Nat.mod_modEq v 12).pow 2
  have h4 : (v%12)^4%12 = v^4%12 := (Nat.mod_modEq v 12).pow 4
  unfold Nat.ModEq at hv
  rw [Nat.mod_eq_of_lt (by omega : n%4<6)] at hv
  rcases (by omega : n%4=1 ∨ n%4=2 ∨ n%4=3) with h|h|h
  · have e : u=0 := by omega
    rcases (by omega : v%12=1 ∨ v%12=7) with ht|ht <;> norm_num [e,ht] at hq h2 h4 <;> omega
  · have e : u=0 := by omega
    rcases (by omega : v%12=2 ∨ v%12=8) with ht|ht <;> norm_num [e,ht] at hq h2 h4 <;> omega
  · have e : u=1 := by omega
    rcases (by omega : v%12=3 ∨ v%12=9) with ht|ht <;> norm_num [e,ht] at hq h2 h4 <;> omega

private theorem avoid_one {n p u v D : ℕ} (hp : 5 ≤ p) (hu : u ≤ 1)
    (he : 3*n+2*u^2*v^2=4*u^4+v^4+2*D)
    (hv : v ≡ (if 3*n ≡ 4*u^4 [MOD p] then 1 else 0) [MOD p]) : ¬p ∣ D := by
  intro h
  have hh : 3*n+2*u^2*v^2 ≡ 4*u^4+v^4 [MOD p] := by
    rw [he]
    exact (Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right h 2)).symm
  by_cases hx : 3*n ≡ 4*u^4 [MOD p]
  · rw [if_pos hx] at hv
    have h' := (hx.add ((hv.pow 2).mul_left (2*u^2))).symm.trans
      (hh.trans ((hv.pow 4).add_left (4*u^4)))
    rw [one_pow,one_pow,mul_one] at h'
    have ht := Nat.ModEq.add_left_cancel' _ h'
    rcases (by omega : u=0 ∨ u=1) with h0|h0 <;>
      norm_num [h0] at ht <;> exact absurd (ht.eq_of_lt_of_lt (by omega) (by omega)) (by decide)
  · rw [if_neg hx] at hv
    have h' := (((hv.pow 2).mul_left (2*u^2)).add_left (3*n)).symm.trans
      (hh.trans ((hv.pow 4).add_left (4*u^4)))
    simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero] at h'
    exact hx h'

/-- Any *fixed* finite sieve passes eventually. Already u≤1 and
v<6·∏p suffice to avoid every given prime larger than three.
The choice of u and the residue of v mod 6 also handle 2 and 3. -/
theorem localSieve (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (n : ℕ) (hn : (6*(∏ p ∈ T,p))^4 ≤ n) (h4 : ¬4 ∣ n) :
    ∃ u v D : ℕ, u ≤ 1 ∧ v < 6*(∏ p ∈ T,p) ∧
      3*n=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D ∧ D%6=1 ∧
      ∀ p ∈ T, ¬p ∣ D := by
  let u := n%4/3
  have hu : u ≤ 1 := by unfold u;omega
  obtain ⟨v,hv,hr,hb⟩ := compatible T ht (n%4)
    (fun p => if 3*n ≡ 4*u^4 [MOD p] then 1 else 0)
  let q := 3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2
  have hq : q+2*u^2*v^2=4*u^4+v^4 := costIdentity u v
  have he := mod_twelve n u v q h4 rfl hr hq
  have hs : u^4 ≤ 1 := by simpa using Nat.pow_le_pow_left hu 4
  have htv := (Nat.pow_lt_pow_left hv (by decide : 4≠0)).trans_le hn
  have pos : 0 < ∏ p ∈ T,p := Finset.prod_pos fun p hp => (ht p hp).1.pos
  have big := (Nat.pow_le_pow_left (show 6 ≤ 6*(∏ p ∈ T,p) by omega) 4).trans hn
  let D := (3*n-q)/2
  have hd : 3*n=q+2*D := by unfold D;omega
  refine ⟨u,v,D,hu,hv,hd,by omega,?_⟩
  intro p hp
  exact avoid_one (ht p hp).2 hu (by omega) (hb p hp)

private theorem oddSieve (D : ℕ) :
    (∃ r s : ℤ, r^2+r*s+s^2=(D:ℤ)) ↔
      D=0 ∨
        let d := D/3^(D.factorization 3)
        d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p) := by
  by_cases h : D=0
  · exact iff_of_true ⟨0,0,by simp [h]⟩ (.inl h)
  · rw [or_iff_right h]
    exact sieve_iff D h

private theorem evenSieve (D : ℕ) (ho : D%2=1) :
    (∃ r s : ℤ, r^2+r*s+s^2=(D:ℤ)) ↔
    let d := D/3^(D.factorization 3)
    d%6=1 ∧ ∀ p : ℕ, p.Prime → p%6=5 → p*p ≤ d → Even (d.factorization p) := by
  let d := D/3^(D.factorization 3)
  have h2 : ¬2 ∣ d := fun h => (show ¬2 ∣ D by omega) (h.trans (Nat.ordCompl_dvd D 3))
  rw [sieve_iff D (by omega)]
  constructor
  · rintro ⟨h,all⟩
    change d%3=1 at h
    refine ⟨show d%6=1 by omega,?_⟩
    exact fun p hp h6 => all p hp (by omega)
  · rintro ⟨h,all⟩
    change d%6=1 at h
    refine ⟨show d%3=1 by omega,?_⟩
    intro p hp h3 hl
    rcases hp.eq_two_or_odd with rfl|hodd
    · change Even (d.factorization 2)
      simp [Nat.factorization_eq_zero_of_not_dvd h2]
    · exact all p hp (by omega) hl

private theorem root_parity {n u v D : ℕ}
    (h : 3*n=3*u^4+((v:ℤ)^2-(u:ℤ)^2).natAbs^2+2*D) : v%2=n%2 := by
  have hc := costIdentity u v
  rw [mul_assoc 2] at hc
  have ht : (v%2)^4%2 = v^4%2 := (Nat.mod_modEq v 2).pow 4
  rcases (by omega : v%2=0 ∨ v%2=1) with e|e <;> norm_num [e] at ht <;> omega

private theorem evenCost (u j : ℕ) :
    3*u^4+(((2*j:ℕ):ℤ)^2-(u:ℤ)^2).natAbs^2 =
      4*(3*j^4+((u:ℤ)^2-(j:ℤ)^2).natAbs^2) := by
  apply Int.ofNat_inj.mp
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Int.natAbs_sq,Int.natAbs_sq]
  ring

/-- At an odd input the second square root is exactly 2j+1. -/
theorem oddSlice (n : ℕ) (hn : Odd n) :
    0 < a n ↔
    ∃ u j D : ℕ, 3*n = 3*u^4 + ((2*(j:ℤ)+1)^2-(u:ℤ)^2).natAbs^2 + 2*D ∧
      (D=0 ∨
        let d := D/3^(D.factorization 3)
        d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p)) := by
  rw [witness]
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨D,he,hr⟩ := (fixedPair n u v).mp h
    obtain ⟨j,rfl⟩ := Nat.odd_iff.mpr ((root_parity he).trans (Nat.odd_iff.mp hn))
    refine ⟨u,j,D,?_,(oddSieve D).mp hr⟩
    push_cast at he
    exact he
  · rintro ⟨u,j,D,he,hD⟩
    refine ⟨u,2*j+1,(fixedPair n u _).mpr ⟨D,?_,(oddSieve D).mpr hD⟩⟩
    push_cast
    exact he

/-- At twice an odd input, divide the equation by two before sieving. -/
theorem evenSlice (m : ℕ) (hm : Odd m) :
    0 < a (2*m) ↔
    ∃ u j D : ℕ, 3*m = 2*(3*j^4+((u:ℤ)^2-(j:ℤ)^2).natAbs^2)+D ∧
      let d := D/3^(D.factorization 3)
      d%6=1 ∧ ∀ p : ℕ, p.Prime → p%6=5 → p*p ≤ d → Even (d.factorization p) := by
  rw [Nat.odd_iff] at hm
  rw [witness]
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨D,he,hr⟩ := (fixedPair _ _ _).mp h
    have h2 := root_parity he
    obtain ⟨j,rfl⟩ := (show 2 ∣ v by omega)
    rw [evenCost] at he
    exact ⟨u,j,D,by omega,(evenSieve D (by omega)).mp hr⟩
  · rintro ⟨u,j,D,he,hD⟩
    refine ⟨u,2*j,(fixedPair _ _ _).mpr ⟨D,?_,(evenSieve D (by omega)).mpr hD⟩⟩
    rw [evenCost]
    omega

/-- Two families valid without size bounds. They use v=u and v=2u.
The same Eisenstein norm can be used in both. -/
theorem twoFamilies (t N : ℕ)
    (h : ∀ p : ℕ, p.Prime → p%3=2 → Even (N.factorization p)) :
    0 < a (t^4+2*N) ∧ 0 < a (4*t^4+2*N) := by
  obtain ⟨r,s,he⟩ := norm_of_parity N h
  constructor
  · apply (quartic _).mpr
    refine ⟨t,t,r-s,r+2*s,?_⟩
    push_cast
    linear_combination -6*he
  · apply (quartic _).mpr
    refine ⟨t,2*(t:ℤ),r-s,r+2*s,?_⟩
    push_cast
    linear_combination -6*he

private theorem oddLarge (h1 : H1) (n : ℕ) (hn : 1073741824 ≤ n) (ho : Odd n)
    (hf : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) : 0 < a n := by
  by_cases easy : ∃ t : ℕ, Odd t ∧ t^4 ≤ n ∧
      ∀ p : ℕ, p.Prime → p%3=2 → Even (((n-t^4)/2).factorization p)
  · obtain ⟨t,ht,hl,h⟩ := easy
    have hn' := Nat.odd_iff.mp ho
    have ht' := Nat.odd_iff.mp (ht.pow (n:=4))
    have eq : t^4+2*((n-t^4)/2)=n := by omega
    exact eq ▸ (twoFamilies t _ h).1
  apply (oddSlice n ho).mpr
  apply h1 n hn ho hf
  intro t ht hl
  by_contra bad
  exact easy ⟨t,ht,hl,fun p hp he => Nat.not_odd_iff_even.mp fun h => bad ⟨p,hp,he,h⟩⟩

private theorem evenLarge (h2 : H2) (m : ℕ) (hm : 536870912 ≤ m) (ho : Odd m)
    (hf : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ 2*m) : 0 < a (2*m) := by
  by_cases easy : ∃ t : ℕ, 2*t^4 ≤ m ∧
      ∀ p : ℕ, p.Prime → p%3=2 → Even ((m-2*t^4).factorization p)
  · obtain ⟨t,ht,h⟩ := easy
    have eq : 4*t^4+2*(m-2*t^4) = 2*m := by omega
    exact eq ▸ (twoFamilies t _ h).2
  apply (evenSlice m ho).mpr
  apply h2 m hm ho hf
  intro t ht
  by_contra bad
  exact easy ⟨t,ht,fun p hp he => Nat.not_odd_iff_even.mp fun h => bad ⟨p,hp,he,h⟩⟩

/-- The two open statements are jointly equivalent to the original
positivity problem. In particular the experimental restriction on
divisibility by 3 in the checked range is not imposed at larger n. -/
theorem exactReduction : (∀ n : ℕ, 0 < a n) ↔ H1 ∧ H2 := by
  constructor
  · intro hall
    exact ⟨fun n _ ho _ _ => (oddSlice n ho).mp (hall n),
      fun m _ ho _ _ => (evenSlice m ho).mp (hall (2*m))⟩
  · rintro ⟨h1,h2⟩ n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 1073741824
      · exact through n small
      by_cases h4 : 4 ∣ n
      · obtain ⟨m,rfl⟩ := h4
        exact (four_iff m).mpr (ih m (by omega))
      by_cases hf : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ n
      · rcases Nat.even_or_odd n with ev|od
        · obtain ⟨m,he⟩ := ev
          rw [← two_mul] at he
          subst n
          exact evenLarge h2 m (by omega) (Nat.odd_iff.mpr (by omega)) hf
        · exact oddLarge h1 n (by omega) od hf
      · push Not at hf
        obtain ⟨k,hk,m,rfl⟩ := hf
        apply fourthLift m k
        apply ih
        have hm : 0 < m := by
          by_contra! bad
          simp [show m=0 by omega] at small
        exact lt_mul_of_one_lt_left hm (one_lt_pow₀ hk (by decide))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281941.main := by
  intro h1 h2
  exact exactReduction.mpr ⟨h1,h2⟩

end OMA.R_oeis_a281941_R2

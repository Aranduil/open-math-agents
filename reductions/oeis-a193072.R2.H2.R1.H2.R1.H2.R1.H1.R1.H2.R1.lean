import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open OMA.R_oeis_a193072_R2_H2_R1.PrimitiveDivisors
  (exists_prime_of_exact_odd_order prime_dvd_geometric_sum_of_exact_order)
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1 (geom_dvd)
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1 (odd_multiply odd_block)
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1
  (strict_cost local_three some_factor compose_blocks height_val inert_block inert_prime index_dvd)

/-!
Replace the iteration by two tests on one odd square w. The geometric sums
and valuation lemmas come from the parent reductions by @MonMothma1ABY.
The exact-order results are due to @ddanila.

At each move the pair is (sigma(N), 3N). Its numerator gains one factor
of 3. At the last step a square surplus at q would give

    sigma(N) * m = N * q^(2*(e+1)),    e = v_q(N),

where every prime dividing m is 1 modulo 3 and q does not divide m.
Remove q^e from N to obtain w. The numerator of sigma(w)/w is exactly
q^(3*e+2). Its denominator is m times the sum of q^i from i = 0 to e.
Thus w alone determines q, e and m. The two cases are e = 0 and e ≥ 2.

The proof also bounds the exponent at 3 by counting distinct orders,
excludes supports with fewer than three possible receivers of those
orders, and gives upper and lower bounds on the reduced denominator.
The remaining exclusions of pure prime powers are hypotheses.
-/

/-- The terminal prime is absent. The reduced numerator would have to be its square. -/
def H1 : Prop :=
  ∀ w : ℕ, Odd w → IsSquare w → 9 ∣ w →
  let s := sigma 1 w
  let g := s.gcd w
  let D := w/g
  let q := (s/g).minFac
  let c := (w.primeFactors.filter fun p => p%3 = 1).card
  q.Prime → q%3 = 1 → ¬q ∣ w →
  2 ≤ c → w.factorization 3 ≤ c^2 →
  10 ≤ w.primeFactors.card + w.factorization 3 + 1 →
  (w.primeFactors.card + w.factorization 3 + 1 ≤ 15 → 5 ∣ w) →
  (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ ∃ a : ℕ, 1 < a ∧ ¬3 ∣ a ∧ a ∣ w.factorization p+1) →
  (∀ p : ℕ, p.Prime → p ∣ D → p%3 = 1) →
  13*D ≤ 9*q^2 → (q^2)^2 < (2*w.primeFactors.card+1)*D^2 →
  s/g ≠ q^2

/-- Remove an existing terminal prime. Its valuation now determines both its old
exponent and a geometric factor that must occur in the reduced denominator. -/
def H2 : Prop :=
  ∀ w : ℕ, Odd w → IsSquare w → 9 ∣ w →
  let s := sigma 1 w
  let g := s.gcd w
  let D := w/g
  let q := (s/g).minFac
  let c := (w.primeFactors.filter fun p => p%3 = 1).card
  q.Prime → q%3 = 1 → ¬q ∣ w →
  let K := s.factorization q
  let e := K/3
  let R := ∑ i ∈ range (e+1), q^i
  let N := q^e*w
  8 ≤ K → K%6 = 2 →
  2 ≤ c → w.factorization 3 ≤ (c+1)*c →
  10 ≤ w.primeFactors.card + w.factorization 3 + 2 →
  (w.primeFactors.card + w.factorization 3 + 2 ≤ 15 → 5 ∣ w) →
  (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ ∃ a : ℕ, 1 < a ∧ ¬3 ∣ a ∧ a ∣ N.factorization p+1) →
  R ∣ D → (∀ p : ℕ, p.Prime → p ∣ D/R → p%3 = 1) →
  13*D ≤ 9*q^K → (q^K)^2 < (2*w.primeFactors.card+1)*D^2 →
  s/g ≠ q^K

-- A unit numerator would force u = v by oddness and the strict ratio bound.
lemma reduced_not_one {u v : ℕ} (ho : Odd v) (hr : v < 3*u)
    (hn : u.factorization 3 < v.factorization 3) :
    u / u.gcd v ≠ 1 := by
  intro he
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  rw [he,one_mul] at hd
  have hv := Nat.gcd_dvd_right u v
  rw [hd] at hv
  obtain ⟨k,hk⟩ := hv
  have h3 : k < 3 := lt_of_mul_lt_mul_left (by rw [← hk,mul_comm]; exact hr : u*k < u*3)
    (Nat.zero_le _)
  obtain ⟨j,hj⟩ := ho
  have ke : k = 1 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h|h|h
    · rw [h,mul_zero] at hk
      omega
    · exact h
    · rw [h] at hk
      omega
  rw [ke,mul_one] at hk
  rw [hk] at hn
  omega

lemma least_split {u v : ℕ} (ho : Odd v) (hr : v < 3*u)
    (hn : u.factorization 3 < v.factorization 3)
    (hb : ∀ p : ℕ, p.Prime → p%3 = 2 → u.factorization p = v.factorization p) :
    let q := (u / u.gcd v).minFac
    q.Prime ∧ q % 3 = 1 ∧ v.factorization q < u.factorization q := by
  intro q
  have hv : 0 < v := by obtain ⟨k,hk⟩ := ho; omega
  have hu : 0 < u := by omega
  have hp : q.Prime := Nat.minFac_prime (reduced_not_one ho hr hn)
  have hzero : u / u.gcd v ≠ 0 := by
    intro h
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
    rw [h,zero_mul] at e
    omega
  have hd := hp.factorization_pos_of_dvd hzero (Nat.minFac_dvd _)
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hu.ne' hv.ne',Finsupp.tsub_apply,Finsupp.inf_apply] at hd
  have hs : v.factorization q < u.factorization q := by omega
  refine ⟨hp,?_,hs⟩
  have h3 : q % 3 ≠ 0 := by
    intro hz
    have eq := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz)
    rw [eq] at hs
    omega
  have h2 : q % 3 ≠ 2 := fun h => hs.ne (hb q hp h).symm
  omega

lemma plus_block {x : ℕ} (hx : x%3 = 1) :
    (x^2+x+1).factorization 3 = 1 := by
  obtain ⟨k,hk⟩ : ∃ k, x = 3*k+1 := ⟨x/3,by omega⟩
  rw [hk,show (3*k+1)^2+(3*k+1)+1 = 3*(3*k^2+3*k+1) by ring,
      Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
      Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (show ¬3 ∣ 3*k^2+3*k+1 by omega)]

lemma last_shape {u v q x : ℕ} (hu : 0 < u) (hv : 0 < v) (hr : v < 3*u)
    (hn : u.factorization 3 + 1 = v.factorization 3)
    (hq : q.Prime) (hx : x = q^(v.factorization q+1))
    (he : u / u.gcd v = x^2) :
    ∃ m : ℕ, v / u.gcd v = 3*m ∧ m < x^2 ∧
      u.factorization q = 3*v.factorization q + 2 := by
  have hd : 3 ∣ v / u.gcd v := by
    have h0 : v / u.gcd v ≠ 0 := fun h => hv.ne'
      (by simpa [h] using (Nat.div_mul_cancel (Nat.gcd_dvd_right u v)).symm)
    rw [← pow_one 3,Nat.prime_three.pow_dvd_iff_le_factorization h0,
      Nat.factorization_div (Nat.gcd_dvd_right _ _),
      Nat.factorization_gcd hu.ne' hv.ne',Finsupp.tsub_apply,Finsupp.inf_apply]
    omega
  obtain ⟨m,hm⟩ := hd
  refine ⟨m,hm,?_,?_⟩
  · have hl := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
    have hh := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
    rw [he] at hl
    rw [hm,mul_assoc] at hh
    have hr' := (hh.trans_lt hr).trans_eq (congrArg (3 * ·) hl.symm)
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left hr' (Nat.zero_le _)) (Nat.zero_le _)
  · have hf := congrArg (fun n : ℕ => n.factorization q) he
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hu.ne' hv.ne',Finsupp.tsub_apply,Finsupp.inf_apply,
      hx,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,hq.factorization_self,mul_one] at hf
    omega

-- No prime that is 2 modulo 3 enters the numerator of a block.
lemma step_balance {u v q : ℕ} (ho : Odd v) (hr : v < 3*u)
    (hn : u.factorization 3 < v.factorization 3)
    (hb : ∀ p : ℕ, p.Prime → p%3 = 2 → u.factorization p = v.factorization p)
    (hq : q = (u/u.gcd v).minFac) :
    let x := q^(v.factorization q+1)
    let a := u * (x^2+x+1)
    let b := v * x^2
    Odd b ∧ b < 3*a ∧ a.factorization 3 = u.factorization 3+1 ∧
    b.factorization 3 = v.factorization 3 ∧
    (∀ p : ℕ, p.Prime → p%3 = 2 → a.factorization p = b.factorization p) := by
  intro x a b
  obtain ⟨hp,hm,_⟩ := least_split ho hr hn hb
  rw [← hq] at hp hm
  have hv : 0 < v := by obtain ⟨k,hk⟩ := ho; omega
  have hu : 0 < u := by omega
  have hx : 0 < x := pow_pos hp.pos _
  have hxo : Odd x := (hp.odd_of_ne_two (by omega)).pow
  have hxm : x % 3 = 1 := by unfold x; rw [Nat.pow_mod,hm,one_pow]; decide
  have ha (p : ℕ) : a.factorization p = u.factorization p + (x^2+x+1).factorization p := by
    unfold a
    rw [Nat.factorization_mul hu.ne' (by positivity),Finsupp.add_apply]
  have hd (p : ℕ) (hpr : p.Prime) (hne : p ≠ q) : b.factorization p = v.factorization p := by
    have hnd : ¬ p ∣ x^2 := fun h => hne
      ((hp.dvd_iff_eq hpr.ne_one).mp (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow h))).symm
    unfold b
    rw [Nat.factorization_mul hv.ne' (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]
  refine ⟨ho.mul hxo.pow,?_,by rw [ha,plus_block hxm],hd 3 Nat.prime_three (by omega),?_⟩
  · unfold a b
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right hr (pow_pos hx 2)).trans_le (Nat.mul_le_mul_left _ (by omega))
  · intro p hpr hmod
    rw [ha,hd p hpr (by omega),Nat.factorization_eq_zero_of_not_dvd (inert_prime hpr hmod),add_zero]
    exact hb p hpr hmod

-- A block replaces the geometric length at q by three times that length.
lemma sigma_append {n q : ℕ} (hn : n ≠ 0) (hp : q.Prime) :
    let x := q^(n.factorization q+1)
    sigma 1 (n*x^2) = sigma 1 n * (x^2+x+1) := by
  intro x
  let e := n.factorization q
  let c := n/q^e
  have hc : q.Coprime c := Nat.coprime_ordCompl hp hn
  have he : q^e*c = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hs (i : ℕ) : sigma 1 (q^i*c) = (∑ j ∈ range (i+1), q^j) * sigma 1 c := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left i).gcd_eq_one,
        sigma_one_apply_prime_pow hp]
  have hf : n*x^2 = q^(e+(e+1)*2)*c := by
    change n*(q^(e+1))^2 = _
    rw [pow_add q e ((e+1)*2), pow_mul, mul_right_comm (q^e),he]
  have hg : (∑ j ∈ range (e+(e+1)*2+1), q^j) =
      (∑ j ∈ range (e+1), q^j) * (x^2+x+1) := by
    rw [show e+(e+1)*2+1=(e+1)*3 by omega,compose_blocks hp.one_lt (by omega)]
    congr 1
    change (∑ i ∈ range 3, x^i) = _
    norm_num [sum_range_succ]
    ring
  have hs0 := hs e
  rw [he] at hs0
  rw [hf, hs, hg, hs0, mul_right_comm]

lemma value_away_three {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hne : p ≠ 3) :
    (3*n).factorization p = n.factorization p := by
  rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 3 from fun h =>
      hne ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp h).symm), zero_add]

lemma length_multiple {m p q : ℕ} (hn : m ≠ 0) (hp : p.Prime) (hq : q.Prime) :
    let x := q^(m.factorization q+1)
    m.factorization p + 1 ∣ (m*x^2).factorization p + 1 := by
  intro x
  have hx : 0 < x := pow_pos hq.pos _
  rw [Nat.factorization_mul hn (by positivity),Finsupp.add_apply]
  by_cases he : p = q
  · subst p
    unfold x
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul,hq.factorization_self,mul_one]
    exact ⟨3,by omega⟩
  · have hd : ¬p ∣ x^2 := fun h => he
      ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))).symm
    rw [Nat.factorization_eq_zero_of_not_dvd hd,add_zero]

-- Track the original lengths by divisibility, even at primes chosen more than once.
lemma orbit_data {u v n t : ℕ}
    (ho : Odd v) (hr : v < 3*u) (hu : u.factorization 3 = 0)
    (hv : v.factorization 3 = t)
    (hb : ∀ p : ℕ, p.Prime → p%3 = 2 → u.factorization p = v.factorization p)
    (hu' : u = sigma 1 n) (hv' : v = 3*n)
    (i : ℕ) (hi : i < t) :
  let move := fun z : ℕ × ℕ =>
    let p := (z.1 / z.1.gcd z.2).minFac
    let x := p^(z.2.factorization p + 1)
    (z.1 * (x^2+x+1), z.2*x^2)
  let z := move^[i] (u,v)
  Odd z.2 ∧ z.2 < 3*z.1 ∧ z.1.factorization 3 = i ∧ z.2.factorization 3 = t ∧
  (∀ p : ℕ, p.Prime → p%3 = 2 → z.1.factorization p = z.2.factorization p) ∧
  ∃ d : ℕ, z.1 = sigma 1 (n*d^2) ∧ z.2 = 3*(n*d^2) ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p%3 = 1) ∧ d.primeFactors.card ≤ i ∧
    (∀ p : ℕ, p.Prime → n.factorization p+1 ∣ (n*d^2).factorization p+1) := by
  intro move
  induction i with
  | zero =>
    refine ⟨ho,hr,hu,hv,hb,1,?_,?_,?_,?_,?_⟩
    · simpa using hu'
    · simpa using hv'
    · exact fun p hp hd => (hp.not_dvd_one hd).elim
    · simp
    · simp
  | succ i ih =>
    let z := move^[i] (u,v)
    let q := (z.1 / z.1.gcd z.2).minFac
    let x := q^(z.2.factorization q + 1)
    obtain ⟨hodd,hlt,h1,h2,hbal,d,hs,he,hsplit,hcard,hprev⟩ := ih (by omega)
    change Odd z.2 at hodd
    change z.2 < 3*z.1 at hlt
    change z.1.factorization 3 = i at h1
    change z.2.factorization 3 = t at h2
    have hg : z.1.factorization 3 < z.2.factorization 3 := by omega
    have hpr : q.Prime ∧ q%3 = 1 ∧ z.2.factorization q < z.1.factorization q :=
      least_split hodd hlt hg hbal
    have hq := hpr.1
    have hm := hpr.2.1
    have hz : 0 < z.2 := by obtain ⟨j,hj⟩ := hodd; omega
    change z.2 = 3*(n*d^2) at he
    change z.1 = sigma 1 (n*d^2) at hs
    have hn : n*d^2 ≠ 0 := by omega
    obtain ⟨hodd',hlt',h1',h2',hbal'⟩ :=
      step_balance (q:=q) hodd hlt hg hbal rfl
    rw [Function.iterate_succ_apply']
    refine ⟨hodd',hlt',h1'.trans (congrArg (· + 1) h1),h2'.trans h2,hbal',d*x,?_,?_,?_,?_,?_⟩
    · change z.1*(x^2+x+1) = _
      have hx : x = q^((n*d^2).factorization q+1) := by
        unfold x
        rw [he,value_away_three hn hq (by omega)]
      rw [mul_pow,← mul_assoc,hs,hx]
      exact (sigma_append hn hq).symm
    · change z.2*x^2 = _
      rw [he,mul_pow,mul_assoc 3,mul_assoc n]
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h|h
      · exact hsplit p hp h
      · have := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)
        omega
    · have hdn : d ≠ 0 := by intro h; simp [h] at hn
      have hx : 0 < x := pow_pos hq.pos _
      rw [Nat.primeFactors_mul hdn hx.ne',Nat.primeFactors_pow q (by omega),hq.primeFactors]
      have h := card_union_le d.primeFactors {q}
      rw [card_singleton] at h
      omega
    · intro p hp
      have hx : x = q^((n*d^2).factorization q+1) := by
        unfold x
        rw [he,value_away_three hn hq (by omega)]
      rw [mul_pow,← mul_assoc,hx]
      exact (hprev p hp).trans (length_multiple hn hp hq)

-- Expand the seed product over J. Its extra factors are geometric sums of
-- length a power of 3 and hence leave all inert valuations unchanged.
lemma seed_data
    (B : Finset ℕ) (a : ℕ → ℕ) (h3 : 3 ∈ B)
    (ha : ∀ p ∈ B, p.Prime ∧ Odd p ∧ 1 < a p ∧ Odd (a p) ∧ (p ≠ 3 → ¬ 3 ∣ a p)) :
  let t := a 3
  let D := ∏ p ∈ B, ∑ i ∈ range (a p), p^i
  let E := D.primeFactors.filter fun q => q % 3 = 2
  let J := B ∪ E
  let r := fun p => if p%3 = 2 then D.factorization p+1 else a p
  (∀ p ∈ J, 1 < r p ∧ Odd (r p)) →
  (∀ p ∈ E, r p / 3^((r p).factorization 3) = if p ∈ B then a p else 1) →
  let u := ∏ p ∈ J, ∑ i ∈ range (r p), p^i
  let n := ∏ p ∈ J, p^(r p-1)
  let v := 3 * n
  Odd v ∧ v < 3*u ∧ u.factorization 3 = 0 ∧ v.factorization 3 = t ∧
  (∀ p : ℕ, p.Prime → p%3 = 2 → u.factorization p = v.factorization p) ∧
  u = sigma 1 n ∧ IsSquare n ∧ n.primeFactors = J ∧
  (∀ p ∈ J, n.factorization p+1 = r p) := by
  intro t D E J r hr he u n v
  have hB : B ⊆ J := subset_union_left
  have hJ : 3 ∈ J := hB h3
  have hDo : Odd D := by
    apply odd_multiply
    intro p h
    obtain ⟨k,hk⟩ := (ha p h).2.2.2.1
    rw [hk]
    exact odd_block (ha p h).2.1 _
  have hD : D ≠ 0 := by obtain ⟨j,hj⟩ := hDo; omega
  have hp (p : ℕ) (h : p ∈ J) : p.Prime ∧ Odd p := by
    rcases mem_union.mp h with h|h
    · exact ⟨(ha p h).1,(ha p h).2.1⟩
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
    exact ⟨hpr,hDo.of_dvd_nat hpd⟩
  have heq (p : ℕ) (h : p ∈ J) (hm : p%3 = 1) : r p = a p ∧ p ∈ B :=
    ⟨if_neg (by omega), (mem_union.mp h).resolve_right fun h' => by
      have := (mem_filter.mp h').2
      omega⟩
  have hpos (p : ℕ) (h : p ∈ J) : 0 < r p := lt_trans Nat.zero_lt_one (hr p h).1
  have hn : n ≠ 0 := (prod_pos fun p h => pow_pos (hp p h).1.pos _).ne'
  have hv : Odd v := (by decide : Odd 3).mul (odd_multiply _ _ fun p h => (hp p h).2.pow)
  have hlt : n < u := strict_cost id r (fun p h => (hp p h).1.pos) hpos ⟨3,hJ,(hr 3 hJ).1⟩
  have ht : v.factorization 3 = t := by
    unfold v n
    have hh : r 3 = t := by simp [r,t]
    have := (hr 3 hJ).1
    rw [height_val hp r Nat.prime_three, if_pos rfl, if_pos hJ]
    omega
  have hval (p : ℕ) (h : p ∈ J) : n.factorization p+1 = r p := by
    have hvp := height_val hp r (hp p h).1
    change (3*n).factorization p = _ at hvp
    rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,if_pos h] at hvp
    have hl := hpos p h
    by_cases h3p : p = 3
    · subst p
      rw [if_pos rfl,Nat.prime_three.factorization_self] at hvp
      omega
    · have hd3 : ¬p ∣ 3 := fun hd => h3p ((Nat.prime_three.dvd_iff_eq (hp p h).1.ne_one).mp hd).symm
      rw [if_neg h3p,Nat.factorization_eq_zero_of_not_dvd hd3] at hvp
      omega
  have hfac : n.primeFactors = J := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq,hd,_⟩
      obtain ⟨k,hk,hkd⟩ := some_factor hq hd
      have eq := ((hp k hk).1.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hkd)
      rwa [← eq]
    · intro h
      exact ⟨(hp p h).1,(dvd_pow_self p (show r p-1 ≠ 0 by have := (hr p h).1; omega)).trans
        (dvd_prod_of_mem (fun q => q^(r q-1)) h),hn⟩
  refine ⟨hv,Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 3),?_,ht,?_,?_,?_,hfac,hval⟩
  · have hus (p : ℕ) (h : p ∈ J) : (∑ i ∈ range (r p), p^i) ≠ 0 :=
      (sum_pos (fun _ _ => pow_pos (hp p h).1.pos _) ⟨0,mem_range.mpr (hpos p h)⟩).ne'
    unfold u
    rw [Nat.factorization_prod hus,Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro p h
    obtain ⟨k,hk⟩ := (hr p h).2
    rw [hk,local_three (hp p h).1.one_lt]
    split
    · rename_i hm
      obtain ⟨ha',hb'⟩ := heq p h hm
      rw [← hk,ha']
      exact Nat.factorization_eq_zero_of_not_dvd ((ha p hb').2.2.2.2 (by omega))
    · rfl
  · intro q hq hm
    let c := fun p => if p ∈ B then a p else 1
    let k := fun p => if p ∈ E then (r p).factorization 3 else 0
    have hc (p : ℕ) (_ : p ∈ J) : 0 < c p := by
      unfold c
      split
      · next h => exact lt_trans Nat.zero_lt_one (ha p h).2.2.1
      · decide
    have hd (p : ℕ) (h : p ∈ J) : c p * 3^k p = r p := by
      by_cases hpe : p ∈ E
      · unfold c k
        rw [if_pos hpe,← he p hpe,mul_comm,Nat.ordProj_mul_ordCompl_eq_self]
      have hpb := (mem_union.mp h).resolve_right hpe
      have hp2 : p%3 ≠ 2 := by
        intro h2
        have ht' := (hr p h).1
        rw [show r p = _ from if_pos h2] at ht'
        have hpd : p ∣ D := by
          rw [← pow_one p,(hp p h).1.pow_dvd_iff_le_factorization hD]
          omega
        exact hpe (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hp p h).1,hpd,hD⟩,h2⟩)
      simp [c,k,r,hpe,hpb,hp2]
    have hcD : D = ∏ p ∈ J, ∑ i ∈ range (c p), p^i := by
      refine Eq.trans (b:=∏ p ∈ B, ∑ i ∈ range (c p), p^i) ?_ ?_
      · exact prod_congr rfl fun p h => by simp [c,h]
      · exact prod_subset hB fun p _ h => by simp [c,h]
    let G := fun p => ∑ i ∈ range (3^k p), (p^c p)^i
    have heD : u = D*J.prod G := by
      rw [hcD,← prod_mul_distrib]
      apply prod_congr rfl
      intro p h
      rw [← hd p h,compose_blocks (hp p h).1.one_lt (hc p h)]
    have hG : ¬q ∣ J.prod G := by
      intro hh
      obtain ⟨p,h,h'⟩ := some_factor hq hh
      exact inert_block hq hm (Nat.one_lt_pow (hc p h).ne' (hp p h).1.one_lt) (k p) h'
    have hnG : J.prod G ≠ 0 := fun h => hG (h.symm ▸ dvd_zero q)
    rw [heD,Nat.factorization_mul hD hnG,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hG,add_zero]
    unfold v n
    rw [height_val hp r hq,if_neg (show q ≠ 3 by omega),zero_add]
    split
    · simp [r,hm]
    · next h =>
      exact Nat.factorization_eq_zero_of_not_dvd fun hqD =>
        h (mem_union.mpr (.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqD,hD⟩,hm⟩)))
  · rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,hfac]
    exact prod_congr rfl fun p h => by simp only [hval p h,mul_one]
  · refine ⟨∏ p ∈ J, p^(r p/2),?_⟩
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    rw [← pow_add]
    obtain ⟨k,hk⟩ := (hr p h).2
    congr 1
    omega

lemma three_lower {n : ℕ} (hn : 0 < n) (h3 : 9 ∣ n) :
    13*n ≤ 9*sigma 1 n := by
  obtain ⟨k,rfl⟩ := h3
  have hk : 0 < k := by omega
  have h : ({k,3*k,9*k} : Finset ℕ) ⊆ (9*k).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    refine ⟨?_,hn.ne'⟩
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact ⟨3,by ring⟩
    · exact dvd_refl _
  have hle := sum_le_sum_of_subset h (f:=fun i : ℕ => i)
  rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton] at hle
  rw [sigma_one_apply]
  exact le_trans (show 13*(9*k) ≤ 9*(k+(3*k+9*k)) by omega) (Nat.mul_le_mul_left 9 hle)

-- Keep the reduced denominator as an unknown. Its prime divisors other than
-- the single factor of 3 must be 1 modulo 3.
lemma end_equation {n q : ℕ} (hn : 0 < n) (h3 : 9 ∣ n) (hl : n < sigma 1 n)
    (hq : q.Prime) (hm : q%3 = 1)
    (he : (sigma 1 n).factorization 3+1 = (3*n).factorization 3)
    (hb : ∀ p : ℕ, p.Prime → p%3 = 2 → (sigma 1 n).factorization p = (3*n).factorization p)
    (hs : sigma 1 n / (sigma 1 n).gcd (3*n) = (q^((3*n).factorization q + 1))^2) :
    let x := q^(n.factorization q+1)
    ∃ m : ℕ, 0 < m ∧ m ∣ n ∧ ¬q ∣ m ∧ 13*m ≤ 9*x^2 ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p%3 = 1) ∧ sigma 1 n * m = n*x^2 := by
  intro x
  let u := sigma 1 n
  let v := 3*n
  let g := u.gcd v
  have hu : 0 < u := hn.trans hl
  have hv : 0 < v := by unfold v; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hx : x = q^(v.factorization q+1) := by
    unfold v x
    rw [value_away_three hn.ne' hq (by omega)]
  have hs' : u / g = x^2 := by rw [hx];exact hs
  obtain ⟨m,hmd,_,_⟩ := last_shape hu hv (Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < 3)) he hq hx hs'
  change v / g = 3*m at hmd
  have hnum : x^2*g = u := hs' ▸ Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  have hden : m*g = n := by
    have hd := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
    change (v/g)*g = 3*n at hd
    rw [hmd,mul_assoc] at hd
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hd
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right (hden.trans_gt hn)
  refine ⟨m,hm0,⟨g,hden.symm⟩,?_,?_,?_,?_⟩
  · have hc := Nat.coprime_div_gcd_div_gcd hg
    change Nat.Coprime (u/g) (v/g) at hc
    rw [hs', hmd] at hc
    intro hd
    have hh : q ∣ x^2 := (dvd_pow_self q (show n.factorization q+1 ≠ 0 by omega)).trans
      (dvd_pow_self x (by decide : 2 ≠ 0))
    exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hh (dvd_mul_of_dvd_right hd _))
  · have hle := three_lower hn h3
    change 13*n ≤ 9*u at hle
    rw [← hden,← hnum,← mul_assoc,← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle hg
  · intro p hp hd
    have hd' : p ∣ v/g := hmd.symm ▸ dvd_mul_of_dvd_right hd 3
    have hf := hp.factorization_pos_of_dvd (show v/g ≠ 0 by omega) hd'
    unfold g at hf
    rw [Nat.factorization_div (Nat.gcd_dvd_right _ _),Nat.factorization_gcd hu.ne' hv.ne',
        Finsupp.tsub_apply,Finsupp.inf_apply] at hf
    have hp2 : p%3 ≠ 2 := by
      intro h2
      have he' : u.factorization p = v.factorization p := hb p hp h2
      omega
    have hp3 : p%3 ≠ 0 := by
      intro h0
      have eq := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h0)
      subst p
      have hh : (v/g).factorization 3 = 1 := by
        unfold g
        rw [Nat.factorization_div (Nat.gcd_dvd_right _ _),Nat.factorization_gcd hu.ne' hv.ne',
          Finsupp.tsub_apply,Finsupp.inf_apply]
        change u.factorization 3+1 = v.factorization 3 at he
        omega
      rw [hmd,Nat.factorization_mul (by decide) hm0.ne',Finsupp.add_apply,
        Nat.prime_three.factorization_self] at hh
      have := Nat.prime_three.factorization_pos_of_dvd hm0.ne' hd
      omega
    omega
  · change u*m = _
    rw [← hnum,← hden]
    ring

-- Removing q from the square moves its whole geometric sum into the denominator.
lemma split_sigma {n q m : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hm : ¬q ∣ m) (hs : sigma 1 n * m = n*(q^(n.factorization q+1))^2) :
    let e := n.factorization q
    let w := n/q^e
    let R := ∑ i ∈ range (e+1), q^i
    let s := sigma 1 w
    let c := s / q^(3*e+2)
    ¬q ∣ w ∧ s.factorization q = 3*e+2 ∧ w = c*(m*R) ∧
    s / s.gcd w = q^(3*e+2) ∧ w / s.gcd w = m*R := by
  intro e w R s c
  have hc : q.Coprime w := Nat.coprime_ordCompl hq hn.ne'
  have hE : q^e*w = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hw : 0 < w := Nat.pos_of_mul_pos_left (hE.trans_gt hn)
  have hr : ¬q ∣ R := by
    unfold R
    rw [sum_range_succ',pow_zero]
    have h : q ∣ ∑ k ∈ range e, q^(k+1) :=
      dvd_sum fun i _ => dvd_pow_self _ (by omega)
    intro hd
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have hco : q.Coprime (m*R) := hq.coprime_iff_not_dvd.mpr
    (fun h => (hq.dvd_mul.mp h).elim hm hr)
  have hmul : sigma 1 n = R*s := by
    have h := isMultiplicative_sigma (k:=1) |>.map_mul_of_coprime (hc.pow_left e).gcd_eq_one
    rw [hE,sigma_one_apply_prime_pow hq] at h
    exact h
  have hi : s*(m*R) = q^(3*e+2)*w := by
    calc
      _ = R*s*m := by ring
      _ = n*(q^(e+1))^2 := by rw [← hmul,hs]
      _ = q^e*w*(q^(e+1))^2 := by rw [hE]
      _ = _ := by
        rw [show 3*e+2=e+(e+1)*2 by omega,pow_add q e ((e+1)*2),pow_mul]
        ring
  have hd : q^(3*e+2) ∣ s :=
    (hco.pow_left _).dvd_of_dvd_mul_right ⟨w,hi⟩
  have hc' : q^(3*e+2)*c = s := Nat.mul_div_cancel' hd
  have hw' : w = c*(m*R) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (3*e+2))
    rw [← mul_assoc,hc',hi]
  have hsc : 0 < c := Nat.pos_of_mul_pos_left (hc'.trans_gt (sigma_pos 1 _ hw.ne'))
  have hgc : s.gcd w = c := by
    rw [← hc',hw',mul_comm (q^(3*e+2)),Nat.gcd_mul_left,(hco.pow_left _).gcd_eq_one,mul_one]
  have hnd : ¬q ∣ w := hq.coprime_iff_not_dvd.mp hc
  have hnc : ¬q ∣ c := fun hd' => hnd (hw'.symm ▸ dvd_mul_of_dvd_left hd' (m*R))
  refine ⟨hnd,?_,hw',?_,?_⟩
  · rw [← hc',Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hsc.ne',Finsupp.add_apply,
        Nat.factorization_pow_self hq,Nat.factorization_eq_zero_of_not_dvd hnc,add_zero]
  · rw [hgc,← hc',mul_comm (q^(3*e+2)),Nat.mul_div_cancel_left _ hsc]
  · rw [hgc,hw',Nat.mul_div_cancel_left _ hsc]

lemma square_strip {n q : ℕ} (hs : IsSquare n) (hq : q.Prime)
    (h3 : 9 ∣ n) (hm : q%3 = 1) :
    Even (n.factorization q) ∧ IsSquare (n / q^n.factorization q) ∧
    9 ∣ n / q^n.factorization q := by
  obtain ⟨r,hr⟩ := hs
  have hsq : n = r^2 := by rw [hr,sq]
  have he : n.factorization q = 2*r.factorization q := by
    rw [hsq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  refine ⟨⟨r.factorization q, by omega⟩,?_,?_⟩
  · refine ⟨r / q^r.factorization q,?_⟩
    rw [he,hsq,mul_comm 2,pow_mul,← sq]
    have hd : q^r.factorization q ∣ r := ⟨_,(Nat.ordProj_mul_ordCompl_eq_self r q).symm⟩
    exact (Nat.div_pow hd).symm
  · have hh := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
    have hd := (hh.pow 2 (n.factorization q)).dvd_of_dvd_mul_left
      (show 3^2 ∣ q^n.factorization q*(n/q^n.factorization q) by
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact h3)
    exact hd

-- The j-th power of 3 in a local length needs a prime of order exactly 3^j.
lemma distinct_orders
    {S : Finset ℕ} {p k : ℕ} (hp : p ∈ S) (h3 : 3 ≤ p)
    (hcl : ∀ r : ℕ, r.Prime → r%3 = 1 → r ∣ ∑ i ∈ range (k+1), p^i → r ∈ S) :
    (k+1).factorization 3 ≤ S.card - 1 := by
  let t := (k+1).factorization 3
  let f := fun r : ℕ => orderOf (p : ZMod r)
  have hsub : (range t).image (fun i => 3^(i+1) : ℕ → ℕ) ⊆ (S.erase p).image f := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hpow : 1 < (3:ℕ)^(i+1) := Nat.one_lt_pow (by omega) (by decide)
    have hdv : 3^(i+1) ∣ k+1 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr (mem_range.mp hi)
    obtain ⟨r,hr,he⟩ := exists_prime_of_exact_odd_order h3 hpow (show Odd (3:ℕ) by decide).pow
    have hd := prime_dvd_geometric_sum_of_exact_order hpow hr he hdv
    have hdi : 3 ∣ r-1 := (dvd_pow_self 3 (by omega : i+1 ≠ 0)).trans (index_dvd hr he (by omega))
    have hrm : r%3 = 1 := by have := hr.two_le;omega
    have hne : r ≠ p := by
      rintro rfl
      let _ : Fact (Nat.Prime r) := ⟨hr⟩
      rw [ZMod.natCast_self,orderOf_zero] at he
      omega
    exact mem_image.mpr ⟨r,mem_erase.mpr ⟨hne,hcl r hr hrm hd⟩,he⟩
  have hin : Function.Injective (fun i : ℕ => (3:ℕ)^(i+1)) := by
    intro i j hij
    have := (pow_right_strictMono₀ (show (1:ℕ) < 3 by decide)).injective hij
    omega
  have h := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hin,card_range,card_erase_of_mem hp] at h
  exact h

-- With at most two receivers the total valuation at 3 forces both lengths
-- to be multiples of 3. The chain from 13 then needs a third receiver.
lemma small_support_contradiction
    {S : Finset ℕ} {f : ℕ → ℕ} (hc : S.card ≤ 2)
    (ht : 2 ≤ ∑ p ∈ S, f p)
    (hb : ∀ p ∈ S, f p ≤ S.card-1)
    (h13 : (∑ p ∈ S, f p) = 2 → 13 ∈ S)
    (hjump : ∀ p ∈ S, 0 < f p → ∀ r : ℕ, r.Prime → r%3 = 1 → r ∣ p^2+p+1 → r ∈ S) :
    False := by
  have hu : (∑ p ∈ S, f p) ≤ S.card := by
    simpa using (sum_le_sum (s:=S) (f:=f) (g:=fun _ => 1)
      (fun p h => (hb p h).trans (by omega)))
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < f p := by
    have he : (∑ x ∈ S, f x) = ∑ _x ∈ S, (1:ℕ) := by
      simp only [sum_const,smul_eq_mul,mul_one]
      omega
    have hle : ∀ i ∈ S, f i ≤ 1 := fun i hi => (hb i hi).trans (by omega)
    exact Nat.zero_lt_one.trans_eq ((sum_eq_sum_iff_of_le (g:=fun _ => 1) hle).mp he p hp).symm
  have ha := h13 (by omega)
  have hb' := hjump 13 ha (hpos 13 ha) 61 (by decide) (by decide) (by decide)
  have hd := hjump 61 hb' (hpos 61 hb') 97 (by decide) (by decide) (by decide)
  have h : ({13,61,97} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have hle := card_le_card h
  rw [show ({13,61,97} : Finset ℕ).card = 3 by decide] at hle
  omega

lemma support_limit
    {n q : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (h3 : 9 ∣ n) (hq : q.Prime) (hm : q%3 = 1)
    (hv : (sigma 1 n).factorization 3 = n.factorization 3)
    (hcl : ∀ r : ℕ, r.Prime → r ∣ sigma 1 n → r ∣ n ∨ r = q) :
    let S := insert q (n.primeFactors.filter fun p => p%3 = 1)
    3 ≤ S.card ∧ n.factorization 3 ≤ S.card * (S.card-1) ∧
    (¬q ∣ n → n.factorization 3 ≤ (S.card-1)^2) := by
  intro S
  let T := n.primeFactors.filter fun p => p%3 = 1
  let f := fun p => (n.factorization p+1).factorization 3
  have hne (p : ℕ) (hp : p ∈ n.primeFactors) :
      (∑ i ∈ range (n.factorization p+1), p^i) ≠ 0 :=
    (sum_pos (fun _ _ => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      ⟨0,mem_range.mpr (by omega)⟩).ne'
  have heq : sigma 1 n = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [mul_one]
  have ht : (∑ p ∈ T, f p) = n.factorization 3 := by
    rw [← hv,heq,Nat.factorization_prod hne,Finsupp.finsetSum_apply]
    unfold T f
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    obtain ⟨r,hr⟩ := hs
    have h : n.factorization p = 2*r.factorization p := by
      rw [hr,← sq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    rw [h]
    exact (local_three (Nat.prime_of_mem_primeFactors hp).one_lt _).symm
  have hts : (∑ p ∈ S, f p) = n.factorization 3 := by
    rw [← ht]
    symm
    refine sum_subset (subset_insert q T) ?_
    intro p h hp
    have he := (mem_insert.mp h).resolve_right hp
    subst p
    have ha : ¬q ∣ n := fun hd => hp (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,hn⟩,hm⟩)
    simp [f,Nat.factorization_eq_zero_of_not_dvd ha]
  have hsupp (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p%3 = 1 := by
    rcases mem_insert.mp hp with h|h
    · exact h.symm ▸ (show q.Prime ∧ q%3 = 1 from ⟨hq,hm⟩)
    · exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hpush (r : ℕ) (hr : r.Prime) (hrm : r%3 = 1) (hd : r ∣ sigma 1 n) : r ∈ S := by
    rcases hcl r hr hd with h|h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,h,hn⟩,hrm⟩)
    · exact mem_insert.mpr (.inl h)
  have hgeom (p : ℕ) (hp : p.Prime) : (∑ i ∈ range (n.factorization p+1), p^i) ∣ sigma 1 n := by
    by_cases h : p ∣ n
    · rw [heq]
      exact dvd_prod_of_mem (fun p => ∑ i ∈ range (n.factorization p+1), p^i)
        (Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩)
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  have hb (p : ℕ) (hp : p ∈ S) : f p ≤ S.card-1 := by
    obtain ⟨hp',hm'⟩ := hsupp p hp
    have hpl : 3 ≤ p := by have := hp'.two_le;omega
    apply distinct_orders hp hpl
    exact fun r hr hrm hd => hpush r hr hrm (hd.trans (hgeom p hp'))
  have h2 : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp h3
  have hsize : 3 ≤ S.card := by
    by_contra! h
    apply small_support_contradiction (S:=S) (f:=f) (by omega) (by omega) hb
    · intro hsum
      have hd := hgeom 3 Nat.prime_three
      rw [hts.symm.trans hsum] at hd
      exact hpush 13 (by decide) (by decide)
        ((show 13 ∣ ∑ i ∈ range (2+1), (3:ℕ)^i by decide).trans hd)
    · intro p hp hpos r hr hrm hd
      have hp' := (hsupp p hp).1
      have hl : 3 ∣ n.factorization p+1 := by
        rw [← pow_one 3,Nat.prime_three.pow_dvd_iff_le_factorization (by omega)]
        exact hpos
      have hd' := (geom_dvd hp' hl).trans (hgeom p hp')
      rw [show (∑ i ∈ range 3, p^i) = p^2+p+1 by norm_num [sum_range_succ]; ring] at hd'
      exact hpush r hr hrm (hd.trans hd')
  refine ⟨hsize,?_,?_⟩
  · rw [← hts]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=S) (f:=f) (g:=fun _ => S.card-1) hb)
  · intro h
    have hqT : q ∉ T := fun hq' => h (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq').1)
    have htc : T.card = S.card-1 := by
      change T.card = (insert q T).card-1
      rw [card_insert_of_notMem hqT,Nat.add_sub_cancel]
    rw [← ht,sq]
    have hle := sum_le_sum (s:=T) (f:=f) (g:=fun _ => S.card-1)
      (fun p hp => hb p (mem_insert_of_mem hp))
    rwa [sum_const,smul_eq_mul,htc] at hle

-- The i-th odd prime is at least 2i+1. The squared product of the
-- corresponding geometric upper bounds is at most 2 times the count plus 1.
lemma odd_prices (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p ∧ Odd p) :
    (∀ x : ℕ, 3 ≤ x → Odd x → (∀ p ∈ S, p < x) → 2*S.card+3 ≤ x) ∧
    (∏ p ∈ S, p)^2 ≤ (2*S.card+1)*(∏ p ∈ S, (p-1))^2 := by
  induction S using Finset.induction_on_max with
  | empty => simp; exact fun _ h _ => h
  | insert p S hm ih =>
    have hne : p ∉ S := fun h => lt_irrefl p (hm p h)
    obtain ⟨hp,ho⟩ := hS p (mem_insert_self _ _)
    obtain ⟨hsize,hprod⟩ := ih fun q h => hS q (mem_insert_of_mem h)
    have hlow := hsize p hp ho hm
    rw [card_insert_of_notMem hne]
    constructor
    · intro x _ hxo h
      have hl := h p (mem_insert_self _ _)
      obtain ⟨i,hi⟩ := ho
      obtain ⟨j,hj⟩ := hxo
      omega
    · have hprice : p^2*(2*S.card+1) ≤ (2*(S.card+1)+1)*(p-1)^2 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hlow
        rw [ha,show 2*S.card+3+a-1 = 2*S.card+2+a by omega]
        nlinarith
      rw [prod_insert hne,prod_insert hne,mul_pow,mul_pow]
      exact (Nat.mul_le_mul_left _ hprod).trans (by
        rw [← mul_assoc,← mul_assoc (2*(S.card+1)+1)]
        exact Nat.mul_le_mul_right _ hprice)

lemma abundance_limit {n b m : ℕ} (hn : 0 < n) (ho : Odd n) (h3 : 9 ∣ n)
    (hm : 0 < m) (he : sigma 1 n*m = n*b) :
    13*m ≤ 9*b ∧ b^2 < (2*n.primeFactors.card+1)*m^2 := by
  have hh := three_lower hn h3
  constructor
  · apply le_of_mul_le_mul_left _ hn
    calc
      n*(13*m) = (13*n)*m := by ring
      _ ≤ (9*sigma 1 n)*m := Nat.mul_le_mul_right m hh
      _ = n*(9*b) := by rw [mul_assoc,he];ring
  let S := n.primeFactors
  let e := n.factorization
  let f := fun p => ∑ i ∈ range (e p+1), p^i
  have hS (p : ℕ) (h : p ∈ S) : 3 ≤ p ∧ Odd p := by
    have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    have := (Nat.prime_of_mem_primeFactors h).two_le
    exact ⟨by obtain ⟨k,hk⟩ := hodd;omega,hodd⟩
  have hp (p : ℕ) (h : p ∈ S) : 1 < p := (Nat.prime_of_mem_primeFactors h).one_lt
  have hpos (p : ℕ) (h : p ∈ S) : 0 < f p * (p-1) := by
    exact Nat.mul_pos (sum_pos (fun i _ => pow_pos (Nat.prime_of_mem_primeFactors h).pos _)
      ⟨0,mem_range.mpr (by omega)⟩) (Nat.sub_pos_of_lt (hp p h))
  have hstep (p : ℕ) (h : p ∈ S) : f p * (p-1) < p^(e p)*p := by
    unfold f
    rw [geom_sum_mul_of_one_le (hp p h).le,pow_succ]
    exact Nat.sub_lt (Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors h).pos _)
      (Nat.prime_of_mem_primeFactors h).pos) (by decide)
  have h3' : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3 ∣ 9 by decide).trans h3,hn.ne'⟩
  have hprod : (∏ p ∈ S, f p * (p-1)) < ∏ p ∈ S, p^(e p)*p :=
    prod_lt_prod hpos (fun p h => (hstep p h).le) ⟨3,h3',hstep 3 h3'⟩
  have hf : S.prod f = sigma 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    simp only [mul_one]
    rfl
  rw [prod_mul_distrib,prod_mul_distrib,hf,← Nat.prod_primeFactors_pow_factorization hn.ne'] at hprod
  let a := ∏ p ∈ S, (p-1)
  let c := ∏ p ∈ S, p
  have ha : 0 < a := prod_pos fun p h => Nat.sub_pos_of_lt (hp p h)
  have hlt : b*a < c*m := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    rw [← mul_assoc,← he,mul_right_comm,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hprod hm
  have hsq : (b*a)^2 < (c*m)^2 := Nat.pow_lt_pow_left hlt (by decide)
  rw [mul_pow,mul_pow] at hsq
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (a^2))
  exact hsq.trans_le (by
    rw [mul_right_comm (2*n.primeFactors.card+1)]
    exact Nat.mul_le_mul_right _ (odd_prices S hS).2)

set_option maxHeartbeats 1200000 in
lemma static_clash (fresh : H1) (reused : H2)
    {n q m : ℕ} (hn : 0 < n) (ho : Odd n) (hs : IsSquare n)
    (h3 : 9 ∣ n) (hq : q.Prime) (hm : q%3 = 1)
    (hv : (sigma 1 n).factorization 3 = n.factorization 3)
    (hc : 10 ≤ n.primeFactors.card + n.factorization 3 + 1)
    (h5 : n.primeFactors.card + n.factorization 3 + 1 ≤ 15 → 5 ∣ n)
    (hex : ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ ∃ a : ℕ, 1 < a ∧ ¬3 ∣ a ∧ a ∣ n.factorization p+1)
    (he : sigma 1 n * m = n*(q^(n.factorization q+1))^2)
    (hqm : ¬ q ∣ m) (hmr : ∀ p : ℕ, p.Prime → p ∣ m → p%3 = 1) : False := by
  let e := n.factorization q
  let w := n/q^e
  let R := ∑ i ∈ range (e+1), q^i
  let s := sigma 1 w
  let g := s.gcd w
  let D := w/g
  let A := s/g
  let T := w.primeFactors.filter fun p => p%3 = 1
  let c := T.card
  obtain ⟨hnd,hK,_,hA,hD⟩ := split_sigma hn hq hqm he
  change ¬q ∣ w at hnd
  change s.factorization q = 3*e+2 at hK
  change A = q^(3*e+2) at hA
  change D = m*R at hD
  obtain ⟨heven,hws,h9⟩ := square_strip hs hq h3 hm
  change Even e at heven
  have hmul : q^e*w = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hw : 0 < w := Nat.pos_of_mul_pos_left (hmul.trans_gt hn)
  have hwo : Odd w := ho.of_dvd_nat ⟨q^e,hmul.symm.trans (mul_comm _ _)⟩
  have hqA : A.minFac = q := by
    have h1 : 1 < A := hA.symm ▸ Nat.one_lt_pow (by omega) hq.one_lt
    have hpr := Nat.minFac_prime h1.ne'
    have hd : A.minFac ∣ q^(3*e+2) := hA ▸ Nat.minFac_dvd A
    exact ((hq.dvd_iff_eq hpr.ne_one).mp (hpr.dvd_of_dvd_pow hd)).symm
  have hcl (r : ℕ) (hr : r.Prime) (hd : r ∣ sigma 1 n) : r ∣ n ∨ r = q := by
    have hd' := dvd_mul_of_dvd_left hd m
    rw [he] at hd'
    rcases hr.dvd_mul.mp hd' with h|h
    · exact .inl h
    · exact .inr ((hq.dvd_iff_eq hr.ne_one).mp
        (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h))).symm
  obtain ⟨hsize,hcap,hsmall⟩ := support_limit hn.ne' hs h3 hq hm hv hcl
  have hnq : q ∉ w.primeFactors := fun h => hnd (Nat.dvd_of_mem_primeFactors h)
  have hnt : q ∉ T := fun h => hnq (mem_filter.mp h).1
  have hwv : w.factorization 3 = n.factorization 3 := by
    have hdiv : ¬3 ∣ q^e := fun h => (show q ≠ 3 by omega)
      ((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.prime_three.dvd_of_dvd_pow h))
    have h := congrArg (fun x : ℕ => x.factorization 3) hmul
    rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hw.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hdiv,zero_add] at h
    exact h
  have hsize' : (insert q (n.primeFactors.filter fun p => p%3 = 1)).card = c+1 := by
    by_cases h : e = 0
    · have heq : w = n := by simpa [h] using hmul
      rw [← heq]
      exact card_insert_of_notMem hnt
    have hpf : n.primeFactors = insert q w.primeFactors := by
      have hh := Nat.primeFactors_mul (pow_ne_zero e hq.ne_zero) hw.ne'
      rw [hmul,Nat.primeFactors_pow q h,hq.primeFactors,singleton_union] at hh
      exact hh
    rw [hpf,filter_insert,if_pos hm,insert_idem]
    exact card_insert_of_notMem hnt
  have hpos : 0 < D := Nat.pos_of_dvd_of_pos (show D ∣ w from
    ⟨g,(Nat.div_mul_cancel (Nat.gcd_dvd_right s w)).symm⟩) hw
  have hfrac : s*D = w*q^(3*e+2) := by
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hw
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc, show D*g = w from Nat.div_mul_cancel (Nat.gcd_dvd_right s w),← hA,
       mul_assoc,show A*g = s from Nat.div_mul_cancel (Nat.gcd_dvd_left s w),mul_comm]
  obtain ⟨hlo,hhi⟩ := abundance_limit hw hwo h9 hpos hfrac
  rw [hsize'] at hsize hcap hsmall
  have hs2 : 2 ≤ c := by omega
  by_cases hz : e = 0
  · have hw' : w = n := by simpa [hz] using hmul
    have hqout : ¬q ∣ n := hw' ▸ hnd
    have hh := hsmall hqout
    rw [Nat.add_sub_cancel] at hh
    have hD0 : D = m := by simpa [R,hz] using hD
    have H := fresh w hwo hws h9
    dsimp only at H
    rw [hqA] at H
    have hA0 : A = q^2 := by simpa [hz] using hA
    simp only [hz,mul_zero,zero_add] at hlo hhi
    exact H hq hm hnd hs2 (hwv ▸ hh) (by rwa [hw']) (by rwa [hw']) (by rwa [hw'])
      (show ∀ p : ℕ, p.Prime → p ∣ D → p%3 = 1 by rw [hD0]; exact hmr) hlo hhi hA0
  · have hpf : n.primeFactors = insert q w.primeFactors := by
      have hh := Nat.primeFactors_mul (pow_ne_zero e hq.ne_zero) hw.ne'
      rw [hmul,Nat.primeFactors_pow q hz,hq.primeFactors,singleton_union] at hh
      exact hh
    rw [hpf,card_insert_of_notMem hnq] at hc h5
    have h5' : w.primeFactors.card + w.factorization 3 + 2 ≤ 15 → 5 ∣ w := by
      intro hl
      have hd := h5 (by omega)
      rw [← hmul] at hd
      have hp5 : Nat.Prime 5 := by decide
      exact (hp5.dvd_mul.mp hd).resolve_left (fun h => (show q ≠ 5 by omega)
        ((hq.dvd_iff_eq hp5.ne_one).mp (hp5.dvd_of_dvd_pow h)))
    have hr : 0 < R := sum_pos (fun _ _ => pow_pos hq.pos _) ⟨0,mem_range.mpr (by omega)⟩
    have hrd : R ∣ D := hD.symm ▸ dvd_mul_left _ _
    have hdm : D/R = m := by rw [hD,Nat.mul_div_cancel _ hr]
    have H := reused w hwo hws h9
    dsimp only at H
    rw [hqA] at H
    specialize H hq hm hnd
    rw [hK, show (3*e+2)/3 = e by omega] at H
    obtain ⟨k,hk⟩ := heven
    rw [Nat.add_sub_cancel] at hcap
    exact H (by omega) (by omega) hs2 (hwv.trans_le hcap) (by omega) h5'
      (by rw [hmul];exact hex) hrd (show ∀ p : ℕ, p.Prime → p ∣ D/R → p%3 = 1 by rw [hdm]; exact hmr) hlo hhi hA

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro fresh reused B a h3 hne ha t D E J r hc h5 hr he u v move z q x heq
  let n := ∏ p ∈ J, p^(r p-1)
  have ht : 3 ≤ t := by
    have hl : 1 < t := (ha 3 h3).2.2.1
    obtain ⟨k,hk⟩ := (ha 3 h3).2.2.2.1
    change t = _ at hk
    omega
  obtain ⟨ho,hl,hval,hvt,hbal,hs,hsq,hf,hinit⟩ :=
    seed_data B a h3 ha hr he
  obtain ⟨hoz,hlz,huz,hvz,hbz,d,hd,hv,_,_,hdiv⟩ :=
    orbit_data (u:=u) (v:=v) (n:=n) (t:=t) ho hl hval hvt hbal hs rfl (t-1) (by omega)
  let N := n*d^2
  change z.1 = sigma 1 N at hd
  change z.2 = 3*N at hv
  change Odd z.2 at hoz
  change z.2 < 3*z.1 at hlz
  change z.1.factorization 3 = t-1 at huz
  change z.2.factorization 3 = t at hvz
  change ∀ p : ℕ, p.Prime → p%3 = 2 → z.1.factorization p = z.2.factorization p at hbz
  have hp : q.Prime ∧ q%3 = 1 ∧ z.2.factorization q < z.1.factorization q :=
    least_split hoz hlz (by omega) hbz
  have hz : z.1 / z.1.gcd z.2 = (q^(z.2.factorization q+1))^2 := heq
  rw [hd,hv] at hz
  rw [hv] at hoz hvz
  rw [hd] at huz
  rw [hv,hd] at hlz
  have hbb (p : ℕ) (h : p.Prime) (hm : p%3 = 2) :
      (sigma 1 N).factorization p = (3*N).factorization p := by rw [← hd,← hv];exact hbz p h hm
  have hodd : Odd N := hoz.of_dvd_nat (dvd_mul_left N 3)
  have hn : 0 < N := by obtain ⟨i,hi⟩ := hodd;omega
  have hsquare : IsSquare N := hsq.mul (show IsSquare (d^2) from ⟨d,sq d⟩)
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,
      Nat.prime_three.factorization_self] at hvz
  have h9 : 9 ∣ N := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne' (k:=2)).mpr (by omega)
  have hv3 : (sigma 1 N).factorization 3 = N.factorization 3 := by omega
  have hl' : N < sigma 1 N := lt_of_mul_lt_mul_left hlz (Nat.zero_le _)
  have hfin : (sigma 1 N).factorization 3 + 1 = (3*N).factorization 3 := by
    rw [hv3,Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,
      Nat.prime_three.factorization_self,add_comm]
  obtain ⟨m,_,_,hqm,_,hmr,hEq⟩ := end_equation hn h9 hl' hp.1 hp.2.1 hfin hbb hz
  have hsub : J ⊆ N.primeFactors := by
    change n.primeFactors = J at hf
    rw [← hf]
    exact Nat.primeFactors_mono (dvd_mul_right n (d^2)) hn.ne'
  have hcard := card_le_card hsub
  have hfive : N.primeFactors.card + N.factorization 3 + 1 ≤ 15 → 5 ∣ N := by
    intro h
    exact Nat.dvd_of_mem_primeFactors (hsub (mem_union.mpr (.inr (h5 (by omega)))))
  apply static_clash fresh reused hn hodd hsquare h9 hp.1 hp.2.1
    hv3 (by omega) hfive _ hEq hqm hmr
  obtain ⟨p,hpb,hp3⟩ : ∃ p ∈ B, p ≠ 3 := by
    by_contra! he'
    exact hne (by
      ext p
      rw [mem_singleton]
      exact ⟨he' p,fun h => h.symm ▸ h3⟩)
  obtain ⟨hp',_,hlp,_,hpnot⟩ := ha p hpb
  have hpj : p ∈ J := mem_union.mpr (.inl hpb)
  refine ⟨p,hp',hp3,a p,hlp,hpnot hp3,?_⟩
  apply dvd_trans _ (hdiv p hp')
  rw [hinit p hpj]
  by_cases h2 : p%3 = 2
  · have hpe : p ∈ E := by
      have hpos := (hr p hpj).1
      change 1 < (if p%3 = 2 then D.factorization p+1 else a p) at hpos
      rw [if_pos h2] at hpos
      have hD : D ≠ 0 := by intro h; simp [h] at hpos
      have hdv : p ∣ D := by
        rw [← pow_one p,hp'.pow_dvd_iff_le_factorization hD]
        omega
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp',hdv,hD⟩,h2⟩
    have h := he p hpe
    rw [if_pos hpb] at h
    rw [← h]
    exact ⟨_,(Nat.ordProj_mul_ordCompl_eq_self (r p) 3).symm.trans (mul_comm _ _)⟩
  · simp [h2]

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

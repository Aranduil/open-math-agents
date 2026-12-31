import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1 (local_three compose_blocks inert_prime inert_block triple_blocks index_dvd)
open OMA.R_oeis_a193072_R2_H2_R1.PrimitiveDivisors
  (exists_prime_of_exact_odd_order prime_dvd_geometric_sum_of_exact_order)

/-!
We use the geometric identities of @MonMothma1ABY and the primitive
divisor argument of @ddanila from the imported reductions.

Every state up to the specified index has the form (σ(m), 3m).
A move at p triples the length v_p(m)+1. At primes 2 modulo 3 the
exponents stay fixed. The valuation of σ(m) at 3 increases by one.
The lower bound on t follows from the size test and the exclusion of 5.

Suppose the last numerator is the forbidden square. Write q for its
prime and a = v_q(m)+1. Then a is a power of 3 and
    σ(m) = c q^(3a-1),    m = U q^(a-1),
where neither c nor U contains q. The number c determines U. At a
prime p congruent to 1 modulo 3 other than q, a last move at p was
possible only if its old length was at most v_p(c). The new length
exceeds v_p(c), since there is no other surplus. Hence for p in c
the length is the least power of 3 strictly above v_p(c). At all
other primes in c the exponent stays unchanged.

Consequently the product S below is σ(U). In lowest terms S/c has
numerator q^(3a-1) and denominator B = 1 + q + ... + q^(a-1).
For a = 1 this is an integer square. For a > 1, B-1 contains q
exactly once, recovering q by gcd, and v₃(B) recovers a.

There are three further restrictions. Each layer at a split prime
(p congruent to 1 modulo 3) needs a different prime of exact order.
All blocks outside L together supply at most one q, by uniqueness of
a small root of X²+X+1 congruent to 1 modulo 3. Finally, any divisor
of the reconstructed state W which preserves the fixed exponents and
is stable at every lowered split prime must already be W. Indeed, by
divisibility of the geometric sums, it must contain each forced move.

The two hypotheses ask for arithmetic exclusions on c. Neither uses
a choice of a next prime or an iteration. The restrictions are only
necessary conditions. No converse about greedy reachability is used.
-/

/-- An integral quotient with a potential new prime. -/
def H1 : Prop :=
  ∀ c : ℕ, c ≠ 0 → 14 ≤ c.factorization 3 → Even (c.factorization 3) →
  let A := c.primeFactors
  (∀ p ∈ A, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k) →
  let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
    else c.factorization p + 1
  let G := fun p => ∑ i ∈ range (r p), p^i
  let S := A.prod G
  let n := (A.filter fun p => p%3 = 1).card
  c.factorization 3 ≤ n*(n+1) → n ≤ c.factorization 3 →
  c ∣ S →
  let q := Nat.sqrt (S/c)
  q.Prime → q%3 = 1 → ¬ q ∣ c →
  (∏ p ∈ A, p^(r p-1)) < c*q^2 →
  let L := A.filter fun p => p%3 ≠ 1 ∨ q ≤ p^(3^(Nat.log 3 (c.factorization p)))
  q ∣ L.prod G →
  let W := ∏ p ∈ A, p^(r p-1)
  (∀ d ∈ W.divisors,
      (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) →
      (∀ p ∈ W.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
      (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p < W.factorization p →
        (sigma 1 d).factorization p ≤ d.factorization p) → d = W) →
  S/c ≠ q^2

/-- A nonintegral quotient. Its reduced denominator determines the length. -/
def H2 : Prop :=
  ∀ c : ℕ, c ≠ 0 → 14 ≤ c.factorization 3 → Even (c.factorization 3) →
  let A := c.primeFactors
  (∀ p ∈ A, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k) →
  let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
    else c.factorization p + 1
  let G := fun p => ∑ i ∈ range (r p), p^i
  let S := A.prod G
  let B := c / S.gcd c
  let D := S / S.gcd c
  let q := (B-1).gcd D
  let a := 3^(B.factorization 3)
  let n := (A.filter fun p => p%3 = 1).card
  c.factorization 3 ≤ n*(n+1) → B.factorization 3 ≤ n →
  n+B.factorization 3 ≤ c.factorization 3 →
  3 ≤ a → q.Prime → q%3 = 1 → ¬ q ∣ c →
  B = (∑ i ∈ range a, q^i) →
  (∏ p ∈ A, p^(r p-1)) < c*(q^a)^2 →
  let L := A.filter fun p => p%3 ≠ 1 ∨ q ≤ p^(3^(Nat.log 3 (c.factorization p)))
  q^(3*a-2) ∣ L.prod G →
  let W := (∏ p ∈ A, p^(r p-1))*q^(a-1)
  (∀ d ∈ W.divisors,
      (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) →
      (∀ p ∈ W.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
      (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p < W.factorization p →
        (sigma 1 d).factorization p ≤ d.factorization p) → d = W) →
  D ≠ q^(3*a-1)

lemma seed_five {t : ℕ} (ht : Odd t) :
    ¬ 5 ∣ ∑ i ∈ range t, 3^i := by
  intro h
  obtain ⟨k,rfl⟩ := ht
  have h2 : (3 : ZMod 5)^(2*k+1) = 1 := by
    have h3 := (ZMod.natCast_eq_zero_iff _ 5).mpr h
    have h4 : (∑ i ∈ range (2*k+1), (3:ℕ)^i)*2+1 = 3^(2*k+1) := by
      exact geom_sum_mul_add (2 : ℕ) (2*k+1)
    change ((↑(3:ℕ) : ZMod 5))^(2*k+1) = 1
    rw [← Nat.cast_pow, ← h4, Nat.cast_add,
      Nat.cast_mul, h3]
    simp
  have h3 : ((3:ZMod 5)^2)^2 = 1 := by decide
  rcases Nat.even_or_odd k with ⟨j, h⟩ | ⟨j,h⟩
  · rw [pow_succ, pow_mul, h, ← two_mul, pow_mul, h3, one_pow, one_mul] at h2
    exact (by decide : (3 : ZMod 5) ≠ 1) h2
  · rw [pow_succ, pow_mul, h, pow_succ, pow_mul, h3, one_pow, one_mul] at h2
    exact (by decide : (3 : ZMod 5)^2*3 ≠ 1) h2

lemma diff_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ≠ p) :
    ¬ q ∣ p := fun d => h ((hp.dvd_iff_eq hq.ne_one).mp d).symm

lemma red_val {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a / a.gcd b).factorization p = a.factorization p - b.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd ha hb,
    Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

lemma prime_diff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ a / a.gcd b) :
    b.factorization p < a.factorization p := by
  have h := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b))
    (Nat.gcd_pos_of_pos_left b ha)
  have hc := hp.factorization_pos_of_dvd h.ne' hd
  rw [red_val ha.ne' hb.ne'] at hc
  omega

lemma sigma_ratio {m : ℕ} (hm : 1 < m) : m < sigma 1 m := by
  rw [sigma_one_apply]
  have h : ({1,m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rw [Nat.mem_divisors]
    exact ⟨by rcases hx with rfl|rfl <;> simp, by omega⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) h
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [hm.ne]),sum_singleton] at he
  omega

lemma sigma_update {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    let x := p^(m.factorization p+1)
    sigma 1 (m*x^2) = sigma 1 m * (x^2+x+1) := by
  intro x
  let a := m.factorization p
  let b := m / p^a
  have hab : p^a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hc : p.Coprime b := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm)
  have hmul : m*x^2 = p^(a+(a+1)*2) * b := by
    rw [pow_add, pow_mul, mul_right_comm, hab]
  have he : sigma 1 m = sigma 1 (p^a) * sigma 1 b := by
    exact (congrArg (sigma 1) hab.symm).trans
      (isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a))
  rw [hmul, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), he,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, mul_right_comm _ (sigma 1 b),
    show a+(a+1)*2+1 = (a+1)*3 by omega, compose_blocks hp.one_lt (by omega : 0 < a+1)]
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one]
  change _ * _ = _ * _ * _
  dsimp [x, a]
  ring

lemma extra_three {m p : ℕ} (hm : m ≠ 0) (hp : p ≠ 3) :
    (3*m).factorization p = m.factorization p := by
  rw [Nat.factorization_mul (by decide) hm, Finsupp.add_apply]
  have h : (3:ℕ).factorization p = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    by_cases hh : Nat.Prime p
    · exact Or.inr (Or.inl (diff_prime Nat.prime_three hh hp))
    · exact Or.inl hh
  rw [h,zero_add]

lemma power_eq {a : ℕ} (h : a / 3^(a.factorization 3) = 1) :
    a = 3^(a.factorization 3) := by
  have hh := Nat.ordProj_mul_ordCompl_eq_self a 3
  rw [h, mul_one] at hh
  exact hh.symm

lemma pick_split {m : ℕ} (hm : 1 < m)
    (hv : (sigma 1 m).factorization 3 ≤ m.factorization 3)
    (hf : ∀ p : ℕ, p.Prime → p%3 = 2 →
      (sigma 1 m).factorization p = m.factorization p) :
    let q := (sigma 1 m / (sigma 1 m).gcd (3*m)).minFac
    q.Prime ∧ q%3 = 1 ∧ m.factorization q < (sigma 1 m).factorization q := by
  intro q
  have hi := sigma_ratio hm
  have hs : 0 < sigma 1 m := by omega
  have hm0 : m ≠ 0 := by omega
  have h3 : (3*m).factorization 3 = 1 + m.factorization 3 := by
    rw [Nat.factorization_mul (by decide) hm0, Finsupp.add_apply,
      Nat.prime_three.factorization_self]
  have hne : sigma 1 m / (sigma 1 m).gcd (3*m) ≠ 1 := by
    intro h
    have hh := Nat.mul_div_cancel' (Nat.gcd_dvd_left (sigma 1 m) (3*m))
    rw [h, mul_one] at hh
    have hd := Nat.gcd_dvd_right (sigma 1 m) (3*m)
    rw [hh] at hd
    have ht : 0 < (3*m / sigma 1 m).factorization 3 := by
      rw [Nat.factorization_div hd,Finsupp.tsub_apply,h3]
      omega
    have hd3 : 3 ∣ 3*m / sigma 1 m := by
      by_contra hb
      rw [Nat.factorization_eq_zero_of_not_dvd hb] at ht
      omega
    have hq := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hs
    have hl := Nat.mul_le_mul_left (sigma 1 m) (Nat.le_of_dvd hq hd3)
    rw [Nat.mul_div_cancel' hd] at hl
    omega
  have hq : Nat.Prime q := Nat.minFac_prime hne
  have he := prime_diff hs (by omega : 0 < 3*m) hq (Nat.minFac_dvd _)
  have hq3 : q ≠ 3 := by
    intro h
    rw [h, h3] at he
    omega
  rw [extra_three hm0 hq3] at he
  have hn : q % 3 ≠ 0 := by
    intro h
    exact diff_prime hq Nat.prime_three (Ne.symm hq3) (Nat.dvd_of_mod_eq_zero h)
  have hn2 : q%3 ≠ 2 := fun h => he.ne (hf q hq h).symm
  exact ⟨hq, by omega, he⟩

lemma new_height {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    let x := p^(m.factorization p + 1)
    ∀ q : ℕ, q.Prime → (m*x^2).factorization q =
      if q = p then m.factorization p + (m.factorization p + 1)*2
      else m.factorization q := by
  intro x q hq
  have hx : 0 < x := pow_pos hp.pos _
  rw [Nat.factorization_mul hm (by positivity), Finsupp.add_apply]
  split
  · next h =>
    subst q
    unfold x
    rw [← pow_mul, Nat.factorization_pow_self hp]
  · next h =>
    have hd : ¬ q ∣ x^2 := fun hd =>
      diff_prime hp hq h (hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hd))
    rw [Nat.factorization_eq_zero_of_not_dvd hd, add_zero]

lemma phi_three {x : ℕ} (hx : 1 < x) (hr : x%3 = 1) :
    (x^2+x+1).factorization 3 = 1 := by
  have h := local_three hx 1
  have he : (∑ i ∈ range (2*1+1), x^i) = x^2+x+1 := by
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one]
    ring
  rw [he, if_pos hr] at h
  exact h.trans Nat.prime_three.factorization_self

lemma sigma_mono {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) (hmd : m ∣ d)
    (hfix : ∀ p : ℕ, p.Prime → p%3 ≠ 1 → d.factorization p = m.factorization p)
    (hmk : ∀ p : ℕ, p.Prime → p%3 = 1 → ∃ k : ℕ, m.factorization p + 1 = 3^k)
    (hdk : ∀ p : ℕ, p.Prime → p%3 = 1 → ∃ k : ℕ, d.factorization p + 1 = 3^k) :
    sigma 1 m ∣ sigma 1 d := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hd]
  simp only [mul_one]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hmd hd))
  apply prod_dvd_prod_of_dvd
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  by_cases hr : p%3 = 1
  · obtain ⟨j,hj⟩ := hmk p hpr hr
    obtain ⟨k,hk⟩ := hdk p hpr hr
    have hv := (Nat.factorization_le_iff_dvd hm hd).mpr hmd p
    have hjk : j ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega)
    obtain ⟨f,hf⟩ := pow_dvd_pow 3 hjk
    rw [hj,hk,hf, compose_blocks hpr.one_lt (by positivity : 0 < 3^j)]
    exact dvd_mul_right _ _
  rw [hfix p hpr hr]

lemma force_next {m d p : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hd : d ≠ 0)
    (hmd : m ∣ d) (hlt : m.factorization p < d.factorization p)
    (hmk : ∃ k : ℕ, m.factorization p + 1 = 3^k)
    (hdk : ∃ k : ℕ, d.factorization p + 1 = 3^k) :
    m*(p^(m.factorization p+1))^2 ∣ d := by
  obtain ⟨j,hj⟩ := hmk
  obtain ⟨k,hk⟩ := hdk
  have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  have hstep := Nat.pow_le_pow_right (by decide : 0 < 3) (show j+1 ≤ k by omega)
  rw [pow_succ] at hstep
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero hm (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))) hd).mp
  intro q
  by_cases hq : q.Prime
  · rw [new_height hm hp q hq]
    split
    · next h => subst q; omega
    · exact (Nat.factorization_le_iff_dvd hm hd).mpr hmd q
  rw [Nat.factorization_eq_zero_of_not_prime _ hq]
  exact Nat.zero_le _
set_option maxHeartbeats 800000 in
lemma trajectory (n : ℕ) {m : ℕ} (hm : 1 < m)
    (hv : (sigma 1 m).factorization 3 + n ≤ m.factorization 3)
    (hf : ∀ p : ℕ, p.Prime → p%3 = 2 →
      (sigma 1 m).factorization p = m.factorization p)
    (hk : ∀ p : ℕ, p.Prime → p ≠ 3 → ∃ k : ℕ, m.factorization p + 1 = 3^k)
    (hl : ∀ p : ℕ, p.Prime → p%3 = 1 → p ∣ m →
      m.factorization p + 1 ≤ 3 * (sigma 1 m).factorization p) :
    let move := fun z : ℕ × ℕ =>
      let p := (z.1 / z.1.gcd z.2).minFac
      let x := p^(z.2.factorization p + 1)
      (z.1 * (x^2+x+1), z.2*x^2)
    ∃ w : ℕ, move^[n] (sigma 1 m,3*m) = (sigma 1 w,3*w) ∧
      1 < w ∧ m ∣ w ∧ w.factorization 3 = m.factorization 3 ∧
      (sigma 1 w).factorization 3 = (sigma 1 m).factorization 3 + n ∧
      (∀ p : ℕ, p.Prime → p%3 = 2 →
        (sigma 1 w).factorization p = w.factorization p ∧
        w.factorization p = m.factorization p) ∧
      (∀ p : ℕ, p.Prime → p ≠ 3 → ∃ k : ℕ, w.factorization p + 1 = 3^k) ∧
      (∀ p : ℕ, p.Prime → p%3 = 1 → p ∣ w →
        w.factorization p + 1 ≤ 3 * (sigma 1 w).factorization p) ∧
      (∀ d : ℕ, d ≠ 0 → m ∣ d →
        (∀ p : ℕ, p.Prime → p%3 ≠ 1 → d.factorization p = m.factorization p) →
        (∀ p : ℕ, p.Prime → p%3 = 1 → ∃ k : ℕ, d.factorization p + 1 = 3^k) →
        (∀ p : ℕ, p.Prime → p%3 = 1 → d.factorization p < w.factorization p →
          (sigma 1 d).factorization p ≤ d.factorization p) → w ∣ d) := by
  intro move
  induction n generalizing m with
  | zero =>
    exact ⟨m,rfl,hm,dvd_refl _,rfl,rfl,fun p hp hr => ⟨hf p hp hr,rfl⟩,hk,hl,fun _ _ h _ _ _ => h⟩
  | succ n ih =>
    let p := (sigma 1 m / (sigma 1 m).gcd (3*m)).minFac
    obtain ⟨hp,hr,hg⟩ := pick_split hm (by omega) hf
    change Nat.Prime p at hp
    change p%3 = 1 at hr
    change m.factorization p < (sigma 1 m).factorization p at hg
    have hm0 : m ≠ 0 := by omega
    have hne : p ≠ 3 := by omega
    let x := p^(m.factorization p+1)
    have hx : 1 < x := Nat.one_lt_pow (by omega) hp.one_lt
    have hxr : x%3 = 1 := by
      unfold x
      rw [Nat.pow_mod,hr,one_pow]
      decide
    let b := m*x^2
    have hb : 1 < b := hm.trans_le (Nat.le_mul_of_pos_right m (by positivity))
    have he : sigma 1 b = sigma 1 m * (x^2+x+1) := sigma_update hm0 hp
    have hstep : move (sigma 1 m,3*m) = (sigma 1 b,3*b) := by
      change (sigma 1 m * ((p^((3*m).factorization p+1))^2+
        p^((3*m).factorization p+1)+1), 3*m*(p^((3*m).factorization p+1))^2) = _
      rw [extra_three hm0 hne, he, mul_assoc 3]
    have hval (q : ℕ) : (sigma 1 b).factorization q =
        (sigma 1 m).factorization q + (x^2+x+1).factorization q := by
      rw [he, Nat.factorization_mul (sigma_pos _ _ hm0).ne' (by positivity), Finsupp.add_apply]
    have hother {q : ℕ} (hq : q.Prime) (hd : q ≠ p) :
        b.factorization q = m.factorization q :=
      (new_height hm0 hp q hq).trans (if_neg hd)
    have hb3 := hother Nat.prime_three hne.symm
    have hs3 := hval 3
    rw [phi_three hx hxr] at hs3
    have heq (q : ℕ) (hq : q.Prime) (hqr : q%3 = 2) :
        (sigma 1 b).factorization q = b.factorization q := by
      rw [hval, Nat.factorization_eq_zero_of_not_dvd (inert_prime hq hqr), add_zero,
        hf q hq hqr, hother hq (by omega)]
    have bp : b.factorization p + 1 = 3*(m.factorization p + 1) := by
      have h := new_height hm0 hp p hp
      rw [if_pos rfl] at h
      change b.factorization p = _ at h
      omega
    have bk (q : ℕ) (hq : q.Prime) (hq3 : q ≠ 3) :
        ∃ k : ℕ, b.factorization q + 1 = 3^k := by
      obtain ⟨k,hkq⟩ := hk q hq hq3
      by_cases h : q = p
      · subst q
        exact ⟨k+1, by rw [bp,hkq,pow_succ']⟩
      exact ⟨k, by rw [hother hq h,hkq]⟩
    have bl (q : ℕ) (hq : q.Prime) (hqr : q%3 = 1) (hd : q ∣ b) :
        b.factorization q + 1 ≤ 3*(sigma 1 b).factorization q := by
      rw [hval]
      by_cases h : q = p
      · subst q
        omega
      have hqm := (hq.dvd_mul.mp hd).resolve_right (fun hdx =>
        diff_prime hp hq h (hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hdx)))
      rw [hother hq h]
      have := hl q hq hqr hqm
      omega
    obtain ⟨w, hw,hw1,hd,h3,hs,hwf,hwk,hwl,hmin⟩ :=
      ih hb (by omega) heq bk bl
    refine ⟨w, ?_,hw1,(dvd_mul_right m (x^2)).trans hd,h3.trans hb3,by omega,?_,hwk,hwl,?_⟩
    · rw [Function.iterate_succ_apply,hstep,hw]
    · intro q hq hrq
      exact ⟨(hwf q hq hrq).1, (hwf q hq hrq).2.trans (hother hq (by omega))⟩

    · intro d hd0 hmd hfix hdk hstable
      have hpw : b.factorization p ≤ w.factorization p :=
        (Nat.factorization_le_iff_dvd (by omega : b ≠ 0) (by omega : w ≠ 0)).mpr hd p
      have hlt : m.factorization p < d.factorization p := by
        by_cases h : d.factorization p < w.factorization p
        · have hsig := sigma_mono hm0 hd0 hmd hfix
            (fun q hq hrq => hk q hq (by omega)) hdk
          have hle := (Nat.factorization_le_iff_dvd (sigma_pos _ _ hm0).ne'
            (sigma_pos _ _ hd0).ne').mpr hsig p
          exact hg.trans_le (hle.trans (hstable p hp hr h))
        omega
      have hbd : b ∣ d := force_next hp hm0 hd0 hmd hlt (hk p hp hne) (hdk p hp hr)
      exact hmin d hd0 hbd (fun q hq hrq =>
        (hfix q hq hrq).trans (hother hq (by omega)).symm) hdk hstable

lemma minimum_state {m w : ℕ} (hm : 1 < m) (hw : 1 < w)
    (hns : ∀ p : ℕ, p.Prime → p%3 = 1 → ¬ p ∣ m)
    (hw3 : w.factorization 3 = m.factorization 3)
    (hwf : ∀ p : ℕ, p.Prime → p%3 = 2 → w.factorization p = m.factorization p)
    (hmin : (∀ d : ℕ, d ≠ 0 → m ∣ d →
        (∀ p : ℕ, p.Prime → p%3 ≠ 1 → d.factorization p = m.factorization p) →
        (∀ p : ℕ, p.Prime → p%3 = 1 → ∃ k : ℕ, d.factorization p + 1 = 3^k) →
        (∀ p : ℕ, p.Prime → p%3 = 1 → d.factorization p < w.factorization p →
          (sigma 1 d).factorization p ≤ d.factorization p) → w ∣ d)) :
    (∀ d ∈ w.divisors,
      (∀ p ∈ w.primeFactors, p%3 ≠ 1 → d.factorization p = w.factorization p) →
      (∀ p ∈ w.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
      (∀ p ∈ w.primeFactors, p%3 = 1 → d.factorization p < w.factorization p →
        (sigma 1 d).factorization p ≤ d.factorization p) → d = w) := by
  intro d hd hfix hdk hstable
  have hdw := (Nat.mem_divisors.mp hd).1
  have hw0 : w ≠ 0 := by omega
  have hd0 : d ≠ 0 := by rintro rfl; simp at hdw; omega
  have away (p : ℕ) (hp : p.Prime) (hn : p ∉ w.primeFactors) :
      w.factorization p = 0 ∧ d.factorization p = 0 := by
    have hnd : ¬ p ∣ w := fun h => hn (Nat.mem_primeFactors.mpr ⟨hp,h,hw0⟩)
    exact ⟨Nat.factorization_eq_zero_of_not_dvd hnd,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (h.trans hdw))⟩
  have he (p : ℕ) (hp : p.Prime) (hr : p%3 ≠ 1) :
      d.factorization p = m.factorization p := by
    have h : d.factorization p = w.factorization p := by
      by_cases hn : p ∈ w.primeFactors
      · exact hfix p hn hr
      exact (away p hp hn).2.trans (away p hp hn).1.symm
    rw [h]
    by_cases h3 : p = 3
    · subst p; exact hw3
    have hn : p%3 ≠ 0 := fun h =>
      diff_prime hp Nat.prime_three (Ne.symm h3) (Nat.dvd_of_mod_eq_zero h)
    exact hwf p hp (by omega)
  have hmd : m ∣ d := by
    apply (Nat.factorization_le_iff_dvd (by omega) hd0).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hr : p%3 = 1
      · rw [Nat.factorization_eq_zero_of_not_dvd (hns p hp hr)]
        exact Nat.zero_le _
      exact (he p hp hr).symm.le
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  refine Nat.dvd_antisymm hdw (hmin d hd0 hmd he ?_ ?_)
  · intro p hp hr
    by_cases hn : p ∈ w.primeFactors
    · exact hdk p hn hr
    exact ⟨0,by rw [(away p hp hn).2];rfl⟩
  · intro p hp hr hl
    by_cases hn : p ∈ w.primeFactors
    · exact hstable p hn hr hl
    have hz := (away p hp hn).1
    omega

lemma seed_product (J : Finset ℕ) (r : ℕ → ℕ)
    (hj : ∀ p ∈ J, p.Prime) (hr : ∀ p ∈ J, 1 < r p) :
    let m := ∏ p ∈ J, p^(r p-1)
    m ≠ 0 ∧ m.primeFactors = J ∧
    (∀ p ∈ J, m.factorization p + 1 = r p) ∧
    sigma 1 m = ∏ p ∈ J, ∑ i ∈ range (r p), p^i := by
  intro m
  have h0 (p : ℕ) (h : p ∈ J) : p^(r p-1) ≠ 0 := pow_ne_zero _ (hj p h).ne_zero
  have hm : m ≠ 0 := prod_ne_zero_iff.mpr h0
  have he (p : ℕ) (h : p ∈ J) : m.factorization p + 1 = r p := by
    unfold m
    rw [Nat.factorization_prod h0,Finsupp.finsetSum_apply,sum_eq_single_of_mem p h]
    · rw [Nat.factorization_pow_self (hj p h)]
      have := hr p h
      omega
    intro q hq hd
    exact Nat.factorization_eq_zero_of_not_dvd fun hdv =>
      diff_prime (hj q hq) (hj p h) hd.symm ((hj p h).dvd_of_dvd_pow hdv)
  have hset : m.primeFactors = J := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
      have hh := hp.factorization_pos_of_dvd hm hd
      by_contra hn
      unfold m at hh
      rw [Nat.factorization_prod h0,Finsupp.finsetSum_apply,
        sum_eq_zero (fun q hq => Nat.factorization_eq_zero_of_not_dvd
          (fun hq' => diff_prime (hj q hq) hp (by rintro rfl; contradiction)
            (hp.dvd_of_dvd_pow hq')))] at hh
      omega
    · intro h
      apply Nat.mem_primeFactors.mpr
      refine ⟨hj p h, ?_, hm⟩
      by_contra hn
      have hh := he p h
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at hh
      have := hr p h
      omega
  refine ⟨hm,hset,he,?_⟩
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm,hset]
  exact prod_congr rfl fun p h => by simp only [he p h, mul_one]

set_option maxHeartbeats 600000 in
lemma initial_state (t : ℕ) (ht : 3 ≤ t) :
    let D := ∑ i ∈ range t, 3^i
    let E := D.primeFactors.filter fun q => q%3 = 2
    let J := ({3} : Finset ℕ) ∪ E
    let r := fun p : ℕ => if p%3 = 2 then D.factorization p+1 else t
    (∀ p ∈ J, 1 < r p ∧ Odd (r p)) →
    (∀ p ∈ E, r p / 3^((r p).factorization 3) = if p ∈ ({3} : Finset ℕ) then t else 1) →
    let m := ∏ p ∈ J, p^(r p-1)
    1 < m ∧ m.factorization 3 + 1 = t ∧
    sigma 1 m = (∏ p ∈ J, ∑ i ∈ range (r p), p^i) ∧
    (sigma 1 m).factorization 3 = 0 ∧
    (∀ p : ℕ, p.Prime → p%3 = 2 →
      (sigma 1 m).factorization p = m.factorization p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 3 → ∃ k : ℕ, m.factorization p + 1 = 3^k) ∧
    (∀ p : ℕ, p.Prime → p%3 = 1 → ¬ p ∣ m) := by
  intro D E J r hr he m
  have hd : 0 < D := sum_pos (fun _ _ => pow_pos (by decide) _) ⟨0,mem_range.mpr (by omega)⟩
  have hE {p : ℕ} (h : p ∈ E) : p.Prime ∧ p%3 = 2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have h3 : 3 ∈ J := mem_union_left _ (mem_singleton_self _)
  have h3r : r 3 = t := if_neg (by decide)
  have h3e : 3 ∉ E := by intro h; have := (hE h).2; omega
  have hJ (p : ℕ) (h : p ∈ J) : p.Prime ∧ p%3 ≠ 1 := by
    rcases mem_union.mp h with h|h
    · rw [mem_singleton.mp h]
      exact ⟨Nat.prime_three,by decide⟩
    exact ⟨(hE h).1, by have := (hE h).2; omega⟩
  have hpwr (p : ℕ) (h : p ∈ E) : r p = 3^((r p).factorization 3) := by
    have e := he p h
    rw [if_neg (show p ∉ ({3} : Finset ℕ) by
      rw [mem_singleton]; intro hp; exact h3e (hp ▸ h))] at e
    exact power_eq e
  obtain ⟨hm,hset,hval,hs⟩ := seed_product J r (fun p h => (hJ p h).1) (fun p h => (hr p h).1)
  have hmp {p : ℕ} (hp : p.Prime) (h : p ∣ m) : p ∈ J :=
    hset ▸ Nat.mem_primeFactors.mpr ⟨hp,h,hm⟩
  have hge (p : ℕ) (h : p ∈ J) : (∑ i ∈ range (r p), p^i) ≠ 0 :=
    (sum_pos (fun _ _ => pow_pos (hJ p h).1.pos _)
      ⟨0,mem_range.mpr (by have := (hr p h).1; omega)⟩).ne'
  have h1 : 1 < m := by
    have hm3 : 3 ∣ m := Nat.dvd_of_mem_primeFactors (hset.symm ▸ h3)
    exact Nat.prime_three.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hm3)
  refine ⟨h1,(hval 3 h3).trans h3r,hs,?_,?_,?_,?_⟩
  · rw [hs,Nat.factorization_prod hge,Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro p h
    obtain ⟨k,hk⟩ := (hr p h).2
    rw [hk,local_three (hJ p h).1.one_lt, if_neg (hJ p h).2]
  · intro q hq hqr
    have eq : m.factorization q = D.factorization q := by
      by_cases h : q ∣ D
      · have hj : q ∈ J := mem_union_right _ (mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hq,h,hd.ne'⟩,hqr⟩)
        have hh := hval q hj
        unfold r at hh
        rw [if_pos hqr] at hh
        exact Nat.succ.inj hh
      have hn : ¬ q ∣ m := by
        intro hq'
        rcases mem_union.mp (hmp hq hq') with h'|h'
        · have := mem_singleton.mp h'; omega
        exact h (Nat.dvd_of_mem_primeFactors (mem_filter.mp h').1)
      rw [Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_eq_zero_of_not_dvd h]
    rw [eq,hs,Nat.factorization_prod hge,Finsupp.finsetSum_apply,sum_eq_single_of_mem 3 h3]
    · rw [h3r]
    intro p h hn
    have hp : p ∈ E := (mem_union.mp h).resolve_left (by simpa)
    rw [hpwr p hp]
    exact Nat.factorization_eq_zero_of_not_dvd
      (inert_block hq hqr (hE hp).1.one_lt _)
  · intro p hp hne
    by_cases h : p ∣ m
    · have hj := hmp hp h
      have hpe : p ∈ E := (mem_union.mp hj).resolve_left (by simpa)
      exact ⟨_,(hval p hj).trans (hpwr p hpe)⟩
    exact ⟨0, by rw [Nat.factorization_eq_zero_of_not_dvd h,pow_zero,zero_add]⟩
  · intro p hp hpr h
    exact ((hJ p (hmp hp h)).2 hpr).elim

lemma finish_ratio {m : ℕ} (hm : 1 < m)
    (hv : (sigma 1 m).factorization 3 = m.factorization 3)
    {x : ℕ} (hx : sigma 1 m / (sigma 1 m).gcd (3*m) = x^2) :
    ∃ b : ℕ, 0 < b ∧ b ∣ m ∧ ¬ 3 ∣ b ∧ b.Coprime x ∧
      sigma 1 m * b = m*x^2 ∧ b < x^2 := by
  let g := (sigma 1 m).gcd (3*m)
  have hs := sigma_ratio hm
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg1 : g ∣ sigma 1 m := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 3*m := Nat.gcd_dvd_right _ _
  have hq : g * x^2 = sigma 1 m := by
    rw [← hx]
    exact Nat.mul_div_cancel' hg1
  have he : g.factorization 3 = m.factorization 3 := by
    unfold g
    rw [Nat.factorization_gcd (by omega) (by omega), Finsupp.inf_apply, hv,
      Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply]
    omega
  have h3 : 3 ∣ 3*m/g := by
    by_contra h
    have hh := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_div hg2,Finsupp.tsub_apply,he,
      Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.prime_three.factorization_self] at hh
    omega
  obtain ⟨b,hb⟩ := h3
  have hm' : m = g*b := by
    have e := Nat.mul_div_cancel' hg2
    change g*(3*m/g) = 3*m at e
    rw [hb,mul_left_comm] at e
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) e).symm
  have hb0 : b ≠ 0 := by intro e; rw [e,mul_zero] at hm'; omega
  have hbc : ¬ 3 ∣ b := by
    intro h
    have hh := Nat.prime_three.factorization_pos_of_dvd hb0 h
    conv_rhs at he => rw [hm', Nat.factorization_mul hg.ne' hb0, Finsupp.add_apply]
    omega
  have hc : b.Coprime x := by
    have h := Nat.coprime_div_gcd_div_gcd (m := sigma 1 m) (n := 3*m) (by omega)
    change (sigma 1 m / g).Coprime (3*m / g) at h
    rw [hb, show sigma 1 m / g = x^2 from hx] at h
    exact h.symm.of_dvd (dvd_mul_left _ _) (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨b, Nat.pos_of_ne_zero hb0, ⟨g, hm'.trans (mul_comm _ _)⟩, hbc, hc, ?_, ?_⟩
  · rw [← hq, mul_right_comm, ← hm']
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [hq,← hm']
    exact hs

lemma square_count {m q : ℕ} (hm : 1 < m) (hq : q.Prime) (hq3 : q ≠ 3)
    (hx : sigma 1 m / (sigma 1 m).gcd (3*m) = (q^(m.factorization q+1))^2) :
    (sigma 1 m).factorization q + 1 = 3*(m.factorization q+1) := by
  have hs := sigma_ratio hm
  have hc := congrArg (fun n : ℕ => n.factorization q) hx
  rw [red_val (by omega) (by omega), extra_three (by omega) hq3, ← pow_mul,
      Nat.factorization_pow_self hq] at hc
  omega

lemma seed_bound {t : ℕ} (ht : 3 ≤ t) (ho : Odd t) :
    let D := ∑ i ∈ range t, 3^i
    let E := D.primeFactors.filter fun q => q%3 = 2
    let J := ({3} : Finset ℕ) ∪ E
    (J.card+t ≤ 15 → 5 ∈ E) → 15 ≤ t := by
  intro D E J h5
  have h : ¬ J.card+t ≤ 15 := fun hl =>
    seed_five ho (Nat.dvd_of_mem_primeFactors (mem_filter.mp (h5 hl)).1)
  by_contra! hl
  obtain ⟨i,hi⟩ := ho
  have hcases : t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 := by omega
  apply h
  dsimp only [J,E,D]
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma root_ordered {q x y : ℕ} (hq : q.Prime) (hr : q % 3 = 1)
    (hx : x % 3 = 1) (hy : y % 3 = 1) (hb : x < q) (hl : y < x)
    (hdx : q ∣ x^2+x+1) (hdy : q ∣ y^2+y+1) : False := by
  have h : q ∣ (x-y)*(x+y+1) := by
    have he : (x-y)*(x+y+1) + (y^2+y+1) = x^2+x+1 := by
      obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le hl.le
      rw [he,Nat.add_sub_cancel_left]
      ring
    rw [← he] at hdx
    exact (Nat.dvd_add_iff_left hdy).mpr hdx
  rcases hq.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨d,hd⟩ := h
  have hd1 : d = 1 := by
    rcases d with _|_|d
    · simp at hd
    · rfl
    rw [Nat.mul_succ,Nat.mul_succ] at hd
    omega
  rw [hd1,mul_one] at hd
  omega

lemma small_root {q x y : ℕ} (hq : q.Prime) (hr : q % 3 = 1)
    (hx : x % 3 = 1) (hy : y % 3 = 1) (hbx : x < q) (hby : y < q)
    (hdx : q ∣ x^2+x+1) (hdy : q ∣ y^2+y+1) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (root_ordered hq hr hy hx hby h hdy hdx).elim
  · exact h
  · exact (root_ordered hq hr hx hy hbx h hdx hdy).elim

lemma small_val {q x : ℕ} (hq : 1 < q) (h : x < q) :
    (x^2+x+1).factorization q ≤ 1 := by
  by_contra! ht
  have hd : q^2 ∣ x^2+x+1 :=
    (pow_dvd_pow q ht).trans (Nat.ordProj_dvd _ _)
  have h1 := Nat.le_of_dvd (by positivity) hd
  nlinarith [Nat.pow_le_pow_left (show x+1 ≤ q by omega) 2]

lemma remove_one_prime {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    ∃ u : ℕ, u ≠ 0 ∧ ¬ q ∣ u ∧ n = u*q^(n.factorization q) ∧
      ∀ p : ℕ, p.Prime → p ≠ q → u.factorization p = n.factorization p := by
  let u := n / q^(n.factorization q)
  have he : u*q^(n.factorization q) = n :=
    (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
  have hu : u ≠ 0 := by intro h; rw [h, zero_mul] at he; exact hn he.symm
  refine ⟨u,hu,Nat.not_dvd_ordCompl hq hn,he.symm,?_⟩
  intro p hp hne
  have hd : ¬ p ∣ q^(n.factorization q) := fun h =>
    diff_prime hq hp hne (hp.dvd_of_dvd_pow h)
  conv_rhs => rw [← he, Nat.factorization_mul hu (pow_ne_zero _ hq.ne_zero),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]

lemma bound_away {m q : ℕ} (hm : 1 < m) (hq : q.Prime)
    (hx : sigma 1 m / (sigma 1 m).gcd (3*m) = (q^(m.factorization q+1))^2)
    {p : ℕ} (hp : p.Prime) (hne : p ≠ q) (hp3 : p ≠ 3) :
    (sigma 1 m).factorization p ≤ m.factorization p := by
  have hs := sigma_ratio hm
  have hd : ¬ p ∣ (q^(m.factorization q+1))^2 := fun h =>
    diff_prime hq hp hne (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
  have h := congrArg (fun n : ℕ => n.factorization p) hx
  rw [red_val (by omega) (by omega), extra_three (by omega) hp3,
    Nat.factorization_eq_zero_of_not_dvd hd] at h
  omega

lemma normalize_height {e d : ℕ} (_hd : 0 < d) (hde : d ≤ e)
    (hk : ∃ k : ℕ, e+1 = 3^k) (he : e+1 ≤ 3*d) :
    e = 3^(Nat.log 3 d + 1) - 1 := by
  obtain ⟨k,hk⟩ := hk
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    have hlo : 3^k ≤ d := by rw [pow_succ] at hk; omega
    have hup : d < 3^(k+1) := by omega
    have hlog : Nat.log 3 d = k := Nat.log_eq_of_pow_le_of_lt_pow hlo hup
    rw [hlog,← hk, Nat.add_sub_cancel]

set_option maxHeartbeats 800000 in
lemma core_spec {m q : ℕ} (hm : 1 < m)
    (hv : (sigma 1 m).factorization 3 = m.factorization 3)
    (hf : ∀ p : ℕ, p.Prime → p%3 = 2 → (sigma 1 m).factorization p = m.factorization p)
    (hk : ∀ p : ℕ, p.Prime → p ≠ 3 → ∃ k : ℕ, m.factorization p + 1 = 3^k)
    (hl : ∀ p : ℕ, p.Prime → p%3 = 1 → p ∣ m →
      m.factorization p + 1 ≤ 3 * (sigma 1 m).factorization p)
    (hq : q.Prime) (qr : q%3 = 1)
    (hx : sigma 1 m / (sigma 1 m).gcd (3*m) = (q^(m.factorization q+1))^2) :
    ∃ c u : ℕ, c ≠ 0 ∧ u ≠ 0 ∧ ¬ q ∣ c ∧ ¬ q ∣ u ∧
      sigma 1 m = c*q^((sigma 1 m).factorization q) ∧ m = u*q^(m.factorization q) ∧
      c.factorization 3 = m.factorization 3 ∧ u.primeFactors = c.primeFactors ∧
      (∀ p ∈ c.primeFactors, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k) ∧
      (∀ p ∈ c.primeFactors, u.factorization p =
        if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)-1 else c.factorization p) := by
  have hs := sigma_ratio hm
  obtain ⟨c,hc,hcq,he,hcv⟩ := remove_one_prime (by omega : sigma 1 m ≠ 0) hq
  obtain ⟨u,hu,huq,hmq,huv⟩ := remove_one_prime (by omega : m ≠ 0) hq
  have hg (p : ℕ) (hp : p.Prime) (hn : p ≠ q) (hr : p%3 ≠ 1) :
      c.factorization p = u.factorization p := by
    rw [hcv p hp hn, huv p hp hn]
    by_cases h3 : p = 3
    · exact h3.symm ▸ hv
    have hh : p%3 ≠ 0 := fun h =>
      diff_prime hp Nat.prime_three (Ne.symm h3) (Nat.dvd_of_mod_eq_zero h)
    exact hf p hp (by omega)
  have hset : u.primeFactors = c.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
      have hn : p ≠ q := by rintro rfl; contradiction
      have hd' := hp.factorization_pos_of_dvd hu hd
      refine Nat.mem_primeFactors.mpr ⟨hp,?_,hc⟩
      by_contra hnd
      have hz := Nat.factorization_eq_zero_of_not_dvd hnd
      by_cases hr : p%3 = 1
      · have hdm : p ∣ m := hd.trans (by rw [hmq]; exact dvd_mul_right _ _)
        have he' := hl p hp hr hdm
        rw [← hcv p hp hn, hz] at he'
        omega
      have := hg p hp hn hr
      omega
    · intro h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
      have hn : p ≠ q := by rintro rfl; contradiction
      have hd' := hp.factorization_pos_of_dvd hc hd
      refine Nat.mem_primeFactors.mpr ⟨hp,?_,hu⟩
      by_contra hnd
      have hz := Nat.factorization_eq_zero_of_not_dvd hnd
      by_cases hr : p%3 = 1
      · have he' := bound_away hm hq hx hp hn (by omega)
        rw [← hcv p hp hn, ← huv p hp hn,hz] at he'
        omega
      have := hg p hp hn hr
      omega
  refine ⟨c,u,hc,hu,hcq,huq,he,hmq,(hcv 3 Nat.prime_three (by omega)).trans hv,hset,?_,?_⟩
  · intro p hp hr
    have h := Nat.prime_of_mem_primeFactors hp
    rw [hcv p h (by omega), hf p h hr]
    exact hk p h (by omega)
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hn : p ≠ q := by rintro rfl; contradiction
  split
  · next hr =>
    have hdm : p ∣ m := (Nat.dvd_of_mem_primeFactors (hset.symm ▸ hp : p ∈ u.primeFactors)).trans
      (by rw [hmq]; exact dvd_mul_right _ _)
    have hp0 := hpr.factorization_pos_of_dvd hc hd
    rw [huv p hpr hn, hcv p hpr hn]
    rw [hcv p hpr hn] at hp0
    exact normalize_height hp0 (bound_away hm hq hx hpr hn (by omega))
      (hk p hpr (by omega)) (hl p hpr hr hdm)
  · next hr => exact (hg p hpr hn hr).symm

-- For a block whose last input is below q, a hit comes from a unique small root.
lemma small_block {q : ℕ} (hq : q.Prime) (hr : q%3 = 1) (k : ℕ)
    {x : ℕ} (hx : 1 < x) (hxr : x%3 = 1) (hxb : x^(3^k) < q)
    (hd : q ∣ ∑ i ∈ range (3^(k+1)), x^i) :
    (∑ i ∈ range (3^(k+1)), x^i).factorization q ≤ 1 ∧
    ∃ j : ℕ, 0 < j ∧ x^j < q ∧ q ∣ (x^j)^2+x^j+1 := by
  have hxq : x < q := lt_of_le_of_lt (Nat.le_self_pow (by positivity) _) hxb
  induction k generalizing x with
  | zero =>
    simp only [triple_blocks hx,pow_zero, sum_range_one,mul_one] at hd ⊢
    exact ⟨small_val hq.one_lt hxq,1,by decide,by simpa,by simpa using hd⟩
  | succ k ih =>
    have hx3 : 1 < x^3 := Nat.one_lt_pow (by decide) hx
    have h3r : x^3%3 = 1 := by rw [Nat.pow_mod,hxr]
    have h3b : (x^3)^(3^k) < q := by rw [← pow_mul,← pow_succ']; exact hxb
    have hxq' : x^3 < q := lt_of_le_of_lt (Nat.le_self_pow (by positivity) _) h3b
    have hpos : 0 < ∑ i ∈ range (3^(k+1)), (x^3)^i :=
      sum_pos (fun _ _ => pow_pos (by omega) _) ⟨0,mem_range.mpr (by positivity)⟩
    rw [triple_blocks hx] at hd ⊢
    rw [Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply]
    by_cases hd' : q ∣ ∑ i ∈ range (3^(k+1)), (x^3)^i
    · obtain ⟨hv,j,hj,hjq,hjd⟩ := ih hx3 h3r h3b hd' hxq'
      have hjr : (x^3)^j%3 = 1 := by rw [Nat.pow_mod,h3r,one_pow]; decide
      have hn : ¬ q ∣ x^2+x+1 := by
        intro h
        have he := small_root hq hr hxr hjr hxq hjq h hjd
        have hl : x < x^3 := by nlinarith [Nat.pow_le_pow_left (show 2 ≤ x by omega) 2]
        have hle : x^3 ≤ (x^3)^j := Nat.le_self_pow hj.ne' _
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add]
      exact ⟨hv,3*j,by positivity,by rw [pow_mul];exact hjq,by rw [pow_mul];exact hjd⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd',add_zero]
      exact ⟨small_val hq.one_lt hxq,1,by decide,by simpa,
        by simpa using (hq.dvd_mul.mp hd).resolve_right hd'⟩

lemma small_total {q : ℕ} (hq : q.Prime) (hr : q%3 = 1)
    (A : Finset ℕ) (r : ℕ → ℕ)
    (ha : ∀ p ∈ A, Nat.Prime p ∧ p%3 = 1 ∧
      ∃ k : ℕ, r p = 3^(k+1) ∧ p^(3^k) < q) :
    (∑ p ∈ A, (∑ i ∈ range (r p), p^i).factorization q) ≤ 1 := by
  have block (p : ℕ) (hp : p ∈ A) (hd : q ∣ ∑ i ∈ range (r p), p^i) :
      (∑ i ∈ range (r p), p^i).factorization q ≤ 1 ∧
      ∃ j : ℕ, 0 < j ∧ p^j < q ∧ q ∣ (p^j)^2+p^j+1 := by
    obtain ⟨h,hh,k,hk,hb⟩ := ha p hp
    rw [hk] at hd ⊢
    exact small_block hq hr k h.one_lt hh hb hd
  by_cases he : ∃ p ∈ A, q ∣ ∑ i ∈ range (r p), p^i
  · obtain ⟨p,hp,hd⟩ := he
    obtain ⟨hv,j,hj,hb,hdj⟩ := block p hp hd
    rw [sum_eq_single_of_mem p hp]
    · exact hv
    intro s hs hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd'
    obtain ⟨_,k,hk,hb',hdk⟩ := block s hs hd'
    have hpj : (p^j)%3 = 1 := by rw [Nat.pow_mod, (ha p hp).2.1, one_pow]; decide
    have hsk : (s^k)%3 = 1 := by rw [Nat.pow_mod, (ha s hs).2.1, one_pow]; decide
    have hh := small_root hq hr hpj hsk hb hb' hdj hdk
    have hs' : s ∣ p^j := by rw [hh]; exact dvd_pow_self _ hk.ne'
    exact diff_prime (ha p hp).1 (ha s hs).1 hne ((ha s hs).1.dvd_of_dvd_pow hs')
  · rw [sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd
      (fun hd => he ⟨p,hp,hd⟩))]
    decide

lemma large_sources {c q : ℕ} (hq : q.Prime) (hqr : q%3 = 1) :
    let A := c.primeFactors
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    let G := fun p => ∑ i ∈ range (r p), p^i
    let L := A.filter fun p => p%3 ≠ 1 ∨ q ≤ p^(3^(Nat.log 3 (c.factorization p)))
    q^((A.prod G).factorization q - 1) ∣ L.prod G := by
  intro A r G L
  have hL : L ⊆ A := filter_subset _ _
  have hG (p : ℕ) (hp : p ∈ A) : G p ≠ 0 := by
    have hp' : 0 < r p := by unfold r; split <;> positivity
    exact (sum_pos (fun _ _ => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      ⟨0,mem_range.mpr hp'⟩).ne'
  have hsmall : (∑ p ∈ A \ L, (G p).factorization q) ≤ 1 := by
    apply small_total hq hqr _ r
    intro p hp
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    have hh : ¬ (p%3 ≠ 1 ∨ q ≤ p^(3^(Nat.log 3 (c.factorization p)))) :=
      fun hd => hn (mem_filter.mpr ⟨h,hd⟩)
    have hr : p%3 = 1 := by omega
    exact ⟨Nat.prime_of_mem_primeFactors h,hr,Nat.log 3 (c.factorization p),if_pos hr,by omega⟩
  have hle : (A.prod G).factorization q - 1 ≤ (L.prod G).factorization q := by
    rw [Nat.factorization_prod hG,Nat.factorization_prod (fun p hp => hG p (hL hp)),
      Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
    have h := sum_sdiff hL (f := fun p => (G p).factorization q)
    omega
  exact (pow_dvd_pow q hle).trans (Nat.ordProj_dvd _ _)

lemma core_product {c u : ℕ} (hu : u ≠ 0) (hset : u.primeFactors = c.primeFactors)
    (hval : ∀ p ∈ c.primeFactors, u.factorization p =
        if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)-1 else c.factorization p) :
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    sigma 1 u = ∏ p ∈ c.primeFactors, ∑ i ∈ range (r p), p^i := by
  intro r
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hu,hset]
  apply prod_congr rfl
  intro p hp
  have he : u.factorization p + 1 = r p := by
    rw [hval p hp]
    unfold r
    split
    · exact Nat.sub_add_cancel (by positivity : 0 < 3^(Nat.log 3 (c.factorization p)+1))
    · rfl
  simp only [he,mul_one]

lemma divide_common {c S b d : ℕ} (hc : c ≠ 0) (hb : 0 < b)
    (he : S*b = c*d) (hcop : b.Coprime d) :
    c / S.gcd c = b ∧ S / S.gcd c = d := by
  have hg : 0 < S.gcd c := Nat.gcd_pos_of_pos_right S (Nat.pos_of_ne_zero hc)
  have he' : S / S.gcd c * b = c / S.gcd c * d := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),he]
  have hc' : c / S.gcd c = b := by
    apply Nat.dvd_antisymm
    · exact (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
        (he'.symm ▸ dvd_mul_right _ _)
    · exact hcop.dvd_of_dvd_mul_right (he' ▸ dvd_mul_left _ _)
  rw [hc', mul_comm b] at he'
  exact ⟨hc', Nat.eq_of_mul_eq_mul_right hb he'⟩

lemma recover_base {q a : ℕ} (hq : q.Prime) (ha : 3 ≤ a) :
    ( (∑ i ∈ range a, q^i) - 1).gcd (q^(3*a-1)) = q := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, a = j+1+1 := ⟨a-2,by omega⟩
  subst a
  let R := ∑ i ∈ range (j+1), q^i
  have hs : (∑ i ∈ range (j+1+1), q^i) - 1 = q*R := by
    rw [sum_range_succ',pow_zero,Nat.add_sub_cancel]
    unfold R
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => pow_succ' _ _
  have hR : q.Coprime R := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    unfold R at h
    rw [sum_range_succ'] at h
    have hd : q ∣ ∑ i ∈ range j, q^(i+1) :=
      dvd_sum fun _ _ => dvd_pow_self _ (by omega)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
  rw [hs,show 3*(j+1+1)-1 = (3*j+4)+1 by omega, pow_succ' q (3*j+4),
    Nat.gcd_mul_left, (hR.symm.pow_right _).gcd_eq_one, mul_one]

lemma layer_bound {p c q j : ℕ} (hp : p%3 = 1) (hp1 : 1 < p)
    (hq : q.Prime) (hcq : ¬ q ∣ c)
    (hmem : p = q ∨ p ∈ c.primeFactors)
    {N : ℕ} (hd : (∑ i ∈ range (3^j), p^i) ∣ c*q^N) :
    j ≤ (c.primeFactors.filter fun r => r%3 = 1).card := by
  let P := c.primeFactors.filter fun r => r%3 = 1
  let T := insert q P
  have hn : q ∉ P := fun h => hcq (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
  have hpt : p ∈ T := mem_insert.mpr (hmem.imp_right fun h => mem_filter.mpr ⟨h,hp⟩)
  have hcard : (T.erase p).card = P.card := by
    rw [card_erase_of_mem hpt]
    unfold T
    rw [card_insert_of_notMem hn, Nat.add_sub_cancel]
  let f := fun i : ℕ => (3:ℕ)^(i+1)
  let g := fun r : ℕ => orderOf (p : ZMod r)
  have hi : Function.Injective f := by
    intro x y h
    exact Nat.succ.inj (le_antisymm
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h.ge))
  have hsub : (range j).image f ⊆ (T.erase p).image g := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hi' : i+1 ≤ j := mem_range.mp hi
    have hf : 1 < f i := Nat.one_lt_pow (by omega) (by decide)
    obtain ⟨r,hr,ho⟩ := exists_prime_of_exact_odd_order (p:=p) (by omega) hf
      ((by decide : Odd (3:ℕ)).pow)
    have hrp : r ≠ p := by
      intro h; subst r
      let _ : Fact p.Prime := ⟨hr⟩
      rw [ZMod.natCast_self,orderOf_zero] at ho
      omega
    have hrd : r ∣ c*q^N :=
      (prime_dvd_geometric_sum_of_exact_order hf hr ho (pow_dvd_pow 3 hi')).trans hd
    have ht : r ∈ T := by
      rcases hr.dvd_mul.mp hrd with hd'|hd'
      · have h3 : 3 ∣ r-1 :=
          (dvd_pow_self 3 (by omega : i+1 ≠ 0)).trans (index_dvd hr ho (Nat.zero_lt_one.trans hf))
        have hc : c ≠ 0 := by rintro rfl; exact hcq (dvd_zero _)
        have := hr.one_lt
        exact mem_insert_of_mem (mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hr,hd',hc⟩,by omega⟩)
      have eq := hr.dvd_of_dvd_pow hd'
      exact mem_insert.mpr (Or.inl ((hq.dvd_iff_eq hr.ne_one).mp eq).symm)
    exact mem_image.mpr ⟨r,mem_erase.mpr ⟨hrp,ht⟩,ho⟩
  have hh := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hi, card_range, hcard] at hh
  exact hh

lemma three_of_block {p j : ℕ} (hp : 1 < p) (hr : p%3 = 1) :
    (∑ i ∈ range (3^j), p^i).factorization 3 = j := by
  have ho : Odd (3^j : ℕ) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨a,ha⟩ := ho
  rw [ha,local_three hp, if_pos hr,← ha,Nat.factorization_pow_self Nat.prime_three]

set_option maxHeartbeats 800000 in
lemma layer_budget {c q k : ℕ} (hc : c ≠ 0) (ho : Even (c.factorization 3))
    (hi : ∀ p ∈ c.primeFactors, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k)
    (hq : q.Prime) (hqr : q%3 = 1) (hcq : ¬ q ∣ c) :
    let A := c.primeFactors
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    let G := fun p => ∑ i ∈ range (r p), p^i
    let n := (A.filter fun p => p%3 = 1).card
    A.prod G * (∑ i ∈ range (3^k), q^i) = c*q^(3*3^k-1) →
    c.factorization 3 ≤ n*(n+1) ∧ k ≤ n ∧ n+k ≤ c.factorization 3 := by
  intro A r G n he
  let P := A.filter fun p => p%3 = 1
  have hG (p : ℕ) (hp : p ∈ A) : G p ≠ 0 := by
    have hr : 0 < r p := by unfold r; split <;> positivity
    exact (sum_pos (fun _ _ => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      ⟨0,mem_range.mpr hr⟩).ne'
  have hq0 : 0 < ∑ i ∈ range (3^k), q^i :=
    sum_pos (fun _ _ => pow_pos hq.pos _) ⟨0,mem_range.mpr (by positivity)⟩
  have hd : A.prod G ∣ c*q^(3*3^k-1) := ⟨_,he.symm⟩
  have hk : k ≤ n := layer_bound hqr hq.one_lt hq hcq (.inl rfl)
    (show (∑ i ∈ range (3^k), q^i) ∣ c*q^(3*3^k-1) from he ▸ dvd_mul_left _ _)
  have hval := congrArg (fun m : ℕ => m.factorization 3) he
  have h3q : ¬ 3 ∣ q^(3*3^k-1) := fun h =>
    (show ¬ 3 ∣ q by omega) (Nat.prime_three.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hG) hq0.ne',
    Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3q,add_zero,three_of_block hq.one_lt hqr,
    Nat.factorization_prod hG,Finsupp.finsetSum_apply] at hval
  let w := fun p : ℕ => (G p).factorization 3
  have hs : ∑ p ∈ P, w p = ∑ p ∈ A, w p := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hr : p%3 ≠ 1 := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    have hre : r p = c.factorization p + 1 := if_neg hr
    have hodd : Odd (c.factorization p + 1) := by
      by_cases hp3 : p = 3
      · subst p
        obtain ⟨i,hh⟩ := ho
        exact ⟨i, by omega⟩
      have hz : p%3 ≠ 0 := fun h =>
        diff_prime hpr Nat.prime_three (Ne.symm hp3) (Nat.dvd_of_mod_eq_zero h)
      obtain ⟨j,hj⟩ := hi p hp (by omega)
      rw [hj]
      exact (by decide : Odd (3:ℕ)).pow
    obtain ⟨i,hh⟩ := hodd
    unfold w G
    rw [hre,hh,local_three hpr.one_lt,if_neg hr]
  have hbounds (p : ℕ) (hp : p ∈ P) : 1 ≤ w p ∧ w p ≤ n := by
    obtain ⟨h,hr⟩ := mem_filter.mp hp
    have hp1 := (Nat.prime_of_mem_primeFactors h).one_lt
    have hre : r p = 3^(Nat.log 3 (c.factorization p)+1) := if_pos hr
    have hd' := (dvd_prod_of_mem G h).trans hd
    unfold G at hd'
    unfold w G
    rw [hre] at hd' ⊢
    rw [three_of_block hp1 hr]
    exact ⟨by omega,layer_bound hr hp1 hq hcq (.inr h) hd'⟩
  have hlo : n ≤ ∑ p ∈ P, w p := by
    change P.card ≤ _
    simpa using (sum_le_sum (s:=P) (f := fun _ => 1) (g := w) fun p hp => (hbounds p hp).1)
  have hup : ∑ p ∈ P, w p ≤ n*n := by
    have h := sum_le_sum (s:=P) (f:=w) (g:=fun _ => n) fun p hp => (hbounds p hp).2
    rw [sum_const,smul_eq_mul] at h
    exact h
  change (∑ p ∈ A, w p)+k = c.factorization 3 at hval
  rw [← hs] at hval
  exact ⟨by rw [Nat.mul_add,mul_one];omega,hk,by omega⟩

lemma rounded_product {c u : ℕ} (hu : u ≠ 0) (hset : u.primeFactors = c.primeFactors)
    (hval : ∀ p ∈ c.primeFactors, u.factorization p =
        if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)-1 else c.factorization p) :
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    (∏ p ∈ c.primeFactors, p^(r p-1)) = u := by
  intro r
  calc
    _ = ∏ p ∈ c.primeFactors, p^(u.factorization p) := by
      apply prod_congr rfl
      intro p hp
      rw [hval p hp]
      unfold r
      split <;> simp
    _ = u := by rw [← hset]; exact (Nat.prod_primeFactors_pow_factorization hu).symm

lemma sum_coprime {q a : ℕ} (hq : q.Prime) (ha : 0 < a) :
    (∑ i ∈ range a, q^i).Coprime q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  cases a with
  | zero => omega
  | succ j =>
    rw [sum_range_succ'] at h
    have hd : q ∣ ∑ i ∈ range j, q^(i+1) :=
      dvd_sum fun _ _ => dvd_pow_self _ (by omega)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)

lemma fresh_exclusion (one : H1) {c q : ℕ}
    (hc : c ≠ 0) (h3 : 14 ≤ c.factorization 3) (ho : Even (c.factorization 3))
    (hi : ∀ p ∈ c.primeFactors, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k)
    (hq : q.Prime) (hqr : q%3 = 1) (hcq : ¬ q ∣ c) :
    let A := c.primeFactors
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    let G := fun p => ∑ i ∈ range (r p), p^i
    (∏ p ∈ A, p^(r p-1)) < c*q^2 →
    let W := ∏ p ∈ A, p^(r p-1)
    (∀ d ∈ W.divisors,
        (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) →
        (∀ p ∈ W.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
        (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p < W.factorization p →
          (sigma 1 d).factorization p ≤ d.factorization p) → d = W) →
    A.prod G ≠ c*q^2 := by
  intro A r G hcost W hmin he
  have hd : c ∣ A.prod G := ⟨_, he⟩
  have hs : A.prod G / c = q^2 := by rw [he, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc)]
  have hroot : Nat.sqrt (A.prod G / c) = q := by rw [hs, Nat.sqrt_eq']
  have hv : (A.prod G).factorization q = 2 := by
    rw [he, Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hcq,Nat.factorization_pow_self hq,zero_add]
  have hl := large_sources (c:=c) hq hqr
  dsimp only at hl
  rw [hv, show 2-1 = (1:ℕ) by decide,pow_one] at hl
  obtain ⟨hup,_,hlo⟩ := layer_budget (k:=0) hc ho hi hq hqr hcq (by
    rw [pow_zero,sum_range_one,pow_zero,mul_one]
    exact he)
  have h := one c hc h3 ho hi hup hlo hd
  dsimp only at h
  rw [hroot] at h
  exact h hq hqr hcq hcost hl hmin hs

set_option maxHeartbeats 600000 in
lemma repeat_exclusion (many : H2) {c q a : ℕ}
    (hc : c ≠ 0) (h3 : 14 ≤ c.factorization 3) (ho : Even (c.factorization 3))
    (hi : ∀ p ∈ c.primeFactors, p%3 = 2 → ∃ k : ℕ, c.factorization p + 1 = 3^k)
    (hq : q.Prime) (hqr : q%3 = 1) (hcq : ¬ q ∣ c)
    (ha : 3 ≤ a) (hk : ∃ k : ℕ, a = 3^k) :
    let A := c.primeFactors
    let r := fun p : ℕ => if p%3 = 1 then 3^(Nat.log 3 (c.factorization p)+1)
      else c.factorization p + 1
    let G := fun p => ∑ i ∈ range (r p), p^i
    (∏ p ∈ A, p^(r p-1)) < c*(q^a)^2 →
    let W := (∏ p ∈ A, p^(r p-1))*q^(a-1)
    (∀ d ∈ W.divisors,
        (∀ p ∈ W.primeFactors, p%3 ≠ 1 → d.factorization p = W.factorization p) →
        (∀ p ∈ W.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
        (∀ p ∈ W.primeFactors, p%3 = 1 → d.factorization p < W.factorization p →
          (sigma 1 d).factorization p ≤ d.factorization p) → d = W) →
    A.prod G * (∑ i ∈ range a, q^i) ≠ c*q^(3*a-1) := by
  intro A r G hcost W hmin he
  let S := A.prod G
  let B := ∑ i ∈ range a, q^i
  change S*B = c*q^(3*a-1) at he
  have hb : 0 < B := sum_pos (fun _ _ => pow_pos hq.pos _) ⟨0,mem_range.mpr (by omega)⟩
  have hs : S ≠ 0 := by
    intro h; rw [h,zero_mul] at he
    exact mul_ne_zero hc (pow_ne_zero _ hq.ne_zero) he.symm
  have hcop : B.Coprime q := sum_coprime hq (by omega)
  obtain ⟨hb',hd⟩ := divide_common hc hb he (hcop.pow_right _)
  have hbase : (c / S.gcd c - 1).gcd (S / S.gcd c) = q := by
    rw [hb',hd]; exact recover_base hq ha
  have hlen : 3^((c / S.gcd c).factorization 3) = a := by
    obtain ⟨k,heq⟩ := hk
    have hao : Odd a := heq.symm ▸ (show Odd (3^k) from (by decide : Odd (3:ℕ)).pow)
    obtain ⟨j,hj⟩ := hao
    have hv : B.factorization 3 = a.factorization 3 := by
      unfold B
      rw [hj,local_three hq.one_lt,if_pos hqr]
    rw [hb',hv,heq,Nat.factorization_pow_self Nat.prime_three]
  have hv : S.factorization q = 3*a-1 := by
    have hn : ¬ q ∣ B := hq.coprime_iff_not_dvd.mp hcop.symm
    have hh := congrArg (fun n : ℕ => n.factorization q) he
    rw [Nat.factorization_mul hs hb.ne', Nat.factorization_mul hc (pow_ne_zero _ hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hcq,Nat.factorization_pow_self hq,
      zero_add,add_zero] at hh
    exact hh
  have hl := large_sources (c:=c) hq hqr
  dsimp only at hl
  rw [hv, show 3*a-1-1 = 3*a-2 by omega] at hl
  obtain ⟨hup,hk',hlo⟩ := layer_budget (k:=(c / S.gcd c).factorization 3) hc ho hi hq hqr hcq
    (by rw [hlen];exact he)
  have h := many c hc h3 ho hi hup hk' hlo
  dsimp only at h
  rw [hlen,hbase] at h
  exact h ha hq hqr hcq hb' hcost hl hmin hd

set_option maxHeartbeats 800000 in
lemma exclude_core (one : H1) (many : H2) {m q : ℕ} (hm : 1 < m)
    (h3 : 14 ≤ m.factorization 3) (ho : Even (m.factorization 3))
    (hv : (sigma 1 m).factorization 3 = m.factorization 3)
    (hf : ∀ p : ℕ, p.Prime → p%3 = 2 → (sigma 1 m).factorization p = m.factorization p)
    (hk : ∀ p : ℕ, p.Prime → p ≠ 3 → ∃ k : ℕ, m.factorization p + 1 = 3^k)
    (hl : ∀ p : ℕ, p.Prime → p%3 = 1 → p ∣ m →
      m.factorization p + 1 ≤ 3 * (sigma 1 m).factorization p)
    (hminimum : (∀ d ∈ m.divisors,
        (∀ p ∈ m.primeFactors, p%3 ≠ 1 → d.factorization p = m.factorization p) →
        (∀ p ∈ m.primeFactors, p%3 = 1 → ∃ k : ℕ, d.factorization p+1 = 3^k) →
        (∀ p ∈ m.primeFactors, p%3 = 1 → d.factorization p < m.factorization p →
          (sigma 1 d).factorization p ≤ d.factorization p) → d = m))
    (hq : q.Prime) (qr : q%3 = 1)
    (hx : sigma 1 m / (sigma 1 m).gcd (3*m) = (q^(m.factorization q+1))^2) : False := by
  obtain ⟨c,u,hc,hu,hcq,huq,he,hmq,hc3,hset,hi,hval⟩ :=
    core_spec hm hv hf hk hl hq qr hx
  have hqr : q ≠ 3 := by omega
  let a := m.factorization q + 1
  have ha : 0 < a := Nat.succ_pos _
  have hvq := square_count hm hq hqr hx
  have hexp : (sigma 1 m).factorization q = 3*a-1 := by unfold a; omega
  rw [hexp] at he
  have hsig : sigma 1 u * (∑ i ∈ range a, q^i) = c*q^(3*a-1) := by
    have hh : u.Coprime (q^(m.factorization q)) :=
      (hq.coprime_iff_not_dvd.mpr huq).symm.pow_right _
    calc
      _ = sigma 1 (u*q^(m.factorization q)) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hh,sigma_one_apply_prime_pow hq]
      _ = _ := by rw [← hmq]; exact he
  have hcost : u < c*(q^a)^2 := by
    obtain ⟨b,_,_,_,_,heq,hb⟩ := finish_ratio hm hv hx
    have hpow : q^(3*a-1) = q^(m.factorization q)*(q^a)^2 := by
      rw [← pow_mul,← pow_add,show 3*a-1 = m.factorization q+a*2 by unfold a; omega]
    have hub : u = c*b := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos (3*a-1))
      calc
        _ = u*q^(m.factorization q)*(q^a)^2 := by rw [hpow,mul_assoc]
        _ = sigma 1 m * b := by rw [← hmq];exact heq.symm
        _ = _ := by rw [he,mul_right_comm]
    rw [hub]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.pos_of_ne_zero hc)
  rw [core_product hu hset hval] at hsig
  rw [← rounded_product hu hset hval] at hcost
  rw [← hc3] at h3 ho
  have hk' : ∃ k : ℕ, a = 3^k := hk q hq hqr
  have hwm : m = u*q^(a-1) := hmq
  rw [hwm,← rounded_product hu hset hval] at hminimum
  by_cases h : a = 1
  · rw [h,pow_one] at hcost
    rw [h,sum_range_one,pow_zero,mul_one] at hsig
    rw [h,Nat.sub_self,pow_zero,mul_one] at hminimum
    exact fresh_exclusion one hc h3 ho hi hq qr hcq hcost hminimum hsig
  have hge : 3 ≤ a := by
    obtain ⟨k,hkq⟩ := hk'
    cases k with
    | zero => simp at hkq; contradiction
    | succ k => rw [hkq]; exact Nat.le_self_pow (by omega) _
  exact repeat_exclusion many hc h3 ho hi hq qr hcq hge hk' hcost hminimum hsig

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro one many t ht ho
  simp only [prod_singleton]
  intro _ h5 hr he
  have ht15 := seed_bound ht ho h5
  let D := ∑ i ∈ range t, 3^i
  let E := D.primeFactors.filter fun q => q%3 = 2
  let J := ({3} : Finset ℕ) ∪ E
  let r := fun p : ℕ => if p%3 = 2 then D.factorization p+1 else t
  let m := ∏ p ∈ J, p^(r p-1)
  obtain ⟨hm,hmt,hs,hs3,hf,hk,hns⟩ := initial_state t ht hr he
  change 1 < m at hm
  change m.factorization 3 + 1 = t at hmt
  change (sigma 1 m).factorization 3 = 0 at hs3
  obtain ⟨w,hw,hw1,_,hw3,hws,hwf,hwk,hwl,hmin⟩ :=
    trajectory (t-1) hm (by omega) hf hk (fun p hp hr h => (hns p hp hr h).elim)
  have hminimum := minimum_state hm hw1 hns hw3 (fun p hp hr => (hwf p hp hr).2) hmin
  have hv : (sigma 1 w).factorization 3 = w.factorization 3 := by omega
  have hwf' (p : ℕ) (hp : p.Prime) (hpr : p%3 = 2) :
      (sigma 1 w).factorization p = w.factorization p := (hwf p hp hpr).1
  have heven : Even (w.factorization 3) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j,by omega⟩
  let q := (sigma 1 w / (sigma 1 w).gcd (3*w)).minFac
  obtain ⟨hq,hqr,_⟩ := pick_split hw1 hv.le hwf'
  change q%3 = 1 at hqr
  have hprop := congrArg (fun z : ℕ × ℕ =>
    z.1 / z.1.gcd z.2 ≠ ((z.1 / z.1.gcd z.2).minFac^
      (z.2.factorization ((z.1 / z.1.gcd z.2).minFac) + 1))^2) hw
  rw [hs] at hprop
  refine hprop.mpr ?_
  change sigma 1 w / (sigma 1 w).gcd (3*w) ≠ (q^((3*w).factorization q + 1))^2
  rw [extra_three (by omega) (by omega : q ≠ 3)]
  exact exclude_core one many hw1 (by omega) heven hv hwf' hwk hwl hminimum hq hqr

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

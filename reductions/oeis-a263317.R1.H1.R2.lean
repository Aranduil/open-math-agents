import OMAReductions.R_oeis_a263317_R1

-- Reduction oeis-a263317.R1.H1.R2 of step oeis-a263317.R1.H1
-- Credit: @dchaplinsky

/- Write u = 2a+1 and v = 2b+1 at a changed prime p with exponents a<b.
If v = ud then cancellation leaves a geometric sum of length d in p^u,
divided by its last term. The two sides have disjoint denominators.
A nontrivial equality of such products therefore gives a common integer K>1.

If every d on one side is a power of l, the prime l must itself be a
base on that side. Otherwise all bases are one modulo l, so we can
divide each numerator by l and preserve divisibility by the denominator.
Each resulting factor is strictly smaller than its own denominator.

The unconditional theorem one_length_prime includes the squarefree
case from @brennanmceachran's note on the parent. Arbitrary common
parts and unbounded changes of exponents are allowed. -/

namespace OMA.R_oeis_a263317_R1_H1_R2
open Finset

/- A geometric block with a prime power number of terms can only supply
   the length prime or a prime congruent to one modulo that prime. -/
private theorem supplier {l q x k : ℕ} (hl : l.Prime) (hq : q.Prime)
    (hne : q ≠ l) (h : q ∣ ∑ i ∈ range (l^k), x^i) : l ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hh : (∑ i ∈ range (l^k), (x : ZMod q)^i) = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  have ho : (x : ZMod q)^(l^k) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hh, zero_mul]
  have hz : (x : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow (pow_ne_zero _ hl.ne_zero)] at ho
    exact zero_ne_one ho
  have hn : (x : ZMod q) ≠ 1 := by
    intro he
    have hh' : ((l^k : ℕ) : ZMod q) = 0 := by simpa [he] using hh
    exact hne.symm ((hl.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow
      ((ZMod.natCast_eq_zero_iff _ _).mp hh')))
  have he := orderOf_dvd_of_pow_eq_one ho
  have hf := ZMod.orderOf_dvd_card_sub_one hz
  by_contra ht
  have hc := (hl.coprime_iff_not_dvd.mpr ht).pow_left k
  exact hn (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc he hf))

private theorem leak {l p a d : ℕ} (hp : l ∣ p-1)
    (hp' : 0 < p) (hd : l ∣ d) : l ∣ ∑ i ∈ range d, (p^a)^i := by
  have he : (p : ZMod l) = 1 := by
    apply sub_eq_zero.mp
    simpa [Nat.cast_sub hp'] using (ZMod.natCast_eq_zero_iff _ _).mpr hp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [he] using (ZMod.natCast_eq_zero_iff _ _).mpr hd

private theorem bounds {x d : ℕ} (hx : 2 ≤ x) (hd : 1 < d) :
    x^(d-1) < ∑ i ∈ range d, x^i ∧ (∑ i ∈ range d, x^i) < 2*x^(d-1) := by
  have hlo : 0 < ∑ i ∈ range (d-1), x^i :=
    Finset.sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr (by omega))
  have hhi : (∑ i ∈ range (d-1), x^i) < x^(d-1) :=
    Nat.geomSum_lt hx (fun i hi => mem_range.mp hi)
  have he : (∑ i ∈ range d, x^i) = (∑ i ∈ range (d-1), x^i) + x^(d-1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d)] using sum_range_succ (fun i => x^i) (d-1)
  omega

/-- If the denominator divides the numerator, the length prime must be a base. -/
theorem forced_base {S : Finset ℕ} {u d : ℕ → ℕ} {l : ℕ} (hl : l.Prime)
    (hs : S.Nonempty) (hp : ∀ p ∈ S, p.Prime)
    (hu : ∀ p ∈ S, 0 < u p) (hd : ∀ p ∈ S, 1 < d p)
    (hpow : ∀ p ∈ S, ∃ k : ℕ, d p = l^k)
    (h : (∏ p ∈ S, (p^u p)^(d p-1)) ∣ ∏ p ∈ S, ∑ i ∈ range (d p), (p^u p)^i) :
    l ∈ S := by
  by_contra hout
  let N := fun p => ∑ i ∈ range (d p), (p^u p)^i
  let D := fun p => (p^u p)^(d p-1)
  have outside (p) (hm : p ∈ S) : p ≠ l := fun e => hout (e ▸ hm)
  have loss (p) (hm : p ∈ S) : l ∣ N p := by
    have hpD : p ∣ ∏ r ∈ S, D r :=
      dvd_trans (dvd_pow_self _ (by have := hu p hm; omega : u p ≠ 0))
        (dvd_trans (dvd_pow_self _ (by have := hd p hm; omega : d p - 1 ≠ 0))
          (dvd_prod_of_mem D hm))
    have hpp := hp p hm
    have hcong : l ∣ p-1 := by
      by_contra hno
      apply hpp.coprime_iff_not_dvd.mp _ (dvd_trans hpD h)
      apply Nat.Coprime.prod_right
      intro r hr
      apply hpp.coprime_iff_not_dvd.mpr
      obtain ⟨k, hk⟩ := hpow r hr
      rw [hk]
      exact fun he => hno (supplier hl hpp (outside p hm) he)
    apply leak hcong hpp.pos
    obtain ⟨k,hk⟩ := hpow p hm
    rw [hk]
    exact dvd_pow_self _ (by intro e; have := hd p hm; simp [hk,e] at this)
  have hsize (p) (hm : p ∈ S) : D p < N p ∧ N p < 2*D p :=
    bounds (Nat.one_lt_pow (by have := hu p hm; omega) (hp p hm).one_lt) (hd p hm)
  have hpos (p) (hm : p ∈ S) : 0 < D p := by
    have := (hp p hm).pos
    unfold D
    positivity
  have hc : Nat.Coprime (∏ p ∈ S, D p) (∏ _p ∈ S, l) := by
    apply Nat.Coprime.prod_left
    intro p hm
    exact (((Nat.Coprime.prod_right fun _ _ => (Nat.coprime_primes (hp p hm) hl).mpr
      (outside p hm))).pow_left _).pow_left _
  have div : (∏ p ∈ S, D p) ∣ ∏ p ∈ S, N p / l := by
    apply hc.dvd_of_dvd_mul_left
    rw [← prod_mul_distrib]
    convert h using 1
    exact prod_congr rfl fun p hm => Nat.mul_div_cancel' (loss p hm)
  have hq (p) (hm : p ∈ S) : 0 < N p / l :=
    Nat.div_pos (Nat.le_of_dvd (lt_trans (hpos p hm) (hsize p hm).1) (loss p hm)) hl.pos
  have hlt : (∏ p ∈ S, N p / l) < ∏ p ∈ S, D p := by
    apply prod_lt_prod_of_nonempty hq _ hs
    intro p hm
    rw [Nat.div_lt_iff_lt_mul hl.pos, Nat.mul_comm]
    exact (hsize p hm).2.trans_le (Nat.mul_le_mul_right _ hl.two_le)
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos hq) div)


private theorem geometric_block {p u d : ℕ} (hp : 1 < p) (hu : 0 < u) :
    (∑ i ∈ range (u*d), p^i) = (∑ i ∈ range u, p^i) * ∑ i ∈ range d, (p^u)^i := by
  apply Nat.mul_right_cancel (by omega : 0 < p-1)
  rw [geom_sum_mul_of_one_le hp.le, mul_right_comm, geom_sum_mul_of_one_le hp.le,
      mul_comm (p^u-1), geom_sum_mul_of_one_le (Nat.one_lt_pow hu.ne' hp).le, pow_mul]

private theorem quotient_blocks {n : ℕ} {s : Finset ℕ} {u d : ℕ → ℕ}
    (hn : 0 < n) (hsub : n.primeFactors ⊆ s) (hp : ∀ p ∈ s, p.Prime)
    (hu : ∀ p ∈ s, 0 < u p)
    (he : ∀ p ∈ s, u p * d p = 2*n.factorization p + 1) :
    (∑ t ∈ (n^2).divisors, t) = (∏ p ∈ s, ∑ i ∈ range (u p), p^i) *
        (∏ p ∈ s with 1 < d p, ∑ i ∈ range (d p), (p^u p)^i) ∧
    n^2 = (∏ p ∈ s, p^(u p-1)) * (∏ p ∈ s with 1 < d p, (p^u p)^(d p-1)) := by
  have hd (p) (hm : p ∈ s) : 0 < d p :=
    Nat.pos_of_mul_pos_left (by rw [he p hm]; omega : 0 < u p * d p)
  have heq (p) (hm : p ∈ s) (hnm : p ∉ s.filter (fun r => 1 < d r)) : d p = 1 := by
    have := hd p hm
    simp [hm] at hnm
    omega
  have hzero (p) (hm : p ∈ s) (hnm : p ∉ n.primeFactors) : n.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hnm (Nat.mem_primeFactors.mpr ⟨hp p hm, h, hn.ne'⟩)
  constructor
  · rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (pow_ne_zero 2 hn.ne'), Nat.primeFactors_pow n (by decide : 2 ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    rw [prod_subset hsub (fun p hm hnm => by simp [hzero p hm hnm]),
      prod_subset (filter_subset (fun p => 1 < d p) s)
        (f := fun p => ∑ i ∈ range (d p), (p^u p)^i)
        (fun p hm hnm => by simp [heq p hm hnm]), ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hm
    rw [← he p hm, geometric_block (hp p hm).one_lt (hu p hm)]
  · nth_rw 1 [Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hn.ne')]
    rw [Nat.primeFactors_pow n (by decide : 2 ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [prod_subset hsub (fun p hm hnm => by simp [hzero p hm hnm]),
      prod_subset (filter_subset (fun p => 1 < d p) s)
        (f := fun p => (p^u p)^(d p-1))
        (fun p hm hnm => by simp [heq p hm hnm]), ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hm
    rw [← pow_mul, ← pow_add, Nat.mul_sub, mul_one, he p hm]
    have := hu p hm
    have : u p ≤ 2*n.factorization p + 1 := by
      rw [← he p hm]
      exact Nat.le_mul_of_pos_right _ (hd p hm)
    congr 1
    omega

private theorem integral_side {S T : Finset ℕ} {u d e : ℕ → ℕ} (hst : Disjoint S T)
    (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (hu : ∀ p ∈ S, 0 < u p) (hd : ∀ p ∈ S, 1 < d p)
    (he : (∏ p ∈ S, ∑ i ∈ range (d p), (p^u p)^i) *
        (∏ p ∈ T, (p^u p)^(e p-1)) =
      (∏ p ∈ T, ∑ i ∈ range (e p), (p^u p)^i) *
        (∏ p ∈ S, (p^u p)^(d p-1))) :
    ∃ K : ℕ, (∏ p ∈ S, ∑ i ∈ range (d p), (p^u p)^i) = K * (∏ p ∈ S, (p^u p)^(d p-1)) ∧
      (S.Nonempty → 1 < K) ∧ (K ≠ 1 → S.Nonempty) := by
  have hc : Nat.Coprime (∏ p ∈ S, (p^u p)^(d p-1)) (∏ p ∈ T, (p^u p)^(e p-1)) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hpq : p ≠ q := by
      rintro rfl
      exact disjoint_left.mp hst hp hq
    exact (((Nat.coprime_primes (hs p hp) (ht q hq)).mpr hpq).pow _ _).pow _ _
  have hdiv : (∏ p ∈ S, (p^u p)^(d p-1)) ∣ ∏ p ∈ S, ∑ i ∈ range (d p), (p^u p)^i := by
    apply hc.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _
  obtain ⟨K,hK⟩ := hdiv
  refine ⟨K, hK.trans (mul_comm _ _), ?_, ?_⟩
  · intro hn
    have gt : (∏ p ∈ S, (p^u p)^(d p-1)) < (∏ p ∈ S, ∑ i ∈ range (d p), (p^u p)^i) :=
      prod_lt_prod_of_nonempty (fun p hm => by have := (hs p hm).pos; positivity)
        (fun p hm => (bounds (Nat.one_lt_pow (hu p hm).ne' (hs p hm).one_lt) (hd p hm)).1) hn
    rw [hK] at gt
    exact (lt_mul_iff_one_lt_right (prod_pos fun p hm => by have := (hs p hm).pos; positivity)).mp gt
  · intro hne
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hK
    exact hne hK.symm


/-- The nonintegral case has a shared prime at which the shorter geometric
    sum does not divide the longer one. Orient that prime towards j. -/
def H1 : Prop := ∀ i j p : ℕ, 0 < i → 0 < j → p.Prime →
    0 < i.factorization p → i.factorization p < j.factorization p →
    ¬(2*i.factorization p + 1) ∣ (2*j.factorization p + 1) →
    (∑ t ∈ (i^2).divisors, t)*j^2 ≠ (∑ t ∈ (j^2).divisors, t)*i^2

/-- Two disjoint sets of geometric blocks cannot give the same integer
    above one. Each set must contain its common length prime if it has one. -/
def H2 : Prop :=
  ∀ (S T : Finset ℕ) (u d e : ℕ → ℕ) (K : ℕ),
    Disjoint S T → S.Nonempty → T.Nonempty → 1 < K →
    (∀ p ∈ S, p.Prime ∧ Odd (u p) ∧ Odd (d p) ∧ 1 < d p) →
    (∀ p ∈ T, p.Prime ∧ Odd (u p) ∧ Odd (e p) ∧ 1 < e p) →
    (∀ l : ℕ, l.Prime → (∀ p ∈ S, ∃ k : ℕ, d p = l^k) → l ∈ S) →
    (∀ l : ℕ, l.Prime → (∀ p ∈ T, ∃ k : ℕ, e p = l^k) → l ∈ T) →
    (∏ p ∈ S, ∑ i ∈ range (d p), (p^u p)^i) = K * (∏ p ∈ S, (p^u p)^(d p-1)) →
    (∏ p ∈ T, ∑ i ∈ range (e p), (p^u p)^i) ≠ K * (∏ p ∈ T, (p^u p)^(e p-1))

theorem synchronized {s : Finset ℕ} {u d e : ℕ → ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hu : ∀ p ∈ s, 0 < u p)
    (hd : ∀ p ∈ s, Odd (u p * d p)) (he : ∀ p ∈ s, Odd (u p * e p))
    (hst : Disjoint (s.filter (fun p => 1 < d p)) (s.filter (fun p => 1 < e p)))
    (hb : (∏ p ∈ s with 1 < d p, ∑ i ∈ range (d p), (p^u p)^i) *
        (∏ p ∈ s with 1 < e p, (p^u p)^(e p-1)) =
      (∏ p ∈ s with 1 < e p, ∑ i ∈ range (e p), (p^u p)^i) *
        (∏ p ∈ s with 1 < d p, (p^u p)^(d p-1)))
    (hfix : H2 ∨ ∃ l : ℕ, l.Prime ∧ (∀ p ∈ s, ∃ k : ℕ, d p = l^k) ∧
      (∀ p ∈ s, ∃ k : ℕ, e p = l^k)) :
    ∀ p ∈ s, d p = e p := by
  let S := s.filter (fun p => 1 < d p)
  let T := s.filter (fun p => 1 < e p)
  have ss : S ⊆ s := filter_subset _ _
  have ts : T ⊆ s := filter_subset _ _
  have hs (p) (hm : p ∈ S) := hp p (ss hm)
  have ht (p) (hm : p ∈ T) := hp p (ts hm)
  have us (p) (hm : p ∈ S) := hu p (ss hm)
  have ut (p) (hm : p ∈ T) := hu p (ts hm)
  have ds (p) (hm : p ∈ S) : 1 < d p := (mem_filter.mp hm).2
  have et (p) (hm : p ∈ T) : 1 < e p := (mem_filter.mp hm).2
  obtain ⟨K,hK,ks,sk⟩ := integral_side hst hs ht us ds hb
  obtain ⟨L,hL,lt',tl⟩ := integral_side hst.symm ht hs ut et hb.symm
  have hk : K = L := by
    have hh := hb
    rw [hK,hL,mul_assoc,mul_assoc, mul_comm (∏ p ∈ T, (p^u p)^(e p-1))] at hh
    exact Nat.mul_right_cancel (Nat.mul_pos
      (prod_pos fun p hm => by have := (hs p hm).pos; positivity)
      (prod_pos fun p hm => by have := (ht p hm).pos; positivity)) hh
  subst L
  by_cases hk1 : K = 1
  · intro p hm
    have dn : ¬1 < d p := fun h => (ks ⟨p,mem_filter.mpr ⟨hm,h⟩⟩).ne hk1.symm
    have en : ¬1 < e p := fun h => (lt' ⟨p,mem_filter.mpr ⟨hm,h⟩⟩).ne hk1.symm
    have dx := (Nat.odd_mul.mp (hd p hm)).2
    have ex := (Nat.odd_mul.mp (he p hm)).2
    obtain ⟨x,hx⟩ := dx
    obtain ⟨y,hy⟩ := ex
    omega
  · have sn := sk hk1
    have tn := tl hk1
    apply False.elim
    have left (l : ℕ) (hl : l.Prime) (hf : ∀ p ∈ S, ∃ k : ℕ, d p = l^k) : l ∈ S :=
      forced_base hl sn hs us ds hf (u := u) (by rw [hK]; exact dvd_mul_left _ _)
    have right (l : ℕ) (hl : l.Prime) (hf : ∀ p ∈ T, ∃ k : ℕ, e p = l^k) : l ∈ T :=
      forced_base hl tn ht ut et hf (u := u) (by rw [hL]; exact dvd_mul_left _ _)
    rcases hfix with hfix | ⟨l,hl,ld,le⟩
    case inr =>
      exact disjoint_left.mp hst (left l hl fun p hm => ld p (ss hm))
        (right l hl fun p hm => le p (ts hm))
    refine hfix S T u d e K hst sn tn (ks sn) ?_ ?_ left right hK hL
    · intro p hm
      obtain ⟨a,b⟩ := Nat.odd_mul.mp (hd p (ss hm))
      exact ⟨hs p hm, a, b, ds p hm⟩
    · intro p hm
      obtain ⟨a,b⟩ := Nat.odd_mul.mp (he p (ts hm))
      exact ⟨ht p hm, a, b, et p hm⟩

private theorem integral_comparison {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eq : (∑ t ∈ (i^2).divisors, t)*j^2 = (∑ t ∈ (j^2).divisors, t)*i^2)
    (hd : ∀ p : ℕ, p.Prime →
      2 * min (i.factorization p) (j.factorization p) + 1 ∣ 2 * i.factorization p + 1)
    (he : ∀ p : ℕ, p.Prime →
      2 * min (i.factorization p) (j.factorization p) + 1 ∣ 2 * j.factorization p + 1)
    (hx : H2 ∨ ∃ l : ℕ, l.Prime ∧ ∀ p : ℕ, p.Prime → ∃ k : ℕ,
      2 * max (i.factorization p) (j.factorization p) + 1 =
        (2 * min (i.factorization p) (j.factorization p) + 1) * l^k) :
    i = j := by
  let s := i.primeFactors ∪ j.primeFactors
  let u := fun p => 2 * min (i.factorization p) (j.factorization p) + 1
  let d := fun p => (2 * i.factorization p + 1) / u p
  let e := fun p => (2 * j.factorization p + 1) / u p
  have hp (p) (hm : p ∈ s) : p.Prime := by
    rcases mem_union.mp hm with hm|hm <;> exact Nat.prime_of_mem_primeFactors hm
  have hu (p) (_ : p ∈ s) : 0 < u p := Nat.succ_pos _
  have di (p) (hm : p ∈ s) : u p * d p = 2 * i.factorization p + 1 :=
    Nat.mul_div_cancel' (hd p (hp p hm))
  have ej (p) (hm : p ∈ s) : u p * e p = 2 * j.factorization p + 1 :=
    Nat.mul_div_cancel' (he p (hp p hm))
  have hpairs (p) (hm : p ∈ s) :
      (d p = 1 ∧ u p * e p = 2 * max (i.factorization p) (j.factorization p) + 1) ∨
      (e p = 1 ∧ u p * d p = 2 * max (i.factorization p) (j.factorization p) + 1) := by
    rcases le_total (i.factorization p) (j.factorization p) with hl|hl
    · left
      exact ⟨Nat.mul_left_cancel (hu p hm) (by rw [di p hm, mul_one]; simp [u, min_eq_left hl]),
        by rw [ej p hm, max_eq_right hl]⟩
    · right
      exact ⟨Nat.mul_left_cancel (hu p hm) (by rw [ej p hm, mul_one]; simp [u, min_eq_right hl]),
        by rw [di p hm, max_eq_left hl]⟩
  have ho : Disjoint (s.filter (fun p => 1 < d p)) (s.filter (fun p => 1 < e p)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨hm,h₁'⟩ := mem_filter.mp h₁
    have h₂' := (mem_filter.mp h₂).2
    rcases hpairs p hm with h|h
    · exact h₁'.ne h.1.symm
    · exact h₂'.ne h.1.symm
  obtain ⟨hsi,hpi⟩ := quotient_blocks hi subset_union_left hp hu di
  obtain ⟨hsj,hpj⟩ := quotient_blocks hj subset_union_right hp hu ej
  have hn : 0 < ∏ p ∈ s, ∑ k ∈ range (u p), p^k :=
    prod_pos fun p hm => sum_pos (fun _ _ => by have := (hp p hm).pos; positivity)
      (nonempty_range_iff.mpr (hu p hm).ne')
  have hD : 0 < ∏ p ∈ s, p^(u p-1) :=
    prod_pos fun p hm => by have := (hp p hm).pos; positivity
  rw [hsi,hsj,hpi,hpj,mul_mul_mul_comm,mul_mul_mul_comm
    (∏ p ∈ s, ∑ k ∈ range (u p), p^k) (∏ p ∈ s with 1 < e p, ∑ k ∈ range (e p), (p^u p)^k)] at eq
  have hblocks := Nat.mul_left_cancel (Nat.mul_pos hn hD) eq
  have hde : ∀ p ∈ s, d p = e p := by
    apply synchronized hp hu _ _ ho hblocks
    · rcases hx with h|⟨l,hl,h⟩
      · exact Or.inl h
      · have hall (p) (hm : p ∈ s) : (∃ k : ℕ, d p = l^k) ∧ (∃ k : ℕ, e p = l^k) := by
          obtain ⟨k,hk⟩ := h p (hp p hm)
          rcases hpairs p hm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
          · exact ⟨⟨0,h₁⟩,⟨k,Nat.mul_left_cancel (hu p hm) (h₂.trans hk)⟩⟩
          · exact ⟨⟨k,Nat.mul_left_cancel (hu p hm) (h₂.trans hk)⟩,⟨0,h₁⟩⟩
        exact Or.inr ⟨l,hl,fun p hm => (hall p hm).1,fun p hm => (hall p hm).2⟩
    · intro p hm
      rw [di p hm]
      exact ⟨_,rfl⟩
    · intro p hm
      rw [ej p hm]
      exact ⟨_,rfl⟩
  apply Nat.factorization_inj hi.ne' hj.ne'
  ext p
  by_cases hm : p ∈ s
  · have h := di p hm
    rw [hde p hm, ej p hm] at h
    omega
  · have hlo : p ∉ i.primeFactors := fun h => hm (mem_union_left _ h)
    have hro : p ∉ j.primeFactors := fun h => hm (mem_union_right _ h)
    simpa only [Nat.support_factorization] using
      (Finsupp.notMem_support_iff.mp (by simpa using hlo : p ∉ i.factorization.support)).trans
        (Finsupp.notMem_support_iff.mp (by simpa using hro : p ∉ j.factorization.support)).symm


/-- In particular, arbitrary equal parts can be retained. The other
    exponents need not be bounded, nor do the bases have to be disjoint. -/
theorem one_length_prime {i j l : ℕ} (hi : 0 < i) (hj : 0 < j) (hl : l.Prime)
    (h : ∀ p : ℕ, p.Prime → ∃ k : ℕ, 2 * max (i.factorization p) (j.factorization p) + 1 =
        (2 * min (i.factorization p) (j.factorization p) + 1) * l^k)
    (eq : (∑ t ∈ (i^2).divisors, t)*j^2 = (∑ t ∈ (j^2).divisors, t)*i^2) :
    i = j := by
  apply integral_comparison hi hj eq _ _ (Or.inr ⟨l,hl,h⟩)
  · intro p hp
    obtain ⟨k,hk⟩ := h p hp
    rcases le_total (i.factorization p) (j.factorization p) with hlo|hlo
    · rw [min_eq_left hlo]
    · rw [max_eq_left hlo] at hk
      exact ⟨_,hk⟩
  · intro p hp
    obtain ⟨k,hk⟩ := h p hp
    rcases le_total (i.factorization p) (j.factorization p) with hlo|hlo
    · rw [max_eq_right hlo] at hk
      exact ⟨_,hk⟩
    · rw [min_eq_right hlo]

private theorem shorter (h₁ : H1) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eq : (∑ t ∈ (i^2).divisors, t)*j^2 = (∑ t ∈ (j^2).divisors, t)*i^2)
    (p : ℕ) (hp : p.Prime) :
    2 * min (i.factorization p) (j.factorization p) + 1 ∣ 2 * j.factorization p + 1 := by
  rcases lt_or_ge (i.factorization p) (j.factorization p) with hlo|hlo
  · rw [min_eq_left hlo.le]
    by_cases hz : i.factorization p = 0
    · simp [hz]
    · exact Classical.byContradiction fun h => h₁ i j p hi hj hp (Nat.pos_of_ne_zero hz) hlo h eq
  · rw [min_eq_right hlo]

theorem main : H1 → H2 → OMA.R_oeis_a263317_R1.H1 := by
  intro h₁ h₂ i j hi hj eq
  apply integral_comparison hi hj eq _ (shorter h₁ hi hj eq) (Or.inl h₂)
  intro p hp
  rw [min_comm]
  exact shorter h₁ hj hi eq.symm p hp

end OMA.R_oeis_a263317_R1_H1_R2

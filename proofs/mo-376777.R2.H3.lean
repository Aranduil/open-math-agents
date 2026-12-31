import OMAReductions.R_mo_376777_R2
import Mathlib

/-!
Source: Zhi-Wei Sun, https://mathoverflow.net/questions/376777.
Credit: @JeremyDevs for the formal statement. Justin Dehorty's Number Rosette
method uses the entire geometric sum at a prime power to locate a return,
then uses the very same length in the arithmetic estimates.
-/
/-!
# Sun's divisor ratio when the denominator has at most two factors of 2

MathOverflow 376777, Question 2, Zhi-Wei Sun. Formal statement by @JeremyDevs.
Earlier prime-power and transfer arguments from Justin Dehorty's Number Rosette
work. This file extracts the elementary inputs and the complete two-base proof.
The larger analytic developments and the original exercise are not imported.
-/

/-!
# MO 376777. The ratio at a prime power via reciprocal first returns

Source: Zhi-Wei Sun, https://mathoverflow.net/questions/376777.
Credit: @JeremyDevs for the formal statement. The public work notes on
December 20 discuss valuations of the square's Euler factors. The
reciprocity obstruction is related to the one in MSE 3534503.

Use the Number Rosette rule from Justin Dehorty's prime-support work in
MO 461219. Track which other base can supply each factor of a totient.
If R(p^a)=R(n), every prime q of n satisfies q ≥ p. A proper return of r
to 1 modulo q along an odd-length geometric block makes r a square modulo q.
A potential collision with exactly two prime factors, both 3 modulo 4,
would force these returns in both directions, contrary to quadratic
reciprocity. The 2-adic budget leaves precisely that impossible case when
p is odd but not 1 modulo 8. This proves the whole family of prime-power
inputs with those bases. The isolated case p=2,a=1 also follows.
-/

namespace FirstReturn
open ArithmeticFunction Finset
def S (n : ℕ) := sigma 1 (n^2)
def D (n : ℕ) := (n^2).totient
def R (n : ℕ) := (S n : ℚ) / D n

lemma s_prime {p : ℕ} (pp : p.Prime) : S p = p^2+p+1 := by
  rw [S,sigma_one_apply_prime_pow pp]
  change (∑ j ∈ range 3,p^j)=_
  rw [Finset.sum_range_succ _ 2,Finset.sum_range_succ _ 1,Finset.sum_range_succ _ 0]
  simp;ring

lemma d_prime {p : ℕ} (pp : p.Prime) : D p = p*(p-1) := by
  rw [D,Nat.totient_prime_pow pp (by decide),show 2-1=1 by decide,pow_one]

lemma d_power {p a : ℕ} (pp : p.Prime) (ha : 0 < a) :
    D (p^a)=p^(2*a-1)*(p-1) := by
  rw [D,←pow_mul,mul_comm a 2,Nat.totient_prime_pow pp (by omega)]

lemma sum_identity {p a : ℕ} (pp : p.Prime) :
    (p-1)*S (p^a)+1=p^(2*a+1) := by
  rw [S,←pow_mul,mul_comm a 2,sigma_one_apply_prime_pow pp,mul_comm (p-1),
    geom_sum_mul_of_one_le pp.one_le]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ p pp.pos)

lemma dpos {n : ℕ} (hn : 0 < n) : 0 < D n :=
  Nat.totient_pos.mpr (pow_pos hn 2)

lemma rpos {n : ℕ} (hn : 0 < n) : 0 < R n := by
  have h := dpos hn
  have h₁ : 0 < S n := by
    rw [S,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have := pow_pos hn 2
    omega
  unfold R
  positivity

lemma rstrict {n : ℕ} (hn : 1 < n) : 1 < R n := by
  have h : 0 < D n := dpos (by omega)
  have hk : n^2 ≤ S n := by
    rw [S,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have he : D n < S n := (Nat.totient_lt _ (one_lt_pow₀ hn (by decide : 2 ≠ 0))).trans_le hk
  rw [R,one_lt_div (by positivity)]
  exact_mod_cast he

lemma mult {m n : ℕ} (hc : m.Coprime n) : R (m*n)=R m * R n := by
  have cp := (hc.pow_left 2).pow_right 2
  simp only [R,S,D,mul_pow,Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp,
    Nat.cast_mul,div_mul_div_comm]

-- A power of a larger prime always has smaller ratio.
theorem compare {q p a : ℕ} (pq : p < q) (pp : p.Prime) (qp : q.Prime) (ha : 0 < a) :
    R (q^a) < R p := by
  have hq := qp.two_le
  have hqm : 0 < q-1 := by omega
  have hp := pp.two_le
  have hr := dpos (pow_pos qp.pos a)
  have hs := dpos pp.pos
  rw [R,R,div_lt_div_iff₀ (by positivity) (by positivity)]
  suffices S (q^a)*D p < S p * D (q^a) by exact_mod_cast this
  rw [d_power qp ha,s_prime pp,d_prime pp]
  have h₁ : q*p ≤ (p+1)*(q-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul,mul_comm q p]
    omega
  have h₂ : (p+1)^2*(p-1) < (p^2+p+1)*p := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have : (p+1)^2*p + (2*p+1) = (p^2+p+1)*p+(p+1)^2 := by ring
    have : 0 < (p^2+p+1)*p := by positivity
    omega
  have h₃ : (q-1)*S (q^a) < q^(2*a-1)*q^2 := by
    rw [←pow_add,show 2*a-1+2=2*a+1 by omega,←sum_identity qp]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=(q-1)*p)
  calc
    _ = (q-1)*S (q^a) * (p^2*(p-1)) := by ring
    _ ≤ q^(2*a-1)*q^2 * (p^2*(p-1)) := Nat.mul_le_mul_right _ h₃.le
    _ = q^(2*a-1) * ((q*p)^2 * (p-1)) := by ring
    _ ≤ q^(2*a-1) * (((p+1)*(q-1))^2 * (p-1)) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ 2))
    _ = q^(2*a-1)*(q-1)^2*((p+1)^2*(p-1)) := by ring
    _ < q^(2*a-1)*(q-1)^2*((p^2+p+1)*p) :=
          Nat.mul_lt_mul_of_pos_left h₂ (by positivity)
    _ = _ := by ring

theorem grow {q a : ℕ} (qp : q.Prime) (ha : 0 < a) :
    R q ≤ R (q^a) ∧ (R (q^a)=R q → a=1) := by
  have hk : S (q^a)*D q + q=S q*D (q^a) + q^(2*a-1) := by
    have h₁ : (q-1)*S q+1=q^3 := by simpa using (sum_identity (a:=1) qp)
    rw [d_prime qp,d_power qp ha]
    calc
      _ = ((q-1)*S (q^a)+1)*q := by ring
      _ = q^(2*a+1)*q := by rw [sum_identity qp]
      _ = q^3 * q^(2*a-1) := by
          rw [←pow_add,←pow_succ]
          congr 1;omega
      _ = _ := by rw [←h₁];ring
  have hr := dpos (pow_pos qp.pos a)
  have hs := dpos qp.pos
  have le : q ≤ q^(2*a-1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right qp.pos (show 1 ≤ 2*a-1 by omega)
  refine ⟨?_,?_⟩
  · rw [R,R,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : S q*D (q^a) ≤ S (q^a)*D q)
  · intro he
    rw [R,R,div_eq_div_iff (by positivity) (by positivity)] at he
    have ie : S (q^a)*D q=S q*D (q^a) := by exact_mod_cast he
    by_contra h
    have hh := (Nat.pow_lt_pow_iff_right qp.one_lt).mpr (show 1 < 2*a-1 by omega)
    rw [pow_one] at hh;omega

theorem smaller {q n : ℕ} (qp : q.Prime) (hn : 0 < n)
    (hd : q ∣ n) (hne : n ≠ q) : R q < R n := by
  let a := n.factorization q
  let r := n / q^a
  have h : q^a*r=n := Nat.ordProj_mul_ordCompl_eq_self n q
  have cp : (q^a).Coprime r := (Nat.coprime_ordCompl qp hn.ne').pow_left a
  have ha : 0 < a := qp.factorization_pos_of_dvd hn.ne' hd
  have hg := grow qp ha
  by_cases hr : r=1
  · rw [hr,mul_one] at h
    have lt : R q < R (q^a) := lt_of_le_of_ne hg.1 (by
      intro hq
      have := hg.2 hq.symm
      rw [this,pow_one] at h
      exact hne h.symm)
    rwa [h] at lt
  · have hr0 : 0 < r := by
      by_contra! f
      rw [Nat.eq_zero_of_le_zero f,mul_zero] at h
      omega
    have hrs := rstrict (by omega : 1 < r)
    rw [←h,mult cp]
    exact hg.1.trans_lt (lt_mul_of_one_lt_right (rpos (pow_pos qp.pos a)) hrs)

theorem support_gt {p n : ℕ} (pp : p.Prime) (hn : 0 < n)
    (hne : n ≠ p) (he : R p=R n) : ∀ q ∈ n.primeFactors, p < q := by
  intro q hq
  obtain ⟨qp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  rcases lt_trichotomy p q with h|h|h
  · exact h
  · subst q; exact ((smaller pp hn hd hne).ne he).elim
  · have lt : R p < R q := by simpa using compare h qp pp (a:=1) (by decide)
    by_cases hz : n=q
    · rw [hz] at he;exact (lt.ne he).elim
    · exact ((lt.trans (smaller qp hn hd hz)).ne he).elim

lemma odd_sum {n : ℕ} (hn : 0 < n) (hs : ∀ q ∈ n.primeFactors, 2 < q) :
    ¬ 2 ∣ S n := by
  have h : (S n : ZMod 2)=1 := by
    rw [S,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn.ne'),
      Nat.primeFactors_pow _ (by decide),Nat.cast_prod]
    refine prod_eq_one fun q hq => ?_
    have odd := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left (hs q hq).ne'
    have cast : (q : ZMod 2)=1 := by
      rw [←Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff']
      exact odd
    have two : (2:ZMod 2)=0 := by decide
    simp [Nat.cast_sum,cast,Nat.factorization_pow,two]
  intro d
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr d] at h
  exact zero_ne_one h

lemma d_factor {n : ℕ} (hn : 0 < n) :
    D n = ∏ p ∈ n.primeFactors, p^(2*n.factorization p-1)*(p-1) := by
  rw [D,Nat.totient_eq_prod_factorization (pow_ne_zero 2 hn.ne'),
    Finsupp.prod,Nat.support_factorization,Nat.primeFactors_pow _ (by decide)]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

lemma d_cost {n : ℕ} (hn : 0 < n) (hs : ∀ q ∈ n.primeFactors, 2 < q) :
    2^n.primeFactors.card ∣ D n := by
  rw [d_factor hn,← prod_const]
  refine prod_dvd_prod_of_dvd _ _ ?_
  intro q hq
  have odd := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left (hs q hq).ne'
  exact dvd_mul_of_dvd_right (by omega : 2 ∣ q-1) _

lemma hit {q r a : ℕ} (rp : r.Prime) (hd : q ∣ S (r^a)) :
    (r : ZMod q)^(2*a+1)=1 := by
  have dv : q ∣ r^(2*a+1)-1 := by
    rw [← sum_identity rp,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right hd _
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ rp.pos)).mpr dv
  rw [←Nat.cast_pow,← Nat.cast_one (R:=ZMod q), ZMod.natCast_eq_natCast_iff']
  exact h.symm

lemma hit_square {q r a : ℕ} (rp : r.Prime) (hd : q ∣ S (r^a)) :
    IsSquare (r : ZMod q) := by
  refine ⟨(r : ZMod q)^(a+1),?_⟩
  rw [←pow_add,show a+1+(a+1)=2*a+1+1 by omega,pow_succ,hit rp hd,one_mul]

lemma no_self {q a : ℕ} (qp : q.Prime) : ¬ q ∣ S (q^a) := by
  intro h
  have : Fact q.Prime := ⟨qp⟩
  have hd := hit qp h
  rw [(ZMod.natCast_eq_zero_iff _ q).mpr (dvd_refl q), zero_pow (by omega : 2*a+1 ≠ 0)] at hd
  exact zero_ne_one hd

lemma pair_sign {p n q r : ℕ} (pp : p.Prime) (hn : 0 < n)
    (h : n.primeFactors={q,r}) (hne : q ≠ r) (hs : ∀ t ∈ n.primeFactors,p < t)
    (h8 : ¬ 8 ∣ D n) : q%4=3 := by
  have hq : q ∈ n.primeFactors := by simp [h]
  have hr : r ∈ n.primeFactors := by simp [h]
  have hq1 := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left
    (pp.two_le.trans_lt (hs _ hq)).ne'
  have hr1 := (Nat.prime_of_mem_primeFactors hr).eq_two_or_odd.resolve_left
    (pp.two_le.trans_lt (hs _ hr)).ne'
  by_contra bad
  apply h8
  rw [d_factor hn,h,prod_insert (by simpa using hne : q ∉ ({r}:Finset ℕ)),prod_singleton]
  exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (by omega : 4 ∣ q-1) _)
    (dvd_mul_of_dvd_right (by omega : 2 ∣ r-1) _)

theorem power_step {p a b : ℕ} (pp : p.Prime) (ha : 0 < a) (lt : a < b) :
    R (p^a) < R (p^b) := by
  have hb : 0 < b := by omega
  have ht := dpos (pow_pos pp.pos a)
  have hu := dpos (pow_pos pp.pos b)
  rw [R,R,div_lt_div_iff₀ (by positivity) (by positivity)]
  suffices S (p^a)*D (p^b) < S (p^b)*D (p^a) by exact_mod_cast this
  rw [d_power pp hb, d_power pp ha]
  have he : S (p^a)*(p^(2*b-1)*(p-1))+p^(2*b-1) =
      S (p^b)*(p^(2*a-1)*(p-1))+p^(2*a-1) := by
    calc
      _ = ((p-1)*S (p^a)+1)*p^(2*b-1) := by ring
      _ = ((p-1)*S (p^b)+1)*p^(2*a-1) := by
        rw [sum_identity pp,sum_identity pp,←pow_add,←pow_add]
        congr 1;omega
      _ = _ := by ring
  have := (Nat.pow_lt_pow_iff_right pp.one_lt).mpr (show 2*a-1 < 2*b-1 by omega)
  omega

theorem support_le {p n a : ℕ} (pp : p.Prime) (hn : 0 < n) (ha : 0 < a)
    (he : R (p^a)=R n) : ∀ q ∈ n.primeFactors, p ≤ q := by
  intro q hq
  by_contra! h
  obtain ⟨qp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have lt := compare h qp pp ha
  by_cases hz : n=q
  · rw [hz] at he;exact lt.ne he
  · exact (lt.trans (smaller qp hn hd hz)).ne he

lemma cross_pow {p n a : ℕ} (pp : p.Prime) (hn : 0 < n) (he : R (p^a)=R n) :
    S (p^a) * D n = S n * D (p^a) := by
  have hm := dpos (pow_pos pp.pos a)
  have hk := dpos hn
  rw [R,R,div_eq_div_iff (by positivity) (by positivity)] at he
  exact_mod_cast he

-- All geometric sums are odd, so the 2-adic cost survives cancellation.
theorem eight {p n a : ℕ} (pp : p.Prime) (hn : 0 < n) (ha : 0 < a)
    (he : R (p^a)=R n) (hs : ∀ q ∈ n.primeFactors, 2 < q)
    (hp : p%8 ≠ 1) (h2 : p = 2 → a=1) : ¬ 8 ∣ D n := by
  intro h
  have hd : 8 ∣ S n * D (p^a) := by
    rw [←cross_pow pp hn he]
    exact dvd_mul_of_dvd_right h _
  have hco := Nat.prime_two.coprime_iff_not_dvd.mpr (odd_sum hn hs)
  have hdiv := (hco.pow_left 3).dvd_of_dvd_mul_left hd
  rw [d_power pp ha] at hdiv
  rcases pp.eq_two_or_odd with eq|odd
  · rw [h2 eq,eq] at hdiv
    norm_num at hdiv
  · have no2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ p)
    have h8 : 8 ∣ p-1 := ((no2.pow_right _).pow_left 3).dvd_of_dvd_mul_left hdiv
    have := pp.two_le
    omega

lemma side_hit {p n q a : ℕ} (pp : p.Prime) (hn : 0 < n)
    (ha : 0 < a) (he : R (p^a)=R n) (hq : q ∈ n.primeFactors) (h : p < q) : q ∣ S n := by
  obtain ⟨qp,d,_⟩ := Nat.mem_primeFactors.mp hq
  have hi := qp.factorization_pos_of_dvd hn.ne' d
  have cost : q ∣ D n := by
    rw [d_factor hn]
    apply dvd_trans _ (dvd_prod_of_mem _ hq)
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  have hd : q ∣ S n * D (p^a) := by
    rw [←cross_pow pp hn he]
    exact dvd_mul_of_dvd_right cost _
  apply (qp.dvd_mul.mp hd).resolve_right
  rw [d_power pp ha]
  intro hh
  have h₂ := pp.two_le
  rcases qp.dvd_mul.mp hh with h₁|h₁
  · exact h.not_ge (Nat.le_of_dvd pp.pos (qp.dvd_of_dvd_pow h₁))
  · have := Nat.le_of_dvd (by omega : 0 < p-1) h₁
    omega

lemma no_shared_pair {p n r a : ℕ} (pp : p.Prime) (hn : 0 < n)
    (ha : 0 < a) (he : R (p^a)=R n) (hs : ∀ q ∈ n.primeFactors, 2 < q)
    (h : n.primeFactors={p,r}) (hne : p ≠ r) : False := by
  have hp : p ∈ n.primeFactors := by simp [h]
  have hr : r ∈ n.primeFactors := by simp [h]
  have hgt := hs p hp
  have hgt' := hs r hr
  have hu := (Nat.prime_of_mem_primeFactors hr).eq_two_or_odd.resolve_left (by omega)
  have hv : (p-1)*2 ∣ D n := by
    rw [d_factor hn,h,prod_insert (by simpa using hne : p ∉ ({r}:Finset ℕ)),prod_singleton]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_left _ _) (dvd_mul_of_dvd_right (by omega : 2 ∣ r-1) _)
  have hd : (p-1)*2 ∣ S n * D (p^a) := by
    rw [←cross_pow pp hn he]
    exact dvd_mul_of_dvd_right hv _
  rw [d_power pp ha,←mul_assoc,mul_comm _ (p-1)] at hd
  have hx := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p-1) hd
  have hy := (Nat.prime_two.dvd_mul.mp hx).resolve_left (odd_sum hn hs)
  have hp' := pp.eq_two_or_odd.resolve_left (by omega)
  have := Nat.prime_two.dvd_of_dvd_pow hy
  omega

-- Now both primes in the putative pair must supply one another.
theorem no_pair {p n q r a : ℕ} (pp : p.Prime) (hn : 0 < n)
    (ha : 0 < a) (he : R (p^a)=R n) (hs : ∀ q ∈ n.primeFactors, 2 < q)
    (h : n.primeFactors={q,r}) (hne : q ≠ r) (h8 : ¬8 ∣ D n) : False := by
  have hq : q ∈ n.primeFactors := by simp [h]
  have hr : r ∈ n.primeFactors := by simp [h]
  have qp := Nat.prime_of_mem_primeFactors hq
  have rp := Nat.prime_of_mem_primeFactors hr
  have ht : ∀ t ∈ n.primeFactors,p < t := by
    intro m hm
    have hl := support_le pp hn ha he m hm
    by_contra! hbad
    have hmp : m=p := by omega
    subst m
    have hmem := hm
    rw [h] at hmem
    rcases mem_insert.mp hmem with heq|heq
    · subst q; exact no_shared_pair pp hn ha he hs h hne
    · have := mem_singleton.mp heq
      subst r
      rw [Finset.pair_comm] at h
      exact no_shared_pair pp hn ha he hs h hne.symm
  have hdq := side_hit pp hn ha he hq (ht q hq)
  have hdr := side_hit pp hn ha he hr (ht r hr)
  have q3 := pair_sign pp hn h hne ht h8
  have r3 := pair_sign pp hn (h.trans (Finset.pair_comm q r)) hne.symm ht h8
  let i := n.factorization q
  let j := n.factorization r
  have hx : n=q^i*r^j := by
    have id := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [h,prod_insert (by simpa using hne : q ∉ ({r}:Finset ℕ)),prod_singleton] at id
    exact id
  have hmul : S n=S (q^i)*S (r^j) := by
    have co := ((((Nat.coprime_primes qp rp).mpr hne).pow_left i).pow_right j)
    conv_lhs => rw [hx]
    rw [S,mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((co.pow_left 2).pow_right 2)]
    rfl
  rw [hmul] at hdq hdr
  have hqr := hit_square rp ((qp.dvd_mul.mp hdq).resolve_left (no_self qp))
  have hrq := hit_square qp ((rp.dvd_mul.mp hdr).resolve_right (no_self rp))
  have : Fact q.Prime := ⟨qp⟩
  have : Fact r.Prime := ⟨rp⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three q3 r3 hne).mp hqr hrq

theorem prime_power_case {p n a : ℕ} (pp : p.Prime) (hn : 0 < n) (ha : 0 < a)
    (hp : p%8 ≠ 1) (h2 : p=2 → a=1) (he : R (p^a)=R n) : p^a=n := by
  by_contra bad
  have hw := support_le pp hn ha he
  have hs : ∀ q ∈ n.primeFactors,2 < q := by
    rcases pp.eq_two_or_odd with e|odd
    · rw [h2 e,pow_one] at he bad
      exact fun q => by rw [←e]; exact support_gt pp hn (Ne.symm bad) he q
    · intro q hq
      have := pp.two_le
      have := hw q hq
      omega
  have h8 := eight pp hn ha he hs hp h2
  have hcard : n.primeFactors.card < 3 := by
    by_contra! hh
    exact h8 ((pow_dvd_pow 2 hh).trans (d_cost hn hs))
  have card := Nat.prod_primeFactors_pow_factorization hn.ne'
  interval_cases h : n.primeFactors.card
  · rw [card_eq_zero.mp h,prod_empty] at card
    have nr : R n=1 := by simp [card,R,S,D]
    have := rstrict (one_lt_pow₀ pp.one_lt ha.ne')
    rw [he,nr] at this
    exact lt_irrefl _ this
  · obtain ⟨q,hq⟩ := card_eq_one.mp h
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp (show q ∈ n.primeFactors by simp [hq])
    have ha' := qp.factorization_pos_of_dvd hn.ne' qd
    rw [hq,prod_singleton] at card
    rw [card] at he
    have hh := hw q (by simp [hq])
    rcases lt_or_eq_of_le hh with hlt|eq
    · apply (compare hlt pp qp ha').not_ge
      rw [←he]
      rcases eq_or_lt_of_le (show 1 ≤ a from ha) with ha₀|ha₀
      · rw [←ha₀,pow_one]
      · simpa using (power_step pp (by decide : 0 < 1) ha₀).le
    · subst q
      rcases lt_trichotomy a (n.factorization p) with h₁|h₁|h₁
      · exact (power_step pp ha h₁).ne he
      · exact bad (by rw [h₁]; exact card.symm)
      · exact (power_step pp ha' h₁).ne he.symm
  · obtain ⟨q,r,hne,hr⟩ := card_eq_two.mp h
    exact no_pair pp hn ha he hs hr hne h8

/-- One input can be any positive power of an odd prime that is not 1 modulo 8. -/
theorem ratio_at_odd_power {p n a : ℕ} (pp : p.Prime) (ho : Odd p)
    (ha : 0 < a) (hn : 0 < n) (hp : p%8 ≠ 1)
    (h : (sigma 1 ((p^a)^2) : ℚ) / (Nat.totient ((p^a)^2) : ℚ) =
      (sigma 1 (n^2) : ℚ) / (Nat.totient (n^2) : ℚ)) : p^a=n := by
  apply prime_power_case pp hn ha hp _ h
  intro he
  rw [Nat.odd_iff] at ho
  omega

/-- At exponent one the prime 2 is allowed as well. -/
theorem ratio_at_prime {p n : ℕ} (pp : p.Prime) (hn : 0 < n) (hp : p%8 ≠ 1)
    (h : (sigma 1 (p^2) : ℚ) / (Nat.totient (p^2) : ℚ) =
      (sigma 1 (n^2) : ℚ) / (Nat.totient (n^2) : ℚ)) : p=n := by
  exact (pow_one p).symm.trans
    (prime_power_case pp hn (by decide : 0 < 1) hp (fun _ => rfl) (by rw [pow_one];exact h))

end FirstReturn

namespace FirstReturn
open ArithmeticFunction Finset
noncomputable section
variable {p q n a : ℕ}
abbrev val (x : ℕ) := x.factorization 2

lemma val_mul {b : ℕ} (ha : 0 < a) (hb : 0 < b) : val (a*b) = val a + val b := by
  rw [val,Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]

lemma val_pow (a b : ℕ) : val (a^b)=b*val a := by
  simp [val,Nat.factorization_pow]

lemma val_odd (hp : Odd p) : val p=0 := Nat.factorization_eq_zero_of_not_dvd hp.not_two_dvd_nat

lemma val_pos (pp : p.Prime) (op : Odd p) : 0 < val (p-1) := by
  apply Nat.prime_two.factorization_pos_of_dvd (Nat.sub_pos_of_lt pp.one_lt).ne'
  have := Nat.odd_iff.mp op
  omega

lemma val_D (pp : p.Prime) (op : Odd p) (ha : 0 < a) : val (D (p^a))=val (p-1) := by
  rw [d_power pp ha,val_mul (pow_pos pp.pos _) (Nat.sub_pos_of_lt pp.one_lt),
    val_pow,val_odd op,mul_zero,zero_add]

lemma val_S (hn : 0 < n) (hs : ∀ t ∈ n.primeFactors,2 < t) : val (S n)=0 :=
  Nat.factorization_eq_zero_of_not_dvd (odd_sum hn hs)

lemma S_pos (hn : 0 < n) : 0 < S n := sigma_pos 1 _ (pow_ne_zero _ hn.ne')

def shape (p a : ℕ) : ℚ := R (p^a) * (↑(p-1) / (p:ℚ))^2

lemma shape_id {p a : ℕ} (pp : p.Prime) (ha : 0 < a) :
    (p:ℚ)^(2*a+1) * (1-shape p a)=1 := by
  have hp : (0:ℚ) < p := by exact_mod_cast pp.pos
  have h1 : (0:ℚ)<↑(p-1) := by exact_mod_cast (show 0 < p-1 from Nat.sub_pos_of_lt pp.one_lt)
  have t : (↑(p-1):ℚ)*S (p^a)+1=(p:ℚ)^(2*a+1) := by exact_mod_cast sum_identity (a:=a) pp
  have e : (p:ℚ)^(2*a+1)=(p:ℚ)^(2*a-1)*(p:ℚ)^2 := by
    rw [←pow_add,show 2*a-1+2=2*a+1 by omega]
  rw [shape,R,d_power pp ha,Nat.cast_mul,Nat.cast_pow,e]
  rw [e] at t
  field_simp
  linarith only [t]

def ceilingR (p : ℕ) : ℚ := (p:ℚ)^2/(↑(p-1):ℚ)^2

lemma r_ceiling (pp : p.Prime) (ha : 0 < a) :
    R (p^a)=ceilingR p*(1-((p:ℚ)^(2*a+1))⁻¹) := by
  have pos := pp.pos
  have pos1 := Nat.sub_pos_of_lt pp.one_lt
  have part : 1-shape p a = ((p:ℚ)^(2*a+1))⁻¹ := by
    apply mul_left_cancel₀ (by positivity : (p:ℚ)^(2*a+1) ≠ 0)
    rw [shape_id pp ha,mul_inv_cancel₀ (by positivity)]
  rw [←part,sub_sub_cancel,shape,ceilingR]
  field_simp

lemma two_prod {n q r : ℕ} (hn : 0 < n) (qr : q ≠ r)
    (h : n.primeFactors = {q,r}) :
    n = q^(n.factorization q)*r^(n.factorization r) := by
  have t := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [h,prod_insert (by simpa using qr : q ∉ ({r}:Finset ℕ)),prod_singleton] at t
  exact t

lemma two_cost {n q r : ℕ} (hn : 0 < n) (qr : q ≠ r) (h : n.primeFactors={q,r}) :
    D n = q^(2*n.factorization q-1)*(q-1)*(r^(2*n.factorization r-1)*(r-1)) := by
  rw [d_factor hn,h,prod_insert (by simpa using qr : q ∉ ({r}:Finset ℕ)),prod_singleton]

lemma prod_ratio {q r i j : ℕ} (qp : q.Prime) (rp : r.Prime)
    (qr : q ≠ r) : R (q^i*r^j)=R (q^i)*R (r^j) := by
  exact mult (((Nat.coprime_primes qp rp).mpr qr).pow_left i |>.pow_right j)

end
end FirstReturn

namespace SunTowers
open ArithmeticFunction FirstReturn
open Finset hiding val
variable {q n p : ℕ}

lemma ceiling_pos (pp : p.Prime) : 0 < ceilingR p := by
  have := pp.pos
  have := Nat.sub_pos_of_lt pp.one_lt
  unfold ceilingR;positivity

lemma s_factor (hn : 0 < n) :
    S n = ∏ p ∈ n.primeFactors, S (p^n.factorization p) := by
  rw [S,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn.ne'),
    Nat.primeFactors_pow _ (by decide)]
  refine prod_congr rfl fun p hp => ?_
  rw [S,←pow_mul,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_one,mul_comm]

lemma den_factor (hn : 0 < n) :
    D n = ∏ p ∈ n.primeFactors, D (p^n.factorization p) := by
  rw [d_factor hn]
  refine prod_congr rfl fun p h => ?_
  have pp := Nat.prime_of_mem_primeFactors h
  exact (d_power pp (pp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h))).symm

lemma odd_part_sum (oq : Odd q) (e : ℕ) :
    Odd (∑ j ∈ range (2*e+1), q^j) := by
  have h : (∑ j ∈ range (2*e+1), (q:ZMod 2)^j) = 1 := by
    have cast : (q:ZMod 2) = 1 := by
      rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff']
      exact Nat.odd_iff.mp oq
    simp [cast,show (2:ZMod 2)=0 by decide]
  rw [←Nat.not_even_iff_odd]
  intro ev
  have dv := even_iff_two_dvd.mp ev
  have h0 := (ZMod.natCast_eq_zero_iff _ 2).mpr dv
  push_cast at h0
  exact zero_ne_one (h0.symm.trans h)

lemma s_odd (hn : 0 < n) : Odd (S n) := by
  rw [s_factor hn]
  apply Nat.coprime_two_left.mp
  refine Nat.Coprime.prod_right fun p h => ?_
  have pp := Nat.prime_of_mem_primeFactors h
  rw [S,←pow_mul,mul_comm _ 2,sigma_one_apply_prime_pow pp]
  rcases pp.eq_two_or_odd' with h2|ho
  · subst p
    rw [Finset.sum_range_succ',pow_zero]
    have dv : 2 ∣ ∑ i ∈ range (2*n.factorization 2), (2:ℕ)^(i+1) :=
      dvd_sum fun i _ => dvd_pow_self _ (by omega)
    apply Nat.coprime_two_left.mpr;rw [Nat.odd_iff];omega
  exact (odd_part_sum ho _).coprime_two_left

lemma val_equal {m : ℕ} (hm : 0 < m) (hn : 0 < n) (h : R m=R n) :
    val (D m)=val (D n) := by
  have cross : S m * D n = S n * D m := by
    rw [R,R,div_eq_div_iff (by have := dpos hm;positivity) (by have := dpos hn;positivity)] at h
    exact_mod_cast h
  have hv := congrArg FirstReturn.val cross
  rw [val_mul (S_pos hm) (dpos hn),val_mul (S_pos hn) (dpos hm),val_odd (s_odd hm),
    val_odd (s_odd hn),zero_add,zero_add] at hv
  exact hv.symm

end SunTowers

namespace SunDenominator
open FirstReturn SunTowers ArithmeticFunction
variable {p q r s i j a b : ℕ}

structure Prime3Mod4 (q : ℕ) : Prop where
  prime : q.Prime
  residue : q%4=3

lemma Prime3Mod4.big (h : Prime3Mod4 q) : 3 ≤ q := by have := h.residue;omega
lemma Prime3Mod4.odd (h : Prime3Mod4 q) : Odd q := by have := h.residue;exact Nat.odd_iff.mpr (by omega)
lemma Prime3Mod4.apart (h : Prime3Mod4 q) (g : Prime3Mod4 s) (l : q < s) : q+4 ≤ s := by
  have := h.residue;have := g.residue;omega

lemma qr_ban (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (diff : p ≠ q)
    (a : IsSquare (p : ZMod q)) (b : IsSquare (q : ZMod p)) : False := by
  have : Fact p.Prime := ⟨P.prime⟩
  have : Fact q.Prime := ⟨Q.prime⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three P.residue Q.residue diff).mp b a

lemma no_reverse (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (diff : p ≠ q) (d : p ∣ S (q^i)) (a : ℕ) :
    ¬ q ∣ S (p^a) :=
  fun h => qr_ban P Q diff (hit_square P.prime h) (hit_square Q.prime d)

lemma not_one (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (diff : p ≠ q) (d : p ∣ S (q^i)) :
    ¬ q ∣ p-1 := by
  intro h
  have e : (p:ZMod q)=1 := by
    rw [←Nat.cast_one (R:=ZMod q)]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.modEq_iff_dvd' P.prime.one_lt.le).mpr h).symm
  exact qr_ban P Q diff (by rw [e];exact ⟨1,by simp⟩) (hit_square Q.prime d)

lemma too_big (P : Prime3Mod4 p) (_Q : Prime3Mod4 q) (l : p < q) : ¬q∣p-1 :=
  Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt P.prime.one_lt) ((Nat.sub_le p 1).trans_lt l)

lemma no_block (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (diff : p ≠ q) (nd : ¬p∣q-1) (ha : 0 < a) :
    ¬p∣D (q^a) := by
  rw [d_power Q.prime ha]
  exact fun h => diff ((Nat.prime_dvd_prime_iff_eq P.prime Q.prime).mp
    (P.prime.dvd_of_dvd_pow ((P.prime.dvd_mul.mp h).resolve_right nd)))

lemma directed {X : ℕ} (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (diff : p ≠ q)
    (ha : 0 < a) (dv : p^i ∣ X*D (q^a)) (miss : ¬p∣X) :
    p^i ∣ q-1 := by
  rw [d_power Q.prime ha,←mul_assoc] at dv
  have cp := P.prime.coprime_iff_not_dvd.mpr miss
  have cq := (Nat.coprime_primes P.prime Q.prime).mpr diff
  exact ((cp.mul_right (cq.pow_right _)).pow_left _).dvd_of_dvd_mul_left dv

lemma cross {A B C D' : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D')
    (eq : R A*R B=R C*R D') :
    S A*S B*(D C*D D')=S C*S D'*(D A*D B) := by
  have := dpos ha;have := dpos hb;have := dpos hc;have := dpos hd
  rw [R,R,R,R,div_mul_div_comm,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)] at eq
  exact_mod_cast eq

lemma oddS (P : Prime3Mod4 p) (j : ℕ) : Odd (S (p^j)) := s_odd (pow_pos P.prime.pos _)

lemma odd_quotient (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (_lt : q < p) (d : p∣S q) :
    ∃ t : ℕ, 3 ≤ t ∧ p*t=q^2+q+1 := by
  obtain ⟨t,eq⟩ := d
  rw [s_prime Q.prime] at eq
  have pos : 0 < t := Nat.pos_of_mul_pos_left (by rw [←eq];omega : 0 < p*t)
  refine ⟨t,?_,eq.symm⟩
  have h : (p*t)%4=1 := by rw [←eq,Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod,Q.residue]
  rw [Nat.mul_mod,P.residue] at h
  omega

lemma third (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (lt : q < p) (d : p∣S q) : 3 ∣ p-1 := by
  have : Fact p.Prime := ⟨P.prime⟩
  have zero : (q:ZMod p)^2+q+1=0 := by
    rw [s_prime Q.prime] at d
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr d
    push_cast at h
    exact h
  have e : (q:ZMod p)^3=1 := by linear_combination ((q:ZMod p)-1)*zero
  have nd : (q:ZMod p) ≠ 0 := by intro v;rw [v] at e;norm_num at e
  have no : orderOf (q:ZMod p) ≠ 1 := by
    intro h
    have u := orderOf_eq_one_iff.mp h
    rw [←Nat.cast_one (R:=ZMod p)] at u
    have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mp u
    have := (Nat.modEq_iff_dvd' Q.prime.one_lt.le).mp h'.symm
    exact too_big Q P lt this
  have t := (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one e)).resolve_left no
  exact t ▸ ZMod.orderOf_dvd_card_sub_one nd

end SunDenominator

namespace SunDenominator
open FirstReturn SunTowers

noncomputable def f (x : ℚ) := 1-(x^3)⁻¹

lemma frac_pos {p : ℚ} (hp : 1 < p) : 0 < f p :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide)))

lemma frac_mono {p q : ℚ} (h : 1 < p) (l : p < q) : f p < f q := by
  have := pow_lt_pow_left₀ l (show 0 ≤ p by linarith) (by decide : 3 ≠ 0)
  unfold f
  have hp : 0 < p := by linarith
  have hq : 0 < q := hp.trans l
  exact sub_lt_sub_left ((inv_lt_inv₀ (by positivity) (by positivity)).mpr this) _

lemma compare_prod {A B X Y : ℚ} (ap : 0 < A) (yp : 0 < Y) (lt : X < Y)
    (prod : X*A^2 < Y*B^2) (bp : 0 < B) : X*A < Y*B := by
  rcases le_or_gt B A with le|gt
  · apply lt_of_mul_lt_mul_right _ ap.le
    rw [mul_assoc,←pow_two]
    exact prod.trans_le (by rw [pow_two,mul_assoc]
                            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le bp.le) yp.le)
  exact (mul_lt_mul_of_pos_right lt ap).trans (mul_lt_mul_of_pos_left gt yp)

set_option maxHeartbeats 800000 in
lemma refined {A B p q r s : ℚ} (aa : 0 < A) (bb : 0 < B) (q1 : 1 < q)
    (qs : q < s) (sr : s < r) (rp : r < p)
    (dist : q+1 ≤ s) (eq : f q*f p*A^2 = f s*f r*B^2) :
    (A-B)*(q^3*s) < 3*A*(s-q) ∧ (B-A)*r^3 < B := by
  have s1 := q1.trans qs
  have r1 := s1.trans sr
  have lq := frac_pos q1
  have ls := frac_pos s1
  have lr := frac_pos r1
  have lp := frac_pos (r1.trans rp)
  have qp : 0 < q := by linarith
  have sp : 0 < s := by linarith
  have rr : 0 < r := by linarith
  have cap : f p < 1 := sub_lt_self _ (inv_pos.mpr (pow_pos (by linarith : 0 < p) 3))
  have up : f q * A^2 < f s * B^2 := by
    apply lt_of_mul_lt_mul_left _ lr.le
    rw [←mul_assoc,←mul_assoc,mul_comm (f r) (f s),←eq,mul_comm (f r) (f q)]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (frac_mono r1 rp) lq) (by positivity)
  have down : f r * B^2 < 1 * A^2 := by
    apply lt_of_mul_lt_mul_left _ ls.le
    rw [←mul_assoc,←eq,one_mul]
    exact mul_lt_mul_of_pos_right ((mul_lt_of_lt_one_right lq cap).trans (frac_mono q1 qs)) (by positivity)
  have u := compare_prod aa ls (frac_mono q1 qs) up bb
  have v := compare_prod bb (by norm_num : (0:ℚ) < 1)
    (show f r < 1 from sub_lt_self _ (by positivity)) down aa
  unfold f at u v
  field_simp at u v
  constructor
  · rcases le_or_gt A B with l|g
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (by positivity))
        (mul_pos (by positivity) (sub_pos.mpr qs))
    have j : s*(s^3-q^3) < 3*(s-q)*(s^3-1) := by
      have w : 3 < (s-q)*(2*s^2+s*q) := by
        have qlo : q+1 ≤ s := dist
        nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ s-q by linarith) (show 0 ≤ 2*s^2+s*q by positivity),
          one_lt_pow₀ s1 (by decide : 2 ≠ 0),mul_lt_mul_of_pos_left q1 sp,s1]
      linarith only [mul_lt_mul_of_pos_right w (sub_pos.mpr qs)]
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (one_lt_pow₀ s1 (by decide : 3 ≠ 0))).le
    linarith only [mul_lt_mul_of_pos_right u sp,mul_lt_mul_of_pos_left j aa]
  · linarith only [v]

end SunDenominator

/-!
# Four different odd bases

After the first returns have been enforced let p=ls+1 and r=kq+1.
Two strict inequalities trap an integer of fixed parity. The first
uses the difference of the two smaller correction terms, not their sum.
-/
namespace SunDenominator
open FirstReturn SunTowers
variable {q s r p k l t : ℕ}

set_option maxHeartbeats 1200000 in
lemma integer_end (qq : 5 ≤ q) (qs : q < s)
    (pr : p=l*s+1) (rr : r=k*q+1)
    (mult : p*t=q^2+q+1) (tp : 0 < t) (big : 6 ≤ k)
    (lip : 0 < l) (even : 2∣k) (so : Odd q) (kk : 3*k < q) (ls : l < q)
    (six : 6∣k) (six' : 6∣l)
    (hi : q*p*(s-1)*(r-1) < s*r*(q-1)*(p-1)+l*s*(s-q))
    (lo : s*r*(q-1)*(p-1) < q*p*(s-1)*(r-1)+q*s) : False := by
  have p1 : 1 ≤ p := by omega
  have r1 : 1 ≤ r := by omega
  have hq := Nat.odd_iff.mp so
  have eo : 2∣q+1 := by omega
  zify [show 1 ≤ q by omega,show 1 ≤ s by omega,p1,r1,qs.le] at qq qs pr rr mult tp big kk ls six six' hi lo even eo lip
  set Q := (q:ℤ)
  set L := (l:ℤ)
  set K := (k:ℤ)
  set S := (s:ℤ)
  let h := K*(L-1)*(Q-1)-L*(K-1)*(S-1)
  have id : Q*(p:ℤ)*(S-1)*((r:ℤ)-1)-S*(r:ℤ)*(Q-1)*((p:ℤ)-1) =
      (S-Q)*(K*Q+L*S)-h*Q*S := by
    unfold h
    rw [pr,rr];ring
  have qo : 0 < Q := by omega
  have s0 : 0 < S := by omega
  have qs0 := mul_pos qo s0
  have hs : 0 < h := by
    have pos := mul_pos (sub_pos.mpr qs) (mul_pos (show 0 < K by omega) qo)
    apply pos_of_mul_pos_left (b:=Q*S) _ qs0.le
    linarith only [hi,id,pos]
  have cost : (h-1)*(K-1) < K+L := by
    have gt : (K-1)*(S-Q) < Q := by
      apply lt_of_mul_lt_mul_left _ lip.le
      unfold h at hs
      linarith only [hs,mul_pos (show 0 < K by omega) (show 0 < Q-1 by omega),lip]
    have c : Q*(h-1) < (K+L)*(S-Q) := by
      apply lt_of_mul_lt_mul_right _ s0.le
      linarith only [lo,id,mul_nonneg (show 0 ≤ K by omega) (sq_nonneg (S-Q))]
    have u := mul_lt_mul_of_pos_left c (show 0 < K-1 by omega)
    have w := mul_lt_mul_of_pos_left gt (show 0 < K+L by omega)
    apply lt_of_mul_lt_mul_left _ qo.le
    linarith only [u,w]
  have div : (6:ℤ) ∣ h := dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left six _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left six' _) _)
  have h6 : 6 ≤ h := by omega
  have high : 2*K < L := by
    have := mul_le_mul_of_nonneg_right (show 5 ≤ h-1 by omega) (show 0 ≤ K-1 by omega)
    linarith
  have hlim : 3*(L+1-2*K+h) < 4*L := by
    have := mul_le_mul_of_nonneg_left (show 5 ≤ K-1 by omega) (show 0 ≤ h-1 by omega)
    linarith
  have tl : (t:ℤ)*L < Q := by
    have lt : 0 < L := by omega
    rw [pr] at mult
    apply lt_of_mul_lt_mul_left _ s0.le
    have a := mul_le_mul_of_nonneg_left (show Q+1 ≤ S by omega) qo.le
    by_cases t1 : (t:ℤ)=1
    · rw [t1,one_mul];exact mul_lt_mul_of_pos_left ls s0
    have t2 : (2:ℤ) ≤ t := by omega
    linarith only [a,t2,mult]
  let j := (t:ℤ)*K*(L-1)-(K-1)*(Q+1)
  have jid : j*Q = K-1+(t:ℤ)*(L+1-2*K+h) := by
    rw [pr] at mult
    unfold j h
    linear_combination (K-1)*mult
  have je : (2:ℤ)∣j :=
    dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right even _) _) (dvd_mul_of_dvd_right eo _)
  have jp : 0 < j := by
    apply pos_of_mul_pos_left (b:=Q) _ qo.le
    rw [jid]
    exact add_pos (by omega) (mul_pos tp (by omega))
  have jl : j < 2 := by
    apply lt_of_mul_lt_mul_right _ qo.le
    linarith only [jid,kk,tl,mul_lt_mul_of_pos_left hlim tp,qo]
  omega

end SunDenominator

namespace SunDenominator
open FirstReturn SunTowers
variable {q s r p a b i j : ℕ}

lemma up_atom (qp : q.Prime) (hi : 0 < i) : R (q^i) < ceilingR q := by
  rw [r_ceiling qp hi]
  have := qp.pos
  exact mul_lt_of_lt_one_right (ceiling_pos qp) (sub_lt_self _ (by positivity))

lemma lower_atom (qp : q.Prime) (hi : 0 < i) :
    ((q:ℚ)+1)^2/(q:ℚ)^2 < R (q^i) := by
  apply lt_of_lt_of_le _ (grow qp hi).1
  have hp : (1:ℚ) < q := by exact_mod_cast qp.one_lt
  rw [R,s_prime qp,d_prime qp,Nat.cast_mul,Nat.cast_sub qp.one_lt.le]
  push_cast
  have pq : (0:ℚ) < q := by linarith
  have pm : (0:ℚ) < q-1 := by linarith
  field_simp
  linarith

lemma boundary (qp : q.Prime) (sp : s.Prime) (rp : r.Prime)
    (hi : 0 < i) (hj : 0 < j) (hb : 0 < b)
    (below : R (q^i) < R (s^j)*R (r^b)) :
    (q+1)*(s-1)*(r-1) < q*s*r := by
  have lo := lower_atom qp hi
  have hi' := mul_lt_mul_of_pos_right (up_atom sp hj) (rpos (pow_pos rp.pos b))
  have hi'' := mul_lt_mul_of_pos_left (up_atom rp hb) (ceiling_pos sp)
  have win := lo.trans (below.trans (hi'.trans hi''))
  have := qp.pos
  have := sp.pos
  have := rp.pos
  have := Nat.sub_pos_of_lt sp.one_lt
  have := Nat.sub_pos_of_lt rp.one_lt
  unfold ceilingR at win
  field_simp at win
  have test : (((q:ℚ)+1)*↑(s-1)*↑(r-1))^2 < ((q:ℚ)*s*r)^2 := by
    simp only [mul_pow]
    linarith only [win]
  have test' : ((q+1)*(s-1)*(r-1))^2 < (q*s*r)^2 := by exact_mod_cast test
  exact lt_of_not_ge fun h => test'.not_ge (Nat.pow_le_pow_left h _)

lemma narrow (hq : 3 ≤ q) (qs : q+2 ≤ s) (sr : s+2 ≤ r)
    (win : (q+1)*(s-1)*(r-1) < q*s*r) : s ≤ 2*q ∧ r < q^3 := by
  zify [show 1 ≤ s by omega,show 1 ≤ r by omega] at win
  have t : ((s:ℤ)-q-1)*(r-q-1) < q*(q+1) := by linarith only [win]
  constructor
  · by_contra! h
    have h' : (q:ℤ) ≤ s-q-1 := by omega
    have h'' : (q:ℤ)+1 ≤ r-q-1 := by omega
    exact t.not_ge (mul_le_mul h' h'' (by positivity) (by omega))
  · have r0 : (r:ℤ)-q-1 < q*(q+1) :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by omega) (by omega)) t
    zify at hq ⊢
    have sq : (q:ℤ)^2 ≥ 3*q := by nlinarith only [hq]
    have cube := mul_le_mul_of_nonneg_right hq (sq_nonneg (q:ℤ))
    linarith only [cube,sq,hq,r0]

lemma upper_shared (qp : q.Prime) (rp : r.Prime) (pp : p.Prime)
    (hi : 0 < i) (hj : 0 < j) (ha : 0 < a) (hb : 0 < b) (pr : 2*r+1 ≤ p)
    (eq : R (q^i)*R (p^a)=R (q^j)*R (r^b)) : q^(2*j+1) < r := by
  have rr : (1:ℚ) < r := by exact_mod_cast rp.one_lt
  have pr' : 2*(r:ℚ) ≤ (p:ℚ)-1 := by
    have u : 2*(r:ℚ)+1 ≤ p := by exact_mod_cast pr
    linarith
  have po : (1:ℚ) < p := by exact_mod_cast pp.one_lt
  have hpp : (0:ℚ) < p-1 := by linarith
  have hr0 : (0:ℚ) < r := by linarith
  have hr1 : (0:ℚ) < r-1 := by linarith
  have cap : ceilingR p * (r:ℚ) < R (r^b)*(r-1:ℚ) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (grow rp hb).1 hr1.le)
    rw [ceilingR,Nat.cast_sub pp.one_lt.le,Nat.cast_one,R,s_prime rp,d_prime rp,Nat.cast_mul,
      Nat.cast_sub rp.one_lt.le]; push_cast
    have t : (p:ℚ)*r ≤ (p-1)*(r+1/2) := by linarith
    have b' := mul_self_le_mul_self (by positivity) t
    field_simp
    linarith only [b',sq_pos_of_pos hpp]
  have sep := (mul_lt_mul_of_pos_right (up_atom pp ha) hr0).trans cap
  have q1 : (1:ℚ) < q := by exact_mod_cast qp.one_lt
  have up : R (q^i)*(r-1:ℚ) > R (q^j)*r := by
    apply lt_of_mul_lt_mul_right _ (rpos (pow_pos pp.pos a)).le
    linarith only [mul_lt_mul_of_pos_left sep (rpos (pow_pos qp.pos j)),congrArg (· *((r:ℚ)-1)) eq]
  have x := up.trans ((mul_lt_mul_of_pos_right (up_atom qp hi) hr1))
  rw [r_ceiling qp hj] at x
  have final : (1-((q:ℚ)^(2*j+1))⁻¹)*r < (r:ℚ)-1 := by
    apply lt_of_mul_lt_mul_left _ (ceiling_pos qp).le
    linarith only [x]
  have hq : (0:ℚ) < q := by linarith
  field_simp at final
  have : (q:ℚ)^(2*j+1) < r := by linarith only [final]
  exact_mod_cast this

end SunDenominator

namespace SunDenominator
open FirstReturn SunTowers
variable {q s r p l k : ℕ}

set_option maxHeartbeats 1200000 in
lemma final_window (Q : Prime3Mod4 q) (S' : Prime3Mod4 s) (R' : Prime3Mod4 r) (P : Prime3Mod4 p)
    (qs : q < s) (sr : s < r) (rp : r < p) (eq : R q*R p=R s*R r)
    (pr : p=l*s+1) (rr : r=k*q+1) (_lp : 0 < l) (kk : 3*k < q) (ls : l < q) :
    q*p*(s-1)*(r-1) < s*r*(q-1)*(p-1)+l*s*(s-q) ∧
    s*r*(q-1)*(p-1) < q*p*(s-1)*(r-1)+q*s := by
  let A := q*p*(s-1)*(r-1)
  let B := s*r*(q-1)*(p-1)
  have q1 : 1 < q := Q.prime.one_lt
  have r1 := R'.prime.one_lt
  have s1 := S'.prime.one_lt
  have p1 := P.prime.one_lt
  have pay (w : ℕ) (h : w.Prime) :
      R w * (↑(w-1):ℚ)^2 = f w*(w:ℚ)^2 := by
    have h1 : 0 < w-1 := Nat.sub_pos_of_lt h.one_lt
    have h2 := h.pos
    have t := r_ceiling (a:=1) h (by decide)
    rw [pow_one] at t
    rw [t,ceilingR,f]
    field_simp
  have q0 := Nat.sub_pos_of_lt q1
  have s0 := Nat.sub_pos_of_lt s1
  have r0 := Nat.sub_pos_of_lt r1
  have p0 := Nat.sub_pos_of_lt p1
  have a_pos : 0 < (A:ℚ) := by unfold A;positivity
  have b_pos : 0 < (B:ℚ) := by unfold B;positivity
  have id : f q*f p*(A:ℚ)^2=f s*f r*(B:ℚ)^2 := by
    simp only [A,B,Nat.cast_mul,mul_pow]
    calc
      _ = (f q*(q:ℚ)^2)*(f p*(p:ℚ)^2)*(↑(s-1):ℚ)^2*(↑(r-1):ℚ)^2 := by ring
      _ = (f s*(s:ℚ)^2)*(f r*(r:ℚ)^2)*(↑(q-1):ℚ)^2*(↑(p-1):ℚ)^2 := by
        rw [←pay q Q.prime,←pay p P.prime,←pay s S'.prime,←pay r R'.prime]
        linear_combination (↑(q-1):ℚ)^2*(↑(p-1):ℚ)^2*(↑(s-1):ℚ)^2*(↑(r-1):ℚ)^2 * eq
      _ = _ := by ring
  obtain ⟨up,low⟩ := refined (p:=(p:ℚ)) (q:=(q:ℚ)) (s:=(s:ℚ)) (r:=(r:ℚ)) a_pos b_pos (by exact_mod_cast q1) (by exact_mod_cast qs)
    (by exact_mod_cast sr) (by exact_mod_cast rp) (by exact_mod_cast (show q+1 ≤ s by omega)) id
  have a : 3*A ≤ l*s^2*q^3 := by
    have c : p*(s-1) ≤ l*s^2 := by
      rw [pr]
      zify [s1.le]
      nlinarith
    have d := Nat.mul_le_mul (show 3*k ≤ q by omega) c
    unfold A
    rw [show r-1=k*q by omega]
    linarith only [Nat.mul_le_mul_right (q*q) d]
  have b : B ≤ r^3*(q*s) := by
    have c := Nat.mul_le_mul (show q-1 ≤ q by omega) (show l ≤ r by omega)
    have d := Nat.mul_le_mul c (show s ≤ r by omega)
    unfold B
    rw [show p-1=l*s by omega]
    linarith only [Nat.mul_le_mul_right (s*r) d]
  change A < B+l*s*(s-q) ∧ B < A+q*s
  have aq : 3*(A:ℚ) ≤ (l:ℚ)*s^2*q^3 := by exact_mod_cast a
  have bq : (B:ℚ) ≤ (r:ℚ)^3*(q*s) := by exact_mod_cast b
  constructor
  · have price : (A:ℚ) < B+(l:ℚ)*s*(s-q) := by
      apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ q^3*s by positivity)
      linarith only [up,mul_le_mul_of_nonneg_right aq
        (sub_nonneg.mpr (show (q:ℚ) ≤ s by exact_mod_cast qs.le))]
    rw [←Nat.cast_sub qs.le] at price
    exact_mod_cast price
  · have price : (B:ℚ) < A+(q:ℚ)*s := by
      apply lt_of_mul_lt_mul_right _ (show (0:ℚ) < (r:ℚ)^3 by positivity).le
      linarith only [low,bq]
    exact_mod_cast price

lemma final_ban (Q : Prime3Mod4 q) (S' : Prime3Mod4 s) (R' : Prime3Mod4 r) (P : Prime3Mod4 p)
    (qs : q < s) (sr : s < r) (rp : r < p) (eq : R q*R p=R s*R r)
    (pr : s ∣ p-1) (rr : q ∣ r-1) (pq : p ∣ S q) (rs : r ∣ S s) : False := by
  obtain ⟨t,ht,id⟩ := odd_quotient P Q (qs.trans (sr.trans rp)) pq
  have pt : 3*p ≤ q^2+q+1 := by rw [←id,mul_comm];exact Nat.mul_le_mul_left _ ht
  have qq : 5 ≤ q := by
    have := Q.residue
    by_contra! h
    rw [show q=3 by omega] at pt
    have := S'.residue
    omega
  obtain ⟨l,el⟩ := pr
  obtain ⟨k,ek⟩ := rr
  have pe : p=l*s+1 := by rw [mul_comm];omega
  have re : r=k*q+1 := by rw [mul_comm];omega
  have l0 : 0 < l := Nat.pos_of_mul_pos_left (show 0 < s*l by omega)
  have k0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < q*k by omega)
  have div (x y : ℕ) (Y : Prime3Mod4 y) (yh : 5 ≤ y) (xy : y*x=r-1 ∨ y*x=p-1) :
      6∣x := by
    have dx : 3 ∣ y*x := by
      rcases xy with e|e
      · rw [e];exact third R' S' sr rs
      rw [e]; exact third P Q (by omega) pq
    have miss : ¬3∣y := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Y.prime).mp d;omega
    have d3 := (Nat.prime_three.dvd_mul.mp dx).resolve_left miss
    have d2 : 2 ∣ x := by
      apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ y*x by
        have := R'.residue;have := P.residue;omega)).resolve_left Y.odd.not_two_dvd_nat
    omega
  have dk := div k q Q qq (.inl ek.symm)
  have dl := div l s S' (by omega) (.inr el.symm)
  have kk : 3*k < q := by
    by_contra! h
    have nh : 3*k ≠ q := fun e =>
      (Nat.prime_three.ne_one (by
        have t := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Q.prime).mp ⟨k,e.symm⟩;omega))
    nlinarith [Nat.mul_le_mul_right q (show q+1 ≤ 3*k by omega)]
  have ls : l < q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right s h]
  obtain ⟨hi,lo⟩ := final_window Q S' R' P qs sr rp eq pe re l0 kk ls
  exact integer_end qq qs pe re id (by omega) (by omega) l0 (by omega) Q.odd kk ls dk dl hi lo

end SunDenominator

/-!
# Which other block has to supply the prime?

A denominator on one side is paid for by the other denominator
or by a geometric block on the same side. When a prime is shared,
only the *difference* of its two exponents can be charged.
-/
namespace SunDenominator
open FirstReturn SunTowers
variable {p q r s a b i j X Y Z : ℕ}

lemma separate_demand (P : Prime3Mod4 p) (ha : 0 < a)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (eq : R (p^a)*R X=R Y*R Z) :
    p^(2*a-1) ∣ S X * D Y * D Z := by
  have e := cross (pow_pos P.prime.pos a) hx hy hz eq
  have c := P.prime.coprime_iff_not_dvd.mpr (no_self (a:=a) P.prime)
  apply (c.pow_left (2*a-1)).dvd_of_dvd_mul_left
  rw [mul_assoc (S X),←mul_assoc (S (p^a)),e,d_power P.prime ha]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma shared_demand (P : Prime3Mod4 p) (hb : 0 < b) (lt : b < a)
    (hx : 0 < X) (hy : 0 < Y) (eq : R (p^a)*R X=R (p^b)*R Y) :
    p^(2*(a-b)) ∣ S X * D Y := by
  have pp := P.prime
  have e := cross (pow_pos pp.pos a) hx (pow_pos pp.pos b) hy eq
  rw [d_power pp hb,d_power pp (by omega : 0 < a),
    show 2*a-1=2*(a-b)+(2*b-1) by omega,pow_add] at e
  have c := pp.coprime_iff_not_dvd.mpr (no_self (a:=a) pp)
  apply (c.pow_left (2*(a-b))).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (pow_pos pp.pos (2*b-1)) (Nat.sub_pos_of_lt pp.one_lt))
  refine dvd_trans (b:=S (p^b)*S Y*(p^(2*(a-b))*p^(2*b-1)*(p-1)*D X)) ?_ (dvd_of_eq ?_)
  · show p^(2*b-1)*(p-1)*p^(2*(a-b)) ∣ S (p^b)*S Y*(p^(2*(a-b))*p^(2*b-1)*(p-1)*D X)
    rw [mul_comm (p^(2*b-1)*(p-1)),←mul_assoc (p^(2*(a-b)))]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [←e];ring

lemma full_pay (P : Prime3Mod4 p) {e : ℕ} (dv : p^e ∣ X*Y*Z) (ny : ¬p∣Y) (nz : ¬p∣Z) :
    p^e ∣ X := by
  exact ((P.prime.coprime_iff_not_dvd.mpr ny).pow_left _).dvd_of_dvd_mul_right
    (((P.prime.coprime_iff_not_dvd.mpr nz).pow_left _).dvd_of_dvd_mul_right dv)

lemma move_left (P : Prime3Mod4 p) {e : ℕ} (dv : p^e ∣ X*Y) (ny : ¬p∣Y) :
    p^e ∣ X :=
  ((P.prime.coprime_iff_not_dvd.mpr ny).pow_left _).dvd_of_dvd_mul_right dv

lemma one_copy (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (lt : q < p) (ha : 0 < a)
    (dv : p^(2*a-1) ∣ S q) : a=1 := by
  by_contra h
  have hg := Q.big
  have v := Nat.le_of_dvd (S_pos Q.prime.pos) dv
  have low := Nat.pow_le_pow_right P.prime.pos (show 2 ≤ 2*a-1 by omega)
  rw [s_prime Q.prime] at v
  have t := Nat.pow_le_pow_left (show q+1 ≤ p by omega) 2
  nlinarith only [v,low,t,hg]

lemma use_one (_P : Prime3Mod4 p) {e X : ℕ} (he : 0 < e) (d : p^e∣X) : p∣X :=
  (dvd_pow_self _ he.ne').trans d

lemma off_bottom (P : Prime3Mod4 p) (Q : Prime3Mod4 q) (_lt : p < q) (limit : q ≤ 2*p) :
    ¬p∣q-1 := by
  rintro ⟨c,hc⟩
  have p0 := P.big
  have hq := Q.residue
  have hp := P.residue
  have lim : c < 2 := by
    by_contra! high
    have := Nat.mul_le_mul_left p high
    omega
  interval_cases c <;> simp at hc <;> omega

lemma twice_dvd (P : Prime3Mod4 p) (R' : Prime3Mod4 r) (d : r ∣ p-1) :
    ∃ l, 2 ≤ l ∧ p=l*r+1 := by
  obtain ⟨l,eq⟩ := d
  have rp := R'.residue
  have pp := P.residue
  have h : 2 ≤ l := by
    by_contra! bad
    interval_cases l <;> simp at eq <;> omega
  exact ⟨l,h,by rw [mul_comm]; omega⟩

end SunDenominator

/-!
# Excluding a chain q → p, r | p−1, q^h | r−1
For h=1 at the smaller base, the constant term modulo q is too small.
For shared q, h is even and the parity of the geometric remainder
excludes the sole possible multiple of q^h.
-/
namespace SunDenominator
open FirstReturn SunTowers
variable {q p r i j l t : ℕ}

lemma singleton_chain (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (R' : Prime3Mod4 r)
    (qr : q < r) (rp : r < p) (d : p∣S q) (h : q∣r-1) : ¬r∣p-1 := by
  intro pay
  obtain ⟨l,hl,pe⟩ := twice_dvd P R' pay
  obtain ⟨k,hk,re⟩ := twice_dvd R' Q h
  obtain ⟨t,ht,eq⟩ := odd_quotient P Q (qr.trans rp) d
  have big := Q.big
  have r2 : 2*q+1 ≤ r := by nlinarith only [re,Nat.mul_le_mul_right q hk]
  have cap : t*(l+1) < q+1 := by
    have hle := Nat.mul_le_mul_right (r*t) (show 2*(l+1) ≤ 3*l by omega)
    have hi := Nat.mul_le_mul_right (q+1) r2
    rw [pe] at eq
    apply Nat.lt_of_mul_lt_mul_right (a:=2*r)
    nlinarith only [hi,hle,big,eq,sq_nonneg ((q:ℤ)-2),show 0 ≤ t by omega]
  have id : t*(l+1)+q*(t*l*k) = q*(q+1)+1 := by
    rw [pe,re] at eq
    linarith only [eq]
  have more : 1 < t*(l+1) := by nlinarith
  have rem : q ∣ t*(l+1)-1 := by
    have f := Nat.dvd_sub (Nat.dvd_mul_right q (q+1)) (Nat.dvd_mul_right q (t*l*k))
    rwa [show q*(q+1)-q*(t*l*k) = t*(l+1)-1 by omega] at f
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < t*(l+1)-1) (by omega) rem

lemma shared_chain (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (R' : Prime3Mod4 r) (ji : j < i)
    (d : p∣S (q^i)) (h : q^(2*(i-j))∣r-1)
    (pay : r∣p-1) (size : q^(2*j+1) < r) : False := by
  obtain ⟨l,hl,pe⟩ := twice_dvd P R' pay
  obtain ⟨t,eq⟩ := d
  have op := (oddS Q i).of_dvd_nat (show t ∣ S (q^i) by rw [eq];exact dvd_mul_left _ _)
  have hq := Q.big
  have half := P.residue
  have blue := R'.residue
  have hle : 2∣l :=
    (Nat.prime_two.dvd_mul.mp (show 2∣l*r by omega)).resolve_right R'.odd.not_two_dvd_nat
  let H := q^(2*(i-j))
  let B := (q-1)*t
  let X := B*(l+1)+1
  have id : H*q^(2*j+1)=B*(l*r+1)+1 := by
    have hh := sum_identity (a:=i) Q.prime
    rw [eq,pe] at hh
    unfold H B
    rw [←pow_add,show 2*(i-j)+(2*j+1)=2*i+1 by omega]
    linarith only [hh]
  have dv : H∣X := by
    have large : H ∣ B*(l*r+1)+1 := id ▸ dvd_mul_right H (q^(2*j+1))
    have paid := dvd_mul_of_dvd_right h (B*l)
    have eqn : X+B*l*(r-1)=B*(l*r+1)+1 := by
      unfold X
      rw [Nat.mul_sub_left_distrib,mul_one]
      have ht : B*l ≤ B*l*r := Nat.le_mul_of_pos_right _ R'.prime.pos
      have h0 : X+B*l*r = B*(l*r+1)+1+B*l := by unfold X;ring
      unfold X at h0;omega
    rw [←eqn] at large
    exact (Nat.dvd_add_iff_left paid).mpr large
  have H0 : 0 < H := pow_pos Q.prime.pos _
  have H1 : 1 < H := one_lt_pow₀ Q.prime.one_lt (by omega)
  have small : X < 2*H := by
    have u : B*(l+1) ≤ 2*(B*l) := by nlinarith only [Nat.mul_le_mul_left B (show l+1 ≤ 2*l by omega)]
    have v : B*l < H := by
      apply Nat.lt_of_mul_lt_mul_right (a:=r)
      have mul := Nat.mul_lt_mul_of_pos_left size H0
      nlinarith only [id,mul,Nat.zero_le B]
    unfold X;omega
  have same : H=X := by
    obtain ⟨z,hz⟩ := dv
    have pos : 0 < X := Nat.succ_pos _
    have z1 : z=1 := by
      have zh := Nat.pos_of_mul_pos_left (by rw [←hz];exact pos : 0 < H*z)
      by_contra ne
      have := Nat.mul_le_mul_left H (show 2 ≤ z by omega)
      linarith
    rw [hz,z1,mul_one]
  have high : 2*(q-1) ∣ H-1 := by
    have q2 : 2*(q-1)∣q^2-1 := by
      rw [show q^2-1=(q+1)*(q-1) by
        have : q^2=(q+1)*(q-1)+1 := by
          zify [show 1 ≤ q by omega]
          ring
        omega]
      exact Nat.mul_dvd_mul (by have := Q.residue;omega) (dvd_refl _)
    have sq := Nat.sub_dvd_pow_sub_pow (q^2) 1 (i-j)
    rw [one_pow,←pow_mul] at sq
    exact q2.trans sq
  rw [same,show X-1=(q-1)*t*(l+1) by unfold X B;omega,mul_comm 2, mul_assoc (q-1)] at high
  have bad := Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt Q.prime.one_lt) high
  exact (op.mul (Nat.odd_iff.mpr (by omega : (l+1)%2=1))).not_two_dvd_nat bad

end SunDenominator

/-! # Obligations when the two inputs have a common prime -/
namespace SunDenominator
open FirstReturn SunTowers
variable {p q r s a b i j : ℕ}

lemma atom_lt (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (l : q < p) (i0 : 0 < i) (a0 : 0 < a) :
    R (p^a) < R (q^i) :=
  (compare l Q.prime P.prime a0).trans_le (grow Q.prime i0).1

lemma rb_increasing (P : Prime3Mod4 p) (a0 : 0 < a) (_b0 : 0 < b) (h : a ≤ b) :
    R (p^a) ≤ R (p^b) := by
  rcases lt_or_eq_of_le h with l|l
  · exact (power_step P.prime a0 l).le
  · rw [l]

lemma rb_exponent (P : Prime3Mod4 p) (a0 : 0 < a) (b0 : 0 < b)
    (lt : R (p^a) < R (p^b)) : a < b := by
  by_contra! h
  exact lt.not_ge (rb_increasing P b0 a0 h)

lemma top_link (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (S' : Prime3Mod4 s) (R' : Prime3Mod4 r)
    (_hi : 0 < i) (ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (sp : s < p) (rp : r < p)
    (eq : R (q^i)*R (p^a) = R (s^j)*R (r^b)) :
    p^(2*a-1) ∣ S (q^i) := by
  rw [mul_comm] at eq
  have dv := separate_demand P ha (pow_pos Q.prime.pos i) (pow_pos S'.prime.pos j)
    (pow_pos R'.prime.pos b) eq
  exact full_pay P dv (no_block P S' sp.ne' (too_big S' P sp) hj)
    (no_block P R' rp.ne' (too_big R' P rp) hb)

lemma shared_small (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (R' : Prime3Mod4 r)
    (hi : 0 < i) (ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (qr : q < r) (rp : r < p)
    (eq : R (q^i)*R (p^a) = R (q^j)*R (r^b)) : False := by
  have qp := qr.trans rp
  have link := use_one P (show 0 < 2*a-1 by omega)
    (top_link Q P Q R' hi ha hj hb qp rp eq)
  have lt : j < i := by
    apply rb_exponent Q hj hi
    apply lt_of_mul_lt_mul_right _ (rpos (pow_pos P.prime.pos a)).le
    rw [eq]
    exact mul_lt_mul_of_pos_left (atom_lt R' P rp hb ha) (rpos (pow_pos Q.prime.pos j))
  have hit := shared_demand Q hj lt (pow_pos P.prime.pos _) (pow_pos R'.prime.pos _) eq
  have div := directed Q R' qr.ne hb hit (no_reverse P Q qp.ne' link a)
  have qr' := use_one Q (show 0 < 2*(i-j) by omega) div
  have off : ¬ r∣S (q^j) := fun h => not_one R' Q qr.ne' h qr'
  have other := separate_demand R' hb (pow_pos Q.prime.pos j) (pow_pos Q.prime.pos i)
    (pow_pos P.prime.pos a) (by rw [mul_comm,←eq])
  have miss : ¬r ∣ S (q^j)*D (q^i) := fun h =>
    no_block R' Q qr.ne' (too_big Q R' qr) hi ((R'.prime.dvd_mul.mp h).resolve_left off)
  have pay := use_one R' (show 0 < 2*b-1 by omega) (directed R' P rp.ne ha other miss)
  obtain ⟨l,hl,pl⟩ := twice_dvd P R' pay
  have pair : 2*r+1 ≤ p := by rw [pl];exact Nat.add_le_add_right (Nat.mul_le_mul_right r hl) _
  exact shared_chain Q P R' lt link div pay (upper_shared Q.prime R'.prime P.prime hi hj ha hb pair eq)

/-- If the larger prime p is shared and the first exponent at p is
strictly larger, the other prime q of that input would have to be
paid by the smaller prime s or by a forbidden reverse return. -/
lemma shared_top (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (S' : Prime3Mod4 s)
    (hi : 0 < i) (_ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (qp : q < p) (sq : s < q) (ba : b < a)
    (eq : R (q^i)*R (p^a)=R (s^j)*R (p^b)) : False := by
  have sh := shared_demand P hb ba (pow_pos Q.prime.pos i) (pow_pos S'.prime.pos j)
    (by rwa [mul_comm, mul_comm (R (p^b))])
  have link := use_one P (show 0 < 2*(a-b) by omega) (move_left P sh
    (no_block P S' (sq.trans qp).ne' (too_big S' P (sq.trans qp)) hj))
  have hit := separate_demand Q hi (pow_pos P.prime.pos a) (pow_pos S'.prime.pos j)
    (pow_pos P.prime.pos b) eq
  exact no_reverse P Q qp.ne' link a (use_one Q (show 0 < 2*i-1 by omega)
    (full_pay Q hit (no_block Q S' sq.ne' (too_big S' Q sq) hj)
      (no_block Q P qp.ne (not_one P Q qp.ne' link) hb)))

lemma both_changed (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (qp : q < p)
    (hj : 0 < j) (ha : 0 < a) (ji : j < i) (ab : a < b)
    (eq : R (q^i)*R (p^a)=R (q^j)*R (p^b)) : False := by
  have high := shared_demand P ha ab (pow_pos Q.prime.pos j) (pow_pos Q.prime.pos i)
    (by rw [mul_comm,mul_comm (R (p^a))];exact eq.symm)
  have link := use_one P (show 0 < 2*(b-a) by omega)
    (move_left P high (no_block P Q qp.ne' (too_big Q P qp) (by omega)))
  have low := shared_demand Q hj ji (pow_pos P.prime.pos a) (pow_pos P.prime.pos b) eq
  exact no_reverse P Q qp.ne' link a (use_one Q (show 0 < 2*(i-j) by omega)
    (move_left Q low (no_block Q P qp.ne (not_one P Q qp.ne' link) (by omega))))

end SunDenominator

/-!
# Reducing the four different primes to four first powers

The size estimate is used twice. It blocks q | s−1 before we know
the exponents, then prevents the transfer q^(2i−1) | r−1 for i > 1.
-/
namespace SunDenominator
open FirstReturn SunTowers
variable {p q r s i j a b : ℕ}

lemma four_different (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (S' : Prime3Mod4 s) (R' : Prime3Mod4 r)
    (hi : 0 < i) (ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (qs : q < s) (sr : s < r) (rp : r < p)
    (eq : R (q^i)*R (p^a)=R (s^j)*R (r^b)) : False := by
  have qr := qs.trans sr
  have sp := sr.trans rp
  have qp := qr.trans rp
  have first := top_link Q P S' R' hi ha hj hb sp rp eq
  have link := use_one P (show 0 < 2*a-1 by omega) first
  have small := boundary Q.prime S'.prime R'.prime hi hj hb
    (show R (q^i) < R (s^j)*R (r^b) by
      rw [←eq];exact lt_mul_of_one_lt_right (rpos (pow_pos Q.prime.pos _))
        (rstrict (one_lt_pow₀ P.prime.one_lt ha.ne')))
  obtain ⟨s2,r3⟩ := narrow Q.big
    (by have := Q.apart S' qs;omega : q+2 ≤ s) (by have := S'.apart R' sr;omega : s+2 ≤ r) small
  have hit := separate_demand Q hi (pow_pos P.prime.pos a) (pow_pos S'.prime.pos j)
    (pow_pos R'.prime.pos b) eq
  have miss : ¬q ∣ S (p^a)*D (s^j) := fun d =>
    no_block Q S' qs.ne (off_bottom Q S' qs s2) hj
      ((Q.prime.dvd_mul.mp d).resolve_left (no_reverse P Q qp.ne' link a))
  have dv := directed Q R' qr.ne hb hit miss
  have pay := use_one Q (show 0 < 2*i-1 by omega) dv
  have i1 : i=1 := by
    by_contra h
    have v := Nat.le_of_dvd (Nat.sub_pos_of_lt R'.prime.one_lt) dv
    have := Nat.pow_le_pow_right Q.prime.pos (show 3 ≤ 2*i-1 by omega)
    omega
  subst i
  rw [pow_one] at first link
  have a1 := one_copy P Q qp ha first
  have off := singleton_chain Q P R' qr rp link pay
  have dR := separate_demand R' hb (pow_pos S'.prime.pos j) Q.prime.pos
    (pow_pos P.prime.pos a) (by rw [pow_one] at eq; rw [mul_comm,←eq])
  have nd : ¬r∣D q := by simpa using no_block R' Q qr.ne' (too_big Q R' qr) (by decide : 0 < 1)
  have second := full_pay R' dR nd (no_block R' P rp.ne off ha)
  have back := use_one R' (show 0 < 2*b-1 by omega) second
  have hitS := separate_demand S' hj (pow_pos R'.prime.pos b) Q.prime.pos
    (pow_pos P.prime.pos a) (by rw [pow_one] at eq; exact eq.symm)
  have ns : ¬s∣D q := by simpa using no_block S' Q qs.ne' (too_big Q S' qs) (by decide : 0 < 1)
  have notS : ¬s ∣ S (r^b)*D q := fun d =>
    ns ((S'.prime.dvd_mul.mp d).resolve_left (no_reverse R' S' sr.ne' back b))
  have div := directed S' P sp.ne ha hitS notS
  have other := use_one S' (show 0 < 2*j-1 by omega) div
  have j1 : j=1 := by
    have v := Nat.le_of_dvd (Nat.sub_pos_of_lt P.prime.one_lt) div
    have h := Nat.le_of_dvd (S_pos Q.prime.pos) link
    rw [s_prime Q.prime] at h
    by_contra miss
    have large := Nat.pow_le_pow_right S'.prime.pos (show 2 ≤ 2*j-1 by omega)
    nlinarith only [v.trans (Nat.sub_le p 1),h,large,Nat.pow_le_pow_left (show q+1 ≤ s by omega) 2,Q.big]
  subst j
  rw [pow_one] at second back
  have b1 := one_copy R' S' sr hb second
  rw [a1,b1,pow_one,pow_one,pow_one,pow_one] at eq
  exact final_ban Q S' R' P qs sr rp eq other pay link back
end SunDenominator

/-! # Equality between two inputs with two primes each, all 3 mod 4 -/
namespace SunDenominator
open FirstReturn
variable {p q r s i j a b : ℕ}

lemma swap_order {x y u v : ℚ} (yp : 0 < y) (up : 0 < u)
    (eq : x*y=u*v) (lt : y < v) : u < x :=
  lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left lt up).trans_eq eq.symm) yp.le

lemma switch_order {x y u v : ℚ} (xp : 0 < x) (vp : 0 < v)
    (eq : x*y=u*v) (lt : u < x) : y < v :=
  lt_of_mul_lt_mul_left (eq.trans_lt (mul_lt_mul_of_pos_right lt vp)) xp.le

lemma top_larger (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (S' : Prime3Mod4 s) (R' : Prime3Mod4 r)
    (hi : 0 < i) (ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (sr : s < r) (rp : r < p)
    (eq : R (q^i)*R (p^a)=R (s^j)*R (r^b)) : False := by
  have gt := swap_order (rpos (pow_pos P.prime.pos a)) (rpos (pow_pos S'.prime.pos j))
    eq (atom_lt R' P rp hb ha)
  rcases lt_trichotomy q s with qs|qs|qs
  · exact four_different Q P S' R' hi ha hj hb qs sr rp eq
  · subst s
    exact shared_small Q P R' hi ha hj hb sr rp eq
  · exact gt.not_ge (atom_lt S' Q qs hj hi).le

lemma same_large_base (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (S' : Prime3Mod4 s)
    (hi : 0 < i) (ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (qs : q < s) (sp : s < p)
    (eq : R (q^i)*R (p^a)=R (s^j)*R (p^b)) : False := by
  have gt := switch_order (rpos (pow_pos Q.prime.pos i)) (rpos (pow_pos P.prime.pos b))
    eq (atom_lt Q S' qs hi hj)
  exact shared_top S' P Q hj hb hi ha sp qs (rb_exponent P ha hb gt) eq.symm

theorem odd_pairs (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (S' : Prime3Mod4 s) (R' : Prime3Mod4 r)
    (hi : 0 < i) (ha : 0 < a) (hj : 0 < j) (hb : 0 < b)
    (qp : q < p) (sr : s < r)
    (eq : R (q^i)*R (p^a)=R (s^j)*R (r^b)) :
    q^i*p^a=s^j*r^b := by
  rcases lt_trichotomy p r with lt|same|gt
  · exact (top_larger S' R' Q P hj hb hi ha qp lt eq.symm).elim
  · subst r
    rcases lt_trichotomy q s with qs|qs|qs
    · exact (same_large_base Q P S' hi ha hj hb qs sr eq).elim
    · subst s
      have px := rpos (pow_pos Q.prime.pos i)
      have py := rpos (pow_pos Q.prime.pos j)
      have pa := rpos (pow_pos P.prime.pos a)
      have pb := rpos (pow_pos P.prime.pos b)
      rcases lt_trichotomy i j with it|it|it
      · have t := switch_order py pa eq.symm (power_step Q.prime hi it)
        exact (both_changed Q P qp hi hb it (rb_exponent P hb ha t) eq.symm).elim
      · subst j
        have t := mul_left_cancel₀ px.ne' eq
        rcases lt_trichotomy a b with e|e|e
        · exact ((power_step P.prime ha e).ne t).elim
        · rw [e]
        · exact ((power_step P.prime hb e).ne t.symm).elim
      · have t := switch_order px pb eq (power_step Q.prime hj it)
        exact (both_changed Q P qp hj ha it (rb_exponent P ha hb t) eq).elim
    · exact (same_large_base S' P Q hj hb hi ha qs qp eq.symm).elim
  · exact (top_larger Q P S' R' hi ha hj hb sr gt eq).elim

end SunDenominator

/-! # Recovering the possible types from the reduced denominator -/
namespace SunDenominator
open FirstReturn SunTowers Finset
variable {m n p q a b : ℕ}

lemma den_guard (hn : 0 < n) (guard : ¬8∣(R n).den) : ¬ 8∣D n := by
  have ht : (↑(S n) : ℚ) / ↑(D n) = ((R n).num : ℚ) / ((R n).den : ℚ) :=
    (Rat.num_div_den (R n)).symm
  have nn := dpos hn
  have pp := (R n).den_pos
  rw [div_eq_div_iff (by positivity) (by positivity)] at ht
  have dv : D n ∣ S n*(R n).den := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(R n).num,?_⟩
    rw [Int.natCast_mul,mul_comm (↑(D n):ℤ)]
    exact_mod_cast ht
  intro h
  exact guard (((s_odd hn).coprime_two_left.pow_left 3).dvd_of_dvd_mul_left (h.trans dv))

lemma unit_weight (pp : p.Prime) (ha : 0 < a) : 2 ∣ D (p^a) := by
  rw [d_power pp ha]
  rcases pp.eq_two_or_odd with h|h
  · subst p
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact dvd_mul_of_dvd_right (by omega) _

lemma low_count (hn : 0 < n) (lim : ¬ 8∣D n) : n.primeFactors.card ≤ 2 := by
  have cost : 2^n.primeFactors.card ∣ D n := by
    rw [den_factor hn,←prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p h => ?_
    have hp := Nat.prime_of_mem_primeFactors h
    exact unit_weight hp (hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h))
  by_contra! high
  exact lim ((pow_dvd_pow 2 (show 3 ≤ n.primeFactors.card by omega)).trans cost)

lemma two_class (pp : p.Prime) (ha : 0 < a) (lim : ¬4∣D (p^a)) :
    (p=2 ∧ a=1) ∨ Prime3Mod4 p := by
  rw [d_power pp ha] at lim
  rcases pp.eq_two_or_odd with h|h
  · refine .inl ⟨h,?_⟩
    by_contra ne
    subst p
    exact lim (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ 2*a-1 by omega)) _)
  have miss : ¬4∣p-1 := fun t => lim (dvd_mul_of_dvd_right t _)
  exact .inr ⟨pp,by omega⟩

def PairShape (n : ℕ) : Prop :=
  (∃ p a : ℕ, Prime3Mod4 p ∧ 0 < a ∧ n=2*p^a) ∨
  ∃ q p i a : ℕ, Prime3Mod4 q ∧ Prime3Mod4 p ∧ q < p ∧ 0 < i ∧ 0 < a ∧ n=q^i*p^a

lemma sorted_case (hn : 0 < n) (lim : ¬8∣D n) (qp : q < p)
    (s : n.primeFactors = {q,p}) : PairShape n := by
  have mq : q ∈ n.primeFactors := by simp [s]
  have mp : p ∈ n.primeFactors := by simp [s]
  have Q := Nat.prime_of_mem_primeFactors mq
  have P := Nat.prime_of_mem_primeFactors mp
  let i := n.factorization q
  let j := n.factorization p
  have ip : 0 < i := Q.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mq)
  have jp : 0 < j := P.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mp)
  have eq : n=q^i*p^j := two_prod hn qp.ne s
  have pay : (D (q^i))*(D (p^j)) = D n := by
    rw [d_power Q ip,d_power P jp,two_cost hn qp.ne s]
  rw [←pay] at lim
  have hi : ¬4∣D (q^i) := fun dv => lim (Nat.mul_dvd_mul dv (unit_weight P jp))
  have hj : ¬4∣D (p^j) := fun dv => lim (Nat.mul_dvd_mul (unit_weight Q ip) dv)
  have cb := (two_class P jp hj).resolve_left (by have := Q.two_le;omega)
  rcases two_class Q ip hi with ⟨h,e⟩|h
  · left;exact ⟨p,j,cb,jp,by rw [eq,e,pow_one,h]⟩
  · right;exact ⟨q,p,i,j,h,cb,qp,ip,jp,eq⟩

lemma shape_of_two (hn : 0 < n) (lim : ¬8∣D n) (h : n.primeFactors.card=2) : PairShape n := by
  obtain ⟨q,p,ne,s⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne ne with l|l
  · exact sorted_case hn lim l s
  · rw [pair_comm] at s
    exact sorted_case hn lim l s

lemma at_most_one (hm : 0 < m) (hn : 0 < n) (lim : ¬8∣D m)
    (h : m.primeFactors.card < 2) (eq : R m=R n) : m=n := by
  have card := Nat.prod_primeFactors_pow_factorization hm.ne'
  interval_cases t : m.primeFactors.card
  · rw [card_eq_zero.mp t,prod_empty] at card
    have low : R n=1 := by rw [←eq,card];simp [R,S,D]
    by_contra miss
    exact (rstrict (by omega : 1 < n)).ne' low
  obtain ⟨p,s⟩ := Finset.card_eq_one.mp t
  obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [s])
  have ha := pp.factorization_pos_of_dvd hm.ne' dp
  rw [s,prod_singleton] at card
  rw [card,d_power pp ha] at lim
  have h8 : p%8 ≠ 1 := by
    intro b
    have := pp.two_le
    exact lim (dvd_mul_of_dvd_right (by omega : 8∣p-1) _)
  have h2 : p=2 → m.factorization p=1 := by
    intro b
    by_contra ne
    subst p
    exact lim (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ 2*m.factorization 2-1 by omega)) _)
  exact card.trans (prime_power_case pp hn ha h8 h2 (by rw [card] at eq;exact eq))

lemma above_two (P : Prime3Mod4 p) (ha : 0 < a) : 7/2 < R (2*p^a) := by
  have t := P.big
  have core : R 2=(7:ℚ)/2 := by
    rw [R,s_prime Nat.prime_two,d_prime Nat.prime_two];norm_num
  have cop := ((Nat.coprime_primes Nat.prime_two P.prime).mpr (by omega : 2 ≠ p)).pow_right a
  rw [mult cop,core]
  exact lt_mul_of_one_lt_right (by norm_num) (rstrict (one_lt_pow₀ P.prime.one_lt ha.ne'))

lemma below_two (Q : Prime3Mod4 q) (P : Prime3Mod4 p) (qp : q < p) (hb : 0 < b) (ha : 0 < a) :
    R (q^b*p^a) < 7/2 := by
  have bound (k r j : ℕ) (rp : r.Prime) (hj : 0 < j) (hk : 1 < k) (kr : k ≤ r) :
      R (r^j) < ((k:ℚ)/(k-1:ℚ))^2 := by
    apply lt_of_lt_of_le (up_atom rp hj)
    have one : (1:ℚ) < k := by exact_mod_cast hk
    have ge : (k:ℚ) ≤ r := by exact_mod_cast kr
    rw [ceilingR,Nat.cast_sub rp.one_lt.le,Nat.cast_one,←div_pow]
    have rr : (0:ℚ) < r-1 := by linarith
    have kk : (0:ℚ) < k-1 := by linarith
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_iff₀ rr kk).mpr
    linarith
  rw [prod_ratio Q.prime P.prime qp.ne]
  have l := bound 3 q b Q.prime hb (by decide) Q.big
  have u := bound 7 p a P.prime ha (by decide) (by have := Q.apart P qp; have := Q.big;omega)
  have t := mul_lt_mul_of_pos_right l (rpos (pow_pos P.prime.pos a))
  exact (t.trans (mul_lt_mul_of_pos_left u (by norm_num))).trans (by norm_num)

end SunDenominator

/-!
# Injectivity for ratios whose reduced denominator is not divisible by eight

Every equality of this type reduces to one of three cases. A prime power
is already covered by the earlier ratio argument. For two primes, the
even and odd inputs are separated by 7/2. The remaining odd inputs have
two prime factors congruent to 3 modulo 4, with arbitrary exponents.
-/
namespace SunDenominator
open FirstReturn ArithmeticFunction
open Finset hiding val
variable {m n : ℕ}

lemma paired (hm : PairShape m) (hn : PairShape n) (eq : R m=R n) : m=n := by
  rcases hm with ⟨p,a,P,ha,rfl⟩|⟨q,p,i,a,Q,P,qp,hi,ha,rfl⟩
  · rcases hn with ⟨r,b,R',hb,rfl⟩|⟨s,r,j,b,S',R',sr,hj,hb,rfl⟩
    · have pc : Nat.Coprime 2 (p^a) :=
        ((Nat.coprime_primes Nat.prime_two P.prime).mpr (by have := P.big;omega)).pow_right _
      have rc : Nat.Coprime 2 (r^b) :=
        ((Nat.coprime_primes Nat.prime_two R'.prime).mpr (by have := R'.big;omega)).pow_right _
      rw [mult pc,mult rc] at eq
      have small : p%8 ≠ 1 := by have := P.residue;omega
      exact congrArg (2*·) (prime_power_case P.prime (pow_pos R'.prime.pos b) ha small
        (by have := P.big; omega) (mul_left_cancel₀ (rpos (by decide : 0 < 2)).ne' eq))
    · exact ((below_two S' R' sr hj hb).trans (above_two P ha)).ne eq.symm |>.elim
  · rcases hn with ⟨r,b,R',hb,rfl⟩|⟨s,r,j,b,S',R',sr,hj,hb,rfl⟩
    · exact ((below_two Q P qp hi ha).trans (above_two R' hb)).ne eq |>.elim
    · rw [prod_ratio Q.prime P.prime qp.ne,prod_ratio S'.prime R'.prime sr.ne] at eq
      exact odd_pairs Q P S' R' hi ha hj hb qp sr eq

theorem denom (hm : 0 < m) (hn : 0 < n) (guard : ¬ 8∣(R m).den)
    (eq : R m=R n) : m=n := by
  have gm := den_guard hm guard
  have gn := den_guard hn (by rwa [←eq])
  rcases lt_or_eq_of_le (low_count hm gm) with l|left
  · exact at_most_one hm hn gm l eq
  rcases lt_or_eq_of_le (low_count hn gn) with l|right
  · exact (at_most_one hn hm gn l eq.symm).symm
  exact paired (shape_of_two hm gm left) (shape_of_two hn gn right) eq

/-- Sun's second question on a complete class of rational outputs. -/
theorem ratio_separated : ∀ m n : ℕ, 0 < m → 0 < n →
    ¬ 8 ∣ ((sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ)).den →
    (sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ) =
    (sigma 1 (n^2):ℚ)/(Nat.totient (n^2):ℚ) → m=n :=
  fun _ _ hm hn guard eq => denom hm hn guard eq

end SunDenominator

/-! The reciprocal three-term obstruction uses the Vieta descent of
@Qianfanshuihe, adapted from the product problem. -/
namespace SunBlocks
theorem jump {x y k : ℕ} (hx : 0 < x) (lt : x < y)
    (h : x^2+x+y^2+y+1=k*x*y) : k=5 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    have hd : y ∣ x^2+x+1 := by
      apply (Nat.dvd_add_iff_right (dvd_add (dvd_pow_self y (by decide : 2 ≠ 0)) (dvd_refl y))).mpr
      rw [show y^2+y+(x^2+x+1)=k*x*y by rw [←h];ring]
      exact Nat.dvd_mul_left _ _
    by_cases h1 : x = 1
    · subst x
      norm_num at hd h
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      have hy3 : y=3 := by
        have hn : y ≠ 2 := by intro he;subst y;norm_num at hd
        omega
      subst y
      norm_num at h
      omega
    obtain ⟨z,hz⟩ := hd
    have hzpos : 0 < z := by
      by_contra! hz0
      rw [show z=0 by omega,mul_zero] at hz
      omega
    have hzlt : z < x := by
      by_contra! hn
      have hne : z ≠ x := by
        rintro rfl
        have a : z ∣ z^2+z+1 := hz.symm ▸ Nat.dvd_mul_left z y
        have b := (Nat.dvd_add_iff_right (dvd_add (dvd_pow_self z (by decide : 2 ≠ 0))
          (dvd_refl z))).mpr a
        exact h1 (Nat.eq_one_of_dvd_one b)
      have m := Nat.mul_le_mul (show x+1 ≤ y by omega) (show x+1 ≤ z by omega)
      nlinarith
    have hs : y+1+z=k*x := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < y by omega)
      nlinarith only [h,hz]
    apply ih x lt hzpos hzlt
    calc
      z^2+z+x^2+x+1 = z*(y+1+z) := by nlinarith only [hz]
      _ = k*z*x := by rw [hs];ring

theorem reciprocal {p b : ℕ} (pp : p.Prime) (bp : b.Prime)
    (h : b < p) (hb : p ∣ b^2+b+1) (hp : b ∣ p^2+p+1) :
    b^2+b+p^2+p+1=5*b*p := by
  have co : b.Coprime p := Nat.coprime_primes bp pp |>.mpr h.ne
  have hd : b*p ∣ b^2+b+p^2+p+1 := by
    apply co.mul_dvd_of_dvd_of_dvd
    · rw [show b^2+b+p^2+p+1 = b*(b+1)+(p^2+p+1) by ring]
      exact dvd_add (Nat.dvd_mul_right _ _) hp
    · rw [show b^2+b+p^2+p+1 = (b^2+b+1)+(p+1)*p by ring]
      exact dvd_add hb (Nat.dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm (b*p),← mul_assoc] at hk
  rwa [jump bp.pos h hk] at hk

end SunBlocks

/-! Earlier two-prime bound from the Number Rosette proof for a prime power.
The definitions of R, shape and the basic comparison lemmas are in LowDenominator. -/
namespace FirstReturn
noncomputable section

lemma shape_floor {p a v : ℕ} (pp : p.Prime) (ha : 0 < a) (hv : v ≤ p^3) :
    v*(1-shape p a) ≤ (1:ℚ) := by
  have ht : (0:ℚ) < 1-shape p a :=
    pos_of_mul_pos_right (show (0:ℚ)< (p:ℚ)^(2*a+1)*(1-shape p a) by
      rw [shape_id pp ha];norm_num) (by positivity)
  have u := hv.trans (Nat.pow_le_pow_right pp.pos (show 3 ≤ 2*a+1 by omega))
  have hu : (v:ℚ) ≤ (p:ℚ)^(2*a+1) := by exact_mod_cast u
  exact (mul_le_mul_of_nonneg_right hu ht.le).trans_eq (shape_id pp ha)

lemma shape_range {p a : ℕ} (pp : p.Prime) (ha : 0 < a) :
    0 < shape p a ∧ shape p a < 1 := by
  have hp := pp.pos
  have h1 := Nat.sub_pos_of_lt pp.one_lt
  have v := rpos (pow_pos hp a)
  refine ⟨by unfold shape;positivity,sub_pos.mp ?_⟩
  exact pos_of_mul_pos_right (show (0:ℚ)< (p:ℚ)^(2*a+1)*(1-shape p a) by
      rw [shape_id pp ha];norm_num) (by positivity)

lemma unwrap {x y z w : ℚ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (ht : z*x^2 < y^2) (b : ℚ) (hb : 0 < b) (hw' : w*(1-z) ≤ b) :
    w*x < w*y+b*x := by
  rcases lt_or_ge x y with lt|ge
  · exact (mul_lt_mul_of_pos_left lt hw).trans (lt_add_of_pos_right _ (mul_pos hb hx))
  have cy : z*x < y := by
    apply lt_of_mul_lt_mul_right _ hx.le
    rw [mul_assoc,←pow_two]
    exact ht.trans_le (by rw [pow_two];exact mul_le_mul_of_nonneg_left ge hy.le)
  linarith only [mul_lt_mul_of_pos_left cy hw,mul_le_mul_of_nonneg_right hw' hx.le]

theorem pair_window {p q r a i j : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (ha : 0 < a) (hi : 0 < i) (hj : 0 < j) (qr : q < r)
    (eq : R (p^a) = R (q^i)*R (r^j)) :
    let A := p*(q-1)*(r-1)
    let C := (p-1)*q*r
    p^3*A < p^3*C+A ∧ q^3*C < q^3*A+2*C ∧
      p^(2*a+1)*A < p^(2*a+1)*C+A := by
  let A := p*(q-1)*(r-1)
  let C := (p-1)*q*r
  have hP := pp.pos
  have hQ := qp.pos
  have hR := rp.pos
  have p1 := Nat.sub_pos_of_lt pp.one_lt
  have q1 := Nat.sub_pos_of_lt qp.one_lt
  have r1 := Nat.sub_pos_of_lt rp.one_lt
  have hA : 0 < (A:ℚ) := by unfold A; positivity
  have hC : 0 < (C:ℚ) := by unfold C; positivity
  have id : shape p a * (A:ℚ)^2 = (shape q i*shape r j)*(C:ℚ)^2 := by
    simp only [shape,A,C,Nat.cast_mul,eq]
    field_simp
  obtain ⟨pq,lq⟩ := shape_range qp hi
  obtain ⟨pr,lr⟩ := shape_range rp hj
  have top : shape p a * (A:ℚ)^2 < (C:ℚ)^2 := by
    rw [id]
    exact mul_lt_of_lt_one_left (by positivity) ((mul_lt_of_lt_one_right pq lr).trans lq)
  have low : shape q i * shape r j * (C:ℚ)^2 < (A:ℚ)^2 := by
    rw [←id]; exact mul_lt_of_lt_one_left (by positivity) (shape_range pp ha).2
  have u : (q:ℚ)^3*(1-shape q i*shape r j) ≤ 2 := by
    have t := mul_nonneg (sub_nonneg.mpr lq.le) (sub_nonneg.mpr lr.le)
    have a1 : (q:ℚ)^3*(1-shape q i) ≤ 1 := by
      simpa using shape_floor qp hi (le_refl (q^3))
    have a2 : (q:ℚ)^3*(1-shape r j) ≤ 1 := by
      simpa using shape_floor rp hj (Nat.pow_le_pow_left qr.le 3)
    linarith only [a1,a2,mul_nonneg (show (0:ℚ) ≤ (q:ℚ)^3 by positivity) t]
  have u1 : (p:ℚ)^3*(1-shape p a) ≤ 1 := by simpa using shape_floor pp ha (le_refl (p^3))
  have t1 := unwrap hA hC (w:=(p:ℚ)^3) (by positivity) top 1 (by norm_num) u1
  have t2 := unwrap hC hA (w:=(q:ℚ)^3) (by positivity) low 2 (by norm_num) u
  have t3 := unwrap hA hC (w:=(p:ℚ)^(2*a+1)) (by positivity) top 1 (by norm_num) (shape_id pp ha).le
  rw [one_mul] at t1 t3
  exact ⟨by exact_mod_cast t1,by exact_mod_cast t2,by exact_mod_cast t3⟩

end
end FirstReturn

/-!
# The integer forced by the simultaneous estimates
The upper estimate forces q ≤ 2p. When r−1 = pk, the same estimate forces
k(q−p) < q. The lower estimate then leaves an interval of just two integers.
-/
namespace FirstReturn
variable {p q r k : ℕ}

theorem sharpen (hp : 1 < p) (pq : p < q) (qr : q < r)
    (h : p^3*(p*(q-1)*(r-1)) < p^3*((p-1)*q*r)+p*(q-1)*(r-1)) :
    (p+1)*(q-1)*(r-1) < p^2*(q+r-1) := by
  by_contra! bad
  have q1 : 1 ≤ q := by omega
  have r1 : 1 ≤ r := by omega
  have j : 1 ≤ q+r := by omega
  have t := Nat.mul_le_mul_left (p*(p-1)) bad
  zify [hp.le,q1,r1,j] at h t
  linarith only [h,t]

theorem half_bound (_hp : 1 < p) (qr : q < r)
    (h : (p+1)*(q-1)*(r-1) < p^2*(q+r-1)) : q ≤ 2*p := by
  by_contra! bad
  let y := q-1
  let z := r-1
  have h1 : 2*p ≤ y := by unfold y; omega
  have h2 : 2*p ≤ z := by unfold z; omega
  have a := Nat.mul_le_mul_left (p*z) h1
  have b := Nat.mul_le_mul_left (p*y) h2
  have c := Nat.mul_le_mul h1 h2
  rw [show q+r-1=y+z+1 by unfold y z;omega] at h
  change (p+1)*y*z < p^2*(y+z+1) at h
  linarith only [h,a,b,c,Nat.zero_le (p^2)]

theorem below (hp : 1 < p) (pq : p < q) (hk : r-1=p*k)
    (h : (p+1)*(q-1)*(r-1) < p^2*(q+r-1)) (qr : q < r) :
    k*(q-p) < q := by
  have hr : r=p*k+1 := by omega
  rw [hk, show q+r-1=q+p*k by omega] at h
  have hs : (p+1)*(q-1)*k < p*(q+p*k) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    linarith only [h]
  by_contra! bad
  have t := Nat.mul_le_mul_left p bad
  have v := Nat.mul_le_mul_left k (show 1 ≤ q-p by omega)
  zify [show 1 ≤ q by omega,pq.le] at t v hs
  linarith only [hs,t,v]

theorem above (hp : 1 < p) (pq : p+2 ≤ q) (hq : q ≤ 2*p)
    (hk : r-1=p*k) (qr : q < r)
    (h : q^3*((p-1)*q*r) < q^3*(p*(q-1)*(r-1))+2*((p-1)*q*r)) :
    q ≤ k*(q-p)+2 := by
  by_contra! bad
  have hh := Nat.mul_le_mul_left k (show 2 ≤ q-p by omega)
  have hr : 2*r < q*q := by
    have ht := Nat.mul_le_mul_left p (show 2*k+3 ≤ q by omega)
    have hw := Nat.mul_le_mul_right q (show p ≤ q by omega)
    rw [show r=p*k+1 by omega]; linarith only [ht,hw,hp]
  have g : p*(q-1)*(r-1)+p ≤ (p-1)*q*r := by
    have a := Nat.mul_le_mul_left p (show k*(q-p)+3 ≤ q by omega)
    rw [show r=p*k+1 by omega,Nat.add_sub_cancel]
    zify [show 1 ≤ q by omega, hp.le,show p ≤ q by omega] at a ⊢
    linarith only [a,show (q:ℤ) ≤ 2*p by exact_mod_cast hq]
  have e := Nat.mul_le_mul_left (q^3) g
  have u := Nat.mul_le_mul (show p-1 ≤ p by omega) hr.le
  have v := Nat.mul_le_mul_left q u
  linarith only [e,v,h]

theorem exact_gap (hp : 1 < p) (pq : p+2 ≤ q) (hq : q ≤ 2*p)
    (hk : r-1=p*k) (qr : q < r) (o : Odd p) (o' : Odd q)
    (top : (p+1)*(q-1)*(r-1) < p^2*(q+r-1))
    (low : q^3*((p-1)*q*r) < q^3*(p*(q-1)*(r-1))+2*((p-1)*q*r)) :
    q-1=k*(q-p) := by
  have h1 := below hp (by omega) hk top qr
  have h2 := above hp pq hq hk qr low
  have h3 : Even (k*(q-p)) := (Nat.Odd.sub_odd o' o).mul_left k
  have := Nat.even_iff.mp h3
  have := Nat.odd_iff.mp o'
  omega

end FirstReturn

namespace FirstReturn
open Finset ArithmeticFunction

lemma at_two {p q r a i j : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (ha : 0 < a) (hi : 0 < i) (hj : 0 < j) (qr : q < r)
    (lt : p < q) (he : R (p^a)=R (q^i)*R (r^j)) (h : p=2) (ha' : 2 ≤ a) : False := by
  subst p
  have w := pair_window pp qp rp ha hi hj qr he
  have top := sharpen pp.one_lt lt qr w.1
  have b := half_bound pp.one_lt qr top
  have oq := qp.eq_two_or_odd
  have or' := rp.eq_two_or_odd
  have q3 : q=3 := by omega
  subst q
  norm_num at top
  have r5 : r=5 := by omega
  subst r
  have big : 32 ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 2*a+1)
  have h' := w.2.2
  norm_num at h'
  omega

lemma odd_contradiction {p a n q r k : ℕ} (pp : p.Prime) (op : Odd p)
    (hn : 0 < n) (ha : 0 < a) (_qp : q.Prime) (rp : r.Prime) (qr : q < r)
    (pq : p < q) (h : n.primeFactors={q,r}) (he : R (p^a)=R n)
    (eq : q-1=k*(q-p)) (hk : r-1=p*k) : False := by
  have h2 := pp.two_le
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have opp := Nat.odd_iff.mp op
  have ev : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (show 2 ∣ p*k by omega)).resolve_left (by omega)
  have kp : 0 < k := by by_contra! hz; rw [show k=0 by omega,mul_zero] at hk; omega
  have ko : ¬2 ∣ k-1 := by omega
  have sign : (k-1)*(q-1)=(p-1)*k := by
    have t : (k-1)*(q-1)+(q-1)=k*(q-1) := by
      rw [←Nat.succ_mul,show (k-1).succ=k by omega]
    zify [show 1 ≤ p by omega,show 1 ≤ q by omega,show 1 ≤ k by omega,pq.le] at eq t ⊢
    linarith only [eq,t]
  have hs : ∀ t ∈ n.primeFactors, 2 < t := by
    intro t ht
    rw [h,mem_insert,mem_singleton] at ht; omega
  have hd : (p-1)*2 ∣ (k-1)*D n := by
    rw [two_cost hn qr.ne h]
    have hh : (p-1)*2 ∣ ((k-1)*(q-1))*(r-1) :=
      Nat.mul_dvd_mul (by rw [sign]; exact dvd_mul_right _ _) (by omega)
    exact hh.trans ⟨q^(2*n.factorization q-1)*r^(2*n.factorization r-1), by ring⟩
  have dv := dvd_mul_of_dvd_left hd (S (p^a))
  rw [mul_assoc (k-1),mul_comm (D n),cross_pow pp hn he,d_power pp ha] at dv
  have tt : (p-1)*2 ∣ (p-1)*((k-1)*S n*p^(2*a-1)) := by
    exact dv.trans (dvd_of_eq (by ring))
  have pay := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p-1) tt
  rcases Nat.prime_two.dvd_mul.mp pay with x|y
  · exact odd_sum hn hs ((Nat.prime_two.dvd_mul.mp x).resolve_left ko)
  · exact op.not_two_dvd_nat (Nat.prime_two.dvd_of_dvd_pow y)

theorem odd_pair {p a n q r : ℕ} (pp : p.Prime) (op : Odd p) (hn : 0 < n)
    (ha : 0 < a) (qp : q.Prime) (rp : r.Prime) (qr : q < r)
    (pq : p < q) (h : n.primeFactors={q,r}) (he : R (p^a)=R n)
    (top : (p+1)*(q-1)*(r-1) < p^2*(q+r-1))
    (low : q^3*((p-1)*q*r) < q^3*(p*(q-1)*(r-1))+2*((p-1)*q*r)) : False := by
  have h2 := pp.two_le
  have oq := qp.odd_of_ne_two (by omega)
  have o1 := Nat.odd_iff.mp op
  have o2 := Nat.odd_iff.mp oq
  have upper := half_bound pp.one_lt qr top
  have pd : p ∣ D n := by
    have t : p ∣ S (p^a)*D n := by
      rw [cross_pow pp hn he,d_power pp ha]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    exact (pp.dvd_mul.mp t).resolve_left (no_self pp)
  have nq : ¬ p ∣ q-1 := by
    rintro ⟨t,ht⟩
    by_cases h₂ : 2 ≤ t
    · have := Nat.mul_le_mul_left p h₂; omega
    interval_cases t <;> simp at ht <;> omega
  have notpow (v : ℕ) (vp : v.Prime) (pv : p < v) (d : ℕ) : ¬p ∣ v^d := by
    intro H
    exact pv.ne ((Nat.prime_dvd_prime_iff_eq pp vp).mp (pp.dvd_of_dvd_pow H))
  rw [two_cost hn qr.ne h] at pd
  have dv := (pp.dvd_mul.mp pd).resolve_left fun t =>
    nq ((pp.dvd_mul.mp t).resolve_left (notpow _ qp pq _))
  obtain ⟨k,hk⟩ := (pp.dvd_mul.mp dv).resolve_left (notpow _ rp (pq.trans qr) _)
  have exactK := exact_gap pp.one_lt (by omega) upper hk qr op oq top low
  exact odd_contradiction pp op hn ha qp rp qr pq h he exactK hk

end FirstReturn

namespace FirstReturn
open Finset ArithmeticFunction

/-- With a shared power of 2, no other prime on the right can be small
enough to fit inside its geometric block. -/
lemma shared_two {n a b r : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (rp : r.Prime) (gt : 2 < r) (hr : r ∣ n) (he : R (2^a)=R (2^b*n)) :
    S (2^b) < r ∨ ¬ (2^b).Coprime n := by
  by_cases hc : (2^b).Coprime n
  · left
    by_contra! hle
    have z := (shape_range Nat.prime_two ha).2
    have lt : R (2^a) < 4 := by
      norm_num [shape] at z
      linarith
    have rs : R r ≤ R n := by
      rcases eq_or_ne n r with e|ne
      · rw [e]
      exact (smaller rp hn hr ne).le
    rw [he,mult hc] at lt
    have hsmall := (mul_le_mul_of_nonneg_left rs (rpos (pow_pos (by decide : 0 < 2) b)).le).trans_lt lt
    have side : S (2^b)*S r < 4*(D (2^b)*D r) := by
      have d1 := dpos (pow_pos (by decide : 0 < 2) b)
      have d2 := dpos rp.pos
      rw [R,R,div_mul_div_comm,div_lt_iff₀ (by positivity)] at hsmall
      exact_mod_cast hsmall
    have pow : 4*D (2^b)=S (2^b)+1 := by
      have t := sum_identity (a:=b) Nat.prime_two
      norm_num at t
      rw [d_power Nat.prime_two hb,t,show 2*b+1=2+(2*b-1) by omega,pow_add]
      simp
    rw [←mul_assoc,pow,s_prime rp,d_prime rp] at side
    zify [show 1 ≤ r by omega] at side
    zify at hle
    nlinarith only [side,mul_le_mul_of_nonneg_right hle (show (0:ℤ) ≤ r by positivity),
      show (0:ℤ) ≤ S (2^b) by positivity,show (0:ℤ) ≤ r by positivity]
  · exact .inr hc

theorem two_support {p n a q r : ℕ} (pp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (qr : q < r) (h : n.primeFactors={q,r}) (he : R (p^a)=R n) : False := by
  have mq : q ∈ n.primeFactors := by simp [h]
  have mr : r ∈ n.primeFactors := by simp [h]
  have qp := Nat.prime_of_mem_primeFactors mq
  have rp := Nat.prime_of_mem_primeFactors mr
  have hi := qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mq)
  have hj := rp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mr)
  have head := support_le pp hn ha he q mq
  have ne := two_prod hn qr.ne h
  have heq := he.trans ((congrArg R ne).trans (prod_ratio qp rp qr.ne))
  have ht := pp.two_le
  rcases lt_or_eq_of_le head with pq|pq
  · rcases pp.eq_two_or_odd' with p2|po
    · by_cases a1 : a=1
      · have e := prime_power_case pp hn ha (by omega) (fun _ => a1) he
        rw [←e,Nat.primeFactors_pow _ ha.ne',pp.primeFactors,mem_singleton] at mq
        omega
      exact at_two pp qp rp ha hi hj qr pq heq p2 (by omega)
    obtain ⟨up,low,-⟩ := pair_window pp qp rp ha hi hj qr heq
    exact odd_pair pp po hn ha qp rp qr pq h he (sharpen pp.one_lt pq qr up) low
  subst q
  rcases pp.eq_two_or_odd' with p2|po
  · subst p
    have hr := side_hit pp hn ha he mr qr
    have co := ((Nat.coprime_primes pp rp).mpr qr.ne).pow_left (n.factorization 2)
      |>.pow_right (n.factorization r)
    have hh := shared_two (pow_pos rp.pos _) ha hi rp qr (dvd_pow_self _ hj.ne')
      (he.trans (congrArg R ne))
    change r ∣ sigma 1 (n^2) at hr
    conv_rhs at hr => rw [ne,mul_pow,isMultiplicative_sigma.map_mul_of_coprime (co.pow 2 2)]
    have hd : r ∣ S (2^n.factorization 2) :=
      (rp.dvd_mul.mp hr).resolve_right (no_self rp)
    have pos := sigma_pos 1 _ (pow_ne_zero 2 (pow_ne_zero (n.factorization 2) (by decide : (2:ℕ) ≠ 0)))
    exact (hh.resolve_right (not_not.mpr co)).not_ge (Nat.le_of_dvd pos hd)
  · apply no_shared_pair pp hn ha he _ h qr.ne
    have := Nat.odd_iff.mp po
    intro t mt
    rw [h,mem_insert,mem_singleton] at mt
    omega

/-- The case of at most two distinct primes on the opposite input.
Neither the exponents nor any of the prime bases have an upper bound. -/
theorem ratio_two {p n a : ℕ} (pp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (small : n.primeFactors.card ≤ 2) (he : R (p^a)=R n) : p^a=n := by
  have hw := support_le pp hn ha he
  have card := Nat.prod_primeFactors_pow_factorization hn.ne'
  interval_cases h : n.primeFactors.card
  · rw [card_eq_zero.mp h,prod_empty] at card
    have nr : R n=1 := by simp [card,R,S,D]
    have := rstrict (one_lt_pow₀ pp.one_lt ha.ne')
    rw [he,nr] at this
    exact (lt_irrefl _ this).elim
  · obtain ⟨q,hq⟩ := card_eq_one.mp h
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp (show q ∈ n.primeFactors by simp [hq])
    have ha' := qp.factorization_pos_of_dvd hn.ne' qd
    rw [hq,prod_singleton] at card
    rw [card] at he
    have hh := hw q (by simp [hq])
    rcases lt_or_eq_of_le hh with hlt|eq
    · apply False.elim
      apply (compare hlt pp qp ha').not_ge
      rw [←he]
      exact (grow pp ha).1
    · subst q
      rcases lt_trichotomy a (n.factorization p) with h₁|h₁|h₁
      · exact ((power_step pp ha h₁).ne he).elim
      · rw [h₁];exact card.symm
      · exact ((power_step pp ha' h₁).ne he.symm).elim
  · obtain ⟨q,r,ne,hr⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (two_support pp ha hn lt hr he).elim
    · rw [pair_comm] at hr
      exact (two_support pp ha hn gt hr he).elim

end FirstReturn

/-!
# Removing the denominator restriction for products of two different primes

In the squarefree case each return uses a block of length exactly three.
Reciprocal returns can therefore be treated by the Vieta equation even
when the two primes are 1 modulo 4.
-/
namespace SunPairs
open FirstReturn SunTowers SunDenominator
variable {q s r p l k X Y Z : ℕ}

lemma third (P : p.Prime) (Q : q.Prime) (lt : q < p) (d : p∣S q) : 3 ∣ p-1 := by
  have : Fact p.Prime := ⟨P⟩
  have zero : (q:ZMod p)^2+q+1=0 := by
    rw [s_prime Q] at d
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr d
    push_cast at h
    exact h
  have e : (q:ZMod p)^3=1 := by linear_combination ((q:ZMod p)-1)*zero
  have nd : (q:ZMod p) ≠ 0 := by intro v;rw [v] at e;norm_num at e
  have no : orderOf (q:ZMod p) ≠ 1 := by
    intro h
    have u := orderOf_eq_one_iff.mp h
    rw [←Nat.cast_one (R:=ZMod p)] at u
    have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mp u
    have := (Nat.modEq_iff_dvd' Q.one_lt.le).mp h'.symm
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt Q.one_lt) (by omega : q-1 < p) this
  have t := (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one e)).resolve_left no
  exact t ▸ ZMod.orderOf_dvd_card_sub_one nd

lemma twice_dvd (P : p.Prime) (R' : r.Prime) (hr : 3 ≤ r) (hp : r < p) (d : r ∣ p-1) :
    ∃ l, 2 ≤ l ∧ p=l*r+1 := by
  obtain ⟨l,eq⟩ := d
  have rp := Nat.odd_iff.mp (R'.odd_of_ne_two (by omega))
  have pp := Nat.odd_iff.mp (P.odd_of_ne_two (by omega))
  have h : 2 ≤ l := by
    by_contra! bad
    interval_cases l <;> simp at eq <;> omega
  exact ⟨l,h,by rw [mul_comm]; omega⟩

lemma singleton_chain (Q : q.Prime) (P : p.Prime) (R' : r.Prime)
    (big : 3 ≤ q) (qr : q < r) (rp : r < p) (d : p∣S q) (h : q∣r-1) : ¬r∣p-1 := by
  intro pay
  obtain ⟨l,hl,pe⟩ := twice_dvd P R' (by omega) rp pay
  obtain ⟨k,hk,re⟩ := twice_dvd R' Q big qr h
  obtain ⟨t,et⟩ := d
  have ht : 1 ≤ t := Nat.pos_of_mul_pos_left (et ▸ S_pos Q.pos : 0 < p*t)
  rw [s_prime Q] at et
  have eq := et.symm
  have r2 : 2*q+1 ≤ r := by nlinarith only [re,Nat.mul_le_mul_right q hk]
  have cap : t*(l+1) < q+1 := by
    have hle := Nat.mul_le_mul_right (r*t) (show 2*(l+1) ≤ 3*l by omega)
    have hi := Nat.mul_le_mul_right (q+1) r2
    rw [pe] at eq
    apply Nat.lt_of_mul_lt_mul_right (a:=2*r)
    nlinarith only [hi,hle,big,eq,sq_nonneg ((q:ℤ)-2),show 0 ≤ t by omega]
  have id : t*(l+1)+q*(t*l*k) = q*(q+1)+1 := by
    rw [pe,re] at eq
    linarith only [eq]
  have more : 1 < t*(l+1) := by nlinarith
  have rem : q ∣ t*(l+1)-1 := by
    have f := Nat.dvd_sub (Nat.dvd_mul_right q (q+1)) (Nat.dvd_mul_right q (t*l*k))
    rwa [show q*(q+1)-q*(t*l*k) = t*(l+1)-1 by omega] at f
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < t*(l+1)-1) (by omega) rem

set_option maxHeartbeats 1200000 in
lemma final_window (Q : q.Prime) (S' : s.Prime) (R' : r.Prime) (P : p.Prime)
    (qs : q < s) (sr : s < r) (rp : r < p) (eq : R q*R p=R s*R r)
    (pr : p=l*s+1) (rr : r=k*q+1) (_lp : 0 < l) (kk : 3*k < q) (ls : l < q) :
    q*p*(s-1)*(r-1) < s*r*(q-1)*(p-1)+l*s*(s-q) ∧
    s*r*(q-1)*(p-1) < q*p*(s-1)*(r-1)+q*s := by
  let A := q*p*(s-1)*(r-1)
  let B := s*r*(q-1)*(p-1)
  have q1 : 1 < q := Q.one_lt
  have r1 := R'.one_lt
  have s1 := S'.one_lt
  have p1 := P.one_lt
  have pay (w : ℕ) (h : w.Prime) :
      R w * (↑(w-1):ℚ)^2 = f w*(w:ℚ)^2 := by
    have h1 : 0 < w-1 := Nat.sub_pos_of_lt h.one_lt
    have h2 := h.pos
    have t := r_ceiling (a:=1) h (by decide)
    rw [pow_one] at t
    rw [t,ceilingR,f]
    field_simp
  have q0 := Nat.sub_pos_of_lt q1
  have s0 := Nat.sub_pos_of_lt s1
  have r0 := Nat.sub_pos_of_lt r1
  have p0 := Nat.sub_pos_of_lt p1
  have a_pos : 0 < (A:ℚ) := by unfold A;positivity
  have b_pos : 0 < (B:ℚ) := by unfold B;positivity
  have id : f q*f p*(A:ℚ)^2=f s*f r*(B:ℚ)^2 := by
    simp only [A,B,Nat.cast_mul,mul_pow]
    calc
      _ = (f q*(q:ℚ)^2)*(f p*(p:ℚ)^2)*(↑(s-1):ℚ)^2*(↑(r-1):ℚ)^2 := by ring
      _ = (f s*(s:ℚ)^2)*(f r*(r:ℚ)^2)*(↑(q-1):ℚ)^2*(↑(p-1):ℚ)^2 := by
        rw [←pay q Q,←pay p P,←pay s S',←pay r R']
        linear_combination (↑(q-1):ℚ)^2*(↑(p-1):ℚ)^2*(↑(s-1):ℚ)^2*(↑(r-1):ℚ)^2 * eq
      _ = _ := by ring
  obtain ⟨up,low⟩ := refined (p:=(p:ℚ)) (q:=(q:ℚ)) (s:=(s:ℚ)) (r:=(r:ℚ)) a_pos b_pos (by exact_mod_cast q1) (by exact_mod_cast qs)
    (by exact_mod_cast sr) (by exact_mod_cast rp) (by exact_mod_cast (show q+1 ≤ s by omega)) id
  have a : 3*A ≤ l*s^2*q^3 := by
    have c : p*(s-1) ≤ l*s^2 := by
      rw [pr]
      zify [s1.le]
      nlinarith
    have d := Nat.mul_le_mul (show 3*k ≤ q by omega) c
    unfold A
    rw [show r-1=k*q by omega]
    linarith only [Nat.mul_le_mul_right (q*q) d]
  have b : B ≤ r^3*(q*s) := by
    have c := Nat.mul_le_mul (show q-1 ≤ q by omega) (show l ≤ r by omega)
    have d := Nat.mul_le_mul c (show s ≤ r by omega)
    unfold B
    rw [show p-1=l*s by omega]
    linarith only [Nat.mul_le_mul_right (s*r) d]
  change A < B+l*s*(s-q) ∧ B < A+q*s
  have aq : 3*(A:ℚ) ≤ (l:ℚ)*s^2*q^3 := by exact_mod_cast a
  have bq : (B:ℚ) ≤ (r:ℚ)^3*(q*s) := by exact_mod_cast b
  constructor
  · have price : (A:ℚ) < B+(l:ℚ)*s*(s-q) := by
      apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ q^3*s by positivity)
      linarith only [up,mul_le_mul_of_nonneg_right aq
        (sub_nonneg.mpr (show (q:ℚ) ≤ s by exact_mod_cast qs.le))]
    rw [←Nat.cast_sub qs.le] at price
    exact_mod_cast price
  · have price : (B:ℚ) < A+(q:ℚ)*s := by
      apply lt_of_mul_lt_mul_right _ (show (0:ℚ) < (r:ℚ)^3 by positivity).le
      linarith only [low,bq]
    exact_mod_cast price

lemma final_ban (Q : q.Prime) (S' : s.Prime) (R' : r.Prime) (P : p.Prime)
    (qs : q < s) (sr : s < r) (rp : r < p) (eq : R q*R p=R s*R r)
    (qq : 5 ≤ q) (pr : s ∣ p-1) (rr : q ∣ r-1) (pq : p ∣ S q) (rs : r ∣ S s) : False := by
  obtain ⟨t,id'⟩ := (show p ∣ S q from pq)
  have ht : 3 ≤ t := by
    have ht' := (s_odd Q.pos).of_dvd_nat (show t ∣ S q by rw [id'];exact dvd_mul_left _ _)
    have ot := Nat.odd_iff.mp ht'
    by_contra! lo
    rw [s_prime Q,show t=1 by omega,mul_one] at id'
    rw [←id',show q^2+q+1-1=q*(q+1) by rw [Nat.add_sub_cancel];ring] at pr
    rcases S'.dvd_mul.mp pr with h|h
    · exact Nat.not_dvd_of_pos_of_lt Q.pos qs h
    have := Nat.le_of_dvd (by omega : 0 < q+1) h
    have := Nat.odd_iff.mp (S'.odd_of_ne_two (by omega))
    have := Nat.odd_iff.mp (Q.odd_of_ne_two (by omega))
    omega
  have id : p*t=q^2+q+1 := id'.symm.trans (s_prime Q)
  have pt : 3*p ≤ q^2+q+1 := by rw [←id,mul_comm];exact Nat.mul_le_mul_left _ ht
  obtain ⟨l,el⟩ := pr
  obtain ⟨k,ek⟩ := rr
  have pe : p=l*s+1 := by rw [mul_comm];omega
  have re : r=k*q+1 := by rw [mul_comm];omega
  have l0 : 0 < l := Nat.pos_of_mul_pos_left (show 0 < s*l by omega)
  have k0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < q*k by omega)
  have div (x y : ℕ) (Y : y.Prime) (yh : 5 ≤ y) (xy : y*x=r-1 ∨ y*x=p-1) :
      6∣x := by
    have dx : 3 ∣ y*x := by
      rcases xy with e|e
      · rw [e];exact third R' S' sr rs
      rw [e]; exact third P Q (by omega) pq
    have miss : ¬3∣y := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Y).mp d;omega
    have d3 := (Nat.prime_three.dvd_mul.mp dx).resolve_left miss
    have d2 : 2 ∣ x := by
      apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ y*x by
        have := Nat.odd_iff.mp (R'.odd_of_ne_two (by omega));have := Nat.odd_iff.mp (P.odd_of_ne_two (by omega));omega)).resolve_left (Y.odd_of_ne_two (by omega)).not_two_dvd_nat
    omega
  have dk := div k q Q qq (.inl ek.symm)
  have dl := div l s S' (by omega) (.inr el.symm)
  have kk : 3*k < q := by
    by_contra! h
    have nh : 3*k ≠ q := fun e =>
      (Nat.prime_three.ne_one (by
        have t := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Q).mp ⟨k,e.symm⟩;omega))
    nlinarith [Nat.mul_le_mul_right q (show q+1 ≤ 3*k by omega)]
  have ls : l < q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right s h]
  obtain ⟨hi,lo⟩ := final_window Q S' R' P qs sr rp eq pe re l0 kk ls
  exact integer_end qq qs pe re id (by omega) (by omega) l0 (by omega) (Q.odd_of_ne_two (by omega)) kk ls dk dl hi lo

end SunPairs

namespace SunPairs
open FirstReturn SunTowers
variable {q s r p x y : ℕ}

lemma sixth (X : x.Prime) (Y : y.Prime) (hx : 5 ≤ x) (lt : x < y)
    (d3 : 3∣y-1) (d : x∣y-1) : 6*x+1 ≤ y := by
  obtain ⟨k,hk,yk⟩ := twice_dvd Y X (by omega) lt d
  have yb := Nat.odd_iff.mp (Y.odd_of_ne_two (by omega))
  have d2 : 2∣k := (Nat.prime_two.dvd_mul.mp (show 2∣k*x by omega)).resolve_right
    (X.odd_of_ne_two (by omega)).not_two_dvd_nat
  have d3' : 3∣k := (Nat.prime_three.dvd_mul.mp (show 3∣k*x by omega)).resolve_right
    (fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three X).mp h;omega)
  have := Nat.mul_le_mul_right x (show 6 ≤ k by omega)
  omega

lemma reciprocal_window (Q : q.Prime) (P : p.Prime) (big : 3 ≤ q) (qp : q < p) (h : p∣S q) (h' : q∣S p) :
    q^2+q+p^2+p+1=5*q*p ∧ 4*q < p ∧ 5*p < 24*q := by
  rw [s_prime Q] at h
  rw [s_prime P] at h'
  have eq := SunBlocks.reciprocal P Q qp h h'
  refine ⟨eq,?_,?_⟩
  · by_contra! bad
    zify at eq qp bad big
    have m := mul_nonneg (sub_nonneg.mpr qp.le) (sub_nonneg.mpr bad)
    nlinarith
  · by_contra! bad
    have hh : q ≤ 5*p := by omega
    zify at eq hh bad
    have m := mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr hh)
    nlinarith only [m,eq,show 0 < (p:ℤ) by exact_mod_cast P.pos,
      show 0 < (q:ℤ) by exact_mod_cast Q.pos,sq_nonneg (q:ℤ)]

lemma outer_mutual (Q : q.Prime) (P : p.Prime) (U : s.Prime) (V : r.Prime)
    (big : 3 ≤ q) (qs : q+2 ≤ s) (sr : s < r) (rp : r < p)
    (h : p∣S q) (h' : q∣S p) (mid : r∣S s ∨ r∣p-1) (low : s∣S r ∨ s∣p-1) : False := by
  obtain ⟨eq,-,lim⟩ := reciprocal_window Q P big (by omega) h h'
  have d3 := third P Q (by omega) h
  have a := mid.resolve_right (fun d => by have := sixth V P (by omega) rp d3 d;omega)
  have b := low.resolve_right (fun d => by have := sixth U P (by omega) (by omega) d3 d;omega)
  obtain ⟨eq',lo,-⟩ := reciprocal_window U V (by omega) sr a b
  zify at eq eq' lo rp qs
  have t := mul_pos (show 0 < (p:ℤ)-r by omega) (show 0 < (p:ℤ)+r+1-5*q by omega)
  have w := mul_pos (show 0 < (s:ℤ)-q by omega) (show 0 < 5*(r:ℤ)-s-q-1 by omega)
  linarith only [eq,eq',t,w]

lemma three (_P : p.Prime) (U : s.Prime) (V : r.Prime)
    (qs : 3+2 ≤ s) (sr : s < r) (rp : r < p)
    (h : p ∣ S 3) (back : 3∣r-1) (mid : r∣S s) : False := by
  rw [s_prime Nat.prime_three] at h
  have mx : p ≤ 13 := Nat.le_of_dvd (by decide : 0 < 3^2+3+1) h
  have mr := Nat.odd_iff.mp (V.odd_of_ne_two (by omega))
  have ms := Nat.odd_iff.mp (U.odd_of_ne_two (by omega))
  rw [s_prime U, show r=7 by omega, show s=5 by omega] at mid
  exact (by decide : ¬7∣5^2+5+1) mid

set_option maxHeartbeats 1100000 in
lemma tiny : ∀ i : Fin 20, ∀ j : Fin 24, i.val%2=1 → 5 ≤ i.val → i.val < j.val →
    j.val^2 + j.val + (6*i.val+1)^2 + (6*i.val+1)+1 ≠ 5*j.val*(6*i.val+1) := by
  decide +kernel

lemma inner_mutual (Q : q.Prime) (U : s.Prime) (V : r.Prime)
    (big : 5 ≤ q) (qs : q < s) (sr : s < r) (back : q∣r-1)
    (a : r∣S s) (b : s∣S r) (win : (q+1)*(s-1)*(r-1) < q*s*r) : False := by
  obtain ⟨eq,-,hi⟩ := reciprocal_window U V (by omega) sr a b
  have lo := sixth Q V big (qs.trans sr) (third V U sr a) back
  obtain ⟨k,hk,re⟩ := twice_dvd V Q (by omega) (qs.trans sr) back
  have six : 6 ≤ k := Nat.le_of_mul_le_mul_right (by omega : 6*q ≤ k*q) Q.pos
  have sm : 5*s < 6*(q+1) := by
    by_contra! miss
    zify [show 1 ≤ s by omega,show 1 ≤ r by omega] at win
    rw [re] at win
    push_cast at win
    zify at miss six
    have t : (k:ℤ)*q*(s-q-1) ≥ q*s := by
      have u := mul_nonneg (show 0 ≤ (k:ℤ)-6 by omega) (show 0 ≤ (s:ℤ)-q-1 by omega)
      have u' : (s:ℤ) ≤ k*(s-q-1) := by linarith only [miss,u]
      linarith only [mul_le_mul_of_nonneg_left u' (show 0 ≤ (q:ℤ) by positivity)]
    linarith only [win,t]
  have size : q < 20 := by omega
  have k6 : k=6 := by
    by_contra ne
    have := Nat.mul_le_mul_right q (show 7 ≤ k by omega)
    omega
  rw [re,k6] at eq
  exact tiny ⟨q,size⟩ ⟨s,by omega⟩ (Nat.odd_iff.mp (Q.odd_of_ne_two (by omega))) big qs eq

end SunPairs

namespace SunPairs
open FirstReturn SunTowers
variable {q s r p : ℕ}

lemma demand (Q : q.Prime) (P : p.Prime) (U : s.Prime) (V : r.Prime)
    (qs : q ≠ s) (qr : q ≠ r) (off : ¬q∣s-1)
    (eq : R q*R p=R s*R r) : q∣S p ∨ q∣r-1 := by
  have h := SunDenominator.cross Q.pos P.pos U.pos V.pos eq
  have dvd : q ∣ S q*S p*(D s*D r) := by
    rw [h,d_prime Q]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have ns : ¬q∣S q := by simpa using no_self (a:=1) Q
  rw [d_prime U,d_prime V] at dvd
  rcases Q.dvd_mul.mp dvd with d|d
  · exact .inl ((Q.dvd_mul.mp d).resolve_left ns)
  have miss (x : ℕ) (X : x.Prime) (nx : q ≠ x) (hit : q∣x*(x-1)) : q∣x-1 :=
    (Q.dvd_mul.mp hit).resolve_left (fun z => nx ((Nat.prime_dvd_prime_iff_eq Q X).mp z))
  exact .inr (miss r V qr ((Q.dvd_mul.mp d).resolve_left (fun z => off (miss s U qs z))))

lemma descend (Q : q.Prime) (P : p.Prime) (U : s.Prime) (V : r.Prime)
    (qs : q < s) (sr : s < r) (rp : r < p)
    (eq : R q*R p=R s*R r) : False := by
  have below (x y : ℕ) (X : x.Prime) (h : x < y) : ¬y∣x-1 :=
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt X.one_lt) (by omega)
  have top := (demand P Q U V (by omega) rp.ne' (below s p U (by omega))
    (by rw [mul_comm,eq])).resolve_right (below r p V rp)
  have mid := demand V U Q P (by omega) rp.ne (below q r Q (by omega)) (by rw [mul_comm,←eq])
  have low := demand U V Q P qs.ne' (by omega) (below q s Q qs) eq.symm
  have oq := Q.two_le
  have os := Nat.odd_iff.mp (U.odd_of_ne_two (by omega))
  have or' := Nat.odd_iff.mp (V.odd_of_ne_two (by omega))
  have op := Nat.odd_iff.mp (P.odd_of_ne_two (by omega))
  have big : 3 ≤ q := by
    by_contra! h
    rw [show q=2 by omega,s_prime Nat.prime_two] at top
    have lp : p ≤ 7 := Nat.le_of_dvd (by decide : 0 < 2^2+2+1) top
    rw [s_prime U,show p=7 by omega,show r=5 by omega,show s=3 by omega] at mid
    exact (by decide : ¬ (5 ∣ 3^2+3+1 ∨ 5 ∣ 7-1)) mid
  have oq' := Nat.odd_iff.mp (Q.odd_of_ne_two (by omega))
  have win := SunDenominator.boundary (i:=1) (j:=1) (b:=1) Q U V
    (by decide) (by decide) (by decide) (by
      simp only [pow_one]
      exact (lt_mul_of_one_lt_right (rpos Q.pos) (rstrict P.one_lt)).trans_eq eq)
  have slim := (SunDenominator.narrow big (by omega) (by omega) win).1
  have off : ¬q∣s-1 := by
    intro hit
    obtain ⟨k,hk,e⟩ := twice_dvd U Q big qs hit
    have := Nat.mul_le_mul_right q hk
    omega
  rcases demand Q P U V qs.ne (by omega) off eq with swap|back
  · exact outer_mutual Q P U V big (by omega) sr rp top swap mid low
  have a := mid.resolve_right (singleton_chain Q P V big (qs.trans sr) rp top back)
  by_cases q3 : q=3
  · subst q
    exact three P U V (by omega) sr rp top back a
  have qq : 5 ≤ q := by omega
  have b := low.resolve_left (fun d => inner_mutual Q U V qq qs sr back a d win)
  exact final_ban Q U V P qs sr rp eq qq b back top a

lemma strict (Q : q.Prime) (P : p.Prime) (lt : q < p) : R p < R q := by
  simpa using FirstReturn.compare (a:=1) lt Q P (by decide)

lemma different_top (Q : q.Prime) (P : p.Prime) (U : s.Prime) (V : r.Prime)
    (sr : s < r) (rp : r < p) (eq : R q*R p=R s*R r) : False := by
  have t := SunDenominator.swap_order (rpos P.pos) (rpos U.pos) eq (strict V P rp)
  rcases lt_trichotomy q s with h|h|h
  · exact descend Q P U V h sr rp eq
  · subst s
    exact (lt_irrefl _ t)
  · exact t.not_ge (strict U Q h).le

theorem ratio_pair (Q : q.Prime) (P : p.Prime) (U : s.Prime) (V : r.Prime)
    (qp : q < p) (sr : s < r) (eq : R (q*p)=R (s*r)) : q*p=s*r := by
  rw [mult ((Nat.coprime_primes Q P).mpr qp.ne),mult ((Nat.coprime_primes U V).mpr sr.ne)] at eq
  rcases lt_trichotomy p r with h|h|h
  · exact (different_top U V Q P qp h eq.symm).elim
  · subst r
    have e := mul_right_cancel₀ (rpos P.pos).ne' eq
    rcases lt_trichotomy q s with l|l|l
    · exact ((strict Q U l).ne e.symm).elim
    · rw [l]
    · exact ((strict U Q l).ne e).elim
  exact (different_top Q P U V sr h eq).elim

end SunPairs

namespace SunPairs
open FirstReturn ArithmeticFunction
variable {m n p q r s a : ℕ}

/-- The positive unit, the prime powers, and products of two distinct primes. -/
def Simple (n : ℕ) : Prop :=
  n = 1 ∨ (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ n = p^a) ∨
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q < p ∧ n=q*p

lemma data_of (h : Simple n) : 0 < n ∧ n.primeFactors.card ≤ 2 := by
  rcases h with rfl|⟨p,a,P,ha,rfl⟩|⟨q,p,Q,P,_,rfl⟩
  · simp
  · exact ⟨pow_pos P.pos _,by rw [Nat.primeFactors_pow _ ha.ne',P.primeFactors];simp⟩
  · refine ⟨Nat.mul_pos Q.pos P.pos,?_⟩
    rw [Nat.primeFactors_mul Q.ne_zero P.ne_zero,Q.primeFactors,P.primeFactors]
    exact (Finset.card_union_le _ _).trans (by simp)

lemma ratio_unit (hn : 0 < n) (eq : R 1=R n) : 1=n := by
  by_contra bad
  have lt := rstrict (show 1 < n by omega)
  rw [←eq] at lt
  simp [R,S,D] at lt

theorem ratio_simple (hm : Simple m) (hn : Simple n)
    (eq : (sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ) =
          (sigma 1 (n^2):ℚ)/(Nat.totient (n^2):ℚ)) : m=n := by
  change R m = R n at eq
  obtain ⟨mp,mc⟩ := data_of hm
  obtain ⟨np,nc⟩ := data_of hn
  rcases hm with rfl|⟨p,a,P,ha,rfl⟩|⟨q,p,Q,P,qp,rfl⟩
  · exact ratio_unit np eq
  · exact ratio_two P ha np nc eq
  rcases hn with rfl|⟨r,b,V,hb,rfl⟩|⟨s,r,U,V,sr,rfl⟩
  · exact (ratio_unit mp eq.symm).symm
  · exact (ratio_two V hb mp mc eq.symm).symm
  exact ratio_pair Q P U V qp sr eq

end SunPairs


open SunPairs FirstReturn
theorem OMA.solution : OMA.R_mo_376777_R2.H3 := by
  intro m n hm lt eq
  change R m=R n at eq
  have hn := hm.trans lt
  have rule (u v : ℕ) (hv : 0 < v) (ne : u ≠ v) (h : R u=R v) :
      ∀ p a : ℕ, p.Prime → 0 < a → p^a=u →
         3 ≤ v.primeFactors.card ∧ (p%8=1 ∨ (p=2 ∧ 2 ≤ a)) := by
    intro p a hp ha e
    subst u
    constructor
    · by_contra! small
      exact ne (ratio_two hp ha hv (by omega) h)
    · by_contra! miss
      have h2 : p=2 → a=1 := by intro he; have := miss.2 he; omega
      exact ne (prime_power_case hp hv ha miss.1 h2 h)
  refine ⟨?_,?_,rule m n hn lt.ne eq,rule n m hm lt.ne' eq.symm⟩
  · by_contra miss
    exact lt.ne (SunDenominator.denom hm hn miss eq)
  · exact fun h => lt.ne (ratio_simple h.1 h.2 eq)

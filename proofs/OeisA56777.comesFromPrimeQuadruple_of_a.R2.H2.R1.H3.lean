import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace A056777Powerful

private def phiRatio (n : ℕ) : ℚ := (n.totient : ℚ) / n
private def sigmaRatio (n : ℕ) : ℚ := (σ 1 n : ℚ) / n

private theorem phiRatio_nonneg (n : ℕ) : 0 ≤ phiRatio n := by
  unfold phiRatio
  positivity

private theorem phiRatio_le_one (n : ℕ) : phiRatio n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, phiRatio]
  unfold phiRatio
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
  simpa using (show (n.totient : ℚ) ≤ n by exact_mod_cast Nat.totient_le n)

private theorem phiRatio_mul {a b : ℕ} (hc : a.Coprime b) :
    phiRatio (a*b) = phiRatio a * phiRatio b := by
  simp only [phiRatio, Nat.totient_mul hc, Nat.cast_mul, mul_div_mul_comm]

private theorem sigmaRatio_mul {a b : ℕ} (hc : a.Coprime b) :
    sigmaRatio (a*b) = sigmaRatio a * sigmaRatio b := by
  simp only [sigmaRatio, isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, mul_div_mul_comm]

private theorem phiRatio_prime_pow {p k : ℕ} (hp : p.Prime) :
    phiRatio (p^(k+1)) = 1 - 1/(p:ℚ) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [phiRatio, Nat.totient_prime_pow_succ hp]
  push_cast [hp.one_lt.le]
  rw [pow_succ]
  field_simp

private theorem prime_pow_error {p k : ℕ} (hp : p.Prime) :
    1 - phiRatio (p^(k+1)) * sigmaRatio (p^(k+1)) = 1/(p:ℚ)^(k+2) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [phiRatio_prime_pow hp, sigmaRatio, sigma_one_apply_prime_pow hp]
  push_cast
  have h := geom_sum_mul (p:ℚ) (k+2)
  rw [pow_succ (p:ℚ) (k+1)] at h ⊢
  field_simp
  linear_combination -h

private theorem odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  have := Nat.odd_iff.mp ho
  omega

private theorem odd_prime_ge_five {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p ≠ 3) : 5 ≤ p := by
  have := odd_prime_ge_three hp ho
  have := Nat.odd_iff.mp ho
  omega

private theorem reciprocal_le_deficit {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpnd : p ∣ n) :
    1/(p:ℚ) ≤ 1-phiRatio n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [hp.ne_one] at hpnd
  | prime_pow r k hr hk =>
    obtain rfl : p = r := ((Nat.dvd_prime hr).mp (hp.dvd_of_dvd_pow hpnd)).resolve_left hp.ne_one
    obtain ⟨e, rfl⟩ : ∃ e, k = e+1 := ⟨k-1, by omega⟩
    rw [phiRatio_prime_pow hp]
    ring_nf
    rfl
  | coprime a b ha hb hc iha ihb =>
    rw [phiRatio_mul hc]
    rcases hp.dvd_mul.mp hpnd with h | h
    · have hmul := mul_le_mul_of_nonneg_left (phiRatio_le_one b) (phiRatio_nonneg a)
      nlinarith only [hmul, iha (by omega) h]
    · have hmul := mul_le_mul_of_nonneg_right (phiRatio_le_one a) (phiRatio_nonneg b)
      nlinarith only [hmul, ihb (by omega) h]

/-- The combined excess is the sum of the totient deficits of the proper divisors. -/
private theorem proper_divisor_deficit {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hne : d ≠ n) :
    d-d.totient+2*n ≤ σ 1 n+n.totient := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
  have hsum := Finset.sum_erase_add n.divisors (fun x => x) hmem
  have htot := Finset.sum_erase_add n.divisors Nat.totient hmem
  rw [Nat.sum_totient] at htot
  rw [sigma_one_apply]
  have hdmem := Finset.mem_erase.mpr ⟨hne, Nat.mem_divisors.mpr ⟨hd,hn⟩⟩
  have hsingleton := Finset.single_le_sum (f:=fun x : ℕ => x-x.totient)
    (s:=n.divisors.erase n) (fun _ _ => Nat.zero_le _) hdmem
  have he := Finset.sum_tsub_distrib (s:=n.divisors.erase n) (fun i _ => Nat.totient_le i)
  have hdt := Nat.totient_le d
  have hle : ∑ x ∈ n.divisors.erase n, x.totient ≤ ∑ x ∈ n.divisors.erase n, x :=
    Finset.sum_le_sum (fun i _ => Nat.totient_le i)
  rw [he] at hsingleton
  rw [←hsum]
  omega

private theorem odd_factor_min {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactorsList) : 3 ≤ p := by
  obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactorsList hp
  exact odd_prime_ge_three (Nat.prime_of_mem_primeFactorsList hp) (Nat.odd_mul.mp (hv ▸ ho)).1

private theorem odd_prime_count_lower {n : ℕ} (ho : Odd n) (k : ℕ)
    (hk : k ≤ n.primeFactorsList.length) : 3^k ≤ n := by
  have h0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hcomp := List.prod_map_le_prod_map₀ (s:=n.primeFactorsList) (fun _ => (3:ℕ)) id
    (fun _ _ => by decide) (fun p hp => odd_factor_min ho hp)
  simpa [List.map_const, Nat.prod_primeFactorsList h0] using
    (Nat.pow_le_pow_right (by decide : 0 < 3) hk).trans (by simpa [List.map_const, Nat.prod_primeFactorsList h0] using hcomp)

private theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length=a.primeFactorsList.length+b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

/-- The totient deficit and combined excess of a square times a distinct prime. -/
private theorem square_prime_data {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ((p^2*q).totient:ℚ)+(p:ℚ)*(p+q-1)=(p:ℚ)^2*q ∧
    (σ 1 (p^2*q):ℚ)+((p^2*q).totient:ℚ)=2*(p:ℚ)^2*q+((q:ℚ)+2*p+1) := by
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  have hs : σ 1 q = q+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hq
  rw [Nat.totient_mul hc, show (p^2).totient=p*(p-1) from by simpa using Nat.totient_prime_pow_succ hp 1,
    Nat.totient_prime hq, isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_one_apply_prime_pow hp, hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  push_cast [hp.one_lt.le, hq.one_lt.le]
  constructor <;> ring


private theorem excess_fifth_power {m c : ℕ} (hm : 5 ≤ m.primeFactorsList.length)
    (hc : 2*m+c=σ 1 m+m.totient) : m^3 ≤ c^5 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hsrt := Nat.primeFactorsList_sorted m
  rcases hlist : m.primeFactorsList with _ | ⟨r,l'⟩
  · simp [hlist] at hm
  rcases l' with _ | ⟨s,l⟩
  · simp [hlist] at hm
  have hrl : r ∈ m.primeFactorsList := by simp [hlist]
  have hsl : s ∈ m.primeFactorsList := by simp [hlist]
  have hr := Nat.prime_of_mem_primeFactorsList hrl
  have hs := Nat.prime_of_mem_primeFactorsList hsl
  have hlen : 3 ≤ l.length := by simp [hlist] at hm; omega
  rw [hlist] at hsrt
  have hh : List.Pairwise (· ≤ ·) (r::s::l) := hsrt.pairwise
  obtain ⟨hrl, hst⟩ := List.pairwise_cons.mp hh
  obtain ⟨hsl,_⟩ := List.pairwise_cons.mp hst
  have hrs : r ≤ s := hrl _ (by simp)
  let b := l.prod
  have hb : s^3 ≤ b := by
    have lprod := List.prod_map_le_prod_map₀ (s:=l) (fun _ => s) id (fun _ _ => Nat.zero_le s) hsl
    have hp := Nat.pow_le_pow_right hs.pos hlen
    exact hp.trans (by simpa [List.map_const, b] using lprod)
  have hb0 : 0 < b := (pow_pos hs.pos _).trans_le hb
  have hprod : m=r*(s*b) := by simpa [hlist,b] using (Nat.prod_primeFactorsList hm0).symm
  let d := s*b
  have hd0 : d ≠ 0 := by exact mul_ne_zero hs.ne_zero hb0.ne'
  have hdvd : d ∣ m := ⟨r,by rw [hprod,show s*b=d from rfl,mul_comm]⟩
  have hdlt : d ≠ m := by
    have htwo := Nat.mul_le_mul_right d hr.two_le
    change m=r*d at hprod
    rw [←hprod] at htwo
    omega
  have hddef := proper_divisor_deficit hm0 hdvd hdlt
  have hrec := reciprocal_le_deficit hd0 hs (dvd_mul_right s b)
  have hb' : b+d.totient ≤ d := by
    have hs0 : (0:ℚ) < s := by exact_mod_cast hs.pos
    have hq : (d:ℚ)=(s:ℚ)*b := by simp [d]
    have hmul := mul_le_mul_of_nonneg_right hrec (show (0:ℚ) ≤ d by positivity)
    dsimp [phiRatio] at hmul
    field_simp at hmul
    have hdineq : (s:ℚ)*((b:ℚ)+(d.totient:ℚ)) ≤ (s:ℚ)*d := by nlinarith only [hmul,hq]
    exact_mod_cast le_of_mul_le_mul_left hdineq hs0
  have hbc : b ≤ c := by rw [←hc] at hddef; omega
  have hr3 := (pow_le_pow_left' hrs 3).trans hb
  calc
    m^3 = r^3*s^3*b^3 := by rw [hprod]; ring
    _ ≤ b*b*b^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hr3 hb)
    _ = b^5 := by ring
    _ ≤ c^5 := pow_le_pow_left' hbc _

private theorem growth_bound (p q : ℚ) (hp : 7 ≤ p) (hq : 3 ≤ q) (hqmax : 2*q ≤ p^2) :
    (q+2*p+1)^5 < (p^2*q-12)^3 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let K := 2*p+1
  have hK0 : 0 ≤ K := by dsimp [K]; linarith
  have hK : K ≤ (15/7)*p := by dsimp [K]; linarith
  have H (k : ℕ) : 0 ≤ p^k := by positivity
  have hP (i j : ℕ) (h : i+j=6) : p^i*7^j ≤ p^6 := by
    rw [← h,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp j) (H i)
  have hq2 : q^2 ≤ p^4/4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ q) (show q ≤ p^2/2 by linarith) 2
    nlinarith only [h]
  have hqK : K*q ≤ (15/14)*p^3 := by
    have h := mul_le_mul hK (show q ≤ p^2/2 by linarith) hq0.le (by positivity)
    nlinarith only [h]
  have reciprocal (i j : ℕ) : K^i/q^j ≤ ((15/7)*p)^i/3^j :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hK0 hK i) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hq j)
  have H20 := reciprocal 2 0
  have H31 := reciprocal 3 1
  have H42 := reciprocal 4 2
  have H53 := reciprocal 5 3
  have sumBound : (q+K)^5/q^3 ≤ (2/3)*p^6 := by
    have hsplit : (q+K)^5 / q^3 = q^2+5*K*q+10*K^2+10*(K^3/q)+5*(K^4/q^2)+K^5/q^3 := by
      field_simp
      ring
    rw [hsplit]
    norm_num at H20 H31 H42 H53
    have h2 := hP 2 4 (by decide)
    have h3 := hP 3 3 (by decide)
    have h4 := hP 4 2 (by decide)
    have h5 := hP 5 1 (by decide)
    norm_num at h2 h3 h4 h5
    nlinarith only [hq2,hqK,H20,H31,H42,H53,h2,h3,h4,h5]
  have hlow : (9/10)*p^2*q ≤ p^2*q-12 := by
    have hp2 := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 7) hp 2
    have h := mul_le_mul hp2 hq (by positivity) (sq_nonneg p)
    nlinarith only [h]
  have hpow : ((9/10)*p^2*q)^3 ≤ (p^2*q-12)^3 := pow_le_pow_left₀ (by positivity) hlow 3
  have hstep : (q+K)^5 ≤ ((2/3)*p^6)*q^3 := (div_le_iff₀ (by positivity : 0 < q^3)).mp sumBound
  have hstrict : ((2/3)*p^6)*q^3 < ((9/10)*p^2*q)^3 := by
    have hh : 0 < p^6*q^3 := by positivity
    nlinarith only [hh]
  rw [show q+2*p+1=q+K by dsimp [K]; ring]
  exact (hstep.trans_lt hstrict).trans_le hpow

/-- In a square-times-prime endpoint, the singleton exceeds half the square. -/
theorem square_prime_singleton_large {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q)
    (hm : 5 ≤ m.primeFactorsList.length)
    (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+m=σ 1 m+p^2*q) : p^2 < 2*q := by
  by_contra! hbad
  have hmo : Odd m := Nat.odd_iff.mpr (by
    have h := Nat.odd_iff.mp (show Odd (p^2*q) from hpo.pow.mul hqo)
    omega)
  have hm243 := odd_prime_count_lower hmo 5 hm
  norm_num at hm243
  obtain ⟨_,hσ⟩ := square_prime_data hp hq hpq
  have hσn : σ 1 (p^2*q)+(p^2*q).totient=2*(p^2*q)+(q+2*p+1) := by rw [←mul_assoc]; exact_mod_cast hσ
  have hc : 2*m+(q+2*p+1)=σ 1 m+m.totient := by omega
  have h5 := excess_fifth_power hm hc
  have hq3 := odd_prime_ge_three hq hqo
  by_cases hp7 : 7 ≤ p
  · have hstrict := growth_bound (p:ℚ) (q:ℚ) (by exact_mod_cast hp7)
      (by exact_mod_cast hq3) (by exact_mod_cast hbad)
    have hlow : (p:ℚ)^2*q-12 ≤ m := by
      have hh : (p:ℚ)^2*q ≤ (m:ℚ)+12 := by rcases hg <;> exact_mod_cast (show p^2*q ≤ m+12 by omega)
      linarith
    have hmnonneg : 0 ≤ (p:ℚ)^2*q-12 := by
      have hp2 : (7:ℚ)^2 ≤ (p:ℚ)^2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp7) _
      have hh := mul_le_mul hp2 (show (3:ℚ) ≤ q by exact_mod_cast hq3) (by norm_num) (sq_nonneg (p:ℚ))
      linarith
    have hlt := hstrict.trans_le (pow_le_pow_left₀ hmnonneg hlow 3)
    exact (not_lt_of_ge (by exact_mod_cast h5)) hlt
  · have hp3 := odd_prime_ge_three hp hpo
    have hpm := Nat.odd_iff.mp hpo
    have hsmall : p=3 ∨ p=5 := by omega
    rcases hsmall with rfl | rfl
    · norm_num at hbad hg
      omega
    · norm_num at hbad h5
      have hq12 : q ≤ 12 := by omega
      have hlim : (q+11)^5 ≤ 23^5 := pow_le_pow_left' (by omega : q+11 ≤ 23) 5
      have hlow := pow_le_pow_left' hm243 3
      norm_num at hlow hlim
      have hrew : q+2*5+1=q+11 := by omega
      rw [hrew] at h5
      omega

private theorem deficit_ge_cube {u : ℕ} (ho : Odd u) (hl : 4 ≤ u.primeFactorsList.length) :
    27+u.totient ≤ u := by
  have hu0 : u ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hu1 : u ≠ 1 := by rintro rfl; simp at hl
  let r := u.minFac
  have hr : r.Prime := Nat.minFac_prime hu1
  obtain ⟨v,hv⟩ := Nat.minFac_dvd u
  change u=r*v at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv; contradiction
  have hvo := (Nat.odd_mul.mp (hv ▸ ho)).2
  have hvlen : 3 ≤ v.primeFactorsList.length := by
    rw [hv,omega_mul hr.ne_zero hv0,Nat.primeFactorsList_prime hr] at hl
    simp at hl
    omega
  have hv27 := odd_prime_count_lower hvo 3 hvlen
  have hrec := reciprocal_le_deficit hu0 hr (Nat.minFac_dvd u)
  have hr0 : (0:ℚ) < r := by exact_mod_cast hr.pos
  have hmul := mul_le_mul_of_nonneg_right hrec (show (0:ℚ) ≤ u by positivity)
  dsimp [phiRatio] at hmul
  field_simp at hmul
  have hq : (u:ℚ)=(r:ℚ)*v := by exact_mod_cast hv
  have hineq : (r:ℚ)*((v:ℚ)+(u.totient:ℚ)) ≤ (r:ℚ)*u := by nlinarith only [hmul,hq]
  have hnat : v+u.totient ≤ u := by exact_mod_cast le_of_mul_le_mul_left hineq hr0
  omega

private theorem no_nine_times_prime {q m : ℕ} (hq : q.Prime) (hqo : Odd q) (hq3 : q ≠ 3)
    (hm : 5 ≤ m.primeFactorsList.length) (hg : 9*q+12=m ∨ m+12=9*q)
    (hphi : (9*q).totient+m=m.totient+9*q) : False := by
  have hm3 : 3 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨u,rfl⟩ := hm3
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hm
  have hlen : 4 ≤ u.primeFactorsList.length := by
    rw [omega_mul (by decide : (3:ℕ) ≠ 0) hu0,Nat.primeFactorsList_prime Nat.prime_three] at hm
    simp at hm
    omega
  have hu3 : ¬ 3 ∣ u := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    omega
  have huo : Odd u := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hqo; omega)
  have hφ : (9*q).totient=6*(q-1) := by
    have hc : (9:ℕ).Coprime q := ((Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm).pow_left 2
    rw [Nat.totient_mul hc, Nat.totient_prime hq, show (9:ℕ).totient=6 by decide]
  rw [hφ,Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hu3] at hphi
  norm_num at hphi
  have hD := deficit_ge_cube huo hlen
  have hqpos := hq.pos
  omega

/-- Both endpoints of a square-times-prime pair are coprime to six. -/
theorem square_prime_bases_ge_five {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q)
    (hm : 5 ≤ m.primeFactorsList.length)
    (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+m=σ 1 m+p^2*q) : 5 ≤ p ∧ p < q := by
  have hp3 := odd_prime_ge_three hp hpo
  have hlt := square_prime_singleton_large hp hq hpo hqo hpq hm hg hphi hsigma
  have hpq' : p < q := by
    have hmul := Nat.mul_le_mul_right p (by omega : 2 ≤ p)
    rw [←pow_two] at hmul
    omega
  refine ⟨?_,hpq'⟩
  by_contra! hl
  have hpodd := Nat.odd_iff.mp hpo
  have he : p=3 := by omega
  subst p
  exact no_nine_times_prime hq hqo hpq.symm hm hg hphi

private theorem square_prime_deficit_nat {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) : m.totient+p*(p+q-1)=m := by
  obtain ⟨h,_⟩ := square_prime_data hp hq hpq
  have hh : ((p^2*q).totient:ℚ)+(p:ℚ)*((p+q-1:ℕ):ℚ)=(p:ℚ)^2*q := by
    rw [Nat.cast_sub (by have := hp.pos; omega),Nat.cast_add,Nat.cast_one]
    exact h
  have hn : (p^2*q).totient+p*(p+q-1)=p^2*q := by exact_mod_cast hh
  omega

/-- A prime divisor of the higher-factor-count endpoint exceeds the repeated base. -/
theorem square_prime_partner_prime_gt {p q m r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q) (hrm : r ∣ m)
    (hm : 5 ≤ m.primeFactorsList.length)
    (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+m=σ 1 m+p^2*q) : p+2 ≤ r := by
  obtain ⟨hp5,_⟩ := square_prime_bases_ge_five hp hq hpo hqo hpq hm hg hphi hsigma
  have hbig := square_prime_singleton_large hp hq hpo hqo hpq hm hg hphi hsigma
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hmon : Odd m := Nat.odd_iff.mpr (by
    have h := Nat.odd_iff.mp (show Odd (p^2*q) from hpo.pow.mul hqo)
    omega)
  have hro : Odd r := by obtain ⟨w,hw⟩ := hrm; exact (Nat.odd_mul.mp (hw ▸ hmon)).1
  have hpr : r ≠ p := by
    intro he
    subst r
    have hpn : p ∣ p^2*q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
    have hd : p ∣ 12 := by
      rcases hg with h|h
      · exact (Nat.dvd_add_iff_right hpn).mpr (by rwa [h])
      · exact (Nat.dvd_add_iff_right hrm).mpr (by rwa [h])
    change p ∣ 3*4 at hd
    rcases hp.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<4) h
      omega
  have hDn := square_prime_deficit_nat hp hq hpq hphi
  have hD : (m.totient:ℚ)+(p:ℚ)*((p:ℚ)+q-1)=m := by
    have h : 1 ≤ p+q := by have := hp.pos; omega
    exact_mod_cast hDn
  have hrec := reciprocal_le_deficit hm0 hr hrm
  have hmul := mul_le_mul_of_nonneg_right hrec (show (0:ℚ) ≤ m by positivity)
  dsimp [phiRatio] at hmul
  field_simp at hmul
  have hr0 : (0:ℚ) < r := by exact_mod_cast hr.pos
  have hmr := (div_le_iff₀ hr0).mp hmul
  have hDmul := congrArg (fun x : ℚ => (r:ℚ)*x) hD
  have hmle : (m:ℚ) ≤ (r:ℚ)*p*((p:ℚ)+q-1) := by nlinarith only [hmr,hDmul]
  by_contra! hrlt
  have hr2 : r+2 ≤ p := by have := Nat.odd_iff.mp hro; have := Nat.odd_iff.mp hpo; omega
  have hR : (r:ℚ) ≤ (p:ℚ)-2 := by
    have h : (r:ℚ)+2 ≤ (p:ℚ) := by exact_mod_cast hr2
    linarith
  have hp5' : (5:ℚ) ≤ p := by exact_mod_cast hp5
  have hq1 : (1:ℚ) ≤ q := by exact_mod_cast hq.pos
  have hgood : (p:ℚ)^2 < 2*(q:ℚ) := by exact_mod_cast hbig
  have hlow : (p:ℚ)^2*q-12 ≤ m := by
    have hh : (p:ℚ)^2*q ≤ (m:ℚ)+12 := by exact_mod_cast (show p^2*q ≤ m+12 by omega)
    linarith
  have hstep := mul_le_mul_of_nonneg_right hR (mul_nonneg (by positivity : (0:ℚ) ≤ p) (by linarith : 0 ≤ (p:ℚ)+q-1))
  have hquad := mul_pos (show (0:ℚ)<p by linarith) (sub_pos.mpr hgood)
  have hlin := mul_nonneg (show (0:ℚ) ≤ p by positivity) (show (0:ℚ) ≤ p-5 by linarith)
  nlinarith only [hstep,hquad,hlin,hp5',hlow,hmle]

private theorem sigmaRatio_ge_one {n : ℕ} (hn : n ≠ 0) : 1 ≤ sigmaRatio n := by
  have h := Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl n,hn⟩)
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
  rw [one_mul,sigma_one_apply]
  exact_mod_cast h

private theorem squarefree_reciprocal_bounds {m : ℕ} (hm : Squarefree m) :
    (1-phiRatio m ≤ ∑ r ∈ m.primeFactors, (1:(ℚ))/r) ∧
    (phiRatio m * (∑ r ∈ m.primeFactors, ((1:(ℚ))/r)^2) ≤ 1-phiRatio m*sigmaRatio m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hm.ne_zero rfl).elim
  | one => simp [phiRatio,sigmaRatio]
  | prime_pow r e hr he =>
    have he1 : e=1 := by
      have h := hm.natFactorization_le_one r
      rw [Nat.factorization_pow_self hr] at h
      omega
    subst e
    rw [Nat.primeFactors_pow _ (by decide),hr.primeFactors,Finset.sum_singleton,Finset.sum_singleton]
    have heq := prime_pow_error (k:=0) hr
    have hφ := phiRatio_prime_pow (k:=0) hr
    change phiRatio (r^1)=1-1/(r:ℚ) at hφ
    rw [heq,hφ]
    constructor
    · ring_nf; rfl
    · have he : (1:ℚ)/r^2=((1:ℚ)/r)^2 := by rw [div_pow]; norm_num
      rw [he]
      exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity : 0≤(1:ℚ)/r))
  | coprime a b ha hb hc iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    obtain ⟨h₁,h₂⟩ := iha (Squarefree.squarefree_of_dvd (dvd_mul_right a b) hm)
    obtain ⟨h₃,h₄⟩ := ihb (Squarefree.squarefree_of_dvd (dvd_mul_left b a) hm)
    rw [Nat.primeFactors_mul ha0 hb0,Finset.sum_union hc.disjoint_primeFactors,
      Finset.sum_union hc.disjoint_primeFactors,phiRatio_mul hc,sigmaRatio_mul hc]
    constructor
    · nlinarith only [h₁,h₃,mul_nonneg (sub_nonneg.mpr (phiRatio_le_one a)) (sub_nonneg.mpr (phiRatio_le_one b))]
    · let e₁ := ∑ r ∈ a.primeFactors, ((1:ℚ)/r)^2
      let e₂ := ∑ r ∈ b.primeFactors, ((1:ℚ)/r)^2
      have he₁ : 0≤e₁ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have he₂ : 0≤e₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hsa := sigmaRatio_ge_one ha0
      have hA := phiRatio_nonneg a
      have hB := phiRatio_nonneg b
      have hB1 := phiRatio_le_one b
      have hsA := mul_nonneg hA (show 0≤ sigmaRatio a by linarith)
      have hmul := mul_le_mul_of_nonneg_left h₄ hsA
      have hmore := mul_le_mul_of_nonneg_right hsa (mul_nonneg (mul_nonneg hA hB) he₂)
      have hless := mul_le_mul_of_nonneg_right hB1 (mul_nonneg hA he₁)
      change phiRatio a * e₁ ≤ 1-phiRatio a*sigmaRatio a at h₂
      change phiRatio a*phiRatio b*(e₁+e₂) ≤ 1-phiRatio a*phiRatio b*(sigmaRatio a*sigmaRatio b)
      nlinarith only [h₂,hmul,hmore,hless]


private theorem one_square_gap_bound (x y d A E F k : ℚ)
    (hx : 0 < x) (hX : x ≤ 1/5) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxy : x^2 ≤ x-y) (hd : x-y ≤ d) (hA : 3/4 ≤ A) (hk : 0 ≤ k)
    (hE : E = y^3 + (1-y^3)*F) (hF : E ≤ x^3+3*x^6)
    (hSF : A*d^2≤k*F) : x-y≤6*k*x^2 := by
  have hx2 : 0<x^2 := by positivity
  have hg : 0<x-y := hx2.trans_le hxy
  have hdx : 0≤d := hg.le.trans hd
  have hs := pow_le_pow_left₀ hg.le hd 2
  have hdt := mul_le_mul_of_nonneg_left hs (show 0≤A by linarith)
  have hdb := mul_le_mul_of_nonneg_right hA (sq_nonneg (x-y))
  have hy2 := pow_le_pow_left₀ hy hyx 2
  have hy3 := (pow_le_pow_left₀ hy (hyx.trans hX) 3).trans_eq (by norm_num : (1/5:ℚ)^3=1/125)
  have hx2b := (pow_le_pow_left₀ hx.le hX 2).trans_eq (by norm_num : (1/5:ℚ)^2=1/25)
  have hxyx := mul_le_mul_of_nonneg_left hyx hx.le
  have hxy2 := mul_le_mul_of_nonneg_right (show x^2+x*y+y^2≤3*x^2 by linarith) hg.le
  have he₀ : x^3-y^3≤3*(x-y)*x^2 := by nlinarith only [hxy2]
  have he₁ := mul_le_mul_of_nonneg_right hxy (show 0≤x^2 by positivity)
  have he₂ := mul_le_mul_of_nonneg_right hx2b (show 0≤x^4 by positivity)
  have he₃ : 3*x^6≤(3/25)*(x-y)*x^2 := by nlinarith only [he₁,he₂]
  have hf := mul_le_mul_of_nonneg_right (show (124/125:ℚ)≤1-y^3 by linarith) (show 0≤4*(x-y)*x^2 by positivity)
  have hfb : F≤4*(x-y)*x^2 := by
    apply (le_of_mul_le_mul_left _ (show 0<1-y^3 by linarith))
    nlinarith only [hf,hE,hF,he₀,he₃,mul_nonneg hg.le hx2.le]
  have hc := mul_le_mul_of_nonneg_left hfb hk
  have ht : (x-y)*((3/4)*(x-y)) ≤ (x-y)*(4*k*x^2) := by
    nlinarith only [hdt,hdb,hSF,hc]
  have hh := le_of_mul_le_mul_left ht hg
  nlinarith only [hh,mul_nonneg hk hx2.le]

private theorem one_square_gap_integer (p r k : ℕ) (hp : 5≤p) (hr : p+2≤r)
    (h : 1/(p:ℚ)-1/(r:ℚ)≤6*(k:ℚ)*(1/(p:ℚ))^2) : min (r-p) p≤12*k := by
  have hp0 : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have hr0 : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have hq : ((r-p:ℕ):ℚ)=(r:ℚ)-p := Nat.cast_sub (by omega)
  have hZ := h
  field_simp [hp0.ne',hr0.ne'] at hZ
  have he : (p:ℚ)*((r-p:ℕ):ℚ)≤6*(k:ℚ)*r := by rw [hq]; nlinarith only [hZ]
  rcases le_total (r-p) p with hle|hle
  · rw [min_eq_left hle]
    have hb : (r:ℚ) ≤ 2*(p:ℚ) := by exact_mod_cast (show r≤2*p by omega)
    have ht := mul_le_mul_of_nonneg_left hb (show 0≤6*(k:ℚ) by positivity)
    have hh : (p:ℚ)*((r-p:ℕ):ℚ)≤(p:ℚ)*(12*(k:ℚ)) := by nlinarith only [he,ht]
    exact_mod_cast le_of_mul_le_mul_left hh hp0
  · rw [min_eq_right hle]
    have hb : (r:ℚ) ≤ 2*(((r-p:ℕ):ℚ)) := by exact_mod_cast (show r≤2*(r-p) by omega)
    have ht := mul_le_mul_of_nonneg_left hb (show 0≤6*(k:ℚ) by positivity)
    have hh : ((r-p:ℕ):ℚ)*(p:ℚ)≤((r-p:ℕ):ℚ)*(12*(k:ℚ)) := by nlinarith only [he,ht]
    exact_mod_cast le_of_mul_le_mul_left hh (show (0:ℚ)<((r-p:ℕ):ℚ) by exact_mod_cast (show 0<r-p by omega))

private theorem square_prime_ratio_arithmetic (p q m t s δ : ℚ) (hp : 5≤p)
    (hbig : (p+2)^5≤ m) (hδl : -12≤δ) (hδu : δ≤12)
    (hM : m=p^2*q+δ) (hT : t=p*(p-1)*(q-1)+δ) (hS : s=(p^2+p+1)*(q+1)+δ) :
    1/p≤1-t/m ∧ 3/4≤t/m ∧ 1-t/m*(s/m)≤(1/p)^3+3*(1/p)^6 := by
  have hp0 : 0<p := by linarith
  have hp2 : 0<p^2 := by positivity
  have hp3 : 0<p^3 := by positivity
  have hm : 0< m := (by positivity : 0<(p+2)^5).trans_le hbig
  have hmp : p^5≤ m := (pow_le_pow_left₀ hp0.le (show p≤p+2 by linarith) 5).trans hbig
  have hD : p*(m-t)=m+p^2*(p-1)-δ := by
    linear_combination (p-1)*hM-p*hT
  have hp3b : 125≤p^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤5) hp 3
    norm_num at h
    exact h
  have hp6b : 15625≤p^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤5) hp 6
    norm_num at h
    exact h
  have hD₁ : m≤p*(m-t) := by
    have h₁ := mul_le_mul_of_nonneg_left (show 4≤p-1 by linarith) hp2.le
    have h₂ : (25:ℚ)≤p^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤5) hp 2
      norm_num at h
      exact h
    nlinarith only [hD,hδu,h₁,h₂]
  have hD₂ : p*(m-t)≤p*(m/4) := by
    have h₁ := mul_le_mul_of_nonneg_right (show 5≤p by linarith) (show 0≤ m/4 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (show 20≤p^2 by
      have := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤5) hp 2
      norm_num at this
      linarith) hp3.le
    have h₄ := mul_le_mul_of_nonneg_right (show 12≤p^3 by linarith) (show 0≤1 by norm_num : (0:ℚ)≤1)
    have h₅ : p^2≤p^3 := by nlinarith only [mul_nonneg hp2.le (show 0≤p-1 by linarith)]
    nlinarith only [hD,hδl,hmp,h₁,h₃,h₄,h₅]
  refine ⟨?_,?_,?_⟩
  · apply (div_le_iff₀ hp0).mpr
    have h : 1 ≤ (p*(m-t))/m := (le_div_iff₀ hm).mpr (by simpa using hD₁)
    calc
      1 ≤ (p*(m-t))/m := h
      _ = (1-t/m)*p := by field_simp
  · have h := le_of_mul_le_mul_left hD₂ hp0
    exact (le_div_iff₀ hm).mpr (by linarith)
  have hDform : p^3*(m^2-t*s)-m^2 =
      p^7-p^4-δ*((p+2)*m+2*p^4+p^3)+δ^2*(p+1) := by
    subst m
    subst t
    subst s
    ring
  have hU : 12*p^3*(p+2)≤ m := by
    have he : 0≤(p+2)^4-12*p^3 := by
      let a := p-5
      have ha : 0≤a := by dsimp [a]; linarith
      have h : (p+2)^4-12*p^3=a^4+16*a^3+114*a^2+472*a+901 := by dsimp [a]; ring
      rw [h]
      positivity
    have hh := mul_nonneg he (show 0≤p+2 by linarith)
    nlinarith only [hh,hbig]
  have hV : 12*p^3*(2*p^4+p^3)+144*p^3*(p+1)≤ m^2 := by
    have ha := mul_le_mul_of_nonneg_right (show 72≤p^3 by linarith) (show 0≤p^7 by positivity)
    have hb := mul_le_mul_of_nonneg_right (show 576≤p^6 by linarith) (show 0≤p^4 by positivity)
    have hc := mul_le_mul_of_nonneg_right (show p^3≤p^4 by nlinarith only [mul_nonneg hp3.le (show 0≤p-1 by linarith)]) (show 0≤12*p^3 by positivity)
    have hd := mul_le_mul_of_nonneg_right (show p+1≤2*p by linarith) (show 0≤144*p^3 by positivity)
    have hh := pow_le_pow_left₀ (show 0≤p^5 by positivity) hmp 2
    nlinarith only [ha,hb,hc,hd,hh]
  have hδsq : δ^2≤144 := by nlinarith only [mul_nonneg (show 0≤δ+12 by linarith) (show 0≤12-δ by linarith)]
  have he₁ := mul_le_mul_of_nonneg_right (show -δ≤12 by linarith) (show 0≤p^3*((p+2)*m+2*p^4+p^3) by positivity)
  have he₂ := mul_le_mul_of_nonneg_right hδsq (show 0≤p^3*(p+1) by positivity)
  have he₃ := mul_le_mul_of_nonneg_right hU hm.le
  have he₄ := pow_le_pow_left₀ (show 0≤p^5 by positivity) hmp 2
  have he₆ := congrArg (fun z : ℚ => p^3*z) hDform
  have hfinal : p^6*(m^2-t*s) ≤ (p^3+3)*m^2 := by
    nlinarith only [he₁,he₂,he₃,he₄,he₆,hV,show 0≤p^7 by positivity]
  field_simp [hm.ne',hp0.ne']
  nlinarith only [hfinal]

private theorem square_prime_gap_ratios {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp5 : 5≤p) (hbig : (p+2)^5≤ m) (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) (hsigma : σ 1 (p^2*q)+m=σ 1 m+p^2*q) :
    1/(p:ℚ)≤1-phiRatio m ∧ 3/4≤phiRatio m ∧
      1-phiRatio m*sigmaRatio m≤(1/(p:ℚ))^3+3*(1/(p:ℚ))^6 := by
  have hc := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  rw [Nat.totient_mul hc,Nat.totient_prime hq,show (p^2).totient=p*(p-1) by
    simpa using Nat.totient_prime_pow_succ hp 1] at hphi
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq,
    sigma_one_apply_prime_pow hp] at hsigma
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at hsigma
  have hφ := congrArg (fun e : ℕ => (e:ℚ)) hphi
  push_cast [hp.one_lt.le,hq.one_lt.le] at hφ
  have hσ := congrArg (fun e : ℕ => (e:ℚ)) hsigma
  push_cast at hσ
  have h (δ : ℚ) (hd₁ : -12≤δ) (hd₂ : δ≤12) (hM : (m:ℚ)=(p:ℚ)^2*q+δ) :=
    square_prime_ratio_arithmetic p q m m.totient (σ 1 m) δ (by exact_mod_cast hp5) (by exact_mod_cast hbig)
      hd₁ hd₂ hM (by linarith) (by linarith)
  dsimp only [phiRatio,sigmaRatio]
  rcases hg with hg|hg
  · exact h 12 (by norm_num) (by norm_num) (by exact_mod_cast hg.symm)
  · have hM : (m:ℚ)+12=(p:ℚ)^2*q := by exact_mod_cast hg
    exact h (-12) (by norm_num) (by norm_num) (by linarith)

private theorem squarefree_cofactor_error {b : ℕ} (hb : Squarefree b) :
    phiRatio b*(1-phiRatio b)^2≤(b.primeFactors.card:ℚ)*(1-phiRatio b*sigmaRatio b) := by
  obtain ⟨h₁,h₂⟩ := squarefree_reciprocal_bounds hb
  let s := ∑ r ∈ b.primeFactors, (1:ℚ)/r
  let t := ∑ r ∈ b.primeFactors, ((1:ℚ)/r)^2
  have hC : s^2≤(b.primeFactors.card:ℚ)*t := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq b.primeFactors (fun _ => (1:ℚ)) (fun r => (1:ℚ)/r)
    simpa [s,t] using hh
  have hd := pow_le_pow_left₀ (sub_nonneg.mpr (phiRatio_le_one b)) h₁ 2
  calc
    _ ≤ phiRatio b*s^2 := mul_le_mul_of_nonneg_left hd (phiRatio_nonneg b)
    _ ≤ phiRatio b*((b.primeFactors.card:ℚ)*t) := mul_le_mul_of_nonneg_left hC (phiRatio_nonneg b)
    _ = (b.primeFactors.card:ℚ)*(phiRatio b*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- A partner having exactly one repeated square has a repeated base close to the small prime or bounded by its singleton count. -/
theorem one_square_partner_min_gap {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hp5 : 5≤p) (hrp : p+2≤r) (hb : Squarefree b) (hc : r.Coprime b)
    (hbig : (p+2)^5≤r^2*b) (hg : p^2*q+12=r^2*b ∨ r^2*b+12=p^2*q)
    (hphi : (p^2*q).totient+(r^2*b)=(r^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+(r^2*b)=σ 1 (r^2*b)+p^2*q) :
    min (r-p) p≤12*b.primeFactors.card := by
  let x : ℚ := 1/(p:ℚ)
  let y : ℚ := 1/(r:ℚ)
  let d := 1-phiRatio b
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hr0 : (0:ℚ)<r := by exact_mod_cast hr.pos
  have hx : 0<x := by dsimp [x]; positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hp5' : (5:ℚ)≤p := by exact_mod_cast hp5
  have hx5 : x≤1/5 := one_div_le_one_div_of_le (by norm_num) hp5'
  have hrp' : (p:ℚ)+2≤r := by exact_mod_cast hrp
  have hyx : y≤x := one_div_le_one_div_of_le hp0 (by linarith)
  have hxy : x^2≤x-y := by
    have h := one_div_le_one_div_of_le (show 0<(p:ℚ)+2 by positivity) hrp'
    have hh : (1/(p:ℚ))^2≤1/(p:ℚ)-1/((p:ℚ)+2) := by
      field_simp
      linarith
    exact hh.trans (sub_le_sub_left h x)
  have ht : phiRatio (r^2*b)=(1-y)*phiRatio b := by
    rw [phiRatio_mul (hc.pow_left 2),show phiRatio (r^2)=1-y from phiRatio_prime_pow (k:=1) hr]
  have hσ := sigmaRatio_mul (hc.pow_left 2)
  have he : 1-phiRatio (r^2)*sigmaRatio (r^2)=y^3 := by
    convert prime_pow_error (k:=1) hr using 1
    dsimp [y]
    rw [div_pow]
    norm_num
  obtain ⟨h₁,h₂,h₃⟩ := square_prime_gap_ratios hp hq hpq hp5 hbig hg hphi hsigma
  have hd : x-y≤d := by
    rw [ht] at h₁
    nlinarith only [h₁,mul_nonneg hy (sub_nonneg.mpr (phiRatio_le_one b))]
  have hA : 3/4≤phiRatio b := by
    rw [ht] at h₂
    nlinarith only [h₂,mul_nonneg hy (phiRatio_nonneg b)]
  have hE : 1-phiRatio (r^2*b)*sigmaRatio (r^2*b)=y^3+(1-y^3)*(1-phiRatio b*sigmaRatio b) := by
    rw [phiRatio_mul (hc.pow_left 2),hσ]
    linear_combination (phiRatio b*sigmaRatio b)*he
  exact one_square_gap_integer p r _ hp5 hrp (one_square_gap_bound x y d (phiRatio b) _ _ _
    hx hx5 hy hyx hxy hd hA (by positivity) hE h₃ (squarefree_cofactor_error hb))

private theorem repeated_prime_shift_divides {p q r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : r∣m) (ht : r∣m.totient)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) (δ : ℤ) (hM : (m:ℤ)=(p:ℤ)^2*q+δ) :
    (r:ℤ) ∣ ((r:ℤ)-p)^2*((r:ℤ)-p+1)+δ := by
  rw [Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),Nat.totient_prime hq,
    show (p^2).totient=p*(p-1) by simpa using Nat.totient_prime_pow_succ hp 1] at hphi
  have hT := congrArg (fun a : ℕ => (a:ℤ)) hphi
  push_cast [hp.one_lt.le,hq.one_lt.le] at hT
  obtain ⟨u,hu⟩ : (r:ℤ)∣m := by exact_mod_cast hm
  obtain ⟨v,hv⟩ : (r:ℤ)∣(m.totient:ℤ) := by exact_mod_cast ht
  refine ⟨u-(p:ℤ)*(u-v)+((r:ℤ)-p)^2+((r:ℤ)-p)-(p:ℤ)*((r:ℤ)-p)+p^2-p,?_⟩
  linear_combination (1-(p:ℤ))*hu+(p:ℤ)*hv-hM+(p:ℤ)*hT

private theorem repeated_prime_gap_polynomial {p q r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hrp : p+4≤r)
    (hm : r∣m) (ht : r∣m.totient)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) (hg : p^2*q+12=m ∨ m+12=p^2*q) :
    p ≤ 2*(r-p)^3 := by
  have hpZ : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hrZ : (0:ℤ)<r := by exact_mod_cast hr.pos
  let h : ℤ := (r:ℤ)-p
  have h4 : 4≤h := by
    have hcast : (p:ℤ)+4≤r := by exact_mod_cast hrp
    dsimp only [h]; omega
  have hpos : 0<h := by omega
  have hge₁ := mul_le_mul_of_nonneg_left (show 5≤h+1 by omega) (sq_nonneg h)
  have hge₂ : 16≤h^2 := by
    have hg := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) h4 2
    norm_num at hg
    exact hg
  have huge (δ : ℤ) (hl : -12≤δ) (hu : δ≤12) (hM : (m:ℤ)=(p:ℤ)^2*q+δ) : p≤2*(r-p)^3 := by
    have hd := repeated_prime_shift_divides hp hq hpq hm ht hphi δ hM
    change (r:ℤ)∣h^2*(h+1)+δ at hd
    have S : 0 < h^2*(h+1)+δ := by nlinarith only [hge₁,hge₂,hl]
    have R := Int.le_of_dvd S hd
    have hstep := mul_le_mul_of_nonneg_left (show 3≤h-1 by omega) (sq_nonneg h)
    have hc : (p:ℤ) ≤ 2*h^3 := by nlinarith only [R,hstep,hge₂,hu,show (p:ℤ)≤r by exact_mod_cast (show p≤r by omega)]
    dsimp only [h] at hc
    rw [←Nat.cast_sub (show p≤r by omega)] at hc
    exact_mod_cast hc
  rcases hg with hg|hg
  · exact huge 12 (by decide) (by decide) (by exact_mod_cast hg.symm)
  · have hZ : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast hg
    exact huge (-12) (by decide) (by decide) (by linarith)

private theorem one_square_partner_large_prime_bound {p q r b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hp5 : 5≤p)
    (hrp : p+4≤r) (hb : Squarefree b) (hb1 : 1<b) (hc : r.Coprime b)
    (hbig : (p+2)^5≤r^2*b) (hg : p^2*q+12=r^2*b ∨ r^2*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*b=(r^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*b=σ 1 (r^2*b)+p^2*q) : p≤3456*b.primeFactors.card^3 := by
  have hmin := one_square_partner_min_gap hp hq hr hpq hp5 (by omega) hb hc hbig hg hphi hsigma
  have hd : r ∣ r^2*b := dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2≠0)) b
  have ht : r ∣ (r^2*b).totient := by
    rw [Nat.totient_mul (hc.pow_left 2),show (r^2).totient=r*(r-1) by
      simpa using Nat.totient_prime_pow_succ hr 1]
    exact dvd_mul_of_dvd_left (dvd_mul_right r (r-1)) _
  have hk : 0<b.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hb1)
  rcases le_total (r-p) p with hl | hl
  · rw [min_eq_left hl] at hmin
    have hh := Nat.mul_le_mul_left 2 (pow_le_pow_left' hmin 3)
    exact (repeated_prime_gap_polynomial hp hq hr hpq hrp hd ht hphi hg).trans (by
      calc
        2*(r-p)^3 ≤ 2*(12*b.primeFactors.card)^3 := hh
        _ = _ := by ring)
  · rw [min_eq_right hl] at hmin
    have hh : b.primeFactors.card≤b.primeFactors.card^3 := by
      have h := pow_le_pow_right₀ (show 1≤b.primeFactors.card by omega) (by decide : 1≤3)
      simpa using h
    omega

private theorem pow_two_dominates_factor_count {k : ℕ} (hk : 134≤k) :
    3*(3456*k^3)^4 < 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 134*(k+1)≤135*k := by omega
    have h := pow_le_pow_left' hstep 12
    rw [mul_pow,mul_pow] at h
    have h' : (k+1)^12≤2*k^12 := by
      have hN : 135^12≤2*134^12 := by decide
      have h'' := Nat.mul_le_mul_right (k^12) hN
      have := h.trans h''
      have hfin : 134^12*(k+1)^12≤134^12*(2*k^12) := by
        calc
          _ ≤ 2*134^12*k^12 := this
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by decide)
    have h₁ := Nat.mul_le_mul_left (3*3456^4) h'
    have h₂ : 3*(3456*(k+1)^3)^4 ≤ 2*(3*(3456*k^3)^4) := by
      simpa only [mul_pow,←pow_mul,show 3*4=12 by decide,mul_left_comm,mul_comm,mul_assoc] using h₁
    calc
      _ ≤ 2*(3*(3456*k^3)^4) := h₂
      _ < 2*2^k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(k+1) := by rw [pow_succ,mul_comm]

private theorem squarefree_sigma_two_pow {m : ℕ} (hm : Squarefree m) (hmo : Odd m) :
    2^m.primeFactors.card ∣ σ 1 m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hm.ne_zero rfl).elim
  | one => simp
  | prime_pow r e hr he =>
    have he1 : e=1 := by
      have h := hm.natFactorization_le_one r
      rw [Nat.factorization_pow_self hr] at h
      omega
    subst e
    rw [pow_one] at hmo ⊢
    rw [hr.primeFactors,Finset.card_singleton,pow_one,
      show σ 1 r=r+1 by simpa using sigma_one_apply_prime_pow (i:=1) hr]
    have h := Nat.odd_iff.mp hmo
    omega
  | coprime a b ha hb hc iha ihb =>
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp hmo
    have hd₁ := iha (Squarefree.squarefree_of_dvd (dvd_mul_right a b) hm) hoa
    have hd₂ := ihb (Squarefree.squarefree_of_dvd (dvd_mul_left b a) hm) hob
    rw [Nat.primeFactors_mul (by omega) (by omega),Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      pow_add,isMultiplicative_sigma.map_mul_of_coprime hc]
    exact mul_dvd_mul hd₁ hd₂

private theorem odd_totient_two_pow {m : ℕ} (hm : Odd m) : 2^m.primeFactors.card ∣ m.totient := by
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  rw [Nat.totient_eq_prod_factorization hm0,Finsupp.prod,Nat.support_factorization,←Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro r hr
  obtain ⟨j,hj⟩ := (Nat.mem_primeFactors.mp hr).2.1
  have hodd := Nat.odd_iff.mp (Nat.odd_mul.mp (hj ▸ hm)).1
  exact dvd_mul_of_dvd_right (show 2 ∣ r-1 by omega) _

private theorem pow_two_divides_jump_polynomial {p q m k : ℕ} {δ : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hφ : (m.totient:ℤ)=((p^2*q).totient:ℤ)+δ) (hσ : (σ 1 m:ℤ)=(σ 1 (p^2*q):ℤ)+δ)
    (hmdφ : 2^k∣m.totient) (hmdσ : 2^k∣σ 1 m) :
    (2:ℤ)^k ∣ 2*(p:ℤ)*((p:ℤ)^3-1)-δ*(2*p+1) := by
  have hcop := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  have hp1 := hp.one_lt.le
  have hq1 := hq.one_lt.le
  have hφn : ((p^2*q).totient:ℤ)=(p:ℤ)*(p-1)*(q-1) := by
    rw [Nat.totient_mul hcop, show (p^2).totient=p*(p-1) by simpa using Nat.totient_prime_pow_succ hp 1,
      Nat.totient_prime hq]
    push_cast [hp1,hq1]
    rfl
  have hσn : (σ 1 (p^2*q):ℤ)=((p:ℤ)^2+p+1)*(q+1) := by
    have hsQ : σ 1 q=q+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hq
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,hsQ,sigma_one_apply_prime_pow hp]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast
    ring
  have hh₁ : (2:ℤ)^k∣(m.totient:ℤ) := by exact_mod_cast hmdφ
  have hh₂ : (2:ℤ)^k∣(σ 1 m:ℤ) := by exact_mod_cast hmdσ
  have ht := dvd_sub (dvd_mul_of_dvd_right hh₂ ((p:ℤ)*(p-1)))
    (dvd_mul_of_dvd_right hh₁ ((p:ℤ)^2+p+1))
  have he : (p:ℤ)*(p-1)*(σ 1 m:ℤ)-((p:ℤ)^2+p+1)*(m.totient:ℤ)
      =2*(p:ℤ)*((p:ℤ)^3-1)-δ*(2*p+1) := by rw [hφ,hσ,hφn,hσn]; ring
  rwa [he] at ht


/-- If the partner has exactly one repeated square, the singleton count and p are bounded. -/
theorem one_square_partner_finite {p q r b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hp5 : 5≤p)
    (hrp : p+4≤r) (hb : Squarefree b) (hbo : Odd b) (hb1 : 1<b) (hc : r.Coprime b)
    (hbig : (p+2)^5≤r^2*b) (hg : p^2*q+12=r^2*b ∨ r^2*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*b=(r^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*b=σ 1 (r^2*b)+p^2*q) :
    b.primeFactors.card≤133 ∧ p≤3456*b.primeFactors.card^3 := by
  let k := b.primeFactors.card
  let m := r^2*b
  have hbound := one_square_partner_large_prime_bound hp hq hr hpq hp5 hrp hb hb1 hc hbig hg hphi hsigma
  refine ⟨?_,hbound⟩
  by_contra! hK
  have hφ : 2^k∣m.totient := by
    rw [show m=r^2*b by rfl,Nat.totient_mul (hc.pow_left 2)]
    exact dvd_mul_of_dvd_right (odd_totient_two_pow hbo) _
  have hσ : 2^k∣σ 1 m := by
    rw [show m=r^2*b by rfl,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2)]
    exact dvd_mul_of_dvd_right (squarefree_sigma_two_pow hb hbo) _
  have hT := congrArg (fun a : ℕ => (a:ℤ)) hphi
  have hS := congrArg (fun a : ℕ => (a:ℤ)) hsigma
  push_cast at hT hS
  have core (δ : ℤ) (hδ₁ : -12≤δ) (hδ₂ : δ≤12) (he : (m:ℤ)=(p:ℤ)^2*q+δ) : False := by
    let f := 2*(p:ℤ)*((p:ℤ)^3-1)-δ*(2*p+1)
    have hD : (2:ℤ)^k∣f := pow_two_divides_jump_polynomial hp hq hpq (by dsimp [m] at he ⊢; linarith)
      (by dsimp [m] at he ⊢; linarith) hφ hσ
    have hpZ : (5:ℤ)≤p := by exact_mod_cast hp5
    have hP : (125:ℤ)≤(p:ℤ)^3 := by
      have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) hpZ 3
      norm_num at h
      exact h
    have hPr := mul_le_mul_of_nonneg_left hP (show (0:ℤ)≤p by omega)
    have hU := mul_le_mul_of_nonneg_right hδ₂ (show (0:ℤ)≤2*(p:ℤ)+1 by omega)
    have hL := mul_le_mul_of_nonneg_right hδ₁ (show (0:ℤ)≤2*(p:ℤ)+1 by omega)
    have hf0 : 0<f := by dsimp [f]; nlinarith only [hPr,hU,hpZ]
    have hfU : f≤3*(p:ℤ)^4 := by dsimp [f]; nlinarith only [hPr,hL,hpZ]
    have hf := (Int.le_of_dvd hf0 hD).trans hfU
    have hfN : 2^k≤3*p^4 := by exact_mod_cast hf
    have hpB := Nat.mul_le_mul_left 3 (pow_le_pow_left' hbound 4)
    exact (not_lt_of_ge (hfN.trans hpB)) (pow_two_dominates_factor_count (by omega))
  rcases hg with hg|hg
  · exact core 12 (by decide) (by decide) (by exact_mod_cast hg.symm)
  · have hh : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast hg
    exact core (-12) (by decide) (by decide) (by linarith)
private theorem pow_two_divides_jump_polynomial_strong {p q m k : ℕ} {δ : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpo : Odd p)
    (hφ : (m.totient:ℤ)=((p^2*q).totient:ℤ)+δ) (hσ : (σ 1 m:ℤ)=(σ 1 (p^2*q):ℤ)+δ)
    (hmdφ : 2^(k+1)∣m.totient) (hmdσ : 2^k∣σ 1 m) :
    (2:ℤ)^(k+1) ∣ 2*(p:ℤ)*((p:ℤ)^3-1)-δ*(2*p+1) := by
  have hcop := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  have hp1 := hp.one_lt.le
  have hq1 := hq.one_lt.le
  have hφn : ((p^2*q).totient:ℤ)=(p:ℤ)*(p-1)*(q-1) := by
    rw [Nat.totient_mul hcop, show (p^2).totient=p*(p-1) by simpa using Nat.totient_prime_pow_succ hp 1,
      Nat.totient_prime hq]
    push_cast [hp1,hq1]
    rfl
  have hσn : (σ 1 (p^2*q):ℤ)=((p:ℤ)^2+p+1)*(q+1) := by
    have hsQ : σ 1 q=q+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hq
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,hsQ,sigma_one_apply_prime_pow hp]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    push_cast
    ring
  have hh₁ : (2:ℤ)^(k+1)∣(m.totient:ℤ) := by exact_mod_cast hmdφ
  have hh₂ : (2:ℤ)^k∣(σ 1 m:ℤ) := by exact_mod_cast hmdσ
  obtain ⟨b,hb⟩ := hpo
  have hEven : (2:ℤ)∣(p:ℤ)*((p:ℤ)-1) := by
    have hbZ : (p:ℤ)=2*(b:ℤ)+1 := by exact_mod_cast hb
    refine dvd_mul_of_dvd_right (show (2:ℤ)∣(p:ℤ)-1 from ⟨(b:ℤ),by linarith⟩) _
  have hProd := mul_dvd_mul hh₂ hEven
  rw [←pow_succ] at hProd
  rw [mul_comm] at hProd
  have ht := dvd_sub hProd (dvd_mul_of_dvd_right hh₁ ((p:ℤ)^2+p+1))
  have he : (p:ℤ)*(p-1)*(σ 1 m:ℤ)-((p:ℤ)^2+p+1)*(m.totient:ℤ)
      =2*(p:ℤ)*((p:ℤ)^3-1)-δ*(2*p+1) := by rw [hφ,hσ,hφn,hσn]; ring
  rwa [he] at ht


private def cofactorCut (p r k : ℕ) : Prop :=
  (3:ℚ)/4*(1/(p:ℚ)-1/(r:ℚ))^2*(1-(1/(r:ℚ))^3) ≤
    k*((1/(p:ℚ))^3+3*(1/(p:ℚ))^6-(1/(r:ℚ))^3)

private instance (p r k : ℕ) : Decidable (cofactorCut p r k) := inferInstanceAs (Decidable (_ ≤ _))

private theorem cofactorCut_le {p r k l : ℕ} (h : cofactorCut p r k)
    (hp : 0<p) (hr : p≤r) (hk : k≤l) : cofactorCut p r l := by
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp
  have hr0 : (p:ℚ)≤r := by exact_mod_cast hr
  have he := one_div_le_one_div_of_le hp0 hr0
  have h₃ := pow_le_pow_left₀ (show 0≤1/(r:ℚ) by positivity) he 3
  have hmul := mul_le_mul_of_nonneg_right (show (k:ℚ)≤l by exact_mod_cast hk)
    (show 0≤(1/(p:ℚ))^3+3*(1/(p:ℚ))^6-(1/(r:ℚ))^3 by linarith only [h₃,show 0≤(1/(p:ℚ))^6 by positivity])
  exact h.trans hmul

private theorem cofactorCut_of_partner {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hp5 : 5≤p) (hrp : p+2≤r) (hb : Squarefree b) (hc : r.Coprime b)
    (hbig : (p+2)^5≤r^2*b) (hg : p^2*q+12=r^2*b ∨ r^2*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*b=(r^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*b=σ 1 (r^2*b)+p^2*q) :
    cofactorCut p r b.primeFactors.card := by
  let x : ℚ := 1/(p:ℚ)
  let y : ℚ := 1/(r:ℚ)
  let d := 1-phiRatio b
  let A := phiRatio b
  let F := 1-phiRatio b*sigmaRatio b
  let k : ℚ := b.primeFactors.card
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hy : 0≤y := by dsimp [y]; positivity
  have hrP : (p:ℚ)≤r := by exact_mod_cast (show p≤r by omega)
  have hyx : y≤x := one_div_le_one_div_of_le hp0 hrP
  have hy1 : y≤1 := by
    have hh : (1:ℚ)≤r := by exact_mod_cast hr.one_lt.le
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hh).trans_eq (by norm_num)
  have hy3 := pow_le_pow_left₀ hy hy1 3
  have hY : 0≤1-y^3 := by linarith
  have ht : phiRatio (r^2*b)=(1-y)*phiRatio b := by
    rw [phiRatio_mul (hc.pow_left 2),show phiRatio (r^2)=1-y from phiRatio_prime_pow (k:=1) hr]
  have hσ := sigmaRatio_mul (hc.pow_left 2)
  have he : 1-phiRatio (r^2)*sigmaRatio (r^2)=y^3 := by
    convert prime_pow_error (k:=1) hr using 1
    dsimp [y]
    rw [div_pow]
    norm_num
  obtain ⟨h₁,h₂,h₃⟩ := square_prime_gap_ratios hp hq hpq hp5 hbig hg hphi hsigma
  have hd : x-y≤d := by
    rw [ht] at h₁
    nlinarith only [h₁,mul_nonneg hy (sub_nonneg.mpr (phiRatio_le_one b))]
  have hA : 3/4≤A := by
    rw [ht] at h₂
    nlinarith only [h₂,mul_nonneg hy (phiRatio_nonneg b)]
  have hE : 1-phiRatio (r^2*b)*sigmaRatio (r^2*b)=y^3+(1-y^3)*F := by
    rw [phiRatio_mul (hc.pow_left 2),hσ]
    linear_combination (phiRatio b*sigmaRatio b)*he
  have hFC : A*d^2≤k*F := squarefree_cofactor_error hb
  have hD := pow_le_pow_left₀ (sub_nonneg.mpr hyx) hd 2
  have hA0 : 0≤A := phiRatio_nonneg b
  have hb₁ := mul_le_mul_of_nonneg_left hD hA0
  have hb₂ := mul_le_mul_of_nonneg_right hA (sq_nonneg (x-y))
  have hh := hb₂.trans (hb₁.trans hFC)
  have hmul := mul_le_mul_of_nonneg_right hh hY
  have hU : (1-y^3)*F≤x^3+3*x^6-y^3 := by linarith only [hE,h₃]
  have hK := mul_le_mul_of_nonneg_left hU (show 0≤k by positivity)
  change (3:ℚ)/4*(x-y)^2*(1-y^3)≤k*(x^3+3*x^6-y^3)
  nlinarith only [hmul,hK]

private def signedNat (neg : Bool) (a b : ℕ) := if neg then a-b else a+b
private def repeatedPoly (neg : Bool) (p : ℕ) := signedNat (!neg) (p^3-p^2) 12
private def gapPoly (neg : Bool) (h : ℕ) := signedNat neg (h^2*(h+1)) 12
private def jumpPoly (neg : Bool) (p : ℕ) := signedNat (!neg) (2*p*(p^3-1)) (12*(2*p+1))

private def pairCheck (neg : Bool) (p r : ℕ) : Bool :=
  decide (5≤p ∧ p%4=3 ∧ p+4≤r) &&
    decide (2^(max 3 ((min (r-p) p+11)/12)) ∣ jumpPoly neg p) && decide p.Prime

private def pairChoices (neg : Bool) : List (ℕ×ℕ) :=
  ((((List.range 1597).filter fun p => decide (5≤p ∧ p%4=3) && decide (2^(max 3 ((p+11)/12)) ∣ jumpPoly neg p)).flatMap fun p => (repeatedPoly neg p).primeFactorsList.map fun r => (p,r)) ++
    ((List.range' 4 179 2).flatMap fun h => (gapPoly neg h).primeFactorsList.map fun r => (r-h,r))).filter
      (fun (p,r) => pairCheck neg p r)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairChoices_false : (pairChoices false).eraseDups =
  [(7,47),(11,599),(19,23),(19,47),(23,5813),(31,1601),(47,1373),(71,373),(239,257)] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairChoices_true : (pairChoices true).eraseDups =
  [(7,17),(11,47),(19,31),(23,233),(43,863),(59,331),(47,61),(67,113),(571,631)] := by decide +kernel

private def jumpZ (neg : Bool) (p : ℤ) : ℤ :=
  if neg then 2*p*(p^3-1)+12*(2*p+1) else 2*p*(p^3-1)-12*(2*p+1)

private theorem jumpZ_congr (neg : Bool) {n a b : ℤ} (h : Int.ModEq n a b) :
    Int.ModEq n (jumpZ neg a) (jumpZ neg b) := by
  have h₀ := ((Int.ModEq.refl (2:ℤ)).mul h).mul ((h.pow 3).sub (Int.ModEq.refl 1))
  have h₁ := (Int.ModEq.refl (12:ℤ)).mul (((Int.ModEq.refl (2:ℤ)).mul h).add (Int.ModEq.refl 1))
  cases neg
  · exact h₀.sub h₁
  · exact h₀.add h₁

private def roots (neg : Bool) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => ((roots neg k).flatMap fun a => [a,a+2^k]).filter
      (fun a => decide ((2:ℤ)^(k+1) ∣ jumpZ neg a))

private theorem mod_mem_roots (neg : Bool) (k p : ℕ) (hp : (2:ℤ)^k∣jumpZ neg p) :
    p%2^k∈roots neg k := by
  have hmod : Int.ModEq ((2:ℤ)^k) ((p%2^k:ℕ):ℤ) (p:ℤ) := by
    exact_mod_cast Int.mod_modEq (p:ℤ) ((2:ℤ)^k)
  induction k with
  | zero => simp [roots,Nat.mod_one]
  | succ k ih =>
    rw [roots,List.mem_filter,decide_eq_true_eq]
    refine ⟨?_,(jumpZ_congr neg hmod).dvd_iff.mpr hp⟩
    have hk := (pow_dvd_pow (2:ℤ) (by omega : k≤k+1)).trans hp
    have hm := ih hk (by exact_mod_cast Int.mod_modEq (p:ℤ) ((2:ℤ)^k))
    apply List.mem_flatMap.mpr
    refine ⟨p%2^k,hm,?_⟩
    rw [Nat.mod_pow_succ]
    have he := Nat.mod_lt (p/2^k) (by decide : 0<2)
    have h : p/2^k%2=0 ∨ p/2^k%2=1 := by omega
    rcases h with h|h <;> simp [h]


private def highChoices (neg : Bool) : List (ℕ×ℕ) :=
  ((List.range' 361 1236).flatMap fun h => (roots neg 30).flatMap fun a =>
    (List.range 4).filterMap fun j =>
      let p := a + 2^30*j
      if p%4=3 ∧ p+h ∣ gapPoly neg h then some (p,p+h) else none)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem highChoices_empty (neg : Bool) : highChoices neg = [] := by
  cases neg <;> decide +kernel

private theorem no_high_gap_candidate (neg : Bool) {p h : ℕ}
    (hp4 : p%4=3) (hh : 361≤h) (hu : h≤1596) (hd : p+h∣gapPoly neg h)
    (hpdiv : (2:ℤ)^30∣jumpZ neg p) : False := by
  have hpos : 0<gapPoly neg h := by
    have hq : 361^2≤h^2 := pow_le_pow_left' hh 2
    have h₁ := Nat.mul_le_mul_right (h+1) hq
    have h₂ := Nat.mul_le_mul_left (361^2) (show 1≤h+1 by omega)
    cases neg <;> simp [gapPoly,signedNat] <;> omega
  have hgap := Nat.le_of_dvd hpos hd
  have hbig : gapPoly neg h<4*2^30 := by
    have hP := Nat.mul_le_mul (pow_le_pow_left' hu 2) (show h+1≤1597 by omega)
    cases neg <;> simp [gapPoly,signedNat] <;> omega
  have hpB : p<4*2^30 := by omega
  have hm := mod_mem_roots neg 30 p hpdiv
  have hj : p/2^30∈List.range 4 := List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr hpB)
  have hb : h∈List.range' 361 1236 := List.mem_range'.mpr ⟨h-361,by omega,by omega⟩
  have he := Nat.mod_add_div p (2^30)
  have hpM : (p,p+h) ∈ highChoices neg := by
    apply List.mem_flatMap.mpr
    refine ⟨h,hb,List.mem_flatMap.mpr ⟨p%2^30,hm,List.mem_filterMap.mpr ⟨p/2^30,hj,?_⟩⟩⟩
    let f (x : ℕ) : Option (ℕ×ℕ) := if x%4=3 ∧ x+h ∣ gapPoly neg h then some (x,x+h) else none
    change f (p%2^30+2^30*(p/2^30))=some (p,p+h)
    rw [he]
    exact if_pos ⟨hp4,hd⟩
  simp only [highChoices_empty,List.not_mem_nil] at hpM

private def signGap (neg : Bool) : ℤ := if neg then -12 else 12

private theorem signedNat_cast (neg : Bool) (a b : ℕ) (h : b≤a) :
    (signedNat neg a b:ℤ)=if neg then (a:ℤ)-b else (a:ℤ)+b := by
  cases neg <;> simp [signedNat,Nat.cast_sub h]

private theorem jumpPoly_cast (neg : Bool) {p : ℕ} (hp : 5≤p) :
    (jumpPoly neg p:ℤ)=jumpZ neg p := by
  have hp3 : 125≤p^3 := pow_le_pow_left' hp 3
  have hh := Nat.mul_le_mul_left (2*p) (show 124≤p^3-1 by omega)
  have h₁ : 12*(2*p+1)≤2*p*(p^3-1) := by omega
  rw [jumpPoly,signedNat_cast _ _ _ h₁]
  push_cast [show 1≤p^3 by omega]
  cases neg <;> rfl

private theorem gapPoly_cast (neg : Bool) {h : ℕ} (hh : 4≤h) :
    (gapPoly neg h:ℤ)=(h:ℤ)^2*((h:ℤ)+1)+signGap neg := by
  have h₂ : 16≤h^2 := pow_le_pow_left' hh 2
  have h₃ := Nat.mul_le_mul_right (h+1) h₂
  rw [gapPoly,signedNat_cast _ _ _ (by omega)]
  push_cast
  cases neg <;> simp [signGap,sub_eq_add_neg]

private theorem repeatedPoly_cast (neg : Bool) {p : ℕ} (hp : 5≤p) :
    (repeatedPoly neg p:ℤ)=(p:ℤ)^3-(p:ℤ)^2-signGap neg := by
  have hp2 : 25≤p^2 := pow_le_pow_left' hp 2
  have hP := Nat.mul_le_mul_left (p^2) hp
  have he : p^3=p^2*p := by ring
  have h₁ : p^2+12≤p^3 := by omega
  rw [repeatedPoly,signedNat_cast _ _ _ (by omega)]
  push_cast [show p^2≤p^3 by omega]
  cases neg <;> simp [signGap,sub_eq_add_neg] <;> ring

private theorem repeated_choice_coverage (neg : Bool) {p r k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hp5 : 5≤p) (hp4 : p%4=3) (hrp : p+4≤r)
    (hk : 3≤k) (hK : k≤133) (hgap : min (r-p) p≤12*k)
    (hdJ : (2:ℤ)^k∣jumpZ neg p)
    (hdR : (r:ℤ)∣(p:ℤ)^3-(p:ℤ)^2-signGap neg)
    (hdG : (r:ℤ)∣((r:ℤ)-p)^2*((r:ℤ)-p+1)+signGap neg) :
    (p,r)∈(pairChoices neg).eraseDups := by
  have hJ : 2^k∣jumpPoly neg p := by
    rw [←jumpPoly_cast neg hp5] at hdJ
    exact_mod_cast hdJ
  let h := r-p
  have hh : 4≤h := by dsimp [h]; omega
  have hR : r∣repeatedPoly neg p := by
    rw [←repeatedPoly_cast neg hp5] at hdR
    exact_mod_cast hdR
  have hG : r∣gapPoly neg h := by
    have he : (h:ℤ)=(r:ℤ)-p := Nat.cast_sub (by omega)
    rw [←he,←gapPoly_cast neg hh] at hdG
    exact_mod_cast hdG
  have hCheck : pairCheck neg p r = true := by
    have he : max 3 ((min (r-p) p+11)/12)≤k := by omega
    have hd := (pow_dvd_pow 2 he).trans hJ
    simp [pairCheck,hp5,hp4,hrp,hd,hp]
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_append.mpr ?_,hCheck⟩
  by_cases hP : p≤12*k
  · left
    apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
    · have he : max 3 ((p+11)/12)≤k := by omega
      have hd := (pow_dvd_pow 2 he).trans hJ
      simp [hp5,hp4,hd]
    · apply List.mem_map.mpr
      have hpR : repeatedPoly neg p ≠ 0 := by
        have hp2 : 25≤p^2 := pow_le_pow_left' hp5 2
        have h₁ := Nat.mul_le_mul_left (p^2) hp5
        have he : p^3=p^2*p := by ring
        cases neg <;> simp [repeatedPoly,signedNat] <;> omega
      exact ⟨r,(Nat.mem_primeFactorsList hpR).mpr ⟨hr,hR⟩,rfl⟩
  · right
    have hgap' : h≤12*k := by dsimp [h]; omega
    have h360 : h≤360 := by
      by_contra! hx
      have h₁ : 30≤k := by omega
      have h₂ := (pow_dvd_pow (2:ℤ) h₁).trans hdJ
      have he : p+h=r := by dsimp [h]; omega
      exact no_high_gap_candidate neg hp4 (by omega) (by omega) (he ▸ hG) h₂
    have hOdd : h%2=0 := by
      have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have hro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      dsimp [h]
      omega
    apply List.mem_flatMap.mpr
    refine ⟨h,List.mem_range'.mpr ⟨(h-4)/2,by omega,by omega⟩,?_⟩
    apply List.mem_map.mpr
    have h0 : gapPoly neg h ≠ 0 := by
      have h₂ : 16≤h^2 := pow_le_pow_left' hh 2
      have h₃ := Nat.mul_le_mul_right (h+1) h₂
      cases neg <;> simp [gapPoly,signedNat] <;> omega
    exact ⟨r,(Nat.mem_primeFactorsList h0).mpr ⟨hr,hG⟩,by dsimp [h]; congr 1; omega⟩

private def chosenSizes (neg : Bool) (pairs : List (ℕ×ℕ)) : List (ℕ×ℕ×ℕ) :=
  pairs.flatMap fun (p,r) => ((List.range' 3 131).filterMap fun k =>
    if (2:ℤ)^(k+1) ∣ jumpZ neg p then
      if cofactorCut p r k then some (p,r,k) else none
    else none)


private def lowerPairs : List (ℕ×ℕ) := [(7,17),(11,47),(19,31),(23,233),(43,863),(59,331),(47,61),(67,113),(571,631)]
private def upperPairs : List (ℕ×ℕ) := [(7,47),(11,599),(19,23),(19,47),(23,5813),(31,1601),(47,1373),(71,373),(239,257)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sizes_upper : chosenSizes false upperPairs = [(7,47,4),(7,47,5),(7,47,6),(7,47,7),(7,47,8)] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sizes_lower : chosenSizes true lowerPairs = [(19,31,3)] := by decide +kernel

private theorem chosenSizes_mem (neg : Bool) {p r k : ℕ} {ps : List (ℕ×ℕ)} (hp : (p,r)∈ps)
    (hk : 3≤k) (hK : k≤133) (hd : (2:ℤ)^(k+1)∣jumpZ neg p) (hc : cofactorCut p r k) :
    (p,r,k) ∈ chosenSizes neg ps := by
  apply List.mem_flatMap.mpr
  refine ⟨(p,r),hp,List.mem_filterMap.mpr ⟨k,List.mem_range'.mpr ⟨k-3,by omega,by omega⟩,?_⟩⟩
  simp [hd,hc]

private theorem jumpZ_mod4 (neg : Bool) {p : ℕ} (hp : Odd p) (hd : (8:ℤ) ∣ jumpZ neg p) : p%4=3 := by
  have hodd := Nat.odd_iff.mp hp
  by_contra! h
  have h₁ : p%4=1 := by omega
  let t := p/4
  have hP : (p:ℤ)=4*(t:ℤ)+1 := by
    have ha : p=4*t+1 := by dsimp [t]; omega
    exact_mod_cast ha
  obtain ⟨b,hb⟩ := hd
  rw [hP] at hb
  cases neg
  · have he : jumpZ false (4*(t:ℤ)+1)=8*(64*(t:ℤ)^4+64*t^3+24*t^2-9*t)-36 := by unfold jumpZ; simp; ring
    rw [he] at hb
    omega
  · have he : jumpZ true (4*(t:ℤ)+1)=8*(64*(t:ℤ)^4+64*t^3+24*t^2+15*t)+36 := by unfold jumpZ; simp; ring
    rw [he] at hb
    omega

set_option maxRecDepth 100000 in
private theorem repeat_square_partition {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : Odd p) (hro : Odd r) (hpq : p≠q) (hp5 : 5≤p) (hrp : p+4≤r)
    (hb : Squarefree b) (hbo : Odd b) (hk : 3≤b.primeFactors.card) (hc : r.Coprime b)
    (hbig : (p+2)^5≤r^2*b) (hg : p^2*q+12=r^2*b ∨ r^2*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*b=(r^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*b=σ 1 (r^2*b)+p^2*q) :
    (p=7 ∧ r=47 ∧ p^2*q+12=r^2*b ∧ 4≤b.primeFactors.card ∧ b.primeFactors.card≤8) ∨
    (p=19 ∧ r=31 ∧ r^2*b+12=p^2*q ∧ b.primeFactors.card=3) := by
  let k := b.primeFactors.card
  let m := r^2*b
  have hb1 : 1<b := by
    have h := Finset.card_pos.mp (by omega : 0<b.primeFactors.card)
    exact Nat.nonempty_primeFactors.mp h
  obtain ⟨hK,_⟩ := one_square_partner_finite hp hq hr hpq hp5 hrp hb hbo hb1 hc hbig hg hphi hsigma
  have hGap := one_square_partner_min_gap hp hq hr hpq hp5 (by omega) hb hc hbig hg hphi hsigma
  have hCut := cofactorCut_of_partner hp hq hr hpq hp5 (by omega) hb hc hbig hg hphi hsigma
  have hRφ : (r^2).totient=r*(r-1) := by simpa using Nat.totient_prime_pow_succ hr 1
  have hR : r∣m := dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2≠0)) _
  have hT : r∣m.totient := by
    rw [show m=r^2*b by rfl,Nat.totient_mul (hc.pow_left 2),hRφ]
    exact dvd_mul_of_dvd_left (dvd_mul_right r (r-1)) _
  have hT2 : 2^(k+1) ∣ m.totient := by
    rw [show m=r^2*b by rfl,Nat.totient_mul (hc.pow_left 2),hRφ,pow_succ,mul_comm (2^k)]
    have hEven : 2∣r-1 := by have := Nat.odd_iff.mp hro; omega
    exact mul_dvd_mul (dvd_mul_of_dvd_right hEven _) (odd_totient_two_pow hbo)
  have hS2 : 2^k∣σ 1 m := by
    rw [show m=r^2*b by rfl,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2)]
    exact dvd_mul_of_dvd_right (squarefree_sigma_two_pow hb hbo) _
  have hφ := congrArg (fun a : ℕ => (a:ℤ)) hphi
  have hσ := congrArg (fun a : ℕ => (a:ℤ)) hsigma
  push_cast at hφ hσ
  have cover (neg : Bool) (he : (m:ℤ)=(p:ℤ)^2*q+signGap neg) :
      (p,r,k) ∈ chosenSizes neg (pairChoices neg).eraseDups := by
    have hJ := pow_two_divides_jump_polynomial_strong hp hq hpq hpo
      (by dsimp [m] at he ⊢; linarith) (by dsimp [m] at he ⊢; linarith) hT2 hS2
    have hJ' : (2:ℤ)^(k+1) ∣ jumpZ neg p := by cases neg <;> simpa [signGap,jumpZ] using hJ
    have hp4 := jumpZ_mod4 neg hpo ((pow_dvd_pow (2:ℤ) (show 3≤k+1 by omega)).trans hJ')
    have hG := repeated_prime_shift_divides hp hq hpq hR hT hphi (signGap neg) he
    have hR' : (r:ℤ)∣(p:ℤ)^3-(p:ℤ)^2-signGap neg := by
      have hf : ((p^2*q).totient:ℤ)=(p:ℤ)*((p:ℤ)-1)*((q:ℤ)-1) := by
        rw [Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),Nat.totient_prime hq,
          show (p^2).totient=p*(p-1) by simpa using Nat.totient_prime_pow_succ hp 1]
        push_cast [hp.one_lt.le,hq.one_lt.le]
        rfl
      have hh : ((p:ℤ)-1)*(m:ℤ)-(p:ℤ)*(m.totient:ℤ)=(p:ℤ)^3-(p:ℤ)^2-signGap neg := by
        have ht : ((p^2*q).totient:ℤ)+(m:ℤ)=(m.totient:ℤ)+(p:ℤ)^2*q := hφ
        linear_combination (p:ℤ)*ht-(p:ℤ)*hf-he
      rw [←hh]
      have hd₁ : (r:ℤ) ∣ (m:ℤ) := by exact_mod_cast hR
      have hd₂ : (r:ℤ) ∣ (m.totient:ℤ) := by exact_mod_cast hT
      exact dvd_sub (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _)
    have ha := repeated_choice_coverage neg hp hr hp5 hp4 hrp hk hK hGap
      ((pow_dvd_pow (2:ℤ) (Nat.le_succ k)).trans hJ') hR' hG
    exact chosenSizes_mem neg ha hk hK hJ' hCut
  rcases hg with hg|hg
  · have h := cover false (by change (r^2*b:ℕ) = (p:ℤ)^2*q+12; exact_mod_cast hg.symm)
    rw [pairChoices_false] at h
    change (p,r,k)∈chosenSizes false upperPairs at h
    rw [sizes_upper] at h
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
    left
    rcases h with h|h|h|h|h <;> exact ⟨h.1,h.2.1,hg,by omega,by omega⟩
  · have he : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast hg
    have h := cover true (by change (m:ℤ)=(p:ℤ)^2*q-12; linarith)
    rw [pairChoices_true] at h
    change (p,r,k)∈chosenSizes true lowerPairs at h
    rw [sizes_lower] at h
    simp only [List.mem_singleton,Prod.mk.injEq] at h
    exact Or.inr ⟨h.1,h.2.1,hg,h.2.2⟩

private theorem close_repeat_core (p q m t s δ : ℤ) (hp : 5≤p) (hm : (p+2)^5≤ m)
    (hd₂ : δ≤12)
    (hM : m=p^2*q+δ) (hT : t=p*(p-1)*(q-1)+δ) (hS : s=(p^2+p+1)*(q+1)+δ)
    (hCo : 2*(p+1)*((p+2)^2+(p+2)+1)*m ≤
      (p+2)*((p+2)^2+(p+2)+1)*t+(p+2)^2*(p+1)*s) : False := by
  let P := p-5
  have hP : 0≤P := by dsimp [P]; omega
  have hbound : 0 < (p+2)*(p^5+4*p^4+2*p^3-23*p^2-60*p-20) := by
    apply mul_pos (by omega)
    have he : p^5+4*p^4+2*p^3-23*p^2-60*p-20=P^5+29*P^4+332*P^3+1857*P^2+4985*P+4980 := by
      dsimp [P]
      ring
    rw [he]
    positivity
  have hδpos : 0≤p^3+4*p^2+2*p-4 := by
    have he : p^3+4*p^2+2*p-4=P^3+19*P^2+117*P+231 := by dsimp [P]; ring
    rw [he]
    positivity
  have hΔ := mul_le_mul_of_nonneg_right hd₂ hδpos
  have hml := mul_le_mul_of_nonneg_left hm (show 0≤2*p-4 by omega)
  have hNon := mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hCo)
  have hE : p^2*((p+2)*((p+2)^2+(p+2)+1)*t+(p+2)^2*(p+1)*s-
      2*(p+1)*((p+2)^2+(p+2)+1)*m) =
        δ*(p^3+4*p^2+2*p-4)-(2*p-4)*m+4*p^5+20*p^4+26*p^3+4*p^2 := by
    linear_combination p^2*(p+2)*((p+2)^2+(p+2)+1)*hT+p^2*(p+2)^2*(p+1)*hS+
      (2*p-4-2*p^2*(p+1)*((p+2)^2+(p+2)+1))*hM
  nlinarith only [hE,hNon,hΔ,hml,hbound]

private theorem combined_excess_nonneg {b : ℕ} (hb : b ≠ 0) : 2*b≤σ 1 b+b.totient := by
  have hmem : b∈b.divisors := Nat.mem_divisors.mpr ⟨dvd_refl b,hb⟩
  have hsum := Finset.sum_erase_add b.divisors (fun x => x) hmem
  have hφ := Finset.sum_erase_add b.divisors Nat.totient hmem
  rw [Nat.sum_totient] at hφ
  have hcomp : ∑ x ∈ b.divisors.erase b, x.totient ≤ ∑ x ∈ b.divisors.erase b, x :=
    Finset.sum_le_sum (fun i _ => Nat.totient_le i)
  rw [sigma_one_apply,←hsum]
  omega

/-- If all prime factors of the partner are at least p+2, the closest one cannot be repeated. -/
theorem no_close_repeated_prime {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp5 : 5≤p) (hr : (p+2).Prime) (hm : 5≤ m.primeFactorsList.length)
    (hmin : ∀ t∈m.primeFactorsList, p+2≤t)
    (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+m=σ 1 m+p^2*q) (hrep : (p+2)^2∣m) : False := by
  let r := p+2
  change r.Prime at hr
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hpro := List.prod_map_le_prod_map₀ (s:=m.primeFactorsList) (fun _ => r) id (fun _ _ => Nat.zero_le _) hmin
  have hmBig : r^5≤ m := (Nat.pow_le_pow_right (by omega : 0<r) hm).trans
    (by simpa [List.map_const,Nat.prod_primeFactorsList hm0] using hpro)
  obtain ⟨e,b,hn,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 r (by omega)
  have hb0 : b ≠ 0 := by rintro rfl; simp at he; contradiction
  have hcop : r.Coprime b := hr.coprime_iff_not_dvd.mpr hn
  have he2 : 2≤e := by
    have hd : r^2∣r^e := (hcop.pow_left 2).dvd_of_dvd_mul_right (he ▸ hrep)
    rw [hr.pow_dvd_iff_le_factorization (pow_ne_zero e hr.ne_zero),Nat.factorization_pow_self hr] at hd
    exact hd
  obtain ⟨k,rfl⟩ : ∃ k, e=k+2 := ⟨e-2,by omega⟩
  let v := r^k
  have ht : m.totient=r*v*(r-1)*b.totient := by
    rw [he,Nat.totient_mul (hcop.pow_left (k+2)),Nat.totient_prime_pow_succ hr (k+1)]
    rw [show r-1=p+1 by rfl]
    dsimp only [v]
    rw [pow_succ r k]
    ring
  have hs1 : v*(r^2+r+1)≤σ 1 (r^(k+2)) := by
    rw [sigma_one_apply_prime_pow hr,Finset.sum_range_succ,Finset.sum_range_succ]
    have h := Finset.single_le_sum (f := fun j => r^j) (fun j _ => Nat.zero_le (r^j))
      (Finset.mem_range.mpr (by omega : k<k+1))
    dsimp only [v]
    rw [pow_succ r (k+1),pow_succ r k]
    nlinarith only [h]
  have hs2 : v*(r^2+r+1)*σ 1 b≤σ 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k+2))]
    exact Nat.mul_le_mul_right _ hs1
  have hM : m=r^2*v*b := by rw [he,pow_add]; dsimp [v]; ring
  have hCo : 2*(r-1)*(r^2+r+1)*m ≤ r*(r^2+r+1)*m.totient+r^2*(r-1)*σ 1 m := by
    have h := Nat.mul_le_mul_left (r^2*v*(r-1)*(r^2+r+1)) (combined_excess_nonneg hb0)
    have hh := Nat.mul_le_mul_left (r^2*(r-1)) hs2
    nlinarith only [h,hh,ht,hM,congrArg (fun x => r*(r^2+r+1)*x) ht,congrArg (fun x => 2*(r-1)*(r^2+r+1)*x) hM]
  have hc := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  have hφ₀ : (p^2*q).totient=p*(p-1)*(q-1) := by
    rw [Nat.totient_mul hc, Nat.totient_prime hq,
      show (p^2).totient=p*(p-1) by simpa using Nat.totient_prime_pow_succ hp 1]
  have hσ₀ : σ 1 (p^2*q)=(p^2+p+1)*(q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq,sigma_one_apply_prime_pow hp]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    ring
  have hφZ : (p:ℤ)*(p-1)*(q-1)+m=(m.totient:ℤ)+(p:ℤ)^2*q := by
    rw [hφ₀] at hphi
    have hf := congrArg (fun x : ℕ => (x:ℤ)) hphi
    push_cast [hp.one_lt.le,hq.one_lt.le] at hf
    exact hf
  have hσZ : ((p:ℤ)^2+p+1)*((q:ℤ)+1)+m=(σ 1 m:ℤ)+(p:ℤ)^2*q := by
    rw [hσ₀] at hsigma
    exact_mod_cast hsigma
  have hCoZ : 2*((p:ℤ)+1)*(((p:ℤ)+2)^2+((p:ℤ)+2)+1)*m ≤
      ((p:ℤ)+2)*(((p:ℤ)+2)^2+((p:ℤ)+2)+1)*m.totient+((p:ℤ)+2)^2*((p:ℤ)+1)*(σ 1 m:ℤ) := by
    dsimp [r] at hCo
    exact_mod_cast hCo
  have hh (δ : ℤ) (hd₂ : δ≤12) (he : (m:ℤ)=(p:ℤ)^2*q+δ) : False :=
    close_repeat_core p q m m.totient (σ 1 m) δ (by exact_mod_cast hp5) (by exact_mod_cast hmBig)
      hd₂ he (by linarith) (by linarith) hCoZ
  rcases hg with h | h
  · exact hh 12 (by decide) (by exact_mod_cast h.symm)
  · have h' : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast h
    exact hh (-12) (by decide) (by linarith)

private def minusProd (l : List ℕ) : ℕ := (l.map fun r => r-1).prod
private def plusProd (l : List ℕ) : ℕ := (l.map fun r => r+1).prod


private theorem sqProducts {l : List ℕ} (hl : ∀ r ∈ l, 1≤r) :
    minusProd l≤l.prod ∧ l.prod≤plusProd l ∧ minusProd l*plusProd l≤l.prod^2 := by
  induction l with
  | nil => decide
  | cons r l ih =>
    have hr := hl r (by simp)
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun x hx => hl x (by simp [hx]))
    have h₄ : (r-1)*(r+1)≤r^2 := by
      rcases r with _|r
      · omega
      · simp only [Nat.add_sub_cancel]
        nlinarith
    simp only [minusProd, plusProd, List.map_cons, List.prod_cons] at h₁ h₂ h₃ ⊢
    refine ⟨Nat.mul_le_mul (Nat.sub_le _ _) h₁,Nat.mul_le_mul (by omega) h₂,?_⟩
    calc
      _ = (r-1)*(r+1)*((l.map fun x => x-1).prod*(l.map fun x => x+1).prod) := by ring
      _ ≤ r^2*l.prod^2 := Nat.mul_le_mul h₄ h₃
      _ = (r*l.prod)^2 := by ring

private theorem pow_le_list_prod (a : ℕ) {l : List ℕ} (hl : ∀ r ∈ l, a≤r) : a^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (hl r (by simp)) (ih (fun x hx => hl x (by simp [hx])))

private theorem sqProductGrowth {x : ℕ} {l : List ℕ} (hx : 1≤x) (hl : ∀ r ∈ l, x≤r) :
    x*l.prod ≤ x*minusProd l+l.length*l.prod ∧
    x*plusProd l ≤ x*l.prod+l.length*plusProd l := by
  induction l with
  | nil => simp [minusProd,plusProd]
  | cons r l ih =>
    have hr := hl r (by simp)
    have hl' : ∀ i ∈ l, x ≤ i := fun i hi => hl i (by simp [hi])
    obtain ⟨h₁,h₂⟩ := ih hl'
    obtain ⟨h₃,h₄,_⟩ := sqProducts (fun i hi => hx.trans (hl' i hi))
    have hr' : r=r-1+1 := by omega
    have h₅ := Nat.mul_le_mul_left (r-1) h₁
    have h₆ := Nat.mul_le_mul hr (le_refl l.prod)
    have h₇ := Nat.mul_le_mul_left (r+1) h₂
    have h₈ : x*l.prod ≤ (r+1)*plusProd l := Nat.mul_le_mul (by omega) h₄
    have h₉ := Nat.mul_le_mul_right (l.length*l.prod) (Nat.sub_le r 1)
    simp only [minusProd, plusProd, List.map_cons, List.prod_cons, List.length_cons] at h₅ h₇ h₈ ⊢
    constructor
    · nlinarith only [h₅,h₆,h₉,congrArg (fun y => x*y*l.prod) hr']
    · nlinarith only [h₇,h₈]

private structure JumpCoefficients where
  phiScale : ℕ
  phiSlope : ℕ
  phiOffset : ℕ
  sigmaScale : ℕ
  sigmaSlope : ℕ
  sigmaOffset : ℕ

def upperJump : JumpCoefficients := ⟨15134,13254,282,110593,125913,2697⟩
def lowerJump : JumpCoefficients := ⟨17670,17298,6510,358473,366141,137781⟩

private def cofactorPrimes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]

private def exactTail (f s a b c e : ℕ) : Bool :=
  let z : ℤ := (a:ℤ)*s-(b:ℤ)*f
  let w : ℤ := (f:ℤ)*e-(s:ℤ)*c-2*(f:ℤ)*s
  if z=0 then decide (w=0) else
    let X := w/z
    decide (z∣w ∧ 0<X ∧ (f:ℤ)∣(a:ℤ)*X+c)

private def fixedSearch (J : JumpCoefficients) (allowed : ℕ → Bool) (n f s low : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 =>
    let a := f-J.phiSlope*n
    let b := J.sigmaSlope*n-s
    if a=0 ∨ b=0 ∨ (f*s≤J.phiSlope*J.sigmaSlope*n^2 ∧
        J.sigmaSlope*J.phiOffset*low^2+J.phiOffset*J.sigmaOffset < J.phiSlope*J.sigmaOffset*low^2)
    then false else exactTail f s a b J.phiOffset J.sigmaOffset
  | k+3 =>
    let a := f-J.phiSlope*n
    let b := J.sigmaSlope*n-s
    if a=0 ∨ b=0 ∨ (f*s≤J.phiSlope*J.sigmaSlope*n^2 ∧
        J.sigmaSlope*J.phiOffset*low^(k+3)+J.phiOffset*J.sigmaOffset < J.phiSlope*J.sigmaOffset*low^(k+3))
    then false else
      let bound := min ((f*(k+3)-1)/a) ((J.sigmaSlope*n*(k+3)-1)/b)
      if 251<bound then true else
        cofactorPrimes.any fun r => if allowed r = true ∧ low≤r ∧ r≤bound ∧ f≤a*r+J.phiOffset ∧ s≤b*r+J.sigmaOffset then
          fixedSearch J allowed (n*r) (f*(r-1)) (s*(r+1)) (r+1) (k+2) else false


private theorem exactTail_complete {f s a b c e x y : ℕ} (hy : 0<y) (hx : 0<x)
    (hφ : (a:ℤ)*x*y+c=(f:ℤ)*((x:ℤ)+y-1))
    (hσ : (b:ℤ)*x*y+e=(s:ℤ)*((x:ℤ)+y+1)) : exactTail f s a b c e = true := by
  let z : ℤ := (a:ℤ)*s-(b:ℤ)*f
  let w : ℤ := (f:ℤ)*e-(s:ℤ)*c-2*(f:ℤ)*s
  have he : w=z*((x:ℤ)*y) := by dsimp [w,z]; linear_combination (f:ℤ)*hσ-(s:ℤ)*hφ
  change (if z=0 then decide (w=0) else decide (z∣w ∧ 0<w/z ∧ (f:ℤ)∣(a:ℤ)*(w/z)+c)) = true
  by_cases hz : z=0
  · simp [hz,he]
  · have hX := Int.ediv_eq_of_eq_mul_right hz he
    have hx' : 0<(x:ℤ) := by exact_mod_cast hx
    have hy' : 0<(y:ℤ) := by exact_mod_cast hy
    simp only [hz,if_false,decide_eq_true_eq,hX]
    exact ⟨⟨_,he⟩,mul_pos hx' hy',⟨(x:ℤ)+y-1,by rw [←mul_assoc,hφ]⟩⟩

private theorem cofactorPrime_mem {r : ℕ} (hr : r.Prime) (h₁ : 11≤r) (h₂ : r≤251) : r∈cofactorPrimes := by
  have h : cofactorPrimes = (List.range' 11 241).filter (fun x => decide x.Prime) := by decide +kernel
  rw [h,List.mem_filter,decide_eq_true_eq]
  exact ⟨List.mem_range'.mpr ⟨r-11,by omega,by omega⟩,hr⟩

private theorem fixed_prefix_positive {J : JumpCoefficients} {n f s r : ℕ} {l : List ℕ}
    (hf : J.phiOffset<f) (hs : J.sigmaOffset<s) (hr : 1≤r) (hl : ∀ x∈l, 1≤x)
    (hφ : J.phiSlope*(n*(r::l).prod)=f*minusProd (r::l)+J.phiOffset)
    (hσ : s*plusProd (r::l)=J.sigmaSlope*(n*(r::l).prod)+J.sigmaOffset) :
    J.phiSlope*n<f ∧ s<J.sigmaSlope*n := by
  obtain ⟨hT,hU,_⟩ := sqProducts hl
  have hp : 1≤l.prod := by simpa using pow_le_list_prod 1 hl
  have hφdrop : minusProd (r::l)+l.prod≤(r::l).prod := by
    have h := Nat.mul_le_mul_left (r-1) hT
    have he : r=r-1+1 := by omega
    simp only [minusProd,List.map_cons,List.prod_cons] at h ⊢
    nlinarith only [h,congrArg (fun x => x*l.prod) he]
  have hσrise : (r::l).prod+plusProd l≤plusProd (r::l) := by
    have h := Nat.mul_le_mul_left r hU
    simp only [plusProd,List.map_cons,List.prod_cons] at h ⊢
    nlinarith only [h]
  constructor
  · by_contra! h
    have h₁ := Nat.mul_le_mul_right (r::l).prod h
    have h₂ := Nat.mul_le_mul_left f hφdrop
    have h₃ := Nat.mul_le_mul_left f hp
    nlinarith only [hφ,h₁,h₂,h₃,hf]
  · by_contra! h
    have h₁ := Nat.mul_le_mul_right (r::l).prod h
    have h₂ := Nat.mul_le_mul_left s hσrise
    have h₃ := Nat.mul_le_mul_left s (hp.trans hU)
    nlinarith only [hσ,h₁,h₂,h₃,hs]

private theorem fixed_prefix_cross {J : JumpCoefficients} {n f s low : ℕ} {l : List ℕ}
    (hn : 1≤n) (hL : 1≤low) (hl : ∀ r ∈ l, low≤r)
    (hφ : J.phiSlope*(n*l.prod)=f*minusProd l+J.phiOffset)
    (hσ : s*plusProd l=J.sigmaSlope*(n*l.prod)+J.sigmaOffset)
    (hg : J.sigmaSlope*J.phiOffset*low^l.length+J.phiOffset*J.sigmaOffset < J.phiSlope*J.sigmaOffset*low^l.length) :
    J.phiSlope*J.sigmaSlope*n^2<f*s := by
  let M := J.phiSlope
  let V := J.sigmaSlope
  let C := J.phiOffset
  let E := J.sigmaOffset
  let N := n*l.prod
  have hm : low^l.length≤N := by
    have h := pow_le_list_prod low hl
    exact h.trans (by dsimp [N]; simpa using Nat.mul_le_mul_right l.prod hn)
  have hD : V*C < M*E := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (low^l.length) h
    change V*C*low^l.length+C*E<M*E*low^l.length at hg
    omega
  let d := M*E-V*C
  have hd : M*E=d+V*C := by dsimp [d]; omega
  have hm' := Nat.mul_le_mul_left d hm
  have hg' : C*E<d*low^l.length := by
    change V*C*low^l.length+C*E<M*E*low^l.length at hg
    nlinarith only [hg,congrArg (fun x => x*low^l.length) hd]
  have hFull : M*V*N^2 < (f*minusProd l)*(s*plusProd l) := by
    have hφZ : (f:ℤ)*(minusProd l:ℤ)=(M:ℤ)*N-C := by
      have h₁ : M*N=f*minusProd l+C := hφ
      zify at h₁
      linarith
    have hσZ : (s:ℤ)*(plusProd l:ℤ)=(V:ℤ)*N+E := by exact_mod_cast hσ
    have hE : (f:ℤ)*(minusProd l:ℤ)*((s:ℤ)*(plusProd l:ℤ)) =
        (M:ℤ)*V*(N:ℤ)^2+((M:ℤ)*E-(V:ℤ)*C)*(N:ℤ)-(C:ℤ)*E := by rw [hφZ,hσZ]; ring
    have hP : (C:ℤ)*E<(d:ℤ)*N := by exact_mod_cast hg'.trans_le hm'
    have hDZ : (M:ℤ)*E=(d:ℤ)+(V:ℤ)*C := by exact_mod_cast hd
    have hx := congrArg (fun x : ℤ => x*(N:ℤ)) hDZ
    exact_mod_cast (show (M:ℤ)*V*(N:ℤ)^2<(f:ℤ)*(minusProd l:ℤ)*((s:ℤ)*(plusProd l:ℤ)) by linarith only [hE,hP,hx])
  obtain ⟨_,_,hTU⟩ := sqProducts (fun r hr => hL.trans (hl r hr))
  by_contra! hbad
  change f*s≤M*V*n^2 at hbad
  have h := Nat.mul_le_mul hbad hTU
  dsimp [N] at hFull
  nlinarith only [hFull,h]

private theorem fixed_next_bounds {J : JumpCoefficients} {n f s r : ℕ} {l : List ℕ}
    (hr : 1≤r) (hl : ∀ x ∈ l, r≤x) (hA : J.phiSlope*n<f) (hB : s<J.sigmaSlope*n)
    (hc : 0<J.phiOffset) (he : 0<J.sigmaOffset)
    (hφ : J.phiSlope*(n*(r::l).prod)=f*minusProd (r::l)+J.phiOffset)
    (hσ : s*plusProd (r::l)=J.sigmaSlope*(n*(r::l).prod)+J.sigmaOffset) :
    r≤ min ((f*(r::l).length-1)/(f-J.phiSlope*n)) ((J.sigmaSlope*n*(r::l).length-1)/(J.sigmaSlope*n-s)) ∧
      f≤(f-J.phiSlope*n)*r+J.phiOffset ∧ s≤(J.sigmaSlope*n-s)*r+J.sigmaOffset := by
  let ll := r::l
  let a := f-J.phiSlope*n
  let b := J.sigmaSlope*n-s
  have hmin : ∀ x∈ll, r≤x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact hl x hx
  obtain ⟨h₁,h₂⟩ := sqProductGrowth hr hmin
  have ha : 0<a := by dsimp [a]; omega
  have hb : 0<b := by dsimp [b]; omega
  have hna : f=a+J.phiSlope*n := by dsimp [a]; omega
  have hnb : J.sigmaSlope*n=b+s := by dsimp [b]; omega
  have hmul₁ := Nat.mul_le_mul_left f h₁
  have hmul₂ := Nat.mul_le_mul_left (J.sigmaSlope*n) h₂
  have hφ' := congrArg (fun x => r*x) hφ
  have hσ' := congrArg (fun x => r*x) hσ
  have ha' := congrArg (fun x => r*x*ll.prod) hna
  have hb' := congrArg (fun x => r*x*plusProd ll) hnb
  have hs₁ : (a*r)*ll.prod < (f*ll.length)*ll.prod := by
    change r*(J.phiSlope*(n*ll.prod)) = _ at hφ'
    nlinarith only [hmul₁,hφ',ha',Nat.mul_pos (by omega : 0<r) hc]
  have hs₂ : (b*r)*plusProd ll < (J.sigmaSlope*n*ll.length)*plusProd ll := by
    change r*(s*plusProd ll) = r*(J.sigmaSlope*(n*ll.prod)+J.sigmaOffset) at hσ'
    nlinarith only [hmul₂,hσ',hb',Nat.mul_pos (by omega : 0<r) he]
  have hh₁ : a*r < f*ll.length := Nat.lt_of_mul_lt_mul_right hs₁
  have hh₂ : b*r < J.sigmaSlope*n*ll.length := Nat.lt_of_mul_lt_mul_right hs₂
  have hd₁ : r ≤ (f*ll.length-1)/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; omega)
  have hd₂ : r ≤ (J.sigmaSlope*n*ll.length-1)/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; omega)
  have hTail : ∀ x∈l, 1≤x := fun x hx => hr.trans (hl x hx)
  obtain ⟨hT,hS,_⟩ := sqProducts hTail
  have hprod : 1≤l.prod := by simpa using pow_le_list_prod 1 hTail
  have hp := Nat.mul_le_mul_left J.phiOffset hprod
  have hq := Nat.mul_le_mul_left J.sigmaOffset hprod
  have hg := Nat.mul_le_mul_left (f*(r-1)) hT
  have hh := Nat.mul_le_mul_left (s*(r+1)) hS
  have hR := congrArg (fun x => f*x*l.prod) (show r=r-1+1 by omega)
  change J.phiSlope*(n*(r*l.prod))=f*((r-1)*minusProd l)+J.phiOffset at hφ
  change s*((r+1)*plusProd l)=J.sigmaSlope*(n*(r*l.prod))+J.sigmaOffset at hσ
  have hφL : f*l.prod≤(a*r+J.phiOffset)*l.prod := by
    nlinarith only [hφ,hg,hp,hR,congrArg (fun x => x*r*l.prod) hna]
  have hσL : s*l.prod≤(b*r+J.sigmaOffset)*l.prod := by
    nlinarith only [hσ,hh,hq,congrArg (fun x => x*r*l.prod) hnb]
  exact ⟨le_min hd₁ hd₂,Nat.le_of_mul_le_mul_right hφL (by omega),Nat.le_of_mul_le_mul_right hσL (by omega)⟩

private theorem fixedSearch_complete (J : JumpCoefficients) (allowed : ℕ→Bool) (hc : 0<J.phiOffset) (he : 0<J.sigmaOffset)
    {n f s low : ℕ} {l : List ℕ} (hn : 1≤n) (hf : J.phiOffset<f) (hs : J.sigmaOffset<s)
    (hlow : 11≤low) (hl : ∀ r∈l, low≤r) (hp : ∀ r∈l, r.Prime)
    (hOK : ∀ r∈l, allowed r = true) (hord : l.Pairwise (·<·))
    (hφ : J.phiSlope*(n*l.prod)=f*minusProd l+J.phiOffset)
    (hσ : s*plusProd l=J.sigmaSlope*(n*l.prod)+J.sigmaOffset) :
    fixedSearch J allowed n f s low l.length = true := by
  induction l generalizing n f s low with
  | nil => rfl
  | cons r l ih =>
    have hr := hl r (by simp)
    have hr1 : 1≤r := by omega
    have hTail : ∀ x∈l, 1≤x := fun x hx => (by omega : 1≤low).trans (hl x (List.mem_cons_of_mem _ hx))
    obtain ⟨ha,hb⟩ := fixed_prefix_positive hf hs hr1 hTail hφ hσ
    have hcond : ¬ (f-J.phiSlope*n=0 ∨ J.sigmaSlope*n-s=0 ∨
        (f*s≤J.phiSlope*J.sigmaSlope*n^2 ∧ J.sigmaSlope*J.phiOffset*low^(r::l).length+J.phiOffset*J.sigmaOffset < J.phiSlope*J.sigmaOffset*low^(r::l).length)) := by
      rintro (h|h|⟨h₁,h₂⟩)
      · omega
      · omega
      · exact (not_lt_of_ge h₁) (fixed_prefix_cross hn (by omega) hl hφ hσ h₂)
    cases l with
    | nil => rfl
    | cons t l =>
      cases l with
      | nil =>
        have ht : 1≤t := hTail t (by simp)
        change fixedSearch J allowed n f s low 2 = true
        rw [show ([r,t]:List ℕ).length=2 by rfl] at hcond
        simp only [fixedSearch,if_neg hcond]
        have ia : (f:ℤ)=(f-J.phiSlope*n:ℕ)+(J.phiSlope:ℤ)*n := by
          exact_mod_cast (show f=f-J.phiSlope*n+J.phiSlope*n by omega)
        have ib : (J.sigmaSlope:ℤ)*n=(J.sigmaSlope*n-s:ℕ)+(s:ℤ) := by
          exact_mod_cast (show J.sigmaSlope*n=J.sigmaSlope*n-s+s by omega)
        have hzφ := congrArg (fun x : ℕ => (x:ℤ)) hφ
        have hzσ := congrArg (fun x : ℕ => (x:ℤ)) hσ
        simp only [minusProd,plusProd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hzφ hzσ
        push_cast [hr1,ht] at hzφ hzσ
        apply exactTail_complete (by omega : 0<t) (by omega : 0<r)
        · linear_combination -hzφ-(r:ℤ)*t*ia
        · linear_combination -hzσ-(r:ℤ)*t*ib
      | cons u l =>
        let tail := t::u::l
        have hs' := List.pairwise_cons.mp hord
        obtain ⟨hnext,hLf,hLs⟩ := fixed_next_bounds hr1 (fun x hx => (hs'.1 x hx).le) ha hb hc he hφ hσ
        let bound := min ((f*(r::tail).length-1)/(f-J.phiSlope*n))
          ((J.sigmaSlope*n*(r::tail).length-1)/(J.sigmaSlope*n-s))
        change r≤bound at hnext
        change (if _ then false else if 251<bound then true else cofactorPrimes.any _) = true
        rw [show (r::t::u::l).length=l.length+3 by rfl] at hcond
        rw [if_neg hcond]
        by_cases hbig : 251<bound
        · simp [hbig]
        · rw [if_neg hbig,List.any_eq_true]
          refine ⟨r,cofactorPrime_mem (hp r (by simp)) (by omega) (by omega),?_⟩
          rw [if_pos ⟨hOK r (by simp),hr,hnext,hLf,hLs⟩]
          apply ih (n:=n*r) (f:=f*(r-1)) (s:=s*(r+1)) (low:=r+1)
          · exact Nat.mul_pos (by omega) (by omega)
          · exact hf.trans_le (by simpa using Nat.mul_le_mul_left f (show 1≤r-1 by omega))
          · exact hs.trans_le (by simpa using Nat.mul_le_mul_left s (show 1≤r+1 by omega))
          · omega
          · exact fun x hx => Nat.succ_le_of_lt (hs'.1 x hx)
          · exact fun x hx => hp x (List.mem_cons_of_mem _ hx)
          · exact fun x hx => hOK x (List.mem_cons_of_mem _ hx)
          · exact hs'.2
          · simpa only [List.prod_cons,minusProd,List.map_cons,mul_assoc] using hφ
          · simpa only [List.prod_cons,plusProd,List.map_cons,mul_assoc] using hσ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_search_initial (k : ℕ) (hk : 4≤k) (hK : k≤7) :
    fixedSearch upperJump (fun _ => true) 1 upperJump.phiScale upperJump.sigmaScale 11 k=false := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lower_search_initial : fixedSearch lowerJump (fun _ => true) 1 lowerJump.phiScale lowerJump.sigmaScale 23 3=false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_search_eight {j : ℕ} (hj : j=1 ∨ j=3) :
    fixedSearch upperJump (fun r => decide (r%4=j)) 1 upperJump.phiScale upperJump.sigmaScale 11 8=false := by
  rcases hj with rfl|rfl <;> decide +kernel
private theorem prime_dvd_mem_list {r : ℕ} (hr : r.Prime) {l : List ℕ}
    (hl : ∀ t ∈ l, t.Prime) (hd : r∣l.prod) : r∈l := by
  induction l with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons t l ih =>
    rw [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with h | h
    · have ht := hl t (by simp)
      have he := ((Nat.dvd_prime ht).mp h).resolve_left hr.ne_one
      exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons.mpr (.inr (ih (fun t ht => hl t (by simp [ht])) h))

private theorem list_totient_sigma {l : List ℕ} (hd : l.Nodup) (hp : ∀ r ∈ l, r.Prime) :
    l.prod.totient=minusProd l ∧ σ 1 l.prod=plusProd l := by
  induction l with
  | nil => simp [minusProd,plusProd]
  | cons r l ih =>
    obtain ⟨hrl,hl⟩ := List.nodup_cons.mp hd
    have hr := hp r (by simp)
    have hpl : ∀ t ∈ l, t.Prime := fun t ht => hp t (by simp [ht])
    have hc := hr.coprime_iff_not_dvd.mpr (fun h => hrl (prime_dvd_mem_list hr hpl h))
    obtain ⟨hφ,hσ⟩ := ih hl hpl
    rw [List.prod_cons,Nat.totient_mul hc,Nat.totient_prime hr,hφ,
      isMultiplicative_sigma.map_mul_of_coprime hc,
      show σ 1 r=r+1 by simpa using sigma_one_apply_prime_pow (i:=1) hr,hσ]
    exact ⟨rfl,rfl⟩


private theorem two_pow_list_product {l : List ℕ} {f : ℕ→ℕ} (h : ∀ x ∈ l, 2∣f x) :
    2^l.length ∣ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    rw [mul_comm (2^l.length)]
    exact mul_dvd_mul (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem two_pow_succ_list_product {l : List ℕ} {f : ℕ→ℕ} (h : ∀ x ∈ l, 2∣f x)
    (h4 : ∃ x∈l, 4∣f x) : 2^(l.length+1) ∣ (l.map f).prod := by
  induction l with
  | nil => simp at h4
  | cons x l ih =>
    let htail : ∀ y∈l, 2∣f y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨y,hy,hy4⟩ := h4
    rcases List.mem_cons.mp hy with rfl|hy
    · simp only [List.length_cons,List.map_cons,List.prod_cons]
      rw [Nat.add_assoc,pow_add,mul_comm (2^l.length)]
      exact mul_dvd_mul hy4 (two_pow_list_product htail)
    · simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
      rw [mul_comm (2^(l.length)*2)]
      exact mul_dvd_mul (h x (by simp)) (ih htail ⟨y,hy,hy4⟩)

private theorem upper_eight_uniform {q b : ℕ} (hq : q.Prime) (hq7 : q≠7)
    (hb : Squarefree b) (hc : (47:ℕ).Coprime b) (hK : b.primeFactorsList.length=8)
    (hl : ∀ r∈b.primeFactorsList, 11≤r)
    (hg : 49*q+12=47^2*b)
    (hphi : (49*q).totient+47^2*b=(47^2*b).totient+49*q)
    (hsigma : σ 1 (49*q)+47^2*b=σ 1 (47^2*b)+49*q) :
    ∃ j, (j=1 ∨ j=3) ∧ ∀ r∈b.primeFactorsList, r%4=j := by
  let l := b.primeFactorsList
  let m : ℕ := 47^2*b
  have hp (r : ℕ) (hr : r∈l) : r%4=1 ∨ r%4=3 := by
    have h := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactorsList hr).odd_of_ne_two (by have := hl r hr; omega))
    omega
  by_cases han : ∃ r∈l, r%4=1
  · refine ⟨1,Or.inl rfl,?_⟩
    intro t ht
    rcases hp t ht with ht1|ht3
    · exact ht1
    exfalso
    obtain ⟨r,hr,hr1⟩ := han
    have hD₁ := two_pow_succ_list_product (f:=fun r => r-1)
      (fun r hr => by rcases hp r hr with h|h <;> omega) ⟨r,hr,by omega⟩
    have hD₂ := two_pow_succ_list_product (f:=fun r => r+1)
      (fun r hr => by rcases hp r hr with h|h <;> omega) ⟨t,ht,by omega⟩
    obtain ⟨hφL,hσL⟩ := list_totient_sigma hb.nodup_primeFactorsList
      (fun _ hr => Nat.prime_of_mem_primeFactorsList hr)
    have hP : l.prod=b := Nat.prod_primeFactorsList hb.ne_zero
    rw [hP] at hφL hσL
    have hφb : 2^9∣b.totient := by
      rw [hφL]
      change 2^(b.primeFactorsList.length+1) ∣ minusProd b.primeFactorsList at hD₁
      rwa [hK] at hD₁
    have hσb : 2^9∣σ 1 b := by
      rw [hσL]
      change 2^(b.primeFactorsList.length+1) ∣ plusProd b.primeFactorsList at hD₂
      rwa [hK] at hD₂
    have hφm : 2^(9+1)∣m.totient := by
      rw [show m=47^2*b by rfl,Nat.totient_mul (hc.pow_left 2),pow_succ,mul_comm (2^9)]
      have hφ47 : (47^2:ℕ).totient=47*(47-1) := Nat.totient_prime_pow_succ (by decide : Nat.Prime 47) 1
      rw [hφ47]
      exact mul_dvd_mul (by decide) hφb
    have hσm : 2^9∣σ 1 m := by
      rw [show m=47^2*b by rfl,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2)]
      exact dvd_mul_of_dvd_right hσb _
    have hi : m=7^2*q+12 := hg.symm
    have hT : m.totient=(49*q).totient+12 := by change m=49*q+12 at hi; change (49*q).totient+m=m.totient+49*q at hphi; change σ 1 (49*q)+m=σ 1 m+49*q at hsigma; omega
    have hS : σ 1 m=σ 1 (49*q)+12 := by change m=49*q+12 at hi; change (49*q).totient+m=m.totient+49*q at hphi; change σ 1 (49*q)+m=σ 1 m+49*q at hsigma; omega
    exact (by decide : ¬ (2:ℤ)^(9+1)∣2*(7:ℤ)*(7^3-1)-(12:ℤ)*(2*7+1))
      (pow_two_divides_jump_polynomial_strong (by decide) hq hq7.symm (by decide)
        (by exact_mod_cast hT) (by exact_mod_cast hS) hφm hσm)
  · refine ⟨3,Or.inr rfl,fun r hr => (hp r hr).resolve_left (fun h => han ⟨r,hr,h⟩)⟩

private theorem upper_fixed_excluded {q b : ℕ} (hq : q.Prime) (hq7 : q≠7)
    (hb : Squarefree b) (hc : (47:ℕ).Coprime b) (hk : 4≤b.primeFactors.card) (hK : b.primeFactors.card≤8)
    (hl : ∀ r∈b.primeFactorsList, 11≤r) (hg : 49*q+12=47^2*b)
    (hphi : (49*q).totient+47^2*b=(47^2*b).totient+49*q)
    (hsigma : σ 1 (49*q)+47^2*b=σ 1 (47^2*b)+49*q) : False := by
  let l := b.primeFactorsList
  obtain ⟨hφL,hσL⟩ := list_totient_sigma hb.nodup_primeFactorsList
    (fun _ hr => Nat.prime_of_mem_primeFactorsList hr)
  have hprod : l.prod=b := Nat.prod_primeFactorsList hb.ne_zero
  have hlen : l.length=b.primeFactors.card := by rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hb.nodup_primeFactorsList]
  have hsrt : l.Pairwise (·<·) := ((Nat.primeFactorsList_sorted b).pairwise.and hb.nodup_primeFactorsList).imp
    (fun h => lt_of_le_of_ne h.1 h.2)
  have hcp : (49:ℕ).Coprime q := ((Nat.coprime_primes (by decide : Nat.Prime 7) hq).mpr hq7.symm).pow_left 2
  have hφ₀ : (49*q).totient=42*(q-1) := by
    rw [Nat.totient_mul hcp,Nat.totient_prime hq,show (49:ℕ).totient=42 by decide]
  have hσ₀ : σ 1 (49*q)=57*(q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcp,show σ 1 (49:ℕ)=57 by decide,
      show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq]
  have hφ₁ : (47^2*b).totient=2162*b.totient := by
    rw [Nat.totient_mul (hc.pow_left 2),show (47^2:ℕ).totient=2162 from Nat.totient_prime_pow_succ (by decide : Nat.Prime 47) 1]
  have hσ₁ : σ 1 (47^2*b)=2257*σ 1 b := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2),sigma_one_apply_prime_pow (by decide : Nat.Prime 47)]
    norm_num [Finset.sum_range_succ]
  have hφ := hphi
  have hσ := hsigma
  rw [hφ₀,hφ₁] at hφ
  rw [hσ₀,hσ₁] at hσ
  have hq1 := hq.one_lt.le
  have hφZ := congrArg (fun x : ℕ => (x:ℤ)) hφ
  have hσZ := congrArg (fun x : ℕ => (x:ℤ)) hσ
  have hgZ := congrArg (fun x : ℕ => (x:ℤ)) hg
  push_cast [hq1] at hφZ hσZ hgZ
  have heφ : 13254*b=15134*b.totient+282 := by
    exact_mod_cast (show 13254*(b:ℤ)=15134*(b.totient:ℤ)+282 by linear_combination hgZ+7*hφZ)
  have heσ : 110593*σ 1 b=125913*b+2697 := by
    exact_mod_cast (show 110593*(σ 1 b:ℤ)=125913*(b:ℤ)+2697 by linear_combination 8*hgZ-49*hσZ)
  have hf : upperJump.phiSlope*(1*l.prod)=upperJump.phiScale*minusProd l+upperJump.phiOffset := by
    rw [one_mul,hprod,←hφL,hprod]
    exact heφ
  have hs : upperJump.sigmaScale*plusProd l=upperJump.sigmaSlope*(1*l.prod)+upperJump.sigmaOffset := by
    rw [one_mul,hprod,←hσL,hprod]
    exact heσ
  have hsearch (allow : ℕ→Bool) (hA : ∀ r∈l, allow r=true) :=
    fixedSearch_complete upperJump allow (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl (fun _ hr => Nat.prime_of_mem_primeFactorsList hr) hA hsrt hf hs
  by_cases h8 : l.length=8
  · obtain ⟨j,hj,hR⟩ := upper_eight_uniform hq hq7 hb hc h8 hl hg hphi hsigma
    have h := hsearch (fun r => decide (r%4=j)) (fun r hr => decide_eq_true_eq.mpr (hR r hr))
    rw [h8,upper_search_eight hj] at h
    contradiction
  · have h := hsearch (fun _ => true) (fun _ _ => rfl)
    have hl4 : 4≤l.length := by rw [hlen]; exact hk
    have hl8 : l.length≤8 := by rw [hlen]; exact hK
    have hl7 : l.length≤7 := Nat.le_of_lt_succ (lt_of_le_of_ne hl8 h8)
    exact Bool.noConfusion ((upper_search_initial l.length hl4 hl7).symm.trans h)

private theorem lower_fixed_excluded {q b : ℕ} (hq : q.Prime) (hq19 : q≠19)
    (hb : Squarefree b) (hc : (31:ℕ).Coprime b) (hk : b.primeFactors.card=3)
    (hl : ∀ r∈b.primeFactorsList, 23≤r) (hg : 31^2*b+12=361*q)
    (hphi : (361*q).totient+31^2*b=(31^2*b).totient+361*q)
    (hsigma : σ 1 (361*q)+31^2*b=σ 1 (31^2*b)+361*q) : False := by
  let l := b.primeFactorsList
  obtain ⟨hφL,hσL⟩ := list_totient_sigma hb.nodup_primeFactorsList
    (fun _ hr => Nat.prime_of_mem_primeFactorsList hr)
  have hprod : l.prod=b := Nat.prod_primeFactorsList hb.ne_zero
  have hlen : l.length=b.primeFactors.card := by rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hb.nodup_primeFactorsList]
  have hsrt : l.Pairwise (·<·) := ((Nat.primeFactorsList_sorted b).pairwise.and hb.nodup_primeFactorsList).imp
    (fun h => lt_of_le_of_ne h.1 h.2)
  have hcp : (361:ℕ).Coprime q := ((Nat.coprime_primes (by decide : Nat.Prime 19) hq).mpr hq19.symm).pow_left 2
  have hφ₀ : (361*q).totient=342*(q-1) := by
    rw [Nat.totient_mul hcp,Nat.totient_prime hq,show (361:ℕ).totient=342 from Nat.totient_prime_pow_succ (by decide : Nat.Prime 19) 1]
  have hσ₀ : σ 1 (361*q)=381*(q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcp,show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq,
      show σ 1 (361:ℕ)=381 by rw [show (361:ℕ)=19^2 by rfl,sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]; norm_num [Finset.sum_range_succ]]
  have hφ₁ : (31^2*b).totient=930*b.totient := by
    rw [Nat.totient_mul (hc.pow_left 2),show (31^2:ℕ).totient=930 from Nat.totient_prime_pow_succ (by decide : Nat.Prime 31) 1]
  have hσ₁ : σ 1 (31^2*b)=993*σ 1 b := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2),sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
    norm_num [Finset.sum_range_succ]
  rw [hφ₀,hφ₁] at hphi
  rw [hσ₀,hσ₁] at hsigma
  have hq1 := hq.one_lt.le
  have hφZ := congrArg (fun x : ℕ => (x:ℤ)) hphi
  have hσZ := congrArg (fun x : ℕ => (x:ℤ)) hsigma
  have hgZ := congrArg (fun x : ℕ => (x:ℤ)) hg
  push_cast [hq1] at hφZ hσZ hgZ
  have heφ : 17298*b=17670*b.totient+6510 := by
    exact_mod_cast (show 17298*(b:ℤ)=17670*(b.totient:ℤ)+6510 by linear_combination -hgZ+19*hφZ)
  have heσ : 358473*σ 1 b=366141*b+137781 := by
    exact_mod_cast (show 358473*(σ 1 b:ℤ)=366141*(b:ℤ)+137781 by linear_combination -20*hgZ-361*hσZ)
  have hf : lowerJump.phiSlope*(1*l.prod)=lowerJump.phiScale*minusProd l+lowerJump.phiOffset := by
    rw [one_mul,hprod,←hφL,hprod]
    exact heφ
  have hs : lowerJump.sigmaScale*plusProd l=lowerJump.sigmaSlope*(1*l.prod)+lowerJump.sigmaOffset := by
    rw [one_mul,hprod,←hσL,hprod]
    exact heσ
  have h := fixedSearch_complete lowerJump (fun _ => true) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hl (fun _ hr => Nat.prime_of_mem_primeFactorsList hr) (fun _ _ => rfl) hsrt hf hs
  rw [hlen,hk,lower_search_initial] at h
  contradiction

/-- A square-times-prime endpoint cannot have a partner with exactly one repeated square. -/
theorem no_single_square_partner {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : Odd p) (hpq : p≠q) (hp5 : 5≤p) (hb : Squarefree b) (hbo : Odd b) (hc : r.Coprime b)
    (hm : 5≤(r^2*b).primeFactorsList.length) (hmin : ∀ t∈(r^2*b).primeFactorsList, p+2≤t)
    (hg : p^2*q+12=r^2*b ∨ r^2*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*b=(r^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*b=σ 1 (r^2*b)+p^2*q) : False := by
  let m := r^2*b
  have hm0 : m≠0 := mul_ne_zero (pow_ne_zero _ hr.ne_zero) hb.ne_zero
  have hrd : r∣m := dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2≠0)) _
  have hrp := hmin r ((Nat.mem_primeFactorsList hm0).mpr ⟨hr,hrd⟩)
  have hro := hr.odd_of_ne_two (by omega)
  have hrp4 : p+4≤r := by
    by_contra! hh
    have h := Nat.odd_iff.mp hpo
    have h' := Nat.odd_iff.mp hro
    have he : r=p+2 := by omega
    subst r
    exact no_close_repeated_prime hp hq hpq hp5 hr hm hmin hg hphi hsigma (dvd_mul_right _ _)
  have hbig : (p+2)^5≤ m := by
    have hpro := List.prod_map_le_prod_map₀ (s:=m.primeFactorsList) (fun _ => p+2) id (fun _ _ => Nat.zero_le _) hmin
    exact (Nat.pow_le_pow_right (by omega : 0<p+2) hm).trans
      (by simpa [List.map_const,Nat.prod_primeFactorsList hm0] using hpro)
  have hlen := (Nat.perm_primeFactorsList_mul (pow_ne_zero 2 hr.ne_zero) hb.ne_zero).length_eq
  rw [List.length_append,hr.primeFactorsList_pow,List.length_replicate] at hlen
  have hcL : b.primeFactorsList.length=b.primeFactors.card := by
    rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hb.nodup_primeFactorsList]
  have hk : 3≤b.primeFactors.card := by omega
  have hB (t : ℕ) (ht : t∈b.primeFactorsList) : p+2≤t := hmin t
    (Nat.mem_primeFactorsList_mul_right ht (pow_ne_zero _ hr.ne_zero))
  rcases repeat_square_partition hp hq hr hpo hro hpq hp5 hrp4 hb hbo hk hc hbig hg hphi hsigma with
    ⟨rfl,rfl,hg',hk',hK'⟩|⟨rfl,rfl,hg',hk'⟩
  · apply upper_fixed_excluded hq hpq.symm hb hc hk' hK' _ hg' hphi hsigma
    intro t ht
    have h := hB t ht
    have hP := Nat.prime_of_mem_primeFactorsList ht
    by_contra! hU
    interval_cases t <;> exact (by decide : ¬Nat.Prime _) hP
  · apply lower_fixed_excluded hq hpq.symm hb hc hk' _ hg' hphi hsigma
    intro t ht
    have h := hB t ht
    have hP := Nat.prime_of_mem_primeFactorsList ht
    by_contra! hU
    interval_cases t <;> exact (by decide : ¬Nat.Prime _) hP

/-- The five-factor case with one repeated square and three other prime bases. -/
private theorem repeated_cube_gap {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hp5 : 5≤p) (hrp : p+2≤r) (hb : Squarefree b) (hc : r.Coprime b)
    (hk : b.primeFactors.card=2) (hbig : (p+2)^5≤r^3*b) (hg : p^2*q+12=r^3*b ∨ r^3*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^3*b=(r^3*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^3*b=σ 1 (r^3*b)+p^2*q) : 4*p*(r-p)^2≤11*r^2 := by
  let x : ℚ := 1/(p:ℚ)
  let y : ℚ := 1/(r:ℚ)
  let A := phiRatio b
  let S := sigmaRatio b
  let d := 1-A
  let E := 1-A*S
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hr0 : (0:ℚ)<r := by exact_mod_cast hr.pos
  have hp5' : (5:ℚ)≤p := by exact_mod_cast hp5
  have hrp' : (p:ℚ)+2≤r := by exact_mod_cast hrp
  have hx : 0≤x := by dsimp [x]; positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hyx : y≤x := one_div_le_one_div_of_le hp0 (by linarith)
  have hx5 : x≤1/5 := one_div_le_one_div_of_le (by norm_num) hp5'
  have ht : phiRatio (r^3*b)=(1-y)*A := by
    rw [phiRatio_mul (hc.pow_left 3),show phiRatio (r^3)=1-y from phiRatio_prime_pow (k:=2) hr]
  have he : 1-phiRatio (r^3)*sigmaRatio (r^3)=y^4 := by
    convert prime_pow_error (k:=2) hr using 1
    dsimp [y]
    rw [div_pow]
    norm_num
  obtain ⟨h₁,h₂,h₃⟩ := square_prime_gap_ratios hp hq hpq hp5 hbig hg hphi hsigma
  have hd : x-y≤d := by
    rw [ht] at h₁
    dsimp [d,A]
    nlinarith only [h₁,mul_nonneg hy (sub_nonneg.mpr (phiRatio_le_one b))]
  have hA : 3/4≤A := by
    rw [ht] at h₂
    dsimp [A]
    nlinarith only [h₂,mul_nonneg hy (phiRatio_nonneg b)]
  have hE : 1-phiRatio (r^3*b)*sigmaRatio (r^3*b)=y^4+(1-y^4)*E := by
    rw [phiRatio_mul (hc.pow_left 3),sigmaRatio_mul (hc.pow_left 3)]
    dsimp [E,A,S]
    linear_combination (phiRatio b*sigmaRatio b)*he
  have hco : A*d^2≤2*E := by
    have hh := squarefree_cofactor_error hb
    rw [hk] at hh
    exact hh
  have hdl := pow_le_pow_left₀ (sub_nonneg.mpr hyx) hd 2
  have hEL : 3/4*(x-y)^2≤2*E :=
    (mul_le_mul hA hdl (sq_nonneg _) (by linarith : 0≤A)).trans hco
  have hE0 : 0≤E := by nlinarith only [hEL,sq_nonneg (x-y)]
  have hY : (624:ℚ)/625≤1-y^4 := by
    have hh := pow_le_pow_left₀ hy (hyx.trans hx5) 4
    norm_num at hh
    linarith
  have hX : x^6≤x^3/125 := by
    have hh := pow_le_pow_left₀ hx hx5 3
    norm_num at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hx 3)]
  rw [hE] at h₃
  have hlim : 4*(x-y)^2≤11*x^3 := by
    nlinarith only [h₃,hX,mul_le_mul_of_nonneg_right hY hE0,pow_nonneg hy 4,
      mul_le_mul_of_nonneg_left hEL (by norm_num : (0:ℚ)≤312/625)]
  dsimp [x,y] at hlim
  have hden : 0<(p:ℚ)^3*(r:ℚ)^2 := by positivity
  have hh := mul_le_mul_of_nonneg_right hlim hden.le
  field_simp at hh
  have hcast : 4*(p:ℚ)*((r:ℚ)-p)^2≤11*(r:ℚ)^2 := by nlinarith only [hh]
  rw [←Nat.cast_sub (show p≤r by omega)] at hcast
  exact_mod_cast hcast

private theorem cube_modulus_quotients (p r δ : ℤ) (hp : 400≤p) (hr : p+4≤r)
    (hδ : δ=12 ∨ δ= -12) (hgap : 4*p*(r-p)^2≤11*r^2)
    (hmod : r^2 ∣ p^2*(p-1)-δ) :
    ∃ L K : ℤ, 0<L ∧ 1≤K ∧ K≤9 ∧
      (r-p)^2*(r-p+1)+δ=L*r ∧ 3*(r-p)^2+2*(r-p)=K*r+L := by
  let h := r-p
  have hh : 4≤h := by dsimp [h]; omega
  change 4*p*h^2≤11*r^2 at hgap
  have hr0 : 0<r := by omega
  have hp0 : 0<p := by omega
  have hrD : 12*h≤r := by
    by_contra! he
    have hR := sq_lt_sq' (show -(12*h)<r by omega) he
    have hP := mul_le_mul_of_nonneg_right hp (sq_nonneg h)
    nlinarith only [hR,hgap,hP,sq_nonneg h]
  have hH : h^2≤3*r := by
    have ht : 11*r≤12*p := by dsimp [h] at hrD; omega
    apply le_of_mul_le_mul_left (a:=4*p) _ (by positivity)
    nlinarith only [hgap,mul_le_mul_of_nonneg_right ht hr0.le]
  obtain ⟨J,hJ⟩ := hmod
  let K := J-p+1+2*h
  let L := 3*h^2+2*h-K*r
  have hL : h^2*(h+1)+δ=L*r := by
    dsimp [L,K,h]
    linear_combination -hJ
  have hD : -12≤δ ∧ δ≤12 := by rcases hδ <;> omega
  have h4 : 16≤h^2 := by
    have hh' := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) hh 2
    norm_num at hh'
    exact hh'
  have hU : 0<h^2*(h+1)+δ := by
    nlinarith only [h4,hD.1,mul_le_mul_of_nonneg_left (show 5≤h+1 by omega) (sq_nonneg h)]
  have hL0 : 0<L := by
    by_contra! hN
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hN hr0.le)) (hL ▸ hU)
  have hLup : L≤h^2+1 := by
    apply le_of_mul_le_mul_right (a:=r) _ hr0
    have he := mul_le_mul_of_nonneg_right (show h+1≤r by dsimp [h]; omega) (sq_nonneg h)
    nlinarith only [hL,he,hD.2,show 12≤r by omega]
  have hK : 3*h^2+2*h=K*r+L := by dsimp only [L]; ring
  have hK1 : 1≤K := by
    by_contra! he
    have hn := mul_nonpos_of_nonpos_of_nonneg (show K≤0 by omega) hr0.le
    nlinarith only [hK,hLup,hn,h4,hh]
  have hK9 : K≤9 := by
    by_contra! he
    have hn := mul_le_mul_of_nonneg_right (show 10≤K by omega) hr0.le
    nlinarith only [hK,hH,hrD,hn,hL0,hh]
  exact ⟨L,K,hL0,hK1,hK9,hL,hK⟩

private theorem cube_quartic_gap (h L K r δ : ℤ) (hh : 1000<h) (hK : 1≤K) (hK' : K≤9)
    (hδ : δ=12 ∨ δ= -12) (hL : h^2*(h+1)+δ=L*r) (hT : 3*h^2+2*h=K*r+L) : False := by
  let Z := 27*|K*r-L|
  let Q := 81*h^2+(54-18*K)*h-2*K*(K+3)
  have he : Z^2-Q^2 = -4*K*(K^3+18*K^2*h+6*K^2+9*K+729*δ-162*h) := by
    dsimp only [Z,Q]
    rw [mul_pow, sq_abs]
    linear_combination 2916*K*hL-729*(3*h^2+2*h+K*r+L)*hT
  have hZZ : 0≤Z := mul_nonneg (by decide) (abs_nonneg _)
  have hQ : 0<Q := by
    have hS := mul_le_mul_of_nonneg_right hK' (show 0≤h by omega)
    have hF := mul_le_mul hK' (show K+3≤12 by omega) (by omega) (by decide : (0:ℤ)≤9)
    dsimp only [Q]
    nlinarith only [hS,hF,hh,mul_le_mul_of_nonneg_right (show 1000≤h by omega) (show 0≤h by omega)]
  have hn : Z^2-Q^2≠0 := by
    rw [he]
    intro e
    have hh' := (mul_eq_zero.mp e).resolve_left (by omega : -4*K≠0)
    interval_cases K <;> rcases hδ with rfl|rfl <;> norm_num at hh' <;> omega
  have hs := mul_le_mul_of_nonneg_right (show 1000≤h by omega) (show 0≤h by omega)
  have hband : -(2*Q-1)<Z^2-Q^2 ∧ Z^2-Q^2<2*Q+1 := by
    rw [he]
    dsimp only [Q]
    interval_cases K <;> rcases hδ with rfl|rfl <;> norm_num <;> constructor <;> nlinarith only [hh,hs]
  have hlt : Z < Q+1 := by
    by_contra! hc
    have ht := pow_le_pow_left₀ (show 0≤Q+1 by omega) hc 2
    nlinarith only [ht,hband.2]
  have hgt : Q-1 < Z := by
    by_contra! hc
    have ht := pow_le_pow_left₀ hZZ hc 2
    nlinarith only [ht,hband.1]
  have hZQ : Z=Q := by omega
  exact hn (by rw [hZQ,sub_self])

private def cubeLargeTrial (i k : ℕ) (δ : ℤ) : Bool :=
  let h : ℤ := 2*i
  let t := 3*h^2+2*h
  let D := t^2-4*k*(h^2*(h+1)+δ)
  let z : ℤ := D.toNat.sqrt
  let valid (a : ℤ) := 2*(k:ℤ) ∣ a ∧ (2*(k:ℤ))*(400+h) ≤ a
  decide (z^2=D ∧ (valid (t+z) ∨ valid (t-z)))

set_option maxHeartbeats 0 in
private theorem cubeLargeCert : ∀ flag : Bool,
    (List.range 501).any (fun i => (List.range 9).any
      (fun j => cubeLargeTrial i (j+1) (if flag then 12 else -12))) = false := by
  intro flag
  cases flag <;> decide +kernel

private def cubeSmallTrial (i j : ℕ) (δ : ℤ) : Bool :=
  let p : ℤ := 2*i+1
  let r : ℤ := p+2*j
  decide (5≤p ∧ 2≤j ∧ r≠49 ∧ r^2 ∣ p^2*(p-1)-δ)

set_option maxHeartbeats 0 in
private theorem cubeSmallCert : ∀ flag : Bool,
    (List.range 200).any (fun i => (List.range 36).any
      (fun j => cubeSmallTrial i j (if flag then 12 else -12))) = false := by
  intro flag
  cases flag <;> decide +kernel

private theorem cubeSmallGap (p r : ℤ) (hp : 5≤p) (hP : p<400) (hr : p+4≤r)
    (hgap : 4*p*(r-p)^2≤11*r^2) : r-p≤70 := by
  let h := r-p
  change 4*p*h^2≤11*r^2 at hgap
  have hh : 4≤h := by dsimp [h]; omega
  have hr0 : 0<r := by omega
  change h≤70
  by_cases h11 : 11≤p
  · have hhalf : r≤2*p := by
      by_contra! he
      have hR : r<2*h := by dsimp [h]; omega
      have hsq := sq_lt_sq' (show -(2*h)<r by omega) hR
      nlinarith only [hsq,mul_le_mul_of_nonneg_right h11 (sq_nonneg h),hgap]
    have hsq := pow_le_pow_left₀ hr0.le hhalf 2
    have hhp : h^2≤11*p := by
      apply le_of_mul_le_mul_left (a:=4*p) _ (by positivity)
      nlinarith only [hgap,hsq]
    by_contra! he
    have hsq := pow_le_pow_left₀ (by decide : (0:ℤ)≤71) (show 71≤h by omega) 2
    norm_num at hsq
    nlinarith only [hhp,hsq,hP]
  · have hroom : r<4*p := by
      by_contra! he
      have hR : 3*r≤4*h := by dsimp [h]; omega
      have hsq := pow_le_pow_left₀ (by positivity : 0≤3*r) hR 2
      have hQ := mul_le_mul_of_nonneg_right hp (sq_nonneg h)
      nlinarith only [hsq,hQ,hgap,sq_pos_of_pos hr0]
    dsimp [h]
    omega

private theorem cubeSmallExcluded (p r δ : ℤ) (hp : 5≤p) (hP : p<400) (hr : p+4≤r)
    (hop : p%2=1) (hoh : (r-p)%2=0) (hr49 : r≠49) (hδ : δ=12 ∨ δ= -12)
    (hgap : 4*p*(r-p)^2≤11*r^2) (hmod : r^2 ∣ p^2*(p-1)-δ) : False := by
  have hh := cubeSmallGap p r hp hP hr hgap
  let i := (p/2).toNat
  let j := ((r-p)/2).toNat
  have hi : (i:ℤ)=p/2 := Int.toNat_of_nonneg (by omega)
  have hj : (j:ℤ)=(r-p)/2 := Int.toNat_of_nonneg (by omega)
  have hm : i∈List.range 200 := List.mem_range.mpr (by omega)
  have hn : j∈List.range 36 := List.mem_range.mpr (by omega)
  have hpr : 2*(i:ℤ)+1=p := by omega
  have hrr : p+2*(j:ℤ)=r := by omega
  have hJ : (2:ℕ)≤j := by omega
  have ht : cubeSmallTrial i j δ=true := by
    unfold cubeSmallTrial
    simp only [hpr,hrr,decide_eq_true_eq]
    exact ⟨hp,hJ,hr49,hmod⟩
  have hF : ∃ f : Bool, (if f then (12:ℤ) else -12)=δ := by
    rcases hδ with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  obtain ⟨f,hf⟩ := hF
  have hC := (List.any_eq_false.mp (cubeSmallCert f)) i hm
  exact (List.any_eq_false.mp (Bool.eq_false_iff.mpr hC)) j hn (hf.symm ▸ ht)

private theorem cubeLargeExcluded (p r δ : ℤ) (hp : 400≤p) (hr : p+4≤r) (hoh : (r-p)%2=0)
    (hδ : δ=12 ∨ δ= -12) (hgap : 4*p*(r-p)^2≤11*r^2)
    (hmod : r^2 ∣ p^2*(p-1)-δ) : False := by
  let h := r-p
  have hh : 4≤h := by dsimp [h]; omega
  obtain ⟨L,K,hL0,hK1,hK9,hL,hT⟩ := cube_modulus_quotients p r δ hp hr hδ hgap hmod
  change h^2*(h+1)+δ=L*r at hL
  change 3*h^2+2*h=K*r+L at hT
  have hH : h≤1000 := by
    by_contra! he
    exact cube_quartic_gap h L K r δ he hK1 hK9 hδ hL hT
  let i := (h/2).toNat
  let j := (K-1).toNat
  have hi : (i:ℤ)=h/2 := Int.toNat_of_nonneg (by omega)
  have hj : (j:ℤ)=K-1 := Int.toNat_of_nonneg (by omega)
  have hm : i∈List.range 501 := List.mem_range.mpr (by omega)
  have hn : j∈List.range 9 := List.mem_range.mpr (by omega)
  have hh' : 2*(i:ℤ)=h := by dsimp only [h] at hi ⊢; omega
  have hK : ((j+1:ℕ):ℤ)=K := by push_cast; omega
  let t := 3*h^2+2*h
  let D := t^2-4*K*(h^2*(h+1)+δ)
  let z : ℤ := (K*r-L).natAbs
  have hz₀ : 0≤z := by dsimp [z]; positivity
  have hz : z^2=D := by
    dsimp only [z,D,t]
    rw [Int.natAbs_sq]
    linear_combination 4*K*hL-(3*h^2+2*h+K*r+L)*hT
  have hd : D.toNat=z.toNat*z.toNat := by
    rw [←hz,pow_two,Int.toNat_mul hz₀ hz₀]
  have hhZ : (D.toNat.sqrt:ℤ)=z := by rw [hd,Nat.sqrt_eq,Int.toNat_of_nonneg hz₀]
  have hC : 2*K ∣ 2*K*r := dvd_mul_right _ _
  have hB : (2*K)*(400+h)≤2*K*r :=
    mul_le_mul_of_nonneg_left (by dsimp [h]; omega) (by omega)
  have ht : cubeLargeTrial i (j+1) δ=true := by
    unfold cubeLargeTrial
    simp only [hh',hK,decide_eq_true_eq]
    change (D.toNat.sqrt:ℤ)^2=D ∧ _
    rw [hhZ]
    refine ⟨hz,?_⟩
    have he : z=K*r-L ∨ z= -(K*r-L) := by
      dsimp only [z]
      rw [←Int.abs_eq_natAbs]
      exact abs_choice _
    rcases he with he|he
    · left
      have ht' : t+z=2*K*r := by dsimp only [t]; linarith only [he,hT]
      change (2*K∣t+z) ∧ (2*K)*(400+h)≤t+z
      rw [ht']
      exact ⟨hC,hB⟩
    · right
      have ht' : t-z=2*K*r := by dsimp only [t]; linarith only [he,hT]
      change (2*K∣t-z) ∧ (2*K)*(400+h)≤t-z
      rw [ht']
      exact ⟨hC,hB⟩
  have hF : ∃ f : Bool, (if f then (12:ℤ) else -12)=δ := by
    rcases hδ with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  obtain ⟨f,hf⟩ := hF
  have hB₀ := (List.any_eq_false.mp (cubeLargeCert f)) i hm
  exact (List.any_eq_false.mp (Bool.eq_false_iff.mpr hB₀)) j hn (hf.symm ▸ ht)

private theorem repeated_cube_modulus {p q r b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p≠q) (hc : r.Coprime b)
    (hphi : (p^2*q).totient+r^3*b=(r^3*b).totient+p^2*q) (δ : ℤ)
    (hM : ((r^3*b:ℕ):ℤ)=(p:ℤ)^2*q+δ) : (r:ℤ)^2 ∣ (p:ℤ)^2*((p:ℤ)-1)-δ := by
  rw [Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),Nat.totient_prime hq,
    show (p^2).totient=p*(p-1) by simpa using Nat.totient_prime_pow_succ hp 1,
    Nat.totient_mul (hc.pow_left 3),show (r^3).totient=r^2*(r-1) from Nat.totient_prime_pow_succ hr 2] at hphi
  have hT := congrArg (fun a : ℕ => (a:ℤ)) hphi
  push_cast [hp.one_lt.le,hq.one_lt.le,hr.one_lt.le] at hT hM
  refine ⟨((p:ℤ)-1)*r*b-(p:ℤ)*((r:ℤ)-1)*(b.totient:ℤ),?_⟩
  linear_combination hM-(p:ℤ)*hT

/-- A square-times-prime endpoint cannot have a partner consisting of a cube and two singleton primes. -/
theorem no_cube_two_singletons_partner {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : Odd p) (hpq : p≠q) (hp5 : 5≤p) (hb : Squarefree b) (hc : r.Coprime b)
    (hk : b.primeFactors.card=2)
    (hm : 5≤(r^3*b).primeFactorsList.length) (hmin : ∀ t∈(r^3*b).primeFactorsList, p+2≤t)
    (hg : p^2*q+12=r^3*b ∨ r^3*b+12=p^2*q)
    (hphi : (p^2*q).totient+r^3*b=(r^3*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^3*b=σ 1 (r^3*b)+p^2*q) : False := by
  let m := r^3*b
  have hm0 : m≠0 := mul_ne_zero (pow_ne_zero _ hr.ne_zero) hb.ne_zero
  have hrd : r∣m := dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 3≠0)) _
  have hrp := hmin r ((Nat.mem_primeFactorsList hm0).mpr ⟨hr,hrd⟩)
  have hro := hr.odd_of_ne_two (by omega)
  have hrp4 : p+4≤r := by
    by_contra! hh
    have h := Nat.odd_iff.mp hpo
    have h' := Nat.odd_iff.mp hro
    have he : r=p+2 := by omega
    subst r
    apply no_close_repeated_prime hp hq hpq hp5 hr hm hmin hg hphi hsigma
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2≤3)) _
  have hbig : (p+2)^5≤ m := by
    have hpro := List.prod_map_le_prod_map₀ (s:=m.primeFactorsList) (fun _ => p+2) id (fun _ _ => Nat.zero_le _) hmin
    exact (Nat.pow_le_pow_right (by omega : 0<p+2) hm).trans
      (by simpa [List.map_const,Nat.prod_primeFactorsList hm0] using hpro)
  have hgap := repeated_cube_gap hp hq hr hpq hp5 hrp hb hc hk hbig hg hphi hsigma
  have hN (δ : ℤ) (hδ : δ=12 ∨ δ= -12) (hM : ((r^3*b:ℕ):ℤ)=(p:ℤ)^2*q+δ) : False := by
    have hmod := repeated_cube_modulus hp hq hr hpq hc hphi δ hM
    have hp5' : (5:ℤ)≤p := by exact_mod_cast hp5
    have hr4 : (p:ℤ)+4≤r := by exact_mod_cast hrp4
    have hop : (p:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hpo
    have hor : (r:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hro
    have hoh : ((r:ℤ)-p)%2=0 := by omega
    have h49 : (r:ℤ)≠49 := by
      intro he
      have he' : r=49 := by exact_mod_cast he
      exact (by decide : ¬Nat.Prime 49) (he' ▸ hr)
    have hgap' : 4*(p:ℤ)*((r:ℤ)-p)^2≤11*(r:ℤ)^2 := by
      rw [←Nat.cast_sub (show p≤r by omega)]
      exact_mod_cast hgap
    by_cases hP : (p:ℤ)<400
    · exact cubeSmallExcluded p r δ hp5' hP hr4 hop hoh h49 hδ hgap' hmod
    · exact cubeLargeExcluded p r δ (by omega) hr4 hoh hδ hgap' hmod
  rcases hg with h|h
  · exact hN 12 (Or.inl rfl) (by exact_mod_cast h.symm)
  · have hz : ((r^3*b:ℕ):ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast h
    exact hN (-12) (Or.inr rfl) (by linarith)

/-- The five-factor case with a repeated cube and two other prime bases. -/
theorem no_five_factor_cube {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q)
    (hm : m.primeFactorsList.length = 5) (_ : Odd m) (_ : ¬ Squarefree m)
    (hg : p^2*q + 12 = m ∨ m + 12 = p^2*q)
    (hphi : (p^2*q).totient + m = m.totient + p^2*q)
    (hsigma : σ 1 (p^2*q) + m = σ 1 m + p^2*q)
    (_ : (p^2*q).Coprime m) (_ : ∀ r : ℕ, r.Prime → m ≠ r^5)
    (_ : ∀ d : ℕ, d ∣ m → d ∣ m.totient →
      d ∣ p+q-1 ∧ d ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12))
    (hshape : ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      m = r^3*s*t) : False := by
  have hml : 5 ≤ m.primeFactorsList.length := hm.ge
  have hp5 := (square_prime_bases_ge_five hp hq hpo hqo hpq hml hg hphi hsigma).1
  have hmin (a : ℕ) (ha : a ∈ m.primeFactorsList) : p+2≤a :=
    square_prime_partner_prime_gt hp hq (Nat.prime_of_mem_primeFactorsList ha) hpo hqo hpq
      (Nat.dvd_of_mem_primeFactorsList ha) hml hg hphi hsigma
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst,he⟩ := hshape
  have he' : m=r^3*(s*t) := by rw [he,mul_assoc]
  rw [he'] at hml hmin hg hphi hsigma
  have hc₁ : s.Coprime t := (Nat.coprime_primes hs ht).mpr hst
  have hb : Squarefree (s*t) := (Nat.squarefree_mul hc₁).mpr ⟨hs.squarefree,ht.squarefree⟩
  have hc : r.Coprime (s*t) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hr hs).mpr hrs,(Nat.coprime_primes hr ht).mpr hrt⟩
  have hset : (s*t).primeFactors={s,t} := by
    rw [Nat.primeFactors_mul hs.ne_zero ht.ne_zero,hs.primeFactors,ht.primeFactors]
    ext a
    simp
  have hk : (s*t).primeFactors.card=2 := by simp [hset,hst]
  exact no_cube_two_singletons_partner hp hq hr hpo hpq hp5 hb hc hk hml hmin hg hphi hsigma
private theorem square_prime_common_defect_divides {p q m a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (ha : a∣m) (hφa : a∣m.totient)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) (δ : ℤ)
    (hM : (m:ℤ)=(p:ℤ)^2*q+δ) : (a:ℤ)∣(p:ℤ)^2*((p:ℤ)-1)-δ := by
  have hD := square_prime_deficit_nat hp hq hpq hphi
  have hZ := congrArg (fun n : ℕ => (n:ℤ)) hD
  push_cast [show 1≤p+q by have := hp.pos; omega] at hZ
  obtain ⟨u,hu⟩ : (a:ℤ)∣(m:ℤ) := by exact_mod_cast ha
  obtain ⟨v,hv⟩ : (a:ℤ)∣(m.totient:ℤ) := by exact_mod_cast hφa
  refine ⟨((p:ℤ)-1)*u-(p:ℤ)*v,?_⟩
  linear_combination hM+((p:ℤ)-1)*hu-(p:ℤ)*hv+(p:ℤ)*hZ

/-- A common divisor of the lower partner and its totient, with two prime factors
counted with multiplicity, is impossible. The two bases may agree. -/
theorem no_two_repeated_factors_in_lower_partner {p q m r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5≤p) (hrp : p+4≤r) (hsp : p+4≤ s) (ha : r*s∣m) (hφa : r*s∣m.totient)
    (hg : m+12=p^2*q) (hphi : (p^2*q).totient+m=m.totient+p^2*q) : False := by
  have hM : (m:ℤ)=(p:ℤ)^2*q+(-12) := by
    have hh : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast hg
    linarith
  have hdiv := square_prime_common_defect_divides hp hq hpq ha hφa hphi (-12) hM
  have hfac : (p:ℤ)^2*((p:ℤ)-1)-(-12)=((p:ℤ)+2)*((p:ℤ)^2-3*p+6) := by ring
  have hB : 3*p≤p^2+6 := by
    have hh := Nat.mul_le_mul_left p (show 3≤p by omega)
    simpa [pow_two,mul_comm 3 p] using hh.trans (Nat.le_add_right (p*p) 6)
  let c := p^2+6-3*p
  have hc : (c:ℤ)=(p:ℤ)^2-3*p+6 := by dsimp [c]; rw [Nat.cast_sub hB]; push_cast; ring
  rw [hfac,←hc] at hdiv
  have hdiv' : r*s∣(p+2)*c := by exact_mod_cast hdiv
  have hcp (a : ℕ) (ha : a.Prime) (hl : p+4≤a) : a.Coprime (p+2) := by
    apply ha.coprime_iff_not_dvd.mpr
    intro hd
    have hh := Nat.le_of_dvd (show 0<p+2 by omega) hd
    omega
  have hdc := ((hcp r hr hrp).mul_left (hcp s hs hsp)).dvd_of_dvd_mul_left hdiv'
  have hcZ : (0:ℤ)<c := by
    rw [hc]
    have hh := mul_le_mul_of_nonneg_right (show (5:ℤ)≤p by exact_mod_cast hp5)
      (show (0:ℤ)≤p by positivity)
    nlinarith only [hh]
  have hc0 : 0<c := by exact_mod_cast hcZ
  have hle := Nat.le_of_dvd hc0 hdc
  have hp2 : c<p^2 := by dsimp [c]; omega
  have hge := Nat.mul_le_mul (show p≤r by omega) (show p≤ s by omega)
  rw [←pow_two] at hge
  omega

private theorem double_cofactor_cut {p q r s b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hs : s.Prime) (hrs : r≠s) (hb : Squarefree b) (hbr : r.Coprime b) (hbs : s.Coprime b)
    (hp5 : 5≤p) (hbig : (p+2)^5≤r^2*s^2*b) (hg : p^2*q+12=r^2*s^2*b)
    (hphi : (p^2*q).totient+r^2*s^2*b=(r^2*s^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*b=σ 1 (r^2*s^2*b)+p^2*q) :
    let x : ℚ := 1/p
    let y : ℚ := 1/r
    let z : ℚ := 1/s
    let A := (1-y)*(1-z)
    let E := 1-(1-y^3)*(1-z^3)
    let k : ℚ := b.primeFactors.card
    0≤x^3+3*x^6-E ∧ (3/4)*(max 0 (x-y-z+y*z))^2*(1-E)≤k*(x^3+3*x^6-E)*A^2 := by
  intro x y z A E k
  let u := r^2*s^2
  let m := u*b
  have hc := ((Nat.coprime_primes hr hs).mpr hrs).pow 2 2
  have hcb : u.Coprime b := Nat.coprime_mul_iff_left.mpr ⟨hbr.pow_left 2,hbs.pow_left 2⟩
  have hR : 0<(r:ℚ) := by exact_mod_cast hr.pos
  have hS : 0<(s:ℚ) := by exact_mod_cast hs.pos
  have hy : 0≤y := by dsimp [y]; positivity
  have hz : 0≤z := by dsimp [z]; positivity
  have hy1 : y<1 := by dsimp [y]; rw [div_lt_iff₀ hR]; simpa using (show (1:ℚ)<r by exact_mod_cast hr.one_lt)
  have hz1 : z<1 := by dsimp [z]; rw [div_lt_iff₀ hS]; simpa using (show (1:ℚ)<s by exact_mod_cast hs.one_lt)
  have hA : phiRatio u=A := by
    dsimp [u,A,y,z]
    rw [phiRatio_mul hc,
      phiRatio_prime_pow (k:=1) hr,phiRatio_prime_pow (k:=1) hs]
  have hP : phiRatio u*sigmaRatio u=1-E := by
    dsimp [u,E,y,z]
    rw [phiRatio_mul hc,sigmaRatio_mul hc]
    have har := prime_pow_error (k:=1) hr
    have has := prime_pow_error (k:=1) hs
    simp only [one_div, inv_pow, show 1+1=2 by decide, show 1+2=3 by decide] at har has ⊢
    calc
      _ = (phiRatio (r^2)*sigmaRatio (r^2))*(phiRatio (s^2)*sigmaRatio (s^2)) := by ring
      _ = _ := by rw [show phiRatio (r^2)*sigmaRatio (r^2)=1-((r:ℚ)^3)⁻¹ by linarith only [har],
        show phiRatio (s^2)*sigmaRatio (s^2)=1-((s:ℚ)^3)⁻¹ by linarith only [has]]; ring
  have hM : phiRatio m=A*phiRatio b := by
    rw [show m=u*b from rfl,phiRatio_mul hcb,hA]
  have hME : 1-phiRatio m*sigmaRatio m=E+(1-E)*(1-phiRatio b*sigmaRatio b) := by
    rw [show m=u*b from rfl,phiRatio_mul hcb,
      sigmaRatio_mul hcb]
    calc
      _ = 1-(phiRatio u*sigmaRatio u)*(phiRatio b*sigmaRatio b) := by ring
      _ = _ := by rw [hP]; ring
  have hE : 0<1-E := by
    change 0<1-(1-(1-y^3)*(1-z^3))
    have hyy := pow_lt_pow_left₀ hy1 hy (by decide : 3≠0)
    have hzz := pow_lt_pow_left₀ hz1 hz (by decide : 3≠0)
    simp only [sub_sub_cancel]
    exact mul_pos (by linarith) (by linarith)
  have hAle : A≤1 := by rw [←hA]; exact phiRatio_le_one _
  have hAn : 0≤A := by rw [←hA]; exact phiRatio_nonneg _
  obtain ⟨hd,hlo,herr⟩ := square_prime_gap_ratios hp hq hpq hp5 hbig (Or.inl hg) hphi hsigma
  change x≤1-phiRatio m at hd
  change 3/4≤phiRatio m at hlo
  change 1-phiRatio m*sigmaRatio m≤x^3+3*x^6 at herr
  let d := 1-phiRatio b
  let e := 1-phiRatio b*sigmaRatio b
  have hd0 : 0≤d := sub_nonneg.mpr (phiRatio_le_one b)
  have hbφ : 3/4≤phiRatio b := by
    rw [hM] at hlo
    have h := mul_le_mul_of_nonneg_right hAle (phiRatio_nonneg b)
    linarith
  have hco : (3/4)*d^2≤k*e :=
    (mul_le_mul_of_nonneg_right hbφ (sq_nonneg d)).trans (squarefree_cofactor_error hb)
  have hk0 : 0≤k := by dsimp [k]; positivity
  have he0 : 0≤e := (mul_nonneg (phiRatio_nonneg b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (squarefree_reciprocal_bounds hb).2
  have hε : (1-E)*e≤x^3+3*x^6-E := by rw [hME] at herr; dsimp [e]; linarith
  refine ⟨(mul_nonneg hE.le he0).trans hε,?_⟩
  have hgap : max 0 (x-y-z+y*z)≤A*d := by
    apply max_le
    · exact mul_nonneg hAn hd0
    · rw [hM] at hd
      dsimp [d]
      have heq : A=(1-y)*(1-z) := rfl
      nlinarith only [heq,hd]
  have hbound := pow_le_pow_left₀ (le_max_left 0 (x-y-z+y*z)) hgap 2
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℚ)≤3/4)) hE.le
  have h2 := mul_le_mul_of_nonneg_right hco (mul_nonneg (sq_nonneg A) hE.le)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε hk0) (sq_nonneg A)
  calc
    _ ≤ (3/4)*(A*d)^2*(1-E) := h1
    _ ≤ k*e*(A^2*(1-E)) := by nlinarith only [h2]
    _ = k*((1-E)*e)*A^2 := by ring
    _ ≤ _ := h3

private theorem double_cofactor_formulas {r s b : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r≠s)
    (hrb : r.Coprime b) (hsb : s.Coprime b) :
    (r^2*s^2*b).totient=r*(r-1)*(s*(s-1))*b.totient ∧
    σ 1 (r^2*s^2*b)=(r^2+r+1)*(s^2+s+1)*σ 1 b := by
  have hc := ((Nat.coprime_primes hr hs).mpr hrs).pow 2 2
  have hcb := Nat.coprime_mul_iff_left.mpr ⟨hrb.pow_left 2,hsb.pow_left 2⟩
  constructor
  · rw [Nat.totient_mul hcb,Nat.totient_mul hc,Nat.totient_prime_pow_succ hr 1,
      Nat.totient_prime_pow_succ hs 1,pow_one,pow_one]
  · rw [isMultiplicative_sigma.map_mul_of_coprime hcb,isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow hr,sigma_one_apply_prime_pow hs]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    ring

private theorem double_cofactor_parity {p q r s b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hpo : Odd p) (hqo : Odd q) (hro : Odd r) (hso : Odd s) (hbo : Odd b) (hb : Squarefree b)
    (hr : r.Prime) (hs : s.Prime) (hrs : r≠s) (hrb : r.Coprime b) (hsb : s.Coprime b)
    (hk : 1≤b.primeFactors.card)
    (hg : p^2*q+12=r^2*s^2*b)
    (hphi : (p^2*q).totient+r^2*s^2*b=(r^2*s^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*b=σ 1 (r^2*s^2*b)+p^2*q) :
    p%4=3 ∧ (2:ℤ)^b.primeFactors.card∣(p:ℤ)^4-13*p-6 := by
  let m := r^2*s^2*b
  let k := b.primeFactors.card
  have hd (a : ℕ) (ha : Odd a) : 2∣a-1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp ha; omega)
  obtain ⟨hF,hS⟩ := double_cofactor_formulas hr hs hrs hrb hsb
  have hφm : 2^(k+2)∣m.totient := by
    change _∣(r^2*s^2*b).totient
    rw [hF,show r*(r-1)*(s*(s-1))*b.totient=(r*s)*((r-1)*(s-1)*b.totient) by ring,pow_add,pow_two, mul_comm (2^k)]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (hd r hro) (hd s hso)) (odd_totient_two_pow hbo)) _
  have hσm : 2^k∣σ 1 m := by
    change _∣σ 1 (r^2*s^2*b)
    rw [hS]
    exact dvd_mul_of_dvd_right (squarefree_sigma_two_pow hb hbo) _
  have hφ : (p^2*q).totient+12=m.totient := by change p^2*q+12=m at hg; change _+m=m.totient+_ at hphi; omega
  have hσ : σ 1 (p^2*q)+12=σ 1 m := by change p^2*q+12=m at hg; change _+m=σ 1 m+_ at hsigma; omega
  constructor
  · have h8m : 8∣m.totient := (pow_dvd_pow 2 (show 3≤k+2 by dsimp [k]; omega)).trans hφm
    have hφp : (p^2*q).totient=p*(p-1)*(q-1) := by
      rw [Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),Nat.totient_prime hq,
        Nat.totient_prime_pow_succ hp 1,pow_one]
    by_contra! hfailed
    have ho := Nat.odd_iff.mp hpo
    have hp1 : 4∣p-1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hdφ : 8∣(p^2*q).totient := by
      rw [hφp,mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hp1 (hd q hqo)) _
    exact (by decide : ¬(8:ℕ)∣12) ((Nat.dvd_add_iff_right hdφ).mpr (hφ ▸ h8m))
  · have hφ' : (m.totient:ℤ)=((p^2*q).totient:ℤ)+12 := by exact_mod_cast hφ.symm
    have hσ' : (σ 1 m:ℤ)=(σ 1 (p^2*q):ℤ)+12 := by exact_mod_cast hσ.symm
    obtain ⟨u,hu⟩ := pow_two_divides_jump_polynomial_strong hp hq hpq hpo hφ' hσ'
      ((pow_dvd_pow 2 (show k+1≤k+2 by omega)).trans hφm) hσm
    rw [show (2:ℤ)^(k+1)=2^k*2 from pow_succ _ _] at hu
    exact ⟨u,by nlinarith only [hu]⟩

private theorem double_cofactor_equations {p q r s b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hs : s.Prime) (hrs : r≠s) (hrb : r.Coprime b) (hsb : s.Coprime b)
    (hrp : p+4≤r) (hsp : p+4≤ s) (hb : 1<b)
    (hg : p^2*q+12=r^2*s^2*b)
    (hphi : (p^2*q).totient+r^2*s^2*b=(r^2*s^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*b=σ 1 (r^2*s^2*b)+p^2*q) :
    let P : ℤ := p; let R : ℤ := r; let S : ℤ := s
    let B := R*S; let L := P^2+P+1
    ∃ J : ℤ, P^2*(P-1)-12=B*J ∧ 0<B-P*(R+S-1) ∧
      (P-1)*B*b=P*(R-1)*(S-1)*b.totient+J ∧
      (P^2*(R^2+R+1)*(S^2+S+1))*(σ 1 b:ℤ)=L*B^2*b+L*(P^2-12)+12*P^2 := by
  intro P R S B L
  let m := r^2*s^2*b
  obtain ⟨hF,hS⟩ := double_cofactor_formulas hr hs hrs hrb hsb
  have hMa : r*s∣m := ⟨r*s*b,by dsimp [m]; ring⟩
  have hMb : r*s∣m.totient := ⟨(r-1)*(s-1)*b.totient,by change _=_ ; rw [hF]; ring⟩
  have hgZ : P^2*q+12=B^2*b := by dsimp only [P,B,R,S]; push_cast at *; exact_mod_cast (show p^2*q+12=(r*s)^2*b by rw [hg]; ring)
  have hmZ : (m:ℤ)=(p:ℤ)^2*q+12 := by exact_mod_cast hg.symm
  obtain ⟨J,hJ⟩ := square_prime_common_defect_divides hp hq hpq hMa hMb hphi 12 hmZ
  push_cast at hJ
  change P^2*(P-1)-12=B*J at hJ
  have hφjump : (m.totient:ℤ)=((p^2*q).totient:ℤ)+12 := by
    change (p^2*q).totient+m=m.totient+p^2*q at hphi
    change p^2*q+12=m at hg
    exact_mod_cast (show m.totient=(p^2*q).totient+12 by omega)
  have hσjump : (σ 1 m:ℤ)=(σ 1 (p^2*q):ℤ)+12 := by
    change σ 1 (p^2*q)+m=σ 1 m+p^2*q at hsigma
    change p^2*q+12=m at hg
    exact_mod_cast (show σ 1 m=σ 1 (p^2*q)+12 by omega)
  have hφp : ((p^2*q).totient:ℤ)=P*(P-1)*(q-1) := by
    rw [Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),
      Nat.totient_prime_pow_succ hp 1,Nat.totient_prime hq,pow_one]
    dsimp only [P]
    push_cast [hp.one_lt.le,hq.one_lt.le]
    rfl
  have hσp : (σ 1 (p^2*q):ℤ)=L*(q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),
      sigma_one_apply_prime_pow hp,show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    dsimp only [L,P]
    push_cast
    ring
  rw [hφp] at hφjump
  rw [hσp] at hσjump
  change ((r^2*s^2*b).totient:ℤ)=_ at hφjump
  change (σ 1 (r^2*s^2*b):ℤ)=_ at hσjump
  rw [hF] at hφjump
  rw [hS] at hσjump
  push_cast [hr.one_lt.le,hs.one_lt.le] at hφjump hσjump
  change R*(R-1)*(S*(S-1))*b.totient=P*(P-1)*(q-1)+12 at hφjump
  change (R^2+R+1)*(S^2+S+1)*(σ 1 b:ℤ)=L*(q+1)+12 at hσjump
  have hR : 1<R := by dsimp only [R]; exact_mod_cast hr.one_lt
  have hS' : 1<S := by dsimp only [S]; exact_mod_cast hs.one_lt
  have hP : 1<P := by dsimp only [P]; exact_mod_cast hp.one_lt
  have hB : 0<B := mul_pos (by linarith) (by linarith)
  have hφ : (P-1)*B*b=P*(R-1)*(S-1)*b.totient+J := by
    apply mul_left_cancel₀ hB.ne'
    dsimp only [B] at hJ hgZ ⊢
    linear_combination -(P-1)*hgZ-P*hφjump+hJ
  have hσ : (P^2*(R^2+R+1)*(S^2+S+1))*(σ 1 b:ℤ)=L*B^2*b+L*(P^2-12)+12*P^2 := by
    linear_combination P^2*hσjump+L*hgZ
  have hPR : P≤R := by dsimp only [P,R]; exact_mod_cast (show p≤r by omega)
  have hPS : P≤S := by dsimp only [P,S]; exact_mod_cast (show p≤ s by omega)
  have hB' : P^2≤B := by
    rw [pow_two]; exact mul_le_mul hPR hPS (by omega) (by omega)
  have hJp : J<P := by
    by_contra! he
    have h1 := mul_le_mul_of_nonneg_left he hB.le
    have h2 := mul_le_mul_of_nonneg_right hB' (show 0≤P by omega)
    nlinarith only [hJ,h1,h2,sq_nonneg P]
  have hbφ : (1:ℤ)≤(b:ℤ)-b.totient := by
    have h := Nat.totient_lt b hb
    have hZ : (b.totient:ℤ)+1≤(b:ℤ) := by exact_mod_cast (show b.totient+1≤b by omega)
    omega
  have hprod : P≤P*(R-1)*(S-1) := by
    nlinarith only [mul_le_mul_of_nonneg_left (show 1≤R-1 by omega) (show 0≤P by omega),
      mul_le_mul_of_nonneg_left (show 1≤S-1 by omega) (show 0≤P*(R-1) from mul_nonneg (by omega) (by omega))]
  have hprod' := mul_le_mul_of_nonneg_left hbφ (show 0≤P*(R-1)*(S-1) by omega)
  have hx : 0<B-P*(R+S-1) := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show (0:ℤ)≤b by positivity)
    dsimp only [B] at hh hφ
    nlinarith only [hh,hφ,hprod,hprod',hJp]
  exact ⟨J,hJ,hx,hφ,hσ⟩

private def doubleSmallConditions (p r s k : ℕ) : Prop :=
  let x : ℚ := 1/p
  let y : ℚ := 1/r
  let z : ℚ := 1/s
  let A := (1-y)*(1-z)
  let E := 1-(1-y^3)*(1-z^3)
  p+4≤r ∧ p+4≤ s ∧ r<s ∧ (2:ℤ)^k∣(p:ℤ)^4-13*p-6 ∧
    0 < (r:ℤ)*s-(p:ℤ)*((r:ℤ)+s-1) ∧ 0≤x^3+3*x^6-E ∧
    (3/4)*(max 0 (x-y-z+y*z))^2*(1-E)≤(k:ℚ)*(x^3+3*x^6-E)*A^2

private instance (p r s k : ℕ) : Decidable (doubleSmallConditions p r s k) := by
  unfold doubleSmallConditions
  infer_instance

private def doubleSmallAt (i : ℕ) : Bool :=
  let p := 4*i+3
  if p<5 ∨ ¬p.Prime then false else
    let fs := (p^2*(p-1)-12).primeFactorsList
    fs.any fun r => fs.any fun s => (List.range' 1 34).any fun k =>
      decide (doubleSmallConditions p r s k ∧ ¬ (p=83 ∧ r=157 ∧ s=257 ∧ k=2))

set_option maxHeartbeats 0 in
private theorem doubleSmallAtCert : (List.range 100).any doubleSmallAt=false := by decide +kernel

private theorem double_small_cases {p r s k : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5≤p) (hp400 : p<400) (hp4 : p%4=3)
    (hd : ((r:ℤ)*s)∣(p:ℤ)^2*((p:ℤ)-1)-12) (hc : doubleSmallConditions p r s k) (hk : 1≤k) :
    p=83 ∧ r=157 ∧ s=257 ∧ k=2 := by
  let N := p^2*(p-1)-12
  let i := p/4
  have hI : 4*i+3=p := by dsimp [i]; omega
  have hi : i∈List.range 100 := List.mem_range.mpr (by dsimp [i]; omega)
  have hP : (5:ℤ)≤p := by exact_mod_cast hp5
  have hpSq := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤5) hP 2
  have hpD : 0<(p:ℤ)^2*((p:ℤ)-1)-12 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show 4≤(p:ℤ)-1 by omega) (sq_nonneg (p:ℤ)),hpSq]
  have h12 : 12≤p^2*(p-1) := by
    have hh : (12:ℤ)≤((p^2*(p-1):ℕ):ℤ) := by push_cast [hp.one_lt.le]; linarith [hpD]
    exact_mod_cast hh
  have hN : (N:ℤ)=(p:ℤ)^2*((p:ℤ)-1)-12 := by dsimp [N]; push_cast [hp.one_lt.le,h12]; rfl
  have hN0 : N≠0 := by intro he; rw [he,Nat.cast_zero] at hN; omega
  have hdiv : (r*s)∣N := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    simpa only [hN] using hd
  have hrl : r∈N.primeFactorsList := (Nat.mem_primeFactorsList hN0).mpr ⟨hr, (dvd_mul_right r s).trans hdiv⟩
  have hsl : s∈N.primeFactorsList := (Nat.mem_primeFactorsList hN0).mpr ⟨hs, (dvd_mul_left s r).trans hdiv⟩
  have hkn : (2:ℕ)^k∣p^4-13*p-6 := by
    have hh : 13*p+6≤p^4 := by
      have hpCub := pow_le_pow_left₀ (by decide : (0:ℕ)≤5) hp5 3
      have hm : 125*p≤p^3*p := Nat.mul_le_mul_right p hpCub
      rw [←pow_succ,show (3:ℕ)+1=4 by decide] at hm
      omega
    have hdK := hc.2.2.2.1
    apply Int.natCast_dvd_natCast.mp
    push_cast [show 13*p≤p^4 by omega,show 6≤p^4-13*p by omega]
    exact hdK
  have hk35 : k<35 := by
    have hh : 0<p^4-13*p-6 := by
      have hpCub := pow_le_pow_left₀ (by decide : (0:ℕ)≤5) hp5 3
      have hm : 125*p≤p^3*p := Nat.mul_le_mul_right p hpCub
      rw [←pow_succ,show (3:ℕ)+1=4 by decide] at hm
      omega
    by_contra! hY
    have he := Nat.le_of_dvd hh hkn
    have hlt := pow_le_pow_left₀ (Nat.zero_le p) (show p≤399 by omega) 4
    have hge := Nat.pow_le_pow_right (by decide : 0<2) hY
    norm_num at hlt hge
    omega
  by_contra hfail
  have hbad : doubleSmallAt i=true := by
    unfold doubleSmallAt
    simp only [hI,show ¬p<5 by omega,hp,not_true_eq_false,or_self,if_false]
    apply List.any_eq_true.mpr
    refine ⟨r,hrl,List.any_eq_true.mpr ⟨s,hsl,List.any_eq_true.mpr ⟨k,?_,?_⟩⟩⟩
    · exact List.mem_range'_1.mpr ⟨hk, by omega⟩
    · simpa only [decide_eq_true_eq] using And.intro hc hfail
  exact (List.any_eq_false.mp doubleSmallAtCert i hi) hbad

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem double_small_fixed_excluded {q b : ℕ} (hq : q.Prime) (hq83 : 83≠q)
    (hb : Squarefree b) (hb1 : 1<b) (hk : b.primeFactors.card=2) (hrb : (157:ℕ).Coprime b)
    (hsb : (257:ℕ).Coprime b)
    (hg : 83^2*q+12=157^2*257^2*b)
    (hphi : (83^2*q).totient+157^2*257^2*b=(157^2*257^2*b).totient+83^2*q)
    (hsigma : σ 1 (83^2*q)+157^2*257^2*b=σ 1 (157^2*257^2*b)+83^2*q) : False := by
  obtain ⟨J,hJ,_,hφ,hσ⟩ := double_cofactor_equations (by norm_num : Nat.Prime 83) hq hq83
    (by decide : Nat.Prime 157) (by decide : Nat.Prime 257) (by decide) hrb hsb
    (by decide) (by decide) hb1 hg hphi hsigma
  norm_num at hJ hφ hσ
  have hJ14 : J=14 := by linarith only [hJ]
  rw [hJ14] at hφ
  have hlen : b.primeFactorsList.length=2 := by
    rw [←hk,←Nat.toFinset_factors,List.toFinset_card_of_nodup hb.nodup_primeFactorsList]
  obtain ⟨x,y,hl⟩ := List.length_eq_two.mp hlen
  have hmem (a : ℕ) (ha : a∈[x,y]) : a.Prime := Nat.prime_of_mem_primeFactorsList (hl.symm ▸ ha)
  have hx := hmem x (by simp)
  have hy := hmem y (by simp)
  have hP : b=x*y := by
    have hh := Nat.prod_primeFactorsList hb.ne_zero
    rw [hl] at hh
    simpa using hh.symm
  have hnd := hb.nodup_primeFactorsList
  rw [hl] at hnd
  obtain ⟨hφP,hσP⟩ := list_totient_sigma hnd hmem
  simp only [List.prod_cons,List.prod_nil,mul_one,minusProd,plusProd,List.map_cons,List.map_nil,←hP] at hφP hσP
  rw [hφP,hP] at hφ
  rw [hσP,hP] at hσ
  push_cast [hx.one_lt.le,hy.one_lt.le] at hφ hσ
  have h1 : (6070:ℤ)*x*y+14=3314688*((x:ℤ)+y-1) := by linear_combination -hφ
  have h2 : (20772665512:ℤ)*x*y+48035989=11331562812861*((x:ℤ)+y+1) := by linear_combination -hσ
  have h := exactTail_complete hy.pos hx.pos h1 h2
  exact (by decide : exactTail 3314688 11331562812861 6070 20772665512 14 48035989≠true) h

private theorem double_square_small_upper_ordered {p q r s b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p≠q) (hr : r.Prime) (hs : s.Prime) (hrs : r<s)
    (hrp : p+4≤r) (hsp : p+4≤ s) (hb : Squarefree b) (hb1 : 1<b)
    (hrb : r.Coprime b) (hsb : s.Coprime b) (hm : 5≤(r^2*s^2*b).primeFactorsList.length)
    (hg : p^2*q+12=r^2*s^2*b)
    (hphi : (p^2*q).totient+r^2*s^2*b=(r^2*s^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*b=σ 1 (r^2*s^2*b)+p^2*q) : 400≤p := by
  let m := r^2*s^2*b
  have hp5 := (square_prime_bases_ge_five hp hq hpo hqo hpq hm (Or.inl hg) hphi hsigma).1
  have hm0 : m≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hs.ne_zero)) hb.ne_zero
  have hmin (t : ℕ) (ht : t∈m.primeFactorsList) : p+2≤t :=
    square_prime_partner_prime_gt hp hq (Nat.prime_of_mem_primeFactorsList ht) hpo hqo hpq
      (Nat.dvd_of_mem_primeFactorsList ht) hm (Or.inl hg) hphi hsigma
  have hbig : (p+2)^5≤ m := by
    have hpro := List.prod_map_le_prod_map₀ (s:=m.primeFactorsList) (fun _ => p+2) id (fun _ _ => Nat.zero_le _) hmin
    exact (Nat.pow_le_pow_right (by omega : 0<p+2) hm).trans
      (by simpa [List.map_const,Nat.prod_primeFactorsList hm0] using hpro)
  have hmo : Odd m := Nat.odd_iff.mpr (by
    have h := Nat.odd_iff.mp (show Odd (p^2*q) from hpo.pow.mul hqo)
    change p^2*q+12=m at hg
    omega)
  have hro := hr.odd_of_ne_two (by omega)
  have hso := hs.odd_of_ne_two (by omega)
  have hbo : Odd b := (Nat.odd_mul.mp hmo).2
  have hk : 1≤b.primeFactors.card := by
    by_contra! h
    have hl := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (show b.primeFactors.card=0 by omega))
    omega
  obtain ⟨hp4,hpow⟩ := double_cofactor_parity hp hq hpq hpo hqo hro hso hbo hb hr hs hrs.ne hrb hsb hk hg hphi hsigma
  obtain ⟨J,hJ,hX,_,_⟩ := double_cofactor_equations hp hq hpq hr hs hrs.ne hrb hsb hrp hsp hb1 hg hphi hsigma
  obtain ⟨hE,hcut⟩ := double_cofactor_cut hp hq hpq hr hs hrs.ne hb hrb hsb hp5 hbig hg hphi hsigma
  by_contra! hp400
  obtain ⟨rfl,rfl,rfl,hk2⟩ := double_small_cases hp hr hs hp5 hp400 hp4 ⟨J,hJ⟩
    ⟨hrp,hsp,hrs,hpow,hX,hE,hcut⟩ hk
  exact double_small_fixed_excluded hq hpq hb hb1 hk2 hrb hsb hg hphi hsigma

/-- For an upper double-square partner with any nonempty squarefree cofactor,
the square-times-prime endpoint's repeated base is at least 400. -/
theorem double_square_partner_base_ge_400 {p q r s b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p≠q) (hr : r.Prime) (hs : s.Prime) (hrs : r≠s)
    (hrp : p+4≤r) (hsp : p+4≤ s) (hb : Squarefree b) (hb1 : 1<b)
    (hrb : r.Coprime b) (hsb : s.Coprime b) (hm : 5≤(r^2*s^2*b).primeFactorsList.length)
    (hg : p^2*q+12=r^2*s^2*b)
    (hphi : (p^2*q).totient+r^2*s^2*b=(r^2*s^2*b).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*b=σ 1 (r^2*s^2*b)+p^2*q) : 400≤p := by
  rcases lt_or_gt_of_ne hrs with h|h
  · exact double_square_small_upper_ordered hp hq hpo hqo hpq hr hs h hrp hsp hb hb1 hrb hsb hm hg hphi hsigma
  · rw [mul_comm (r^2) (s^2)] at hm hg hphi hsigma
    exact double_square_small_upper_ordered hp hq hpo hqo hpq hs hr h hsp hrp hb hb1 hsb hrb hm hg hphi hsigma

private theorem double_singleton_large {p r s t q : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hp5 : 5≤p) (htp : p+2≤t) (hrp : p+4≤r) (hsp : p+4≤ s)
    (hg : p^2*q+12=r^2*s^2*t) {J : ℤ}
    (hJ : (p:ℤ)^2*((p:ℤ)-1)-12=(r:ℤ)*s*J) : (p:ℤ)^2+J^2≤12*(t:ℤ) := by
  let P : ℤ := p
  let B : ℤ := (r:ℤ)*s
  let T : ℤ := t
  have hpZ : 5≤P := by dsimp [P]; exact_mod_cast hp5
  have hBP : P^2≤B := by
    dsimp [P,B]; exact_mod_cast (show p^2≤r*s by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  have hB : 0<B := lt_of_lt_of_le (by positivity : 0<P^2) hBP
  change P^2*(P-1)-12=B*J at hJ
  have hj : 0<J := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hB.le h
    have h1 := mul_le_mul_of_nonneg_left (show 4≤P-1 by omega) (sq_nonneg P)
    have h2 : 25≤P^2 := by nlinarith only [hpZ,sq_nonneg (P-5)]
    nlinarith only [hJ,hh,h1,h2]
  have hjp : J<P := by
    by_contra! he
    have ha := mul_le_mul_of_nonneg_left he hB.le
    have hb := mul_le_mul_of_nonneg_right hBP (show 0≤P by omega)
    nlinarith only [hJ,ha,hb,sq_nonneg P]
  have hG : P^2*q+12=B^2*T := by
    dsimp [P,B,T]; exact_mod_cast (show p^2*q+12=(r*s)^2*t by rw [hg]; ring)
  have hdiv : P^2∣12*T-J^2 := by
    have hc0 : p.Coprime 12 := hp.coprime_iff_not_dvd.mpr fun hd => by
      have hl := hp.dvd_mul.mp (show p∣3*4 from hd)
      rcases hl with h|h
      · have := Nat.le_of_dvd (by decide : 0<3) h
        omega
      · have := Nat.le_of_dvd (by decide : 0<4) h
        omega
    have hc : IsCoprime (P^2) (12:ℤ) := by simpa [P] using (hc0.pow_left 2).isCoprime
    apply hc.dvd_of_dvd_mul_left
    refine ⟨(q:ℤ)*J^2-(P-1)*(B*J-12)*T,?_⟩
    linear_combination -J^2*hG+(B*J-12)*T*hJ
  have hJsq : J^2<P^2 := pow_lt_pow_left₀ hjp hj.le (by decide)
  have he : 12*T-J^2≠0 := by
    intro heq
    have hdivZ : (t:ℤ)∣(J.natAbs:ℤ)^2 := by
      rw [Int.natAbs_of_nonneg hj.le]
      exact ⟨12,by dsimp [T] at heq; linarith only [heq]⟩
    have hdivN : t∣J.natAbs^2 := by exact_mod_cast hdivZ
    have hJ0 : 0<J.natAbs := Int.natAbs_pos.mpr hj.ne'
    have hle := Nat.le_of_dvd hJ0 (ht.dvd_of_dvd_pow hdivN)
    have hleZ : (t:ℤ)≤J := by
      rw [←Int.natAbs_of_nonneg hj.le]
      exact_mod_cast hle
    have htZ : P+2≤T := by dsimp [P,T]; exact_mod_cast htp
    omega
  have hpos : 0<12*T-J^2 := by
    by_contra! h
    have hb := Int.le_of_dvd (show 0 < -(12*T-J^2) by omega) (Int.dvd_neg.mpr hdiv)
    have ht0 : 0≤T := by dsimp [T]; positivity
    nlinarith only [hb,hJsq,ht0]
  change P^2+J^2≤12*T
  linarith only [Int.le_of_dvd hpos hdiv]

private theorem square_prime_error_lower_num (p q m t s : ℚ) (hp : 5≤p) (hbig : (p+2)^5≤ m)
    (hM : m=p^2*q+12) (hT : t=p*(p-1)*(q-1)+12) (hS : s=(p^2+p+1)*(q+1)+12) :
    (1/p)^3-48*(1/p)^5≤1-t/m*(s/m) := by
  have hp0 : 0<p := by linarith
  have hm0 : 0< m := (by positivity : 0<(p+2)^5).trans_le hbig
  have hmp : p^5≤ m := (pow_le_pow_left₀ hp0.le (show p≤p+2 by linarith) 5).trans hbig
  have hp3 : p^3≤p^5 := by
    have hh := mul_nonneg (show 0≤p^3 by positivity) (show 0≤p^2-1 by nlinarith only [hp,sq_nonneg (p-5)])
    nlinarith only [hh]
  have hform : p^3*(m^2-t*s)-m^2 = p^7-p^4-12*((p+2)*m+2*p^4+p^3)+144*(p+1) := by
    rw [hM,hT,hS]
    ring
  have ha := mul_le_mul_of_nonneg_right (show p+2≤2*p by linarith) hm0.le
  have hb := mul_nonneg (show 0≤p^3 by positivity) (show 0≤p-1 by linarith)
  have hc := mul_le_mul_of_nonneg_left (hp3.trans hmp) (show 0≤p by positivity)
  have hd := mul_nonneg (show 0≤p^4 by positivity) (show 0≤p^3-1 by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤5) hp 3
    norm_num at h
    linarith)
  have he := mul_nonneg (show 0≤p+1 by linarith) (by norm_num : (0:ℚ)≤144)
  have hbound : -60*p*m≤p^3*(m^2-t*s)-m^2 := by nlinarith only [hform,ha,hb,hc,hd,he]
  have hmp' : (5/4)*p^3≤ m := by
    have hh := mul_nonneg (show 0≤p^3 by positivity) (show (0:ℚ)≤p^2-5/4 by nlinarith only [hp,sq_nonneg (p-5)])
    nlinarith only [hh,hmp]
  have hh := mul_le_mul_of_nonneg_right hbound (show 0≤p^2 by positivity)
  have hi := mul_le_mul_of_nonneg_right hmp' hm0.le
  have hfinal : (p^2-48)*m^2≤p^5*(m^2-t*s) := by nlinarith only [hh,hi]
  field_simp [hp0.ne',hm0.ne']
  nlinarith only [hfinal]
private theorem square_prime_error_lower {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp5 : 5≤p) (hbig : (p+2)^5≤ m) (hg : p^2*q+12=m)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) (hsigma : σ 1 (p^2*q)+m=σ 1 m+p^2*q) :
    (1/(p:ℚ))^3-48*(1/(p:ℚ))^5≤1-phiRatio m*sigmaRatio m := by
  have hc := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  rw [Nat.totient_mul hc,Nat.totient_prime hq,show (p^2).totient=p*(p-1) by
    simpa using Nat.totient_prime_pow_succ hp 1] at hphi
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq,
    sigma_one_apply_prime_pow hp] at hsigma
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at hsigma
  have hφ := congrArg (fun e : ℕ => (e:ℚ)) hphi
  push_cast [hp.one_lt.le,hq.one_lt.le] at hφ
  have hσ := congrArg (fun e : ℕ => (e:ℚ)) hsigma
  push_cast at hσ
  have hM : (m:ℚ)=(p:ℚ)^2*q+12 := by exact_mod_cast hg.symm
  exact square_prime_error_lower_num p q m m.totient (σ 1 m) (by exact_mod_cast hp5)
    (by exact_mod_cast hbig) hM (by linear_combination hM-hφ) (by linear_combination hM-hσ)

private theorem double_singleton_gap_num (p r s J a b c x : ℚ) (hp : 400≤p) (hx : x*p=1)
    (hr : p≤r) (hs : r≤ s) (ha : a*r=p) (hb : b*s=p) (hab : b≤a)
    (ha0 : 0≤a) (hb0 : 0≤b) (hc0 : 0≤c) (hc : c≤12*x)
    (hlo : 1≤a+b+c) (hhi : a+b≤1+x)
    (he : 1-48*x^2≤a^3+b^3+p*c^2) (hJ : r*s*J=p^2*(p-1)-12) :
    r-p≤480 ∧ p^2≤216*s ∧ J≤216 := by
  have hp0 : 0<p := by linarith
  have hx0 : 0<x := pos_of_mul_pos_left (by rw [hx]; norm_num) hp0.le
  have hx4 : x≤1/400 := by
    have h := mul_le_mul_of_nonneg_left hp hx0.le
    nlinarith only [h,hx]
  have hx2 : x^2≤x/400 := by nlinarith only [mul_le_mul_of_nonneg_right hx4 hx0.le]
  have hx3 : x^3≤x^2 := by nlinarith only [mul_le_mul_of_nonneg_right (show x≤1 by linarith) (sq_nonneg x)]
  have hpC := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc 2) hp0.le
  have hxp := congrArg (fun z : ℚ => x*z) hx
  have he' : 1-145*x≤a^3+b^3 := by nlinarith only [he,hpC,hxp,hx2,hx0]
  have hU := pow_le_pow_left₀ (add_nonneg ha0 hb0) hhi 3
  have hU' : (a+b)^3≤1+4*x := by nlinarith only [hU,hx2,hx3,hx0]
  have hsum : 97/100≤a+b := by linarith only [hlo,hc,hx4]
  have hprod := mul_le_mul_of_nonneg_right hsum (mul_nonneg ha0 hb0)
  have hab' : a*b≤54*x := by nlinarith only [he',hU',hprod,hx0]
  have haL : 97/200≤a := by linarith only [hsum,hab]
  have hb' : b≤216*x := by
    nlinarith only [hab',mul_le_mul_of_nonneg_right (show 1/4≤a by linarith) hb0]
  have hg : 1-a≤228*x := by linarith only [hb',hc,hlo]
  have hgap := mul_le_mul_of_nonneg_right hg hp0.le
  have hgap' : a*(r-p)≤228 := by nlinarith only [hgap,ha,hx]
  have hgap'' := mul_le_mul_of_nonneg_right haL (show 0≤r-p by linarith)
  have hS := mul_le_mul_of_nonneg_right hb' (show 0≤ s by linarith)
  have hSP := mul_le_mul_of_nonneg_right hS hp0.le
  have hXS := congrArg (fun z : ℚ => s*z) hx
  have hP : p^2≤216*s := by nlinarith only [hSP,congrArg (fun z : ℚ => p*z) hb,hXS]
  have hJ' : J≤216 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right hr (show 0≤ s by linarith)
    have hv := mul_le_mul_of_nonneg_right hh (show 0≤J by linarith)
    have hj := mul_le_mul_of_nonneg_left h.le (mul_nonneg hp0.le (show 0≤ s by linarith))
    have hk := mul_le_mul_of_nonneg_left hP hp0.le
    nlinarith only [hJ,hv,hj,hk,sq_nonneg p]
  exact ⟨by linarith only [hgap',hgap''],hP,hJ'⟩

private theorem one_minus_triple_product_le (x y z : ℚ) (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hx' : x≤1) (hy' : y≤1) :
    1-(1-x)*(1-y)*(1-z)≤x+y+z := by
  nlinarith only [mul_nonneg hx hy,
    mul_nonneg hz (show 0≤1-(1-x)*(1-y) by
      nlinarith only [mul_le_mul_of_nonneg_left hx' hy,hx]),
    mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

private theorem double_singleton_gap {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hrs : r<s) (hrt : r≠t) (hst : s≠t)
    (hp400 : 400≤p) (hrp : p+4≤r) (hsp : p+4≤ s) (htp : p+2≤t)
    (hbig : (p+2)^5≤r^2*s^2*t) (hg : p^2*q+12=r^2*s^2*t)
    (hphi : (p^2*q).totient+r^2*s^2*t=(r^2*s^2*t).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*t=σ 1 (r^2*s^2*t)+p^2*q) :
    ∃ J : ℤ, 0<J ∧ J≤216 ∧ r-p≤480 ∧ p^2≤216*s ∧
      (p:ℤ)^2*((p:ℤ)-1)-12=(r:ℤ)*s*J ∧
      ((r:ℤ)*s-(p:ℤ)*((r:ℤ)+s-1))*(t:ℤ)=(p:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-J ∧
      0<(r:ℤ)*s-(p:ℤ)*((r:ℤ)+s-1) := by
  have hp5 : 5≤p := by omega
  obtain ⟨J,hJ,hX,hF,_⟩ := double_cofactor_equations hp hq hpq hr hs hrs.ne
    ((Nat.coprime_primes hr ht).mpr hrt) ((Nat.coprime_primes hs ht).mpr hst)
    hrp hsp ht.one_lt hg hphi hsigma
  have hlarge := double_singleton_large hp ht hp5 htp hrp hsp hg hJ
  let m := r^2*s^2*t
  obtain ⟨hdef,_,_⟩ := square_prime_gap_ratios hp hq hpq hp5 hbig (Or.inl hg) hphi hsigma
  have he := square_prime_error_lower hp hq hpq hp5 hbig hg hphi hsigma
  change 1/(p:ℚ)≤1-phiRatio m at hdef
  change (1/(p:ℚ))^3-48*(1/(p:ℚ))^5≤1-phiRatio m*sigmaRatio m at he
  let P : ℚ := p; let R : ℚ := r; let S : ℚ := s; let T : ℚ := t
  have hP : 0<P := by dsimp [P]; exact_mod_cast hp.pos
  have hR : 0<R := by dsimp [R]; exact_mod_cast hr.pos
  have hS : 0<S := by dsimp [S]; exact_mod_cast hs.pos
  have hT : 0<T := by dsimp [T]; exact_mod_cast ht.pos
  have hR1 : (1:ℚ)<R := by dsimp [R]; exact_mod_cast hr.one_lt
  have hS1 : (1:ℚ)<S := by dsimp [S]; exact_mod_cast hs.one_lt
  have hT1 : (1:ℚ)<T := by dsimp [T]; exact_mod_cast ht.one_lt
  have hc := ((Nat.coprime_primes hr hs).mpr hrs.ne).pow 2 2
  have hct : (r^2*s^2).Coprime t := Nat.coprime_mul_iff_left.mpr
    ⟨((Nat.coprime_primes hr ht).mpr hrt).pow_left 2,((Nat.coprime_primes hs ht).mpr hst).pow_left 2⟩
  have hAnd : phiRatio m=(1-1/R)*(1-1/S)*(1-1/T) := by
    rw [show m=(r^2*s^2)*t from rfl,phiRatio_mul hct,phiRatio_mul hc,
      phiRatio_prime_pow (k:=1) hr,phiRatio_prime_pow (k:=1) hs,
      show phiRatio t=1-1/T by simpa [T] using phiRatio_prime_pow (k:=0) ht]
  have hProd : phiRatio m*sigmaRatio m=(1-(1/R)^3)*(1-(1/S)^3)*(1-(1/T)^2) := by
    rw [show m=(r^2*s^2)*t from rfl,phiRatio_mul hct,sigmaRatio_mul hct,
      phiRatio_mul hc,sigmaRatio_mul hc]
    have h₁ : phiRatio (r^2)*sigmaRatio (r^2)=1-(1/R)^3 := by
      have h := prime_pow_error (k:=1) hr
      simp only [one_div,inv_pow,show 1+1=2 by decide,show 1+2=3 by decide] at h ⊢
      dsimp [R]
      linarith only [h]
    have h₂ : phiRatio (s^2)*sigmaRatio (s^2)=1-(1/S)^3 := by
      have h := prime_pow_error (k:=1) hs
      simp only [one_div,inv_pow,show 1+1=2 by decide,show 1+2=3 by decide] at h ⊢
      dsimp [S]
      linarith only [h]
    have h₃ : phiRatio t*sigmaRatio t=1-(1/T)^2 := by
      have h := prime_pow_error (k:=0) ht
      simp only [Nat.zero_add,pow_one,one_div,inv_pow] at h ⊢
      dsimp [T]
      linarith only [h]
    calc
      _ = (phiRatio (r^2)*sigmaRatio (r^2))*(phiRatio (s^2)*sigmaRatio (s^2))*(phiRatio t*sigmaRatio t) := by ring
      _ = _ := by rw [h₁,h₂,h₃]
  have hRS : R≤S := by dsimp [R,S]; exact_mod_cast hrs.le
  have hPR : P≤R := by dsimp [P,R]; exact_mod_cast (show p≤r by omega)
  have hPS : P≤S := hPR.trans hRS
  have hpZ : 400≤P := by dsimp [P]; exact_mod_cast hp400
  have hB : P^2≤R*S := by simpa [pow_two] using mul_le_mul hPR hPS hP.le hR.le
  have hx : 0<R*S-P*(R+S-1) := by dsimp [R,S,P]; exact_mod_cast hX
  have huR : 1/R≤1 := (div_le_iff₀ hR).mpr (by linarith)
  have huS : 1/S≤1 := (div_le_iff₀ hS).mpr (by linarith)
  have huT : 1/T≤1 := (div_le_iff₀ hT).mpr (by linarith)
  have ha0 : 0≤P/R := div_nonneg hP.le hR.le
  have hb0 : 0≤P/S := div_nonneg hP.le hS.le
  have ht0 : 0≤P/T := div_nonneg hP.le hT.le
  have htq : P^2≤12*T := by
    have h := (show (p:ℤ)^2≤12*(t:ℤ) by nlinarith only [hlarge,sq_nonneg J])
    dsimp [P,T]
    exact_mod_cast h
  have hcb : P/T≤12*(1/P) := by
    have h' : P/T≤12/P := by
      apply (div_le_div_iff₀ hT hP).mpr
      simpa [pow_two] using htq
    simpa [div_eq_mul_inv] using h'
  have hsum : 1≤P/R+P/S+P/T := by
    change 1/P≤1-phiRatio m at hdef
    rw [hAnd] at hdef
    have hd := one_minus_triple_product_le (1/R) (1/S) (1/T) (by positivity) (by positivity) (by positivity) huR huS
    have hh := mul_le_mul_of_nonneg_left (hdef.trans hd) hP.le
    rw [show P*(1/P)=1 by field_simp] at hh
    simpa only [mul_add,mul_one_div] using hh
  have hsum' : P/R+P/S≤1+1/P := by
    have hl : P/R+P/S≤1+P/(R*S) := by
      rw [show P/R+P/S=P*(R+S)/(R*S) by field_simp [hR.ne',hS.ne']; ring]
      apply (div_le_iff₀ (mul_pos hR hS)).mpr
      field_simp [hR.ne',hS.ne']
      nlinarith only [hx,mul_pos hR hS]
    have hh : P/(R*S)≤1/P := (div_le_div_iff₀ (mul_pos hR hS) hP).mpr (by simpa [pow_two] using hB)
    linarith only [hl,hh]
  have herr : 1-48*(1/P)^2≤(P/R)^3+(P/S)^3+P*(P/T)^2 := by
    rw [hProd] at he
    have hh := one_minus_triple_product_le ((1/R)^3) ((1/S)^3) ((1/T)^2)
      (by positivity) (by positivity) (by positivity)
      (by simpa using pow_le_pow_left₀ (show 0≤1/R by positivity) huR 3)
      (by simpa using pow_le_pow_left₀ (show 0≤1/S by positivity) huS 3)
    have heq : 1-48*(1/P)^2=P^3*((1/P)^3-48*(1/P)^5) := by field_simp [hP.ne']
    have hh' : (P/R)^3+(P/S)^3+P*(P/T)^2=P^3*((1/R)^3+(1/S)^3+(1/T)^2) := by
      rw [mul_add,mul_add]; simp only [div_eq_mul_inv]; ring
    rw [heq,hh']
    exact mul_le_mul_of_nonneg_left (he.trans hh) (by positivity)
  have hJq : R*S*(J:ℚ)=P^2*(P-1)-12 := by dsimp [R,S,P]; exact_mod_cast hJ.symm
  obtain ⟨hgap,hsize,hqJ⟩ := double_singleton_gap_num P R S (J:ℚ) (P/R) (P/S) (P/T) (1/P) hpZ
    (by field_simp) hPR hRS (by field_simp) (by field_simp)
    (div_le_div_of_nonneg_left hP.le hR hRS) ha0 hb0 ht0 hcb hsum hsum' herr hJq
  have hj0 : 0<J := by
    have hJ' : 0<(r:ℤ)*s*J := by
      rw [←hJ]
      have hpZ : (5:ℤ)≤p := by exact_mod_cast hp5
      have hh := mul_le_mul_of_nonneg_left (show 4≤(p:ℤ)-1 by omega) (sq_nonneg (p:ℤ))
      have hsq : (25:ℤ)≤(p:ℤ)^2 := by nlinarith only [hpZ,sq_nonneg ((p:ℤ)-5)]
      nlinarith only [hh,hsq]
    exact pos_of_mul_pos_right hJ' (by positivity)
  refine ⟨J,hj0,by exact_mod_cast hqJ,?_,?_,hJ,?_,hX⟩
  · dsimp [R,P] at hgap
    rw [←Nat.cast_sub (show p≤r by omega)] at hgap
    exact_mod_cast hgap
  · dsimp [P,S] at hsize
    exact_mod_cast hsize
  · rw [Nat.totient_prime ht] at hF
    push_cast [ht.one_lt.le] at hF
    linear_combination -hF

private def doubleGapTrial (h r j : ℕ) : Bool :=
  let p := r-h
  let N := p^2*(p-1)-12
  let s := (N/r)/j
  let X := (r:ℤ)*s-(p:ℤ)*((r:ℤ)+s-1)
  decide (400≤p ∧ p%4=3 ∧ r<s ∧ p^2≤216*s ∧ r*s*j=N ∧ 0<X ∧
    X ∣ (p:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-(j:ℤ))

private def doubleGapAt (i : ℕ) : Bool :=
  let h := 2*i+4
  (h^2*(h+1)+12).primeFactorsList.any fun r =>
    if r-h<400 ∨ (r-h)%4≠3 then false else (List.range' 1 216).any (doubleGapTrial h r)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert0 : (List.range' 0 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert1 : (List.range' 20 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert2 : (List.range' 40 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert3 : (List.range' 60 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert4 : (List.range' 80 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert5 : (List.range' 100 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert6 : (List.range' 120 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert7 : (List.range' 140 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert8 : (List.range' 160 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert9 : (List.range' 180 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert10 : (List.range' 200 20).any doubleGapAt=false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubleGapCert11 : (List.range' 220 19).any doubleGapAt=false := by decide +kernel

private theorem doubleGapAt_false {i : ℕ} (hi : i<239) : doubleGapAt i≠true := by
  by_cases hi0 : i<20
  · exact (List.any_eq_false.mp doubleGapCert0) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi1 : i<40
  · exact (List.any_eq_false.mp doubleGapCert1) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi2 : i<60
  · exact (List.any_eq_false.mp doubleGapCert2) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi3 : i<80
  · exact (List.any_eq_false.mp doubleGapCert3) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi4 : i<100
  · exact (List.any_eq_false.mp doubleGapCert4) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi5 : i<120
  · exact (List.any_eq_false.mp doubleGapCert5) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi6 : i<140
  · exact (List.any_eq_false.mp doubleGapCert6) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi7 : i<160
  · exact (List.any_eq_false.mp doubleGapCert7) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi8 : i<180
  · exact (List.any_eq_false.mp doubleGapCert8) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi9 : i<200
  · exact (List.any_eq_false.mp doubleGapCert9) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hi10 : i<220
  · exact (List.any_eq_false.mp doubleGapCert10) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact (List.any_eq_false.mp doubleGapCert11) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

private theorem no_double_singleton_gap {p r s t : ℕ} (hr : r.Prime) (hpo : Odd p) (hro : Odd r)
    (hp400 : 400≤p) (hp4 : p%4=3) (hrp : p+4≤r) (hrs : r<s) {J : ℤ}
    (hJ0 : 0<J) (hJcap : J≤216) (hgap : r-p≤480) (hsize : p^2≤216*s)
    (hJ : (p:ℤ)^2*((p:ℤ)-1)-12=(r:ℤ)*s*J)
    (hF : ((r:ℤ)*s-(p:ℤ)*((r:ℤ)+s-1))*(t:ℤ)=(p:ℤ)*((r:ℤ)-1)*((s:ℤ)-1)-J)
    (hX : 0<(r:ℤ)*s-(p:ℤ)*((r:ℤ)+s-1)) : False := by
  let h := r-p
  let i := (h-4)/2
  let j := J.natAbs
  have hJcast : (j:ℤ)=J := Int.natAbs_of_nonneg hJ0.le
  have hj0 : 0<j := by exact_mod_cast (show (0:ℤ)<(j:ℤ) by simpa [hJcast] using hJ0)
  have hjcap : j≤216 := by exact_mod_cast (show (j:ℤ)≤216 from hJcast ▸ hJcap)
  have hh : 2*i+4=h := by
    have hp := Nat.odd_iff.mp hpo
    have hr := Nat.odd_iff.mp hro
    dsimp [i,h]
    omega
  have hi : i<239 := by dsimp [h] at hh; omega
  have hrn : r-h=p := by dsimp [h]; omega
  have hhZ : (h:ℤ)=(r:ℤ)-p := Nat.cast_sub (by omega)
  have hd : r∣h^2*(h+1)+12 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    refine ⟨(r:ℤ)^2-(3*(h:ℤ)+1)*r+3*(h:ℤ)^2+2*(h:ℤ)-(s:ℤ)*J,?_⟩
    rw [hhZ]
    linear_combination -hJ
  have hmem : r∈(h^2*(h+1)+12).primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨hr,hd⟩
  have hP5 : 5≤p := by omega
  have hN12 : 12≤p^2*(p-1) := by
    have hq := pow_le_pow_left₀ (Nat.zero_le 5) hP5 2
    have hh := Nat.mul_le_mul hq (show 4≤p-1 by omega)
    exact (by decide : 12≤5^2*4).trans hh
  have hN : p^2*(p-1)-12=r*s*j := by
    apply Int.natCast_inj.mp
    push_cast [show 1≤p by omega,hN12]
    rw [hJcast]
    exact hJ
  have hS : ((p^2*(p-1)-12)/r)/j=s := by
    rw [hN,mul_assoc,Nat.mul_div_cancel_left _ hr.pos,Nat.mul_div_cancel _ hj0]
  have hAt : doubleGapAt i=true := by
    unfold doubleGapAt
    rw [hh]
    apply List.any_eq_true.mpr
    refine ⟨r,hmem,?_⟩
    simp only [hrn,show ¬p<400 by omega,hp4,ne_eq,not_true_eq_false,or_self,if_false]
    apply List.any_eq_true.mpr
    refine ⟨j,List.mem_range'_1.mpr ⟨by omega,by omega⟩,?_⟩
    unfold doubleGapTrial
    simp only [hrn,hS,decide_eq_true_eq]
    exact ⟨hp400,hp4,hrs,hsize,hN.symm,hX,⟨t,by rw [hJcast]; exact hF.symm⟩⟩
  exact doubleGapAt_false hi hAt

private theorem no_double_singleton_ordered {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p≠q) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrs : r<s) (hrt : r≠t) (hst : s≠t) (hm : 5≤(r^2*s^2*t).primeFactorsList.length)
    (hg : p^2*q+12=r^2*s^2*t ∨ r^2*s^2*t+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*s^2*t=(r^2*s^2*t).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*t=σ 1 (r^2*s^2*t)+p^2*q) : False := by
  let m := r^2*s^2*t
  have hm0 : m≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hs.ne_zero)) ht.ne_zero
  have hp5 := (square_prime_bases_ge_five hp hq hpo hqo hpq hm hg hphi hsigma).1
  have hmin (a : ℕ) (ha : a∈m.primeFactorsList) : p+2≤a :=
    square_prime_partner_prime_gt hp hq (Nat.prime_of_mem_primeFactorsList ha) hpo hqo hpq
      (Nat.dvd_of_mem_primeFactorsList ha) hm hg hphi hsigma
  have hbig : (p+2)^5≤ m := by
    have hpro := List.prod_map_le_prod_map₀ (s:=m.primeFactorsList) (fun _ => p+2) id (fun _ _ => Nat.zero_le _) hmin
    exact (Nat.pow_le_pow_right (by omega : 0<p+2) hm).trans
      (by simpa [List.map_const,Nat.prod_primeFactorsList hm0] using hpro)
  have hr2 : r^2∣m := ⟨s^2*t,by dsimp [m]; ring⟩
  have hs2 : s^2∣m := ⟨r^2*t,by dsimp [m]; ring⟩
  have ht1 : t∣m := dvd_mul_left _ _
  have ht2 : p+2≤t := hmin _ ((Nat.mem_primeFactorsList hm0).mpr ⟨ht,ht1⟩)
  have hrepeat {a : ℕ} (ha : a.Prime) (hd : a^2∣m) : p+4≤a := by
    have ha2 := hmin _ ((Nat.mem_primeFactorsList hm0).mpr ⟨ha,(dvd_pow_self a (by decide : 2≠0)).trans hd⟩)
    have hao := ha.odd_of_ne_two (by omega)
    have hne : a≠p+2 := by
      rintro rfl
      exact no_close_repeated_prime hp hq hpq hp5 ha hm hmin hg hphi hsigma hd
    have hh := Nat.odd_iff.mp hao
    have hp := Nat.odd_iff.mp hpo
    omega
  have hr4 := hrepeat hr hr2
  have hs4 := hrepeat hs hs2
  have hro := hr.odd_of_ne_two (by omega)
  have hso := hs.odd_of_ne_two (by omega)
  have hto := ht.odd_of_ne_two (by omega)
  have hrt' := (Nat.coprime_primes hr ht).mpr hrt
  have hst' := (Nat.coprime_primes hs ht).mpr hst
  obtain ⟨hT,_⟩ := double_cofactor_formulas hr hs hrs.ne hrt' hst'
  have hD : r*s∣m := ⟨r*s*t,by dsimp [m]; ring⟩
  have hDT : r*s∣m.totient := by
    refine ⟨(r-1)*(s-1)*t.totient,?_⟩
    change (r^2*s^2*t).totient=_
    rw [hT]
    ring
  rcases hg with hg|hg
  · have htcard : 1≤t.primeFactors.card := by rw [ht.primeFactors]; simp
    have htfree := ht.squarefree
    have hp400 := double_square_partner_base_ge_400 hp hq hpo hqo hpq hr hs hrs.ne hr4 hs4 htfree
      ht.one_lt hrt' hst' hm hg hphi hsigma
    obtain ⟨hp4,_⟩ := double_cofactor_parity hp hq hpq hpo hqo hro hso hto htfree hr hs hrs.ne hrt' hst' htcard hg hphi hsigma
    obtain ⟨J,hJ0,hJcap,hgap,hsize,hJ,hF,hX⟩ :=
      double_singleton_gap hp hq hpq hr hs ht hrs hrt hst hp400 hr4 hs4 ht2 hbig hg hphi hsigma
    exact no_double_singleton_gap hr hpo hro hp400 hp4 hr4 hrs hJ0 hJcap hgap hsize hJ hF hX
  · exact no_two_repeated_factors_in_lower_partner hp hq hpq hr hs hp5 hr4 hs4 hD hDT hg hphi

/-- An odd square times a prime cannot have a double-square partner with a single prime cofactor. -/
theorem no_double_singleton_partner {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p≠q) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrs : r≠s) (hrt : r≠t) (hst : s≠t) (hm : 5≤(r^2*s^2*t).primeFactorsList.length)
    (hg : p^2*q+12=r^2*s^2*t ∨ r^2*s^2*t+12=p^2*q)
    (hphi : (p^2*q).totient+r^2*s^2*t=(r^2*s^2*t).totient+p^2*q)
    (hsigma : σ 1 (p^2*q)+r^2*s^2*t=σ 1 (r^2*s^2*t)+p^2*q) : False := by
  rcases lt_or_gt_of_ne hrs with h|h
  · exact no_double_singleton_ordered hp hq hpo hqo hpq hr hs ht h hrt hst hm hg hphi hsigma
  · rw [mul_comm (r^2) (s^2)] at hm hg hphi hsigma
    exact no_double_singleton_ordered hp hq hpo hqo hpq hs hr ht h hst hrt hm hg hphi hsigma

private def repeatBudget (n : ℕ) := n.primeFactorsList.length - n.primeFactors.card

private theorem repeatBudget_mul {a b : ℕ} (ha : a≠0) (hb : b≠0) (hc : a.Coprime b) :
    repeatBudget (a*b)=repeatBudget a+repeatBudget b := by
  have hlen := (Nat.perm_primeFactorsList_mul ha hb).length_eq
  rw [List.length_append] at hlen
  have ha' := List.toFinset_card_le a.primeFactorsList
  have hb' := List.toFinset_card_le b.primeFactorsList
  unfold repeatBudget
  rw [hlen,Nat.primeFactors_mul ha hb,Finset.card_union_of_disjoint hc.disjoint_primeFactors]
  change a.primeFactors.card≤a.primeFactorsList.length at ha'
  change b.primeFactors.card≤b.primeFactorsList.length at hb'
  omega

private theorem repeatBudget_prime_pow {r e : ℕ} (hr : r.Prime) (he : e≠0) :
    repeatBudget (r^e)=e-1 := by
  simp [repeatBudget,hr.primeFactorsList_pow,Nat.primeFactors_prime_pow he hr]

private theorem repeatBudget_zero {n : ℕ} (hn : n≠0) : repeatBudget n=0 ↔ Squarefree n := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn]
  have h := List.toFinset_card_le n.primeFactorsList
  change n.primeFactors.card≤n.primeFactorsList.length at h
  unfold repeatBudget
  rw [Nat.sub_eq_zero_iff_le]
  constructor
  · intro hc
    have he : n.primeFactors.card=n.primeFactorsList.length := by omega
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp he
  · intro hc
    exact (List.toFinset_card_of_nodup hc).symm.le

private theorem repeatBudget_witness {n : ℕ} (hn : n≠0) :
    ∃ d : ℕ, d∣n ∧ d∣n.totient ∧ d.primeFactorsList.length=repeatBudget n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one => exact ⟨1,by simp,by simp,by simp [repeatBudget]⟩
  | prime_pow r e hr he =>
    cases e with
    | zero => omega
    | succ e =>
      refine ⟨r^e,pow_dvd_pow _ (by omega),?_,?_⟩
      · rw [Nat.totient_prime_pow_succ hr]; exact dvd_mul_right _ _
      · simp [hr.primeFactorsList_pow,repeatBudget_prime_pow hr (Nat.succ_ne_zero e)]
  | coprime a b ha hb hc iha ihb =>
    obtain ⟨d,hd,hdφ,hdL⟩ := iha (by omega)
    obtain ⟨e,he,heφ,heL⟩ := ihb (by omega)
    refine ⟨d*e,mul_dvd_mul hd he,?_,?_⟩
    · rw [Nat.totient_mul hc]; exact mul_dvd_mul hdφ heφ
    · have hd0 : d≠0 := by rintro rfl; simp at hd; omega
      have he0 : e≠0 := by rintro rfl; simp at he; omega
      rw [(Nat.perm_primeFactorsList_mul hd0 he0).length_eq,List.length_append,hdL,heL,
        repeatBudget_mul (by omega) (by omega) hc]

private theorem split_repeated {m : ℕ} (hm : m≠0) (hs : ¬Squarefree m) :
    ∃ r e b : ℕ, r.Prime ∧ 2≤e ∧ b≠0 ∧ r.Coprime b ∧ m=r^e*b ∧
      repeatBudget m=e-1+repeatBudget b := by
  rw [Nat.squarefree_iff_factorization_le_one hm] at hs
  push Not at hs
  obtain ⟨r,hr⟩ := hs
  have hrp : r.Prime := by
    by_contra hh
    have hzero := Nat.factorization_eq_zero_of_not_prime m hh
    omega
  let b := ordCompl[r] m
  have hb : b≠0 := (Nat.ordCompl_pos r hm).ne'
  have hc : r.Coprime b := Nat.coprime_ordCompl hrp hm
  let e := m.factorization r
  have he : 2≤e := by dsimp [e]; omega
  have hM : m=r^e*b := (Nat.ordProj_mul_ordCompl_eq_self m r).symm
  refine ⟨r,e,b,hrp,he,hb,hc,hM,?_⟩
  rw [hM,repeatBudget_mul (pow_ne_zero _ hrp.ne_zero) hb (hc.pow_left _),
    repeatBudget_prime_pow hrp (by omega)]

private theorem partner_repeat_shapes {m : ℕ} (hm : m≠0) (hB : repeatBudget m≤2) :
    Squarefree m ∨
    (∃ r b, r.Prime ∧ Squarefree b ∧ r.Coprime b ∧ m=r^2*b) ∨
    (∃ r b, r.Prime ∧ Squarefree b ∧ r.Coprime b ∧ m=r^3*b) ∨
    (∃ r s b, r.Prime ∧ s.Prime ∧ r≠s ∧ Squarefree b ∧ r.Coprime b ∧ s.Coprime b ∧ m=r^2*s^2*b) := by
  by_cases hs : Squarefree m
  · exact Or.inl hs
  right
  obtain ⟨r,e,b,hr,he,hb,hc,hM,hcost⟩ := split_repeated hm hs
  by_cases hb' : Squarefree b
  · have he' : e=2 ∨ e=3 := by omega
    rcases he' with rfl|rfl
    · exact Or.inl ⟨r,b,hr,hb',hc,hM⟩
    · exact Or.inr (Or.inl ⟨r,b,hr,hb',hc,hM⟩)
  · obtain ⟨s,f,c,hs,hf,hc0,hsc,hbM,hbc⟩ := split_repeated hb hb'
    have hcf : Squarefree c := (repeatBudget_zero hc0).mp (by omega)
    have he2 : e=2 := by omega
    have hf2 : f=2 := by omega
    subst e f
    have hsb : s ∣ b := hbM ▸ dvd_mul_of_dvd_left (dvd_pow_self s (by decide : 2≠0)) c
    have hrc : r.Coprime c := hc.coprime_dvd_right (hbM ▸ dvd_mul_left c (s^2))
    have hrs : r≠s := by
      intro h
      subst s
      exact (hr.coprime_iff_not_dvd.mp hc) hsb
    exact Or.inr (Or.inr ⟨r,s,c,hr,hs,hrs,hcf,hrc,hsc,by rw [hM,hbM,mul_assoc]⟩)

private theorem square_prime_common_bound {p q m d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hp5 : 5≤p) (hm : m≠0) (hd : d∣m) (hdt : d∣m.totient)
    (hmin : ∀ t∈m.primeFactorsList, p+2≤t)
    (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) : d.primeFactorsList.length≤2 := by
  have hd0 : d≠0 := by rintro rfl; simp at hd; omega
  have hd' : ∀ t∈d.primeFactorsList, p+2≤t := by
    intro t ht
    have h := (Nat.mem_primeFactorsList hd0).mp ht
    exact hmin t ((Nat.mem_primeFactorsList hm).mpr ⟨h.1,h.2.trans hd⟩)
  by_contra! hb
  have hprod : (p+2)^3≤d := calc
    _ ≤ (p+2)^d.primeFactorsList.length := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ d.primeFactorsList.prod := List.pow_card_le_prod _ _ hd'
    _ = d := Nat.prod_primeFactorsList hd0
  have hpZ : (5:ℤ)≤p := by exact_mod_cast hp5
  have hpSq : (25:ℤ)≤(p:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hp5 2
  have hP : 12 < (p:ℤ)^2*(p-1) := by
    have hc := mul_le_mul hpSq (show (4:ℤ)≤(p:ℤ)-1 by omega) (by decide) (sq_nonneg (p:ℤ))
    nlinarith only [hc]
  have hU : (p:ℤ)^2*(p-1)+12 < ((p:ℤ)+2)^3 := by nlinarith only [hpZ,hpSq]
  have hprodz : ((p:ℤ)+2)^3≤d := by exact_mod_cast hprod
  have hAux (δ : ℤ) (hlo : -12≤δ) (hhi : δ≤12) (hM : (m:ℤ)=(p:ℤ)^2*q+δ) : False := by
    have h := square_prime_common_defect_divides hp hq hpq hd hdt hphi δ hM
    have hle := Int.le_of_dvd (show 0 < (p:ℤ)^2*((p:ℤ)-1)-δ by linarith only [hP,hhi]) h
    linarith only [hle,hlo,hU,hprodz]
  rcases hg with h|h
  · exact hAux 12 (by decide) (by decide) (by exact_mod_cast h.symm)
  · have hZ : (m:ℤ)+12=(p:ℤ)^2*q := by exact_mod_cast h
    exact hAux (-12) (by decide) (by decide) (by linarith only [hZ])

private theorem square_prime_repeat_budget {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hp5 : 5≤p) (hm : m≠0) (hmin : ∀ t∈m.primeFactorsList, p+2≤t)
    (hg : p^2*q+12=m ∨ m+12=p^2*q)
    (hphi : (p^2*q).totient+m=m.totient+p^2*q) : repeatBudget m≤2 := by
  obtain ⟨d,hd,hdφ,he⟩ := repeatBudget_witness hm
  rw [←he]
  exact square_prime_common_bound hp hq hpq hp5 hm hd hdφ hmin hg hphi

end A056777Powerful


theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.H3 := by
  intro p q m hp hq hpo hqo hpq hm hmo hns hg hphi hsigma _ _ _
  have hm0 : m≠0 := by rintro rfl; simp at hm
  have hm5 : 5≤ m.primeFactorsList.length := hm.ge
  have hp5 := (A056777Powerful.square_prime_bases_ge_five hp hq hpo hqo hpq hm5 hg hphi hsigma).1
  have hmin (a : ℕ) (ha : a∈m.primeFactorsList) : p+2≤a :=
    A056777Powerful.square_prime_partner_prime_gt hp hq (Nat.prime_of_mem_primeFactorsList ha) hpo hqo hpq
      (Nat.dvd_of_mem_primeFactorsList ha) hm5 hg hphi hsigma
  have hB := A056777Powerful.square_prime_repeat_budget hp hq hpq hp5 hm0 hmin hg hphi
  rcases A056777Powerful.partner_repeat_shapes hm0 hB with hs|hs|hs|hs
  · exact hns hs
  · obtain ⟨r,b,hr,hb,hc,rfl⟩ := hs
    exact A056777Powerful.no_single_square_partner hp hq hr hpo hpq hp5 hb
      (hmo.of_dvd_nat (dvd_mul_left _ _)) hc hm5 hmin hg hphi hsigma
  · obtain ⟨r,b,hr,hb,hc,rfl⟩ := hs
    have htotal := (Nat.perm_primeFactorsList_mul (pow_ne_zero 3 hr.ne_zero) hb.ne_zero).length_eq
    have hlen : b.primeFactorsList.length=2 := by
      rw [htotal,List.length_append,hr.primeFactorsList_pow,List.length_replicate] at hm
      omega
    have hk : b.primeFactors.card=2 := by
      rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hb.nodup_primeFactorsList,hlen]
    exact A056777Powerful.no_cube_two_singletons_partner hp hq hr hpo hpq hp5 hb hc hk hm5 hmin hg hphi hsigma
  · obtain ⟨r,s,b,hr,hs,hrs,hb,hrb,hsb,rfl⟩ := hs
    have h1 := (Nat.perm_primeFactorsList_mul (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) (pow_ne_zero 2 hs.ne_zero)) hb.ne_zero).length_eq
    have h2 := (Nat.perm_primeFactorsList_mul (pow_ne_zero 2 hr.ne_zero) (pow_ne_zero 2 hs.ne_zero)).length_eq
    have hlen : b.primeFactorsList.length=1 := by
      rw [h1,List.length_append,h2,List.length_append,hr.primeFactorsList_pow,hs.primeFactorsList_pow,
        List.length_replicate,List.length_replicate] at hm
      omega
    have ht : b.Prime := by
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlen
      have he := Nat.prod_primeFactorsList hb.ne_zero
      rw [ht,List.prod_singleton] at he
      have hp : t.Prime := Nat.prime_of_mem_primeFactorsList (by rw [ht]; simp)
      exact he ▸ hp
    have hrt : r≠b := (Nat.coprime_primes hr ht).mp hrb
    have hst : s≠b := (Nat.coprime_primes hs ht).mp hsb
    exact A056777Powerful.no_double_singleton_partner hp hq hpo hqo hpq hr hs ht hrs hrt hst hm5 hg hphi hsigma

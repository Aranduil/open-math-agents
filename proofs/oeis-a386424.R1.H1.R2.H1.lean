import OMAReductions.R_oeis_a386424_R1_H1_R2
import Mathlib

namespace PrimeRemainderE
open Finset ArithmeticFunction

private lemma block (p j a : ℕ) (hap : a+1 ≤ p) :
    a * (∑ i ∈ range (j+1), p^i) ≤ (a+1)*p^j := by
  have h := Nat.mul_le_mul_left (∑ i ∈ range j, p^i) (show a ≤ p-1 by omega)
  rw [geom_sum_mul_of_one_le (show 1 ≤ p by omega)] at h
  rw [sum_range_succ, mul_add, add_mul, one_mul, mul_comm a (∑ i ∈ range j, p^i)]
  omega

private lemma tail (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ)
    (hs : ∀ p ∈ s, a+1 ≤ p) :
    a^s.card * (∏ p ∈ s, ∑ i ∈ range (f p + 1), p^i) ≤
      (a+1)^s.card * ∏ p ∈ s, p^(f p) := by
  have h := Finset.prod_le_prod' (s:=s) (fun p hp => block p (f p) a (hs p hp))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using h

private lemma ratio (t b a : ℕ) (ht : t ≠ 0) (hc : t.primeFactors.card ≤ 4)
    (hs : t.primeFactors.Nonempty)
    (hl : ∀ p ∈ t.primeFactors, b+1 ≤ p)
    (hu : ∀ p ∈ t.primeFactors, p ≠ t.primeFactors.min' hs → a+1 ≤ p) :
    ∃ j ≤ 3, (b*a^j)*sigma 1 (t^2) ≤ ((b+1)*(a+1)^j)*t^2 := by
  let p := t.primeFactors.min' hs
  have hp : p ∈ t.primeFactors := min'_mem _ hs
  let S := t.primeFactors.erase p
  let f : ℕ → ℕ := (t^2).factorization
  have h1 := block p (f p) b (hl p hp)
  have h2 := tail S f a (fun q hq => hu q (mem_erase.mp hq).2 (mem_erase.mp hq).1)
  have h3 := Nat.mul_le_mul h1 h2
  rw [mul_mul_mul_comm b, mul_mul_mul_comm (b+1)] at h3
  have ht' : t^2 ≠ 0 := pow_ne_zero 2 ht
  have he : t^2 = p^f p * ∏ q ∈ S, q^f q := by
    rw [show S = t.primeFactors.erase p from rfl, mul_prod_erase t.primeFactors (fun q => q^f q) hp]
    simpa only [Nat.primeFactors_pow t (by decide : 2 ≠ 0)] using
      Nat.prod_primeFactors_pow_factorization ht'
  refine ⟨S.card,by dsimp [S]; rw [card_erase_of_mem hp]; omega,?_⟩
  rw [sigma_one_apply, Nat.sum_divisors ht', Nat.primeFactors_pow t (by decide : 2 ≠ 0),
    ← mul_prod_erase _ _ hp]
  exact h3.trans_eq (congrArg (fun z => ((b+1)*(a+1)^S.card)*z) he.symm)

private lemma support {t K : ℕ} (ht : 0 < t) (ho : Odd t) (hs : t.primeFactors.Nonempty)
    (hk : K = sigma 1 (t^2) / t^2 + 1) (h3 : 3 ≤ K) (hco : K.Coprime t) :
    5 ≤ t.primeFactors.card := by
  by_contra! hc
  have hw : 0 < t^2 := by positivity
  have odd (p : ℕ) (hp : p ∈ t.primeFactors) : p % 2 = 1 := by
    have := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.odd_iff.mp this
  have lo (p : ℕ) (hp : p ∈ t.primeFactors) : 2+1 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := odd p hp
    omega
  have gap (p : ℕ) (hp : p ∈ t.primeFactors) (hne : p ≠ t.primeFactors.min' hs) :
      t.primeFactors.min' hs + 2 ≤ p := by
    have := min'_le _ p hp
    have := odd p hp
    have := odd _ (min'_mem _ hs)
    omega
  have hk3 : K = 3 := by
    obtain ⟨j,hj,h⟩ := ratio t 2 4 ht.ne' (by omega) hs lo
      (fun p hp hn => by have := gap p hp hn; have := lo _ (min'_mem _ hs); omega)
    have hlt : sigma 1 (t^2) / t^2 < 3 := by
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      interval_cases j <;> norm_num at h <;> omega
    omega
  have lo' (p : ℕ) (hp : p ∈ t.primeFactors) : 4+1 ≤ p := by
    have := lo p hp
    have := odd p hp
    have hne : p ≠ 3 := by
      rintro rfl
      exact (Nat.prime_three.coprime_iff_not_dvd.mp (hk3 ▸ hco : Nat.Coprime 3 t))
        (Nat.dvd_of_mem_primeFactors hp)
    omega
  obtain ⟨j,hj,h⟩ := ratio t 4 6 ht.ne' (by omega) hs lo'
    (fun p hp hn => by have := gap p hp hn; have := lo' _ (min'_mem _ hs); omega)
  have hlt : sigma 1 (t^2) / t^2 < 2 := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    interval_cases j <;> norm_num at h <;> omega
  omega

private lemma split_exponent {t p h e r : ℕ} (ho : Odd t)
    (hc : 5 ≤ t.primeFactors.card) (hp : p.Prime) (hh : h.Prime)
    (hmax : ∀ q ∈ t.primeFactors, q+2 ≤ r)
    (hd : ordCompl[p] t ∣ (e+1)*h) :
    ∃ q u : ℕ, 2 ≤ q ∧ q ≤ r ∧ p.Coprime q ∧ 9 ≤ u ∧ e+1 = u*q := by
  let S := (t.primeFactors.erase p).erase h
  have cer (s : Finset ℕ) (i : ℕ) : s.card ≤ (s.erase i).card+1 := by
    by_cases hi : i ∈ s
    · rw [card_erase_of_mem hi]; omega
    · rw [erase_eq_of_notMem hi]; omega
  have cs : 3 ≤ S.card := by
    have := cer t.primeFactors p
    have := cer (t.primeFactors.erase p) h
    dsimp [S]
    omega
  have good (q : ℕ) (hq : q ∈ S) :
      q.Prime ∧ 3 ≤ q ∧ q ≤ r ∧ p.Coprime q ∧ q ∣ e+1 := by
    obtain ⟨nqh,hq'⟩ := mem_erase.mp hq
    obtain ⟨nqp,hqt⟩ := mem_erase.mp hq'
    have pr := Nat.prime_of_mem_primeFactors hqt
    have dv := Nat.dvd_of_mem_primeFactors hqt
    have cp := (Nat.coprime_primes pr hp).mpr nqp
    refine ⟨pr,?_,by have := hmax q hqt; omega,cp.symm,?_⟩
    · have := Nat.odd_iff.mp (ho.of_dvd_nat dv)
      have := pr.two_le
      omega
    · have d : q ∣ p^(t.factorization p) * ordCompl[p] t := by
        rw [show p^(t.factorization p) * ordCompl[p] t = t from Nat.ordProj_mul_ordCompl_eq_self t p]
        exact dv
      have dq := (cp.pow_right _).dvd_of_dvd_mul_left d
      exact ((Nat.coprime_primes pr hh).mpr nqh).dvd_of_dvd_mul_right (dq.trans hd)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp
    (show 1 < (S.erase q).card by rw [card_erase_of_mem hq]; omega)
  obtain ⟨pq,_,hqr,hcp,dq⟩ := good q hq
  obtain ⟨pv,lv,_,_,dv⟩ := good v (mem_erase.mp hv).2
  obtain ⟨pw,lw,_,_,dw⟩ := good w (mem_erase.mp hw).2
  obtain ⟨u,hu⟩ := dq
  have dv' := ((Nat.coprime_primes pv pq).mpr (mem_erase.mp hv).1).dvd_of_dvd_mul_left
    (show v ∣ q*u by rwa [← hu])
  have dw' := ((Nat.coprime_primes pw pq).mpr (mem_erase.mp hw).1).dvd_of_dvd_mul_left
    (show w ∣ q*u by rwa [← hu])
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (show u ≠ 0 by
    intro hz
    rw [hz, mul_zero] at hu
    omega))
    (((Nat.coprime_primes pv pw).mpr vw).mul_dvd_of_dvd_of_dvd dv' dw')
  exact ⟨q,u,pq.two_le,hqr,hcp,(Nat.mul_le_mul lv lw).trans hle,hu.trans (Nat.mul_comm _ _)⟩

private lemma growth {r u : ℕ} (hr : 7 ≤ r) (hu : 9 ≤ u) :
    r^5 * u^2 < r^(u-1) := by
  induction u, hu using Nat.le_induction with
  | base =>
    have h : 9^2 < r^3 := lt_of_lt_of_le (by decide : 9^2 < (7:ℕ)^3) (Nat.pow_le_pow_left hr 3)
    exact (Nat.mul_lt_mul_of_pos_left h (show 0 < r^5 by positivity)).trans_eq
      (pow_add r 5 3).symm
  | succ u hu ih =>
    have h : (u+1)^2 ≤ u^2*r := by
      apply le_trans _ (Nat.mul_le_mul_left (u^2) hr)
      nlinarith
    calc
      _ ≤ r^5 * (u^2*r) := Nat.mul_le_mul_left _ h
      _ = r^5*u^2*r := (mul_assoc _ _ _).symm
      _ < r^(u-1)*r := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = r^(u+1-1) := by rw [← pow_succ, show u-1+1 = u+1-1 by omega]

private lemma split_sum {r u q : ℕ} (hr : 2 ≤ r) :
    (∑ i ∈ range (u*q), r^i) =
      (∑ i ∈ range u, r^i) * ∑ i ∈ range q, (r^u)^i := by
  apply Nat.mul_right_cancel (show 0 < r-1 by omega)
  have hr' : 1 ≤ r := by omega
  have hru : 1 ≤ r^u := (show 0 < r^u by positivity)
  rw [geom_sum_mul_of_one_le hr', mul_right_comm, geom_sum_mul_of_one_le hr',
    mul_comm (r^u-1), geom_sum_mul_of_one_le hru, pow_mul]

private lemma avoids {r u q p : ℕ} (hr : 2 ≤ r) (hp : p.Prime) (hcop : p.Coprime q) :
    p.Coprime (∑ i ∈ range u, r^i) ∨ p.Coprime (∑ i ∈ range q, (r^u)^i) := by
  by_cases h : p ∣ ∑ i ∈ range u, r^i
  · right
    have hd := dvd_mul_of_dvd_left h (r-1)
    rw [geom_sum_mul_of_one_le (show 1 ≤ r by omega)] at hd
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
    rw [Nat.sub_add_cancel (show 1 ≤ r^u from (show 0 < r^u by positivity)), zero_add] at h1
    have hs : (∑ i ∈ range q, (r^u)^i) ≡ (∑ i ∈ range q, 1^i) [MOD p] :=
      Nat.ModEq.sum (fun i _ => h1.pow i)
    simp only [one_pow, sum_const, card_range, smul_eq_mul, mul_one] at hs
    exact hp.coprime_iff_not_dvd.mpr (fun hv =>
      hp.coprime_iff_not_dvd.mp hcop ((hs.dvd_iff dvd_rfl).mp hv))
  · exact Or.inl (hp.coprime_iff_not_dvd.mpr h)

private lemma bound_factor {t K p r u q e h z : ℕ}
    (ht : 0 < t) (hk : 3 ≤ K) (hkr : K ≤ r) (hhr : h ≤ r) (hh : h.Prime)
    (he : e+1 = u*q) (hqr : q ≤ r) (hu : 9 ≤ u) (hr : 7 ≤ r)
    (hd : ordCompl[p] t ∣ (e+1)*h)
    (hz : p.Coprime z) (hdz : z ∣ K*t^2) :
    z < r^(u-1) := by
  let T := ordCompl[p] t
  have ht' : 0 < T := Nat.ordCompl_pos p ht.ne'
  have hproj : p^(t.factorization p) * T = t := Nat.ordProj_mul_ordCompl_eq_self t p
  have hfactor : K*t^2 = (K*T^2)*(p^(t.factorization p))^2 := by
    calc
      _ = K*(p^(t.factorization p) * T)^2 := by rw [hproj]
      _ = _ := by ring
  rw [hfactor] at hdz
  have dz := ((hz.symm.pow_right (t.factorization p)).pow_right 2).dvd_of_dvd_mul_right hdz
  have hh0 := hh.pos
  have hub : T ≤ u*r*r := by
    apply le_trans (Nat.le_of_dvd (show 0 < (e+1)*h by positivity) hd)
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) hhr
  calc
    z ≤ K*T^2 := Nat.le_of_dvd (by positivity) dz
    _ ≤ r*(u*r*r)^2 := Nat.mul_le_mul hkr (Nat.pow_le_pow_left hub 2)
    _ = r^5*u^2 := by ring
    _ < r^(u-1) := growth hr hu

private theorem impossible {t K r h e p : ℕ} (ht : 0 < t) (ho : Odd t)
    (hk : K = sigma 1 (t^2) / t^2 + 1) (h3 : 3 ≤ K)
    (hc : K ≤ t.primeFactors.card + 1 + 1) (hco : K.Coprime t)
    (hr : r.Prime) (hmax : ∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r)
    (hh : h.Prime) (hpt : p ∈ t.primeFactors)
    (hd : ordCompl[p] t ∣ (e+1)*h) :
    sigma 1 (r^e)*h ≠ K*t^2 := by
  intro heq
  have hp := Nat.prime_of_mem_primeFactors hpt
  have hcard := support ht ho ⟨p,hpt⟩ hk h3 hco
  have hm (q : ℕ) (hq : q ∈ t.primeFactors) : q+2 ≤ r :=
    hmax q (Nat.prime_of_mem_primeFactors hq)
      (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide : 2 ≠ 0))
  have sub : t.primeFactors ⊆ Icc 2 (r-2) :=
    fun q hq => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).two_le,
      by have := hm q hq; omega⟩
  have hsize := card_le_card sub
  rw [Nat.card_Icc] at hsize
  have hkr : K ≤ r := by omega
  have hr7 : 7 ≤ r := by omega
  have hhr : h ≤ r := by
    have d : h ∣ K*t^2 := by rw [← heq]; exact dvd_mul_left h _
    rcases hh.dvd_mul.mp d with a|a
    · exact (Nat.le_of_dvd (by omega) a).trans hkr
    · have := hmax h hh a
      omega
  obtain ⟨q,u,hq,hqr,hcop,hu,he⟩ := split_exponent ho hcard hp hh hm hd
  rw [sigma_one_apply_prime_pow hr, he, split_sum hr.two_le] at heq
  have bound (z : ℕ) := @bound_factor t K p r u q e h z
  rcases avoids (u:=u) hr.two_le hp hcop with hv|hv
  · have hz := bound _ ht h3 hkr hhr hh he hqr hu hr7 hd hv
      (by rw [← heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact hz.not_ge (single_le_sum (f:=fun i => r^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (by omega : u-1 < u)))
  · have hz := bound _ ht h3 hkr hhr hh he hqr hu hr7 hd hv
      (by rw [← heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have le : (r^u)^1 ≤ ∑ i ∈ range q, (r^u)^i :=
      single_le_sum (f:=fun i => (r^u)^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hq)
    rw [pow_one] at le
    exact hz.not_ge ((Nat.pow_le_pow_right hr.pos (Nat.sub_le u 1)).trans le)

end PrimeRemainderE

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R2.H1 := by
  unfold OMA.R_oeis_a386424_R1_H1_R2.H1
  intro t ht ho k A K r h e hk h3 hc _ _ hco D _ _ hr hmax _ hh _ _ _ _ _ _ p hpt _ _ hd
  exact PrimeRemainderE.impossible ht ho hk h3 hc hco hr hmax hh hpt hd
